module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kiyoshi Sogo, "Theory of general theta
   relations, addition formulas, and theta constants identities", arXiv:2412.06076 (v1),
   https://arxiv.org/abs/2412.06076. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.ThetaFunction.Koizumi
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Foundations for General Theta Relations: Reflection Matrices, Cycle Numbers, and Bridges

This module establishes the linear-algebraic, arithmetic, and analytic foundations for Kiyoshi
Sogo's paper *Theory of general theta relations, addition formulas, and theta constants identities*
(`arXiv:2412.06076v1`):

1. **Standard Complex Exponential**: `cexpTwoPiI z = Complex.exp (2 * π * I * z)` ($\mathbf{e}[z]$).
2. **Jacobi and Smith Reflection Matrices**: Jacobi's $4 \times 4$ matrix `jacobiMatrixA`
   (\eqref{matrixA}), Smith's $4 \times 4$ matrix `smithMatrixS` (\eqref{matrixS}), and the
   general $n \times n$ involution $S_n = \frac{2}{n}\Lambda - E$ (`reflectionMatrixS`) along with
   its vector-space action `reflectionAction` preserving sums, dot products, and quadratic forms.
3. **Cycle Number and Coset Halving**: `cycleNumber n` ($\lambda = n$ for odd $n$, $n/2$ for even
   $n$), integer-coset preservation under $S_n$, and the even-$n$ symmetric/antisymmetric pairing
   decomposition.
4. **Canonical Theta Bridges**: Equivalence between Sogo's series notation $\vartheta_\mu(z, \tau)$
   and `AlgebraicGeometry.thetaChar g τ (AlgebraicGeometry.riemannTheta g τ) μ' μ'' z`, plus the
   genus-$1$ identification with Mathlib's `jacobiTheta₂`.

## Main declarations

- `Papers.arxiv_2412_06076.cexpTwoPiI`: standard complex exponential $\mathbf{e}[z]$.
- `Papers.arxiv_2412_06076.jacobiMatrixA`, `Papers.arxiv_2412_06076.reflectionMatrixS`,
  `Papers.arxiv_2412_06076.smithMatrixS`, `Papers.arxiv_2412_06076.reflectionAction`.
- `Papers.arxiv_2412_06076.cycleNumber`, `Papers.arxiv_2412_06076.dualCharMultiplier`,
  `Papers.arxiv_2412_06076.reflectionAction_int_coset`,
  `Papers.arxiv_2412_06076.even_pair_avg_reflection`.
- `Papers.arxiv_2412_06076.thetaChar_riemannTheta_eq_cexpTwoPiI_tsum`,
  `Papers.arxiv_2412_06076.riemannTheta_one_eq_jacobiTheta₂`.

## Source correspondence

- `main.tex` (`arXiv:2412.06076v1`):
  - Section 1 (`eq (1.2)`–`(1.11)`): `jacobiMatrixA`,
    `jacobiMatrixA_sq`, `dotProduct_vecMul_jacobiMatrixA`, `smithMatrixS`, `reflectionMatrixS`,
    `reflectionMatrixS_sq`, `sum_vecMul_reflectionMatrixS`, `dotProduct_vecMul_reflectionMatrixS`.
  - Section 2.1: `cycleNumber`, `reflectionAction`,
    `reflectionAction_int_coset`, `reflectionAction_diff`.
  - Section 2.2: `thetaChar_riemannTheta_eq_cexpTwoPiI_tsum`, `riemannTheta_one_eq_jacobiTheta₂`.
  - Section 2.3 (dual-character multiplier and even-$n$ decomposition): `dualCharMultiplier`,
    `even_pair_avg_reflection`, `even_pair_half_diff_reflection`.

## Formalization Notes

None in the definitions and algebraic properties recorded in this module.
-/

public section

namespace Papers.arxiv_2412_06076

open scoped BigOperators Matrix

/-! ### Standard Complex Exponential `e[z] = exp(2π i z)` -/

section Exponential

/-- The standard normalized complex exponential `e[z] = exp (2 * π * I * z)`. -/
noncomputable def cexpTwoPiI (z : ℂ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z)

/-- Unfolding identity for `cexpTwoPiI`. -/
theorem cexpTwoPiI_def (z : ℂ) :
    cexpTwoPiI z = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z) := by rfl

/-- Pointwise evaluation formula for `cexpTwoPiI`. -/
lemma cexpTwoPiI_apply (z : ℂ) :
    cexpTwoPiI z = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z) := by rfl

/-- Zero evaluation `e[0] = 1` for `cexpTwoPiI`. -/
@[simp]
lemma cexpTwoPiI_zero : cexpTwoPiI 0 = 1 := by
  simp [cexpTwoPiI_apply]

/-- Non-vanishing of the normalized complex exponential `cexpTwoPiI`. -/
theorem cexpTwoPiI_ne_zero (z : ℂ) : cexpTwoPiI z ≠ 0 := by
  rw [cexpTwoPiI_apply]
  exact Complex.exp_ne_zero _

/-- Addition law `e[z + w] = e[z] * e[w]` for `cexpTwoPiI`. -/
theorem cexpTwoPiI_add (z w : ℂ) :
    cexpTwoPiI (z + w) = cexpTwoPiI z * cexpTwoPiI w := by
  simp only [cexpTwoPiI_apply, mul_add, Complex.exp_add]

/-- Subtraction law `e[z - w] = e[z] / e[w]` for `cexpTwoPiI`. -/
theorem cexpTwoPiI_sub (z w : ℂ) :
    cexpTwoPiI (z - w) = cexpTwoPiI z / cexpTwoPiI w := by
  simp only [cexpTwoPiI_apply, mul_sub, Complex.exp_sub]

/-- Negation law `e[-z] = (e[z])⁻¹` for `cexpTwoPiI`. -/
theorem cexpTwoPiI_neg (z : ℂ) : cexpTwoPiI (-z) = (cexpTwoPiI z)⁻¹ := by
  simp only [cexpTwoPiI_apply, mul_neg, Complex.exp_neg]

/-- Integer periodicity `e[k] = 1` for `k : ℤ`. -/
@[simp]
theorem cexpTwoPiI_int (k : ℤ) : cexpTwoPiI (k : ℂ) = 1 := by
  rw [cexpTwoPiI_apply, mul_comm]
  exact Complex.exp_int_mul_two_pi_mul_I k

/-- Natural-number periodicity `e[k] = 1` for `k : ℕ`. -/
@[simp]
theorem cexpTwoPiI_nat (k : ℕ) : cexpTwoPiI (k : ℂ) = 1 := by
  simpa using cexpTwoPiI_int (k : ℤ)

/-- Shifting the argument of `cexpTwoPiI` by an integer leaves the value unchanged. -/
theorem cexpTwoPiI_add_int (z : ℂ) (k : ℤ) : cexpTwoPiI (z + k) = cexpTwoPiI z := by
  rw [cexpTwoPiI_add, cexpTwoPiI_int, mul_one]

/-- Finite-sum product formula `e[∑ i ∈ s, f i] = ∏ i ∈ s, e[f i]`. -/
theorem cexpTwoPiI_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    cexpTwoPiI (∑ i ∈ s, f i) = ∏ i ∈ s, cexpTwoPiI (f i) := by
  simp only [cexpTwoPiI_apply, Finset.mul_sum, Complex.exp_sum]

/-- Half-integer evaluation `e[-1 / 2] = -1`. -/
theorem cexpTwoPiI_neg_half : cexpTwoPiI (-1 / 2 : ℂ) = -1 := by
  have h : 2 * (Real.pi : ℂ) * Complex.I * (-1 / 2 : ℂ) = -((Real.pi : ℂ) * Complex.I) := by
    ring
  rw [cexpTwoPiI_apply, h, Complex.exp_neg, Complex.exp_pi_mul_I]
  ring

/-- Half-integer evaluation `e[1 / 2] = -1`. -/
theorem cexpTwoPiI_half : cexpTwoPiI (1 / 2 : ℂ) = -1 := by
  have h : 2 * (Real.pi : ℂ) * Complex.I * (1 / 2 : ℂ) = (Real.pi : ℂ) * Complex.I := by ring
  rw [cexpTwoPiI_apply, h, Complex.exp_pi_mul_I]

end Exponential

/-! ### Jacobi Matrix `A` and Smith–Sogo Matrix `S_n` -/

section ReflectionMatrices

/-- Jacobi's symmetric `4 × 4` involutive matrix `A` with entries `±1/2`. -/
def jacobiMatrixA (K : Type*) [Field K] : Matrix (Fin 4) (Fin 4) K :=
  Matrix.of fun i j ↦ if i = 0 ∨ j = 0 ∨ i = j then (1 / 2 : K) else (-1 / 2 : K)

/-- Unfolding identity for `jacobiMatrixA`. -/
theorem jacobiMatrixA_def (K : Type*) [Field K] :
    jacobiMatrixA K =
      Matrix.of fun i j ↦ if i = 0 ∨ j = 0 ∨ i = j then (1 / 2 : K) else (-1 / 2 : K) := by rfl

@[simp, grind =]
lemma jacobiMatrixA_apply (K : Type*) [Field K] (i j : Fin 4) :
    jacobiMatrixA K i j = if i = 0 ∨ j = 0 ∨ i = j then (1 / 2 : K) else (-1 / 2 : K) := by rfl

/-- Symmetry of Jacobi's `4 × 4` matrix `A`. -/
theorem jacobiMatrixA_isSymm (K : Type*) [Field K] : (jacobiMatrixA K).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, jacobiMatrixA_apply]
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> by_cases hij : i = j <;>
    simp [hi, hj, hij, eq_comm]

/-- Involution property `A * A = 1` when `2 ≠ 0` in `K`. -/
theorem jacobiMatrixA_sq (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) :
    jacobiMatrixA K * jacobiMatrixA K = 1 := by
  ext i j
  simp only [Matrix.mul_apply, jacobiMatrixA_apply, Matrix.one_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring

/-- Row-vector involution `(z ᵥ* A) ᵥ* A = z` when `2 ≠ 0` in `K`. -/
theorem vecMul_jacobiMatrixA_vecMul (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) (z : Fin 4 → K) :
    (z ᵥ* jacobiMatrixA K) ᵥ* jacobiMatrixA K = z := by
  rw [Matrix.vecMul_vecMul, jacobiMatrixA_sq K h2, Matrix.vecMul_one]

/-- Dot-product invariance `(u ᵥ* A) ⬝ᵥ (v ᵥ* A) = u ⬝ᵥ v` under Jacobi's matrix `A`. -/
theorem dotProduct_vecMul_jacobiMatrixA (K : Type*) [Field K] (h2 : (2 : K) ≠ 0)
    (u v : Fin 4 → K) :
    (u ᵥ* jacobiMatrixA K) ⬝ᵥ (v ᵥ* jacobiMatrixA K) = u ⬝ᵥ v := by
  rw [← Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, (jacobiMatrixA_isSymm K).eq,
    Matrix.vecMul_vecMul, jacobiMatrixA_sq K h2, Matrix.vecMul_one]

/-- The `n × n` all-ones matrix `Λ`. -/
def allOnesMatrix (K : Type*) [One K] (n : ℕ) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun _ _ ↦ 1

/-- Unfolding identity for `allOnesMatrix`. -/
theorem allOnesMatrix_def (K : Type*) [One K] (n : ℕ) :
    allOnesMatrix K n = Matrix.of fun _ _ ↦ 1 := by rfl

@[simp, grind =]
lemma allOnesMatrix_apply (K : Type*) [One K] (n : ℕ) (i j : Fin n) :
    allOnesMatrix K n i j = 1 := by rfl

/-- Symmetry of `allOnesMatrix`. -/
theorem allOnesMatrix_isSymm (K : Type*) [One K] (n : ℕ) : (allOnesMatrix K n).IsSymm := by
  ext i j; simp

/-- Square identity `Λ * Λ = n • Λ` for the `n × n` all-ones matrix. -/
theorem allOnesMatrix_sq (K : Type*) [Semiring K] (n : ℕ) :
    allOnesMatrix K n * allOnesMatrix K n = (n : K) • allOnesMatrix K n := by
  ext i j
  simp [Matrix.mul_apply]

/-- The general `n × n` Smith–Sogo reflection matrix `S_n = (2 / n) • Λ - 1`. -/
def reflectionMatrixS (K : Type*) [Field K] (n : ℕ) : Matrix (Fin n) (Fin n) K :=
  (2 / (n : K)) • allOnesMatrix K n - 1

/-- Unfolding identity for `reflectionMatrixS`. -/
theorem reflectionMatrixS_def (K : Type*) [Field K] (n : ℕ) :
    reflectionMatrixS K n = (2 / (n : K)) • allOnesMatrix K n - 1 := by rfl

@[simp, grind =]
lemma reflectionMatrixS_apply (K : Type*) [Field K] (n : ℕ) (i j : Fin n) :
    reflectionMatrixS K n i j = (2 / (n : K)) - if i = j then 1 else 0 := by
  simp [reflectionMatrixS_def, Matrix.one_apply]

/-- Symmetry of `reflectionMatrixS`. -/
theorem reflectionMatrixS_isSymm (K : Type*) [Field K] (n : ℕ) :
    (reflectionMatrixS K n).IsSymm := by
  ext i j
  simp [eq_comm]

/-- Involution identity `S_n * S_n = 1` when `(n : K) ≠ 0`. -/
theorem reflectionMatrixS_sq (K : Type*) [Field K] (n : ℕ) (hn : (n : K) ≠ 0) :
    reflectionMatrixS K n * reflectionMatrixS K n = 1 := by
  rw [reflectionMatrixS_def, sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, allOnesMatrix_sq, smul_smul]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    allOnesMatrix_apply, mul_one]
  field_simp
  ring

/-- Smith's `4 × 4` reflection matrix `S = reflectionMatrixS K 4`. -/
abbrev smithMatrixS (K : Type*) [Field K] : Matrix (Fin 4) (Fin 4) K :=
  reflectionMatrixS K 4

/-- Entrywise presentation of Smith's `4 × 4` matrix `S` with `-1/2` on the diagonal and `1/2` off
the diagonal. -/
theorem smithMatrixS_eq_explicit (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) :
    smithMatrixS K =
      Matrix.of fun i j : Fin 4 ↦ if i = j then (-1 / 2 : K) else (1 / 2 : K) := by
  ext i j
  simp only [smithMatrixS, reflectionMatrixS_apply, Matrix.of_apply]
  have h4 : (4 : K) = 2 * 2 := by norm_num
  by_cases hij : i = j
  · subst hij; simp [h4]; field_simp; ring
  · simp [hij, h4]

/-- Entrywise presentation of `S_3` with `-1/3` on the diagonal and `2/3` off the diagonal. -/
theorem reflectionMatrixS_three_eq_explicit (K : Type*) [Field K] (h3 : (3 : K) ≠ 0) :
    reflectionMatrixS K 3 =
      Matrix.of fun i j : Fin 3 ↦ if i = j then (-1 / 3 : K) else (2 / 3 : K) := by
  ext i j
  simp only [reflectionMatrixS_apply, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; simp; field_simp; ring
  · simp [hij]

/-- Coordinate formula for `v ᵥ* S_n`. -/
theorem vecMul_reflectionMatrixS_apply (K : Type*) [Field K] (n : ℕ) (v : Fin n → K) (j : Fin n) :
    (v ᵥ* reflectionMatrixS K n) j = (2 / (n : K)) * ∑ k : Fin n, v k - v j := by
  simp only [Matrix.vecMul, dotProduct, reflectionMatrixS_apply, mul_sub, mul_ite, mul_one,
    mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [← Finset.sum_mul, mul_comm]

/-- Sum conservation `∑ j, (v ᵥ* S_n) j = ∑ j, v j` when `(n : K) ≠ 0`. -/
theorem sum_vecMul_reflectionMatrixS (K : Type*) [Field K] (n : ℕ) (hn : (n : K) ≠ 0)
    (v : Fin n → K) :
    ∑ j : Fin n, (v ᵥ* reflectionMatrixS K n) j = ∑ j : Fin n, v j := by
  simp_rw [vecMul_reflectionMatrixS_apply]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have h : (n : K) * (2 / (n : K) * ∑ k : Fin n, v k) = 2 * ∑ k : Fin n, v k := by
    field_simp
  rw [h]
  ring

/-- Dot-product conservation `(u ᵥ* S_n) ⬝ᵥ (v ᵥ* S_n) = u ⬝ᵥ v` when `(n : K) ≠ 0`. -/
theorem dotProduct_vecMul_reflectionMatrixS (K : Type*) [Field K] (n : ℕ) (hn : (n : K) ≠ 0)
    (u v : Fin n → K) :
    (u ᵥ* reflectionMatrixS K n) ⬝ᵥ (v ᵥ* reflectionMatrixS K n) = u ⬝ᵥ v := by
  rw [← Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, (reflectionMatrixS_isSymm K n).eq,
    Matrix.vecMul_vecMul, reflectionMatrixS_sq K n hn, Matrix.vecMul_one]

/-- Module-valued Smith–Sogo reflection `S_n` acting on an `n`-tuple `v : Fin n → M` by
`j ↦ (2 / n) • (∑ k, v k) - v j`. -/
def reflectionAction (K : Type*) {M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (n : ℕ) (v : Fin n → M) : Fin n → M :=
  fun j ↦ (2 / (n : K)) • (∑ k : Fin n, v k) - v j

/-- Unfolding identity for `reflectionAction`. -/
theorem reflectionAction_def (K : Type*) {M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (n : ℕ) (v : Fin n → M) :
    reflectionAction K n v = fun j ↦ (2 / (n : K)) • (∑ k : Fin n, v k) - v j := by rfl

@[simp, grind =]
lemma reflectionAction_apply (K : Type*) {M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (n : ℕ) (v : Fin n → M) (j : Fin n) :
    reflectionAction K n v j = (2 / (n : K)) • (∑ k : Fin n, v k) - v j := by rfl

/-- On scalar `n`-tuples, `reflectionAction K n v` coincides with `v ᵥ* reflectionMatrixS K n`. -/
theorem reflectionAction_eq_vecMul (K : Type*) [Field K] (n : ℕ) (v : Fin n → K) :
    reflectionAction K n v = v ᵥ* reflectionMatrixS K n := by
  ext j
  rw [reflectionAction_apply, vecMul_reflectionMatrixS_apply, smul_eq_mul]

/-- Additivity of `reflectionAction`. -/
theorem reflectionAction_add (K : Type*) {M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (n : ℕ) (u v : Fin n → M) :
    reflectionAction K n (u + v) = reflectionAction K n u + reflectionAction K n v := by
  ext j
  simp only [reflectionAction_apply, Pi.add_apply, Finset.sum_add_distrib, smul_add]
  abel

/-- Negation equivariance of `reflectionAction`. -/
theorem reflectionAction_neg (K : Type*) {M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (n : ℕ) (v : Fin n → M) :
    reflectionAction K n (-v) = -reflectionAction K n v := by
  ext j
  simp only [reflectionAction_apply, Pi.neg_apply, Finset.sum_neg_distrib, smul_neg]
  abel

/-- Conservation of the sum of components under `reflectionAction` when `(n : K) ≠ 0`. -/
theorem sum_reflectionAction (K : Type*) {M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (n : ℕ) (hn : (n : K) ≠ 0) (v : Fin n → M) :
    ∑ j : Fin n, reflectionAction K n v j = ∑ j : Fin n, v j := by
  simp_rw [reflectionAction_apply]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul K,
    smul_smul]
  have h : (n : K) * (2 / (n : K)) = 2 := by field_simp
  rw [h, two_smul]
  abel

/-- Involution property `reflectionAction K n (reflectionAction K n v) = v` when `(n : K) ≠ 0`. -/
theorem reflectionAction_involutive (K : Type*) {M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (n : ℕ) (hn : (n : K) ≠ 0) (v : Fin n → M) :
    reflectionAction K n (reflectionAction K n v) = v := by
  ext j
  rw [reflectionAction_apply, sum_reflectionAction K n hn v, reflectionAction_apply]
  abel

/-- Diagonal tuples `(c, ..., c)` are fixed by `reflectionAction` when `(n : K) ≠ 0`. -/
theorem reflectionAction_const (K : Type*) {M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (n : ℕ) (hn : (n : K) ≠ 0) (c : M) :
    reflectionAction K n (fun _ : Fin n ↦ c) = fun _ ↦ c := by
  ext j
  rw [reflectionAction_apply, Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul K,
    smul_smul]
  have h : (2 / (n : K)) * (n : K) = 2 := by field_simp
  rw [h, two_smul]
  abel

/-- Conservation of the summed `complexDot` pairing across `n` vectors in `ℂ^g` under
`reflectionAction`. -/
theorem sum_complexDot_reflectionAction {n g : ℕ} (hn : (n : ℂ) ≠ 0)
    (u v : Fin n → Fin g → ℂ) :
    ∑ j : Fin n, AlgebraicGeometry.complexDot g (reflectionAction ℂ n u j)
        (reflectionAction ℂ n v j) =
      ∑ j : Fin n, AlgebraicGeometry.complexDot g (u j) (v j) := by
  simp only [AlgebraicGeometry.complexDot_apply]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcol : ∀ w : Fin n → Fin g → ℂ,
      (fun j ↦ reflectionAction ℂ n w j i) = (fun j ↦ w j i) ᵥ* reflectionMatrixS ℂ n := by
    intro w; ext j
    simp only [reflectionAction_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
      vecMul_reflectionMatrixS_apply]
  have hdp := dotProduct_vecMul_reflectionMatrixS ℂ n hn (fun j ↦ u j i) (fun j ↦ v j i)
  rw [← hcol u, ← hcol v] at hdp
  exact hdp

/-- Conservation of the summed `bilinOmega` pairing across `n` vectors in `ℂ^g` under
`reflectionAction`. -/
theorem sum_bilinOmega_reflectionAction {n g : ℕ} (hn : (n : ℂ) ≠ 0)
    (τ : Matrix (Fin g) (Fin g) ℂ) (u v : Fin n → Fin g → ℂ) :
    ∑ j : Fin n, AlgebraicGeometry.bilinOmega g τ (reflectionAction ℂ n u j)
        (reflectionAction ℂ n v j) =
      ∑ j : Fin n, AlgebraicGeometry.bilinOmega g τ (u j) (v j) := by
  have hmul :
      (fun j ↦ τ.mulVec (reflectionAction ℂ n v j)) =
        reflectionAction ℂ n (fun j ↦ τ.mulVec (v j)) := by
    ext j i
    simp only [reflectionAction_apply, Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    congr 1
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
  simp only [AlgebraicGeometry.bilinOmega_apply]
  have hstep :
      (∑ j : Fin n, AlgebraicGeometry.complexDot g (reflectionAction ℂ n u j)
          (τ *ᵥ reflectionAction ℂ n v j)) =
        ∑ j : Fin n, AlgebraicGeometry.complexDot g (reflectionAction ℂ n u j)
          (reflectionAction ℂ n (fun j ↦ τ *ᵥ v j) j) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [congrFun hmul j]
  rw [hstep]
  exact sum_complexDot_reflectionAction hn u (fun j ↦ τ.mulVec (v j))

/-- Conservation of the summed quadratic form `quadOmega` across `n` vectors in `ℂ^g` under
`reflectionAction`. -/
theorem sum_quadOmega_reflectionAction {n g : ℕ} (hn : (n : ℂ) ≠ 0)
    (τ : Matrix (Fin g) (Fin g) ℂ) (u : Fin n → Fin g → ℂ) :
    ∑ j : Fin n, AlgebraicGeometry.quadOmega g τ (reflectionAction ℂ n u j) =
      ∑ j : Fin n, AlgebraicGeometry.quadOmega g τ (u j) := by
  simpa only [AlgebraicGeometry.quadOmega_apply] using sum_bilinOmega_reflectionAction hn τ u u

end ReflectionMatrices

/-! ### Cycle Number, Integer Cosets, and Even-n Pairing -/

section CycleNumber

/-- Sogo's cycle number `λ(n)`: `n / 2` if `n` is even, and `n` if `n` is odd. -/
def cycleNumber (n : ℕ) : ℕ :=
  if Even n then n / 2 else n

/-- Unfolding identity for `cycleNumber`. -/
theorem cycleNumber_def (n : ℕ) : cycleNumber n = if Even n then n / 2 else n := by rfl

@[simp, grind =]
lemma cycleNumber_of_even {n : ℕ} (hn : Even n) : cycleNumber n = n / 2 := by
  rw [cycleNumber_def]
  exact ite_eq_left_iff.mpr fun hnot ↦ (hnot hn).elim

@[simp, grind =]
lemma cycleNumber_of_odd {n : ℕ} (hn : Odd n) : cycleNumber n = n := by
  rw [cycleNumber_def]
  exact ite_eq_right_iff.mpr fun he ↦ (Nat.not_even_iff_odd.mpr hn he).elim

/-- Positivity of `cycleNumber n` for positive `n`. -/
theorem cycleNumber_pos {n : ℕ} (hn : 0 < n) : 0 < cycleNumber n := by
  by_cases he : Even n
  · rcases he with ⟨k, rfl⟩
    rw [show k + k = 2 * k by omega, cycleNumber_of_even (even_two_mul k)]
    omega
  · rw [cycleNumber_of_odd (Nat.not_even_iff_odd.mp he)]
    exact hn

/-- Non-vanishing of `cycleNumber n` for `n ≠ 0`. -/
theorem cycleNumber_ne_zero {n : ℕ} (hn : n ≠ 0) : cycleNumber n ≠ 0 :=
  (cycleNumber_pos (Nat.pos_of_ne_zero hn)).ne'

/-- Typeclass witness that `cycleNumber n` is nonzero whenever `n` is nonzero. -/
instance instNeZeroCycleNumber (n : ℕ) [NeZero n] : NeZero (cycleNumber n) :=
  ⟨cycleNumber_ne_zero (NeZero.ne n)⟩

/-- Every natural number `n` is divisible by `cycleNumber n`. -/
theorem cycleNumber_dvd (n : ℕ) : cycleNumber n ∣ n := by
  by_cases he : Even n
  · rcases he with ⟨k, rfl⟩
    rw [show k + k = 2 * k by omega, cycleNumber_of_even (even_two_mul k),
      Nat.mul_div_right _ zero_lt_two]
    exact ⟨2, by ring⟩
  · rw [cycleNumber_of_odd (Nat.not_even_iff_odd.mp he)]

/-- For even `n`, twice `cycleNumber n` equals `n`. -/
theorem two_mul_cycleNumber_of_even {n : ℕ} (hn : Even n) : 2 * cycleNumber n = n := by
  rcases hn with ⟨k, rfl⟩
  rw [show k + k = 2 * k by omega, cycleNumber_of_even (even_two_mul k)]
  omega

/-- Explicit values of `cycleNumber n` for `n = 3, ..., 10`. -/
theorem cycleNumber_table :
    cycleNumber 3 = 3 ∧ cycleNumber 4 = 2 ∧ cycleNumber 5 = 5 ∧ cycleNumber 6 = 3 ∧
      cycleNumber 7 = 7 ∧ cycleNumber 8 = 4 ∧ cycleNumber 9 = 9 ∧ cycleNumber 10 = 5 := by
  decide

/-- Dual-character multiplier `c(n)`: `1` if `n` is even, and `(n + 1) / 2` if `n` is odd,
representing the inverse of `2 * cycleNumber n / n` modulo `cycleNumber n`. -/
def dualCharMultiplier (n : ℕ) : ℕ :=
  if Even n then 1 else (n + 1) / 2

/-- Unfolding identity for `dualCharMultiplier`. -/
theorem dualCharMultiplier_def (n : ℕ) :
    dualCharMultiplier n = if Even n then 1 else (n + 1) / 2 := by rfl

@[simp, grind =]
lemma dualCharMultiplier_of_even {n : ℕ} (hn : Even n) : dualCharMultiplier n = 1 := by
  rw [dualCharMultiplier_def]
  exact ite_eq_left_iff.mpr fun hnot ↦ (hnot hn).elim

@[simp, grind =]
lemma dualCharMultiplier_of_odd {n : ℕ} (hn : Odd n) :
    dualCharMultiplier n = (n + 1) / 2 := by
  rw [dualCharMultiplier_def]
  exact ite_eq_right_iff.mpr fun he ↦ (Nat.not_even_iff_odd.mpr hn he).elim

/-- Positivity of `dualCharMultiplier n` for all `n`. -/
theorem dualCharMultiplier_pos (n : ℕ) : 0 < dualCharMultiplier n := by
  by_cases he : Even n
  · simp [he]
  · rcases Nat.not_even_iff_odd.mp he with ⟨k, rfl⟩
    rw [dualCharMultiplier_of_odd ⟨k, rfl⟩]
    omega

/-- Coprimality of `dualCharMultiplier n` and `cycleNumber n` for positive `n`. -/
theorem coprime_dualCharMultiplier_cycleNumber (n : ℕ) :
    Nat.Coprime (dualCharMultiplier n) (cycleNumber n) := by
  by_cases he : Even n
  · simp [he]
  · have ho : Odd n := Nat.not_even_iff_odd.mp he
    rw [dualCharMultiplier_of_odd ho, cycleNumber_of_odd ho]
    rcases ho with ⟨k, rfl⟩
    have hdiv : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    rw [hdiv]
    refine Nat.coprime_of_dvd' fun p hp hd1 hd2 ↦ ?_
    have hd_two : p ∣ 2 * (k + 1) := dvd_mul_of_dvd_right hd1 2
    have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h1] at hd_two
    exact (Nat.dvd_add_right hd2).mp hd_two

/-- Integer identity `2 * dualCharMultiplier n * cycleNumber n = n` for even `n`, and
`n * (cycleNumber n + 1)` for odd `n`. -/
theorem two_mul_dualCharMultiplier_mul_cycleNumber (n : ℕ) :
    2 * dualCharMultiplier n * cycleNumber n =
      if Even n then n else n * (cycleNumber n + 1) := by
  by_cases he : Even n
  · simp only [he, ↓reduceIte, dualCharMultiplier_of_even, mul_one]
    exact two_mul_cycleNumber_of_even he
  · have ho : Odd n := Nat.not_even_iff_odd.mp he
    simp only [he, ↓reduceIte, dualCharMultiplier_of_odd ho, cycleNumber_of_odd ho]
    rcases ho with ⟨k, rfl⟩
    have hdiv : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    rw [hdiv]
    ring

/-- Integer phase identity `2 * c(n) * λ(n) - n = 0` for even `n`, and `λ(n)^2` for odd `n`. -/
theorem two_mul_dualCharMultiplier_cycleNumber_sub (n : ℕ) :
    2 * (dualCharMultiplier n : ℤ) * (cycleNumber n : ℤ) - (n : ℤ) =
      if Even n then 0 else (cycleNumber n : ℤ) ^ 2 := by
  by_cases he : Even n
  · have h2 := two_mul_cycleNumber_of_even he
    simp only [he, ↓reduceIte, dualCharMultiplier_of_even]
    omega
  · have ho : Odd n := Nat.not_even_iff_odd.mp he
    simp only [he, ↓reduceIte, dualCharMultiplier_of_odd ho, cycleNumber_of_odd ho]
    rcases ho with ⟨k, rfl⟩
    have hdiv : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    rw [hdiv]
    push_cast
    ring

/-- The rational fractional-part coset `[ℓ]_λ = {m + ℓ / λ | m ∈ ℤ}`. -/
def cosetClass (lam ℓ : ℕ) : Set ℚ :=
  {x : ℚ | ∃ m : ℤ, x = (m : ℚ) + (ℓ : ℚ) / (lam : ℚ)}

/-- Unfolding identity for `cosetClass`. -/
theorem cosetClass_def (lam ℓ : ℕ) :
    cosetClass lam ℓ = {x : ℚ | ∃ m : ℤ, x = (m : ℚ) + (ℓ : ℚ) / (lam : ℚ)} := by rfl

@[simp, grind =]
lemma mem_cosetClass_iff (lam ℓ : ℕ) (x : ℚ) :
    x ∈ cosetClass lam ℓ ↔ ∃ m : ℤ, x = (m : ℚ) + (ℓ : ℚ) / (lam : ℚ) := Iff.rfl

/-- Difference reversal under `S_n`: if `η = reflectionAction K n ξ`, then
`η j - η k = ξ k - ξ j`. -/
theorem reflectionAction_diff {K : Type*} [Field K] (n : ℕ) (ξ : Fin n → K) (j k : Fin n) :
    reflectionAction K n ξ j - reflectionAction K n ξ k = ξ k - ξ j := by
  simp only [reflectionAction_apply]
  ring

/-- Coset-halving phenomenon: for `ξ : Fin n → ℤ` and `η = reflectionAction ℚ n ξ`, there exists a
single `ℓ < cycleNumber n` such that every `η j` belongs to `cosetClass (cycleNumber n) ℓ`. -/
theorem reflectionAction_int_coset {n : ℕ} (hn : 0 < n) (ξ : Fin n → ℤ) :
    ∃ ℓ : ℕ, ℓ < cycleNumber n ∧ ∀ j : Fin n,
      reflectionAction ℚ n (fun k ↦ (ξ k : ℚ)) j ∈ cosetClass (cycleNumber n) ℓ := by
  set S : ℤ := ∑ k : Fin n, ξ k
  set lam : ℕ := cycleNumber n
  have hlam_pos : 0 < lam := cycleNumber_pos hn
  have hlam0 : (lam : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hlam_pos.ne'
  by_cases he : Even n
  · have h2lam : (n : ℚ) = 2 * (lam : ℚ) := by
      exact_mod_cast (two_mul_cycleNumber_of_even he).symm
    set r : ℤ := S % (lam : ℤ)
    have hr0 : 0 ≤ r := Int.emod_nonneg S hlam0
    have hr_lt : r < lam := Int.emod_lt_of_pos S (Int.natCast_pos.mpr hlam_pos)
    refine ⟨r.toNat, by omega, fun j ↦ ?_⟩
    set q : ℤ := S / (lam : ℤ)
    have hS : S = (lam : ℤ) * q + r := by
      have := Int.mul_ediv_add_emod S (lam : ℤ)
      linarith
    rw [mem_cosetClass_iff]
    refine ⟨q - ξ j, ?_⟩
    have hr_cast : ((r.toNat : ℕ) : ℚ) = (r : ℚ) := by
      exact_mod_cast Int.toNat_of_nonneg hr0
    rw [hr_cast, reflectionAction_apply, smul_eq_mul]
    have hsum : (∑ k : Fin n, (ξ k : ℚ)) = (S : ℚ) := by push_cast [S]; rfl
    have hS_q : (S : ℚ) = (lam : ℚ) * (q : ℚ) + (r : ℚ) := by exact_mod_cast hS
    have hlam_q : (lam : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hlam_pos.ne'
    rw [hsum, h2lam, hS_q]
    field_simp
    push_cast
    ring
  · have ho : Odd n := Nat.not_even_iff_odd.mp he
    have hlam_eq : lam = n := cycleNumber_of_odd ho
    set r : ℤ := (2 * S) % (lam : ℤ)
    have hr0 : 0 ≤ r := Int.emod_nonneg (2 * S) hlam0
    have hr_lt : r < lam := Int.emod_lt_of_pos (2 * S) (Int.natCast_pos.mpr hlam_pos)
    refine ⟨r.toNat, by omega, fun j ↦ ?_⟩
    set q : ℤ := (2 * S) / (lam : ℤ)
    have hS : 2 * S = (lam : ℤ) * q + r := by
      have := Int.mul_ediv_add_emod (2 * S) (lam : ℤ)
      linarith
    rw [mem_cosetClass_iff]
    refine ⟨q - ξ j, ?_⟩
    have hr_cast : ((r.toNat : ℕ) : ℚ) = (r : ℚ) := by
      exact_mod_cast Int.toNat_of_nonneg hr0
    rw [hr_cast, reflectionAction_apply, smul_eq_mul]
    have hsum : (∑ k : Fin n, (ξ k : ℚ)) = (S : ℚ) := by push_cast [S]; rfl
    have h2S_q : 2 * (S : ℚ) = (lam : ℚ) * (q : ℚ) + (r : ℚ) := by exact_mod_cast hS
    have hlam_q : (lam : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hlam_pos.ne'
    have hn_q : (n : ℚ) = (lam : ℚ) := by exact_mod_cast hlam_eq.symm
    rw [hsum, hn_q]
    calc
      2 / (lam : ℚ) * (S : ℚ) - (ξ j : ℚ)
        = (2 * (S : ℚ)) / (lam : ℚ) - (ξ j : ℚ) := by ring
      _ = ((lam : ℚ) * (q : ℚ) + (r : ℚ)) / (lam : ℚ) - (ξ j : ℚ) := by rw [h2S_q]
      _ = ((q - ξ j : ℤ) : ℚ) + (r : ℚ) / (lam : ℚ) := by
            field_simp; push_cast; ring

/-- Symmetric pair average under `S_n`: for `ν = reflectionAction ℂ n μ`,
`(ν j + ν k) / 2 = (1 / λ) • (∑ l, μ l) - (μ j + μ k) / 2` when `n = 2λ` is even. -/
theorem even_pair_avg_reflection {M : Type*} [AddCommGroup M] [Module ℂ M] {n : ℕ}
    (hn : Even n) (μ : Fin n → M) (j k : Fin n) :
    (1 / 2 : ℂ) • (reflectionAction ℂ n μ j + reflectionAction ℂ n μ k) =
      (1 / (cycleNumber n : ℂ)) • (∑ l : Fin n, μ l) - (1 / 2 : ℂ) • (μ j + μ k) := by
  have hn_eq : (n : ℂ) = 2 * (cycleNumber n : ℂ) := by
    exact_mod_cast (two_mul_cycleNumber_of_even hn).symm
  simp only [reflectionAction_apply, hn_eq]
  by_cases h0 : (cycleNumber n : ℂ) = 0
  · simp [h0, smul_add]
    abel
  · have h2 : (2 / (2 * (cycleNumber n : ℂ))) = (1 / (cycleNumber n : ℂ)) := by field_simp
    rw [h2, smul_add, smul_sub, smul_sub, smul_smul]
    have hhalf : (1 / 2 : ℂ) * (1 / (cycleNumber n : ℂ)) +
        (1 / 2 : ℂ) * (1 / (cycleNumber n : ℂ)) = 1 / (cycleNumber n : ℂ) := by ring
    calc
      ((1 / 2 : ℂ) * (1 / (cycleNumber n : ℂ))) • (∑ l, μ l) - (1 / 2 : ℂ) • μ j +
          (((1 / 2 : ℂ) * (1 / (cycleNumber n : ℂ))) • (∑ l, μ l) - (1 / 2 : ℂ) • μ k)
        = (((1 / 2 : ℂ) * (1 / (cycleNumber n : ℂ)) +
            (1 / 2 : ℂ) * (1 / (cycleNumber n : ℂ))) • (∑ l, μ l)) -
            ((1 / 2 : ℂ) • μ j + (1 / 2 : ℂ) • μ k) := by
              rw [add_smul]; abel
      _ = (1 / (cycleNumber n : ℂ)) • (∑ l, μ l) - (1 / 2 : ℂ) • (μ j + μ k) := by
            rw [hhalf, smul_add]

/-- Antisymmetric pair half-difference under `S_n`:
`(ν j - ν k) / 2 = - (μ j - μ k) / 2`. -/
theorem even_pair_half_diff_reflection {M : Type*} [AddCommGroup M] [Module ℂ M] (n : ℕ)
    (μ : Fin n → M) (j k : Fin n) :
    (1 / 2 : ℂ) • (reflectionAction ℂ n μ j - reflectionAction ℂ n μ k) =
      -((1 / 2 : ℂ) • (μ j - μ k)) := by
  simp only [reflectionAction_apply]
  have h : ((2 / (n : ℂ)) • ∑ k_1, μ k_1 - μ j) - ((2 / (n : ℂ)) • ∑ k_1, μ k_1 - μ k) =
      -(μ j - μ k) := by abel
  rw [h, smul_neg]

end CycleNumber

/-! ### Canonical Theta-Function Bridges and Rational Characteristics -/

section ThetaBridges

/-- Standard representative in `{0, 1/λ, ..., (λ - 1)/λ}^g ⊂ ℂ^g` of a `ZMod λ`-valued genus-`g`
characteristic vector `m : Fin g → ZMod lam`. -/
noncomputable def ratCharVec {g : ℕ} (lam : ℕ) (m : Fin g → ZMod lam) : Fin g → ℂ :=
  fun i ↦ ((m i).val : ℂ) / (lam : ℂ)

/-- Unfolding identity for `ratCharVec`. -/
theorem ratCharVec_def {g : ℕ} (lam : ℕ) (m : Fin g → ZMod lam) :
    ratCharVec lam m = fun i ↦ ((m i).val : ℂ) / (lam : ℂ) := by rfl

@[simp, grind =]
lemma ratCharVec_apply {g : ℕ} (lam : ℕ) (m : Fin g → ZMod lam) (i : Fin g) :
    ratCharVec lam m i = ((m i).val : ℂ) / (lam : ℂ) := by rfl

@[simp]
lemma ratCharVec_zero {g : ℕ} (lam : ℕ) :
    ratCharVec lam (0 : Fin g → ZMod lam) = 0 := by
  ext i
  simp [ratCharVec_apply]

/-- Series expansion of `AlgebraicGeometry.thetaChar g τ (riemannTheta g τ) μ' μ'' z` in the
normalized complex exponential `cexpTwoPiI`. -/
theorem thetaChar_riemannTheta_eq_cexpTwoPiI_tsum (g : ℕ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSiegelUpperHalf)
    (μ' μ'' z : Fin g → ℂ) :
    AlgebraicGeometry.thetaChar g τ (AlgebraicGeometry.riemannTheta g τ) μ' μ'' z =
      ∑' ξ : Fin g → ℤ,
        cexpTwoPiI
          ((1 / 2 : ℂ) * AlgebraicGeometry.quadOmega g τ (fun i ↦ (ξ i : ℂ) + μ' i) +
            AlgebraicGeometry.complexDot g (fun i ↦ (ξ i : ℂ) + μ' i) (z + μ'')) := by
  rw [AlgebraicGeometry.thetaChar_riemannTheta_eq_tsum g hτ]
  congr 1; ext ξ
  rw [cexpTwoPiI_apply]
  congr 1
  ring

/-- A `1 × 1` complex matrix `Matrix.of fun _ _ ↦ τ` belongs to the Siegel upper half-space if and
only if `0 < τ.im`. -/
theorem isSiegelUpperHalf_one_iff (τ : ℂ) :
    (Matrix.of fun _ _ : Fin 1 ↦ τ).IsSiegelUpperHalf ↔ 0 < τ.im := by
  rw [Matrix.isSiegelUpperHalf_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨_, _, hpos⟩
    have h := hpos (fun _ ↦ 1) (fun h0 ↦ by have := congrFun h0 0; norm_num at this)
    simpa [dotProduct, Matrix.mulVec] using h
  · intro hτ
    refine ⟨?_, ?_, ?_⟩
    · ext i j; simp
    · ext i j; simp
    · intro x hx
      have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by fin_cases i; exact h0)
      simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Matrix.of_apply,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      nlinarith [mul_self_pos.mpr hx0]

/-- One-dimensional series expansion of the genus-`1` Riemann theta function with characteristic
`(μ', μ'')` over `n : ℤ`. -/
theorem thetaChar_one_eq_cexpTwoPiI_tsum {τ : ℂ} (hτ : 0 < τ.im) (μ' μ'' z : ℂ) :
    AlgebraicGeometry.thetaChar 1 (Matrix.of fun _ _ ↦ τ)
        (AlgebraicGeometry.riemannTheta 1 (Matrix.of fun _ _ ↦ τ))
        (fun _ ↦ μ') (fun _ ↦ μ'') (fun _ ↦ z) =
      ∑' n : ℤ, cexpTwoPiI ((1 / 2 : ℂ) * (n + μ') ^ 2 * τ + (n + μ') * (z + μ'')) := by
  rw [thetaChar_riemannTheta_eq_cexpTwoPiI_tsum 1 ((isSiegelUpperHalf_one_iff τ).mpr hτ)]
  let e : (Fin 1 → ℤ) ≃ ℤ :=
    { toFun := fun f ↦ f 0
      invFun := fun n _ ↦ n
      left_inv := fun f ↦ funext fun i ↦ by fin_cases i; rfl
      right_inv := fun _ ↦ rfl }
  rw [← e.tsum_eq]
  congr 1; ext n
  simp only [e, Equiv.coe_fn_mk, AlgebraicGeometry.quadOmega_apply,
    AlgebraicGeometry.bilinOmega_apply, AlgebraicGeometry.complexDot_apply, Matrix.mulVec,
    dotProduct, Matrix.of_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Pi.add_apply]
  congr 1
  ring

/-- The genus-`1` Riemann theta function equals Mathlib's `jacobiTheta₂`. -/
theorem riemannTheta_one_eq_jacobiTheta₂ (z τ : ℂ) :
    AlgebraicGeometry.riemannTheta 1 (Matrix.of fun _ _ ↦ τ) (fun _ ↦ z) = jacobiTheta₂ z τ := by
  rw [AlgebraicGeometry.riemannTheta_def, jacobiTheta₂]
  let e : (Fin 1 → ℤ) ≃ ℤ :=
    { toFun := fun f ↦ f 0
      invFun := fun n _ ↦ n
      left_inv := fun f ↦ funext fun i ↦ by fin_cases i; rfl
      right_inv := fun _ ↦ rfl }
  rw [← e.tsum_eq]
  congr 1; ext n
  change AlgebraicGeometry.riemannThetaTerm 1 (Matrix.of fun _ _ ↦ τ) (fun _ ↦ z) n =
    jacobiTheta₂_term (n 0) z τ
  simp only [AlgebraicGeometry.riemannThetaTerm_apply, AlgebraicGeometry.quadOmega_apply,
    AlgebraicGeometry.bilinOmega_apply, AlgebraicGeometry.complexDot_apply, Matrix.mulVec,
    dotProduct, Matrix.of_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    jacobiTheta₂_term]
  congr 1
  ring

/-- Genus-`1` theta function with characteristic `(μ', μ'')` expressed via `jacobiTheta₂`. -/
theorem thetaChar_one_eq_jacobiTheta₂ (μ' μ'' z τ : ℂ) :
    AlgebraicGeometry.thetaChar 1 (Matrix.of fun _ _ ↦ τ)
        (AlgebraicGeometry.riemannTheta 1 (Matrix.of fun _ _ ↦ τ))
        (fun _ ↦ μ') (fun _ ↦ μ'') (fun _ ↦ z) =
      Complex.exp ((Real.pi : ℂ) * Complex.I * τ * μ' ^ 2 +
          2 * (Real.pi : ℂ) * Complex.I * μ' * (z + μ'')) *
        jacobiTheta₂ (z + μ' * τ + μ'') τ := by
  rw [AlgebraicGeometry.thetaChar_apply, ← riemannTheta_one_eq_jacobiTheta₂]
  have harg : (fun _ : Fin 1 ↦ z) +
      AlgebraicGeometry.latticePoint 1 (Matrix.of fun _ _ ↦ τ) (fun _ ↦ μ') (fun _ ↦ μ'') =
      fun _ ↦ z + μ' * τ + μ'' := by
    ext i
    simp [AlgebraicGeometry.latticePoint_apply, Matrix.mulVec, dotProduct]
    ring
  rw [harg]
  congr 2
  simp [AlgebraicGeometry.quadOmega_apply, AlgebraicGeometry.bilinOmega_apply,
    AlgebraicGeometry.complexDot_apply, Matrix.mulVec, dotProduct]
  ring

end ThetaBridges

end Papers.arxiv_2412_06076
