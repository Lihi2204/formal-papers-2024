module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared L. Aurentz, Vassilis Kalantzis,
   Yousef Saad, "Cucheb: A GPU implementation of the filtered Lanczos procedure",
   arXiv:2409.15053, https://arxiv.org/abs/2409.15053, DOI:
   https://doi.org/10.1016/j.cpc.2017.06.016. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Vectorized Clenshaw Recurrence and Matrix-Vector Complexity for Chebyshev Filter Polynomials

Algebraic and matrix-free theory of Clenshaw's downward Chebyshev recurrence `[Cle1955]` for
evaluating truncated first-kind Chebyshev expansions
`p_m(z) = ∑ i ∈ Finset.range (m + 1), c i • T_i(z)`, together with single-vector (`A *ᵥ u`),
column-parallel block (`A * U`), and matrix-vector-product-instrumented recurrences underlying the
filtered Lanczos procedure (FLP).

## Main declarations

- **General algebra and scalar Clenshaw recurrences**:
  - `Papers.arxiv_2409_15053.clenshawAux`, `Papers.arxiv_2409_15053.clenshawEval`,
    `Papers.arxiv_2409_15053.clenshawEval_def`,
    `Papers.arxiv_2409_15053.clenshawEval_eq_add_mul_sub`.
  - `Papers.arxiv_2409_15053.clenshawEval_zero`, `Papers.arxiv_2409_15053.clenshawEval_one`,
    `Papers.arxiv_2409_15053.clenshawEval_two`.
  - `Papers.arxiv_2409_15053.clenshawEval_eq_aeval_sum_chebyshevT`: downward Clenshaw evaluation
    over any `R`-algebra `E` agrees with
    `Polynomial.aeval a (∑ i ∈ Finset.range (m + 1), c i • T R i)`.
  - `Papers.arxiv_2409_15053.clenshawEval_zero_coeff`,
    `Papers.arxiv_2409_15053.clenshawEval_add_coeff`,
    `Papers.arxiv_2409_15053.clenshawEval_smul_coeff`,
    `Papers.arxiv_2409_15053.clenshawEval_sub_coeff`,
    `Papers.arxiv_2409_15053.clenshawEval_neg_coeff`, `Papers.arxiv_2409_15053.map_clenshawAux`,
    `Papers.arxiv_2409_15053.map_clenshawEval`.
  - `Papers.arxiv_2409_15053.clenshawScalar`,
    `Papers.arxiv_2409_15053.clenshawScalar_eq_eval_sum_chebyshevT`,
    `Papers.arxiv_2409_15053.map_clenshawScalar`.
- **Matrix-free single-vector and column-parallel block Clenshaw evaluation**:
  - `Papers.arxiv_2409_15053.vecClenshawAux`, `Papers.arxiv_2409_15053.vecClenshaw`,
    `Papers.arxiv_2409_15053.vecClenshaw_def`, `Papers.arxiv_2409_15053.vecClenshaw_of_one_le`,
    `Papers.arxiv_2409_15053.vecClenshaw_eq_clenshawEval_mulVec`,
    `Papers.arxiv_2409_15053.vecClenshaw_eq_aeval_mulVec`,
    `Papers.arxiv_2409_15053.map_vecClenshaw`.
  - `Papers.arxiv_2409_15053.blockClenshawAux`, `Papers.arxiv_2409_15053.blockClenshaw`,
    `Papers.arxiv_2409_15053.blockClenshaw_def`,
    `Papers.arxiv_2409_15053.blockClenshaw_of_one_le`,
    `Papers.arxiv_2409_15053.col_blockClenshaw`, `Papers.arxiv_2409_15053.blockClenshaw_mulVec`,
    `Papers.arxiv_2409_15053.blockClenshaw_mul`,
    `Papers.arxiv_2409_15053.blockClenshaw_eq_clenshawEval_mul`,
    `Papers.arxiv_2409_15053.blockClenshaw_eq_aeval_mul`,
    `Papers.arxiv_2409_15053.map_blockClenshaw`.
- **Instrumented matrix-vector product counting (`MV = r * m * iters`) and concrete witness**:
  - `Papers.arxiv_2409_15053.countedMulVec`, `Papers.arxiv_2409_15053.vecClenshawAuxWithCount`,
    `Papers.arxiv_2409_15053.vecClenshawWithCount`,
    `Papers.arxiv_2409_15053.vecClenshawWithCount_fst`,
    `Papers.arxiv_2409_15053.vecClenshawWithCount_snd`.
  - `Papers.arxiv_2409_15053.countedBlockMul`,
    `Papers.arxiv_2409_15053.blockClenshawAuxWithCount`,
    `Papers.arxiv_2409_15053.blockClenshawWithCount`,
    `Papers.arxiv_2409_15053.blockClenshawWithCount_fst`,
    `Papers.arxiv_2409_15053.blockClenshawWithCount_snd`.
  - `Papers.arxiv_2409_15053.flpTotalMatVecs`, `Papers.arxiv_2409_15053.flpIteratedWithCount`,
    `Papers.arxiv_2409_15053.flpIteratedWithCount_snd`,
    `Papers.arxiv_2409_15053.sum_blockClenshawWithCount_snd`.
  - `Papers.arxiv_2409_15053.fin_three_symm_blockClenshaw_witness`: concrete `Fin 3 × Fin 3` real
    symmetric tridiagonal matrix and orthonormal `Fin 3 × Fin 2` starting block verifying
    `blockClenshaw`, `blockClenshawWithCount`, and `flpIteratedWithCount` at degree `m = 2` and
    block size `r = 2`.

## Source correspondence

- `intro_paper.tex`:
  - Section 2, Subsection 2.2 (lines 344–390, Eq. (7), and lines 417–422): first-kind Chebyshev
    recurrence, vectorized Clenshaw evaluation of `p(A)` on vectors and blocks, column-level
    parallelism (`Papers.arxiv_2409_15053.col_blockClenshaw`), and closed real-arithmetic execution
    when Chebyshev coefficients are real (`Papers.arxiv_2409_15053.clenshawScalar`,
    `Papers.arxiv_2409_15053.map_vecClenshaw`, `Papers.arxiv_2409_15053.map_blockClenshaw`).
  - Section 4, Subsection 4.1 (lines 848–851, Table 2):
    exact matrix-vector product count `MV = r * m * iters` across `iters` filtered Lanczos
    iterations of block size `r` and filter degree `m` (`Papers.arxiv_2409_15053.flpTotalMatVecs`,
    `Papers.arxiv_2409_15053.blockClenshawWithCount_snd`,
    `Papers.arxiv_2409_15053.flpIteratedWithCount_snd`).
-/

@[expose] public section

namespace Papers.arxiv_2409_15053

open Polynomial
open scoped Matrix

/-! ### General algebra Clenshaw recurrence -/

section AlgebraClenshaw

variable {R E : Type*} [CommRing R] [Ring E] [Algebra R E]

/-- Downward Clenshaw pair recurrence over an `R`-algebra `E`: starting from a state pair
`p = (u_{k+1}, u_{k+2}) : E × E`, `clenshawAux c a k p` executes `k` downward steps
`(u, w) ↦ (algebraMap R E (c j) + 2 • (a * u) - w, u)` for `j = k, k - 1, …, 1`,
returning `(u_1, u_2)`. -/
def clenshawAux (c : ℕ → R) (a : E) : ℕ → E × E → E × E
  | 0, p => p
  | k + 1, p => clenshawAux c a k (algebraMap R E (c (k + 1)) + 2 • (a * p.1) - p.2, p.1)

@[simp, grind =]
theorem clenshawAux_zero (c : ℕ → R) (a : E) (p : E × E) : clenshawAux c a 0 p = p := rfl

@[simp, grind =]
theorem clenshawAux_succ (c : ℕ → R) (a : E) (k : ℕ) (p : E × E) :
    clenshawAux c a (k + 1) p =
      clenshawAux c a k (algebraMap R E (c (k + 1)) + 2 • (a * p.1) - p.2, p.1) := rfl

/-- Clenshaw's downward evaluation of the degree-`m` first-kind Chebyshev expansion
`∑ i ∈ Finset.range (m + 1), c i • T_i` at `a : E` in an `R`-algebra `E`.
At `m = 0` it returns `algebraMap R E (c 0)`; for `m ≥ 1` it initializes
`(u_{m+1}, u_{m+2}) = (0, 0)`, iterates
`u_k = algebraMap R E (c k) + 2 • (a * u_{k+1}) - u_{k+2}` downward for `1 ≤ k ≤ m`,
and finishes with `algebraMap R E (c 0) + a * u_1 - u_2`. -/
def clenshawEval : ℕ → (ℕ → R) → E → E
  | 0, c, _ => algebraMap R E (c 0)
  | m + 1, c, a =>
    let p := clenshawAux c a (m + 1) (0, 0)
    algebraMap R E (c 0) + a * p.1 - p.2

/-- Explicit match characterization of `FilteredLanczos.clenshawEval`. -/
theorem clenshawEval_def (m : ℕ) (c : ℕ → R) (a : E) :
    clenshawEval m c a =
      match m with
      | 0 => algebraMap R E (c 0)
      | m + 1 =>
        let p := clenshawAux c a (m + 1) (0, 0)
        algebraMap R E (c 0) + a * p.1 - p.2 := by
  cases m <;> rfl

@[simp, grind =]
theorem clenshawEval_zero (c : ℕ → R) (a : E) :
    clenshawEval 0 c a = algebraMap R E (c 0) := rfl

/-- Step expansion of `FilteredLanczos.clenshawEval` at positive degree `m + 1`. -/
theorem clenshawEval_succ (m : ℕ) (c : ℕ → R) (a : E) :
    clenshawEval (m + 1) c a =
      algebraMap R E (c 0) + a * (clenshawAux c a (m + 1) (0, 0)).1 -
        (clenshawAux c a (m + 1) (0, 0)).2 := rfl

/-- Unified formula expressing `clenshawEval m c a` via `clenshawAux c a m (0, 0)` for every
degree `m : ℕ` (including `m = 0`). -/
theorem clenshawEval_eq_add_mul_sub (m : ℕ) (c : ℕ → R) (a : E) :
    clenshawEval m c a =
      algebraMap R E (c 0) + a * (clenshawAux c a m (0, 0)).1 -
        (clenshawAux c a m (0, 0)).2 := by
  cases m with
  | zero => simp
  | succ m => rfl

/-- Telescoping Chebyshev invariant for downward Clenshaw steps at level `j`. -/
private noncomputable def clenshawInvariant (c : ℕ → R) (a : E) (j : ℕ) (p : E × E) : E :=
  aeval a (∑ i ∈ Finset.range (j + 1), c i • Polynomial.Chebyshev.T R i) +
    aeval a (Polynomial.Chebyshev.T R (j + 1 : ℕ)) * p.1 -
    aeval a (Polynomial.Chebyshev.T R (j : ℕ)) * p.2

private lemma clenshawInvariant_step (c : ℕ → R) (a : E) (j : ℕ) (p : E × E) :
    clenshawInvariant c a j (algebraMap R E (c (j + 1)) + 2 • (a * p.1) - p.2, p.1) =
      clenshawInvariant c a (j + 1) p := by
  unfold clenshawInvariant
  have hrec : aeval a (Polynomial.Chebyshev.T R (j + 2 : ℕ)) =
      2 • (aeval a (Polynomial.Chebyshev.T R (j + 1 : ℕ)) * a) -
        aeval a (Polynomial.Chebyshev.T R (j : ℕ)) := by
    have hT := congr_arg (aeval a) (Polynomial.Chebyshev.T_add_two R j)
    have hcomm : a * aeval a (Polynomial.Chebyshev.T R ((j : ℤ) + 1)) =
        aeval a (Polynomial.Chebyshev.T R ((j : ℤ) + 1)) * a := by
      simpa using congr_arg (aeval a) (mul_comm X (Polynomial.Chebyshev.T R ((j : ℤ) + 1)))
    push_cast at hT ⊢
    rw [map_sub, map_mul, map_mul, map_ofNat, aeval_X, mul_assoc, hcomm, ← mul_assoc,
      two_mul, add_mul, ← two_nsmul] at hT
    exact hT
  have halg : aeval a (Polynomial.Chebyshev.T R (j + 1 : ℕ)) * algebraMap R E (c (j + 1)) =
      c (j + 1) • aeval a (Polynomial.Chebyshev.T R (j + 1 : ℕ)) := by
    rw [← Algebra.commutes, Algebra.smul_def]
  dsimp only
  nth_rw 2 [Finset.sum_range_succ]
  rw [map_add, map_smul, show (j + 1 + 1 : ℕ) = j + 2 from rfl, hrec]
  simp only [two_nsmul]
  rw [mul_sub, mul_add, mul_add, halg, ← mul_assoc, sub_mul, add_mul]
  abel

private lemma clenshawInvariant_clenshawAux (c : ℕ → R) (a : E) (k : ℕ) (p : E × E) :
    clenshawInvariant c a 0 (clenshawAux c a k p) = clenshawInvariant c a k p := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [clenshawAux_succ, ih, clenshawInvariant_step]

/-- **Main Clenshaw correctness theorem**: over any commutative ring `R` and `R`-algebra `E`,
downward Clenshaw evaluation of degree `m` with coefficients `c` at `a : E` equals
`Polynomial.aeval a (∑ i ∈ Finset.range (m + 1), c i • Polynomial.Chebyshev.T R i)`. -/
theorem clenshawEval_eq_aeval_sum_chebyshevT (m : ℕ) (c : ℕ → R) (a : E) :
    clenshawEval m c a =
      aeval a (∑ i ∈ Finset.range (m + 1), c i • Polynomial.Chebyshev.T R i) := by
  have hinv := clenshawInvariant_clenshawAux c a m (0, 0)
  unfold clenshawInvariant at hinv
  dsimp only at hinv
  rw [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, Polynomial.Chebyshev.T_zero,
    map_smul, map_one, Algebra.smul_def (c 0) (1 : E), mul_one,
    show (0 + 1 : ℕ) = 1 from rfl, Nat.cast_one, Polynomial.Chebyshev.T_one, aeval_X,
    one_mul, mul_zero, mul_zero, add_zero, sub_zero] at hinv
  rw [clenshawEval_eq_add_mul_sub, hinv]

@[simp, grind =]
theorem clenshawEval_one (c : ℕ → R) (a : E) :
    clenshawEval 1 c a = algebraMap R E (c 0) + c 1 • a := by
  rw [clenshawEval_eq_aeval_sum_chebyshevT, Finset.sum_range_succ, Finset.range_one,
    Finset.sum_singleton]
  simp [Algebra.smul_def]

@[simp, grind =]
theorem clenshawEval_two (c : ℕ → R) (a : E) :
    clenshawEval 2 c a =
      algebraMap R E (c 0) + c 1 • a + c 2 • (2 • a ^ 2 - 1) := by
  rw [clenshawEval_eq_aeval_sum_chebyshevT, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.range_one, Finset.sum_singleton]
  simp only [Nat.cast_zero, Polynomial.Chebyshev.T_zero, Nat.cast_one, Polynomial.Chebyshev.T_one,
    Nat.cast_ofNat, Polynomial.Chebyshev.T_two, map_add, map_smul, map_one, aeval_X, map_sub,
    map_mul, map_ofNat, map_pow]
  have htwo : (2 : E) * a ^ 2 = 2 • a ^ 2 := by rw [two_mul, two_nsmul]
  rw [htwo, Algebra.smul_def (c 0) (1 : E), mul_one]

@[simp, grind =]
theorem clenshawEval_zero_coeff (m : ℕ) (a : E) : clenshawEval m (0 : ℕ → R) a = 0 := by
  simp [clenshawEval_eq_aeval_sum_chebyshevT]

/-- Additivity of `FilteredLanczos.clenshawEval` in the Chebyshev coefficient sequence `c`. -/
theorem clenshawEval_add_coeff (m : ℕ) (c d : ℕ → R) (a : E) :
    clenshawEval m (c + d) a = clenshawEval m c a + clenshawEval m d a := by
  simp [clenshawEval_eq_aeval_sum_chebyshevT, add_smul, Finset.sum_add_distrib]

/-- Scalar-linearity of `FilteredLanczos.clenshawEval` in the Chebyshev coefficient sequence `c`. -/
theorem clenshawEval_smul_coeff (m : ℕ) (r : R) (c : ℕ → R) (a : E) :
    clenshawEval m (r • c) a = r • clenshawEval m c a := by
  simp [clenshawEval_eq_aeval_sum_chebyshevT, mul_smul, ← Finset.smul_sum]

/-- Negation compatibility of `FilteredLanczos.clenshawEval` in the coefficient sequence `c`. -/
theorem clenshawEval_neg_coeff (m : ℕ) (c : ℕ → R) (a : E) :
    clenshawEval m (-c) a = -clenshawEval m c a := by
  simp [clenshawEval_eq_aeval_sum_chebyshevT, neg_smul, Finset.sum_neg_distrib]

/-- Subtraction compatibility of `FilteredLanczos.clenshawEval` in the coefficient sequence `c`. -/
theorem clenshawEval_sub_coeff (m : ℕ) (c d : ℕ → R) (a : E) :
    clenshawEval m (c - d) a = clenshawEval m c a - clenshawEval m d a := by
  rw [sub_eq_add_neg, clenshawEval_add_coeff, clenshawEval_neg_coeff, sub_eq_add_neg]

/-- Compatibility of `FilteredLanczos.clenshawAux` with `R`-algebra homomorphisms. -/
theorem map_clenshawAux {F : Type*} [Ring F] [Algebra R F] (φ : E →ₐ[R] F)
    (c : ℕ → R) (a : E) (k : ℕ) (p : E × E) :
    (φ (clenshawAux c a k p).1, φ (clenshawAux c a k p).2) =
      clenshawAux c (φ a) k (φ p.1, φ p.2) := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih => rw [clenshawAux_succ, clenshawAux_succ, ih]; simp [φ.commutes, map_ofNat]

/-- Compatibility of `FilteredLanczos.clenshawEval` with `R`-algebra homomorphisms. -/
theorem map_clenshawEval {F : Type*} [Ring F] [Algebra R F] (φ : E →ₐ[R] F)
    (m : ℕ) (c : ℕ → R) (a : E) :
    φ (clenshawEval m c a) = clenshawEval m c (φ a) := by
  rw [clenshawEval_eq_aeval_sum_chebyshevT, clenshawEval_eq_aeval_sum_chebyshevT,
    aeval_algHom_apply]

end AlgebraClenshaw

section ScalarClenshaw

variable {R : Type*} [CommRing R]

/-- Scalar Clenshaw evaluation of a degree-`m` first-kind Chebyshev expansion in a commutative
ring `R` (specializing cleanly to `ℝ` so Clenshaw runs purely in real arithmetic whenever the
Chebyshev coefficients are real). -/
def clenshawScalar (m : ℕ) (c : ℕ → R) (x : R) : R :=
  clenshawEval m c x

/-- Definitional bridge from `FilteredLanczos.clenshawScalar` to `FilteredLanczos.clenshawEval`. -/
theorem clenshawScalar_def (m : ℕ) (c : ℕ → R) (x : R) :
    clenshawScalar m c x = clenshawEval m c x := rfl

@[simp, grind =]
theorem clenshawScalar_zero (c : ℕ → R) (x : R) : clenshawScalar 0 c x = c 0 := by
  simp [clenshawScalar_def]

@[simp, grind =]
theorem clenshawScalar_one (c : ℕ → R) (x : R) : clenshawScalar 1 c x = c 0 + c 1 * x := by
  simp [clenshawScalar_def]

@[simp, grind =]
theorem clenshawScalar_two (c : ℕ → R) (x : R) :
    clenshawScalar 2 c x = c 0 + c 1 * x + c 2 * (2 * x ^ 2 - 1) := by
  simp [clenshawScalar_def, two_mul]

/-- **Scalar Clenshaw correctness theorem**: `clenshawScalar m c x` equals polynomial evaluation of
`∑ i ∈ Finset.range (m + 1), c i • Polynomial.Chebyshev.T R i` at `x`. -/
theorem clenshawScalar_eq_eval_sum_chebyshevT (m : ℕ) (c : ℕ → R) (x : R) :
    clenshawScalar m c x =
      (∑ i ∈ Finset.range (m + 1), c i • Polynomial.Chebyshev.T R i).eval x := by
  rw [clenshawScalar_def, clenshawEval_eq_aeval_sum_chebyshevT, coe_aeval_eq_eval]

/-- Ring-homomorphism compatibility of scalar Clenshaw evaluation: pushing `clenshawScalar` along
any ring homomorphism `f : R →+* S` (such as `ℝ →+* ℂ`) agrees with running Clenshaw in `S`,
confirming that real Chebyshev coefficients require no non-real intermediate arithmetic. -/
theorem map_clenshawScalar {S : Type*} [CommRing S] (f : R →+* S)
    (m : ℕ) (c : ℕ → R) (x : R) :
    f (clenshawScalar m c x) = clenshawScalar m (fun i ↦ f (c i)) (f x) := by
  rw [clenshawScalar_eq_eval_sum_chebyshevT, clenshawScalar_eq_eval_sum_chebyshevT,
    ← Polynomial.eval_map_apply]
  congr 1
  rw [Polynomial.map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul, Polynomial.map_mul, map_C,
    Polynomial.Chebyshev.map_T]

end ScalarClenshaw

/-! ### Matrix-free single-vector and parallel block Clenshaw evaluation -/

section VectorClenshaw

variable {n R : Type*} [Fintype n] [CommRing R]

/-- Matrix-free downward vector Clenshaw loop: starting from `p = (u_{k+1}, u_{k+2})`, executes `k`
steps `(u, w) ↦ (c j • v + (2 : R) • (A *ᵥ u) - w, u)` using only vector additions, scalar
multiplications, and matrix-vector products `A *ᵥ ·`. -/
def vecClenshawAux (c : ℕ → R) (A : Matrix n n R) (v : n → R) :
    ℕ → (n → R) × (n → R) → (n → R) × (n → R)
  | 0, p => p
  | k + 1, p => vecClenshawAux c A v k (c (k + 1) • v + (2 : R) • (A *ᵥ p.1) - p.2, p.1)

@[simp, grind =]
theorem vecClenshawAux_zero (c : ℕ → R) (A : Matrix n n R) (v : n → R)
    (p : (n → R) × (n → R)) :
    vecClenshawAux c A v 0 p = p := rfl

@[simp, grind =]
theorem vecClenshawAux_succ (c : ℕ → R) (A : Matrix n n R) (v : n → R)
    (k : ℕ) (p : (n → R) × (n → R)) :
    vecClenshawAux c A v (k + 1) p =
      vecClenshawAux c A v k (c (k + 1) • v + (2 : R) • (A *ᵥ p.1) - p.2, p.1) := rfl

/-- Matrix-free single-vector Clenshaw evaluation of `p_m(A) *ᵥ v`: returns `c 0 • v` at `m = 0`,
and for `m ≥ 1` initializes `(u_m, u_{m+1}) = (c m • v, 0)` (avoiding any wasted `mulVec` on `0`),
executes `m - 1` downward steps, and finishes with `c 0 • v + A *ᵥ u_1 - u_2`. -/
def vecClenshaw : ℕ → (ℕ → R) → Matrix n n R → (n → R) → (n → R)
  | 0, c, _, v => c 0 • v
  | m + 1, c, A, v =>
    let p := vecClenshawAux c A v m (c (m + 1) • v, 0)
    c 0 • v + A *ᵥ p.1 - p.2

/-- Explicit match characterization of `FilteredLanczos.vecClenshaw`. -/
theorem vecClenshaw_def (m : ℕ) (c : ℕ → R) (A : Matrix n n R) (v : n → R) :
    vecClenshaw m c A v =
      match m with
      | 0 => c 0 • v
      | m + 1 =>
        let p := vecClenshawAux c A v m (c (m + 1) • v, 0)
        c 0 • v + A *ᵥ p.1 - p.2 := by
  cases m <;> rfl

@[simp, grind =]
theorem vecClenshaw_zero (c : ℕ → R) (A : Matrix n n R) (v : n → R) :
    vecClenshaw 0 c A v = c 0 • v := rfl

/-- Step expansion of `FilteredLanczos.vecClenshaw` at positive degree `m + 1`. -/
theorem vecClenshaw_succ (m : ℕ) (c : ℕ → R) (A : Matrix n n R) (v : n → R) :
    vecClenshaw (m + 1) c A v =
      c 0 • v + A *ᵥ (vecClenshawAux c A v m (c (m + 1) • v, 0)).1 -
        (vecClenshawAux c A v m (c (m + 1) • v, 0)).2 := rfl

/-- Guarded positive-degree unfolding of `FilteredLanczos.vecClenshaw` in terms of `m - 1`
downward steps initialized at `(c m • v, 0)`. -/
theorem vecClenshaw_of_one_le {m : ℕ} (hm : 1 ≤ m) (c : ℕ → R) (A : Matrix n n R) (v : n → R) :
    vecClenshaw m c A v =
      c 0 • v + A *ᵥ (vecClenshawAux c A v (m - 1) (c m • v, 0)).1 -
        (vecClenshawAux c A v (m - 1) (c m • v, 0)).2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm; rfl

@[simp, grind =]
theorem vecClenshaw_one (c : ℕ → R) (A : Matrix n n R) (v : n → R) :
    vecClenshaw 1 c A v = c 0 • v + A *ᵥ (c 1 • v) := by simp [vecClenshaw_succ]

@[simp, grind =]
theorem vecClenshaw_two (c : ℕ → R) (A : Matrix n n R) (v : n → R) :
    vecClenshaw 2 c A v =
      c 0 • v + A *ᵥ (c 1 • v + (2 : R) • (A *ᵥ (c 2 • v))) - c 2 • v := by
  simp [vecClenshaw_succ]

/-- Ring-homomorphism compatibility of `FilteredLanczos.vecClenshaw`, showing that real Chebyshev
coefficients and real matrix/vector inputs execute entirely in real arithmetic. -/
theorem map_vecClenshaw {S : Type*} [CommRing S] (f : R →+* S)
    (m : ℕ) (c : ℕ → R) (A : Matrix n n R) (v : n → R) :
    f ∘ vecClenshaw m c A v = vecClenshaw m (f ∘ c) (A.map f) (f ∘ v) := by
  have haux : ∀ (k : ℕ) (p : (n → R) × (n → R)),
      (f ∘ (vecClenshawAux c A v k p).1, f ∘ (vecClenshawAux c A v k p).2) =
        vecClenshawAux (f ∘ c) (A.map f) (f ∘ v) k (f ∘ p.1, f ∘ p.2) := by
    intro k
    induction k with
    | zero => intro p; rfl
    | succ k ih =>
      intro p
      rw [vecClenshawAux_succ, vecClenshawAux_succ,
        ih (c (k + 1) • v + (2 : R) • (A *ᵥ p.1) - p.2, p.1)]
      congr 1; ext i <;> simp [Matrix.mulVec, dotProduct, map_sum, map_ofNat]
  cases m with
  | zero => ext i; simp
  | succ m =>
    have h0 : (f ∘ (0 : n → R)) = 0 := by ext; simp
    have hp := haux m (c (m + 1) • v, 0)
    have hc : (f ∘ (c (m + 1) • v)) = (f ∘ c) (m + 1) • (f ∘ v) := by ext; simp
    rw [h0, hc] at hp
    ext i
    rw [vecClenshaw_succ, vecClenshaw_succ, ← congr_arg Prod.fst hp, ← congr_arg Prod.snd hp]
    simp [Matrix.mulVec, dotProduct, map_sum]

end VectorClenshaw

section VectorClenshawAlgebra

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

private lemma vecClenshawAux_eq_clenshawAux_mulVec (c : ℕ → R) (A : Matrix n n R) (v : n → R)
    (k : ℕ) (P : Matrix n n R × Matrix n n R) :
    vecClenshawAux c A v k (P.1 *ᵥ v, P.2 *ᵥ v) =
      ((clenshawAux c A k P).1 *ᵥ v, (clenshawAux c A k P).2 *ᵥ v) := by
  induction k generalizing P with
  | zero => rfl
  | succ k ih =>
    rw [vecClenshawAux_succ, clenshawAux_succ, ← ih]
    congr 1
    ext i
    · simp [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
        Algebra.algebraMap_eq_smul_one, two_smul]
    · rfl

/-- Bridge from matrix-free `vecClenshaw` to `clenshawEval m c A *ᵥ v`. -/
theorem vecClenshaw_eq_clenshawEval_mulVec (m : ℕ) (c : ℕ → R) (A : Matrix n n R) (v : n → R) :
    vecClenshaw m c A v = clenshawEval m c A *ᵥ v := by
  cases m with
  | zero =>
    simp [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec]
  | succ m =>
    rw [vecClenshaw_succ, clenshawEval_succ, clenshawAux_succ]
    simp only [mul_zero, smul_zero, add_zero, sub_zero]
    let P₀ : Matrix n n R × Matrix n n R := (algebraMap R (Matrix n n R) (c (m + 1)), 0)
    have hP : (c (m + 1) • v, (0 : n → R)) = (P₀.1 *ᵥ v, P₀.2 *ᵥ v) := by
      ext i <;> simp [P₀, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec]
    rw [hP, vecClenshawAux_eq_clenshawAux_mulVec c A v m P₀]
    simp [P₀, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
      Algebra.algebraMap_eq_smul_one]

/-- **Matrix-free single-vector Clenshaw correctness theorem**: `vecClenshaw m c A v` computes
`Polynomial.aeval A (∑ i ∈ Finset.range (m + 1), c i • Polynomial.Chebyshev.T R i) *ᵥ v` using only
matrix-vector products `A *ᵥ ·`. -/
theorem vecClenshaw_eq_aeval_mulVec (m : ℕ) (c : ℕ → R) (A : Matrix n n R) (v : n → R) :
    vecClenshaw m c A v =
      aeval A (∑ i ∈ Finset.range (m + 1), c i • Polynomial.Chebyshev.T R i) *ᵥ v := by
  rw [vecClenshaw_eq_clenshawEval_mulVec, clenshawEval_eq_aeval_sum_chebyshevT]

end VectorClenshawAlgebra

section BlockClenshaw

variable {n r R : Type*} [Fintype n] [CommRing R]

/-- Matrix-free downward block Clenshaw loop: starting from `P = (U_{k+1}, U_{k+2})`, executes `k`
steps `(U, W) ↦ (c j • Q + (2 : R) • (A * U) - W, U)` using only matrix additions, scalar
multiplications, and left multiplications `A * ·`. -/
def blockClenshawAux (c : ℕ → R) (A : Matrix n n R) (Q : Matrix n r R) :
    ℕ → Matrix n r R × Matrix n r R → Matrix n r R × Matrix n r R
  | 0, P => P
  | k + 1, P => blockClenshawAux c A Q k (c (k + 1) • Q + (2 : R) • (A * P.1) - P.2, P.1)

@[simp, grind =]
theorem blockClenshawAux_zero (c : ℕ → R) (A : Matrix n n R) (Q : Matrix n r R)
    (P : Matrix n r R × Matrix n r R) :
    blockClenshawAux c A Q 0 P = P := rfl

@[simp, grind =]
theorem blockClenshawAux_succ (c : ℕ → R) (A : Matrix n n R) (Q : Matrix n r R)
    (k : ℕ) (P : Matrix n r R × Matrix n r R) :
    blockClenshawAux c A Q (k + 1) P =
      blockClenshawAux c A Q k (c (k + 1) • Q + (2 : R) • (A * P.1) - P.2, P.1) := rfl

/-- Vectorized block Clenshaw evaluation of `p_m(A) * Q`: returns `c 0 • Q` at `m = 0`, and for
`m ≥ 1` initializes `(U_m, U_{m+1}) = (c m • Q, 0)`, executes `m - 1` downward block steps using
only `A * U`, and finishes with `c 0 • Q + A * U_1 - U_2`. -/
def blockClenshaw : ℕ → (ℕ → R) → Matrix n n R → Matrix n r R → Matrix n r R
  | 0, c, _, Q => c 0 • Q
  | m + 1, c, A, Q =>
    let P := blockClenshawAux c A Q m (c (m + 1) • Q, 0)
    c 0 • Q + A * P.1 - P.2

/-- Explicit match characterization of `FilteredLanczos.blockClenshaw`. -/
theorem blockClenshaw_def (m : ℕ) (c : ℕ → R) (A : Matrix n n R) (Q : Matrix n r R) :
    blockClenshaw m c A Q =
      match m with
      | 0 => c 0 • Q
      | m + 1 =>
        let P := blockClenshawAux c A Q m (c (m + 1) • Q, 0)
        c 0 • Q + A * P.1 - P.2 := by
  cases m <;> rfl

@[simp, grind =]
theorem blockClenshaw_zero (c : ℕ → R) (A : Matrix n n R) (Q : Matrix n r R) :
    blockClenshaw 0 c A Q = c 0 • Q := rfl

/-- Step expansion of `FilteredLanczos.blockClenshaw` at positive degree `m + 1`. -/
theorem blockClenshaw_succ (m : ℕ) (c : ℕ → R) (A : Matrix n n R) (Q : Matrix n r R) :
    blockClenshaw (m + 1) c A Q =
      c 0 • Q + A * (blockClenshawAux c A Q m (c (m + 1) • Q, 0)).1 -
        (blockClenshawAux c A Q m (c (m + 1) • Q, 0)).2 := rfl

/-- Guarded positive-degree unfolding of `FilteredLanczos.blockClenshaw` in terms of `m - 1`
downward block steps initialized at `(c m • Q, 0)`. -/
theorem blockClenshaw_of_one_le {m : ℕ} (hm : 1 ≤ m) (c : ℕ → R)
    (A : Matrix n n R) (Q : Matrix n r R) :
    blockClenshaw m c A Q =
      c 0 • Q + A * (blockClenshawAux c A Q (m - 1) (c m • Q, 0)).1 -
        (blockClenshawAux c A Q (m - 1) (c m • Q, 0)).2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm; rfl

@[simp, grind =]
theorem blockClenshaw_one (c : ℕ → R) (A : Matrix n n R) (Q : Matrix n r R) :
    blockClenshaw 1 c A Q = c 0 • Q + A * (c 1 • Q) := by simp [blockClenshaw_succ]

@[simp, grind =]
theorem blockClenshaw_two (c : ℕ → R) (A : Matrix n n R) (Q : Matrix n r R) :
    blockClenshaw 2 c A Q =
      c 0 • Q + A * (c 1 • Q + (2 : R) • (A * (c 2 • Q))) - c 2 • Q := by
  simp [blockClenshaw_succ]

private lemma col_blockClenshawAux (c : ℕ → R) (A : Matrix n n R) (Q : Matrix n r R)
    (k : ℕ) (P : Matrix n r R × Matrix n r R) (j : r) :
    (Matrix.col (blockClenshawAux c A Q k P).1 j,
        Matrix.col (blockClenshawAux c A Q k P).2 j) =
      vecClenshawAux c A (Matrix.col Q j) k (Matrix.col P.1 j, Matrix.col P.2 j) := by
  induction k generalizing P with
  | zero => rfl
  | succ k ih => rw [blockClenshawAux_succ, vecClenshawAux_succ, ih]; rfl

/-- **Vectorized column parallelism identity**: each column `j` of `blockClenshaw m c A Q` equals
the independent single-vector Clenshaw evaluation `vecClenshaw m c A (Matrix.col Q j)`. -/
@[simp, grind =]
theorem col_blockClenshaw (m : ℕ) (c : ℕ → R) (A : Matrix n n R) (Q : Matrix n r R) (j : r) :
    Matrix.col (blockClenshaw m c A Q) j = vecClenshaw m c A (Matrix.col Q j) := by
  cases m with
  | zero => rfl
  | succ m =>
    have hcol := col_blockClenshawAux c A Q m (c (m + 1) • Q, 0) j
    have h1 : Matrix.col (blockClenshawAux c A Q m (c (m + 1) • Q, 0)).1 j =
        (vecClenshawAux c A (Matrix.col Q j) m (c (m + 1) • Matrix.col Q j, 0)).1 :=
      congr_arg Prod.fst hcol
    have h2 : Matrix.col (blockClenshawAux c A Q m (c (m + 1) • Q, 0)).2 j =
        (vecClenshawAux c A (Matrix.col Q j) m (c (m + 1) • Matrix.col Q j, 0)).2 :=
      congr_arg Prod.snd hcol
    rw [blockClenshaw_succ, vecClenshaw_succ]
    change c 0 • Matrix.col Q j +
        A *ᵥ Matrix.col (blockClenshawAux c A Q m (c (m + 1) • Q, 0)).1 j -
        Matrix.col (blockClenshawAux c A Q m (c (m + 1) • Q, 0)).2 j = _
    rw [h1, h2]

/-- Right multiplication of `blockClenshaw m c A Q` by an arbitrary coefficient matrix `B` pushes
inside the starting block `Q * B`. -/
theorem blockClenshaw_mul {s : Type*} [Fintype r] (m : ℕ) (c : ℕ → R)
    (A : Matrix n n R) (Q : Matrix n r R) (B : Matrix r s R) :
    blockClenshaw m c A Q * B = blockClenshaw m c A (Q * B) := by
  have haux : ∀ (k : ℕ) (P : Matrix n r R × Matrix n r R),
      ((blockClenshawAux c A Q k P).1 * B, (blockClenshawAux c A Q k P).2 * B) =
        blockClenshawAux c A (Q * B) k (P.1 * B, P.2 * B) := by
    intro k
    induction k with
    | zero => intro P; rfl
    | succ k ih =>
      intro P
      rw [blockClenshawAux_succ, blockClenshawAux_succ,
        ih (c (k + 1) • Q + (2 : R) • (A * P.1) - P.2, P.1)]
      congr 1
      simp [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_assoc]
  cases m with
  | zero => simp
  | succ m =>
    rw [blockClenshaw_succ, blockClenshaw_succ]
    have hP := haux m (c (m + 1) • Q, 0)
    simp only [Matrix.smul_mul, Matrix.zero_mul] at hP
    rw [← congr_arg Prod.fst hP, ← congr_arg Prod.snd hP]
    simp [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_assoc]

/-- Action of `blockClenshaw m c A Q` on a block-combination vector `w : r → R` agrees with
`vecClenshaw m c A (Q *ᵥ w)`. -/
theorem blockClenshaw_mulVec [Fintype r] (m : ℕ) (c : ℕ → R)
    (A : Matrix n n R) (Q : Matrix n r R) (w : r → R) :
    blockClenshaw m c A Q *ᵥ w = vecClenshaw m c A (Q *ᵥ w) := by
  have haux : ∀ (k : ℕ) (P : Matrix n r R × Matrix n r R),
      ((blockClenshawAux c A Q k P).1 *ᵥ w, (blockClenshawAux c A Q k P).2 *ᵥ w) =
        vecClenshawAux c A (Q *ᵥ w) k (P.1 *ᵥ w, P.2 *ᵥ w) := by
    intro k
    induction k with
    | zero => intro P; rfl
    | succ k ih =>
      intro P
      rw [blockClenshawAux_succ, vecClenshawAux_succ,
        ih (c (k + 1) • Q + (2 : R) • (A * P.1) - P.2, P.1)]
      congr 1
      simp [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec]
  cases m with
  | zero => simp [Matrix.smul_mulVec]
  | succ m =>
    rw [blockClenshaw_succ, vecClenshaw_succ]
    have hP := haux m (c (m + 1) • Q, 0)
    simp only [Matrix.smul_mulVec, Matrix.zero_mulVec] at hP
    rw [← congr_arg Prod.fst hP, ← congr_arg Prod.snd hP]
    simp [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec]

/-- Ring-homomorphism compatibility of `FilteredLanczos.blockClenshaw`, confirming that block
Clenshaw executes purely in real arithmetic whenever the Chebyshev coefficients and inputs are
real. -/
theorem map_blockClenshaw {S : Type*} [CommRing S] (f : R →+* S)
    (m : ℕ) (c : ℕ → R) (A : Matrix n n R) (Q : Matrix n r R) :
    (blockClenshaw m c A Q).map f = blockClenshaw m (f ∘ c) (A.map f) (Q.map f) := by
  ext i j
  change (f ∘ Matrix.col (blockClenshaw m c A Q) j) i =
    Matrix.col (blockClenshaw m (f ∘ c) (A.map f) (Q.map f)) j i
  rw [col_blockClenshaw, col_blockClenshaw, map_vecClenshaw]
  rfl

end BlockClenshaw

section BlockClenshawAlgebra

variable {n r R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- Bridge from matrix-free `blockClenshaw` to `clenshawEval m c A * Q`. -/
theorem blockClenshaw_eq_clenshawEval_mul (m : ℕ) (c : ℕ → R)
    (A : Matrix n n R) (Q : Matrix n r R) :
    blockClenshaw m c A Q = clenshawEval m c A * Q := by
  ext i j
  change Matrix.col (blockClenshaw m c A Q) j i = Matrix.col (clenshawEval m c A * Q) j i
  rw [col_blockClenshaw, vecClenshaw_eq_clenshawEval_mulVec]
  rfl

/-- **Matrix-free block Clenshaw correctness theorem**: `blockClenshaw m c A Q` computes
`Polynomial.aeval A (∑ i ∈ Finset.range (m + 1), c i • Polynomial.Chebyshev.T R i) * Q` using only
block products `A * U`. -/
theorem blockClenshaw_eq_aeval_mul (m : ℕ) (c : ℕ → R)
    (A : Matrix n n R) (Q : Matrix n r R) :
    blockClenshaw m c A Q =
      aeval A (∑ i ∈ Finset.range (m + 1), c i • Polynomial.Chebyshev.T R i) * Q := by
  rw [blockClenshaw_eq_clenshawEval_mul, clenshawEval_eq_aeval_sum_chebyshevT]

end BlockClenshawAlgebra

/-! ### Exact matrix-vector product complexity (`MV = r * m * iters`) -/

section ComplexityCount

variable {n R : Type*} [Fintype n] [CommRing R]

/-- Instrumented single matrix-vector product primitive: computes `A *ᵥ u` and increments the
matrix-vector product counter `cnt` by `1`. -/
def countedMulVec (A : Matrix n n R) (u : n → R) (cnt : ℕ) : (n → R) × ℕ :=
  (A *ᵥ u, cnt + 1)

/-- Definitional unfolding of `FilteredLanczos.countedMulVec`. -/
theorem countedMulVec_def (A : Matrix n n R) (u : n → R) (cnt : ℕ) :
    countedMulVec A u cnt = (A *ᵥ u, cnt + 1) := rfl

@[simp, grind =]
theorem countedMulVec_fst (A : Matrix n n R) (u : n → R) (cnt : ℕ) :
    (countedMulVec A u cnt).1 = A *ᵥ u := rfl

@[simp, grind =]
theorem countedMulVec_snd (A : Matrix n n R) (u : n → R) (cnt : ℕ) :
    (countedMulVec A u cnt).2 = cnt + 1 := rfl

/-- Instrumented downward vector Clenshaw loop threading the matrix-vector product counter through
every invocation of `countedMulVec`. -/
def vecClenshawAuxWithCount (c : ℕ → R) (A : Matrix n n R) (v : n → R) :
    ℕ → ((n → R) × (n → R)) × ℕ → ((n → R) × (n → R)) × ℕ
  | 0, state => state
  | k + 1, (p, cnt) =>
    let (au, cnt') := countedMulVec A p.1 cnt
    vecClenshawAuxWithCount c A v k ((c (k + 1) • v + (2 : R) • au - p.2, p.1), cnt')

@[simp, grind =]
theorem vecClenshawAuxWithCount_zero (c : ℕ → R) (A : Matrix n n R) (v : n → R)
    (state : ((n → R) × (n → R)) × ℕ) :
    vecClenshawAuxWithCount c A v 0 state = state := rfl

@[simp, grind =]
theorem vecClenshawAuxWithCount_succ (c : ℕ → R) (A : Matrix n n R) (v : n → R)
    (k : ℕ) (p : (n → R) × (n → R)) (cnt : ℕ) :
    vecClenshawAuxWithCount c A v (k + 1) (p, cnt) =
      let (au, cnt') := countedMulVec A p.1 cnt
      vecClenshawAuxWithCount c A v k ((c (k + 1) • v + (2 : R) • au - p.2, p.1), cnt') := rfl

@[simp, grind =]
theorem vecClenshawAuxWithCount_fst (c : ℕ → R) (A : Matrix n n R) (v : n → R)
    (k : ℕ) (p : (n → R) × (n → R)) (cnt : ℕ) :
    (vecClenshawAuxWithCount c A v k (p, cnt)).1 = vecClenshawAux c A v k p := by
  induction k generalizing p cnt with
  | zero => rfl
  | succ k ih => rw [vecClenshawAuxWithCount_succ, vecClenshawAux_succ, ih]; rfl

@[simp, grind =]
theorem vecClenshawAuxWithCount_snd (c : ℕ → R) (A : Matrix n n R) (v : n → R)
    (k : ℕ) (p : (n → R) × (n → R)) (cnt : ℕ) :
    (vecClenshawAuxWithCount c A v k (p, cnt)).2 = cnt + k := by
  induction k generalizing p cnt with
  | zero => simp
  | succ k ih => rw [vecClenshawAuxWithCount_succ, ih]; simp only [countedMulVec_snd]; omega

/-- Instrumented single-vector Clenshaw evaluation tracking the exact number of invocations of
`A *ᵥ ·`. -/
def vecClenshawWithCount : ℕ → (ℕ → R) → Matrix n n R → (n → R) → (n → R) × ℕ
  | 0, c, _, v => (c 0 • v, 0)
  | m + 1, c, A, v =>
    let (p, cnt) := vecClenshawAuxWithCount c A v m ((c (m + 1) • v, 0), 0)
    let (au₁, cnt') := countedMulVec A p.1 cnt
    (c 0 • v + au₁ - p.2, cnt')

/-- Explicit match characterization of `FilteredLanczos.vecClenshawWithCount`. -/
theorem vecClenshawWithCount_def (m : ℕ) (c : ℕ → R) (A : Matrix n n R) (v : n → R) :
    vecClenshawWithCount m c A v =
      match m with
      | 0 => (c 0 • v, 0)
      | m + 1 =>
        let (p, cnt) := vecClenshawAuxWithCount c A v m ((c (m + 1) • v, 0), 0)
        let (au₁, cnt') := countedMulVec A p.1 cnt
        (c 0 • v + au₁ - p.2, cnt') := by
  cases m <;> rfl

/-- The vector output of `vecClenshawWithCount` agrees identically with `vecClenshaw`. -/
@[simp, grind =]
theorem vecClenshawWithCount_fst (m : ℕ) (c : ℕ → R) (A : Matrix n n R) (v : n → R) :
    (vecClenshawWithCount m c A v).1 = vecClenshaw m c A v := by
  cases m with
  | zero => rfl
  | succ m => simp [vecClenshawWithCount_def, vecClenshaw_succ]

/-- Single-vector Clenshaw of degree `m` executes `m` matrix-vector products `A *ᵥ ·` (`0` at
`m = 0`, and `(m - 1) + 1 = m` for `1 ≤ m`). -/
@[simp, grind =]
theorem vecClenshawWithCount_snd (m : ℕ) (c : ℕ → R) (A : Matrix n n R) (v : n → R) :
    (vecClenshawWithCount m c A v).2 = m := by
  cases m with
  | zero => rfl
  | succ m => simp [vecClenshawWithCount_def]

/-- Guarded positive-degree decomposition of the single-vector matrix-vector count into `m - 1`
downward loop evaluations plus `1` final evaluation. -/
theorem vecClenshawAuxWithCount_add_one_of_one_le {m : ℕ} (hm : 1 ≤ m)
    (c : ℕ → R) (A : Matrix n n R) (v : n → R) :
    (vecClenshawAuxWithCount c A v (m - 1) ((c m • v, 0), 0)).2 + 1 = m := by
  simp; omega

/-- Instrumented block product `A * U` for `U : Matrix n (Fin r) R`, applying `countedMulVec A`
column-by-column across all `r` columns so each column increments the `mulVec` counter by `1`. -/
def countedBlockMul (A : Matrix n n R) :
    ∀ {r : ℕ}, Matrix n (Fin r) R → ℕ → Matrix n (Fin r) R × ℕ
  | 0, _, cnt => (Matrix.of fun _ j ↦ j.elim0, cnt)
  | _ + 1, U, cnt =>
    let (B₀, cnt₁) := countedBlockMul A (U.submatrix id Fin.castSucc) cnt
    let (bLast, cnt₂) := countedMulVec A (Matrix.col U (Fin.last _)) cnt₁
    (Matrix.of fun i j ↦ Fin.lastCases (bLast i) (fun j₀ ↦ B₀ i j₀) j, cnt₂)

@[simp, grind =]
theorem countedBlockMul_fst {r : ℕ} (A : Matrix n n R) (U : Matrix n (Fin r) R) (cnt : ℕ) :
    (countedBlockMul A U cnt).1 = A * U := by
  induction r generalizing cnt with
  | zero => ext i j; exact j.elim0
  | succ r ih =>
    ext i j; dsimp [countedBlockMul]
    refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
    · simp; rfl
    · simp [ih]; rfl

@[simp, grind =]
theorem countedBlockMul_snd {r : ℕ} (A : Matrix n n R) (U : Matrix n (Fin r) R) (cnt : ℕ) :
    (countedBlockMul A U cnt).2 = cnt + r := by
  induction r generalizing cnt with
  | zero => simp [countedBlockMul]
  | succ r ih => dsimp [countedBlockMul]; rw [ih]; omega

/-- Instrumented downward block Clenshaw loop threading the `A *ᵥ ·` counter across `k` calls to
`countedBlockMul`. -/
def blockClenshawAuxWithCount {r : ℕ} (c : ℕ → R) (A : Matrix n n R) (Q : Matrix n (Fin r) R) :
    ℕ → (Matrix n (Fin r) R × Matrix n (Fin r) R) × ℕ →
      (Matrix n (Fin r) R × Matrix n (Fin r) R) × ℕ
  | 0, state => state
  | k + 1, (P, cnt) =>
    let (AU, cnt') := countedBlockMul A P.1 cnt
    blockClenshawAuxWithCount c A Q k ((c (k + 1) • Q + (2 : R) • AU - P.2, P.1), cnt')

@[simp, grind =]
theorem blockClenshawAuxWithCount_zero {r : ℕ} (c : ℕ → R) (A : Matrix n n R)
    (Q : Matrix n (Fin r) R) (state : (Matrix n (Fin r) R × Matrix n (Fin r) R) × ℕ) :
    blockClenshawAuxWithCount c A Q 0 state = state := rfl

@[simp, grind =]
theorem blockClenshawAuxWithCount_succ {r : ℕ} (c : ℕ → R) (A : Matrix n n R)
    (Q : Matrix n (Fin r) R) (k : ℕ)
    (P : Matrix n (Fin r) R × Matrix n (Fin r) R) (cnt : ℕ) :
    blockClenshawAuxWithCount c A Q (k + 1) (P, cnt) =
      let (AU, cnt') := countedBlockMul A P.1 cnt
      blockClenshawAuxWithCount c A Q k ((c (k + 1) • Q + (2 : R) • AU - P.2, P.1), cnt') := rfl

@[simp, grind =]
theorem blockClenshawAuxWithCount_fst {r : ℕ} (c : ℕ → R) (A : Matrix n n R)
    (Q : Matrix n (Fin r) R) (k : ℕ)
    (P : Matrix n (Fin r) R × Matrix n (Fin r) R) (cnt : ℕ) :
    (blockClenshawAuxWithCount c A Q k (P, cnt)).1 = blockClenshawAux c A Q k P := by
  induction k generalizing P cnt with
  | zero => rfl
  | succ k ih =>
    rw [blockClenshawAuxWithCount_succ, blockClenshawAux_succ, ih, countedBlockMul_fst]

@[simp, grind =]
theorem blockClenshawAuxWithCount_snd {r : ℕ} (c : ℕ → R) (A : Matrix n n R)
    (Q : Matrix n (Fin r) R) (k : ℕ)
    (P : Matrix n (Fin r) R × Matrix n (Fin r) R) (cnt : ℕ) :
    (blockClenshawAuxWithCount c A Q k (P, cnt)).2 = cnt + r * k := by
  induction k generalizing P cnt with
  | zero => simp
  | succ k ih =>
    rw [blockClenshawAuxWithCount_succ, ih, countedBlockMul_snd]
    ring

/-- Instrumented block Clenshaw evaluation tracking the exact number of columnwise `A *ᵥ ·`
products executed on a block of width `r`. -/
def blockClenshawWithCount {r : ℕ} :
    ℕ → (ℕ → R) → Matrix n n R → Matrix n (Fin r) R → Matrix n (Fin r) R × ℕ
  | 0, c, _, Q => (c 0 • Q, 0)
  | m + 1, c, A, Q =>
    let (P, cnt) := blockClenshawAuxWithCount c A Q m ((c (m + 1) • Q, 0), 0)
    let (AU₁, cnt') := countedBlockMul A P.1 cnt
    (c 0 • Q + AU₁ - P.2, cnt')

/-- Explicit match characterization of `FilteredLanczos.blockClenshawWithCount`. -/
theorem blockClenshawWithCount_def {r : ℕ} (m : ℕ) (c : ℕ → R)
    (A : Matrix n n R) (Q : Matrix n (Fin r) R) :
    blockClenshawWithCount m c A Q =
      match m with
      | 0 => (c 0 • Q, 0)
      | m + 1 =>
        let (P, cnt) := blockClenshawAuxWithCount c A Q m ((c (m + 1) • Q, 0), 0)
        let (AU₁, cnt') := countedBlockMul A P.1 cnt
        (c 0 • Q + AU₁ - P.2, cnt') := by
  cases m <;> rfl

/-- The matrix output of `blockClenshawWithCount` agrees identically with `blockClenshaw`. -/
@[simp, grind =]
theorem blockClenshawWithCount_fst {r : ℕ} (m : ℕ) (c : ℕ → R)
    (A : Matrix n n R) (Q : Matrix n (Fin r) R) :
    (blockClenshawWithCount m c A Q).1 = blockClenshaw m c A Q := by
  cases m with
  | zero => rfl
  | succ m => simp [blockClenshawWithCount_def, blockClenshaw_succ]

/-- **Single-step block Clenshaw matrix-vector count**: evaluating a degree-`m` Chebyshev filter on
a block of `r` columns executes exactly `r * m` matrix-vector products `A *ᵥ ·` (`0` at `m = 0`,
and `r * (m - 1) + r = r * m` for `1 ≤ m`). -/
@[simp, grind =]
theorem blockClenshawWithCount_snd {r : ℕ} (m : ℕ) (c : ℕ → R)
    (A : Matrix n n R) (Q : Matrix n (Fin r) R) :
    (blockClenshawWithCount m c A Q).2 = r * m := by
  cases m with
  | zero => simp [blockClenshawWithCount_def]
  | succ m =>
    simp only [blockClenshawWithCount_def, blockClenshawAuxWithCount_snd, zero_add,
      countedBlockMul_snd]
    ring

/-- Guarded positive-degree decomposition of the block Clenshaw matrix-vector count into
`r * (m - 1)` downward loop products plus `r` final-step products. -/
theorem blockClenshawAuxWithCount_add_of_one_le {r m : ℕ} (hm : 1 ≤ m)
    (c : ℕ → R) (A : Matrix n n R) (Q : Matrix n (Fin r) R) :
    (blockClenshawAuxWithCount c A Q (m - 1) ((c m • Q, 0), 0)).2 + r = r * m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm; simp; ring

/-- Total matrix-vector product formula `MV = r * m * iters` for `iters` outer iterations of the
block filtered Lanczos procedure with block size `r` and filter degree `m`. -/
def flpTotalMatVecs (r m iters : ℕ) : ℕ := r * m * iters

/-- Definitional unfolding of `FilteredLanczos.flpTotalMatVecs`. -/
theorem flpTotalMatVecs_def (r m iters : ℕ) : flpTotalMatVecs r m iters = r * m * iters := rfl

@[simp, grind =]
theorem flpTotalMatVecs_zero_iters (r m : ℕ) : flpTotalMatVecs r m 0 = 0 := by
  simp [flpTotalMatVecs_def]

@[simp, grind =]
theorem flpTotalMatVecs_succ_iters (r m iters : ℕ) :
    flpTotalMatVecs r m (iters + 1) = flpTotalMatVecs r m iters + r * m := by
  simp only [flpTotalMatVecs_def]; ring

/-- Instrumented `iters`-step outer filtered block iteration: starting from `(Q₀, 0)`, each outer
step `t` applies `blockClenshawWithCount m c A Q_t` to multiply `p_m(A) * Q_t`, accumulates its
matrix-vector count, and updates the basis block via `nextBlock t` (such as block Lanczos /
reorthogonalization, which performs zero matrix-vector products with `A`). -/
def flpIteratedWithCount {r : ℕ} (m : ℕ) (c : ℕ → R) (A : Matrix n n R)
    (nextBlock : ℕ → Matrix n (Fin r) R → Matrix n (Fin r) R)
    (Q₀ : Matrix n (Fin r) R) : ℕ → Matrix n (Fin r) R × ℕ
  | 0 => (Q₀, 0)
  | t + 1 =>
    let (Qt, cnt) := flpIteratedWithCount m c A nextBlock Q₀ t
    let (Yt, mvStep) := blockClenshawWithCount m c A Qt
    (nextBlock t Yt, cnt + mvStep)

@[simp, grind =]
theorem flpIteratedWithCount_zero {r : ℕ} (m : ℕ) (c : ℕ → R) (A : Matrix n n R)
    (nextBlock : ℕ → Matrix n (Fin r) R → Matrix n (Fin r) R)
    (Q₀ : Matrix n (Fin r) R) :
    flpIteratedWithCount m c A nextBlock Q₀ 0 = (Q₀, 0) := rfl

@[simp, grind =]
theorem flpIteratedWithCount_succ {r : ℕ} (m : ℕ) (c : ℕ → R) (A : Matrix n n R)
    (nextBlock : ℕ → Matrix n (Fin r) R → Matrix n (Fin r) R)
    (Q₀ : Matrix n (Fin r) R) (t : ℕ) :
    flpIteratedWithCount m c A nextBlock Q₀ (t + 1) =
      let (Qt, cnt) := flpIteratedWithCount m c A nextBlock Q₀ t
      let (Yt, mvStep) := blockClenshawWithCount m c A Qt
      (nextBlock t Yt, cnt + mvStep) := rfl

/-- **Exact outer-iteration matrix-vector complexity (`MV = r * m * iters`)**: executing `iters`
outer filtered block steps of block size `r` and polynomial degree `m` accumulates exactly
`flpTotalMatVecs r m iters = r * m * iters` matrix-vector products with `A`. -/
@[simp, grind =]
theorem flpIteratedWithCount_snd {r : ℕ} (m : ℕ) (c : ℕ → R) (A : Matrix n n R)
    (nextBlock : ℕ → Matrix n (Fin r) R → Matrix n (Fin r) R)
    (Q₀ : Matrix n (Fin r) R) (iters : ℕ) :
    (flpIteratedWithCount m c A nextBlock Q₀ iters).2 = flpTotalMatVecs r m iters := by
  induction iters with
  | zero => simp
  | succ t ih => simp [ih]

/-- Summed matrix-vector count across any sequence `Qs : ℕ → Matrix n (Fin r) R` of `iters`
instrumented block Clenshaw evaluations equals `flpTotalMatVecs r m iters`. -/
theorem sum_blockClenshawWithCount_snd {r : ℕ} (m : ℕ) (c : ℕ → R) (A : Matrix n n R)
    (Qs : ℕ → Matrix n (Fin r) R) (iters : ℕ) :
    (∑ t ∈ Finset.range iters, (blockClenshawWithCount m c A (Qs t)).2) =
      flpTotalMatVecs r m iters := by
  simp [flpTotalMatVecs_def, mul_comm iters (r * m)]

end ComplexityCount

/-! ### Concrete real symmetric `Fin 3` block Clenshaw witness -/

section ConcreteWitness

/-- Concrete real symmetric `Fin 3 × Fin 3` tridiagonal matrix `A`, orthonormal `Fin 3 × Fin 2`
block `Q` (`Qᵀ * Q = 1`), and degree-`2` Chebyshev filter `p_2 = T_0 - 2 T_1 + 3 T_2` verifying
`blockClenshaw`, `blockClenshaw_eq_aeval_mul`, `blockClenshawWithCount` (`MV = 2 * 2 = 4`), and
`flpIteratedWithCount` across `3` outer iterations (`MV = 2 * 2 * 3 = 12`). -/
theorem fin_three_symm_blockClenshaw_witness :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (Q : Matrix (Fin 3) (Fin 2) ℝ) (c : ℕ → ℝ),
      A.IsSymm ∧ A ≠ 0 ∧ Qᵀ * Q = 1 ∧
      blockClenshaw 2 c A Q =
        aeval A (∑ i ∈ Finset.range 3, c i • Polynomial.Chebyshev.T ℝ i) * Q ∧
      blockClenshaw 2 c A Q =
        Matrix.of (fun i j : _ ↦
          match i, j with
          | 0, 0 => 9 / 10
          | 0, 1 => -1
          | 1, 0 => -7 / 5
          | 1, 1 => 1
          | 2, 0 => 1 / 2
          | 2, 1 => -1) ∧
      blockClenshawWithCount 2 c A Q = (blockClenshaw 2 c A Q, 4) ∧
      (flpIteratedWithCount 2 c A (fun _ Y ↦ Y) Q 3).2 = 12 := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
    match i, j with
    | 0, 1 | 1, 0 | 1, 2 | 2, 1 => 1 / 2
    | _, _ => 0
  let Q : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 3 / 5
    | 1, 1 => 1
    | 2, 0 => 4 / 5
    | _, _ => 0
  let c : ℕ → ℝ
    | 0 => 1
    | 1 => -2
    | 2 => 3
    | _ => 0
  refine ⟨A, Q, c, ?_, ?_, ?_, blockClenshaw_eq_aeval_mul 2 c A Q, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, Matrix.transpose_apply]
  · intro hA
    have h01 : A 0 1 = 0 := by rw [hA]; rfl
    norm_num [A] at h01
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [Q, Matrix.mul_apply, Matrix.transpose_apply, Function.swap,
        Fin.sum_univ_three, Matrix.one_apply]
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [A, Q, c, blockClenshaw_two, Matrix.mul_apply, Fin.sum_univ_three]
  · ext1
    · exact blockClenshawWithCount_fst 2 c A Q
    · simp [blockClenshawWithCount_snd]
  · rw [flpIteratedWithCount_snd, flpTotalMatVecs_def]

end ConcreteWitness

end Papers.arxiv_2409_15053
