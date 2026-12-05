module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siu A. Chin, "Simple proof that there is no
   sign problem in Path Integral Monte Carlo simulations of fermions in one dimension",
   arXiv:2407.01618 (v1), https://arxiv.org/abs/2407.01618. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_01618.Defs

import PaperLib.Analysis.TotalPositivity.Basic
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Absence of the Fermion Sign Problem in One Dimension

This module formalizes the general $N$-fermion results and permutation-sampling comparison for
one-dimensional Path Integral Monte Carlo (PIMC) simulations:

1. **Gaussian factorization** (`freePropagator1D_eq_gaussian_mul_det`): factoring the diagonal
   Gaussian weights $\exp(-s_i^2/(2\epsilon))$ and $\exp(-x_j^2/(2\epsilon))$ out of the
   one-dimensional $N$-fermion free propagator leaves the exponential kernel matrix
   $(\exp(s_i x_j / \epsilon))$.
2. **Exact propagator sign** (`det_exp_mul_pos_of_strictMono`, `sign_det_exp_mul`,
   `sign_freePropagator1D`, `sign_freePropagator_finOne`): using total positivity of the
   exponential kernel together with permutation sorting and Vandermonde anti-symmetry, the sign
   of the $N$-fermion 1D free propagator equals
   $\mathrm{sgn}\!\left(\prod_{i < j}(s_j - s_i)\prod_{i < j}(x_j - x_i)\right)$.
3. **Absence of the sign problem in 1D** (`sign_freeLoopIntegrand1D`,
   `freeLoopIntegrand1D_nonneg`, `primitiveLoopIntegrand1D_nonneg`,
   `freeLoopIntegrand1D_pos_of_ne_zero`, `primitiveLoopIntegrand1D_pos_of_ne_zero`,
   `no_sign_problem_1d`, `freeLoopIntegrand_finOne_pos_of_ne_zero`,
   `primitiveLoopIntegrand_finOne_pos_of_ne_zero`, `exists_pos_freeLoopIntegrand1D`): along any
   closed $k$-bead path in one dimension, adjacent Vandermonde factors pair up as squares, so
   every non-vanishing loop integrand is strictly positive for both free and interacting systems.
4. **Permutation sampling comparison** (`freePropagator1D_eq_sum_perm`, `sign_permLoopWeight1D`,
   `exists_neg_permLoopWeight1D`): expanding the propagator as a sum over permutations shows
   that sampling individual permutations per time slice reintroduces negative loop weights even
   on configurations where the full determinant loop weight is strictly positive.

## Main declarations

* `Papers.arxiv_2407_01618.freePropagator1D_eq_gaussian_mul_det`
* `Papers.arxiv_2407_01618.det_exp_mul_pos_of_strictMono`
* `Papers.arxiv_2407_01618.sign_det_exp_mul`
* `Papers.arxiv_2407_01618.sign_freePropagator1D`
* `Papers.arxiv_2407_01618.sign_freePropagator_finOne`
* `Papers.arxiv_2407_01618.sign_freeLoopIntegrand1D`
* `Papers.arxiv_2407_01618.freeLoopIntegrand1D_nonneg`
* `Papers.arxiv_2407_01618.primitiveLoopIntegrand1D_nonneg`
* `Papers.arxiv_2407_01618.freeLoopIntegrand1D_pos_of_ne_zero`
* `Papers.arxiv_2407_01618.primitiveLoopIntegrand1D_pos_of_ne_zero`
* `Papers.arxiv_2407_01618.no_sign_problem_1d`
* `Papers.arxiv_2407_01618.freeLoopIntegrand_finOne_pos_of_ne_zero`
* `Papers.arxiv_2407_01618.primitiveLoopIntegrand_finOne_pos_of_ne_zero`
* `Papers.arxiv_2407_01618.exists_pos_freeLoopIntegrand1D`
* `Papers.arxiv_2407_01618.freePropagator1D_eq_sum_perm`
* `Papers.arxiv_2407_01618.sign_permLoopWeight1D`
* `Papers.arxiv_2407_01618.exists_neg_permLoopWeight1D`

## Source correspondence

* `main.tex` (`arXiv:2407.01618v1`), Section 2 (`\la{fpimc}`),
  lines 188–198.
* `main.tex` (`arXiv:2407.01618v1`), Section 6 (`\la{nfer}`),
  Eqs. `(\ref{vand})`–`(\ref{nprog})`, lines 486–510.
* `main.tex` (`arXiv:2407.01618v1`), Section 7 (`\la{con}`),
  Eq. `(7.2)`, lines 513–554.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_01618

/-! ### Gaussian Factorization of the 1D Free Propagator -/

/-- Gaussian factorization of the one-dimensional $N$-fermion free propagator into a positive
diagonal Gaussian factor times the determinant of the exponential kernel
$(\exp(s_i x_j / \epsilon))$. -/
theorem freePropagator1D_eq_gaussian_mul_det {N : ℕ} (s x : Fin N → ℝ) {ε : ℝ} (hε : 0 < ε) :
    freePropagator1D s x ε =
      ((N.factorial : ℝ)⁻¹ * ((Real.sqrt (2 * Real.pi * ε))⁻¹) ^ N) *
        Real.exp (-(∑ i : Fin N, s i ^ 2 + ∑ j : Fin N, x j ^ 2) / (2 * ε)) *
        (Matrix.of fun i j : Fin N ↦ Real.exp (s i * x j / ε)).det := by
  have h2ε : 2 * ε ≠ 0 := mul_ne_zero two_ne_zero hε.ne'
  rw [freePropagator1D_eq_prefactor_mul_det]
  let r : Fin N → ℝ := fun i ↦ Real.exp (-s i ^ 2 / (2 * ε))
  let c : Fin N → ℝ := fun j ↦ Real.exp (-x j ^ 2 / (2 * ε))
  let E : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j : Fin N ↦ Real.exp (s i * x j / ε)
  have hmat :
      (Matrix.of fun i j : Fin N ↦ Real.exp (-(s i - x j) ^ 2 / (2 * ε))) =
        Matrix.diagonal r * E * Matrix.diagonal c := by
    ext i j
    simp only [Matrix.of_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, r, c, E, ← Real.exp_add]
    congr 1
    field_simp [h2ε]
    ring
  have hdet :
      (Matrix.diagonal r * E * Matrix.diagonal c).det =
        (∏ i : Fin N, r i) * (∏ j : Fin N, c j) * E.det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
    ring
  have hprod :
      (∏ i : Fin N, r i) * (∏ j : Fin N, c j) =
        Real.exp (-(∑ i : Fin N, s i ^ 2 + ∑ j : Fin N, x j ^ 2) / (2 * ε)) := by
    simp only [r, c, ← Real.exp_sum, ← Real.exp_add]
    congr 1
    simp only [neg_div, Finset.sum_neg_distrib, ← Finset.sum_div]
    ring
  rw [hmat, hdet, hprod]
  ring

/-! ### Exact Sign of the Exponential Kernel Determinant and 1D Free Propagator -/

/-- For strictly increasing sequences $s_0 < \dots < s_{N-1}$ and $x_0 < \dots < x_{N-1}$, the
exponential kernel matrix $(\exp(s_i x_j))$ has strictly positive determinant. -/
theorem det_exp_mul_pos_of_strictMono {N : ℕ} {s x : Fin N → ℝ}
    (hs : StrictMono s) (hx : StrictMono x) :
    0 < (Matrix.of fun i j : Fin N ↦ Real.exp (s i * x j)).det :=
  (Matrix.isTotallyPositive_exp_mul hs hx).det_pos

private lemma det_exp_mul_eq_zero_of_not_injective_left {N : ℕ} {s : Fin N → ℝ}
    (hs : ¬ Function.Injective s) (x : Fin N → ℝ) :
    (Matrix.of fun i j : Fin N ↦ Real.exp (s i * x j)).det = 0 := by
  rw [Function.Injective] at hs
  push Not at hs
  obtain ⟨i₁, i₂, hseq, hne⟩ := hs
  refine Matrix.det_zero_of_row_eq hne ?_
  ext j
  simp [hseq]

private lemma det_exp_mul_eq_zero_of_not_injective_right {N : ℕ} (s : Fin N → ℝ)
    {x : Fin N → ℝ} (hx : ¬ Function.Injective x) :
    (Matrix.of fun i j : Fin N ↦ Real.exp (s i * x j)).det = 0 := by
  rw [Function.Injective] at hx
  push Not at hx
  obtain ⟨j₁, j₂, hxeq, hne⟩ := hx
  refine Matrix.det_zero_of_column_eq hne ?_
  intro i
  simp [hxeq]

private lemma vandermondeProd_eq_zero_of_not_injective {R : Type*} [CommRing R] {N : ℕ}
    {x : Fin N → R} (hx : ¬ Function.Injective x) :
    vandermondeProd x = 0 := by
  rw [← det_vandermonde_eq_vandermondeProd]
  rw [Function.Injective] at hx
  push Not at hx
  obtain ⟨i₁, i₂, hxeq, hne⟩ := hx
  refine Matrix.det_zero_of_row_eq hne ?_
  ext j
  simp [Matrix.vandermonde, hxeq]

private lemma perm_sign_real_sq {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign σ : ℤ) : ℝ) = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

/-- Exact sign of the exponential kernel determinant $\det(\exp(s_i x_j))$ for arbitrary real
coordinate tuples $s, x : \mathrm{Fin}\ N \to \mathbb{R}$. -/
theorem sign_det_exp_mul {N : ℕ} (s x : Fin N → ℝ) :
    Real.sign (Matrix.of fun i j : Fin N ↦ Real.exp (s i * x j)).det =
      Real.sign (vandermondeProd s * vandermondeProd x) := by
  by_cases hs : Function.Injective s
  · by_cases hx : Function.Injective x
    · let σ : Equiv.Perm (Fin N) := Tuple.sort s
      let τ : Equiv.Perm (Fin N) := Tuple.sort x
      have hsσ : StrictMono (s ∘ σ) :=
        (Tuple.monotone_sort s).strictMono_of_injective (hs.comp σ.injective)
      have hxτ : StrictMono (x ∘ τ) :=
        (Tuple.monotone_sort x).strictMono_of_injective (hx.comp τ.injective)
      let A : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j : Fin N ↦ Real.exp (s i * x j)
      have hsub :
          (Matrix.of fun i j : Fin N ↦ Real.exp ((s ∘ σ) i * (x ∘ τ) j)) = A.submatrix σ τ := by
        ext i j
        simp [A]
      have hdet_sub :
          (A.submatrix σ τ).det =
            ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ) * A.det := by
        have h1 : A.submatrix σ τ = (A.submatrix σ id).submatrix id τ := by
          ext i j
          simp
        rw [h1, Matrix.det_permute', Matrix.det_permute]
        ring
      let sgnProd : ℝ := ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ)
      have hsgn_sq : sgnProd * sgnProd = 1 := by
        dsimp [sgnProd]
        calc
          (((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ)) *
              (((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ))
            = (((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign σ : ℤ) : ℝ)) *
                (((Equiv.Perm.sign τ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ)) := by ring
          _ = 1 := by rw [perm_sign_real_sq σ, perm_sign_real_sq τ, one_mul]
      have hdet_eq :
          A.det =
            sgnProd *
              (Matrix.of fun i j : Fin N ↦ Real.exp ((s ∘ σ) i * (x ∘ τ) j)).det := by
        rw [hsub, hdet_sub]
        change A.det = sgnProd * (sgnProd * A.det)
        rw [← mul_assoc, hsgn_sq, one_mul]
      have hv_eq :
          vandermondeProd s * vandermondeProd x =
            sgnProd * (vandermondeProd (s ∘ σ) * vandermondeProd (x ∘ τ)) := by
        rw [vandermondeProd_comp_perm s σ, vandermondeProd_comp_perm x τ]
        have hrearr :
            sgnProd *
                (((Equiv.Perm.sign σ : ℤ) : ℝ) * vandermondeProd s *
                  (((Equiv.Perm.sign τ : ℤ) : ℝ) * vandermondeProd x)) =
              (sgnProd * sgnProd) * (vandermondeProd s * vandermondeProd x) := by
          dsimp [sgnProd]
          ring
        rw [hrearr, hsgn_sq, one_mul]
      change Real.sign A.det = Real.sign (vandermondeProd s * vandermondeProd x)
      rw [hdet_eq, hv_eq, real_sign_mul sgnProd, real_sign_mul sgnProd,
        Real.sign_of_pos (det_exp_mul_pos_of_strictMono hsσ hxτ),
        Real.sign_of_pos (mul_pos (vandermondeProd_pos_of_strictMono hsσ)
          (vandermondeProd_pos_of_strictMono hxτ))]
    · rw [det_exp_mul_eq_zero_of_not_injective_right s hx,
        vandermondeProd_eq_zero_of_not_injective hx, mul_zero]
  · rw [det_exp_mul_eq_zero_of_not_injective_left hs x,
      vandermondeProd_eq_zero_of_not_injective hs, zero_mul]

private lemma vandermondeProd_smul {R : Type*} [CommRing R] {N : ℕ} (c : R) (s : Fin N → R) :
    vandermondeProd (fun i ↦ c * s i) =
      c ^ (∑ i : Fin N, (Finset.Ioi i).card) * vandermondeProd s := by
  simp only [vandermondeProd_def]
  have hrow :
      ∀ i : Fin N,
        (∏ j ∈ Finset.Ioi i, (c * s j - c * s i)) =
          c ^ (Finset.Ioi i).card * ∏ j ∈ Finset.Ioi i, (s j - s i) := by
    intro i
    have hfactor :
        (∏ j ∈ Finset.Ioi i, (c * s j - c * s i)) =
          ∏ j ∈ Finset.Ioi i, c * (s j - s i) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      ring
    rw [hfactor, Finset.prod_mul_distrib, Finset.prod_const]
  simp_rw [hrow]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

/-- Exact sign of the one-dimensional $N$-fermion free propagator
$G_0^{(1)}(s, x; \epsilon)$ for $\epsilon > 0$. -/
theorem sign_freePropagator1D {N : ℕ} (s x : Fin N → ℝ) {ε : ℝ} (hε : 0 < ε) :
    Real.sign (freePropagator1D s x ε) =
      Real.sign (vandermondeProd s * vandermondeProd x) := by
  rw [freePropagator1D_eq_gaussian_mul_det s x hε, real_sign_mul, real_sign_mul]
  have hpre_pos : 0 < (N.factorial : ℝ)⁻¹ * ((Real.sqrt (2 * Real.pi * ε))⁻¹) ^ N := by
    refine mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos N))) ?_
    refine pow_pos (inv_pos.mpr (Real.sqrt_pos.mpr ?_)) N
    positivity
  have hexp_pos :
      0 < Real.exp (-(∑ i : Fin N, s i ^ 2 + ∑ j : Fin N, x j ^ 2) / (2 * ε)) :=
    Real.exp_pos _
  rw [Real.sign_of_pos hpre_pos, Real.sign_of_pos hexp_pos, one_mul, one_mul]
  have hmat :
      (Matrix.of fun i j : Fin N ↦ Real.exp (s i * x j / ε)) =
        Matrix.of fun i j : Fin N ↦ Real.exp ((ε⁻¹ * s i) * x j) := by
    ext i j
    simp only [Matrix.of_apply]
    congr 1
    ring
  rw [hmat, sign_det_exp_mul, vandermondeProd_smul, mul_assoc, real_sign_mul]
  have hscale_pos : 0 < (ε⁻¹) ^ (∑ i : Fin N, (Finset.Ioi i).card) :=
    pow_pos (inv_pos.mpr hε) _
  rw [Real.sign_of_pos hscale_pos, one_mul]

/-- Exact sign of the $d = 1$ free propagator $G_0(\mathbf{s}, \mathbf{x}; \epsilon)$ on
`EuclideanSpace ℝ (Fin 1)` for $\epsilon > 0$. -/
theorem sign_freePropagator_finOne {N : ℕ}
    (s x : Fin N → EuclideanSpace ℝ (Fin 1)) {ε : ℝ} (hε : 0 < ε) :
    Real.sign (freePropagator s x ε) =
      Real.sign (vandermondeProd (fun i ↦ s i 0) * vandermondeProd (fun i ↦ x i 0)) := by
  rw [freePropagator_finOne_eq_freePropagator1D]
  exact sign_freePropagator1D (fun i ↦ s i 0) (fun i ↦ x i 0) hε

/-! ### Absence of the Fermion Sign Problem in One Dimension -/

/-- Along any closed $k$-bead path $\gamma$ in one dimension, the sign of the free-fermion loop
integrand equals the sign of the product of squared Vandermonde displacement products
$\prod_{m=0}^{k-1} \left(\prod_{i < j} (\gamma_{m,j} - \gamma_{m,i})\right)^2$. -/
theorem sign_freeLoopIntegrand1D {N k : ℕ} [NeZero k]
    (γ : Fin k → Fin N → ℝ) {ε : ℝ} (hε : 0 < ε) :
    Real.sign (freeLoopIntegrand1D γ ε) =
      Real.sign (∏ m : Fin k, vandermondeProd (γ m) ^ 2) := by
  rw [freeLoopIntegrand1D_def, real_sign_prod]
  simp_rw [sign_freePropagator1D _ _ hε]
  rw [← real_sign_prod]
  congr 1
  rw [Finset.prod_mul_distrib]
  have hshift :
      (∏ m : Fin k, vandermondeProd (γ (m + 1))) = ∏ m : Fin k, vandermondeProd (γ m) := by
    refine Fintype.prod_bijective (fun m : Fin k ↦ m + 1) (Equiv.addRight (1 : Fin k)).bijective
      _ _ fun _ ↦ rfl
  rw [hshift, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun m _ ↦ ?_
  rw [sq]

/-- The one-dimensional closed-loop free-fermion integrand is everywhere non-negative. -/
theorem freeLoopIntegrand1D_nonneg {N k : ℕ} [NeZero k]
    (γ : Fin k → Fin N → ℝ) {ε : ℝ} (hε : 0 < ε) :
    0 ≤ freeLoopIntegrand1D γ ε := by
  apply nonneg_of_real_sign_nonneg
  rw [sign_freeLoopIntegrand1D γ hε, real_sign_prod]
  exact Finset.prod_nonneg fun m _ ↦ real_sign_sq_nonneg _

/-- The one-dimensional closed-loop primitive interacting integrand is everywhere non-negative for
any potential $V$. -/
theorem primitiveLoopIntegrand1D_nonneg {N k : ℕ} [NeZero k]
    (V : (Fin N → ℝ) → ℝ) (γ : Fin k → Fin N → ℝ) {ε : ℝ} (hε : 0 < ε) :
    0 ≤ primitiveLoopIntegrand1D V γ ε := by
  apply nonneg_of_real_sign_nonneg
  rw [sign_primitiveLoopIntegrand1D, sign_freeLoopIntegrand1D γ hε, real_sign_prod]
  exact Finset.prod_nonneg fun m _ ↦ real_sign_sq_nonneg _

/-- Any non-vanishing closed-loop free-fermion integrand in one dimension is strictly positive. -/
theorem freeLoopIntegrand1D_pos_of_ne_zero {N k : ℕ} [NeZero k]
    {γ : Fin k → Fin N → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hne : freeLoopIntegrand1D γ ε ≠ 0) :
    0 < freeLoopIntegrand1D γ ε :=
  lt_of_le_of_ne (freeLoopIntegrand1D_nonneg γ hε) hne.symm

/-- Any non-vanishing closed-loop primitive interacting integrand in one dimension is strictly
positive for every potential $V$. -/
theorem primitiveLoopIntegrand1D_pos_of_ne_zero {N k : ℕ} [NeZero k]
    (V : (Fin N → ℝ) → ℝ) {γ : Fin k → Fin N → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hne : primitiveLoopIntegrand1D V γ ε ≠ 0) :
    0 < primitiveLoopIntegrand1D V γ ε :=
  lt_of_le_of_ne (primitiveLoopIntegrand1D_nonneg V γ hε) hne.symm

/-- **Main Theorem (Absence of the fermion sign problem in one dimension)**: for any particle
number $N$, bead count $k \ge 1$, time step $\epsilon > 0$, potential $V$, and closed $k$-bead
path $\gamma$ in one dimension, the primitive interacting loop integrand is non-negative and is
strictly positive whenever it does not vanish. -/
theorem no_sign_problem_1d {N k : ℕ} [NeZero k]
    (V : (Fin N → ℝ) → ℝ) (γ : Fin k → Fin N → ℝ) {ε : ℝ} (hε : 0 < ε) :
    0 ≤ primitiveLoopIntegrand1D V γ ε ∧
      (primitiveLoopIntegrand1D V γ ε ≠ 0 → 0 < primitiveLoopIntegrand1D V γ ε) :=
  ⟨primitiveLoopIntegrand1D_nonneg V γ hε, primitiveLoopIntegrand1D_pos_of_ne_zero V hε⟩

/-- Any non-vanishing closed-loop free-fermion integrand on `EuclideanSpace ℝ (Fin 1)` is strictly
positive. -/
theorem freeLoopIntegrand_finOne_pos_of_ne_zero {N k : ℕ} [NeZero k]
    {γ : Fin k → Fin N → EuclideanSpace ℝ (Fin 1)} {ε : ℝ} (hε : 0 < ε)
    (hne : freeLoopIntegrand γ ε ≠ 0) :
    0 < freeLoopIntegrand γ ε := by
  rw [freeLoopIntegrand_finOne_eq] at hne ⊢
  exact freeLoopIntegrand1D_pos_of_ne_zero hε hne

/-- Any non-vanishing closed-loop primitive interacting integrand on `EuclideanSpace ℝ (Fin 1)` is
strictly positive for every potential $V$. -/
theorem primitiveLoopIntegrand_finOne_pos_of_ne_zero {N k : ℕ} [NeZero k]
    (V : (Fin N → EuclideanSpace ℝ (Fin 1)) → ℝ)
    {γ : Fin k → Fin N → EuclideanSpace ℝ (Fin 1)} {ε : ℝ} (hε : 0 < ε)
    (hne : primitiveLoopIntegrand V γ ε ≠ 0) :
    0 < primitiveLoopIntegrand V γ ε := by
  have hnonneg : 0 ≤ primitiveLoopIntegrand V γ ε := by
    apply nonneg_of_real_sign_nonneg
    rw [sign_primitiveLoopIntegrand, freeLoopIntegrand_finOne_eq,
      sign_freeLoopIntegrand1D _ hε, real_sign_prod]
    exact Finset.prod_nonneg fun m _ ↦ real_sign_sq_nonneg _
  exact lt_of_le_of_ne hnonneg hne.symm

/-- Non-vacuity witness: for every particle number $N$, bead count $k \ge 1$, and time step
$\epsilon > 0$, there exists a closed $k$-bead loop $\gamma$ (for instance, the constant strictly
ordered configuration $\gamma_{m, i} = i$) whose one-dimensional free-fermion loop integrand is
strictly positive. -/
theorem exists_pos_freeLoopIntegrand1D (N k : ℕ) [NeZero k] {ε : ℝ} (hε : 0 < ε) :
    ∃ γ : Fin k → Fin N → ℝ, 0 < freeLoopIntegrand1D γ ε := by
  let γ : Fin k → Fin N → ℝ := fun _ i ↦ (i : ℝ)
  refine ⟨γ, pos_of_real_sign_eq_one ?_⟩
  rw [sign_freeLoopIntegrand1D γ hε]
  apply Real.sign_of_pos
  refine Finset.prod_pos fun m _ ↦ sq_pos_of_pos ?_
  exact vandermondeProd_pos_of_strictMono fun i j hij ↦ Nat.cast_lt.mpr hij

/-! ### Permutation Sampling Comparison in One Dimension -/

/-- Expansion of the one-dimensional $N$-fermion free propagator as an average over single-step
permutation weights. -/
theorem freePropagator1D_eq_sum_perm {N : ℕ} (x' x : Fin N → ℝ) (ε : ℝ) :
    freePropagator1D x' x ε =
      ((N.factorial : ℝ)⁻¹) * ∑ P : Equiv.Perm (Fin N), permSampleWeight1D P x' x ε := by
  rw [freePropagator1D_def]
  congr 1
  let M : Matrix (Fin N) (Fin N) ℝ :=
    Matrix.of fun i j : Fin N ↦
      (Real.sqrt (2 * Real.pi * ε))⁻¹ * Real.exp (-(x' i - x j) ^ 2 / (2 * ε))
  change M.det = ∑ P : Equiv.Perm (Fin N), permSampleWeight1D P x' x ε
  rw [Matrix.det_apply']
  refine Fintype.sum_bijective (fun P : Equiv.Perm (Fin N) ↦ P⁻¹) (Equiv.inv _).bijective
    _ _ fun P ↦ ?_
  rw [permSampleWeight1D_def, Equiv.Perm.sign_inv, mul_assoc]
  congr 1
  have hprod :
      (∏ i : Fin N, M (P i) i) = ∏ i : Fin N, M i (P⁻¹ i) := by
    refine Fintype.prod_bijective P P.bijective _ _ fun i ↦ ?_
    simp
  rw [hprod]
  simp only [M, Matrix.of_apply, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← Real.exp_sum, neg_div, Finset.sum_neg_distrib, ← Finset.sum_div]

private lemma sign_permSampleWeight1D {N : ℕ} (P : Equiv.Perm (Fin N))
    (x' x : Fin N → ℝ) {ε : ℝ} (hε : 0 < ε) :
    Real.sign (permSampleWeight1D P x' x ε) = ((Equiv.Perm.sign P : ℤ) : ℝ) := by
  rw [permSampleWeight1D_def, real_sign_mul, real_sign_mul]
  have hnorm_pos : 0 < ((Real.sqrt (2 * Real.pi * ε))⁻¹) ^ N := by
    refine pow_pos (inv_pos.mpr (Real.sqrt_pos.mpr ?_)) N
    positivity
  have hexp_pos : 0 < Real.exp (-∑ i : Fin N, (x' i - x (P i)) ^ 2 / (2 * ε)) :=
    Real.exp_pos _
  rw [Real.sign_of_pos hnorm_pos, Real.sign_of_pos hexp_pos, mul_one, mul_one]
  rcases Int.units_eq_one_or (Equiv.Perm.sign P) with h | h
  · simp [h]
  · simp [h, Real.sign_of_neg (show (-1 : ℝ) < 0 by norm_num)]

/-- Exact sign of a closed-loop single-permutation sampling weight in one dimension: it equals
the product of the permutation parities $\prod_{m=0}^{k-1} \mathrm{sgn}(P_m)$ and does not
vanish when adjacent configurations are distinct. -/
theorem sign_permLoopWeight1D {N k : ℕ} [NeZero k]
    (P : Fin k → Equiv.Perm (Fin N)) (γ : Fin k → Fin N → ℝ) {ε : ℝ} (hε : 0 < ε) :
    Real.sign (permLoopWeight1D P γ ε) =
      ∏ m : Fin k, ((Equiv.Perm.sign (P m) : ℤ) : ℝ) := by
  rw [permLoopWeight1D_def, real_sign_prod]
  refine Finset.prod_congr rfl fun m _ ↦ ?_
  exact sign_permSampleWeight1D (P m) (γ m) (γ (m + 1)) hε

private lemma neg_of_real_sign_eq_neg_one {a : ℝ} (h : Real.sign a = -1) : a < 0 := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · exact ha
  · simp at h
  · rw [Real.sign_of_pos ha] at h
    norm_num at h

/-- Unlike the full determinant integrand, single-permutation loop sampling suffers from a sign
problem in one dimension whenever $N \ge 2$ and $k \ge 1$: even on the strictly ordered loop
$\gamma_{m, i} = i$ where the full free-fermion loop integrand is strictly positive, choosing an
odd permutation at slice $0$ and the identity at all remaining slices yields a strictly negative
loop weight. -/
theorem exists_neg_permLoopWeight1D {N k : ℕ} (hN : 2 ≤ N) [NeZero k] {ε : ℝ} (hε : 0 < ε) :
    ∃ (γ : Fin k → Fin N → ℝ) (P : Fin k → Equiv.Perm (Fin N)),
      0 < freeLoopIntegrand1D γ ε ∧ permLoopWeight1D P γ ε < 0 := by
  let γ : Fin k → Fin N → ℝ := fun _ i ↦ (i : ℝ)
  have hfree : 0 < freeLoopIntegrand1D γ ε := by
    refine pos_of_real_sign_eq_one ?_
    rw [sign_freeLoopIntegrand1D γ hε]
    apply Real.sign_of_pos
    refine Finset.prod_pos fun m _ ↦ sq_pos_of_pos ?_
    exact vandermondeProd_pos_of_strictMono fun i j hij ↦ Nat.cast_lt.mpr hij
  let i₀ : Fin N := ⟨0, by omega⟩
  let i₁ : Fin N := ⟨1, by omega⟩
  have hi : i₀ ≠ i₁ := by
    simp [i₀, i₁, Fin.ext_iff]
  let P : Fin k → Equiv.Perm (Fin N) := fun m ↦ if m = 0 then Equiv.swap i₀ i₁ else 1
  refine ⟨γ, P, hfree, neg_of_real_sign_eq_neg_one ?_⟩
  rw [sign_permLoopWeight1D P γ hε]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin k))]
  have h0 : ((Equiv.Perm.sign (P 0) : ℤ) : ℝ) = -1 := by
    simp [P, Equiv.Perm.sign_swap hi]
  have hrest :
      (∏ m ∈ Finset.univ.erase (0 : Fin k), ((Equiv.Perm.sign (P m) : ℤ) : ℝ)) = 1 := by
    refine Finset.prod_eq_one fun m hm ↦ ?_
    have hm0 : m ≠ 0 := (Finset.mem_erase.mp hm).1
    simp [P, hm0]
  rw [h0, hrest, mul_one]

end Papers.arxiv_2407_01618
