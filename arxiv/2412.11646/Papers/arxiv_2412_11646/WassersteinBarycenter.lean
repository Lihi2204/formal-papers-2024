module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nour Jamoussi, Giuseppe Serra, Photios A.
   Stavrou, Marios Kountouris, "Information-Geometric Barycenters for Bayesian Federated
   Learning", arXiv:2412.11646 (v1), https://arxiv.org/abs/2412.11646. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.ConjSqrt
public import Papers.arxiv_2412_11646.Defs
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import PaperLib.MeasureTheory.OptimalTransport.WeightedSobolevComparison.Linearization

/-!
# Squared 2-Wasserstein Barycenter of Diagonal Gaussians

This module formalizes the squared $2$-Wasserstein ($W_2^2$) geometry and closed-form
barycenter optimality and uniqueness for $d$-dimensional mean-field Gaussian distributions from
Jamoussi, Serra, Stavrou, and Kountouris (`arXiv:2412.11646v1`), proved under standard Lean
axioms:

* `wassersteinEDist_sq_toMultivariateGaussian` and `w2SqMeanField_eq`: closed-form squared
  $2$-Wasserstein distance between diagonal multivariate Gaussians
  $\mathcal{N}(\mu_1, \mathrm{diag}(\sigma_1^2))$ and
  $\mathcal{N}(\mu_2, \mathrm{diag}(\sigma_2^2))$ on `EuclideanSpace ℝ ι`:
  $$W_2^2(p, q) = \sum_{j \in \iota} \Big((\mu_{1,j} - \mu_{2,j})^2 +
  (\sigma_{1,j} - \sigma_{2,j})^2\Big).$$
* `w2Barycenter_cov_matrix_eq` and `w2Barycenter_mean_toLp`: matrix and vector identities
  establishing that `w2Barycenter` satisfies the closed-form Bures–Wasserstein covariance formula
  $\Sigma_{W_2^2} = \left(\sum_{k=1}^N w_k \Sigma_k^{1/2}\right)^2$ and mean formula
  $\mu_{W_2^2} = \sum_{k=1}^N w_k \mu_k$.
* `w2SqMeanField_variance_bias_decomp`, `w2Barycenter_isDivergenceBarycenter`, and
  `w2Barycenter_unique_barycenter`: exact Fréchet / Bures variance–bias decomposition proving
  that `w2Barycenter` is the unique global $W_2^2$-barycenter (`WB`) solving Problem 1.

## Source correspondence

* `main.tex`:
  - Problem 1 (`\label{problem:barycenter}`, Eq. `\label{eq:barycenter1}`):
    `w2Barycenter_isDivergenceBarycenter`, `w2Barycenter_unique_barycenter`.
  - Eq. (`\label{eq:barycenter:W2}`, `main.tex:304-308`):
    `w2Barycenter_cov_matrix_eq`, `w2Barycenter_mean_toLp`, `w2Barycenter_bures_fixed_point`.
-/

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal BigOperators MatrixOrder

namespace Papers.arxiv_2412_11646

public section

/-! ### Closed-Form Squared 2-Wasserstein Distance on Diagonal Gaussians -/

private theorem eucl_norm_sq_toLp_sub {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    ‖WithLp.toLp 2 u - WithLp.toLp 2 v‖ ^ 2 = ∑ j : ι, (u j - v j) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rfl

/-- Exact squared extended $2$-Wasserstein distance between diagonal multivariate Gaussians
$\mathcal{N}(\mu_1, \mathrm{diag}(\sigma_1^2))$ and
$\mathcal{N}(\mu_2, \mathrm{diag}(\sigma_2^2))$ on `EuclideanSpace ℝ ι`. -/
theorem wassersteinEDist_sq_toMultivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p q : MeanFieldGaussianParams ι) :
    TauCeti.wassersteinEDist 2 p.toMultivariateGaussian q.toMultivariateGaussian ^ (2 : ℝ) =
      ENNReal.ofReal
        (∑ j : ι,
          ((p.mean j - q.mean j) ^ 2 + (Real.sqrt (p.var j) - Real.sqrt (q.var j)) ^ 2)) := by
  rw [MeanFieldGaussianParams.toMultivariateGaussian_def,
    MeanFieldGaussianParams.toMultivariateGaussian_def,
    MeasureTheory.wassersteinEDist_two_multivariateGaussian_diagonal_rpow_two
      _ _ p.var_pos (fun j ↦ (q.var_pos j).le),
    eucl_norm_sq_toLp_sub, ← Finset.sum_add_distrib]

/-- The extended $2$-Wasserstein distance between any two mean-field Gaussians is finite. -/
theorem wassersteinEDist_toMultivariateGaussian_ne_top {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p q : MeanFieldGaussianParams ι) :
    TauCeti.wassersteinEDist 2 p.toMultivariateGaussian q.toMultivariateGaussian ≠ ⊤ := by
  intro htop
  have hsq := wassersteinEDist_sq_toMultivariateGaussian p q
  rw [htop, ENNReal.top_rpow_of_pos zero_lt_two] at hsq
  exact ENNReal.top_ne_ofReal hsq

/-- Real-valued squared $2$-Wasserstein distance $W_2^2(p, q)$ between two mean-field Gaussian
distributions on `EuclideanSpace ℝ ι`. -/
@[expose] noncomputable def w2SqMeanField {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p q : MeanFieldGaussianParams ι) : ℝ :=
  (TauCeti.wassersteinEDist 2 p.toMultivariateGaussian q.toMultivariateGaussian).toReal ^ 2

/-- Definitional unfolding of `w2SqMeanField`. -/
theorem w2SqMeanField_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p q : MeanFieldGaussianParams ι) :
    w2SqMeanField p q =
      (TauCeti.wassersteinEDist 2 p.toMultivariateGaussian q.toMultivariateGaussian).toReal ^ 2 :=
  rfl

private theorem w2_coord_term_nonneg {ι : Type*} (p q : MeanFieldGaussianParams ι) (j : ι) :
    0 ≤ (p.mean j - q.mean j) ^ 2 + (Real.sqrt (p.var j) - Real.sqrt (q.var j)) ^ 2 :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Closed-form coordinate expansion of the squared $2$-Wasserstein distance between diagonal
Gaussian distributions:
$$W_2^2(p, q) = \sum_{j \in \iota} \Big((\mu_{1,j} - \mu_{2,j})^2 +
(\sigma_{1,j} - \sigma_{2,j})^2\Big).$$ -/
theorem w2SqMeanField_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p q : MeanFieldGaussianParams ι) :
    w2SqMeanField p q =
      ∑ j : ι, ((p.mean j - q.mean j) ^ 2 + (Real.sqrt (p.var j) - Real.sqrt (q.var j)) ^ 2) := by
  rw [w2SqMeanField_def, ← ENNReal.toReal_pow, ← ENNReal.rpow_two,
    wassersteinEDist_sq_toMultivariateGaussian,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun j _ ↦ w2_coord_term_nonneg p q j)]

/-- Nonnegativity of `w2SqMeanField`. -/
theorem w2SqMeanField_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p q : MeanFieldGaussianParams ι) :
    0 ≤ w2SqMeanField p q := by
  rw [w2SqMeanField_def]
  exact sq_nonneg _

/-- Self-distance vanishes for `w2SqMeanField`. -/
@[simp]
theorem w2SqMeanField_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : MeanFieldGaussianParams ι) :
    w2SqMeanField p p = 0 := by
  rw [w2SqMeanField_eq]
  simp

/-- Symmetry of `w2SqMeanField`. -/
theorem w2SqMeanField_comm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p q : MeanFieldGaussianParams ι) :
    w2SqMeanField p q = w2SqMeanField q p := by
  rw [w2SqMeanField_eq, w2SqMeanField_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← neg_sub (q.mean j) (p.mean j), neg_sq,
    ← neg_sub (Real.sqrt (q.var j)) (Real.sqrt (p.var j)), neg_sq]

/-- Definiteness of `w2SqMeanField`: $W_2^2(p, q) = 0$ if and only if $p = q$. -/
theorem w2SqMeanField_eq_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p q : MeanFieldGaussianParams ι) :
    w2SqMeanField p q = 0 ↔ p = q := by
  constructor
  · intro hzero
    rw [w2SqMeanField_eq,
      Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ w2_coord_term_nonneg p q j] at hzero
    ext j
    · have hj := hzero j (Finset.mem_univ j)
      have hsq : (p.mean j - q.mean j) ^ 2 = 0 :=
        le_antisymm (le_trans (le_add_of_nonneg_right (sq_nonneg _)) hj.le) (sq_nonneg _)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    · have hj := hzero j (Finset.mem_univ j)
      have hsq : (Real.sqrt (p.var j) - Real.sqrt (q.var j)) ^ 2 = 0 :=
        le_antisymm (le_trans (le_add_of_nonneg_left (sq_nonneg _)) hj.le) (sq_nonneg _)
      have hsqrt : Real.sqrt (p.var j) = Real.sqrt (q.var j) :=
        sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      exact (Real.sqrt_inj (p.var_pos j).le (q.var_pos j).le).mp hsqrt
  · rintro rfl
    exact w2SqMeanField_self p

/-- Strict positivity of `w2SqMeanField` for distinct mean-field Gaussian parameters. -/
theorem w2SqMeanField_pos_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p q : MeanFieldGaussianParams ι) :
    0 < w2SqMeanField p q ↔ p ≠ q := by
  rw [lt_iff_le_and_ne, and_iff_right (w2SqMeanField_nonneg p q), ne_comm, ne_eq,
    w2SqMeanField_eq_zero_iff]

/-- Injectivity of the canonical mapping `MeanFieldGaussianParams.toMultivariateGaussian` from
mean-field parameters to Borel measures on `EuclideanSpace ℝ ι`. -/
theorem toMultivariateGaussian_injective {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Function.Injective (MeanFieldGaussianParams.toMultivariateGaussian (ι := ι)) := by
  intro p q h
  rw [← w2SqMeanField_eq_zero_iff, w2SqMeanField_def, h,
    TauCeti.wassersteinEDist_self, ENNReal.toReal_zero, sq, mul_zero]

/-- Squared $2$-Wasserstein distance expressed as squared Euclidean distance in the square-root
Bures coordinates $F_{W_2^2}(\mu, \sigma^2) = (\mu, \sqrt{\sigma^2})$. -/
theorem w2SqMeanField_eq_fW2_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p q : MeanFieldGaussianParams ι) :
    w2SqMeanField p q =
      ∑ j : ι, (((fW2 p).1 j - (fW2 q).1 j) ^ 2 + ((fW2 p).2 j - (fW2 q).2 j) ^ 2) :=
  w2SqMeanField_eq p q

/-! ### Matrix Diagonal Square-Root and Bures Covariance Formula -/

/-- Operator square root of the diagonal covariance matrix $\Sigma = \mathrm{diag}(\sigma^2)$ of a
mean-field Gaussian parameter vector. -/
theorem cfc_sqrt_diagonal_var {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : MeanFieldGaussianParams ι) :
    CFC.sqrt (Matrix.diagonal ψ.var) = Matrix.diagonal (fun j ↦ Real.sqrt (ψ.var j)) :=
  MeasureTheory.cfc_sqrt_diagonal fun j ↦ (ψ.var_pos j).le

private theorem sum_smul_diagonal {ι κ : Type*} [Fintype κ] [DecidableEq ι]
    (c : κ → ℝ) (v : κ → ι → ℝ) :
    ∑ k, c k • Matrix.diagonal (v k) = Matrix.diagonal (fun j ↦ ∑ k, c k * v k j) := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

private theorem diagonal_sq {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℝ) :
    (Matrix.diagonal v) ^ 2 = Matrix.diagonal (fun j ↦ (v j) ^ 2) := by
  rw [sq, Matrix.diagonal_mul_diagonal]
  congr 1
  ext j
  rw [sq]

/-- Closed-form matrix covariance identity (Eq. `\eqref{eq:barycenter:W2}`) for the squared
$2$-Wasserstein barycenter of diagonal Gaussians:
$$\Sigma_{W_2^2} = \left(\sum_{k \in \kappa} w_k \Sigma_k^{1/2}\right)^2.$$ -/
theorem w2Barycenter_cov_matrix_eq {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (w : SimplexWeights κ) (p : κ → MeanFieldGaussianParams ι) :
    Matrix.diagonal (w2Barycenter w p).var =
      (∑ k, w.weights k • CFC.sqrt (Matrix.diagonal (p k).var)) ^ 2 := by
  simp_rw [cfc_sqrt_diagonal_var]
  rw [sum_smul_diagonal, diagonal_sq]
  rfl

/-- Vector mean identity (Eq. `\eqref{eq:barycenter:W2}`) for the squared $2$-Wasserstein
barycenter on `EuclideanSpace ℝ ι`:
$$\mu_{W_2^2} = \sum_{k \in \kappa} w_k \mu_k.$$ -/
theorem w2Barycenter_mean_toLp {ι κ : Type*} [Fintype κ]
    (w : SimplexWeights κ) (p : κ → MeanFieldGaussianParams ι) :
    WithLp.toLp 2 (w2Barycenter w p).mean =
      ∑ k, w.weights k • WithLp.toLp 2 (p k).mean := by
  ext j
  simp [w2Barycenter_mean]

/-- Agueh–Carlier matrix fixed-point equation satisfied by the diagonal covariance matrix
$\Sigma_* = \mathrm{diag}(\sigma_{W_2^2}^2)$ of `w2Barycenter`:
$$\Sigma_* = \sum_{k \in \kappa} w_k \left(\Sigma_*^{1/2} \Sigma_k \Sigma_*^{1/2}\right)^{1/2}.$$ -/
theorem w2Barycenter_bures_fixed_point {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (w : SimplexWeights κ) (p : κ → MeanFieldGaussianParams ι) :
    let S := Matrix.diagonal (w2Barycenter w p).var
    ∑ k, w.weights k • CFC.sqrt (CFC.sqrt S * Matrix.diagonal (p k).var * CFC.sqrt S) = S := by
  intro S
  have hS : CFC.sqrt S = Matrix.diagonal (fun j ↦ ∑ k, w.weights k * Real.sqrt ((p k).var j)) := by
    dsimp [S]
    rw [cfc_sqrt_diagonal_var]
    congr 1
    ext j
    exact w2Barycenter_sqrt_var w p j
  have hterm : ∀ k : κ,
      CFC.sqrt (CFC.sqrt S * Matrix.diagonal (p k).var * CFC.sqrt S) =
        Matrix.diagonal (fun j ↦
          (∑ l, w.weights l * Real.sqrt ((p l).var j)) * Real.sqrt ((p k).var j)) := by
    intro k
    rw [hS, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
      MeasureTheory.cfc_sqrt_diagonal]
    · congr 1
      ext j
      have hbar_nonneg : 0 ≤ ∑ l, w.weights l * Real.sqrt ((p l).var j) :=
        (w.sum_mul_pos fun l ↦ Real.sqrt_pos.2 ((p l).var_pos j)).le
      rw [show (∑ l, w.weights l * Real.sqrt ((p l).var j)) * (p k).var j *
            (∑ l, w.weights l * Real.sqrt ((p l).var j)) =
          (∑ l, w.weights l * Real.sqrt ((p l).var j)) ^ 2 * (p k).var j by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hbar_nonneg]
    · intro j
      have hbar_nonneg : 0 ≤ ∑ l, w.weights l * Real.sqrt ((p l).var j) :=
        (w.sum_mul_pos fun l ↦ Real.sqrt_pos.2 ((p l).var_pos j)).le
      exact mul_nonneg (mul_nonneg hbar_nonneg ((p k).var_pos j).le) hbar_nonneg
  simp_rw [hterm]
  rw [sum_smul_diagonal]
  dsimp [S]
  congr 1
  ext j
  rw [w2Barycenter_var, sq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-! ### Exact Variance–Bias Decomposition, Optimality, and Uniqueness -/

/-- Exact Fréchet variance–bias identity for simplex-weighted squared Euclidean deviations on
$\mathbb{R}$:
$$\sum_{k \in \kappa} w_k (x_k - y)^2 = \sum_{k \in \kappa} w_k (x_k - \bar{x})^2 + (\bar{x} - y)^2,
\qquad \bar{x} = \sum_{k \in \kappa} w_k x_k.$$ -/
theorem SimplexWeights.weighted_sq_sub_eq {κ : Type*} [Fintype κ]
    (w : SimplexWeights κ) (x : κ → ℝ) (y : ℝ) :
    let xBar := ∑ k, w.weights k * x k
    ∑ k, w.weights k * (x k - y) ^ 2 =
      ∑ k, w.weights k * (x k - xBar) ^ 2 + (xBar - y) ^ 2 := by
  intro xBar
  have hexpand : ∀ k : κ,
      w.weights k * (x k - y) ^ 2 =
        w.weights k * (x k - xBar) ^ 2 +
          2 * (xBar - y) * (w.weights k * x k - w.weights k * xBar) +
          w.weights k * (xBar - y) ^ 2 := fun k ↦ by ring
  simp_rw [hexpand, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  have hcross : ∑ k, (w.weights k * x k - w.weights k * xBar) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, w.sum_eq_one, one_mul]
    exact sub_self xBar
  rw [hcross, w.sum_eq_one]
  ring

/-- **Exact Bures–Wasserstein Variance–Bias Decomposition**: for any simplex weights
$w \in \Delta_\kappa$, client mean-field Gaussian parameters $\{p_k\}_{k \in \kappa}$, and
candidate distribution $q$,
$$\sum_{k \in \kappa} w_k W_2^2(p_k, q) =
\sum_{k \in \kappa} w_k W_2^2(p_k, p^*_{W_2^2}) + W_2^2(p^*_{W_2^2}, q),$$
where $p^*_{W_2^2} = \mathrm{w2Barycenter}\;w\;p$. -/
theorem w2SqMeanField_variance_bias_decomp {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (w : SimplexWeights κ) (p : κ → MeanFieldGaussianParams ι) (q : MeanFieldGaussianParams ι) :
    ∑ k, w.weights k * w2SqMeanField (p k) q =
      ∑ k, w.weights k * w2SqMeanField (p k) (w2Barycenter w p) +
        w2SqMeanField (w2Barycenter w p) q := by
  simp_rw [w2SqMeanField_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs =>
    lhs
    rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [mul_add, Finset.sum_add_distrib]
  have hmean := w.weighted_sq_sub_eq (fun k ↦ (p k).mean j) (q.mean j)
  dsimp only at hmean
  rw [← w2Barycenter_mean w p j] at hmean
  have hstd := w.weighted_sq_sub_eq (fun k ↦ Real.sqrt ((p k).var j)) (Real.sqrt (q.var j))
  dsimp only at hstd
  rw [← w2Barycenter_sqrt_var w p j] at hstd
  linarith

/-- **Global Optimality of `w2Barycenter` (Problem 1, Eq. `\eqref{eq:barycenter:W2}`)**:
`w2Barycenter w p` is a global minimizer of $\sum_{k \in \kappa} w_k W_2^2(p_k, q)$ over all
mean-field Gaussian parameters $q$. -/
theorem w2Barycenter_isDivergenceBarycenter {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (w : SimplexWeights κ) (p : κ → MeanFieldGaussianParams ι) :
    IsDivergenceBarycenter Set.univ w2SqMeanField w p (w2Barycenter w p) := by
  refine ⟨Set.mem_univ _, fun q _ ↦ ?_⟩
  rw [w2SqMeanField_variance_bias_decomp w p q]
  exact le_add_of_nonneg_right (w2SqMeanField_nonneg (w2Barycenter w p) q)

/-- **Strict Uniqueness of `w2Barycenter` (Problem 1, Eq. `\eqref{eq:barycenter:W2}`)**:
any global minimizer $q$ of $\sum_{k \in \kappa} w_k W_2^2(p_k, q)$ coincides with
`w2Barycenter w p`. -/
theorem w2Barycenter_unique_barycenter {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (w : SimplexWeights κ) (p : κ → MeanFieldGaussianParams ι) {q : MeanFieldGaussianParams ι}
    (hq : IsDivergenceBarycenter Set.univ w2SqMeanField w p q) :
    q = w2Barycenter w p := by
  have hle := hq.2 (w2Barycenter w p) (Set.mem_univ _)
  rw [w2SqMeanField_variance_bias_decomp w p q] at hle
  have hw2_le : w2SqMeanField (w2Barycenter w p) q ≤ 0 := by linarith
  have hw2_eq : w2SqMeanField (w2Barycenter w p) q = 0 :=
    le_antisymm hw2_le (w2SqMeanField_nonneg (w2Barycenter w p) q)
  exact ((w2SqMeanField_eq_zero_iff (w2Barycenter w p) q).mp hw2_eq).symm

/-- Complete characterization of global $W_2^2$-barycenters on mean-field Gaussian parameters. -/
theorem w2Barycenter_isDivergenceBarycenter_iff {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (w : SimplexWeights κ) (p : κ → MeanFieldGaussianParams ι)
    (q : MeanFieldGaussianParams ι) :
    IsDivergenceBarycenter Set.univ w2SqMeanField w p q ↔ q = w2Barycenter w p :=
  ⟨w2Barycenter_unique_barycenter w p, fun h ↦ h ▸ w2Barycenter_isDivergenceBarycenter w p⟩

/-- Constrained optimality and uniqueness: if `w2Barycenter w p` belongs to a submanifold
$M$, then it is the unique $W_2^2$-barycenter on $M$. -/
theorem w2Barycenter_isDivergenceBarycenter_of_mem {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] {M : Set (MeanFieldGaussianParams ι)} (w : SimplexWeights κ)
    (p : κ → MeanFieldGaussianParams ι) (hmem : w2Barycenter w p ∈ M) :
    IsDivergenceBarycenter M w2SqMeanField w p (w2Barycenter w p) :=
  ⟨hmem, fun q _ ↦ (w2Barycenter_isDivergenceBarycenter w p).2 q (Set.mem_univ q)⟩

/-- Strict uniqueness on any subset $M$ containing `w2Barycenter w p`. -/
theorem w2Barycenter_unique_of_mem {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {M : Set (MeanFieldGaussianParams ι)} (w : SimplexWeights κ)
    (p : κ → MeanFieldGaussianParams ι) (hmem : w2Barycenter w p ∈ M)
    {q : MeanFieldGaussianParams ι}
    (hq : IsDivergenceBarycenter M w2SqMeanField w p q) :
    q = w2Barycenter w p := by
  have hle := hq.2 (w2Barycenter w p) hmem
  rw [w2SqMeanField_variance_bias_decomp w p q] at hle
  have hw2_le : w2SqMeanField (w2Barycenter w p) q ≤ 0 := by linarith
  have hw2_eq : w2SqMeanField (w2Barycenter w p) q = 0 :=
    le_antisymm hw2_le (w2SqMeanField_nonneg (w2Barycenter w p) q)
  exact ((w2SqMeanField_eq_zero_iff (w2Barycenter w p) q).mp hw2_eq).symm

/-- Idempotence of the squared $2$-Wasserstein barycenter when all client distributions equal
$p_0$. -/
@[simp]
theorem w2Barycenter_const {ι κ : Type*} [Fintype κ]
    (w : SimplexWeights κ) (p₀ : MeanFieldGaussianParams ι) :
    w2Barycenter w (fun _ ↦ p₀) = p₀ := by
  ext j
  · simp [w2Barycenter_mean, ← Finset.sum_mul, w.sum_eq_one]
  · simp [w2Barycenter_var, ← Finset.sum_mul, w.sum_eq_one, Real.sq_sqrt (p₀.var_pos j).le]

end

end Papers.arxiv_2412_11646
