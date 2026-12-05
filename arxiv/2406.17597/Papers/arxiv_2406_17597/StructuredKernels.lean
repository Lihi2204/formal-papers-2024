module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kim Batselier, "Constructing structured
   tensor priors for Bayesian inverse problems", arXiv:2406.17597 (v1),
   https://arxiv.org/abs/2406.17597. Original paper copyright (c) 2024 Kim Batselier, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Rev
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Papers.arxiv_2406_17597.BayesianPosterior
import PaperLib.LinearAlgebra.Matrix.Woodbury

/-!
# Structured Tensor Kernel Functions and Centrosymmetric Polynomial Kernel (`arXiv:2406.17597v1`)

This module formalizes Subsection 6.3 and Example 6.1 of Kim Batselier, *Constructing structured
tensor priors for Bayesian inverse problems*, `arXiv:2406.17597v1`
(`ex_article.tex`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_17597.structuredKernelMatrix`,
  `Papers.arxiv_2406_17597.structuredKernelEval`,
  `Papers.arxiv_2406_17597.dual_structuredKernel_eq_posteriorMean`,
  `Papers.arxiv_2406_17597.dual_structuredKernel_zero_eq_posteriorMean`:
  dual structured kernel matrix $\boldsymbol{K} = \boldsymbol{\Phi} \boldsymbol{P}_0
  \boldsymbol{\Phi}^T$, kernel evaluation $k(\boldsymbol{u}, \boldsymbol{v}) =
  \boldsymbol{u}^T \boldsymbol{P}_0 \boldsymbol{v}$, positive (semi-)definiteness, and recovery
  of the Bayesian posterior mean $\boldsymbol{w}_+$.
* `Papers.arxiv_2406_17597.polyAugVec`, `Papers.arxiv_2406_17597.polyFeatureVec`,
  `Papers.arxiv_2406_17597.centrosymPolyCov`,
  `Papers.arxiv_2406_17597.structuredKernelEval_centrosymPolyCov_polyFeatureVec`:
  degree-$d$ Kronecker polynomial features, centrosymmetric prior covariance
  $\frac{1}{2}(\boldsymbol{I} + \boldsymbol{J}) = \mathrm{permCovMatrix}(\boldsymbol{J})$, and
  closed-form Kronecker kernel evaluation avoiding explicit feature-vector construction.

## Source correspondence

* Subsection 6.3 & Example 6.1 (`ex_article.tex:754-780`): `structuredKernelMatrix`,
  `structuredKernelEval`, `structuredKernelMatrix_apply`, `posSemidef_structuredKernelMatrix`,
  `posDef_structuredKernelMatrix_add`, `dual_structuredKernel_eq_posteriorMean`,
  `dual_structuredKernel_zero_eq_posteriorMean`, `polyAugVec`, `polyFeatureVec`,
  `structuredKernelEval_one_polyFeatureVec`, `coordRevMatrix`, `centrosymPolyCov`,
  `centrosymPolyCov_eq_permCovMatrix`, `structuredKernelEval_centrosymPolyCov_polyFeatureVec`.

## Formalization Notes

None in this module (note that the displayed dual system $(\boldsymbol{\Phi}\boldsymbol{P}_0
\boldsymbol{\Phi}^T + \boldsymbol{\Sigma})\boldsymbol{v} = \boldsymbol{y}$ in `ex_article.tex:757`
corresponds to zero prior mean $\boldsymbol{w}_0 = \boldsymbol{0}$, proved in
`dual_structuredKernel_zero_eq_posteriorMean`, with general prior mean $\boldsymbol{w}_0$ covered
by `dual_structuredKernel_eq_posteriorMean`).
-/

public section

namespace Papers.arxiv_2406_17597

open Matrix
open scoped BigOperators

/-! ### 1. Dual structured tensor kernel formulation -/

/-- Dual structured kernel matrix $\boldsymbol{K} = \boldsymbol{\Phi} \boldsymbol{P}_0
\boldsymbol{\Phi}^T \in \mathbb{R}^{N \times N}$. -/
def structuredKernelMatrix {N n : Type*} [Fintype n] (Φ : Matrix N n ℝ) (P₀ : Matrix n n ℝ) :
    Matrix N N ℝ :=
  Φ * P₀ * Φᵀ

theorem structuredKernelMatrix_def {N n : Type*} [Fintype n] (Φ : Matrix N n ℝ)
    (P₀ : Matrix n n ℝ) :
    structuredKernelMatrix Φ P₀ = Φ * P₀ * Φᵀ := by rfl

/-- Structured tensor kernel bilinear evaluation
$k(\boldsymbol{u}, \boldsymbol{v}) = \boldsymbol{u}^T \boldsymbol{P}_0 \boldsymbol{v}$. -/
def structuredKernelEval {n : Type*} [Fintype n] (P₀ : Matrix n n ℝ) (u v : n → ℝ) : ℝ :=
  u ⬝ᵥ (P₀ *ᵥ v)

theorem structuredKernelEval_def {n : Type*} [Fintype n] (P₀ : Matrix n n ℝ) (u v : n → ℝ) :
    structuredKernelEval P₀ u v = u ⬝ᵥ (P₀ *ᵥ v) := by rfl

@[simp, grind =]
theorem structuredKernelMatrix_apply {N n : Type*} [Fintype n] (Φ : Matrix N n ℝ)
    (P₀ : Matrix n n ℝ) (i j : N) :
    structuredKernelMatrix Φ P₀ i j = structuredKernelEval P₀ (Φ i) (Φ j) := by
  simp only [structuredKernelMatrix, structuredKernelEval, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  ring

/-- For any positive semidefinite prior covariance `P₀`, `structuredKernelMatrix Φ P₀` is
positive semidefinite. -/
theorem posSemidef_structuredKernelMatrix {N n : Type*} [Fintype n] [Finite N]
    (Φ : Matrix N n ℝ) {P₀ : Matrix n n ℝ} (hP₀ : P₀.PosSemidef) :
    (structuredKernelMatrix Φ P₀).PosSemidef := by
  rw [structuredKernelMatrix_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hP₀.mul_mul_conjTranspose_same Φ

/-- When `P₀` is positive semidefinite and `Se` is positive definite, the regularized kernel
matrix `structuredKernelMatrix Φ P₀ + Se` is positive definite. -/
theorem posDef_structuredKernelMatrix_add {N n : Type*} [Fintype n] [Finite N]
    (Φ : Matrix N n ℝ) {P₀ : Matrix n n ℝ} (hP₀ : P₀.PosSemidef) {Se : Matrix N N ℝ}
    (hSe : Se.PosDef) :
    (structuredKernelMatrix Φ P₀ + Se).PosDef := by
  rw [add_comm, structuredKernelMatrix_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hSe.add_mul_posSemidef_mul_conjTranspose hP₀ Φ

/-- Dual structured kernel recovery of the Bayesian posterior mean: if `v` solves
`(structuredKernelMatrix Φ P₀ + Se) *ᵥ v = y - Φ *ᵥ w₀`, then
`w₀ + (P₀ * Φᵀ) *ᵥ v = posteriorMean w₀ P₀ Φ Se y`. -/
theorem dual_structuredKernel_eq_posteriorMean {N n : Type*} [Fintype n] [DecidableEq n]
    [Fintype N] [DecidableEq N] (w₀ : n → ℝ) {P₀ : Matrix n n ℝ} (hP₀ : P₀.PosDef)
    (Φ : Matrix N n ℝ) {Se : Matrix N N ℝ} (hSe : Se.PosDef) (y v : N → ℝ)
    (hv : (structuredKernelMatrix Φ P₀ + Se) *ᵥ v = y - Φ *ᵥ w₀) :
    w₀ + (P₀ * Φᵀ) *ᵥ v = posteriorMean w₀ P₀ Φ Se y := by
  rw [structuredKernelMatrix_def] at hv
  exact add_mul_transpose_mulVec_eq_posteriorMean hP₀ Φ hSe w₀ y v hv

/-- Zero-prior-mean specialization of dual structured kernel recovery: if `v` solves
`(structuredKernelMatrix Φ P₀ + Se) *ᵥ v = y`, then
`(P₀ * Φᵀ) *ᵥ v = posteriorMean 0 P₀ Φ Se y`. -/
theorem dual_structuredKernel_zero_eq_posteriorMean {N n : Type*} [Fintype n] [DecidableEq n]
    [Fintype N] [DecidableEq N] {P₀ : Matrix n n ℝ} (hP₀ : P₀.PosDef)
    (Φ : Matrix N n ℝ) {Se : Matrix N N ℝ} (hSe : Se.PosDef) (y v : N → ℝ)
    (hv : (structuredKernelMatrix Φ P₀ + Se) *ᵥ v = y) :
    (P₀ * Φᵀ) *ᵥ v = posteriorMean 0 P₀ Φ Se y := by
  simpa using dual_structuredKernel_eq_posteriorMean 0 hP₀ Φ hSe y v (by simpa using hv)

/-! ### 2. Centrosymmetric polynomial kernel -/

/-- Augmented feature factor $\begin{pmatrix} \gamma & \boldsymbol{x}^T \end{pmatrix}^T \in
\mathbb{R}^{m+1}$ prepending scalar constant $\gamma = \sqrt{c}$ to $\boldsymbol{x} \in
\mathbb{R}^m$. -/
def polyAugVec {m : ℕ} (γ : ℝ) (x : Fin m → ℝ) : Fin (m + 1) → ℝ :=
  Fin.cons γ x

theorem polyAugVec_def {m : ℕ} (γ : ℝ) (x : Fin m → ℝ) :
    polyAugVec γ x = Fin.cons γ x := by rfl

@[simp, grind =]
theorem polyAugVec_zero {m : ℕ} (γ : ℝ) (x : Fin m → ℝ) :
    polyAugVec γ x 0 = γ := by rfl

@[simp, grind =]
theorem polyAugVec_succ {m : ℕ} (γ : ℝ) (x : Fin m → ℝ) (i : Fin m) :
    polyAugVec γ x i.succ = x i := by rfl

/-- Degree-`d` Kronecker polynomial feature vector
$\boldsymbol{\varphi}(\boldsymbol{x}) = \bigotimes_{k=1}^d \begin{pmatrix} \gamma &
\boldsymbol{x}^T \end{pmatrix}^T$. -/
def polyFeatureVec (d : ℕ) {m : ℕ} (γ : ℝ) (x : Fin m → ℝ) :
    Fin (∏ _ : Fin d, (m + 1)) → ℝ :=
  Matrix.iteratedKroneckerVec (fun _ : Fin d ↦ polyAugVec γ x)

theorem polyFeatureVec_def (d : ℕ) {m : ℕ} (γ : ℝ) (x : Fin m → ℝ) :
    polyFeatureVec d γ x =
      Matrix.iteratedKroneckerVec (fun _ : Fin d ↦ polyAugVec γ x) := by rfl

/-- Polynomial kernel evaluation under unit prior covariance:
`structuredKernelEval 1 (polyFeatureVec d γ xᵢ) (polyFeatureVec d γ xⱼ)` equals
`(γ ^ 2 + xᵢ ⬝ᵥ xⱼ) ^ d`. -/
theorem structuredKernelEval_one_polyFeatureVec (d : ℕ) {m : ℕ} (γ : ℝ)
    (xᵢ xⱼ : Fin m → ℝ) :
    structuredKernelEval
      (1 : Matrix (Fin (∏ _ : Fin d, (m + 1))) (Fin (∏ _ : Fin d, (m + 1))) ℝ)
      (polyFeatureVec d γ xᵢ) (polyFeatureVec d γ xⱼ) = (γ ^ 2 + xᵢ ⬝ᵥ xⱼ) ^ d := by
  rw [structuredKernelEval_def, Matrix.one_mulVec, polyFeatureVec_def, polyFeatureVec_def,
    Matrix.dotProduct_iteratedKroneckerVec]
  have haug : polyAugVec γ xᵢ ⬝ᵥ polyAugVec γ xⱼ = γ ^ 2 + xᵢ ⬝ᵥ xⱼ := by
    simp [polyAugVec_def, dotProduct, Fin.sum_univ_succ, sq]
  simp [haug]

/-- Coordinate-reversal (exchange) matrix $\boldsymbol{J} \in \mathbb{R}^{J \times J}$
associated to `Fin.revPerm`. -/
def coordRevMatrix (J : ℕ) : Matrix (Fin J) (Fin J) ℝ :=
  Fin.revPerm.permMatrix ℝ

theorem coordRevMatrix_def (J : ℕ) :
    coordRevMatrix J = Fin.revPerm.permMatrix ℝ := by rfl

/-- Centrosymmetric prior covariance matrix
$\boldsymbol{P}_0 = \frac{1}{2}(\boldsymbol{I} + \boldsymbol{J})$ on
$\mathbb{R}^{\prod_{k=1}^d J}$. -/
noncomputable def centrosymPolyCov (d J : ℕ) :
    Matrix (Fin (∏ _ : Fin d, J)) (Fin (∏ _ : Fin d, J)) ℝ :=
  (2 : ℝ)⁻¹ • (1 + Fin.revPerm.permMatrix ℝ)

theorem centrosymPolyCov_def (d J : ℕ) :
    centrosymPolyCov d J = (2 : ℝ)⁻¹ • (1 + Fin.revPerm.permMatrix ℝ) := by rfl

private lemma revPerm_sq_eq_one (N : ℕ) :
    (Fin.revPerm.permMatrix ℝ : Matrix (Fin N) (Fin N) ℝ) ^ 2 = 1 := by
  rw [sq, ← Matrix.permMatrix_mul]
  have hrev : (Fin.revPerm : Equiv.Perm (Fin N)) * Fin.revPerm = 1 := by
    ext i
    exact congr_arg Fin.val (Fin.rev_involutive i)
  rw [hrev, Matrix.permMatrix_one]

/-- The centrosymmetric covariance `centrosymPolyCov d J` equals the canonical
permutation-averaged covariance `permCovMatrix (Fin.revPerm.permMatrix ℝ)` for every `d` and
`J`. -/
theorem centrosymPolyCov_eq_permCovMatrix (d J : ℕ) :
    centrosymPolyCov d J =
      permCovMatrix (Fin.revPerm.permMatrix ℝ :
        Matrix (Fin (∏ _ : Fin d, J)) (Fin (∏ _ : Fin d, J)) ℝ) := by
  set N := ∏ _ : Fin d, J
  set P : Matrix (Fin N) (Fin N) ℝ := Fin.revPerm.permMatrix ℝ
  by_cases hN : N ≤ 1
  · have hsub : Subsingleton (Fin N) := Fin.subsingleton_iff_le_one.mpr hN
    have hrev1 : (Fin.revPerm : Equiv.Perm (Fin N)) = 1 := by
      ext i
      exact congr_arg Fin.val (Subsingleton.elim _ _)
    have hP1 : P = 1 := by
      dsimp [P]
      rw [hrev1, Matrix.permMatrix_one]
    rw [centrosymPolyCov_def, permCovMatrix_def]
    change (2 : ℝ)⁻¹ • (1 + P) =
      (permOrder P : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 (permOrder P), P ^ k
    rw [hP1, permOrder_def, orderOf_one, ← two_smul ℝ (1 : Matrix (Fin N) (Fin N) ℝ), smul_smul]
    norm_num
  · push Not at hN
    have hP_ne_one : P ≠ 1 := by
      intro h1
      let i₀ : Fin N := ⟨0, by omega⟩
      have hv := congr_fun
        (congr_arg (fun M : Matrix (Fin N) (Fin N) ℝ ↦ M *ᵥ Pi.single i₀ 1) h1)
        (Fin.revPerm i₀)
      rw [Matrix.one_mulVec] at hv
      have hlhs : (P *ᵥ Pi.single i₀ (1 : ℝ)) (Fin.revPerm i₀) = 1 := by
        dsimp [P]
        rw [Matrix.permMatrix_mulVec]
        simp [Function.comp_apply]
      have hrhs : (Pi.single i₀ (1 : ℝ) : Fin N → ℝ) (Fin.revPerm i₀) = 0 := by
        apply Pi.single_eq_of_ne
        intro heq
        have hval := congr_arg Fin.val heq
        change N - (0 + 1) = 0 at hval
        omega
      linarith
    have hP2 : P ^ 2 = 1 := revPerm_sq_eq_one N
    have hord : permOrder P = 2 := by
      rw [permOrder_def]
      exact orderOf_eq_prime hP2 hP_ne_one
    rw [centrosymPolyCov_def, permCovMatrix_def]
    change (2 : ℝ)⁻¹ • (1 + P) =
      (permOrder P : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 (permOrder P), P ^ k
    rw [hord]
    have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
    rw [hIcc, Finset.sum_pair (by decide), pow_one, hP2, add_comm P 1]
    norm_num

private lemma colMajorEquiv_revPerm (d J : ℕ) (i : Fin d → Fin J) :
    Matrix.colMajorEquiv (fun _ : Fin d ↦ J) (fun k ↦ Fin.revPerm (i k)) =
      Fin.revPerm (Matrix.colMajorEquiv (fun _ : Fin d ↦ J) i) := by
  by_cases hd : d = 0
  · subst hd
    apply Fin.ext
    have h1 := (Matrix.colMajorEquiv (fun _ : Fin 0 ↦ J) (fun k ↦ Fin.revPerm (i k))).is_lt
    have h2 := (Fin.revPerm (Matrix.colMajorEquiv (fun _ : Fin 0 ↦ J) i)).is_lt
    simp only [Finset.univ_eq_empty, Finset.prod_empty] at h1 h2
    omega
  · by_cases hJ : J = 0
    · subst hJ
      exact Fin.elim0 (i ⟨0, Nat.pos_of_ne_zero hd⟩)
    · apply Fin.ext
      rw [Matrix.val_colMajorEquiv]
      change ∑ k : Fin d, ((i k).rev : ℕ) * ∏ _ : Fin k, J =
        (∏ _ : Fin d, J) - ((Matrix.colMajorEquiv (fun _ : Fin d ↦ J) i : ℕ) + 1)
      rw [Matrix.val_colMajorEquiv]
      have hgeom : ∀ r : ℕ, (∑ k ∈ Finset.range r, (J - 1) * J ^ k) + 1 = J ^ r := by
        intro r
        induction r with
        | zero => simp
        | succ r ih =>
          rw [Finset.sum_range_succ, add_right_comm, ih, pow_succ]
          cases J with
          | zero => contradiction
          | succ J' => simp; ring
      have hsplit : ∑ k : Fin d, ((i k).rev : ℕ) * J ^ (k : ℕ) +
          ∑ k : Fin d, (i k : ℕ) * J ^ (k : ℕ) =
          ∑ k : Fin d, (J - 1) * J ^ (k : ℕ) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← add_mul]
        congr 1
        have hilt : (i k : ℕ) < J := (i k).is_lt
        change J - ((i k : ℕ) + 1) + (i k : ℕ) = J - 1
        omega
      have hprod_d : (∏ _ : Fin d, J) = J ^ d := by simp
      have hprod_k : ∀ k : Fin d, (∏ _ : Fin k, J) = J ^ (k : ℕ) := fun k ↦ by simp
      simp only [hprod_d, hprod_k]
      have hrange : ∑ k : Fin d, (J - 1) * J ^ (k : ℕ) =
          ∑ k ∈ Finset.range d, (J - 1) * J ^ k := by
        rw [← Fin.sum_univ_eq_sum_range]
      have hg := hgeom d
      omega

private lemma revPerm_permMatrix_mulVec_iteratedKroneckerVec (d J : ℕ)
    (u : Fin d → Fin J → ℝ) :
    (Fin.revPerm.permMatrix ℝ : Matrix (Fin (∏ _ : Fin d, J)) (Fin (∏ _ : Fin d, J)) ℝ) *ᵥ
      Matrix.iteratedKroneckerVec u =
      Matrix.iteratedKroneckerVec (fun k ↦ coordRevMatrix J *ᵥ u k) := by
  ext p
  obtain ⟨i, rfl⟩ := (Matrix.colMajorEquiv (fun _ : Fin d ↦ J)).surjective p
  rw [Matrix.permMatrix_mulVec, Function.comp_apply, ← colMajorEquiv_revPerm,
    Matrix.iteratedKroneckerVec_colMajorEquiv, Matrix.iteratedKroneckerVec_colMajorEquiv]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [coordRevMatrix_def, Matrix.permMatrix_mulVec, Function.comp_apply]

/-- Exact closed-form evaluation of the centrosymmetric polynomial kernel via Kronecker
factorization of the reversal matrix: evaluating `structuredKernelEval` at
`centrosymPolyCov d (m + 1)` on `polyFeatureVec d γ xᵢ` and `polyFeatureVec d γ xⱼ` yields
`2⁻¹ * (γ ^ 2 + xᵢ ⬝ᵥ xⱼ) ^ d +
2⁻¹ * (polyAugVec γ xᵢ ⬝ᵥ (coordRevMatrix (m + 1) *ᵥ polyAugVec γ xⱼ)) ^ d`. -/
theorem structuredKernelEval_centrosymPolyCov_polyFeatureVec (d : ℕ) {m : ℕ} (γ : ℝ)
    (xᵢ xⱼ : Fin m → ℝ) :
    structuredKernelEval (centrosymPolyCov d (m + 1))
      (polyFeatureVec d γ xᵢ) (polyFeatureVec d γ xⱼ) =
      (2 : ℝ)⁻¹ * (γ ^ 2 + xᵢ ⬝ᵥ xⱼ) ^ d +
        (2 : ℝ)⁻¹ * (polyAugVec γ xᵢ ⬝ᵥ (coordRevMatrix (m + 1) *ᵥ polyAugVec γ xⱼ)) ^ d := by
  have h1 := structuredKernelEval_one_polyFeatureVec d γ xᵢ xⱼ
  rw [structuredKernelEval_def] at h1 ⊢
  rw [centrosymPolyCov_def, Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul,
    dotProduct_add, smul_eq_mul, mul_add, h1]
  congr 2
  rw [polyFeatureVec_def, polyFeatureVec_def, revPerm_permMatrix_mulVec_iteratedKroneckerVec,
    Matrix.dotProduct_iteratedKroneckerVec]
  simp

end Papers.arxiv_2406_17597
