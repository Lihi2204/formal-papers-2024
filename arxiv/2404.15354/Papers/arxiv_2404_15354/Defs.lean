module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guoming Li, Jian Yang, Shangsong Liang,
   Dongsheng Luo, "Polynomial Selection in Spectral Graph Neural Networks: An Error-Sum of
   Function Slices Approach", arXiv:2404.15354 (v1), https://arxiv.org/abs/2404.15354, DOI:
   https://doi.org/10.1145/3696410.3714760. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.NormalizedLaplacian
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.RingTheory.Polynomial.Basic

import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.MeasureTheory.Measure.Restrict

/-!
# Spectral Graph Filtering and Function-Slice Decompositions

This module formalizes the normalized graph Laplacian eigendecomposition, spectral and polynomial
graph filters, multi-layer spectral graph neural network updates, and eigenvalue-indexed function
slices from Sections 2 and 3 of Li, Yang, Liang, and Luo (`arXiv:2404.15354v1`).

## Main declarations

* `Papers.«arxiv-2404.15354».normLapEigenvaluesAsc` and
  `Papers.«arxiv-2404.15354».normLapEigenvectors`: ascending eigenvalues `0 = λ₀ ≤ … ≤ λₙ₋₁ ≤ 2`
  and paired orthogonal eigenvector matrix of `SimpleGraph.normLapMatrix`.
* `Papers.«arxiv-2404.15354».spectralFilterVec`, `Papers.«arxiv-2404.15354».spectralFilterMat`,
  `Papers.«arxiv-2404.15354».polyGraphFilterVec`, and `Papers.«arxiv-2404.15354».spectralGNNLayer`:
  pointwise spectral filtering, polynomial graph convolution, and multi-layer spectral GNN update.
* `Papers.«arxiv-2404.15354».closedFunctionSlice`, `Papers.«arxiv-2404.15354».sliceInterval`, and
  `Papers.«arxiv-2404.15354».functionSlice`: literal closed-interval slices and pairwise-disjoint
  half-open interval slices partitioning `[0, 2]`.

## Source correspondence

* Section 2 (`TFGNN.tex:295-330`, `eq:graph-filtering`, `eq:graph-filtering-polynomial-graphwise`,
  `eq:spectralgnns`): `normLapEigenvaluesAsc`, `normLapEigenvectors`,
  `normLapMatrix_eq_spectral`, `spectralFilterVec`, `polyGraphFilterVec`,
  `spectralFilterVec_poly_eq_polyGraphFilterVec`, `spectralGNNLayer`, `spectralGNNHidden`.
* Definition 3.1 (`TFGNN.tex:343-366`, `def:function-slices`, `eq:function-slices-1`,
  `eq:function-slices-2`): `closedFunctionSlice`, `functionSlice`, `sum_functionSlice_eq_of_mem`.

## Formalization notes

In `TFGNN.tex:349-365` (`def:function-slices`), closed intervals `[λ_{s-1}, λ_s]` overlap at shared
interior breakpoints `λ_s` and leave `(λ_n, 2]` uncovered when `λ_n < 2`; we formalize both the
literal closed-interval indicator `closedFunctionSlice` (used in `ErrataCounterexamples.lean`) and
the disjoint half-open partition `functionSlice` on ordered breakpoints `0 = t_0 ≤ … ≤ t_n = 2`
(matching `closedFunctionSlice` almost everywhere with respect to Lebesgue measure).
-/

public section

namespace Papers.arxiv_2404_15354

open MeasureTheory Polynomial Matrix

/-! ### Section 2: Normalized Graph Laplacian Spectrum and Spectral Graph Filters -/

private noncomputable def ascEigenIndexEquiv (n : ℕ) : Fin n ≃ Fin n :=
  Fin.revPerm.trans <|
    (finCongr (Fintype.card_fin n).symm).trans
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))))

/-- Ascending eigenvalues `λ₀ ≤ λ₁ ≤ … ≤ λₙ₋₁` of the normalized graph Laplacian
`G.normLapMatrix` on `Fin n`. -/
noncomputable def normLapEigenvaluesAsc {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : Fin n → ℝ :=
  fun i ↦ G.isHermitian_normLapMatrix.eigenvalues₀ (finCongr (Fintype.card_fin n).symm i.rev)

theorem normLapEigenvaluesAsc_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (i : Fin n) :
    normLapEigenvaluesAsc G i =
      G.isHermitian_normLapMatrix.eigenvalues₀
        (finCongr (Fintype.card_fin n).symm i.rev) := by rfl

/-- Orthogonal matrix `U` of eigenvectors paired with `normLapEigenvaluesAsc G` so that
`G.normLapMatrix = U * diagonal (normLapEigenvaluesAsc G) * Uᵀ`. -/
noncomputable def normLapEigenvectors {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : Matrix (Fin n) (Fin n) ℝ :=
  (G.isHermitian_normLapMatrix.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ).submatrix
    id (ascEigenIndexEquiv n)

private lemma submatrix_id_mul_transpose {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (e : Fin n ≃ Fin n) :
    M.submatrix id e * (M.submatrix id e)ᵀ = M * Mᵀ := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
  exact Equiv.sum_comp e (fun k ↦ M i k * M j k)

private lemma submatrix_id_mul_diagonal_mul_transpose {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (d : Fin n → ℝ) (e : Fin n ≃ Fin n) :
    M.submatrix id e * Matrix.diagonal (d ∘ e) * (M.submatrix id e)ᵀ =
      M * Matrix.diagonal d * Mᵀ := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
  simp only [Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, Function.comp_apply]
  exact Equiv.sum_comp e (fun k ↦ M i k * d k * M j k)

/-- Right-orthogonality `U * Uᵀ = 1` of `normLapEigenvectors G`. -/
theorem normLapEigenvectors_mul_transpose {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    normLapEigenvectors G * (normLapEigenvectors G)ᵀ = 1 := by
  rw [normLapEigenvectors, submatrix_id_mul_transpose]
  have hstar :
      star (G.isHermitian_normLapMatrix.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) =
        (G.isHermitian_normLapMatrix.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [← hstar]
  exact Unitary.coe_mul_star_self G.isHermitian_normLapMatrix.eigenvectorUnitary

/-- Left-orthogonality `Uᵀ * U = 1` of `normLapEigenvectors G`. -/
theorem transpose_mul_normLapEigenvectors {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    (normLapEigenvectors G)ᵀ * normLapEigenvectors G = 1 :=
  mul_eq_one_comm.mp (normLapEigenvectors_mul_transpose G)

/-- Membership of `normLapEigenvectors G` in `Matrix.orthogonalGroup (Fin n) ℝ`. -/
theorem normLapEigenvectors_mem_orthogonalGroup {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    normLapEigenvectors G ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  exact normLapEigenvectors_mul_transpose G

/-- Spectral decomposition `L = U diag(λ) Uᵀ` of `G.normLapMatrix` with ascending eigenvalues. -/
theorem normLapMatrix_eq_spectral {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    G.normLapMatrix =
      normLapEigenvectors G * Matrix.diagonal (normLapEigenvaluesAsc G) *
        (normLapEigenvectors G)ᵀ := by
  have hspec := G.isHermitian_normLapMatrix.spectral_theorem
  have hstar :
      star (G.isHermitian_normLapMatrix.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) =
        (G.isHermitian_normLapMatrix.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have heig : normLapEigenvaluesAsc G =
      G.isHermitian_normLapMatrix.eigenvalues ∘ ascEigenIndexEquiv n := by
    ext k
    simp [Matrix.IsHermitian.eigenvalues, ascEigenIndexEquiv, normLapEigenvaluesAsc]
  rw [normLapEigenvectors, heig, submatrix_id_mul_diagonal_mul_transpose]
  change G.normLapMatrix =
    (G.isHermitian_normLapMatrix.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
      Matrix.diagonal (RCLike.ofReal ∘ G.isHermitian_normLapMatrix.eigenvalues) *
      (G.isHermitian_normLapMatrix.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ
  rw [← hstar]
  exact hspec

/-- The ascending normalized Laplacian eigenvalues satisfy `Monotone`. -/
theorem monotone_normLapEigenvaluesAsc {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Monotone (normLapEigenvaluesAsc G) := by
  intro i j hij
  refine G.isHermitian_normLapMatrix.eigenvalues₀_antitone ?_
  rw [Fin.le_iff_val_le_val]
  simpa using Fin.le_iff_val_le_val.mp (Fin.rev_le_rev.mpr hij)

/-- Every normalized Laplacian eigenvalue is nonnegative. -/
theorem normLapEigenvaluesAsc_nonneg {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (i : Fin n) : 0 ≤ normLapEigenvaluesAsc G i :=
  G.eigenvalues₀_normLapMatrix_nonneg _

/-- Every normalized Laplacian eigenvalue is at most `2`. -/
theorem normLapEigenvaluesAsc_le_two {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (i : Fin n) : normLapEigenvaluesAsc G i ≤ 2 :=
  G.eigenvalues₀_normLapMatrix_le_two _

/-- On any nonempty graph (`0 < n`), the smallest normalized Laplacian eigenvalue equals `0`. -/
theorem normLapEigenvaluesAsc_zero {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0 < n) : normLapEigenvaluesAsc G ⟨0, hn⟩ = 0 := by
  have : NeZero n := ⟨hn.ne'⟩
  refine le_antisymm ?_ (normLapEigenvaluesAsc_nonneg G ⟨0, hn⟩)
  have hzero_eig : (0 : ℝ) ∈ Set.range G.isHermitian_normLapMatrix.eigenvalues := by
    rw [← G.isHermitian_normLapMatrix.spectrum_real_eq_range_eigenvalues, spectrum.mem_iff,
      map_zero, zero_sub, IsUnit.neg_iff]
    intro hU
    have hinj := Matrix.mulVec_injective_of_isUnit hU
    by_cases hall : ∀ v : Fin n, G.degree v = 0
    · have hL0 : G.normLapMatrix = 0 := by
        ext u v
        by_cases huv : u = v
        · subst huv; simp [hall u]
        · have hnadj : ¬ G.Adj u v := fun hadj ↦
            Nat.ne_of_gt (G.degree_pos_iff_exists_adj u |>.mpr ⟨v, hadj⟩) (hall u)
          exact G.normLapMatrix_apply_of_ne_not_adj huv hnadj
      have h10 : (fun _ : Fin n ↦ (1 : ℝ)) = 0 := by
        apply hinj
        simp [hL0]
      exact one_ne_zero (congr_fun h10 ⟨0, hn⟩)
    · push Not at hall
      obtain ⟨v₀, hv₀⟩ := hall
      have hpos : 0 < G.degree v₀ := Nat.pos_of_ne_zero hv₀
      have hy0 : (fun v : Fin n ↦ Real.sqrt (G.degree v)) = 0 := by
        apply hinj
        simpa using G.normLapMatrix_mulVec_sqrtDeg_eq_zero
      have hv0_sqrt : Real.sqrt (G.degree v₀) = 0 := congr_fun hy0 v₀
      exact (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hpos)).ne' hv0_sqrt
  obtain ⟨j, hj⟩ := hzero_eig
  let k : Fin n := (ascEigenIndexEquiv n).symm j
  have hk : normLapEigenvaluesAsc G k = 0 := by
    have heig : G.isHermitian_normLapMatrix.eigenvalues (ascEigenIndexEquiv n k) =
        normLapEigenvaluesAsc G k := by
      simp [Matrix.IsHermitian.eigenvalues, ascEigenIndexEquiv, normLapEigenvaluesAsc]
    rw [← heig, Equiv.apply_symm_apply, hj]
  have h0le : (⟨0, hn⟩ : Fin n) ≤ k := Fin.zero_le k
  exact (monotone_normLapEigenvaluesAsc G h0le).trans_eq hk

/-- When every vertex has positive degree, `G.normLapMatrix = 1 - D^{-1/2} A D^{-1/2}`. -/
theorem normLapMatrix_eq_one_sub_of_degree_pos {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hdeg : ∀ v : Fin n, 0 < G.degree v) :
    G.normLapMatrix = 1 - G.invSqrtDegMatrix * G.adjMatrix ℝ * G.invSqrtDegMatrix := by
  rw [G.normLapMatrix_eq_invSqrtDegMatrix_mul_lapMatrix_mul, SimpleGraph.lapMatrix,
    Matrix.mul_sub, Matrix.sub_mul]
  have hdiag : G.invSqrtDegMatrix * G.degMatrix ℝ * G.invSqrtDegMatrix = 1 := by
    ext u v
    by_cases huv : u = v
    · subst huv
      have hpos : (0 : ℝ) < G.degree u := Nat.cast_pos.mpr (hdeg u)
      simp only [G.invSqrtDegMatrix_def, SimpleGraph.degMatrix, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      have hsq : (Real.sqrt (G.degree u)) ^ 2 = (G.degree u : ℝ) := Real.sq_sqrt hpos.le
      have hsqrt_ne : Real.sqrt (G.degree u) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      field_simp [hsqrt_ne]
      exact hsq.symm
    · simp [G.invSqrtDegMatrix_def, SimpleGraph.degMatrix, huv]
  rw [hdiag]

/-- Pointwise spectral graph filtering `z = U diag(f(λ)) Uᵀ x` on a graph signal `x : Fin n → ℝ`. -/
def spectralFilterVec {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ)
    (f : ℝ → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  (U * Matrix.diagonal (f ∘ lam) * Uᵀ) *ᵥ x

@[simp] theorem spectralFilterVec_apply_def {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (lam : Fin n → ℝ) (f : ℝ → ℝ) (x : Fin n → ℝ) :
    spectralFilterVec U lam f x = (U * Matrix.diagonal (f ∘ lam) * Uᵀ) *ᵥ x := by rfl

/-- Matrix-valued spectral graph filtering `Z = U diag(f(λ)) Uᵀ X` on node features `X`. -/
def spectralFilterMat {n m : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ)
    (f : ℝ → ℝ) (X : Matrix (Fin n) (Fin m) ℝ) : Matrix (Fin n) (Fin m) ℝ :=
  U * Matrix.diagonal (f ∘ lam) * Uᵀ * X

@[simp] theorem spectralFilterMat_def {n m : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (lam : Fin n → ℝ) (f : ℝ → ℝ) (X : Matrix (Fin n) (Fin m) ℝ) :
    spectralFilterMat U lam f X = U * Matrix.diagonal (f ∘ lam) * Uᵀ * X := by rfl

/-- Polynomial graph convolution `∑_{d=0}^D θ_d T_d(L) x` on a vector signal `x`. -/
noncomputable def polyGraphFilterVec {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (D : ℕ)
    (θ : ℕ → ℝ) (T : ℕ → ℝ[X]) (x : Fin n → ℝ) : Fin n → ℝ :=
  (∑ d ∈ Finset.range (D + 1), θ d • Polynomial.aeval L (T d)) *ᵥ x

theorem polyGraphFilterVec_def {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (D : ℕ)
    (θ : ℕ → ℝ) (T : ℕ → ℝ[X]) (x : Fin n → ℝ) :
    polyGraphFilterVec L D θ T x =
      (∑ d ∈ Finset.range (D + 1), θ d • Polynomial.aeval L (T d)) *ᵥ x := by rfl

/-- Polynomial evaluation on an orthogonally diagonalizable matrix satisfies
`P(U diag(λ) Uᵀ) = U diag(P(λ)) Uᵀ`. -/
theorem aeval_orthog_conj_diagonal {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) (lam : Fin n → ℝ) (P : ℝ[X]) :
    Polynomial.aeval (U * Matrix.diagonal lam * Uᵀ) P =
      U * Matrix.diagonal (fun i ↦ P.eval (lam i)) * Uᵀ := by
  have hmul : U * Uᵀ = 1 := by rwa [Matrix.mem_orthogonalGroup_iff] at hU
  have hmul' : Uᵀ * U = 1 := mul_eq_one_comm.mp hmul
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
      rw [map_add, hp, hq]
      have hdiag :
          Matrix.diagonal (fun i ↦ (p + q).eval (lam i)) =
            Matrix.diagonal (fun i ↦ p.eval (lam i)) +
              Matrix.diagonal (fun i ↦ q.eval (lam i)) := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [hdiag, Matrix.mul_add, Matrix.add_mul]
  | monomial k a =>
      have hpow : ∀ m : ℕ,
          (U * Matrix.diagonal lam * Uᵀ) ^ m =
            U * Matrix.diagonal (fun i ↦ lam i ^ m) * Uᵀ := by
        intro m
        induction m with
        | zero =>
            have hd0 : Matrix.diagonal (fun _ : Fin n ↦ (1 : ℝ)) = 1 := Matrix.diagonal_one
            simp [hd0, hmul]
        | succ m ih =>
            rw [pow_succ, ih]
            calc (U * Matrix.diagonal (fun i ↦ lam i ^ m) * Uᵀ) *
                    (U * Matrix.diagonal lam * Uᵀ)
                = U * Matrix.diagonal (fun i ↦ lam i ^ m) * (Uᵀ * U) *
                    Matrix.diagonal lam * Uᵀ := by
                    simp only [Matrix.mul_assoc]
              _ = U * (Matrix.diagonal (fun i ↦ lam i ^ m) * Matrix.diagonal lam) * Uᵀ := by
                    rw [hmul', Matrix.mul_one]
                    simp only [Matrix.mul_assoc]
              _ = U * Matrix.diagonal (fun i ↦ lam i ^ (m + 1)) * Uᵀ := by
                    rw [Matrix.diagonal_mul_diagonal]
                    rfl
      rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, hpow k,
        smul_mul_assoc, one_mul, ← Matrix.smul_mul, ← Matrix.mul_smul]
      have hd : a • Matrix.diagonal (fun i ↦ lam i ^ k) =
          Matrix.diagonal (fun i ↦ (Polynomial.monomial k a).eval (lam i)) := by
        ext r s
        by_cases hrs : r = s <;> simp [hrs]
      rw [hd]

/-- Spectral-to-spatial polynomial filtering identity (`eq:graph-filtering-polynomial-graphwise`):
`U diag(∑_{d=0}^D θ_d T_d(λ)) Uᵀ x = ∑_{d=0}^D θ_d T_d(L) x` for `L = U diag(λ) Uᵀ`. -/
theorem spectralFilterVec_poly_eq_polyGraphFilterVec {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) (lam : Fin n → ℝ) (D : ℕ)
    (θ : ℕ → ℝ) (T : ℕ → ℝ[X]) (x : Fin n → ℝ) :
    spectralFilterVec U lam (fun t ↦ ∑ d ∈ Finset.range (D + 1), θ d * (T d).eval t) x =
      polyGraphFilterVec (U * Matrix.diagonal lam * Uᵀ) D θ T x := by
  simp only [spectralFilterVec_apply_def, polyGraphFilterVec_def]
  congr 1
  have hdiag :
      Matrix.diagonal ((fun t ↦ ∑ d ∈ Finset.range (D + 1), θ d * (T d).eval t) ∘ lam) =
        ∑ d ∈ Finset.range (D + 1),
          θ d • Matrix.diagonal (fun i ↦ (T d).eval (lam i)) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Matrix.sum_apply]
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.sum_apply]
  rw [hdiag, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [aeval_orthog_conj_diagonal hU lam (T d), Matrix.mul_smul, Matrix.smul_mul]

/-- One spectral GNN graph convolution layer `H^{(l+1)} = σ(∑_{d=0}^D θ_d T_d(L) H^{(l)} W^{(l)})`
(`eq:spectralgnns`). -/
noncomputable def spectralGNNLayer {n m c : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (D : ℕ)
    (θ : ℕ → ℝ) (T : ℕ → ℝ[X]) (σ : ℝ → ℝ) (H : Matrix (Fin n) (Fin m) ℝ)
    (W : Matrix (Fin m) (Fin c) ℝ) : Matrix (Fin n) (Fin c) ℝ :=
  ((∑ d ∈ Finset.range (D + 1), θ d • Polynomial.aeval L (T d)) * H * W).map σ

theorem spectralGNNLayer_def {n m c : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (D : ℕ)
    (θ : ℕ → ℝ) (T : ℕ → ℝ[X]) (σ : ℝ → ℝ) (H : Matrix (Fin n) (Fin m) ℝ)
    (W : Matrix (Fin m) (Fin c) ℝ) :
    spectralGNNLayer L D θ T σ H W =
      ((∑ d ∈ Finset.range (D + 1), θ d • Polynomial.aeval L (T d)) * H * W).map σ := by rfl

/-- Multi-layer spectral GNN hidden representations initialized at `H^{(0)} = X` (`eq:spectralgnns`)
for uniform feature width `m`. -/
noncomputable def spectralGNNHidden {n m : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (D : ℕ)
    (θ : ℕ → ℕ → ℝ) (T : ℕ → ℝ[X]) (σ : ℕ → ℝ → ℝ)
    (W : ℕ → Matrix (Fin m) (Fin m) ℝ) (X : Matrix (Fin n) (Fin m) ℝ) :
    ℕ → Matrix (Fin n) (Fin m) ℝ
  | 0 => X
  | l + 1 => spectralGNNLayer L D (θ l) T (σ l) (spectralGNNHidden L D θ T σ W X l) (W l)

@[simp] theorem spectralGNNHidden_zero {n m : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (D : ℕ)
    (θ : ℕ → ℕ → ℝ) (T : ℕ → ℝ[X]) (σ : ℕ → ℝ → ℝ)
    (W : ℕ → Matrix (Fin m) (Fin m) ℝ) (X : Matrix (Fin n) (Fin m) ℝ) :
    spectralGNNHidden L D θ T σ W X 0 = X := by rfl

@[simp] theorem spectralGNNHidden_succ {n m : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (D : ℕ)
    (θ : ℕ → ℕ → ℝ) (T : ℕ → ℝ[X]) (σ : ℕ → ℝ → ℝ)
    (W : ℕ → Matrix (Fin m) (Fin m) ℝ) (X : Matrix (Fin n) (Fin m) ℝ) (l : ℕ) :
    spectralGNNHidden L D θ T σ W X (l + 1) =
      spectralGNNLayer L D (θ l) T (σ l) (spectralGNNHidden L D θ T σ W X l) (W l) := by rfl

/-! ### Section 3: Function Slices (Definition 3.1) -/

/-- Literal closed-interval slice `f_s(x) = f(x)` on `[t(s), t(s + 1)]` and `0` otherwise
(`eq:function-slices-1`). -/
noncomputable def closedFunctionSlice {n : ℕ} (t : Fin (n + 1) → ℝ) (f : ℝ → ℝ)
    (s : Fin n) (x : ℝ) : ℝ :=
  (Set.Icc (t s.castSucc) (t s.succ)).indicator f x

theorem closedFunctionSlice_def {n : ℕ} (t : Fin (n + 1) → ℝ) (f : ℝ → ℝ) (s : Fin n) :
    closedFunctionSlice t f s = (Set.Icc (t s.castSucc) (t s.succ)).indicator f := by rfl

@[simp] theorem closedFunctionSlice_of_mem {n : ℕ} (t : Fin (n + 1) → ℝ) (f : ℝ → ℝ)
    (s : Fin n) {x : ℝ} (hx : x ∈ Set.Icc (t s.castSucc) (t s.succ)) :
    closedFunctionSlice t f s x = f x :=
  Set.indicator_of_mem hx f

@[simp] theorem closedFunctionSlice_of_notMem {n : ℕ} (t : Fin (n + 1) → ℝ) (f : ℝ → ℝ)
    (s : Fin n) {x : ℝ} (hx : x ∉ Set.Icc (t s.castSucc) (t s.succ)) :
    closedFunctionSlice t f s x = 0 :=
  Set.indicator_of_notMem hx f

/-- Half-open slice interval `I_s` associated to breakpoints `t : Fin (n + 1) → ℝ`:
`[t_0, t_1]` for `s = 0` and `(t_s, t_{s+1}]` for `s > 0`. -/
def sliceInterval {n : ℕ} (t : Fin (n + 1) → ℝ) (s : Fin n) : Set ℝ :=
  if (s : ℕ) = 0 then Set.Icc (t s.castSucc) (t s.succ)
  else Set.Ioc (t s.castSucc) (t s.succ)

theorem sliceInterval_def {n : ℕ} (t : Fin (n + 1) → ℝ) (s : Fin n) :
    sliceInterval t s =
      if (s : ℕ) = 0 then Set.Icc (t s.castSucc) (t s.succ)
      else Set.Ioc (t s.castSucc) (t s.succ) := by rfl

/-- Measurability of each `sliceInterval t s`. -/
theorem measurableSet_sliceInterval {n : ℕ} (t : Fin (n + 1) → ℝ) (s : Fin n) :
    MeasurableSet (sliceInterval t s) := by
  unfold sliceInterval
  split_ifs
  · exact measurableSet_Icc
  · exact measurableSet_Ioc

/-- Disjoint function slice `f_s = 1_{I_s} f` associated to ordered breakpoints `t`
(`def:function-slices`). -/
noncomputable def functionSlice {n : ℕ} (t : Fin (n + 1) → ℝ) (f : ℝ → ℝ)
    (s : Fin n) (x : ℝ) : ℝ :=
  (sliceInterval t s).indicator f x

theorem functionSlice_def {n : ℕ} (t : Fin (n + 1) → ℝ) (f : ℝ → ℝ) (s : Fin n) :
    functionSlice t f s = (sliceInterval t s).indicator f := by rfl

@[simp] theorem functionSlice_of_mem {n : ℕ} (t : Fin (n + 1) → ℝ) (f : ℝ → ℝ)
    (s : Fin n) {x : ℝ} (hx : x ∈ sliceInterval t s) :
    functionSlice t f s x = f x :=
  Set.indicator_of_mem hx f

@[simp] theorem functionSlice_of_notMem {n : ℕ} (t : Fin (n + 1) → ℝ) (f : ℝ → ℝ)
    (s : Fin n) {x : ℝ} (hx : x ∉ sliceInterval t s) :
    functionSlice t f s x = 0 :=
  Set.indicator_of_notMem hx f

/-- Pairwise disjointness of `sliceInterval t s` for any monotone breakpoint tuple `t`. -/
theorem pairwise_disjoint_sliceInterval {n : ℕ} {t : Fin (n + 1) → ℝ} (ht : Monotone t) :
    Pairwise (fun p q : Fin n ↦ Disjoint (sliceInterval t p) (sliceInterval t q)) := by
  have hlt : ∀ {p q : Fin n}, p < q → Disjoint (sliceInterval t p) (sliceInterval t q) := by
    intro p q hpq
    rw [Set.disjoint_left]
    intro x hxp hxq
    have hle : t p.succ ≤ t q.castSucc := ht (Fin.succ_le_castSucc_iff.mpr hpq)
    have hxq' : t q.castSucc < x := by
      have hq0 : (q : ℕ) ≠ 0 := Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) hpq)
      simp only [sliceInterval, hq0, ↓reduceIte, Set.mem_Ioc] at hxq
      exact hxq.1
    have hxp' : x ≤ t p.succ := by
      unfold sliceInterval at hxp
      split_ifs at hxp
      · exact hxp.2
      · exact hxp.2
    exact not_lt_of_ge (hle.trans' hxp') hxq'
  intro p q hpq
  rcases lt_trichotomy p q with h | rfl | h
  · exact hlt h
  · exact (hpq rfl).elim
  · exact (hlt h).symm

/-- Disjointness of slice products: `functionSlice t f p x * functionSlice t f q x = 0`
for `p ≠ q`. -/
theorem functionSlice_mul_eq_zero_of_ne {n : ℕ} {t : Fin (n + 1) → ℝ} (ht : Monotone t)
    (f : ℝ → ℝ) {p q : Fin n} (hpq : p ≠ q) (x : ℝ) :
    functionSlice t f p x * functionSlice t f q x = 0 := by
  have hdisj := Set.disjoint_left.mp (pairwise_disjoint_sliceInterval ht hpq)
  by_cases hxp : x ∈ sliceInterval t p
  · have hxq : x ∉ sliceInterval t q := hdisj hxp
    rw [functionSlice_of_notMem t f q hxq, mul_zero]
  · rw [functionSlice_of_notMem t f p hxp, zero_mul]

/-- Union of `sliceInterval t s` over `s : Fin n` (with `0 < n` and monotone `t`) equals
`[t 0, t (Fin.last n)]`. -/
theorem iUnion_sliceInterval_eq_Icc {n : ℕ} {t : Fin (n + 1) → ℝ} (ht : Monotone t)
    (hn : 0 < n) :
    (⋃ s : Fin n, sliceInterval t s) = Set.Icc (t 0) (t (Fin.last n)) := by
  classical
  ext x
  simp only [Set.mem_iUnion, Set.mem_Icc]
  constructor
  · rintro ⟨s, hxs⟩
    unfold sliceInterval at hxs
    split_ifs at hxs with hs0
    · exact ⟨(ht (Fin.zero_le s.castSucc)).trans hxs.1,
        hxs.2.trans (ht (Fin.le_last s.succ))⟩
    · exact ⟨(ht (Fin.zero_le s.castSucc)).trans hxs.1.le,
        hxs.2.trans (ht (Fin.le_last s.succ))⟩
  · rintro ⟨hx0, hxn⟩
    let S : Finset (Fin (n + 1)) := Finset.univ.filter fun k ↦ x ≤ t k
    have hS : S.Nonempty := ⟨Fin.last n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxn⟩⟩
    let k₀ : Fin (n + 1) := S.min' hS
    have hk₀_mem : k₀ ∈ S := Finset.min'_mem S hS
    have hxk₀ : x ≤ t k₀ := (Finset.mem_filter.mp hk₀_mem).2
    by_cases hk0 : (k₀ : ℕ) = 0
    · refine ⟨⟨0, hn⟩, ?_⟩
      have hk_eq : k₀ = 0 := Fin.ext hk0
      rw [hk_eq] at hxk₀
      have hsucc : t 0 ≤ t (⟨0, hn⟩ : Fin n).succ := ht (Fin.zero_le _)
      simp only [sliceInterval, ↓reduceIte, Set.mem_Icc]
      exact ⟨hx0, hxk₀.trans hsucc⟩
    · obtain ⟨s, hs⟩ := Fin.eq_succ_of_ne_zero (Fin.ne_of_val_ne hk0)
      have hnotle : ¬ x ≤ t s.castSucc := by
        intro hle
        have hmin : k₀ ≤ s.castSucc :=
          Finset.min'_le S s.castSucc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
        rw [hs] at hmin
        exact not_lt_of_ge hmin s.castSucc_lt_succ
      have hgt : t s.castSucc < x := lt_of_not_ge hnotle
      have hx_succ : x ≤ t s.succ := by simpa [hs] using hxk₀
      refine ⟨s, ?_⟩
      unfold sliceInterval
      split_ifs with hs0
      · exact ⟨hgt.le, hx_succ⟩
      · exact ⟨hgt, hx_succ⟩

/-- Pointwise slice-sum identity `f(x) = ∑ s, functionSlice t f s x` on `[t 0, t (Fin.last n)]`
(`eq:function-slices-2`). -/
theorem sum_functionSlice_eq_of_mem {n : ℕ} {t : Fin (n + 1) → ℝ} (ht : Monotone t)
    (hn : 0 < n) (f : ℝ → ℝ) {x : ℝ} (hx : x ∈ Set.Icc (t 0) (t (Fin.last n))) :
    (∑ s : Fin n, functionSlice t f s x) = f x := by
  rw [← iUnion_sliceInterval_eq_Icc ht hn, Set.mem_iUnion] at hx
  obtain ⟨s₀, hxs₀⟩ := hx
  rw [Finset.sum_eq_single s₀]
  · exact functionSlice_of_mem t f s₀ hxs₀
  · intro s _ hs
    have hdisj := Set.disjoint_left.mp (pairwise_disjoint_sliceInterval ht hs.symm)
    exact functionSlice_of_notMem t f s (hdisj hxs₀)
  · intro hmem; exact (hmem (Finset.mem_univ s₀)).elim

/-- Each half-open `functionSlice` agrees almost everywhere (with respect to Lebesgue measure)
with `closedFunctionSlice` when `t` is monotone. -/
theorem functionSlice_ae_eq_closedFunctionSlice {n : ℕ} (t : Fin (n + 1) → ℝ)
    (f : ℝ → ℝ) (s : Fin n) :
    functionSlice t f s =ᵐ[volume] closedFunctionSlice t f s := by
  unfold functionSlice closedFunctionSlice sliceInterval
  split_ifs with hs0
  · rfl
  · refine indicator_ae_eq_of_ae_eq_set ?_
    have hne : ∀ᵐ x : ℝ ∂volume, x ≠ t s.castSucc :=
      compl_mem_ae_iff.mpr Real.volume_singleton
    filter_upwards [hne] with x hx
    exact ⟨fun h ↦ ⟨h.1.le, h.2⟩,
      fun h ↦ ⟨lt_of_le_of_ne h.1 (Ne.symm hx), h.2⟩⟩

end Papers.arxiv_2404_15354
