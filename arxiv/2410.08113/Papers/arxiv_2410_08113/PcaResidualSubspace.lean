module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristian Kuznetsov, Eduard Tulchinskii,
   Laida Kushnareva, German Magai, Serguei Barannikov, Sergey Nikolenko, Irina Piontkovskaya,
   "Robust AI-Generated Text Detection by Restricted Embeddings", arXiv:2410.08113 (v1),
   https://arxiv.org/abs/2410.08113v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import TauCeti.Analysis.InnerProductSpace.BasisSpan
public import TauCeti.Analysis.InnerProductSpace.KyFan
public import Papers.arxiv_2410_08113.ExplainedVariance
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Principal Component Residual Subspaces and Optimal Variance Bounds

This module formalizes the principal component characterization of minimal-variance subspaces
and maximal-dimension $\alpha$-residual subspaces from Appendix A.1 of Kuznetsov et al.,
*Robust AI-Generated Text Detection by Restricted Embeddings* (`arXiv:2410.08113v1`), proved
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2410_08113.sampleCovOp`: the empirical covariance linear operator on
  `EuclideanSpace ℝ (Fin d)`.
- `Papers.arxiv_2410_08113.pcaEigenvalues`: eigenvalues
  $\lambda_1 \ge \dots \ge \lambda_d \ge 0$ of `sampleCovOp X` in descending order.
- `Papers.arxiv_2410_08113.pcaEigenbasis`: orthonormal basis of principal components
  $\{\mathbf{u}_1, \dots, \mathbf{u}_d\}$.
- `Papers.arxiv_2410_08113.pcaTopSubspace`: top-$k$ principal subspace
  $\langle \mathbf{u}_1, \dots, \mathbf{u}_k \rangle$.
- `Papers.arxiv_2410_08113.pcaResidualSubspace`: trailing $(d - k)$-dimensional residual
  subspace $R_k = \langle \mathbf{u}_{k+1}, \dots, \mathbf{u}_d \rangle$.
- `Papers.arxiv_2410_08113.explainedVariance_pcaResidualSubspace`: exact residual explained
  variance $\mathrm{EV}^{\mathcal{D}}(R_k) = \sum_{i=k+1}^d \lambda_i$.
- `Papers.arxiv_2410_08113.explainedVariance_pcaResidualSubspace_le`: optimality of $R_k$ among
  all $(d - k)$-dimensional subspaces.
- `Papers.arxiv_2410_08113.centeredReconstructionError_pcaTopSubspace_le`: dual Frobenius
  rank-$k$ reconstruction error optimality of `pcaTopSubspace X k`.
- `Papers.arxiv_2410_08113.exists_alphaResidualSubspace_iff`: existence of an $m$-dimensional
  $\alpha$-residual subspace iff $R_{d-m}$ is $\alpha$-residual.
- `Papers.arxiv_2410_08113.pcaGreedyMaxDim`: maximal $\alpha$-residual subspace dimension found
  by selecting trailing covariance eigenvalues until their relative sum exceeds $\alpha$.
- `Papers.arxiv_2410_08113.prop1_singularValues_ne_covEigenvalues_witness`: $\mathbb{R}^2$
  witness distinguishing singular values of $\bar{X}$ from eigenvalues of
  $\Sigma = \frac{1}{N} \bar{X}^T \bar{X}$.

## Source correspondence

- `arXiv:2410.08113v1`, Appendix A.1: Proposition 1
  (`main.tex`, lines 586–613, Equation `(8)`) and its Corollary (`main.tex`, line 615).

## Formalization Notes

- Proposition 1 and its Corollary (`main.tex`, lines 588, 601, 615) refer to $\lambda_1, \dots,
  \lambda_d$ as the "singular values" of the dataset / centered matrix $\bar{X}$, whereas the
  explained-variance identity $\mathrm{EV}^{\mathcal{D}}(R_k) = \sum_{i=k+1}^d \lambda_i$ holds
  for the eigenvalues $\lambda_i = \sigma_i(\bar{X})^2 / N$ of the empirical covariance matrix
  $\Sigma = \frac{1}{N} \bar{X}^T \bar{X}$. We state Proposition 1 and its Corollary in terms of
  `pcaEigenvalues` and record `prop1_singularValues_ne_covEigenvalues_witness` showing that
  $\sigma_1(\bar{X}) \ne \lambda_1(\Sigma)$ on a centered 2-point dataset in $\mathbb{R}^2$.
-/

public section

namespace Papers.arxiv_2410_08113

open scoped InnerProductSpace RealInnerProductSpace Matrix BigOperators

section CovarianceSpectrum

variable {N d : ℕ}

/-- The empirical covariance linear operator $\Sigma : \mathbb{R}^d \to \mathbb{R}^d$ associated
with `sampleCovMatrix X`. -/
noncomputable def sampleCovOp (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
  (sampleCovMatrix X).toEuclideanLin

/-- Unfolding lemma for `sampleCovOp`. -/
theorem sampleCovOp_def (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    sampleCovOp X = (sampleCovMatrix X).toEuclideanLin := by rfl

/-- The empirical covariance operator `sampleCovOp X` is symmetric with respect to the standard
Euclidean inner product. -/
theorem isSymmetric_sampleCovOp (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    (sampleCovOp X).IsSymmetric := by
  rw [sampleCovOp_def]
  exact Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_sampleCovMatrix X)

/-- The eigenvalues $\lambda_1 \ge \dots \ge \lambda_d$ of `sampleCovOp X` sorted in descending
order. -/
noncomputable def pcaEigenvalues (X : Fin N → EuclideanSpace ℝ (Fin d)) : Fin d → ℝ :=
  (isSymmetric_sampleCovOp X).eigenvalues finrank_euclideanSpace_fin

/-- Unfolding lemma for `pcaEigenvalues`. -/
theorem pcaEigenvalues_def (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    pcaEigenvalues X = (isSymmetric_sampleCovOp X).eigenvalues finrank_euclideanSpace_fin := by
  rfl

/-- An orthonormal basis $\{\mathbf{u}_1, \dots, \mathbf{u}_d\}$ of principal component
eigenvectors of `sampleCovOp X` ordered correspondingly to `pcaEigenvalues X`. -/
noncomputable def pcaEigenbasis (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
  (isSymmetric_sampleCovOp X).eigenvectorBasis finrank_euclideanSpace_fin

/-- Unfolding lemma for `pcaEigenbasis`. -/
theorem pcaEigenbasis_def (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    pcaEigenbasis X =
      (isSymmetric_sampleCovOp X).eigenvectorBasis finrank_euclideanSpace_fin := by
  rfl

/-- Each principal component vector `pcaEigenbasis X i` is an eigenvector of `sampleCovOp X` with
eigenvalue `pcaEigenvalues X i`. -/
@[simp]
theorem sampleCovOp_pcaEigenbasis (X : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    sampleCovOp X (pcaEigenbasis X i) = pcaEigenvalues X i • pcaEigenbasis X i := by
  rw [pcaEigenbasis_def, pcaEigenvalues_def]
  exact (isSymmetric_sampleCovOp X).apply_eigenvectorBasis finrank_euclideanSpace_fin i

/-- The covariance eigenvalues `pcaEigenvalues X` are sorted in nonincreasing order. -/
theorem pcaEigenvalues_antitone (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    Antitone (pcaEigenvalues X) := by
  rw [pcaEigenvalues_def]
  exact (isSymmetric_sampleCovOp X).eigenvalues_antitone finrank_euclideanSpace_fin

/-- Every covariance eigenvalue `pcaEigenvalues X i` is nonnegative. -/
theorem pcaEigenvalues_nonneg (X : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    0 ≤ pcaEigenvalues X i := by
  rw [pcaEigenvalues_def]
  refine eigenvalue_nonneg_of_nonneg
    ((isSymmetric_sampleCovOp X).hasEigenvalue_eigenvalues finrank_euclideanSpace_fin i)
    fun x ↦ ?_
  rw [RCLike.re_to_real, sampleCovOp_def, EuclideanSpace.inner_eq_star_dotProduct,
    Matrix.toLpLin_apply, WithLp.ofLp_toLp, dotProduct_comm]
  exact (posSemidef_sampleCovMatrix X).dotProduct_mulVec_nonneg x.ofLp

/-- The directional variance of `X` along the `i`-th principal component equals the `i`-th
covariance eigenvalue `pcaEigenvalues X i`. -/
theorem directionalVariance_pcaEigenbasis (X : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    directionalVariance X (pcaEigenbasis X i) = pcaEigenvalues X i := by
  rw [directionalVariance_eq_inner_sampleCovMatrix, ← sampleCovOp_def,
    sampleCovOp_pcaEigenbasis, inner_smul_right, real_inner_self_eq_norm_sq,
    (pcaEigenbasis X).orthonormal.norm_eq_one i]
  ring

/-- Helper decomposing `explainedVariance` on the span of any subset `s` of `pcaEigenbasis X`
into the sum of the corresponding covariance eigenvalues. -/
private theorem explainedVariance_spanIndices_pcaEigenbasis
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (s : Finset (Fin d)) :
    explainedVariance X ((pcaEigenbasis X).spanIndices (s : Set (Fin d))) =
      ∑ i ∈ s, pcaEigenvalues X i := by
  let S := (pcaEigenbasis X).spanIndices (s : Set (Fin d))
  let e : s ≃ Fin s.card := s.equivFin
  let v : Fin s.card → S := fun j ↦
    ⟨pcaEigenbasis X (e.symm j).1, (pcaEigenbasis X).mem_spanIndices_of_mem (e.symm j).2⟩
  have hv_orth : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    change ⟪pcaEigenbasis X (e.symm i).1, pcaEigenbasis X (e.symm j).1⟫ = _
    rw [orthonormal_iff_ite.mp (pcaEigenbasis X).orthonormal (e.symm i).1 (e.symm j).1]
    simp
  have hv_span : (⊤ : Submodule ℝ S) ≤ Submodule.span ℝ (Set.range v) := by
    have hmap : Submodule.map S.subtype (Submodule.span ℝ (Set.range v)) =
        Submodule.map S.subtype ⊤ := by
      rw [Submodule.map_span, Submodule.map_subtype_top]
      have himg : S.subtype '' Set.range v = pcaEigenbasis X '' (s : Set (Fin d)) := by
        ext y
        simp only [Set.mem_image, Set.mem_range, Finset.mem_coe, Submodule.coe_subtype, v]
        constructor
        · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
          exact ⟨(e.symm j).1, (e.symm j).2, rfl⟩
        · rintro ⟨i, hi, rfl⟩
          refine ⟨⟨pcaEigenbasis X i, (pcaEigenbasis X).mem_spanIndices_of_mem hi⟩,
            ⟨e ⟨i, hi⟩, ?_⟩, rfl⟩
          simp
      rw [himg, ← (pcaEigenbasis X).spanIndices_eq_span]
    exact (Submodule.map_injective_of_injective S.subtype_injective hmap).symm.le
  let bS : OrthonormalBasis (Fin s.card) ℝ S := OrthonormalBasis.mk hv_orth hv_span
  rw [show (pcaEigenbasis X).spanIndices (s : Set (Fin d)) = S from rfl,
    explainedVariance_eq_sum_orthonormalBasis X S bS]
  have hcoe : ∀ j : Fin s.card,
      (bS j : EuclideanSpace ℝ (Fin d)) = pcaEigenbasis X (e.symm j).1 := by
    intro j
    simp [bS, v]
  simp_rw [hcoe, directionalVariance_pcaEigenbasis]
  rw [Equiv.sum_comp e.symm fun i : s ↦ pcaEigenvalues X i.1]
  exact Finset.sum_coe_sort s (pcaEigenvalues X)

/-- Total sample variance equals the sum of all covariance eigenvalues:
$\mathrm{Var}(\mathcal{D}) = \sum_{i=1}^d \lambda_i$. -/
theorem totalVariance_eq_sum_pcaEigenvalues (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    totalVariance X = ∑ i : Fin d, pcaEigenvalues X i := by
  rw [← explainedVariance_top]
  have htop : (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) =
      (pcaEigenbasis X).spanIndices ((Finset.univ : Finset (Fin d)) : Set (Fin d)) := by
    rw [Finset.coe_univ, OrthonormalBasis.spanIndices_eq_span, Set.image_univ,
      ← (pcaEigenbasis X).coe_toBasis, (pcaEigenbasis X).toBasis.span_eq]
  rw [htop, explainedVariance_spanIndices_pcaEigenbasis]

end CovarianceSpectrum

section PcaSubspaces

variable {N d : ℕ}

/-- The top-$k$ principal subspace $\langle \mathbf{u}_1, \dots, \mathbf{u}_k \rangle$ spanned by
the first `k` eigenvectors in `pcaEigenbasis X`. -/
noncomputable def pcaTopSubspace (X : Fin N → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
  (pcaEigenbasis X).spanIndices { i : Fin d | i.1 < k }

/-- Unfolding lemma for `pcaTopSubspace`. -/
theorem pcaTopSubspace_def (X : Fin N → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    pcaTopSubspace X k = (pcaEigenbasis X).spanIndices { i : Fin d | i.1 < k } := by
  rfl

/-- The trailing principal residual subspace
$R_k = \langle \mathbf{u}_{k+1}, \dots, \mathbf{u}_d \rangle$ spanned by the principal components
from index `k` onward. -/
noncomputable def pcaResidualSubspace (X : Fin N → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
  (pcaEigenbasis X).spanIndices { i : Fin d | k ≤ i.1 }

/-- Unfolding lemma for `pcaResidualSubspace`. -/
theorem pcaResidualSubspace_def (X : Fin N → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    pcaResidualSubspace X k = (pcaEigenbasis X).spanIndices { i : Fin d | k ≤ i.1 } := by
  rfl

/-- The orthogonal complement of the top-$k$ principal subspace is the trailing residual subspace
`pcaResidualSubspace X k`. -/
theorem orthogonal_pcaTopSubspace (X : Fin N → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    (pcaTopSubspace X k)ᗮ = pcaResidualSubspace X k := by
  rw [pcaTopSubspace_def, pcaResidualSubspace_def, OrthonormalBasis.orthogonal_spanIndices]
  congr 1
  ext i
  simp

/-- The orthogonal complement of the trailing residual subspace `pcaResidualSubspace X k` is the
top-$k$ principal subspace `pcaTopSubspace X k`. -/
theorem orthogonal_pcaResidualSubspace (X : Fin N → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    (pcaResidualSubspace X k)ᗮ = pcaTopSubspace X k := by
  rw [pcaResidualSubspace_def, pcaTopSubspace_def, OrthonormalBasis.orthogonal_spanIndices]
  congr 1
  ext i
  simp

/-- For `k ≤ d`, the top-$k$ principal subspace `pcaTopSubspace X k` has dimension `k`. -/
theorem finrank_pcaTopSubspace (X : Fin N → EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : k ≤ d) :
    Module.finrank ℝ (pcaTopSubspace X k) = k := by
  rw [pcaTopSubspace_def]
  have hset : ({ i : Fin d | i.1 < k } : Set (Fin d)) =
      ((Finset.univ.filter fun i : Fin d ↦ i.1 < k) : Set (Fin d)) := by
    ext i
    simp
  rw [hset, OrthonormalBasis.finrank_spanIndices, Fin.card_filter_val_lt]
  omega

/-- For `k ≤ d`, the trailing residual subspace `pcaResidualSubspace X k` has dimension
`d - k`. -/
theorem finrank_pcaResidualSubspace (X : Fin N → EuclideanSpace ℝ (Fin d)) {k : ℕ}
    (hk : k ≤ d) :
    Module.finrank ℝ (pcaResidualSubspace X k) = d - k := by
  have horth := Submodule.finrank_add_finrank_orthogonal (pcaTopSubspace X k)
  rw [orthogonal_pcaTopSubspace, finrank_pcaTopSubspace X hk, finrank_euclideanSpace_fin] at horth
  omega

/-- The top-$k$ principal subspaces are monotone increasing in `k`. -/
theorem pcaTopSubspace_mono (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    Monotone (pcaTopSubspace X) := by
  intro k₁ k₂ hk
  rw [pcaTopSubspace_def, pcaTopSubspace_def]
  exact (pcaEigenbasis X).spanIndices_mono fun i hi ↦ Nat.lt_of_lt_of_le hi hk

/-- The trailing residual subspaces are antitone (nested downward) in `k`. -/
theorem pcaResidualSubspace_anti (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    Antitone (pcaResidualSubspace X) := by
  intro k₁ k₂ hk
  rw [pcaResidualSubspace_def, pcaResidualSubspace_def]
  exact (pcaEigenbasis X).spanIndices_mono fun i hi ↦ Nat.le_trans hk hi

end PcaSubspaces

section OptimalExplainedVariance

variable {N d : ℕ}

/-- The explained variance of the top-$k$ principal subspace equals the sum of the `k` largest
covariance eigenvalues: $\mathrm{EV}^{\mathcal{D}}(\langle \mathbf{u}_1, \dots, \mathbf{u}_k
\rangle) = \sum_{i < k} \lambda_i$. -/
theorem explainedVariance_pcaTopSubspace (X : Fin N → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    explainedVariance X (pcaTopSubspace X k) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.1 < k), pcaEigenvalues X i := by
  rw [pcaTopSubspace_def]
  have hset : ({ i : Fin d | i.1 < k } : Set (Fin d)) =
      ((Finset.univ.filter fun i : Fin d ↦ i.1 < k) : Set (Fin d)) := by
    ext i
    simp
  rw [hset, explainedVariance_spanIndices_pcaEigenbasis]

/-- The explained variance of the trailing principal residual subspace `pcaResidualSubspace X k`
equals the sum of the trailing covariance eigenvalues:
$\mathrm{EV}^{\mathcal{D}}(R_k) = \sum_{i=k+1}^d \lambda_i$. -/
theorem explainedVariance_pcaResidualSubspace (X : Fin N → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    explainedVariance X (pcaResidualSubspace X k) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ k ≤ i.1), pcaEigenvalues X i := by
  rw [pcaResidualSubspace_def]
  have hset : ({ i : Fin d | k ≤ i.1 } : Set (Fin d)) =
      ((Finset.univ.filter fun i : Fin d ↦ k ≤ i.1) : Set (Fin d)) := by
    ext i
    simp
  rw [hset, explainedVariance_spanIndices_pcaEigenbasis]

/-- Ky Fan upper bound on subspace explained variance: every `k`-dimensional subspace `U` has
explained variance at most `explainedVariance X (pcaTopSubspace X k)`. -/
theorem explainedVariance_le_pcaTopSubspace (X : Fin N → EuclideanSpace ℝ (Fin d))
    {k : ℕ} {U : Submodule ℝ (EuclideanSpace ℝ (Fin d))} (hU : Module.finrank ℝ U = k) :
    explainedVariance X U ≤ explainedVariance X (pcaTopSubspace X k) := by
  let v := stdOrthonormalBasis ℝ U
  rw [explainedVariance_eq_sum_orthonormalBasis X U v, explainedVariance_pcaTopSubspace]
  let w : Fin (Module.finrank ℝ U) → EuclideanSpace ℝ (Fin d) := fun j ↦ v j
  have hw : Orthonormal ℝ w := by
    rw [orthonormal_iff_ite]
    intro i j
    exact orthonormal_iff_ite.mp v.orthonormal i j
  have hsum :
      ∑ j : Fin (Module.finrank ℝ U), directionalVariance X (v j : EuclideanSpace ℝ (Fin d)) =
        ∑ j : Fin (Module.finrank ℝ U), RCLike.re ⟪sampleCovOp X (w j), w j⟫ := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [directionalVariance_eq_inner_sampleCovMatrix, ← sampleCovOp_def, real_inner_comm,
      RCLike.re_to_real]
  rw [hsum]
  have hkyfan :=
    (isSymmetric_sampleCovOp X).sum_re_inner_apply_self_le_sum_eigenvalues
      finrank_euclideanSpace_fin hw
  simpa only [Fintype.card_fin, hU, ← pcaEigenvalues_def] using hkyfan

/-- Optimality of the trailing principal residual subspace: among all `(d - k)`-dimensional
subspaces `S` of `EuclideanSpace ℝ (Fin d)`, `pcaResidualSubspace X k` achieves the minimum
explained variance. -/
theorem explainedVariance_pcaResidualSubspace_le (X : Fin N → EuclideanSpace ℝ (Fin d))
    {k : ℕ} (hk : k ≤ d)
    {S : Submodule ℝ (EuclideanSpace ℝ (Fin d))} (hS : Module.finrank ℝ S = d - k) :
    explainedVariance X (pcaResidualSubspace X k) ≤ explainedVariance X S := by
  have hS_orth_dim : Module.finrank ℝ Sᗮ = k := by
    have horth := Submodule.finrank_add_finrank_orthogonal S
    rw [hS, finrank_euclideanSpace_fin] at horth
    omega
  have htop_le : explainedVariance X Sᗮ ≤ explainedVariance X (pcaTopSubspace X k) :=
    explainedVariance_le_pcaTopSubspace X hS_orth_dim
  have hsum_pca := explainedVariance_add_orthogonal X (pcaTopSubspace X k)
  rw [orthogonal_pcaTopSubspace] at hsum_pca
  have hsum_S := explainedVariance_add_orthogonal X S
  linarith

/-- Dual Frobenius rank-$k$ reconstruction optimality: among all `k`-dimensional subspaces `U`,
the top-$k$ principal subspace `pcaTopSubspace X k` minimizes the sum of squared reconstruction
errors of the centered data vectors. -/
theorem centeredReconstructionError_pcaTopSubspace_le (X : Fin N → EuclideanSpace ℝ (Fin d))
    {k : ℕ} (hk : k ≤ d)
    {U : Submodule ℝ (EuclideanSpace ℝ (Fin d))} (hU : Module.finrank ℝ U = k) :
    ∑ i : Fin N,
        ‖(X i - sampleMean X) - (pcaTopSubspace X k).starProjection (X i - sampleMean X)‖ ^ 2 ≤
      ∑ i : Fin N,
        ‖(X i - sampleMean X) - U.starProjection (X i - sampleMean X)‖ ^ 2 := by
  by_cases hN : N = 0
  · subst hN
    simp
  · have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    have herr_eq (W : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
        (∑ i : Fin N, ‖(X i - sampleMean X) - W.starProjection (X i - sampleMean X)‖ ^ 2) =
          (N : ℝ) * explainedVariance X Wᗮ := by
      rw [explainedVariance_eq_centered, mul_inv_cancel_left₀ hNne]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Submodule.starProjection_orthogonal_val]
    rw [herr_eq (pcaTopSubspace X k), herr_eq U, orthogonal_pcaTopSubspace]
    have hU_orth : Module.finrank ℝ Uᗮ = d - k := by
      have horth := Submodule.finrank_add_finrank_orthogonal U
      rw [hU, finrank_euclideanSpace_fin] at horth
      omega
    exact mul_le_mul_of_nonneg_left
      (explainedVariance_pcaResidualSubspace_le X hk hU_orth) (Nat.cast_nonneg N)

end OptimalExplainedVariance

section AlphaResidualCorollary

attribute [local instance] Classical.propDecidable

variable {N d : ℕ}

/-- An `m`-dimensional $\alpha$-residual subspace (`m ≤ d`) exists if and only if the trailing
principal subspace `pcaResidualSubspace X (d - m)` is $\alpha$-residual. -/
theorem exists_alphaResidualSubspace_iff (X : Fin N → EuclideanSpace ℝ (Fin d)) (α : ℝ)
    {m : ℕ} (hm : m ≤ d) :
    IsAlphaResidualSubspace X α (pcaResidualSubspace X (d - m)) ↔
      ∃ S : Submodule ℝ (EuclideanSpace ℝ (Fin d)),
        Module.finrank ℝ S = m ∧ IsAlphaResidualSubspace X α S := by
  constructor
  · intro h
    refine ⟨pcaResidualSubspace X (d - m), ?_, h⟩
    have hrank := finrank_pcaResidualSubspace X (Nat.sub_le d m)
    omega
  · rintro ⟨S, hdim, hS⟩
    have hdm : d - m ≤ d := Nat.sub_le d m
    have hS' : Module.finrank ℝ S = d - (d - m) := by omega
    have hev := explainedVariance_pcaResidualSubspace_le X hdm hS'
    have hrv : relativeExplainedVariance X (pcaResidualSubspace X (d - m)) ≤
        relativeExplainedVariance X S := by
      rw [relativeExplainedVariance_def, relativeExplainedVariance_def]
      exact div_le_div_of_nonneg_right hev (totalVariance_nonneg X)
    rw [isAlphaResidualSubspace_iff] at hS ⊢
    exact hrv.trans hS

/-- Maximal dimension of an $\alpha$-residual subspace obtained via PCA by selecting trailing
principal components while the relative explained variance does not exceed $\alpha$. -/
noncomputable def pcaGreedyMaxDim (X : Fin N → EuclideanSpace ℝ (Fin d)) (α : ℝ) : ℕ :=
  ((Finset.Iic d).filter fun m ↦
    IsAlphaResidualSubspace X α (pcaResidualSubspace X (d - m))).sup id

/-- Unfolding lemma for `pcaGreedyMaxDim`. -/
theorem pcaGreedyMaxDim_def (X : Fin N → EuclideanSpace ℝ (Fin d)) (α : ℝ) :
    pcaGreedyMaxDim X α =
      ((Finset.Iic d).filter fun m ↦
        IsAlphaResidualSubspace X α (pcaResidualSubspace X (d - m))).sup id := by
  rfl

/-- The PCA greedy residual dimension never exceeds the ambient dimension `d`. -/
theorem pcaGreedyMaxDim_le (X : Fin N → EuclideanSpace ℝ (Fin d)) (α : ℝ) :
    pcaGreedyMaxDim X α ≤ d := by
  rw [pcaGreedyMaxDim_def]
  exact Finset.sup_le fun m hm ↦ Finset.mem_Iic.mp (Finset.mem_of_mem_filter m hm)

/-- When `0 ≤ α`, the trailing principal subspace of dimension `pcaGreedyMaxDim X α` is itself an
$\alpha$-residual subspace. -/
theorem isAlphaResidualSubspace_pcaGreedyMaxDim (X : Fin N → EuclideanSpace ℝ (Fin d))
    {α : ℝ} (hα : 0 ≤ α) :
    IsAlphaResidualSubspace X α (pcaResidualSubspace X (d - pcaGreedyMaxDim X α)) := by
  let F := (Finset.Iic d).filter fun m ↦
    IsAlphaResidualSubspace X α (pcaResidualSubspace X (d - m))
  have h0_mem : 0 ∈ F := by
    rw [Finset.mem_filter, Finset.mem_Iic]
    refine ⟨Nat.zero_le d, ?_⟩
    have hbot : pcaResidualSubspace X (d - 0) = ⊥ := by
      rw [Nat.sub_zero, pcaResidualSubspace_def, OrthonormalBasis.spanIndices_eq_span]
      have hemp : ({ i : Fin d | d ≤ i.1 } : Set (Fin d)) = ∅ := by
        ext i
        simp [Nat.not_le_of_lt i.2]
      simp [hemp]
    rw [hbot, isAlphaResidualSubspace_iff, relativeExplainedVariance_def, explainedVariance_bot,
      zero_div]
    exact hα
  obtain ⟨m₀, hm₀_mem, hm₀_eq⟩ := Finset.exists_mem_eq_sup F ⟨0, h0_mem⟩ id
  have hmax : pcaGreedyMaxDim X α = m₀ := by
    rw [pcaGreedyMaxDim_def]
    exact hm₀_eq
  rw [hmax]
  exact (Finset.mem_filter.mp hm₀_mem).2

/-- Every $\alpha$-residual subspace `S` has dimension at most `pcaGreedyMaxDim X α`. -/
theorem finrank_le_pcaGreedyMaxDim {X : Fin N → EuclideanSpace ℝ (Fin d)} {α : ℝ}
    {S : Submodule ℝ (EuclideanSpace ℝ (Fin d))} (hS : IsAlphaResidualSubspace X α S) :
    Module.finrank ℝ S ≤ pcaGreedyMaxDim X α := by
  have hm : Module.finrank ℝ S ≤ d := by
    simpa only [finrank_euclideanSpace_fin] using Submodule.finrank_le S
  have hpca : IsAlphaResidualSubspace X α (pcaResidualSubspace X (d - Module.finrank ℝ S)) :=
    (exists_alphaResidualSubspace_iff X α hm).mpr ⟨S, rfl, hS⟩
  rw [pcaGreedyMaxDim_def]
  exact Finset.le_sup (f := id)
    (Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hm, hpca⟩)

/-- For any dataset with strictly positive total variance, `pcaGreedyMaxDim X α` coincides with
the largest count `m ≤ d` of smallest covariance eigenvalues whose relative sum is at most `α`. -/
theorem pcaGreedyMaxDim_eq_sup_smallest_eigenvalues {X : Fin N → EuclideanSpace ℝ (Fin d)}
    (hvar : 0 < totalVariance X) (α : ℝ) :
    pcaGreedyMaxDim X α =
      ((Finset.Iic d).filter fun m ↦
        (∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ d - m ≤ i.1), pcaEigenvalues X i) /
          totalVariance X ≤ α).sup id := by
  rw [pcaGreedyMaxDim_def]
  congr 1
  ext m
  simp only [Finset.mem_filter]
  refine and_congr_right fun _ ↦ ?_
  rw [isAlphaResidualSubspace_iff_explainedVariance_le hvar,
    explainedVariance_pcaResidualSubspace, div_le_iff₀ hvar]

end AlphaResidualCorollary

section SourceErrata

/-- Counterexample distinguishing singular values of the centered matrix $\bar{X}$ from
eigenvalues of the empirical covariance matrix $\Sigma = \frac{1}{N} \bar{X}^T \bar{X}$: for the
centered 2-point dataset `X = ![![2, 0], ![-2, 0]]` in $\mathbb{R}^2$, the top covariance
eigenvalue and total explained variance equal `4`, whereas the top singular value of $\bar{X}$
equals $2\sqrt{2} \ne 4$. -/
theorem prop1_singularValues_ne_covEigenvalues_witness :
    let X : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![2, 0], WithLp.toLp 2 ![-2, 0]]
    pcaEigenvalues X 0 = 4 ∧
    explainedVariance X ⊤ = 4 ∧
    (centeredMatrix X).toEuclideanLin.singularValues 0 = 2 * Real.sqrt 2 ∧
    (centeredMatrix X).toEuclideanLin.singularValues 0 ≠ pcaEigenvalues X 0 := by
  intro X
  have hmean : sampleMean X = 0 := by
    ext j
    fin_cases j <;> simp [sampleMean_def, X, Fin.sum_univ_two]
  have htot : totalVariance X = 4 := by
    rw [totalVariance_def]
    simp only [hmean, sub_zero, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      EuclideanSpace.norm_sq_eq, X]
    norm_num
  have hev_top : explainedVariance X ⊤ = 4 := by
    rw [explainedVariance_top, htot]
  have heig0 : pcaEigenvalues X 0 = 4 := by
    have hsum := totalVariance_eq_sum_pcaEigenvalues X
    rw [htot, Fin.sum_univ_two] at hsum
    have hnonneg1 : 0 ≤ pcaEigenvalues X 1 := pcaEigenvalues_nonneg X 1
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have he₀_orth : Orthonormal ℝ (fun _ : Fin 1 ↦ e₀) := by
      rw [orthonormal_iff_ite]
      intro i j
      fin_cases i; fin_cases j
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [e₀, dotProduct, Fin.sum_univ_two]
    have hky :=
      (isSymmetric_sampleCovOp X).sum_re_inner_apply_self_le_sum_eigenvalues
        finrank_euclideanSpace_fin he₀_orth
    have hlhs :
        (∑ i : Fin 1, RCLike.re ⟪sampleCovOp X ((fun _ : Fin 1 ↦ e₀) i),
          (fun _ : Fin 1 ↦ e₀) i⟫) = 4 := by
      rw [Fin.sum_univ_one, RCLike.re_to_real, real_inner_comm, sampleCovOp_def,
        ← directionalVariance_eq_inner_sampleCovMatrix, directionalVariance_def]
      simp only [hmean, sub_zero, Fin.sum_univ_two, X, Matrix.cons_val_zero, Matrix.cons_val_one,
        e₀, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
      norm_num
    have hrhs :
        (∑ j ∈ Finset.univ.filter (fun j : Fin 2 ↦ (j : ℕ) < Fintype.card (Fin 1)),
          (isSymmetric_sampleCovOp X).eigenvalues finrank_euclideanSpace_fin j) =
          pcaEigenvalues X 0 := by
      have hfilt : (Finset.univ.filter fun j : Fin 2 ↦ (j : ℕ) < Fintype.card (Fin 1)) = {0} := by
        ext j
        fin_cases j <;> simp
      rw [hfilt, Finset.sum_singleton, ← pcaEigenvalues_def]
    rw [hlhs, hrhs] at hky
    linarith
  have hsing : (centeredMatrix X).toEuclideanLin.singularValues 0 = 2 * Real.sqrt 2 := by
    let A := (centeredMatrix X).toEuclideanLin
    let e := EuclideanSpace.basisFun (Fin 2) ℝ
    let μ : Fin 2 → ℝ := ![8, 0]
    have hμ : Antitone μ := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [μ] at hij ⊢
    have he : ∀ i : Fin 2, (LinearMap.adjoint A ∘ₗ A) (e i) = (μ i) • e i := by
      intro i
      have hadj : LinearMap.adjoint A = ((centeredMatrix X)ᵀ).toEuclideanLin := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
        exact (Matrix.toEuclideanLin_conjTranspose_eq_adjoint (centeredMatrix X)).symm
      rw [LinearMap.comp_apply, hadj]
      ext j
      (fin_cases i <;> fin_cases j <;>
        simp [A, e, μ, EuclideanSpace.basisFun_apply, Matrix.toLpLin_apply, Matrix.mulVec,
          dotProduct, Fin.sum_univ_two, centeredMatrix_apply, hmean, X])
      norm_num
    have hsq : A.singularValues (0 : Fin 2) ^ 2 = μ 0 :=
      A.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis e hμ he 0
    have hsq8 : A.singularValues 0 ^ 2 = (2 * Real.sqrt 2) ^ 2 := by
      have hrhs : (2 * Real.sqrt 2) ^ 2 = 8 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      simpa [μ, hrhs] using hsq
    have hs_nonneg : 0 ≤ A.singularValues 0 := A.singularValues_nonneg 0
    have h2_nonneg : 0 ≤ 2 * Real.sqrt 2 := by positivity
    nlinarith [sq_nonneg (A.singularValues 0 - 2 * Real.sqrt 2)]
  have hne : (centeredMatrix X).toEuclideanLin.singularValues 0 ≠ pcaEigenvalues X 0 := by
    rw [hsing, heig0]
    intro h
    have hsq : (2 * Real.sqrt 2) ^ 2 = (4 : ℝ) ^ 2 := congrArg (· ^ 2) h
    rw [mul_pow, Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq
  exact ⟨heig0, hev_top, hsing, hne⟩

end SourceErrata

end Papers.arxiv_2410_08113

end
