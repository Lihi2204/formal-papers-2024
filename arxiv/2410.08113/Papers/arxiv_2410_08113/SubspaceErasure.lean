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

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.Statistics.Whitening.Basic
public import TauCeti.Analysis.InnerProductSpace.BasisSpan
public import Papers.arxiv_2410_08113.ExplainedVariance
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Basis Restriction, Orthogonal Feature Projection, and LEACE Concept Erasure

This module formalizes the linear embedding decomposition and subspace removal methods of
Sections 3.1–3.2 and Appendix B.4 of Kuznetsov et al., *Robust AI-Generated Text Detection by
Restricted Embeddings* (`arXiv:2410.08113v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2410_08113.restrictedEmbedding`: basis-expansion restriction
  $\mathbf{z}' = \sum_{i \in S} \alpha_i \mathbf{c}_i$, together with complementary basis
  decomposition (`restrictedEmbedding_add_compl`) and equivalence with orthogonal projection onto
  `OrthonormalBasis.spanIndices` (`restrictedEmbedding_orthonormalBasis_eq_starProjection`).
- `Papers.arxiv_2410_08113.coordRestrict`: standard-basis coordinate nullification outside `S`,
  identified with `restrictedEmbedding` on `EuclideanSpace.basisFun`
  (`coordRestrict_eq_restrictedEmbedding`), together with bidirectional greedy removal intersection
  and retained-feature union duality (`coordRestrict_compl_inter`,
  `restrictedEmbedding_compl_inter`).
- `Papers.arxiv_2410_08113.featureErasure`: orthogonal feature-subspace erasure
  $\hat{\mathbf{z}} = \mathbf{z} - P_F(\mathbf{z})$, proved equal to orthogonal projection onto
  $F^\perp$, idempotent, vanishing precisely on $F$, and orthogonal to $F$.
- `Papers.arxiv_2410_08113.crossCovMatrix`, `Papers.arxiv_2410_08113.leaceWhitener`,
  `Papers.arxiv_2410_08113.leaceProjMatrix`, and `Papers.arxiv_2410_08113.leaceErase`:
  empirical cross-covariance $\Sigma_{ZY}$, Moore–Penrose whitener
  $W = (\Sigma_{ZZ}^{1/2})^+$, oblique projection matrix
  $I - W^+ (W \Sigma_{ZY})(W \Sigma_{ZY})^+ W$, and LEACE erasure operator.
- `Papers.arxiv_2410_08113.covSqrt_mul_leaceWhitener_mul_crossCovMatrix`,
  `Papers.arxiv_2410_08113.leaceProjMatrix_mul_self`, and
  `Papers.arxiv_2410_08113.leaceProjMatrix_mul_crossCovMatrix`: unconditional range-support,
  idempotence, and exact cross-covariance annihilation identities for LEACE.
- `Papers.arxiv_2410_08113.leaceErase_classCentroid_eq_of_nonempty`,
  `Papers.arxiv_2410_08113.not_strictLinearSeparation_leaceErase`,
  `Papers.arxiv_2410_08113.leaceErase_affine_mse_ge_constant`,
  `Papers.arxiv_2410_08113.leaceErase_oneHotLabel_affine_mse_ge_constant`,
  `Papers.arxiv_2410_08113.mul_crossCovMatrix_oneHotLabel_eq_zero_iff_classCentroid_eq`, and
  `Papers.arxiv_2410_08113.leaceProjMatrix_oneHotLabel_least_squares_optimal`: class-centroid
  collapse, impossibility of strict linear separation, unconditional constant-predictor optimality
  for affine classifiers, and least-squares distortion optimality of LEACE among all
  class-centroid-collapsing linear transforms.
- `Papers.arxiv_2410_08113.exists_nontrivial_leaceErase_witness`: non-degenerate 4-point 2-class
  witness in $\mathbb{R}^2$ strictly linearly separable before LEACE whose class centroids collapse
  to $0$ while orthogonal variance remains strictly positive.

## Source correspondence

- `arXiv:2410.08113v1`, Section 3.1 (`main.tex`, lines 161–172 and 189–195): basis decomposition
  $\mathbf{z} = \sum_{i=1}^d \alpha_i
  \mathbf{c}_i$, restricted embeddings $\mathbf{z}' = \sum_{i \in \mathcal{C}_g} \alpha_i
  \mathbf{c}_i$, coordinate nullification in the standard basis, and feature projection erasure
  $\hat{\mathbf{z}} = \mathbf{z} - P_F(\mathbf{z})$.
- `arXiv:2410.08113v1`, Section 3.2 (`\label{sec:removing}`, lines 206–209 and 215–220) and
  Appendix B.4 (`\label{sec:appendix_gready}`, lines 697–704): greedy bidirectional component
  removal intersection vs. retained component union, and LEACE concept erasure formula and
  geometric guarantees.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_08113

open scoped InnerProductSpace RealInnerProductSpace Matrix BigOperators

section BasisRestrictionAndGreedyDuality

variable {d : ℕ}

/-- Restricted embedding $\mathbf{z}' = \sum_{i \in S} \alpha_i \mathbf{c}_i$ obtained by keeping
only coordinates indexed by `S : Finset (Fin d)` in a basis `b` of `EuclideanSpace ℝ (Fin d)` and
nullifying the complementary components. -/
noncomputable def restrictedEmbedding
    (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (S : Finset (Fin d)) (z : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∑ i ∈ S, b.repr z i • b i

/-- Unfolding lemma for `restrictedEmbedding`. -/
theorem restrictedEmbedding_def
    (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (S : Finset (Fin d)) (z : EuclideanSpace ℝ (Fin d)) :
    restrictedEmbedding b S z = ∑ i ∈ S, b.repr z i • b i := by rfl

/-- Splitting a basis into `S` ("good" components) and `Sᶜ` ("bad" components) decomposes every
embedding `z` into the sum of its restricted parts. -/
theorem restrictedEmbedding_add_compl
    (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (S : Finset (Fin d)) (z : EuclideanSpace ℝ (Fin d)) :
    restrictedEmbedding b S z + restrictedEmbedding b Sᶜ z = z := by
  rw [restrictedEmbedding_def, restrictedEmbedding_def, Finset.sum_add_sum_compl, b.sum_repr]

private lemma restrictedEmbedding_mem_spanIndices
    (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (S : Finset (Fin d)) (z : EuclideanSpace ℝ (Fin d)) :
    restrictedEmbedding b.toBasis S z ∈ b.spanIndices (S : Set (Fin d)) := by
  rw [restrictedEmbedding_def]
  refine Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ ?_
  simpa using b.mem_spanIndices_of_mem (s := (S : Set (Fin d))) hi

/-- For an orthonormal basis `b`, nullifying basis coefficients outside `S` coincides with the
orthogonal projection `(b.spanIndices S).starProjection` onto the subspace spanned by
`{b i | i ∈ S}`. -/
theorem restrictedEmbedding_orthonormalBasis_eq_starProjection
    (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (S : Finset (Fin d)) (z : EuclideanSpace ℝ (Fin d)) :
    restrictedEmbedding b.toBasis S z = (b.spanIndices (S : Set (Fin d))).starProjection z := by
  have hmem : restrictedEmbedding b.toBasis S z ∈ b.spanIndices (S : Set (Fin d)) :=
    restrictedEmbedding_mem_spanIndices b S z
  have hsub : z - restrictedEmbedding b.toBasis S z = restrictedEmbedding b.toBasis Sᶜ z :=
    sub_eq_of_eq_add' (restrictedEmbedding_add_compl b.toBasis S z).symm
  have horth_mem : z - restrictedEmbedding b.toBasis S z ∈ (b.spanIndices (S : Set (Fin d)))ᗮ := by
    rw [hsub, b.orthogonal_spanIndices, ← Finset.coe_compl]
    exact restrictedEmbedding_mem_spanIndices b Sᶜ z
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem fun w hw ↦ ?_).symm
  rw [real_inner_comm]
  exact (Submodule.mem_orthogonal _ _).mp horth_mem w hw

/-- Coordinate restriction in the standard basis of `EuclideanSpace ℝ (Fin d)`, retaining
coordinates in `S` and setting coordinates outside `S` to `0`. -/
noncomputable def coordRestrict (S : Finset (Fin d))
    (z : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ if i ∈ S then z.ofLp i else 0)

/-- Unfolding lemma for `coordRestrict`. -/
theorem coordRestrict_def (S : Finset (Fin d)) (z : EuclideanSpace ℝ (Fin d)) :
    coordRestrict S z = WithLp.toLp 2 (fun i ↦ if i ∈ S then z.ofLp i else 0) := by rfl

@[simp, grind =]
theorem coordRestrict_apply (S : Finset (Fin d)) (z : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (coordRestrict S z).ofLp i = if i ∈ S then z.ofLp i else 0 := by rfl

/-- Standard-basis coordinate nullification `coordRestrict S z` equals `restrictedEmbedding` with
respect to `EuclideanSpace.basisFun`. -/
theorem coordRestrict_eq_restrictedEmbedding (S : Finset (Fin d))
    (z : EuclideanSpace ℝ (Fin d)) :
    coordRestrict S z =
      restrictedEmbedding (EuclideanSpace.basisFun (Fin d) ℝ).toBasis S z := by
  ext i
  rw [coordRestrict_apply, restrictedEmbedding_def, WithLp.ofLp_sum, Finset.sum_apply]
  simp only [OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, WithLp.ofLp_smul,
    Pi.smul_apply, smul_eq_mul, EuclideanSpace.single]
  split_ifs with hi
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [hji.symm]
    · intro hnot
      exact False.elim (hnot hi)
  · refine (Finset.sum_eq_zero fun j hj ↦ ?_).symm
    have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
    simp [hij]

/-- Greedy bidirectional removal/retention duality for standard-basis coordinate restriction:
nullifying the intersection `R₁ ∩ R₂` of harmful-component sets leaves the union `R₁ᶜ ∪ R₂ᶜ` of
retained coordinates. -/
theorem coordRestrict_compl_inter (R₁ R₂ : Finset (Fin d)) (z : EuclideanSpace ℝ (Fin d)) :
    coordRestrict (R₁ ∩ R₂)ᶜ z = coordRestrict (R₁ᶜ ∪ R₂ᶜ) z := by
  rw [Finset.compl_inter]

/-- Greedy bidirectional removal/retention duality for arbitrary basis restrictions: keeping the
complement of `R₁ ∩ R₂` coincides with keeping the union `R₁ᶜ ∪ R₂ᶜ` of retained basis vectors. -/
theorem restrictedEmbedding_compl_inter
    (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (R₁ R₂ : Finset (Fin d)) (z : EuclideanSpace ℝ (Fin d)) :
    restrictedEmbedding b (R₁ ∩ R₂)ᶜ z = restrictedEmbedding b (R₁ᶜ ∪ R₂ᶜ) z := by
  rw [Finset.compl_inter]

end BasisRestrictionAndGreedyDuality

section FeatureProjectionErasure

variable {d : ℕ}

/-- Orthogonal feature-subspace erasure $\hat{\mathbf{z}} = \mathbf{z} - P_F(\mathbf{z})$,
removing the orthogonal projection of `z` onto a feature subspace `F`. -/
noncomputable def featureErasure (F : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (z : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  z - F.starProjection z

/-- Unfolding lemma for `featureErasure`. -/
theorem featureErasure_def (F : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (z : EuclideanSpace ℝ (Fin d)) :
    featureErasure F z = z - F.starProjection z := by rfl

/-- Feature erasure coincides with orthogonal projection onto the orthogonal complement `Fᗮ`. -/
theorem featureErasure_eq_orthogonal_starProjection
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (z : EuclideanSpace ℝ (Fin d)) :
    featureErasure F z = Fᗮ.starProjection z := by
  rw [featureErasure_def, Submodule.starProjection_orthogonal_val]

/-- Feature erasure is idempotent: applying `featureErasure F` a second time leaves the erased
embedding unchanged. -/
@[simp]
theorem featureErasure_idempotent (F : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (z : EuclideanSpace ℝ (Fin d)) :
    featureErasure F (featureErasure F z) = featureErasure F z := by
  rw [featureErasure_eq_orthogonal_starProjection, featureErasure_eq_orthogonal_starProjection]
  have hmem : Fᗮ.starProjection z ∈ Fᗮ := by
    rw [Submodule.starProjection_apply]
    exact Subtype.prop _
  exact Submodule.starProjection_eq_self_iff.mpr hmem

/-- Feature erasure annihilates an embedding `z` if and only if `z` lies in the erased feature
subspace `F`. -/
@[simp]
theorem featureErasure_eq_zero_iff_mem (F : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (z : EuclideanSpace ℝ (Fin d)) :
    featureErasure F z = 0 ↔ z ∈ F := by
  rw [featureErasure_def, sub_eq_zero, eq_comm, Submodule.starProjection_eq_self_iff]

/-- Every vector `w` in the erased subspace `F` is orthogonal to `featureErasure F z`. -/
theorem inner_featureErasure_eq_zero {F : Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ F) (z : EuclideanSpace ℝ (Fin d)) :
    ⟪w, featureErasure F z⟫ = 0 := by
  rw [featureErasure_def]
  exact (Submodule.mem_orthogonal F _).mp (Submodule.sub_starProjection_mem_orthogonal z) w hw

end FeatureProjectionErasure

section LeaceConceptErasure

variable {N d k : ℕ}

/-- Empirical cross-covariance matrix $\Sigma_{ZY} = \frac{1}{N} \bar{Z}^T \bar{Y}$ between
embeddings `Z : Fin N → EuclideanSpace ℝ (Fin d)` and targets
`Y : Fin N → EuclideanSpace ℝ (Fin k)`. -/
noncomputable def crossCovMatrix (Z : Fin N → EuclideanSpace ℝ (Fin d))
    (Y : Fin N → EuclideanSpace ℝ (Fin k)) : Matrix (Fin d) (Fin k) ℝ :=
  ((N : ℝ)⁻¹) • ((centeredMatrix Z)ᵀ * centeredMatrix Y)

/-- Unfolding lemma for `crossCovMatrix`. -/
theorem crossCovMatrix_def (Z : Fin N → EuclideanSpace ℝ (Fin d))
    (Y : Fin N → EuclideanSpace ℝ (Fin k)) :
    crossCovMatrix Z Y = ((N : ℝ)⁻¹) • ((centeredMatrix Z)ᵀ * centeredMatrix Y) := by rfl

/-- Entrywise formula for `crossCovMatrix`. -/
theorem crossCovMatrix_apply (Z : Fin N → EuclideanSpace ℝ (Fin d))
    (Y : Fin N → EuclideanSpace ℝ (Fin k)) (j : Fin d) (m : Fin k) :
    crossCovMatrix Z Y j m =
      ((N : ℝ)⁻¹) * ∑ i : Fin N, (Z i - sampleMean Z).ofLp j * (Y i - sampleMean Y).ofLp m := by
  simp [crossCovMatrix_def, Matrix.mul_apply]

/-- Moore–Penrose whitening matrix $W = (\Sigma_{ZZ}^{1/2})^+$ associated with the empirical
covariance matrix `sampleCovMatrix Z`. -/
noncomputable def leaceWhitener (Z : Fin N → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  (Matrix.covSqrt (sampleCovMatrix Z)).pinv

/-- Unfolding lemma for `leaceWhitener`. -/
theorem leaceWhitener_def (Z : Fin N → EuclideanSpace ℝ (Fin d)) :
    leaceWhitener Z = (Matrix.covSqrt (sampleCovMatrix Z)).pinv := by rfl

/-- The LEACE oblique projection matrix
$P_{\mathrm{LEACE}} = I - W^+ (W \Sigma_{ZY}) (W \Sigma_{ZY})^+ W$. -/
noncomputable def leaceProjMatrix (Z : Fin N → EuclideanSpace ℝ (Fin d))
    (Y : Fin N → EuclideanSpace ℝ (Fin k)) : Matrix (Fin d) (Fin d) ℝ :=
  1 - (leaceWhitener Z).pinv * (leaceWhitener Z * crossCovMatrix Z Y) *
    (leaceWhitener Z * crossCovMatrix Z Y).pinv * leaceWhitener Z

/-- Unfolding lemma for `leaceProjMatrix`. -/
theorem leaceProjMatrix_def (Z : Fin N → EuclideanSpace ℝ (Fin d))
    (Y : Fin N → EuclideanSpace ℝ (Fin k)) :
    leaceProjMatrix Z Y =
      1 - (leaceWhitener Z).pinv * (leaceWhitener Z * crossCovMatrix Z Y) *
        (leaceWhitener Z * crossCovMatrix Z Y).pinv * leaceWhitener Z := by rfl

/-- The LEACE linear concept-erasure transform
$\hat{\mathbf{z}} = P_{\mathrm{LEACE}} \mathbf{z}$ on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def leaceErase (Z : Fin N → EuclideanSpace ℝ (Fin d))
    (Y : Fin N → EuclideanSpace ℝ (Fin k)) (z : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (leaceProjMatrix Z Y).toEuclideanLin z

/-- Unfolding lemma for `leaceErase`. -/
theorem leaceErase_def (Z : Fin N → EuclideanSpace ℝ (Fin d))
    (Y : Fin N → EuclideanSpace ℝ (Fin k)) (z : EuclideanSpace ℝ (Fin d)) :
    leaceErase Z Y z = (leaceProjMatrix Z Y).toEuclideanLin z := by rfl

private lemma isSymm_leaceWhitener (Z : Fin N → EuclideanSpace ℝ (Fin d)) :
    (leaceWhitener Z).IsSymm := by
  rw [leaceWhitener_def, Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial,
    ← Matrix.pinv_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
    (Matrix.isSymm_covSqrt (sampleCovMatrix Z)).eq]

private lemma covSqrt_mul_leaceWhitener_comm (Z : Fin N → EuclideanSpace ℝ (Fin d)) :
    Matrix.covSqrt (sampleCovMatrix Z) * leaceWhitener Z =
      leaceWhitener Z * Matrix.covSqrt (sampleCovMatrix Z) := by
  let S := Matrix.covSqrt (sampleCovMatrix Z)
  have h1 : (S * S.pinv)ᵀ = S * S.pinv := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.isHermitian_mul_pinv S).eq
  have h2 : (S * S.pinv)ᵀ = S.pinv * S := by
    rw [Matrix.transpose_mul, (Matrix.isSymm_covSqrt (sampleCovMatrix Z)).eq, ← leaceWhitener_def,
      (isSymm_leaceWhitener Z).eq, leaceWhitener_def]
  rw [leaceWhitener_def, ← h1, h2]

private lemma covSqrt_mul_leaceWhitener_mul_centeredMatrix_transpose
    (Z : Fin N → EuclideanSpace ℝ (Fin d)) :
    Matrix.covSqrt (sampleCovMatrix Z) * leaceWhitener Z * (centeredMatrix Z)ᵀ =
      (centeredMatrix Z)ᵀ := by
  by_cases hN : N = 0
  · subst hN
    ext j i
    exact Fin.elim0 i
  · let S := Matrix.covSqrt (sampleCovMatrix Z)
    let R : Matrix (Fin d) (Fin d) ℝ := 1 - S * leaceWhitener Z
    have hS_symm : Sᵀ = S := (Matrix.isSymm_covSqrt (sampleCovMatrix Z)).eq
    have hSW_symm : (S * leaceWhitener Z)ᵀ = S * leaceWhitener Z := by
      rw [leaceWhitener_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact (Matrix.isHermitian_mul_pinv S).eq
    have hR_symm : Rᵀ = R := by
      simp [R, Matrix.transpose_sub, hSW_symm]
    have hSR : S * R = 0 := by
      change S * (1 - Matrix.covSqrt (sampleCovMatrix Z) * leaceWhitener Z) = 0
      rw [covSqrt_mul_leaceWhitener_comm Z, Matrix.mul_sub, Matrix.mul_one, leaceWhitener_def]
      change S - S * (S.pinv * S) = 0
      rw [← Matrix.mul_assoc, Matrix.mul_pinv_mul_self, sub_self]
    have hSS : S * S = sampleCovMatrix Z :=
      (posSemidef_sampleCovMatrix Z).covSqrt_mul_self
    have hRcovR : Rᵀ * sampleCovMatrix Z * R = 0 := by
      calc
        Rᵀ * sampleCovMatrix Z * R = Rᵀ * (S * S) * R := by rw [hSS]
        _ = (Rᵀ * Sᵀ) * (S * R) := by simp [hS_symm, Matrix.mul_assoc]
        _ = (S * R)ᵀ * (S * R) := by rw [Matrix.transpose_mul]
        _ = 0 := by rw [hSR, Matrix.transpose_zero, Matrix.zero_mul]
    have hgram : ((N : ℝ)⁻¹) • ((centeredMatrix Z * R)ᵀ * (centeredMatrix Z * R)) = 0 := by
      calc
        ((N : ℝ)⁻¹) • ((centeredMatrix Z * R)ᵀ * (centeredMatrix Z * R)) =
            Rᵀ * (((N : ℝ)⁻¹) • ((centeredMatrix Z)ᵀ * centeredMatrix Z)) * R := by
          simp [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = Rᵀ * sampleCovMatrix Z * R := by rw [← sampleCovMatrix_def]
        _ = 0 := hRcovR
    have hNinv : (N : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hN)
    have hgram0 : (centeredMatrix Z * R)ᴴ * (centeredMatrix Z * R) = 0 := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial]
      exact (smul_eq_zero.mp hgram).resolve_left hNinv
    have hZR : centeredMatrix Z * R = 0 := by
      rw [← Matrix.trace_conjTranspose_mul_self_eq_zero_iff, hgram0, Matrix.trace_zero]
    have hRZt : R * (centeredMatrix Z)ᵀ = 0 := by
      calc
        R * (centeredMatrix Z)ᵀ = Rᵀ * (centeredMatrix Z)ᵀ := by rw [hR_symm]
        _ = (centeredMatrix Z * R)ᵀ := (Matrix.transpose_mul _ _).symm
        _ = 0 := by rw [hZR, Matrix.transpose_zero]
    dsimp [R, S] at hRZt
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at hRZt
    exact hRZt.symm

/-- Range-support identity for LEACE: $\Sigma_{ZZ}^{1/2} W \Sigma_{ZY} = \Sigma_{ZY}$ holds
unconditionally without invertibility assumptions on $\Sigma_{ZZ}$. -/
theorem covSqrt_mul_leaceWhitener_mul_crossCovMatrix
    (Z : Fin N → EuclideanSpace ℝ (Fin d)) (Y : Fin N → EuclideanSpace ℝ (Fin k)) :
    Matrix.covSqrt (sampleCovMatrix Z) * leaceWhitener Z * crossCovMatrix Z Y =
      crossCovMatrix Z Y := by
  rw [crossCovMatrix_def, Matrix.mul_smul, ← Matrix.mul_assoc,
    covSqrt_mul_leaceWhitener_mul_centeredMatrix_transpose]

/-- The LEACE projection matrix is idempotent:
$P_{\mathrm{LEACE}}^2 = P_{\mathrm{LEACE}}$. -/
theorem leaceProjMatrix_mul_self (Z : Fin N → EuclideanSpace ℝ (Fin d))
    (Y : Fin N → EuclideanSpace ℝ (Fin k)) :
    leaceProjMatrix Z Y * leaceProjMatrix Z Y = leaceProjMatrix Z Y := by
  let W := leaceWhitener Z
  let C := crossCovMatrix Z Y
  let A := W * C
  let B := W.pinv * A * A.pinv * W
  have hBB : B * B = B := by
    calc
      B * B = W.pinv * A * A.pinv * (W * W.pinv * W) * C * A.pinv * W := by
        dsimp [B, A]
        simp only [Matrix.mul_assoc]
      _ = W.pinv * (A * A.pinv * A) * A.pinv * W := by
        rw [Matrix.mul_pinv_mul_self W]
        dsimp [A]
        simp only [Matrix.mul_assoc]
      _ = B := by
        rw [Matrix.mul_pinv_mul_self A]
  change (1 - B) * (1 - B) = 1 - B
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, hBB, sub_self, sub_zero]

/-- Exact concept erasure identity: $P_{\mathrm{LEACE}} \Sigma_{ZY} = 0$. -/
theorem leaceProjMatrix_mul_crossCovMatrix (Z : Fin N → EuclideanSpace ℝ (Fin d))
    (Y : Fin N → EuclideanSpace ℝ (Fin k)) :
    leaceProjMatrix Z Y * crossCovMatrix Z Y = 0 := by
  let W := leaceWhitener Z
  let C := crossCovMatrix Z Y
  let A := W * C
  have hWpinv : W.pinv = Matrix.covSqrt (sampleCovMatrix Z) := by
    dsimp [W]
    rw [leaceWhitener_def, Matrix.pinv_pinv]
  rw [leaceProjMatrix_def]
  change (1 - W.pinv * A * A.pinv * W) * C = 0
  calc
    (1 - W.pinv * A * A.pinv * W) * C
      = C - W.pinv * (A * A.pinv * A) := by
          rw [Matrix.sub_mul, Matrix.one_mul]
          dsimp [A]
          simp only [Matrix.mul_assoc]
    _ = C - Matrix.covSqrt (sampleCovMatrix Z) * W * C := by
          rw [Matrix.mul_pinv_mul_self A, hWpinv]
          dsimp [A]
          simp only [Matrix.mul_assoc]
    _ = 0 := by
          rw [covSqrt_mul_leaceWhitener_mul_crossCovMatrix, sub_self]

end LeaceConceptErasure

section CentroidCollapseAndLinearSeparation

variable {N d k : ℕ}

/-- One-hot encoding $\mathbf{e}_{y_i} \in \mathbb{R}^k$ of a discrete class assignment
`y : Fin N → Fin k`. -/
noncomputable def oneHotLabel (y : Fin N → Fin k) (i : Fin N) : EuclideanSpace ℝ (Fin k) :=
  EuclideanSpace.single (y i) (1 : ℝ)

/-- Unfolding lemma for `oneHotLabel`. -/
theorem oneHotLabel_def (y : Fin N → Fin k) (i : Fin N) :
    oneHotLabel y i = EuclideanSpace.single (y i) (1 : ℝ) := by rfl

/-- Empirical centroid $\boldsymbol{\mu}_c = \frac{1}{|I_c|} \sum_{i \in I_c} \mathbf{z}_i$ of
class `c : Fin k` in dataset `Z`. -/
noncomputable def classCentroid (Z : Fin N → EuclideanSpace ℝ (Fin d))
    (y : Fin N → Fin k) (c : Fin k) : EuclideanSpace ℝ (Fin d) :=
  (((Finset.univ.filter fun i : Fin N ↦ y i = c).card : ℝ)⁻¹) •
    ∑ i ∈ Finset.univ.filter fun i : Fin N ↦ y i = c, Z i

/-- Unfolding lemma for `classCentroid`. -/
theorem classCentroid_def (Z : Fin N → EuclideanSpace ℝ (Fin d))
    (y : Fin N → Fin k) (c : Fin k) :
    classCentroid Z y c =
      (((Finset.univ.filter fun i : Fin N ↦ y i = c).card : ℝ)⁻¹) •
        ∑ i ∈ Finset.univ.filter fun i : Fin N ↦ y i = c, Z i := by rfl

private lemma sum_sub_sampleMean (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin N, (X i - sampleMean X) = 0 := by
  by_cases hN : N = 0
  · subst hN
    simp
  · have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    ext j
    rw [WithLp.ofLp_zero, Pi.zero_apply, WithLp.ofLp_sum, Finset.sum_apply]
    simp_rw [WithLp.ofLp_sub, Pi.sub_apply]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, sampleMean_def, WithLp.ofLp_smul, Pi.smul_apply, WithLp.ofLp_sum,
      Finset.sum_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hNne, one_mul, sub_self]

private lemma crossCovMatrix_oneHotLabel_mulVec_single
    (Z : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → Fin k) {c : Fin k}
    (hc : ∃ i : Fin N, y i = c) :
    (crossCovMatrix Z (oneHotLabel y)).toEuclideanLin (EuclideanSpace.single c (1 : ℝ)) =
      (((N : ℝ)⁻¹) * ((Finset.univ.filter fun i : Fin N ↦ y i = c).card : ℝ)) •
        (classCentroid Z y c - sampleMean Z) := by
  let Sc := Finset.univ.filter fun i : Fin N ↦ y i = c
  obtain ⟨i₀, hi₀⟩ := hc
  have hSc_pos : 0 < Sc.card :=
    Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
  have hnc_ne : (Sc.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hSc_pos.ne'
  have hzero_sum (j : Fin d) : ∑ i : Fin N, (Z i - sampleMean Z).ofLp j = 0 := by
    have h0 := congrFun (congrArg WithLp.ofLp (sum_sub_sampleMean Z)) j
    simpa [WithLp.ofLp_sum, Finset.sum_apply] using h0
  ext j
  rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_apply, dotProduct]
  simp only [Matrix.row_apply]
  have hcol : ∑ m : Fin k, crossCovMatrix Z (oneHotLabel y) j m *
      (EuclideanSpace.single c (1 : ℝ)).ofLp m = crossCovMatrix Z (oneHotLabel y) j c := by
    rw [Finset.sum_eq_single c]
    · simp [EuclideanSpace.single]
    · intro m _ hmc
      simp [EuclideanSpace.single, hmc]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ c))
  rw [hcol, crossCovMatrix_apply]
  have hsum_eq :
      ∑ i : Fin N, (Z i - sampleMean Z).ofLp j *
          (oneHotLabel y i - sampleMean (oneHotLabel y)).ofLp c =
        ∑ i ∈ Sc, (Z i - sampleMean Z).ofLp j := by
    have hsplit :
        ∑ i : Fin N, (Z i - sampleMean Z).ofLp j *
            (oneHotLabel y i - sampleMean (oneHotLabel y)).ofLp c =
          (∑ i : Fin N, (Z i - sampleMean Z).ofLp j * (oneHotLabel y i).ofLp c) -
            (∑ i : Fin N, (Z i - sampleMean Z).ofLp j) *
              (sampleMean (oneHotLabel y)).ofLp c := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [WithLp.ofLp_sub, Pi.sub_apply]
      ring
    rw [hsplit, hzero_sum j, zero_mul, sub_zero]
    simp only [Sc, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hyc : y i = c <;> simp [oneHotLabel_def, EuclideanSpace.single, hyc]
  rw [hsum_eq]
  have hSc_diff :
      ∑ i ∈ Sc, (Z i - sampleMean Z).ofLp j =
        (Sc.card : ℝ) * (classCentroid Z y c - sampleMean Z).ofLp j := by
    simp only [WithLp.ofLp_sub, Pi.sub_apply, classCentroid_def, WithLp.ofLp_smul,
      Pi.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul]
    rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hnc_ne, one_mul]
  rw [hSc_diff, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]

private lemma toEuclideanLin_mul_apply {m n p : ℕ}
    (M : Matrix (Fin m) (Fin n) ℝ) (K : Matrix (Fin n) (Fin p) ℝ)
    (u : EuclideanSpace ℝ (Fin p)) :
    M.toEuclideanLin (K.toEuclideanLin u) = (M * K).toEuclideanLin u := by
  ext j; simp [Matrix.toLpLin_apply]

/-- Under one-hot label LEACE erasure, the centroid of every nonempty class `c` maps to the same
image as the global sample mean `sampleMean Z`. -/
theorem leaceErase_classCentroid_eq_leaceErase_sampleMean
    (Z : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → Fin k) {c : Fin k}
    (hc : ∃ i : Fin N, y i = c) :
    leaceErase Z (oneHotLabel y) (classCentroid Z y c) =
      leaceErase Z (oneHotLabel y) (sampleMean Z) := by
  obtain ⟨i₀, hi₀⟩ := hc
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos i₀).ne'
  let Sc := Finset.univ.filter fun i : Fin N ↦ y i = c
  have hSc_pos : 0 < Sc.card :=
    Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
  have hcoef_ne : (N : ℝ)⁻¹ * (Sc.card : ℝ) ≠ 0 :=
    mul_ne_zero (inv_ne_zero hN_ne) (Nat.cast_ne_zero.mpr hSc_pos.ne')
  have hann :
      (leaceProjMatrix Z (oneHotLabel y)).toEuclideanLin
        ((crossCovMatrix Z (oneHotLabel y)).toEuclideanLin (EuclideanSpace.single c (1 : ℝ))) =
        0 := by
    rw [toEuclideanLin_mul_apply, leaceProjMatrix_mul_crossCovMatrix]
    simp
  rw [crossCovMatrix_oneHotLabel_mulVec_single Z y ⟨i₀, hi₀⟩, LinearMap.map_smul,
    map_sub] at hann
  have hsub0 := (smul_eq_zero.mp hann).resolve_left hcoef_ne
  rw [leaceErase_def, leaceErase_def]
  exact sub_eq_zero.mp hsub0

/-- Any two nonempty classes `c₁` and `c₂` have identical centroids after LEACE erasure. -/
theorem leaceErase_classCentroid_eq_of_nonempty
    (Z : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → Fin k) {c₁ c₂ : Fin k}
    (hc₁ : ∃ i : Fin N, y i = c₁) (hc₂ : ∃ i : Fin N, y i = c₂) :
    leaceErase Z (oneHotLabel y) (classCentroid Z y c₁) =
      leaceErase Z (oneHotLabel y) (classCentroid Z y c₂) := by
  rw [leaceErase_classCentroid_eq_leaceErase_sampleMean Z y hc₁,
    leaceErase_classCentroid_eq_leaceErase_sampleMean Z y hc₂]

private lemma leaceErase_classCentroid_eq_avg (Z : Fin N → EuclideanSpace ℝ (Fin d))
    (Y : Fin N → EuclideanSpace ℝ (Fin k)) (y : Fin N → Fin k) (c : Fin k) :
    leaceErase Z Y (classCentroid Z y c) =
      (((Finset.univ.filter fun i : Fin N ↦ y i = c).card : ℝ)⁻¹) •
        ∑ i ∈ Finset.univ.filter fun i : Fin N ↦ y i = c, leaceErase Z Y (Z i) := by
  simp [leaceErase_def, classCentroid_def, map_sum]

/-- Impossibility of strict linear separation after LEACE: no affine hyperplane `{z | ⟪w, z⟫ = b}`
can strictly separate two nonempty classes `c₁` and `c₂` on LEACE-erased embeddings. -/
theorem not_strictLinearSeparation_leaceErase
    (Z : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → Fin k) {c₁ c₂ : Fin k}
    (hc₁ : ∃ i : Fin N, y i = c₁) (hc₂ : ∃ i : Fin N, y i = c₂)
    (w : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    ¬ ((∀ i : Fin N, y i = c₁ → b < ⟪w, leaceErase Z (oneHotLabel y) (Z i)⟫) ∧
        (∀ i : Fin N, y i = c₂ → ⟪w, leaceErase Z (oneHotLabel y) (Z i)⟫ < b)) := by
  rintro ⟨h₁, h₂⟩
  let S₁ := Finset.univ.filter fun i : Fin N ↦ y i = c₁
  let S₂ := Finset.univ.filter fun i : Fin N ↦ y i = c₂
  obtain ⟨i₁, hi₁⟩ := hc₁
  obtain ⟨i₂, hi₂⟩ := hc₂
  have hS₁_ne : S₁.Nonempty := ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ i₁, hi₁⟩⟩
  have hS₂_ne : S₂.Nonempty := ⟨i₂, Finset.mem_filter.mpr ⟨Finset.mem_univ i₂, hi₂⟩⟩
  have hcard₁ : (0 : ℝ) < (S₁.card : ℝ) := Nat.cast_pos.mpr hS₁_ne.card_pos
  have hcard₂ : (0 : ℝ) < (S₂.card : ℝ) := Nat.cast_pos.mpr hS₂_ne.card_pos
  have hsum₁ : (S₁.card : ℝ) * b < ∑ i ∈ S₁, ⟪w, leaceErase Z (oneHotLabel y) (Z i)⟫ := by
    simpa [Finset.sum_const, nsmul_eq_mul] using
      Finset.sum_lt_sum_of_nonempty hS₁_ne fun i hi ↦ h₁ i (Finset.mem_filter.mp hi).2
  have hsum₂ : ∑ i ∈ S₂, ⟪w, leaceErase Z (oneHotLabel y) (Z i)⟫ < (S₂.card : ℝ) * b := by
    simpa [Finset.sum_const, nsmul_eq_mul] using
      Finset.sum_lt_sum_of_nonempty hS₂_ne fun i hi ↦ h₂ i (Finset.mem_filter.mp hi).2
  have hcent₁ : b < ⟪w, leaceErase Z (oneHotLabel y) (classCentroid Z y c₁)⟫ := by
    rw [leaceErase_classCentroid_eq_avg, inner_smul_right, inner_sum]
    exact (lt_inv_mul_iff₀ hcard₁).mpr hsum₁
  have hcent₂ : ⟪w, leaceErase Z (oneHotLabel y) (classCentroid Z y c₂)⟫ < b := by
    rw [leaceErase_classCentroid_eq_avg, inner_smul_right, inner_sum]
    exact (inv_mul_lt_iff₀ hcard₂).mpr hsum₂
  rw [leaceErase_classCentroid_eq_of_nonempty Z y ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩] at hcent₁
  linarith

private theorem leaceErase_linear_mse_ge_constant_of_range
    (Z : Fin N → EuclideanSpace ℝ (Fin d)) (Y : Fin N → EuclideanSpace ℝ (Fin k))
    {t : Fin N → ℝ} (ht_sum : ∑ i : Fin N, t i = 0)
    (ht_cov : (((N : ℝ)⁻¹) • ∑ i : Fin N, t i • (Z i - sampleMean Z)) ∈
      LinearMap.range (crossCovMatrix Z Y).toEuclideanLin)
    (w : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    ((N : ℝ)⁻¹) * ∑ i : Fin N, (t i) ^ 2 ≤
      ((N : ℝ)⁻¹) * ∑ i : Fin N, (⟪w, leaceErase Z Y (Z i)⟫ + b - t i) ^ 2 := by
  by_cases hN : N = 0
  · subst hN; simp
  · refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg N))
    obtain ⟨u, hu⟩ := ht_cov
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    have hsum_erase :
        (leaceProjMatrix Z Y).toEuclideanLin (∑ i : Fin N, t i • (Z i - sampleMean Z)) = 0 := by
      have hscale : ∑ i : Fin N, t i • (Z i - sampleMean Z) =
          (N : ℝ) • (((N : ℝ)⁻¹) • ∑ i : Fin N, t i • (Z i - sampleMean Z)) := by
        rw [smul_smul, mul_inv_cancel₀ hNne, one_smul]
      rw [hscale, ← hu, LinearMap.map_smul, toEuclideanLin_mul_apply,
        leaceProjMatrix_mul_crossCovMatrix]
      simp
    have hcross : ∑ i : Fin N, (⟪w, leaceErase Z Y (Z i)⟫ + b) * t i = 0 := by
      have hsplit (i : Fin N) :
          (⟪w, leaceErase Z Y (Z i)⟫ + b) * t i =
            ⟪w, t i • (leaceProjMatrix Z Y).toEuclideanLin (Z i - sampleMean Z)⟫ +
              (⟪w, leaceErase Z Y (sampleMean Z)⟫ + b) * t i := by
        have hlin : leaceErase Z Y (Z i) =
            (leaceProjMatrix Z Y).toEuclideanLin (Z i - sampleMean Z) +
              leaceErase Z Y (sampleMean Z) := by simp [leaceErase_def, sub_eq_add_neg]
        rw [hlin, inner_add_right, inner_smul_right]; ring
      simp_rw [hsplit, ← LinearMap.map_smul]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ht_sum, mul_zero, add_zero, ← inner_sum,
        ← map_sum, hsum_erase, inner_zero_right]
    have hexp :
        ∑ i : Fin N, (⟪w, leaceErase Z Y (Z i)⟫ + b - t i) ^ 2 =
          (∑ i : Fin N, (⟪w, leaceErase Z Y (Z i)⟫ + b) ^ 2) -
            2 * (∑ i : Fin N, (⟪w, leaceErase Z Y (Z i)⟫ + b) * t i) +
            ∑ i : Fin N, (t i) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
      sq_nonneg (⟪w, leaceErase Z Y (Z i)⟫ + b)]

private lemma crossCovMatrix_mulVec_single
    (Z : Fin N → EuclideanSpace ℝ (Fin d)) (Y : Fin N → EuclideanSpace ℝ (Fin k)) (m : Fin k) :
    (crossCovMatrix Z Y).toEuclideanLin (EuclideanSpace.single m (1 : ℝ)) =
      ((N : ℝ)⁻¹) • ∑ i : Fin N, (Y i - sampleMean Y).ofLp m • (Z i - sampleMean Z) := by
  ext j
  rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_apply, dotProduct,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply]
  have hcol : ∑ r : Fin k, (crossCovMatrix Z Y).row j r *
      (EuclideanSpace.single m (1 : ℝ)).ofLp r = crossCovMatrix Z Y j m := by
    rw [Finset.sum_eq_single m]
    · simp [Matrix.row_apply, EuclideanSpace.single]
    · intro r _ hrm
      simp [EuclideanSpace.single, hrm]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ m))
  rw [hcol, crossCovMatrix_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- Unconditional constant-predictor optimality guarantee of LEACE: for any dataset `(Z, Y)`,
no affine classifier `z ↦ A (leaceErase Z Y z) + b` achieves strictly lower empirical mean
squared error on `Y` than the constant predictor `sampleMean Y`. -/
theorem leaceErase_affine_mse_ge_constant
    (Z : Fin N → EuclideanSpace ℝ (Fin d)) (Y : Fin N → EuclideanSpace ℝ (Fin k))
    (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin k))
    (b : EuclideanSpace ℝ (Fin k)) :
    ((N : ℝ)⁻¹) * ∑ i : Fin N, ‖sampleMean Y - Y i‖ ^ 2 ≤
      ((N : ℝ)⁻¹) * ∑ i : Fin N, ‖A (leaceErase Z Y (Z i)) + b - Y i‖ ^ 2 := by
  have hcoord (m : Fin k) :
      ((N : ℝ)⁻¹) * ∑ i : Fin N, (sampleMean Y - Y i).ofLp m ^ 2 ≤
        ((N : ℝ)⁻¹) * ∑ i : Fin N, (A (leaceErase Z Y (Z i)) + b - Y i).ofLp m ^ 2 := by
    let t : Fin N → ℝ := fun i ↦ (Y i - sampleMean Y).ofLp m
    have ht_sum : ∑ i : Fin N, t i = 0 := by
      have h0 := congrFun (congrArg WithLp.ofLp (sum_sub_sampleMean Y)) m
      simpa [t, WithLp.ofLp_sum, Finset.sum_apply] using h0
    have ht_cov :
        (((N : ℝ)⁻¹) • ∑ i : Fin N, t i • (Z i - sampleMean Z)) ∈
          LinearMap.range (crossCovMatrix Z Y).toEuclideanLin :=
      ⟨EuclideanSpace.single m (1 : ℝ), crossCovMatrix_mulVec_single Z Y m⟩
    have hbound := leaceErase_linear_mse_ge_constant_of_range Z Y ht_sum ht_cov
      (LinearMap.adjoint A (EuclideanSpace.single m (1 : ℝ))) ((b - sampleMean Y).ofLp m)
    have hlhs :
        ((N : ℝ)⁻¹) * ∑ i : Fin N, (sampleMean Y - Y i).ofLp m ^ 2 =
          ((N : ℝ)⁻¹) * ∑ i : Fin N, (t i) ^ 2 := by
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hneg : (sampleMean Y - Y i).ofLp m = -t i := by simp [t]
      rw [hneg, neg_sq]
    have hrhs :
        ((N : ℝ)⁻¹) * ∑ i : Fin N, (A (leaceErase Z Y (Z i)) + b - Y i).ofLp m ^ 2 =
          ((N : ℝ)⁻¹) *
            ∑ i : Fin N,
              (⟪LinearMap.adjoint A (EuclideanSpace.single m (1 : ℝ)),
                  leaceErase Z Y (Z i)⟫ +
                (b - sampleMean Y).ofLp m - t i) ^ 2 := by
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hadj :
          ⟪LinearMap.adjoint A (EuclideanSpace.single m (1 : ℝ)), leaceErase Z Y (Z i)⟫ =
            (A (leaceErase Z Y (Z i))).ofLp m := by
        rw [LinearMap.adjoint_inner_left, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        rw [Finset.sum_eq_single m]
        · simp [EuclideanSpace.single]
        · intro r _ hrm
          simp [EuclideanSpace.single, hrm]
        · intro hnot
          exact False.elim (hnot (Finset.mem_univ m))
      rw [hadj]
      congr 1
      simp only [t, WithLp.ofLp_add, WithLp.ofLp_sub, Pi.add_apply, Pi.sub_apply]
      ring
    rw [hlhs, hrhs]
    exact hbound
  have hsum := Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) ↦ hcoord m
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hsum' :
      ((N : ℝ)⁻¹) * ∑ i : Fin N, ∑ m : Fin k, (sampleMean Y - Y i).ofLp m ^ 2 ≤
        ((N : ℝ)⁻¹) *
          ∑ i : Fin N, ∑ m : Fin k, (A (leaceErase Z Y (Z i)) + b - Y i).ofLp m ^ 2 := by
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    exact hsum
  simpa only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] using hsum'

/-- Unconditional constant-predictor optimality guarantee for `k`-class one-hot classification:
after LEACE concept erasure, no affine classifier `z ↦ A (leaceErase Z (oneHotLabel y) z) + b`
achieves strictly lower empirical mean squared error than the constant class-prior predictor
`sampleMean (oneHotLabel y)`. -/
theorem leaceErase_oneHotLabel_affine_mse_ge_constant
    (Z : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → Fin k)
    (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin k))
    (b : EuclideanSpace ℝ (Fin k)) :
    ((N : ℝ)⁻¹) * ∑ i : Fin N, ‖sampleMean (oneHotLabel y) - oneHotLabel y i‖ ^ 2 ≤
      ((N : ℝ)⁻¹) *
        ∑ i : Fin N, ‖A (leaceErase Z (oneHotLabel y) (Z i)) + b - oneHotLabel y i‖ ^ 2 :=
  leaceErase_affine_mse_ge_constant Z (oneHotLabel y) A b

end CentroidCollapseAndLinearSeparation

section LeastSquaresOptimalityAndWitness

variable {N d k : ℕ}

private lemma centered_distortion_eq_trace_mul_covSqrt
    (Z : Fin N → EuclideanSpace ℝ (Fin d)) (M : Matrix (Fin d) (Fin d) ℝ) :
    ((N : ℝ)⁻¹) *
        ∑ i : Fin N, ‖M.toEuclideanLin (Z i - sampleMean Z) - (Z i - sampleMean Z)‖ ^ 2 =
      (((M - 1) * Matrix.covSqrt (sampleCovMatrix Z)) *
        ((M - 1) * Matrix.covSqrt (sampleCovMatrix Z))ᵀ).trace := by
  let D : Matrix (Fin d) (Fin d) ℝ := M - 1
  let S : Matrix (Fin d) (Fin d) ℝ := Matrix.covSqrt (sampleCovMatrix Z)
  have hS_symm : Sᵀ = S := (Matrix.isSymm_covSqrt (sampleCovMatrix Z)).eq
  have hSS : S * S = sampleCovMatrix Z := (posSemidef_sampleCovMatrix Z).covSqrt_mul_self
  have hprod : (D * S) * (D * S)ᵀ =
      ((N : ℝ)⁻¹) • ((centeredMatrix Z * Dᵀ)ᵀ * (centeredMatrix Z * Dᵀ)) := by
    calc
      (D * S) * (D * S)ᵀ = D * (S * S) * Dᵀ := by
        simp [Matrix.transpose_mul, hS_symm, Matrix.mul_assoc]
      _ = D * sampleCovMatrix Z * Dᵀ := by rw [hSS]
      _ = ((N : ℝ)⁻¹) • ((centeredMatrix Z * Dᵀ)ᵀ * (centeredMatrix Z * Dᵀ)) := by
        simp [sampleCovMatrix_def, Matrix.transpose_mul, Matrix.mul_assoc]
  rw [show (M - 1) * Matrix.covSqrt (sampleCovMatrix Z) = D * S from rfl, hprod,
    Matrix.trace_smul, smul_eq_mul]
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hvec : M.toEuclideanLin (Z i - sampleMean Z) - (Z i - sampleMean Z) =
      D.toEuclideanLin (Z i - sampleMean Z) := by ext j; simp [D, Matrix.toLpLin_apply]
  rw [hvec, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hentry : ∑ m : Fin d, centeredMatrix Z i m * D j m =
      (D.toEuclideanLin (Z i - sampleMean Z)).ofLp j := by
    rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_apply, dotProduct]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [centeredMatrix_apply, Matrix.row_apply, mul_comm]
  rw [hentry, Real.norm_eq_abs, sq_abs, sq]

private lemma trace_mul_transpose_self_nonneg (V : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ (V * Vᵀ).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun a _ ↦ mul_self_nonneg (V j a)

/-- Least-squares optimality of LEACE: among all linear transforms `P : Matrix (Fin d) (Fin d) ℝ`
that annihilate the cross-covariance (`P * crossCovMatrix Z Y = 0`), `leaceProjMatrix Z Y`
minimizes the empirical mean squared distortion on centered embeddings. -/
theorem leaceProjMatrix_least_squares_optimal
    (Z : Fin N → EuclideanSpace ℝ (Fin d)) (Y : Fin N → EuclideanSpace ℝ (Fin k))
    {P : Matrix (Fin d) (Fin d) ℝ} (hP : P * crossCovMatrix Z Y = 0) :
    ((N : ℝ)⁻¹) *
        ∑ i : Fin N,
          ‖(leaceProjMatrix Z Y).toEuclideanLin (Z i - sampleMean Z) -
            (Z i - sampleMean Z)‖ ^ 2 ≤
      ((N : ℝ)⁻¹) *
        ∑ i : Fin N,
          ‖P.toEuclideanLin (Z i - sampleMean Z) - (Z i - sampleMean Z)‖ ^ 2 := by
  rw [centered_distortion_eq_trace_mul_covSqrt Z (leaceProjMatrix Z Y),
    centered_distortion_eq_trace_mul_covSqrt Z P]
  let S := Matrix.covSqrt (sampleCovMatrix Z)
  let W := leaceWhitener Z
  let C := crossCovMatrix Z Y
  let A := W * C
  let Q : Matrix (Fin d) (Fin d) ℝ := A * A.pinv
  have hWpinv : W.pinv = S := by dsimp [W, S]; rw [leaceWhitener_def, Matrix.pinv_pinv]
  have hQ_idem : Q * Q = Q := by dsimp [Q]; rw [← Matrix.mul_assoc, Matrix.mul_pinv_mul_self A]
  have hQ_symm : Qᵀ = Q := by
    dsimp [Q]; rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.isHermitian_mul_pinv A).eq
  have hWSW : W * S * W = W := by
    dsimp [W, S]; rw [leaceWhitener_def]; exact Matrix.pinv_mul_self_mul_pinv _
  have hSWQ : S * W * Q = Q := by
    calc
      S * W * Q = (W * S) * (W * C * A.pinv) := by
        dsimp [S, W, Q, A]; rw [covSqrt_mul_leaceWhitener_comm Z]
      _ = (W * S * W) * C * A.pinv := by simp only [Matrix.mul_assoc]
      _ = Q := by rw [hWSW]
  have hQWS : Q * (W * S) = Q := by
    calc
      Q * (W * S) = Qᵀ * (S * W)ᵀ := by
        dsimp [S, W]
        rw [hQ_symm, Matrix.transpose_mul, (Matrix.isSymm_covSqrt (sampleCovMatrix Z)).eq,
          (isSymm_leaceWhitener Z).eq]
      _ = (S * W * Q)ᵀ := (Matrix.transpose_mul _ _).symm
      _ = Q := by rw [hSWQ, hQ_symm]
  have hU_eq : (leaceProjMatrix Z Y - 1) * S = -(S * Q) := by
    have hsub : leaceProjMatrix Z Y - 1 = -(S * Q * W) := by
      rw [leaceProjMatrix_def]
      change (1 - W.pinv * A * A.pinv * W) - 1 = -(S * (A * A.pinv) * W)
      rw [hWpinv]; simp [Matrix.mul_assoc]
    rw [hsub, Matrix.neg_mul]; congr 1
    calc
      S * Q * W * S = S * (Q * (W * S)) := by simp only [Matrix.mul_assoc]
      _ = S * Q := by rw [hQWS]
  have hPSQ : P * S * Q = 0 := by
    calc
      P * S * Q = P * (S * W * C) * A.pinv := by dsimp [Q, A]; simp only [Matrix.mul_assoc]
      _ = (P * C) * A.pinv := by
        dsimp [S, W, C]; rw [covSqrt_mul_leaceWhitener_mul_crossCovMatrix Z Y]
      _ = 0 := by rw [hP, Matrix.zero_mul]
  let B : Matrix (Fin d) (Fin d) ℝ := (P - 1) * S
  let U : Matrix (Fin d) (Fin d) ℝ := -(S * Q)
  let V : Matrix (Fin d) (Fin d) ℝ := B * (1 - Q)
  have hBQ : B * Q = U := by
    dsimp [B, U]; rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul, hPSQ, zero_sub]
  have hBUV : B = U + V := by dsimp [V]; rw [← hBQ, Matrix.mul_sub, Matrix.mul_one, add_sub_cancel]
  have hUVt : U * Vᵀ = 0 := by
    dsimp [V]; rw [← hBQ, Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one, hQ_symm]
    calc
      B * Q * ((1 - Q) * Bᵀ) = B * (Q * (1 - Q)) * Bᵀ := by simp only [Matrix.mul_assoc]
      _ = 0 := by
        rw [Matrix.mul_sub, Matrix.mul_one, hQ_idem, sub_self, Matrix.mul_zero, Matrix.zero_mul]
  have hVUt : V * Uᵀ = 0 := by
    rw [← Matrix.transpose_zero, ← hUVt, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hBBt : B * Bᵀ = U * Uᵀ + V * Vᵀ := by
    rw [hBUV, Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, hUVt, hVUt,
      add_zero, zero_add]
  change (((leaceProjMatrix Z Y - 1) * S) * ((leaceProjMatrix Z Y - 1) * S)ᵀ).trace ≤
    (B * Bᵀ).trace
  rw [hU_eq]
  change (U * Uᵀ).trace ≤ (B * Bᵀ).trace
  rw [hBBt, Matrix.trace_add]
  linarith [trace_mul_transpose_self_nonneg V]

/-- Equivalence between cross-covariance annihilation `P * crossCovMatrix Z (oneHotLabel y) = 0`
and mapping all nonempty class centroids of `(Z, y)` to the same point. -/
theorem mul_crossCovMatrix_oneHotLabel_eq_zero_iff_classCentroid_eq
    (Z : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → Fin k)
    (P : Matrix (Fin d) (Fin d) ℝ) :
    P * crossCovMatrix Z (oneHotLabel y) = 0 ↔
      ∀ c₁ c₂ : Fin k, (∃ i : Fin N, y i = c₁) → (∃ i : Fin N, y i = c₂) →
        P.toEuclideanLin (classCentroid Z y c₁) = P.toEuclideanLin (classCentroid Z y c₂) := by
  constructor
  · intro hP c₁ c₂ hc₁ hc₂
    have hmean (c : Fin k) (hc : ∃ i : Fin N, y i = c) :
        P.toEuclideanLin (classCentroid Z y c) = P.toEuclideanLin (sampleMean Z) := by
      obtain ⟨i₀, hi₀⟩ := hc
      have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos i₀).ne'
      let Sc := Finset.univ.filter fun i : Fin N ↦ y i = c
      have hSc_pos : 0 < Sc.card :=
        Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
      have hcoef_ne : (N : ℝ)⁻¹ * (Sc.card : ℝ) ≠ 0 :=
        mul_ne_zero (inv_ne_zero hN_ne) (Nat.cast_ne_zero.mpr hSc_pos.ne')
      have hann :
          P.toEuclideanLin
              ((crossCovMatrix Z (oneHotLabel y)).toEuclideanLin
                (EuclideanSpace.single c (1 : ℝ))) = 0 := by
        rw [toEuclideanLin_mul_apply, hP]
        simp
      rw [crossCovMatrix_oneHotLabel_mulVec_single Z y ⟨i₀, hi₀⟩, LinearMap.map_smul,
        map_sub] at hann
      exact sub_eq_zero.mp ((smul_eq_zero.mp hann).resolve_left hcoef_ne)
    rw [hmean c₁ hc₁, hmean c₂ hc₂]
  · intro hcent
    ext j c
    simp only [Matrix.zero_apply]
    have hvec :
        (P * crossCovMatrix Z (oneHotLabel y)).toEuclideanLin
            (EuclideanSpace.single c (1 : ℝ)) = 0 := by
      rw [← toEuclideanLin_mul_apply]
      by_cases hc : ∃ i : Fin N, y i = c
      · obtain ⟨i₀, hi₀⟩ := hc
        have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos i₀).ne'
        have hsum_classes :
            ∑ c' : Fin k, ((Finset.univ.filter fun i : Fin N ↦ y i = c').card : ℝ) •
              P.toEuclideanLin (classCentroid Z y c') =
            (N : ℝ) • P.toEuclideanLin (sampleMean Z) := by
          simp only [← map_smul, ← map_sum]
          congr 1
          have hterm (c' : Fin k) :
              ((Finset.univ.filter fun i : Fin N ↦ y i = c').card : ℝ) •
                classCentroid Z y c' =
              ∑ i ∈ Finset.univ.filter fun i : Fin N ↦ y i = c', Z i := by
            let Sc' := Finset.univ.filter fun i : Fin N ↦ y i = c'
            by_cases hSc' : Sc'.Nonempty
            · have hne : (Sc'.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hSc'.card_pos.ne'
              rw [classCentroid_def, smul_smul, mul_inv_cancel₀ hne, one_smul]
            · rw [Finset.not_nonempty_iff_eq_empty] at hSc'
              simp [Sc', hSc']
          simp_rw [hterm]
          have hpart :
              (∑ c' : Fin k, ∑ i ∈ Finset.univ.filter fun i : Fin N ↦ y i = c', Z i) =
                ∑ i : Fin N, Z i := by
            simpa using
              (Finset.sum_fiberwise (s := (Finset.univ : Finset (Fin N))) (g := y) (f := Z))
          rw [hpart, sampleMean_def, smul_smul, mul_inv_cancel₀ hN_ne, one_smul]
        have hsum_const :
            ∑ c' : Fin k, ((Finset.univ.filter fun i : Fin N ↦ y i = c').card : ℝ) •
              P.toEuclideanLin (classCentroid Z y c') =
            (N : ℝ) • P.toEuclideanLin (classCentroid Z y c) := by
          have hterm' (c' : Fin k) :
              ((Finset.univ.filter fun i : Fin N ↦ y i = c').card : ℝ) •
                P.toEuclideanLin (classCentroid Z y c') =
              ((Finset.univ.filter fun i : Fin N ↦ y i = c').card : ℝ) •
                P.toEuclideanLin (classCentroid Z y c) := by
            by_cases hc' : ∃ i : Fin N, y i = c'
            · rw [hcent c' c hc' ⟨i₀, hi₀⟩]
            · have hemp : (Finset.univ.filter fun i : Fin N ↦ y i = c') = ∅ := by
                ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.notMem_empty, iff_false]; exact fun h ↦ hc' ⟨i, h⟩
              simp [hemp]
          simp_rw [hterm', ← Finset.sum_smul, ← Nat.cast_sum]
          have hcard_sum :
              ∑ c' : Fin k, (Finset.univ.filter fun i : Fin N ↦ y i = c').card = N := by
            simpa using
              (Finset.card_eq_sum_card_fiberwise (f := y) (s := (Finset.univ : Finset (Fin N)))
                (t := (Finset.univ : Finset (Fin k))) (fun _ _ ↦ Finset.mem_univ _)).symm
          rw [hcard_sum]
        have hmean_eq :
            P.toEuclideanLin (classCentroid Z y c) = P.toEuclideanLin (sampleMean Z) := by
          have hmul : (N : ℝ) • P.toEuclideanLin (classCentroid Z y c) =
              (N : ℝ) • P.toEuclideanLin (sampleMean Z) :=
            hsum_const.symm.trans hsum_classes
          exact smul_right_injective _ hN_ne hmul
        rw [crossCovMatrix_oneHotLabel_mulVec_single Z y ⟨i₀, hi₀⟩, LinearMap.map_smul,
          map_sub, hmean_eq, sub_self, smul_zero]
      · have hzero :
            (crossCovMatrix Z (oneHotLabel y)).toEuclideanLin
              (EuclideanSpace.single c (1 : ℝ)) = 0 := by
          ext r
          rw [crossCovMatrix_mulVec_single, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
            WithLp.ofLp_zero, Pi.zero_apply]
          by_cases hN : N = 0
          · subst hN; simp
          · have hzero_sum : ∑ i : Fin N, (Z i - sampleMean Z).ofLp r = 0 := by
              have h0 := congrFun (congrArg WithLp.ofLp (sum_sub_sampleMean Z)) r
              simpa [WithLp.ofLp_sum, Finset.sum_apply] using h0
            have hsum0 :
                (∑ i : Fin N,
                  ((oneHotLabel y i - sampleMean (oneHotLabel y)).ofLp c •
                    (Z i - sampleMean Z))).ofLp r = 0 := by
              rw [WithLp.ofLp_sum, Finset.sum_apply]
              have hterm0 (i : Fin N) :
                  ((oneHotLabel y i - sampleMean (oneHotLabel y)).ofLp c •
                    (Z i - sampleMean Z)).ofLp r =
                  -(sampleMean (oneHotLabel y)).ofLp c * (Z i - sampleMean Z).ofLp r := by
                have hyne : y i ≠ c := fun h ↦ hc ⟨i, h⟩
                simp [oneHotLabel_def, EuclideanSpace.single, hyne]
              simp_rw [hterm0]
              rw [← Finset.mul_sum, hzero_sum, mul_zero]
            rw [hsum0, mul_zero]
        rw [hzero]
        exact map_zero _
    have hj := congrFun (congrArg WithLp.ofLp hvec) j
    rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_apply, dotProduct] at hj
    have hcol : ∑ r : Fin k, (P * crossCovMatrix Z (oneHotLabel y)).row j r *
        (EuclideanSpace.single c (1 : ℝ)).ofLp r =
        (P * crossCovMatrix Z (oneHotLabel y)) j c := by
      rw [Finset.sum_eq_single c]
      · simp [Matrix.row_apply, EuclideanSpace.single]
      · intro r _ hrc
        simp [EuclideanSpace.single, hrc]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ c))
    rwa [hcol] at hj

/-- Geometric least-squares optimality of LEACE: among all linear transforms
`P : Matrix (Fin d) (Fin d) ℝ` that map all nonempty class centroids of `(Z, y)` to a common
point, `leaceErase Z (oneHotLabel y)` minimizes the empirical mean squared reconstruction
distortion on centered embeddings. -/
theorem leaceProjMatrix_oneHotLabel_least_squares_optimal
    (Z : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → Fin k)
    {P : Matrix (Fin d) (Fin d) ℝ}
    (hP : ∀ c₁ c₂ : Fin k, (∃ i : Fin N, y i = c₁) → (∃ i : Fin N, y i = c₂) →
      P.toEuclideanLin (classCentroid Z y c₁) = P.toEuclideanLin (classCentroid Z y c₂)) :
    ((N : ℝ)⁻¹) *
        ∑ i : Fin N,
          ‖leaceErase Z (oneHotLabel y) (Z i - sampleMean Z) - (Z i - sampleMean Z)‖ ^ 2 ≤
      ((N : ℝ)⁻¹) *
        ∑ i : Fin N,
          ‖P.toEuclideanLin (Z i - sampleMean Z) - (Z i - sampleMean Z)‖ ^ 2 := by
  simp_rw [leaceErase_def]
  exact leaceProjMatrix_least_squares_optimal Z (oneHotLabel y)
    ((mul_crossCovMatrix_oneHotLabel_eq_zero_iff_classCentroid_eq Z y P).mpr hP)

/-- Non-degenerate 4-point 2-class dataset in $\mathbb{R}^2$ demonstrating LEACE concept erasure:
before erasure, classes `0` and `1` are strictly linearly separable with distinct centroids
`(1, 0)` and `(-1, 0)`; after `leaceErase`, both class centroids collapse to `0` while directional
variance along the orthogonal vertical axis `e₁` remains strictly positive (`= 1`). -/
theorem exists_nontrivial_leaceErase_witness :
    ∃ (Z : Fin 4 → EuclideanSpace ℝ (Fin 2)) (y : Fin 4 → Fin 2),
      (∃ (w : EuclideanSpace ℝ (Fin 2)) (b : ℝ),
        (∀ i : Fin 4, y i = 0 → b < ⟪w, Z i⟫) ∧
        (∀ i : Fin 4, y i = 1 → ⟪w, Z i⟫ < b)) ∧
      classCentroid Z y 0 ≠ classCentroid Z y 1 ∧
      leaceErase Z (oneHotLabel y) (classCentroid Z y 0) = 0 ∧
      leaceErase Z (oneHotLabel y) (classCentroid Z y 1) = 0 ∧
      0 < directionalVariance (fun i ↦ leaceErase Z (oneHotLabel y) (Z i))
        (EuclideanSpace.single 1 (1 : ℝ)) := by
  let z₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let z₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
  let z₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 1]
  let z₃ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, -1]
  let Z : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![z₀, z₁, z₂, z₃]
  let y : Fin 4 → Fin 2 := ![0, 0, 1, 1]
  have hmeanZ : sampleMean Z = 0 := by
    ext j
    fin_cases j <;> simp [sampleMean_def, Z, z₀, z₁, z₂, z₃, Fin.sum_univ_four]
  have hcovZ : sampleCovMatrix Z = 1 := by
    ext j m
    rw [sampleCovMatrix_apply]
    fin_cases j <;> fin_cases m <;>
      simp only [hmeanZ, sub_zero, Z, z₀, z₁, z₂, z₃, Fin.sum_univ_four, WithLp.ofLp_toLp,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] <;> norm_num
  have hsqrtZ : Matrix.covSqrt (sampleCovMatrix Z) = 1 := by
    rw [hcovZ]
    exact ((Matrix.PosSemidef.one.eq_covSqrt_iff Matrix.PosSemidef.one).mpr
      (Matrix.mul_one 1)).symm
  have hwhitener : leaceWhitener Z = 1 := by
    rw [leaceWhitener_def, hsqrtZ, Matrix.pinv_one]
  have hmeanY : sampleMean (oneHotLabel y) = WithLp.toLp 2 ![1 / 2, 1 / 2] := by
    ext m
    fin_cases m <;>
      simp only [sampleMean_def, oneHotLabel_def, y, Fin.sum_univ_four, EuclideanSpace.single,
        WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.isValue, Fin.zero_eta, Fin.mk_one] <;> norm_num
  let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 / 2, -1 / 2], ![0, 0]]
  have hcross : crossCovMatrix Z (oneHotLabel y) = C := by
    ext j m
    rw [crossCovMatrix_apply]
    fin_cases j <;> fin_cases m <;>
      simp only [hmeanZ, hmeanY, sub_zero, Z, z₀, z₁, z₂, z₃, oneHotLabel_def, y, C,
        Fin.sum_univ_four, EuclideanSpace.single, WithLp.ofLp_sub, Pi.sub_apply,
        WithLp.ofLp_toLp, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.isValue] <;> norm_num
  let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![-1, 0]]
  have hCpinv : C.pinv = G := by
    refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩ <;>
      · ext i j
        fin_cases i <;> fin_cases j <;>
          simp only [C, G, Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial,
            Matrix.of_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
            Fin.isValue] <;> norm_num
  have hproj : leaceProjMatrix Z (oneHotLabel y) = Matrix.of ![![0, 0], ![0, 1]] := by
    rw [leaceProjMatrix_def, hwhitener, Matrix.pinv_one, hcross]
    simp only [Matrix.one_mul, Matrix.mul_one, hCpinv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [C, G, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.of_apply,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] <;> norm_num
  refine ⟨Z, y, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨EuclideanSpace.single 0 (1 : ℝ), 0, ?_, ?_⟩
    · intro i hi
      fin_cases i <;>
        simp [y, Z, z₀, z₁, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
          EuclideanSpace.single, Pi.single_apply] at hi ⊢
    · intro i hi
      fin_cases i <;>
        simp [y, Z, z₂, z₃, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
          EuclideanSpace.single, Pi.single_apply] at hi ⊢
  · intro hceq
    have h0 := congrFun (congrArg WithLp.ofLp hceq) 0
    have hf0_card : (Finset.univ.filter fun i : Fin 4 ↦ y i = 0).card = 2 := by decide
    have hf1_card : (Finset.univ.filter fun i : Fin 4 ↦ y i = 1).card = 2 := by decide
    have hc0 : (classCentroid Z y 0).ofLp 0 = 1 := by
      rw [classCentroid_def, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_sum,
        Finset.sum_apply, Finset.sum_filter, hf0_card, Fin.sum_univ_four]
      simp only [y, Z, z₀, z₁, z₂, z₃, WithLp.ofLp_toLp, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.isValue]
      norm_num
    have hc1 : (classCentroid Z y 1).ofLp 0 = -1 := by
      rw [classCentroid_def, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_sum,
        Finset.sum_apply, Finset.sum_filter, hf1_card, Fin.sum_univ_four]
      simp only [y, Z, z₀, z₁, z₂, z₃, WithLp.ofLp_toLp, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.isValue]
      norm_num
    linarith
  · rw [leaceErase_classCentroid_eq_leaceErase_sampleMean Z y (c := 0) ⟨0, rfl⟩, hmeanZ,
      leaceErase_def, map_zero]
  · rw [leaceErase_classCentroid_eq_leaceErase_sampleMean Z y (c := 1) ⟨2, rfl⟩, hmeanZ,
      leaceErase_def, map_zero]
  · have hmean_hat : sampleMean (fun i ↦ leaceErase Z (oneHotLabel y) (Z i)) = 0 := by
      rw [sampleMean_def]
      have hsum : (∑ i : Fin 4, leaceErase Z (oneHotLabel y) (Z i)) =
          (leaceProjMatrix Z (oneHotLabel y)).toEuclideanLin (∑ i : Fin 4, Z i) := by
        simp [leaceErase_def, map_sum]
      have hsumZ : ∑ i : Fin 4, Z i = 0 := by
        ext j
        fin_cases j <;> simp [Z, z₀, z₁, z₂, z₃, Fin.sum_univ_four]
      rw [hsum, hsumZ, map_zero, smul_zero]
    have herase_coord (i : Fin 4) :
        ⟪leaceErase Z (oneHotLabel y) (Z i), EuclideanSpace.single 1 (1 : ℝ)⟫ =
          (Z i).ofLp 1 := by
      rw [leaceErase_def, hproj, EuclideanSpace.inner_eq_star_dotProduct]
      simp [Matrix.toLpLin_apply, dotProduct, EuclideanSpace.single, Fin.sum_univ_two]
    rw [directionalVariance_def, hmean_hat]
    simp only [sub_zero, herase_coord, Fin.sum_univ_four, Z, z₀, z₁, z₂, z₃,
      WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    norm_num

end LeastSquaresOptimalityAndWitness

end Papers.arxiv_2410_08113
