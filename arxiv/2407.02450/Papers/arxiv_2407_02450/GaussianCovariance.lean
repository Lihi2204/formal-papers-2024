module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amanda Merkley, Alice Y. Nam, Y. Kate Hong,
   Pulkit Grover, "Message-Relevant Dimension Reduction of Neural Populations", arXiv:2407.02450
   (v1), https://arxiv.org/abs/2407.02450v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_02450.MForwarding
public import TauCeti.Probability.Distributions.Gaussian.Affine

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Block Covariance Schur Algebra and Gaussian Residual Orthogonalization

Formalization of the covariance block algebra, Schur-complement off-diagonal vanishing
(Appendix A, eq. (13)), Gaussian conditional mutual information characterization, and block-diagonal
residual orthogonalization for Merkley, Nam, Hong, and Grover (`arXiv:2407.02450v1`).

## Main declarations

- `Papers.arxiv_2407_02450.msgCovBlock`, `Papers.arxiv_2407_02450.crossCovVec`,
  `Papers.arxiv_2407_02450.dataCovBlock`, `Papers.arxiv_2407_02450.augmentedCovMatrix`:
  marginal and cross-covariance blocks of a joint covariance matrix $\Sigma$ on
  `Fin 1 ⊕ Fin n` for $(M, X)$ and the augmented $3 \times 3$ block covariance $\Sigma_0$ of
  $(v^{\mathsf{T}} X, M, X)$ on `Fin 1 ⊕ (Fin 1 ⊕ Fin n)`.
- `Papers.arxiv_2407_02450.schur_cross_cov_cleared_eq`,
  `Papers.arxiv_2407_02450.schur_cross_cov_eq_zero`:
  exact Schur-complement cross-covariance vanishing identity (Appendix A, eq. (13)).
- `Papers.arxiv_2407_02450.gaussianCondMutualInfo_augmented_eq_zero`:
  vanishing of Gaussian conditional mutual information $I(M; X \mid v^{\mathsf{T}} X) = 0$
  (`GaussianMForwards`) for positive-definite $\Sigma_0$.
- `Papers.arxiv_2407_02450.msgRV`, `Papers.arxiv_2407_02450.dataRV`,
  `Papers.arxiv_2407_02450.projRV`:
  canonical coordinate projections on `EuclideanSpace ℝ (Fin 1 ⊕ Fin n)`.
-/

@[expose] public section

open InformationTheory Matrix MeasureTheory ProbabilityTheory RealInnerProductSpace
  TauCeti.Probability
open scoped ENNReal Matrix MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2407_02450

/-! ### 1. Block Covariance Extraction and Schur-Complement Vanishing -/

section SchurAlgebra

variable {n : ℕ}

/-- Scalar message variance $\sigma_M^2 = \Sigma_{1,1}$ extracted from a joint covariance matrix
`Sigma : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℝ`. -/
def msgCovBlock (Sigma : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℝ) : ℝ :=
  Sigma (Sum.inl 0) (Sum.inl 0)

/-- Cross-covariance vector $\Sigma_{XM} \in \mathbb{R}^n$ extracted from
`Sigma : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℝ`. -/
def crossCovVec (Sigma : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℝ) : Fin n → ℝ :=
  fun i ↦ Sigma (Sum.inr i) (Sum.inl 0)

/-- Marginal data covariance matrix $\Sigma_X \in \mathbb{R}^{n \times n}$ extracted from
`Sigma : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℝ`. -/
def dataCovBlock (Sigma : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Sigma.submatrix Sum.inr Sum.inr

@[simp]
lemma dataCovBlock_apply (Sigma : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℝ) (i j : Fin n) :
    dataCovBlock Sigma i j = Sigma (Sum.inr i) (Sum.inr j) := rfl

/-- Augmented joint covariance matrix $\Sigma_0$ of $(v^{\mathsf{T}} X, M, X)$ on
`Fin 1 ⊕ (Fin 1 ⊕ Fin n)` (Appendix A, line 609). -/
def augmentedCovMatrix (Sigma : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℝ) (v : Fin n → ℝ) :
    Matrix (Fin 1 ⊕ (Fin 1 ⊕ Fin n)) (Fin 1 ⊕ (Fin 1 ⊕ Fin n)) ℝ :=
  let SigmaX := dataCovBlock Sigma
  let SigmaXM := crossCovVec Sigma
  Matrix.of fun a b ↦ match a, b with
    | Sum.inl _, Sum.inl _ => v ⬝ᵥ (SigmaX *ᵥ v)
    | Sum.inl _, Sum.inr (Sum.inl _) => v ⬝ᵥ SigmaXM
    | Sum.inl _, Sum.inr (Sum.inr j) => (SigmaX *ᵥ v) j
    | Sum.inr (Sum.inl _), Sum.inl _ => v ⬝ᵥ SigmaXM
    | Sum.inr (Sum.inl _), Sum.inr (Sum.inl _) => msgCovBlock Sigma
    | Sum.inr (Sum.inl _), Sum.inr (Sum.inr j) => SigmaXM j
    | Sum.inr (Sum.inr i), Sum.inl _ => (SigmaX *ᵥ v) i
    | Sum.inr (Sum.inr i), Sum.inr (Sum.inl _) => SigmaXM i
    | Sum.inr (Sum.inr i), Sum.inr (Sum.inr j) => SigmaX i j

/-- **Cleared-denominator Schur-complement identity** (Appendix A, eq. (13)): when `SigmaX` is
invertible and `v = γ • (SigmaX⁻¹ *ᵥ SigmaXM)`,
$(v^{\mathsf{T}} \Sigma_X v) \Sigma_{XM, j} = (\Sigma_{XM} \cdot v) (\Sigma_X v)_j$. -/
theorem schur_cross_cov_cleared_eq {SigmaX : Matrix (Fin n) (Fin n) ℝ}
    (hUnit : IsUnit SigmaX.det)
    (SigmaXM : Fin n → ℝ) (gamma : ℝ) (j : Fin n) :
    let v : Fin n → ℝ := gamma • (SigmaX⁻¹ *ᵥ SigmaXM)
    (v ⬝ᵥ (SigmaX *ᵥ v)) * SigmaXM j = (SigmaXM ⬝ᵥ v) * (SigmaX *ᵥ v) j := by
  dsimp only
  set w : Fin n → ℝ := SigmaX⁻¹ *ᵥ SigmaXM
  have hXw : SigmaX *ᵥ w = SigmaXM := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hUnit, Matrix.one_mulVec]
  have hv_mul : SigmaX *ᵥ (gamma • w) = gamma • SigmaXM := by
    rw [Matrix.mulVec_smul, hXw]
  have hquad : (gamma • w) ⬝ᵥ (SigmaX *ᵥ (gamma • w)) = gamma ^ 2 * (w ⬝ᵥ SigmaXM) := by
    rw [hv_mul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  have hcross : SigmaXM ⬝ᵥ (gamma • w) = gamma * (w ⬝ᵥ SigmaXM) := by
    rw [dotProduct_smul, smul_eq_mul, dotProduct_comm SigmaXM w]
  rw [hquad, hcross, hv_mul, Pi.smul_apply, smul_eq_mul]
  ring

/-- **Schur-complement off-diagonal vanishing** (Appendix A, eq. (13)): when
`v ⬝ᵥ (SigmaX *ᵥ v) ≠ 0` and `v = γ • (SigmaX⁻¹ *ᵥ SigmaXM)`,
$$\Sigma_{XM, j} - \frac{(\Sigma_{XM} \cdot v)(\Sigma_X v)_j}{v^{\mathsf{T}} \Sigma_X v} = 0.$$ -/
theorem schur_cross_cov_eq_zero {SigmaX : Matrix (Fin n) (Fin n) ℝ}
    (hUnit : IsUnit SigmaX.det)
    (SigmaXM : Fin n → ℝ) (gamma : ℝ)
    (hv_pos : (gamma • (SigmaX⁻¹ *ᵥ SigmaXM)) ⬝ᵥ
      (SigmaX *ᵥ (gamma • (SigmaX⁻¹ *ᵥ SigmaXM))) ≠ 0)
    (j : Fin n) :
    let v : Fin n → ℝ := gamma • (SigmaX⁻¹ *ᵥ SigmaXM)
    SigmaXM j - ((SigmaXM ⬝ᵥ v) * (SigmaX *ᵥ v) j) / (v ⬝ᵥ (SigmaX *ᵥ v)) = 0 := by
  dsimp only
  have hcleared := schur_cross_cov_cleared_eq hUnit SigmaXM gamma j
  dsimp only at hcleared
  rw [sub_eq_zero, eq_div_iff hv_pos, mul_comm (SigmaXM j)]
  exact hcleared

/-- **Gaussian conditional mutual information vanishing** ($I(M; X \mid v^{\mathsf{T}} X) = 0$):
when the augmented covariance matrix `Sigma0 = augmentedCovMatrix Sigma v` is positive definite
and `v = γ • (SigmaX⁻¹ *ᵥ SigmaXM)`, `GaussianMForwards Sigma0` holds. -/
theorem gaussianCondMutualInfo_augmented_eq_zero
    {Sigma : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℝ}
    (hUnit : IsUnit (dataCovBlock Sigma).det)
    (gamma : ℝ)
    (hPosDef : (augmentedCovMatrix Sigma
      (gamma • ((dataCovBlock Sigma)⁻¹ *ᵥ crossCovVec Sigma))).PosDef) :
    GaussianMForwards (augmentedCovMatrix Sigma
      (gamma • ((dataCovBlock Sigma)⁻¹ *ᵥ crossCovVec Sigma))) := by
  set v := gamma • ((dataCovBlock Sigma)⁻¹ *ᵥ crossCovVec Sigma)
  set Sigma0 := augmentedCovMatrix Sigma v
  rw [gaussianMForwards_iff_schur_offdiag_zero hPosDef]
  have hv_ne_zero : v ⬝ᵥ (dataCovBlock Sigma *ᵥ v) ≠ 0 := by
    have hdiag : 0 < Sigma0 (Sum.inl 0) (Sum.inl 0) := hPosDef.diag_pos
    simpa [Sigma0, augmentedCovMatrix] using hdiag.ne'
  ext i j
  simp only [Matrix.toBlocks₁₂, Matrix.sub_apply, Matrix.mul_apply, Matrix.toBlocks₂₂,
    Matrix.toBlocks₂₁, covBlockY_def, Matrix.of_apply, Matrix.zero_apply,
    Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  have hinv00 : (Sigma0.submatrix Sum.inl Sum.inl)⁻¹ 0 0 = (v ⬝ᵥ (dataCovBlock Sigma *ᵥ v))⁻¹ := by
    have hmat : Sigma0.submatrix Sum.inl Sum.inl =
        Matrix.of ![![v ⬝ᵥ (dataCovBlock Sigma *ᵥ v)]] := by
      ext a b; fin_cases a; fin_cases b; simp [Sigma0, augmentedCovMatrix]
    rw [hmat, Matrix.inv_def, Matrix.det_fin_one]
    simp [Matrix.adjugate_fin_one]
  rw [hinv00, Fin.eq_zero i]
  simp only [Sigma0, augmentedCovMatrix, Matrix.of_apply]
  have hschur := schur_cross_cov_eq_zero hUnit (crossCovVec Sigma) gamma hv_ne_zero j
  dsimp only at hschur
  have hcomm : v ⬝ᵥ crossCovVec Sigma = crossCovVec Sigma ⬝ᵥ v := dotProduct_comm _ _
  rw [hcomm, ← hschur]
  ring

end SchurAlgebra

/-! ### 2. Measure-Theoretic Markov Chain $M - v^{\mathsf{T}} X - X$ (Theorem 2) -/

section TheoremTwo

variable {n : ℕ}

/-- Scalar message random variable $M(\omega) = \omega(\mathrm{inl}\,0)$ on
`EuclideanSpace ℝ (Fin 1 ⊕ Fin n)`. -/
def msgRV (ω : EuclideanSpace ℝ (Fin 1 ⊕ Fin n)) : ℝ :=
  ω (Sum.inl 0)

/-- Neural population vector random variable $X(\omega) \in \mathbb{R}^n$ on
`EuclideanSpace ℝ (Fin 1 ⊕ Fin n)`. -/
noncomputable def dataRV (ω : EuclideanSpace ℝ (Fin 1 ⊕ Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ ω (Sum.inr i)

/-- Linear projection scalar random variable
$(v^{\mathsf{T}} X)(\omega) = \sum_{i=1}^n v_i X_i(\omega)$ on
`EuclideanSpace ℝ (Fin 1 ⊕ Fin n)`. -/
def projRV (v : Fin n → ℝ) (ω : EuclideanSpace ℝ (Fin 1 ⊕ Fin n)) : ℝ :=
  v ⬝ᵥ fun i ↦ ω (Sum.inr i)

@[simp]
lemma msgRV_apply (ω : EuclideanSpace ℝ (Fin 1 ⊕ Fin n)) : msgRV ω = ω (Sum.inl 0) := rfl

@[simp]
lemma dataRV_apply (ω : EuclideanSpace ℝ (Fin 1 ⊕ Fin n)) (i : Fin n) :
    dataRV ω i = ω (Sum.inr i) := rfl

@[simp]
lemma projRV_apply (v : Fin n → ℝ) (ω : EuclideanSpace ℝ (Fin 1 ⊕ Fin n)) :
    projRV v ω = v ⬝ᵥ fun i ↦ ω (Sum.inr i) := rfl

lemma measurable_msgRV : Measurable (msgRV (n := n)) :=
  (PiLp.continuous_apply 2 _ (Sum.inl 0)).measurable

lemma measurable_dataRV : Measurable (dataRV (n := n)) :=
  (PiLp.continuous_toLp 2 _).measurable.comp
    (Measurable.of_eval fun i ↦ (PiLp.continuous_apply 2 _ (Sum.inr i)).measurable)

lemma measurable_projRV (v : Fin n → ℝ) : Measurable (projRV v) := by
  unfold projRV dotProduct
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    measurable_const.mul (PiLp.continuous_apply 2 _ (Sum.inr i)).measurable

/-- Linear transformation matrix mapping `(M, X) ∈ ℝ^{1 + n}` to the residual triple
`(vᵀ X, M - a (vᵀ X), X - (vᵀ X) b) ∈ ℝ^{1 + (1 + n)}`. -/
def residualTransformMatrix (v : Fin n → ℝ) (a : ℝ) (b : Fin n → ℝ) :
    Matrix (Fin 1 ⊕ (Fin 1 ⊕ Fin n)) (Fin 1 ⊕ Fin n) ℝ :=
  Matrix.of fun r c ↦ match r, c with
    | Sum.inl _, Sum.inl _ => 0
    | Sum.inl _, Sum.inr j => v j
    | Sum.inr (Sum.inl _), Sum.inl _ => 1
    | Sum.inr (Sum.inl _), Sum.inr j => -a * v j
    | Sum.inr (Sum.inr _), Sum.inl _ => 0
    | Sum.inr (Sum.inr i), Sum.inr j => (if i = j then 1 else 0) - b i * v j

lemma residualTransformMatrix_toEuclideanLin (v : Fin n → ℝ) (a : ℝ) (b : Fin n → ℝ)
    (ω : EuclideanSpace ℝ (Fin 1 ⊕ Fin n)) :
    (residualTransformMatrix v a b).toEuclideanLin ω =
      WithLp.toLp 2 fun r : Fin 1 ⊕ (Fin 1 ⊕ Fin n) ↦ match r with
        | Sum.inl _ => projRV v ω
        | Sum.inr (Sum.inl _) => msgRV ω - a * projRV v ω
        | Sum.inr (Sum.inr i) => ω (Sum.inr i) - projRV v ω * b i := by
  ext r
  change ((residualTransformMatrix v a b) *ᵥ ω.ofLp) r = _
  rcases r with r0 | (r1 | i)
  · simp [residualTransformMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, projRV]
  · simp only [residualTransformMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Fintype.sum_sum_type, msgRV, projRV, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, one_mul, neg_mul]
    rw [Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  · simp only [residualTransformMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Fintype.sum_sum_type, projRV, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, zero_mul, zero_add]
    have hsplit : (∑ j : Fin n, ((if i = j then (1 : ℝ) else 0) - b i * v j) * ω (Sum.inr j)) =
        (∑ j : Fin n, (if i = j then (1 : ℝ) else 0) * ω (Sum.inr j)) -
          ∑ j : Fin n, b i * v j * ω (Sum.inr j) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsplit]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ by ring

lemma residual_cov_block_diagonal
    {Sigma : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℝ} (hSigma : Sigma.PosSemidef)
    (hUnit : IsUnit (dataCovBlock Sigma).det) {gamma : ℝ} (hgamma : gamma ≠ 0) :
    let SigmaX := dataCovBlock Sigma
    let SigmaXM := crossCovVec Sigma
    let v : Fin n → ℝ := gamma • (SigmaX⁻¹ *ᵥ SigmaXM)
    let c : ℝ := v ⬝ᵥ (SigmaX *ᵥ v)
    let a : ℝ := if c = 0 then 0 else (SigmaXM ⬝ᵥ v) / c
    let b : Fin n → ℝ := if c = 0 then 0 else c⁻¹ • (SigmaX *ᵥ v)
    let L := residualTransformMatrix v a b
    let S := L * Sigma * Lᵀ
    ∀ p q : Fin 1 ⊕ (Fin 1 ⊕ Fin n),
      (match p, q with
        | Sum.inl _, Sum.inl _ => True
        | Sum.inr (Sum.inl _), Sum.inr (Sum.inl _) => True
        | Sum.inr (Sum.inr _), Sum.inr (Sum.inr _) => True
        | _, _ => False) ∨ S p q = 0 := by
  dsimp only
  have hSymm_full : ∀ x y, Sigma x y = Sigma y x := fun x y ↦ by
    simpa using (hSigma.isHermitian.apply x y).symm
  have hSymmX : (dataCovBlock Sigma).IsSymm := by
    ext i j
    simpa [dataCovBlock] using (hSymm_full (Sum.inr i) (Sum.inr j)).symm
  set SigmaX := dataCovBlock Sigma
  set SigmaXM := crossCovVec Sigma
  set v : Fin n → ℝ := gamma • (SigmaX⁻¹ *ᵥ SigmaXM)
  set c : ℝ := v ⬝ᵥ (SigmaX *ᵥ v)
  set a : ℝ := if c = 0 then 0 else (SigmaXM ⬝ᵥ v) / c
  set b : Fin n → ℝ := if c = 0 then 0 else c⁻¹ • (SigmaX *ᵥ v)
  have hXM_row : ∀ j : Fin n, Sigma (Sum.inl 0) (Sum.inr j) = SigmaXM j := fun j ↦
    hSymm_full (Sum.inl 0) (Sum.inr j)
  have hS_symm : ∀ p q,
      (residualTransformMatrix v a b * Sigma * (residualTransformMatrix v a b)ᵀ) p q =
        (residualTransformMatrix v a b * Sigma * (residualTransformMatrix v a b)ᵀ) q p := by
    intro p q
    have hHerm : (residualTransformMatrix v a b * Sigma *
        (residualTransformMatrix v a b)ᵀ).IsHermitian := by
      have h1 : (residualTransformMatrix v a b * Sigma *
          (residualTransformMatrix v a b)ᴴ).IsHermitian :=
        (hSigma.mul_mul_conjTranspose_same _).isHermitian
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using h1
    simpa using (hHerm.apply p q).symm
  have h_12 : (residualTransformMatrix v a b * Sigma * (residualTransformMatrix v a b)ᵀ)
      (Sum.inl 0) (Sum.inr (Sum.inl 0)) = SigmaXM ⬝ᵥ v - a * c := by
    simp only [residualTransformMatrix, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      zero_mul, zero_add, mul_one]
    have h1 : (∑ x : Fin n, v x * (Sigma (Sum.inr x) (Sum.inl 0) +
        ∑ j : Fin n, Sigma (Sum.inr x) (Sum.inr j) * (-a * v j))) =
        (∑ x : Fin n, v x * SigmaXM x) - a * c := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      rw [sub_eq_add_neg]
      congr 1
      have h2 : (∑ x : Fin n, v x * ∑ j : Fin n, Sigma (Sum.inr x) (Sum.inr j) * (-a * v j)) =
          -(a * (v ⬝ᵥ (SigmaX *ᵥ v))) := by
        simp only [SigmaX, dataCovBlock, Matrix.submatrix_apply, Matrix.mulVec, dotProduct,
          Finset.mul_sum]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      exact h2
    have hswap12 : (∑ x : Fin n, (v x * Sigma (Sum.inr x) (Sum.inl 0) +
        (∑ x₁ : Fin n, v x₁ * Sigma (Sum.inr x₁) (Sum.inr x)) * (-a * v x))) =
        ∑ x : Fin n, v x * (Sigma (Sum.inr x) (Sum.inl 0) +
          ∑ j : Fin n, Sigma (Sum.inr x) (Sum.inr j) * (-a * v j)) := by
      simp_rw [Finset.sum_add_distrib, mul_add]
      have hmul : ∀ x : Fin n,
          (∑ x₁ : Fin n, v x₁ * Sigma (Sum.inr x₁) (Sum.inr x)) * (-a * v x) =
            ∑ x₁ : Fin n, v x₁ * Sigma (Sum.inr x₁) (Sum.inr x) * (-a * v x) :=
        fun x ↦ Finset.sum_mul _ _ _
      simp_rw [hmul]
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [← Finset.sum_add_distrib, hswap12, h1]
    simp only [dotProduct]
    congr 1
    exact Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
  have h_13 : ∀ j : Fin n,
      (residualTransformMatrix v a b * Sigma * (residualTransformMatrix v a b)ᵀ)
        (Sum.inl 0) (Sum.inr (Sum.inr j)) = (SigmaX *ᵥ v) j - c * b j := by
    intro j
    simp only [residualTransformMatrix, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      zero_mul, zero_add, mul_zero]
    have h1 : (∑ x : Fin n, v x * ∑ k : Fin n,
        Sigma (Sum.inr x) (Sum.inr k) * ((if j = k then 1 else 0) - b j * v k)) =
        (SigmaX *ᵥ v) j - c * b j := by
      have hterm : ∀ x : Fin n, (∑ k : Fin n,
          Sigma (Sum.inr x) (Sum.inr k) * ((if j = k then 1 else 0) - b j * v k)) =
          SigmaX x j - b j * (SigmaX *ᵥ v) x := fun x ↦ by
        simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        simp only [SigmaX, dataCovBlock, Matrix.submatrix_apply, Matrix.mulVec, dotProduct,
          Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      simp_rw [hterm]
      simp only [mul_sub, Finset.sum_sub_distrib]
      congr 1
      · simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun x _ ↦ by rw [hSymmX.apply x j, mul_comm]
      · simp only [c, dotProduct, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ ↦ by ring
    have hswap : (∑ x : Fin n, (∑ x₁ : Fin n, v x₁ * Sigma (Sum.inr x₁) (Sum.inr x)) *
        ((if j = x then 1 else 0) - b j * v x)) =
        ∑ x₁ : Fin n, v x₁ * ∑ x : Fin n,
          Sigma (Sum.inr x₁) (Sum.inr x) * ((if j = x then 1 else 0) - b j * v x) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n)))
        (t := (Finset.univ : Finset (Fin n)))]
      refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hswap]
    exact h1
  have h_23 : ∀ j : Fin n,
      (residualTransformMatrix v a b * Sigma * (residualTransformMatrix v a b)ᵀ)
        (Sum.inr (Sum.inl 0)) (Sum.inr (Sum.inr j)) =
        SigmaXM j - a * (SigmaX *ᵥ v) j - (SigmaXM ⬝ᵥ v) * b j + a * c * b j := by
    intro j
    simp only [residualTransformMatrix, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      one_mul, mul_zero, zero_add]
    have hcol : ∀ r : Fin 1 ⊕ Fin n, (∑ k : Fin n,
        Sigma r (Sum.inr k) * ((if j = k then 1 else 0) - b j * v k)) =
        Sigma r (Sum.inr j) - b j * ∑ k : Fin n, Sigma r (Sum.inr k) * v k := fun r ↦ by
      simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    simp_rw [add_mul, Finset.sum_add_distrib]
    rw [hcol (Sum.inl 0)]
    have h0 : Sigma (Sum.inl 0) (Sum.inr j) = SigmaXM j := hXM_row j
    have h0v : (∑ k : Fin n, Sigma (Sum.inl 0) (Sum.inr k) * v k) = SigmaXM ⬝ᵥ v := by
      simp only [dotProduct]
      refine Finset.sum_congr rfl fun k _ ↦ by rw [hXM_row k]
    have hsum_x : (∑ x : Fin n, (∑ x₁ : Fin n, -a * v x₁ * Sigma (Sum.inr x₁) (Sum.inr x)) *
        ((if j = x then 1 else 0) - b j * v x)) =
        -a * (SigmaX *ᵥ v) j + a * c * b j := by
      have hswap2 : (∑ x : Fin n, (∑ x₁ : Fin n, -a * v x₁ * Sigma (Sum.inr x₁) (Sum.inr x)) *
          ((if j = x then 1 else 0) - b j * v x)) =
          ∑ x₁ : Fin n, (-a * v x₁) * (Sigma (Sum.inr x₁) (Sum.inr j) -
            b j * ∑ k : Fin n, Sigma (Sum.inr x₁) (Sum.inr k) * v k) := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n)))
          (t := (Finset.univ : Finset (Fin n)))]
        refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
        rw [← hcol (Sum.inr x₁), Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ by ring
      rw [hswap2]
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      rw [sub_eq_add_neg]
      congr 1
      · simp only [SigmaX, dataCovBlock, Matrix.submatrix_apply, Matrix.mulVec, dotProduct,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ by rw [hSymm_full (Sum.inr x) (Sum.inr j)]; ring
      · simp only [c, SigmaX, dataCovBlock, Matrix.submatrix_apply, Matrix.mulVec, dotProduct,
          Finset.mul_sum, Finset.sum_mul]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [h0, h0v, hsum_x]
    ring
  have hSigmaX_pd_of_c : c = 0 → SigmaX.PosDef := fun _ ↦
    (hSigma.submatrix Sum.inr).posDef_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det (A := SigmaX)).mpr hUnit)
  have h_12_zero : SigmaXM ⬝ᵥ v - a * c = 0 := by
    by_cases hc : c = 0
    · have hv0 : v = 0 := by
        by_contra hv_ne
        exact ((Matrix.posDef_iff_dotProduct_mulVec.mp (hSigmaX_pd_of_c hc)).2 hv_ne).ne' hc
      simp [hv0, hc]
    · simp [a, hc, div_mul_cancel₀ _ hc]
  have h_13_zero : ∀ j : Fin n, (SigmaX *ᵥ v) j - c * b j = 0 := by
    intro j
    by_cases hc : c = 0
    · have hv0 : v = 0 := by
        by_contra hv_ne
        exact ((Matrix.posDef_iff_dotProduct_mulVec.mp (hSigmaX_pd_of_c hc)).2 hv_ne).ne' hc
      simp [hv0, hc]
    · simp [b, hc, Pi.smul_apply, smul_eq_mul]
  have h_23_zero : ∀ j : Fin n,
      SigmaXM j - a * (SigmaX *ᵥ v) j - (SigmaXM ⬝ᵥ v) * b j + a * c * b j = 0 := by
    intro j
    by_cases hc : c = 0
    · have hv0 : v = 0 := by
        by_contra hv_ne
        exact ((Matrix.posDef_iff_dotProduct_mulVec.mp (hSigmaX_pd_of_c hc)).2 hv_ne).ne' hc
      have hXM0 : SigmaXM = 0 := by
        have hw0 : SigmaX⁻¹ *ᵥ SigmaXM = 0 := (smul_eq_zero.mp hv0).resolve_left hgamma
        have h1 : SigmaX *ᵥ (SigmaX⁻¹ *ᵥ SigmaXM) = 0 := by rw [hw0, Matrix.mulVec_zero]
        rwa [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hUnit, Matrix.one_mulVec] at h1
      simp [hXM0, hv0, hc]
    · have ha : a = (SigmaXM ⬝ᵥ v) / c := by simp only [a, hc, ↓reduceIte]
      have hb : b j = c⁻¹ * (SigmaX *ᵥ v) j := by simp [b, hc, Pi.smul_apply, smul_eq_mul]
      rw [ha, hb]
      have hschur := schur_cross_cov_eq_zero hUnit SigmaXM gamma hc j
      dsimp only at hschur
      calc SigmaXM j - (SigmaXM ⬝ᵥ v) / c * (SigmaX *ᵥ v) j -
              (SigmaXM ⬝ᵥ v) * (c⁻¹ * (SigmaX *ᵥ v) j) +
              (SigmaXM ⬝ᵥ v) / c * c * (c⁻¹ * (SigmaX *ᵥ v) j)
          = SigmaXM j - ((SigmaXM ⬝ᵥ v) * (SigmaX *ᵥ v) j) / c := by
              field_simp [hc]
              ring
        _ = 0 := hschur
  intro p q
  rcases p with p1 | (p2 | i) <;> rcases q with q1 | (q2 | j)
  · left; trivial
  · right; rw [Fin.eq_zero p1, Fin.eq_zero q2, h_12, h_12_zero]
  · right; rw [Fin.eq_zero p1, h_13, h_13_zero]
  · right
    rw [Fin.eq_zero p2, Fin.eq_zero q1, hS_symm (Sum.inr (Sum.inl 0)) (Sum.inl 0), h_12, h_12_zero]
  · left; trivial
  · right; rw [Fin.eq_zero p2, h_23, h_23_zero]
  · right
    rw [Fin.eq_zero q1, hS_symm (Sum.inr (Sum.inr i)) (Sum.inl 0), h_13, h_13_zero]
  · right
    rw [Fin.eq_zero q2, hS_symm (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inl 0)), h_23, h_23_zero]
  · left; trivial

/-- Helper: if `(Y, U, W)` has a product law `μY.prod (μU.prod μW)` under probability measure `P`,
and `M = a * Y + U` and `X = Y • b + W`, then `M` and `X` are conditionally independent given `Y`.
-/
lemma condIndepFun_affine_of_prod_law {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y U : Ω → ℝ} {W : Ω → EuclideanSpace ℝ (Fin n)}
    (hY : Measurable Y) (hU : Measurable U) (hW : Measurable W)
    (hprod : P.map (fun ω ↦ (Y ω, (U ω, W ω))) =
      (P.map Y).prod ((P.map U).prod (P.map W)))
    (a : ℝ) (b : EuclideanSpace ℝ (Fin n)) :
    MForwards P (fun ω ↦ a * Y ω + U ω) Y (fun ω ↦ Y ω • b + W ω) hY := by
  have hM : Measurable (fun ω ↦ a * Y ω + U ω) := (measurable_const.mul hY).add hU
  have hX : Measurable (fun ω ↦ Y ω • b + W ω) := (hY.smul_const b).add hW
  rw [mForwards_def, condIndepFun_iff_condExp_inter_preimage_eq_mul hM hX]
  intro s t hs ht
  let μY : Measure ℝ := P.map Y
  let μU : Measure ℝ := P.map U
  let μW : Measure (EuclideanSpace ℝ (Fin n)) := P.map W
  have : IsProbabilityMeasure μY := by dsimp only [μY]; infer_instance
  have : IsProbabilityMeasure μU := by dsimp only [μU]; infer_instance
  have : IsProbabilityMeasure μW := by dsimp only [μW]; infer_instance
  have hprob_le : ∀ {α : Type} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]
      (A : Set α), ν.real A ≤ 1 := fun ν _ A ↦ by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one (μ := ν) (s := A))
  let fM (y : ℝ) : ℝ := μU.real {u | a * y + u ∈ s}
  let fX (y : ℝ) : ℝ := μW.real {w | y • b + w ∈ t}
  have hfM_meas : Measurable fM := by
    have hset : MeasurableSet {p : ℝ × ℝ | a * p.1 + p.2 ∈ s} :=
      ((measurable_const.mul measurable_fst).add measurable_snd) hs
    exact (measurable_measure_prodMk_left hset).ennreal_toReal
  have hfX_meas : Measurable fX := by
    have hset : MeasurableSet {p : ℝ × EuclideanSpace ℝ (Fin n) | p.1 • b + p.2 ∈ t} :=
      ((measurable_fst.smul_const b).add measurable_snd) ht
    exact (measurable_measure_prodMk_left hset).ennreal_toReal
  have hY_comap : Measurable[MeasurableSpace.comap Y inferInstance] Y :=
    Measurable.of_comap_le le_rfl
  have hceM : P[((fun ω ↦ a * Y ω + U ω) ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) |
      MeasurableSpace.comap Y inferInstance] =ᵐ[P] fun ω ↦ fM (Y ω) := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq hY.comap_le
      ((integrableOn_const (hs := measure_ne_top P _)).integrable_indicator (hM hs))
      (fun A _ _ ↦ (Integrable.mono' (integrable_const (1 : ℝ))
        (hfM_meas.comp hY).aestronglyMeasurable (ae_of_all P fun ω ↦ by
          simp only [Function.comp_apply, fM]
          rw [Real.norm_of_nonneg measureReal_nonneg]; exact hprob_le μU _)).integrableOn)
      (fun A hA _ ↦ ?_) (hfM_meas.comp hY_comap).aestronglyMeasurable).symm
    rcases hA with ⟨B, hB, rfl⟩
    rw [setIntegral_indicator (hM hs), setIntegral_const, smul_eq_mul, mul_one]
    have h1 : P.real (Y ⁻¹' B ∩ (fun ω ↦ a * Y ω + U ω) ⁻¹' s) =
        (P.map (fun ω ↦ (Y ω, (U ω, W ω)))).real
          {q : ℝ × ℝ × EuclideanSpace ℝ (Fin n) | q.1 ∈ B ∧ a * q.1 + q.2.1 ∈ s} := by
      have hmeas : MeasurableSet
          {q : ℝ × ℝ × EuclideanSpace ℝ (Fin n) | q.1 ∈ B ∧ a * q.1 + q.2.1 ∈ s} :=
        (measurable_fst hB).inter
          (((measurable_const.mul measurable_fst).add (measurable_fst.comp measurable_snd)) hs)
      rw [measureReal_def, measureReal_def,
        Measure.map_apply (hY.prodMk (hU.prodMk hW)) hmeas]
      rfl
    have h2 : ∫ ω in Y ⁻¹' B, fM (Y ω) ∂P = ∫ y in B, fM y ∂μY :=
      (setIntegral_map hB hfM_meas.aestronglyMeasurable hY.aemeasurable).symm
    change ∫ ω in Y ⁻¹' B, fM (Y ω) ∂P = _
    rw [h1, h2, hprod, measureReal_def, Measure.prod_apply (μ := μY) (ν := μU.prod μW)
      (s := {q : ℝ × ℝ × EuclideanSpace ℝ (Fin n) | q.1 ∈ B ∧ a * q.1 + q.2.1 ∈ s})
      ((measurable_fst hB).inter
        (((measurable_const.mul measurable_fst).add (measurable_fst.comp measurable_snd)) hs))]
    have hlint : ∫⁻ y : ℝ, (μU.prod μW)
        (Prod.mk y ⁻¹' {q : ℝ × ℝ × EuclideanSpace ℝ (Fin n) | q.1 ∈ B ∧ a * q.1 + q.2.1 ∈ s})
        ∂μY = ∫⁻ y in B, ENNReal.ofReal (fM y) ∂μY := by
      rw [← lintegral_indicator hB]
      refine lintegral_congr fun y ↦ ?_
      by_cases hy : y ∈ B
      · simp only [Set.indicator_of_mem hy, fM, measureReal_def,
          ENNReal.ofReal_toReal (measure_ne_top _ _)]
        have hslice : (Prod.mk y ⁻¹'
            {q : ℝ × ℝ × EuclideanSpace ℝ (Fin n) | q.1 ∈ B ∧ a * q.1 + q.2.1 ∈ s}) =
            {u | a * y + u ∈ s} ×ˢ Set.univ := by
          ext ⟨u, w⟩
          simp [hy]
        rw [hslice, Measure.prod_prod, measure_univ, mul_one]
      · simp only [Set.indicator_of_notMem hy]
        have hslice : (Prod.mk y ⁻¹'
            {q : ℝ × ℝ × EuclideanSpace ℝ (Fin n) | q.1 ∈ B ∧ a * q.1 + q.2.1 ∈ s}) = ∅ := by
          ext ⟨u, w⟩
          simp [hy]
        rw [hslice, measure_empty]
    have h_eqM : ENNReal.ofReal (∫ (y : ℝ) in B, fM y ∂μY) =
        ∫⁻ (y : ℝ) in B, ENNReal.ofReal (fM y) ∂μY := by
      rw [← lintegral_indicator hB, ← integral_indicator hB]
      have h_ind : (fun x ↦ ENNReal.ofReal (B.indicator fM x)) =
          B.indicator (fun y ↦ ENNReal.ofReal (fM y)) :=
        funext fun x ↦ by by_cases hx : x ∈ B <;> simp [hx]
      rw [← h_ind]
      exact ofReal_integral_eq_lintegral_ofReal (μ := μY)
        (IntegrableOn.integrable_indicator
          (Integrable.mono' (integrable_const (1 : ℝ)) hfM_meas.aestronglyMeasurable
            (ae_of_all (μY.restrict B) fun y ↦ by
              simp only [fM]
              rw [Real.norm_of_nonneg measureReal_nonneg]
              exact hprob_le μU _)) hB)
        (ae_of_all μY fun y ↦ Set.indicator_nonneg (fun _ _ ↦ measureReal_nonneg) y)
    rw [hlint, ← h_eqM, ENNReal.toReal_ofReal (setIntegral_nonneg hB fun _ _ ↦ measureReal_nonneg)]
  have hceX : P[((fun ω ↦ Y ω • b + W ω) ⁻¹' t).indicator (fun _ ↦ (1 : ℝ)) |
      MeasurableSpace.comap Y inferInstance] =ᵐ[P] fun ω ↦ fX (Y ω) := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq hY.comap_le
      ((integrableOn_const (hs := measure_ne_top P _)).integrable_indicator (hX ht))
      (fun A _ _ ↦ (Integrable.mono' (integrable_const (1 : ℝ))
        (hfX_meas.comp hY).aestronglyMeasurable (ae_of_all P fun ω ↦ by
          simp only [Function.comp_apply, fX]
          rw [Real.norm_of_nonneg measureReal_nonneg]; exact hprob_le μW _)).integrableOn)
      (fun A hA _ ↦ ?_) (hfX_meas.comp hY_comap).aestronglyMeasurable).symm
    rcases hA with ⟨B, hB, rfl⟩
    rw [setIntegral_indicator (hX ht), setIntegral_const, smul_eq_mul, mul_one]
    have h1 : P.real (Y ⁻¹' B ∩ (fun ω ↦ Y ω • b + W ω) ⁻¹' t) =
        (P.map (fun ω ↦ (Y ω, (U ω, W ω)))).real
          {q : ℝ × ℝ × EuclideanSpace ℝ (Fin n) | q.1 ∈ B ∧ q.1 • b + q.2.2 ∈ t} := by
      have hmeas : MeasurableSet
          {q : ℝ × ℝ × EuclideanSpace ℝ (Fin n) | q.1 ∈ B ∧ q.1 • b + q.2.2 ∈ t} :=
        (measurable_fst hB).inter
          (((measurable_fst.smul_const b).add (measurable_snd.comp measurable_snd)) ht)
      rw [measureReal_def, measureReal_def,
        Measure.map_apply (hY.prodMk (hU.prodMk hW)) hmeas]
      rfl
    have h2 : ∫ ω in Y ⁻¹' B, fX (Y ω) ∂P = ∫ y in B, fX y ∂μY :=
      (setIntegral_map hB hfX_meas.aestronglyMeasurable hY.aemeasurable).symm
    change ∫ ω in Y ⁻¹' B, fX (Y ω) ∂P = _
    rw [h1, h2, hprod, measureReal_def, Measure.prod_apply (μ := μY) (ν := μU.prod μW)
      (s := {q : ℝ × ℝ × EuclideanSpace ℝ (Fin n) | q.1 ∈ B ∧ q.1 • b + q.2.2 ∈ t})
      ((measurable_fst hB).inter
        (((measurable_fst.smul_const b).add (measurable_snd.comp measurable_snd)) ht))]
    have hlint : ∫⁻ y : ℝ, (μU.prod μW)
        (Prod.mk y ⁻¹' {q : ℝ × ℝ × EuclideanSpace ℝ (Fin n) | q.1 ∈ B ∧ q.1 • b + q.2.2 ∈ t})
        ∂μY = ∫⁻ y in B, ENNReal.ofReal (fX y) ∂μY := by
      rw [← lintegral_indicator hB]
      refine lintegral_congr fun y ↦ ?_
      by_cases hy : y ∈ B
      · simp only [Set.indicator_of_mem hy, fX, measureReal_def,
          ENNReal.ofReal_toReal (measure_ne_top _ _)]
        have hslice : (Prod.mk y ⁻¹'
            {q : ℝ × ℝ × EuclideanSpace ℝ (Fin n) | q.1 ∈ B ∧ q.1 • b + q.2.2 ∈ t}) =
            Set.univ ×ˢ {w | y • b + w ∈ t} := by
          ext ⟨u, w⟩
          simp [hy]
        rw [hslice, Measure.prod_prod, measure_univ, one_mul]
      · simp only [Set.indicator_of_notMem hy]
        have hslice : (Prod.mk y ⁻¹'
            {q : ℝ × ℝ × EuclideanSpace ℝ (Fin n) | q.1 ∈ B ∧ q.1 • b + q.2.2 ∈ t}) = ∅ := by
          ext ⟨u, w⟩
          simp [hy]
        rw [hslice, measure_empty]
    have h_eqX : ENNReal.ofReal (∫ (y : ℝ) in B, fX y ∂μY) =
        ∫⁻ (y : ℝ) in B, ENNReal.ofReal (fX y) ∂μY := by
      rw [← lintegral_indicator hB, ← integral_indicator hB]
      have h_ind : (fun x ↦ ENNReal.ofReal (B.indicator fX x)) =
          B.indicator (fun y ↦ ENNReal.ofReal (fX y)) :=
        funext fun x ↦ by by_cases hx : x ∈ B <;> simp [hx]
      rw [← h_ind]
      exact ofReal_integral_eq_lintegral_ofReal (μ := μY)
        (IntegrableOn.integrable_indicator
          (Integrable.mono' (integrable_const (1 : ℝ)) hfX_meas.aestronglyMeasurable
            (ae_of_all (μY.restrict B) fun y ↦ by
              simp only [fX]
              rw [Real.norm_of_nonneg measureReal_nonneg]
              exact hprob_le μW _)) hB)
        (ae_of_all μY fun y ↦ Set.indicator_nonneg (fun _ _ ↦ measureReal_nonneg) y)
    rw [hlint, ← h_eqX, ENNReal.toReal_ofReal (setIntegral_nonneg hB fun _ _ ↦ measureReal_nonneg)]
  have hceMX : P[((fun ω ↦ a * Y ω + U ω) ⁻¹' s ∩ (fun ω ↦ Y ω • b + W ω) ⁻¹' t).indicator
      (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap Y inferInstance] =ᵐ[P]
      fun ω ↦ fM (Y ω) * fX (Y ω) := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq hY.comap_le
      ((integrableOn_const (hs := measure_ne_top P _)).integrable_indicator
        ((hM hs).inter (hX ht)))
      (fun A _ _ ↦ (Integrable.mono' (integrable_const (1 : ℝ))
        ((hfM_meas.mul hfX_meas).comp hY).aestronglyMeasurable (ae_of_all P fun ω ↦ by
          simp only [Function.comp_apply, Pi.mul_apply, fM, fX]
          rw [Real.norm_of_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg)]
          exact (mul_le_mul_of_nonneg_left (hprob_le μW _) measureReal_nonneg).trans
            ((mul_one _).trans_le (hprob_le μU _)))).integrableOn)
      (fun A hA _ ↦ ?_) ((hfM_meas.mul hfX_meas).comp hY_comap).aestronglyMeasurable).symm
    rcases hA with ⟨B, hB, rfl⟩
    rw [setIntegral_indicator ((hM hs).inter (hX ht)), setIntegral_const, smul_eq_mul, mul_one]
    have hmeas123 : MeasurableSet
        {q : ℝ × ℝ × EuclideanSpace ℝ (Fin n) |
          q.1 ∈ B ∧ a * q.1 + q.2.1 ∈ s ∧ q.1 • b + q.2.2 ∈ t} :=
      (measurable_fst hB).inter
        ((((measurable_const.mul measurable_fst).add (measurable_fst.comp measurable_snd)) hs).inter
          (((measurable_fst.smul_const b).add (measurable_snd.comp measurable_snd)) ht))
    have h1 : P.real (Y ⁻¹' B ∩ ((fun ω ↦ a * Y ω + U ω) ⁻¹' s ∩ (fun ω ↦ Y ω • b + W ω) ⁻¹' t)) =
        (P.map (fun ω ↦ (Y ω, (U ω, W ω)))).real
          {q : ℝ × ℝ × EuclideanSpace ℝ (Fin n) |
            q.1 ∈ B ∧ a * q.1 + q.2.1 ∈ s ∧ q.1 • b + q.2.2 ∈ t} := by
      rw [measureReal_def, measureReal_def,
        Measure.map_apply (hY.prodMk (hU.prodMk hW)) hmeas123]
      rfl
    have h2 : ∫ ω in Y ⁻¹' B, fM (Y ω) * fX (Y ω) ∂P = ∫ y in B, fM y * fX y ∂μY := by
      simpa only [Pi.mul_apply] using
        (setIntegral_map hB (hfM_meas.mul hfX_meas).aestronglyMeasurable hY.aemeasurable).symm
    change ∫ ω in Y ⁻¹' B, fM (Y ω) * fX (Y ω) ∂P = _
    rw [h1, h2, hprod, measureReal_def,
      Measure.prod_apply (μ := μY) (ν := μU.prod μW) hmeas123]
    have hlint : ∫⁻ y : ℝ, (μU.prod μW)
        (Prod.mk y ⁻¹' {q : ℝ × ℝ × EuclideanSpace ℝ (Fin n) |
          q.1 ∈ B ∧ a * q.1 + q.2.1 ∈ s ∧ q.1 • b + q.2.2 ∈ t})
        ∂μY = ∫⁻ y in B, ENNReal.ofReal (fM y * fX y) ∂μY := by
      rw [← lintegral_indicator hB]
      refine lintegral_congr fun y ↦ ?_
      by_cases hy : y ∈ B
      · simp only [Set.indicator_of_mem hy, fM, fX]
        rw [ENNReal.ofReal_mul measureReal_nonneg, measureReal_def, measureReal_def,
          ENNReal.ofReal_toReal (measure_ne_top _ _),
          ENNReal.ofReal_toReal (measure_ne_top _ _)]
        have hslice : (Prod.mk y ⁻¹'
            {q : ℝ × ℝ × EuclideanSpace ℝ (Fin n) |
              q.1 ∈ B ∧ a * q.1 + q.2.1 ∈ s ∧ q.1 • b + q.2.2 ∈ t}) =
            {u | a * y + u ∈ s} ×ˢ {w | y • b + w ∈ t} := by
          ext ⟨u, w⟩
          simp [hy]
        rw [hslice, Measure.prod_prod]
      · simp only [Set.indicator_of_notMem hy]
        have hslice : (Prod.mk y ⁻¹'
            {q : ℝ × ℝ × EuclideanSpace ℝ (Fin n) |
              q.1 ∈ B ∧ a * q.1 + q.2.1 ∈ s ∧ q.1 • b + q.2.2 ∈ t}) = ∅ := by
          ext ⟨u, w⟩
          simp [hy]
        rw [hslice, measure_empty]
    have hofReal : ∫ (y : ℝ) in B, fM y * fX y ∂μY =
        (∫⁻ (y : ℝ) in B, ENNReal.ofReal (fM y * fX y) ∂μY).toReal := by
      have h_eq : ENNReal.ofReal (∫ (y : ℝ) in B, fM y * fX y ∂μY) =
          ∫⁻ (y : ℝ) in B, ENNReal.ofReal (fM y * fX y) ∂μY := by
        rw [← lintegral_indicator hB, ← integral_indicator hB]
        have h_ind : (fun x ↦ ENNReal.ofReal (B.indicator (fM * fX) x)) =
            B.indicator (fun y ↦ ENNReal.ofReal (fM y * fX y)) :=
          funext fun x ↦ by by_cases hx : x ∈ B <;> simp [hx]
        have h_lhs_eq : (∫ x : ℝ, B.indicator (fun y ↦ fM y * fX y) x ∂μY) =
            ∫ x : ℝ, B.indicator (fM * fX) x ∂μY := rfl
        rw [h_lhs_eq, ← h_ind]
        exact ofReal_integral_eq_lintegral_ofReal (μ := μY)
          (IntegrableOn.integrable_indicator
            (Integrable.mono' (integrable_const (1 : ℝ))
              (hfM_meas.mul hfX_meas).aestronglyMeasurable
              (ae_of_all (μY.restrict B) fun y ↦ by
                simp only [Pi.mul_apply, fM, fX]
                rw [Real.norm_of_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg)]
                exact (mul_le_mul_of_nonneg_left (hprob_le μW _) measureReal_nonneg).trans
                  ((mul_one _).trans_le (hprob_le μU _)))) hB)
          (ae_of_all μY fun y ↦
            Set.indicator_nonneg (fun _ _ ↦ mul_nonneg measureReal_nonneg measureReal_nonneg) y)
      rw [← h_eq,
        ENNReal.toReal_ofReal (setIntegral_nonneg hB fun _ _ ↦
          mul_nonneg measureReal_nonneg measureReal_nonneg)]
    rw [hlint, hofReal]
  filter_upwards [hceM, hceX, hceMX] with ω hMω hXω hMXω
  rw [hMXω, hMω, hXω]


end TheoremTwo

end Papers.arxiv_2407_02450
