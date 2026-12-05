module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dingcheng Luo, Joshua Chen, Peng Chen, Omar
   Ghattas, "Gaussian mixture Taylor approximations of risk measures constrained by PDEs with
   Gaussian random field inputs", arXiv:2408.06615 (v1), https://arxiv.org/abs/2408.06615.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_06615.Defs

/-!
# Single-Direction Covariance Decompositions, Sherman–Morrison Inverses, and Trace Reduction

Algebraic, spectral, and trace-class properties of one-directional Gaussian mixture decompositions
along Karhunen–Loève and arbitrary alignment directions for D. Luo, J. Chen, P. Chen, and
O. Ghattas, *Gaussian mixture Taylor approximations of risk measures constrained by PDEs with
Gaussian random field inputs* (`arXiv:2408.06615v1`, Sections 4.2–4.3 and 5.1).

## Main declarations

* `Papers.«arxiv-2408.06615».inner_toEuclideanLin_inv_pos`,
  `Papers.«arxiv-2408.06615».pseudoEigenvalue_pos`,
  `Papers.«arxiv-2408.06615».pseudoEigenvalue_eq_inv_norm_sq`,
  `Papers.«arxiv-2408.06615».pseudoEigenvalue_eq_norm_zpow_neg_two`: strict positivity and
  inverse-square-root norm representation of the directional variance scale $\lambda_\psi$.
* `Papers.«arxiv-2408.06615».whiteNoiseDirection`,
  `Papers.«arxiv-2408.06615».norm_whiteNoiseDirection`,
  `Papers.«arxiv-2408.06615».toEuclideanLin_sqrt_whiteNoiseDirection`,
  `Papers.«arxiv-2408.06615».dirDecompMeanPhi_whiteNoiseDirection`,
  `Papers.«arxiv-2408.06615».dirDecompCovPhi_whiteNoiseDirection`,
  `Papers.«arxiv-2408.06615».dirDecompMixturePhi_whiteNoiseDirection`: normalized white-noise
  direction $\varphi = \mathcal{C}^{-1/2}\psi / \|\mathcal{C}^{-1/2}\psi\|$ and equivalence of the
  $(\varphi)$-parameterized and $(\psi)$-parameterized component means, covariances, and mixtures.
* `Papers.«arxiv-2408.06615».pseudoEigenvalue_of_eigenvector`,
  `Papers.«arxiv-2408.06615».dirDecompMeanPsi_of_eigenvector`,
  `Papers.«arxiv-2408.06615».dirDecompCovPsi_of_eigenvector`,
  `Papers.«arxiv-2408.06615».dirDecompCovPsi_of_eigenvector_eq_proj_form`: coincidence of the
  arbitrary-direction decomposition with the Karhunen–Loève mode decomposition when $\psi =
  \varphi_k$ is a unit eigenvector of $\mathcal{C}$.
* `Papers.«arxiv-2408.06615».det_dirDecompCovPhi`,
  `Papers.«arxiv-2408.06615».posSemidef_dirDecompCovPhi`,
  `Papers.«arxiv-2408.06615».posDef_dirDecompCovPhi`,
  `Papers.«arxiv-2408.06615».posDef_dirDecompCovPsi`,
  `Papers.«arxiv-2408.06615».inv_dirDecompCovPsi`,
  `Papers.«arxiv-2408.06615».inv_dirDecompCovPsi_of_eigenvector`: determinant identity
  $\det(\mathcal{C}_i) = \sigma_i^2 \det(\mathcal{C})$, positive semidefiniteness and positive
  definiteness of $\mathcal{C}_i$, and Sherman–Morrison inverse formulas.
* `Papers.«arxiv-2408.06615».trace_dirDecompCovPsi`,
  `Papers.«arxiv-2408.06615».trace_dirDecompCovPsi_le`,
  `Papers.«arxiv-2408.06615».norm_sq_div_inner_toEuclideanLin_inv_le`,
  `Papers.«arxiv-2408.06615».norm_sq_div_inner_toEuclideanLin_inv_eq_of_eigenvector`,
  `Papers.«arxiv-2408.06615».trace_dirDecompCovPsi_eigenvector_le`: matrix trace formula, variance
  reduction for $|\sigma_i| \le 1$, and inverse Rayleigh quotient optimality at the dominant
  eigenvector.
* `Papers.«arxiv-2408.06615».isSelfAdjoint_hilbertDirDecompCov`,
  `Papers.«arxiv-2408.06615».hilbertDirDecompCov_mem_traceClass`,
  `Papers.«arxiv-2408.06615».operatorTrace_hilbertDirDecompCov`,
  `Papers.«arxiv-2408.06615».operatorTrace_hilbertDirDecompCov_le`,
  `Papers.«arxiv-2408.06615».isPositive_hilbertDirDecompCov_of_eigenvector`,
  `Papers.«arxiv-2408.06615».isPositive_hilbertDirDecompCov_of_apply_eq`,
  `Papers.«arxiv-2408.06615».centeredCovarianceOperator_hilbertGaussian_hilbertDirDecomp`:
  infinite-dimensional Hilbert-space self-adjointness, trace-class membership, canonical trace
  reduction, positivity, and well-posedness of Gaussian mixture component measures.

## Source correspondence

* `taylorgm_main.tex` Sections 4.2–4.3 (lines 448–452: `\label{eq:kl_mix_mean}`,
  `\label{eq:kl_mix_cov}`; lines 476–511: `\label{eq:arb_mix_mean_phi}`,
  `\label{eq:arb_mix_cov_phi}`, `\label{eq:pseudo_eigenvalue}`, `\label{eq:arb_mix_mean_psi}`,
  `\label{eq:arb_mix_cov_psi}`) and Section 5.1 line 642 of `arXiv:2408.06615v1`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_06615

open Convexity MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace

/-! ### Matrix and Euclidean-space helper lemmas -/

section MatrixHelpers

variable {ι : Type*} [Fintype ι]

private lemma dotProduct_ofLp_self (x : EuclideanSpace ℝ ι) :
    x.ofLp ⬝ᵥ x.ofLp = ‖x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]

private lemma mul_vecMulVec (A : Matrix ι ι ℝ) (u v : ι → ℝ) :
    A * Matrix.vecMulVec u v = Matrix.vecMulVec (A *ᵥ u) v := by
  ext i j
  simp [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.sum_mul,
    mul_assoc]

variable [DecidableEq ι]

private lemma inner_toEuclideanLin_eq_dotProduct (A : Matrix ι ι ℝ)
    (x y : EuclideanSpace ℝ ι) :
    ⟪x, Matrix.toEuclideanLin A y⟫ = x.ofLp ⬝ᵥ A *ᵥ y.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  rfl

private lemma toEuclideanLin_one_apply (x : EuclideanSpace ℝ ι) :
    Matrix.toEuclideanLin (1 : Matrix ι ι ℝ) x = x := by
  simp [Matrix.toEuclideanLin]

private lemma sqrt_mul_sqrt_inv {C : Matrix ι ι ℝ} (hC : C.PosDef) :
    CFC.sqrt C * (CFC.sqrt C)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).1 (hC.isStrictlyPositive.isUnit_cfcSqrt C))

private lemma sqrt_inv_mul_sqrt_inv {C : Matrix ι ι ℝ} (hC : C.PosDef) :
    (CFC.sqrt C)⁻¹ * (CFC.sqrt C)⁻¹ = C⁻¹ := by
  have hsq : CFC.sqrt C * CFC.sqrt C = C := CFC.sqrt_mul_sqrt_self C hC.posSemidef.nonneg
  symm
  apply Matrix.inv_eq_right_inv
  calc
    C * ((CFC.sqrt C)⁻¹ * (CFC.sqrt C)⁻¹)
        = (CFC.sqrt C * CFC.sqrt C) * ((CFC.sqrt C)⁻¹ * (CFC.sqrt C)⁻¹) :=
          congrArg (· * ((CFC.sqrt C)⁻¹ * (CFC.sqrt C)⁻¹)) hsq.symm
    _ = CFC.sqrt C * (CFC.sqrt C * (CFC.sqrt C)⁻¹) * (CFC.sqrt C)⁻¹ := by
          simp only [Matrix.mul_assoc]
    _ = 1 := by rw [sqrt_mul_sqrt_inv hC, Matrix.mul_one, sqrt_mul_sqrt_inv hC]

private lemma conjTranspose_sqrt_inv (C : Matrix ι ι ℝ) :
    ((CFC.sqrt C)⁻¹)ᴴ = (CFC.sqrt C)⁻¹ := by
  rw [Matrix.conjTranspose_nonsing_inv,
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg C)).isHermitian.eq]

private lemma toEuclideanLin_mul_apply (A B : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    Matrix.toEuclideanLin (A * B) x = Matrix.toEuclideanLin A (Matrix.toEuclideanLin B x) := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]

private lemma eigenvalue_pos_of_posDef {C : Matrix ι ι ℝ} (hC : C.PosDef)
    {φ : EuclideanSpace ℝ ι} (hφ : ‖φ‖ = 1) {lam : ℝ}
    (heig : Matrix.toEuclideanLin C φ = lam • φ) : 0 < lam := by
  have hne : φ.ofLp ≠ 0 := fun h0 ↦ by
    have : φ = 0 := WithLp.ofLp_injective 2 h0
    simp [this] at hφ
  have hpos := hC.dotProduct_mulVec_pos hne
  rw [star_trivial, ← inner_toEuclideanLin_eq_dotProduct, heig, inner_smul_right,
    real_inner_self_eq_norm_sq, hφ, one_pow, mul_one] at hpos
  exact hpos

private lemma toEuclideanLin_inv_of_eigenvector {C : Matrix ι ι ℝ} (hC : C.PosDef)
    {φ : EuclideanSpace ℝ ι} {lam : ℝ} (hlam : lam ≠ 0)
    (heig : Matrix.toEuclideanLin C φ = lam • φ) :
    Matrix.toEuclideanLin C⁻¹ φ = lam⁻¹ • φ := by
  have hdet : IsUnit C.det := isUnit_iff_ne_zero.mpr hC.det_pos.ne'
  calc
    Matrix.toEuclideanLin C⁻¹ φ
        = Matrix.toEuclideanLin C⁻¹ (lam⁻¹ • (lam • φ)) := by rw [inv_smul_smul₀ hlam]
    _ = lam⁻¹ • Matrix.toEuclideanLin (C⁻¹ * C) φ := by
          rw [← heig, map_smul, toEuclideanLin_mul_apply]
    _ = lam⁻¹ • φ := by rw [Matrix.nonsing_inv_mul _ hdet, toEuclideanLin_one_apply]

end MatrixHelpers

/-! ### Section 4.3: Positivity of `pseudoEigenvalue` and $(\varphi)$–$(\psi)$ equivalence -/

section DirectionAlgebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For a positive-definite matrix $\mathcal{C}$ and nonzero direction $\psi \neq 0$, the inverse
quadratic form $\langle \psi, \mathcal{C}^{-1}\psi \rangle$ is strictly positive. -/
theorem inner_toEuclideanLin_inv_pos {C : Matrix ι ι ℝ} (hC : C.PosDef)
    {ψ : EuclideanSpace ℝ ι} (hψ : ψ ≠ 0) :
    0 < ⟪ψ, Matrix.toEuclideanLin C⁻¹ ψ⟫ := by
  rw [inner_toEuclideanLin_eq_dotProduct]
  simpa using hC.inv.dotProduct_mulVec_pos (fun h0 ↦ hψ (WithLp.ofLp_injective 2 h0))

/-- For a positive-definite covariance matrix $\mathcal{C}$ and nonzero direction $\psi \neq 0$,
the directional variance scale $\lambda_\psi = \langle \psi, \mathcal{C}^{-1}\psi \rangle^{-1}$ is
strictly positive. -/
theorem pseudoEigenvalue_pos {C : Matrix ι ι ℝ} (hC : C.PosDef)
    {ψ : EuclideanSpace ℝ ι} (hψ : ψ ≠ 0) :
    0 < pseudoEigenvalue C ψ := by
  rw [pseudoEigenvalue_apply]
  exact inv_pos.mpr (inner_toEuclideanLin_inv_pos hC hψ)

/-- For a positive-definite matrix $\mathcal{C}$, the quadratic form $\langle \psi,
\mathcal{C}^{-1}\psi \rangle$ equals $\|\mathcal{C}^{-1/2}\psi\|^2$. -/
theorem inner_toEuclideanLin_inv_eq_norm_sq {C : Matrix ι ι ℝ} (hC : C.PosDef)
    (ψ : EuclideanSpace ℝ ι) :
    ⟪ψ, Matrix.toEuclideanLin C⁻¹ ψ⟫ = ‖Matrix.toEuclideanLin (CFC.sqrt C)⁻¹ ψ‖ ^ 2 := by
  have h := Matrix.inner_toEuclideanLin_toEuclideanLin (CFC.sqrt C)⁻¹ (1 : Matrix ι ι ℝ) ψ
  rw [toEuclideanLin_one_apply, Matrix.mul_one, conjTranspose_sqrt_inv,
    sqrt_inv_mul_sqrt_inv hC] at h
  rw [← real_inner_self_eq_norm_sq, h]

/-- Inverse-square-norm representation $\lambda_\psi = (\|\mathcal{C}^{-1/2}\psi\|^2)^{-1}$ of the
directional variance scale for positive-definite $\mathcal{C}$. -/
theorem pseudoEigenvalue_eq_inv_norm_sq {C : Matrix ι ι ℝ} (hC : C.PosDef)
    (ψ : EuclideanSpace ℝ ι) :
    pseudoEigenvalue C ψ = (‖Matrix.toEuclideanLin (CFC.sqrt C)⁻¹ ψ‖ ^ 2)⁻¹ := by
  rw [pseudoEigenvalue_apply, inner_toEuclideanLin_inv_eq_norm_sq hC]

/-- Integer-power representation $\lambda_\psi = \|\mathcal{C}^{-1/2}\psi\|^{-2}$ of the
directional variance scale for positive-definite $\mathcal{C}$. -/
theorem pseudoEigenvalue_eq_norm_zpow_neg_two {C : Matrix ι ι ℝ} (hC : C.PosDef)
    (ψ : EuclideanSpace ℝ ι) :
    pseudoEigenvalue C ψ = ‖Matrix.toEuclideanLin (CFC.sqrt C)⁻¹ ψ‖ ^ (-2 : ℤ) := by
  rw [pseudoEigenvalue_eq_inv_norm_sq hC, zpow_neg, zpow_two, sq]

/-- Normalized white-noise direction $\varphi = \|\mathcal{C}^{-1/2}\psi\|^{-1}
\mathcal{C}^{-1/2}\psi$ associated with a physical-space alignment direction $\psi$. -/
def whiteNoiseDirection (C : Matrix ι ι ℝ) (ψ : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  ‖Matrix.toEuclideanLin (CFC.sqrt C)⁻¹ ψ‖⁻¹ • Matrix.toEuclideanLin (CFC.sqrt C)⁻¹ ψ

/-- Function-level unfolding equation for `whiteNoiseDirection`. -/
theorem whiteNoiseDirection_def (C : Matrix ι ι ℝ) :
    whiteNoiseDirection C = fun ψ ↦
      ‖Matrix.toEuclideanLin (CFC.sqrt C)⁻¹ ψ‖⁻¹ • Matrix.toEuclideanLin (CFC.sqrt C)⁻¹ ψ := by
  rfl

/-- Pointwise evaluation equation for `whiteNoiseDirection`. -/
@[simp, grind =]
theorem whiteNoiseDirection_apply (C : Matrix ι ι ℝ) (ψ : EuclideanSpace ℝ ι) :
    whiteNoiseDirection C ψ =
      ‖Matrix.toEuclideanLin (CFC.sqrt C)⁻¹ ψ‖⁻¹ • Matrix.toEuclideanLin (CFC.sqrt C)⁻¹ ψ := by
  rfl

/-- For positive-definite $\mathcal{C}$ and nonzero $\psi \neq 0$, the white-noise direction
$\varphi = \mathcal{C}^{-1/2}\psi / \|\mathcal{C}^{-1/2}\psi\|$ has unit Euclidean norm. -/
theorem norm_whiteNoiseDirection {C : Matrix ι ι ℝ} (hC : C.PosDef)
    {ψ : EuclideanSpace ℝ ι} (hψ : ψ ≠ 0) :
    ‖whiteNoiseDirection C ψ‖ = 1 := by
  have hsq : 0 < ‖Matrix.toEuclideanLin (CFC.sqrt C)⁻¹ ψ‖ ^ 2 := by
    rw [← inner_toEuclideanLin_inv_eq_norm_sq hC]
    exact inner_toEuclideanLin_inv_pos hC hψ
  have hnorm : ‖Matrix.toEuclideanLin (CFC.sqrt C)⁻¹ ψ‖ ≠ 0 := fun h0 ↦ by simp [h0] at hsq
  rw [whiteNoiseDirection_apply, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ hnorm]

/-- Applying $\mathcal{C}^{1/2}$ to the normalized white-noise direction $\varphi =
\mathcal{C}^{-1/2}\psi / \|\mathcal{C}^{-1/2}\psi\|$ yields $\sqrt{\lambda_\psi}\,\psi$. -/
theorem toEuclideanLin_sqrt_whiteNoiseDirection {C : Matrix ι ι ℝ} (hC : C.PosDef)
    {ψ : EuclideanSpace ℝ ι} (hψ : ψ ≠ 0) :
    Matrix.toEuclideanLin (CFC.sqrt C) (whiteNoiseDirection C ψ) =
      √(pseudoEigenvalue C ψ) • ψ := by
  have hpos : 0 < ‖Matrix.toEuclideanLin (CFC.sqrt C)⁻¹ ψ‖ ^ 2 := by
    rw [← inner_toEuclideanLin_inv_eq_norm_sq hC]
    exact inner_toEuclideanLin_inv_pos hC hψ
  have hn_pos : 0 < ‖Matrix.toEuclideanLin (CFC.sqrt C)⁻¹ ψ‖ := by
    nlinarith [norm_nonneg (Matrix.toEuclideanLin (CFC.sqrt C)⁻¹ ψ)]
  rw [whiteNoiseDirection_apply, map_smul, ← toEuclideanLin_mul_apply, sqrt_mul_sqrt_inv hC,
    toEuclideanLin_one_apply, pseudoEigenvalue_eq_inv_norm_sq hC, Real.sqrt_inv,
    Real.sqrt_sq hn_pos.le]

/-- Equivalence of the $(\varphi)$-parameterized and $(\psi)$-parameterized component means under
$\varphi = \mathcal{C}^{-1/2}\psi / \|\mathcal{C}^{-1/2}\psi\|$. -/
theorem dirDecompMeanPhi_whiteNoiseDirection (mBar : EuclideanSpace ℝ ι)
    {C : Matrix ι ι ℝ} (hC : C.PosDef) {ψ : EuclideanSpace ℝ ι} (hψ : ψ ≠ 0) (μ_i : ℝ) :
    dirDecompMeanPhi mBar C (whiteNoiseDirection C ψ) μ_i =
      dirDecompMeanPsi mBar C ψ μ_i := by
  rw [dirDecompMeanPhi_apply, toEuclideanLin_sqrt_whiteNoiseDirection hC hψ, smul_smul,
    dirDecompMeanPsi_apply]

/-- Equivalence of the $(\varphi)$-parameterized and $(\psi)$-parameterized component covariances
under $\varphi = \mathcal{C}^{-1/2}\psi / \|\mathcal{C}^{-1/2}\psi\|$. -/
theorem dirDecompCovPhi_whiteNoiseDirection {C : Matrix ι ι ℝ} (hC : C.PosDef)
    {ψ : EuclideanSpace ℝ ι} (hψ : ψ ≠ 0) (σ_i : ℝ) :
    dirDecompCovPhi C (whiteNoiseDirection C ψ) σ_i = dirDecompCovPsi C ψ σ_i := by
  have hvec : CFC.sqrt C *ᵥ (whiteNoiseDirection C ψ).ofLp =
      √(pseudoEigenvalue C ψ) • ψ.ofLp :=
    congrArg WithLp.ofLp (toEuclideanLin_sqrt_whiteNoiseDirection hC hψ)
  have hnonneg : 0 ≤ pseudoEigenvalue C ψ := (pseudoEigenvalue_pos hC hψ).le
  have htr : (CFC.sqrt C)ᵀ = CFC.sqrt C := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg C)).isHermitian.eq
  rw [dirDecompCovPhi_apply, dirDecompCovPsi_apply, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_one, CFC.sqrt_mul_sqrt_self C hC.posSemidef.nonneg, Matrix.mul_smul,
    Matrix.smul_mul]
  congr 1
  rw [mul_vecMulVec, Matrix.vecMulVec_mul,
    show (whiteNoiseDirection C ψ).ofLp ᵥ* CFC.sqrt C =
        CFC.sqrt C *ᵥ (whiteNoiseDirection C ψ).ofLp by
      rw [← Matrix.mulVec_transpose, htr],
    hvec, Matrix.vecMulVec_smul, Matrix.smul_vecMulVec, smul_smul, smul_smul,
    mul_assoc (σ_i ^ 2 - 1), Real.mul_self_sqrt hnonneg]

/-- Equivalence of the multivariate Gaussian mixture `dirDecompMixturePhi` along
$\varphi = \mathcal{C}^{-1/2}\psi / \|\mathcal{C}^{-1/2}\psi\|$ with the $(\psi)$-parameterized
Gaussian mixture $\sum_i w_i \mathcal{N}(\bar{m}_i, \mathcal{C}_i)$. -/
theorem dirDecompMixturePhi_whiteNoiseDirection {κ : Type*} [Fintype κ]
    (mBar : EuclideanSpace ℝ ι) {C : Matrix ι ι ℝ} (hC : C.PosDef)
    {ψ : EuclideanSpace ℝ ι} (hψ : ψ ≠ 0) (w : StdSimplex ℝ≥0 κ) (μ σ : κ → ℝ) :
    dirDecompMixturePhi mBar C (whiteNoiseDirection C ψ) w μ σ =
      TauCeti.Probability.multivariateGaussianMixtureMeasure w
        (fun i ↦ dirDecompMeanPsi mBar C ψ (μ i))
        (fun i ↦ dirDecompCovPsi C ψ (σ i)) := by
  rw [dirDecompMixturePhi_def,
    show (fun i ↦ dirDecompMeanPhi mBar C (whiteNoiseDirection C ψ) (μ i)) =
        fun i ↦ dirDecompMeanPsi mBar C ψ (μ i) by
      funext i; exact dirDecompMeanPhi_whiteNoiseDirection mBar hC hψ (μ i),
    show (fun i ↦ dirDecompCovPhi C (whiteNoiseDirection C ψ) (σ i)) =
        fun i ↦ dirDecompCovPsi C ψ (σ i) by
      funext i; exact dirDecompCovPhi_whiteNoiseDirection hC hψ (σ i)]

/-! ### Section 4.2: Coincidence with Karhunen–Loève mode decomposition -/

/-- When $\varphi_k$ is a unit eigenvector of a positive-definite matrix $\mathcal{C}$ with
eigenvalue $\lambda_k$, its directional variance scale $\lambda_{\varphi_k}$ equals $\lambda_k$. -/
theorem pseudoEigenvalue_of_eigenvector {C : Matrix ι ι ℝ} (hC : C.PosDef)
    {φ_k : EuclideanSpace ℝ ι} (hφ : ‖φ_k‖ = 1) {lam_k : ℝ}
    (heig : Matrix.toEuclideanLin C φ_k = lam_k • φ_k) :
    pseudoEigenvalue C φ_k = lam_k := by
  have hlam : lam_k ≠ 0 := (eigenvalue_pos_of_posDef hC hφ heig).ne'
  rw [pseudoEigenvalue_apply, toEuclideanLin_inv_of_eigenvector hC hlam heig, inner_smul_right,
    real_inner_self_eq_norm_sq, hφ, one_pow, mul_one, inv_inv]

/-- When $\varphi_k$ is a unit eigenvector of positive-definite $\mathcal{C}$ with eigenvalue
$\lambda_k$, the $(\psi)$-parameterized component mean reduces to
$\bar{m} + \mu_i \sqrt{\lambda_k}\,\varphi_k$. -/
theorem dirDecompMeanPsi_of_eigenvector (mBar : EuclideanSpace ℝ ι) {C : Matrix ι ι ℝ}
    (hC : C.PosDef) {φ_k : EuclideanSpace ℝ ι} (hφ : ‖φ_k‖ = 1) {lam_k : ℝ}
    (heig : Matrix.toEuclideanLin C φ_k = lam_k • φ_k) (μ_i : ℝ) :
    dirDecompMeanPsi mBar C φ_k μ_i = mBar + (μ_i * √lam_k) • φ_k := by
  rw [dirDecompMeanPsi_apply, pseudoEigenvalue_of_eigenvector hC hφ heig]

/-- When $\varphi_k$ is a unit eigenvector of positive-definite $\mathcal{C}$ with eigenvalue
$\lambda_k$, the $(\psi)$-parameterized component covariance reduces to
$\mathcal{C} + (\sigma_i^2 - 1)\lambda_k \varphi_k \otimes \varphi_k$. -/
theorem dirDecompCovPsi_of_eigenvector {C : Matrix ι ι ℝ} (hC : C.PosDef)
    {φ_k : EuclideanSpace ℝ ι} (hφ : ‖φ_k‖ = 1) {lam_k : ℝ}
    (heig : Matrix.toEuclideanLin C φ_k = lam_k • φ_k) (σ_i : ℝ) :
    dirDecompCovPsi C φ_k σ_i =
      C + ((σ_i ^ 2 - 1) * lam_k) • Matrix.vecMulVec φ_k.ofLp φ_k.ofLp := by
  rw [dirDecompCovPsi_apply, pseudoEigenvalue_of_eigenvector hC hφ heig]

/-- Orthogonal-complement projection form $\mathcal{C}(I - \varphi_k \otimes \varphi_k) +
\sigma_i^2 \lambda_k \varphi_k \otimes \varphi_k$ of the Karhunen–Loève component covariance. -/
theorem dirDecompCovPsi_of_eigenvector_eq_proj_form {C : Matrix ι ι ℝ} (hC : C.PosDef)
    {φ_k : EuclideanSpace ℝ ι} (hφ : ‖φ_k‖ = 1) {lam_k : ℝ}
    (heig : Matrix.toEuclideanLin C φ_k = lam_k • φ_k) (σ_i : ℝ) :
    dirDecompCovPsi C φ_k σ_i =
      C * (1 - Matrix.vecMulVec φ_k.ofLp φ_k.ofLp) +
        (σ_i ^ 2 * lam_k) • Matrix.vecMulVec φ_k.ofLp φ_k.ofLp := by
  have hvec : C *ᵥ φ_k.ofLp = lam_k • φ_k.ofLp := congrArg WithLp.ofLp heig
  rw [dirDecompCovPsi_of_eigenvector hC hφ heig, Matrix.mul_sub, Matrix.mul_one, mul_vecMulVec,
    hvec, Matrix.smul_vecMulVec]
  ext i j
  simp [Matrix.vecMulVec_apply]
  ring

/-! ### Determinant, positive definiteness, and Sherman–Morrison inverse -/

/-- Determinant identity $\det(\mathcal{C}_i) = \sigma_i^2 \det(\mathcal{C})$ for a unit
white-noise direction $\|\varphi\| = 1$ and positive-semidefinite $\mathcal{C}$. -/
theorem det_dirDecompCovPhi {C : Matrix ι ι ℝ} (hC : C.PosSemidef)
    {φ : EuclideanSpace ℝ ι} (hφ : ‖φ‖ = 1) (σ_i : ℝ) :
    (dirDecompCovPhi C φ σ_i).det = σ_i ^ 2 * C.det := by
  have hrep : (σ_i ^ 2 - 1) • Matrix.vecMulVec φ.ofLp φ.ofLp =
      Matrix.replicateCol Unit ((σ_i ^ 2 - 1) • φ.ofLp) *
        Matrix.replicateRow Unit φ.ofLp := by
    ext i j
    simp [Matrix.mul_apply, Matrix.vecMulVec_apply, mul_assoc]
  have hdot : φ.ofLp ⬝ᵥ ((σ_i ^ 2 - 1) • φ.ofLp) = σ_i ^ 2 - 1 := by
    rw [dotProduct_smul, smul_eq_mul, dotProduct_ofLp_self, hφ, one_pow, mul_one]
  have hdet1 : (1 + (σ_i ^ 2 - 1) • Matrix.vecMulVec φ.ofLp φ.ofLp).det = σ_i ^ 2 := by
    rw [hrep, Matrix.det_one_add_replicateCol_mul_replicateRow, hdot]
    ring
  rw [dirDecompCovPhi_apply, Matrix.det_mul, Matrix.det_mul, mul_comm (CFC.sqrt C).det,
    mul_assoc, ← Matrix.det_mul, CFC.sqrt_mul_sqrt_self C hC.nonneg, hdet1]

/-- For any matrix $\mathcal{C}$ and unit vector $\|\varphi\| = 1$, the component covariance
$\mathcal{C}_i = \mathcal{C}^{1/2}(I + (\sigma_i^2 - 1)\varphi \otimes \varphi)\mathcal{C}^{1/2}$
is positive semidefinite for every $\sigma_i \in \mathbb{R}$. -/
theorem posSemidef_dirDecompCovPhi (C : Matrix ι ι ℝ)
    {φ : EuclideanSpace ℝ ι} (hφ : ‖φ‖ = 1) (σ_i : ℝ) :
    (dirDecompCovPhi C φ σ_i).PosSemidef := by
  let Θ : Matrix ι ι ℝ := 1 + (σ_i ^ 2 - 1) • Matrix.vecMulVec φ.ofLp φ.ofLp
  have hΘ_herm : Θ.IsHermitian := by
    ext i j; simp [Θ, Matrix.one_apply, eq_comm, Matrix.vecMulVec_apply, mul_comm]
  have hherm : (dirDecompCovPhi C φ σ_i).IsHermitian := by
    rw [dirDecompCovPhi_apply]; exact Matrix.isHermitian_sqrt_mul_mul_sqrt C hΘ_herm
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun x ↦ ?_
  let y : EuclideanSpace ℝ ι := Matrix.toEuclideanLin (CFC.sqrt C) (WithLp.toLp 2 x)
  have hcs : |⟪φ, y⟫| ≤ ‖y‖ := by simpa [hφ] using abs_real_inner_le_norm φ y
  have hsq : ⟪φ, y⟫ ^ 2 ≤ ‖y‖ ^ 2 := by nlinarith [abs_le.mp hcs]
  have hquad : star x ⬝ᵥ (dirDecompCovPhi C φ σ_i *ᵥ x) =
      (‖y‖ ^ 2 - ⟪φ, y⟫ ^ 2) + σ_i ^ 2 * ⟪φ, y⟫ ^ 2 := by
    have h1 := Matrix.inner_toEuclideanCLM_sqrt_toEuclideanLin C Θ (WithLp.toLp 2 x)
    simp only [Matrix.toEuclideanCLM_apply] at h1
    rw [star_trivial, ← inner_toEuclideanLin_eq_dotProduct (dirDecompCovPhi C φ σ_i)
      (WithLp.toLp 2 x) (WithLp.toLp 2 x), dirDecompCovPhi_apply, ← h1,
      show Matrix.toEuclideanLin (CFC.sqrt C) (WithLp.toLp 2 x) = y from rfl,
      inner_toEuclideanLin_eq_dotProduct]
    have hy2 : φ.ofLp ⬝ᵥ y.ofLp = ⟪φ, y⟫ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    have hy3 : y.ofLp ⬝ᵥ φ.ofLp = ⟪φ, y⟫ := by rw [dotProduct_comm, hy2]
    simp only [Θ, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      Matrix.vecMulVec_mulVec, dotProduct_add, dotProduct_smul, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op, smul_eq_mul, dotProduct_ofLp_self, hy2, hy3]
    ring
  rw [hquad]; nlinarith [sq_nonneg σ_i, sq_nonneg ⟪φ, y⟫]

/-- For positive-definite $\mathcal{C}$, unit vector $\|\varphi\| = 1$, and nonzero standard
deviation $\sigma_i \neq 0$, the component covariance `dirDecompCovPhi C φ σ_i` is positive
definite. -/
theorem posDef_dirDecompCovPhi {C : Matrix ι ι ℝ} (hC : C.PosDef)
    {φ : EuclideanSpace ℝ ι} (hφ : ‖φ‖ = 1) {σ_i : ℝ} (hσ : σ_i ≠ 0) :
    (dirDecompCovPhi C φ σ_i).PosDef := by
  have hpsd := posSemidef_dirDecompCovPhi C hφ σ_i
  have hdet_ne : (dirDecompCovPhi C φ σ_i).det ≠ 0 := by
    rw [det_dirDecompCovPhi hC.posSemidef hφ]
    exact mul_ne_zero (pow_ne_zero 2 hσ) hC.det_pos.ne'
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hpsd.1 fun x hx ↦
    lt_of_le_of_ne (hpsd.dotProduct_mulVec_nonneg x) fun hzero ↦ hx ?_
  exact Matrix.eq_zero_of_mulVec_eq_zero hdet_ne (hpsd.dotProduct_mulVec_zero_iff.mp hzero.symm)

/-- For positive-definite $\mathcal{C}$, nonzero alignment direction $\psi \neq 0$, and nonzero
$\sigma_i \neq 0$, the component covariance `dirDecompCovPsi C ψ σ_i` is positive definite. -/
theorem posDef_dirDecompCovPsi {C : Matrix ι ι ℝ} (hC : C.PosDef)
    {ψ : EuclideanSpace ℝ ι} (hψ : ψ ≠ 0) {σ_i : ℝ} (hσ : σ_i ≠ 0) :
    (dirDecompCovPsi C ψ σ_i).PosDef := by
  rw [← dirDecompCovPhi_whiteNoiseDirection hC hψ]
  exact posDef_dirDecompCovPhi hC (norm_whiteNoiseDirection hC hψ) hσ

/-- **Sherman–Morrison inverse formula** for the component covariance along an arbitrary nonzero
alignment direction $\psi$:
$\mathcal{C}_i^{-1} = \mathcal{C}^{-1} + (1/\sigma_i^2 - 1)\lambda_\psi
(\mathcal{C}^{-1}\psi) \otimes (\mathcal{C}^{-1}\psi)$. -/
theorem inv_dirDecompCovPsi {C : Matrix ι ι ℝ} (hC : C.PosDef)
    {ψ : EuclideanSpace ℝ ι} (hψ : ψ ≠ 0) {σ_i : ℝ} (hσ : σ_i ≠ 0) :
    (dirDecompCovPsi C ψ σ_i)⁻¹ =
      C⁻¹ + ((1 / σ_i ^ 2 - 1) * pseudoEigenvalue C ψ) •
        Matrix.vecMulVec (Matrix.toEuclideanLin C⁻¹ ψ).ofLp
          (Matrix.toEuclideanLin C⁻¹ ψ).ofLp := by
  apply Matrix.inv_eq_right_inv
  have hdet : IsUnit C.det := isUnit_iff_ne_zero.mpr hC.det_pos.ne'
  let u : ι → ℝ := (Matrix.toEuclideanLin C⁻¹ ψ).ofLp
  have hu : u = C⁻¹ *ᵥ ψ.ofLp := rfl
  have hCu : C *ᵥ u = ψ.ofLp := by
    rw [hu, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hψCinv : ψ.ofLp ᵥ* C⁻¹ = u := by
    rw [← Matrix.mulVec_transpose, ← Matrix.conjTranspose_eq_transpose_of_trivial, hC.inv.1.eq, hu]
  have hdot : ψ.ofLp ⬝ᵥ u = ⟪ψ, Matrix.toEuclideanLin C⁻¹ ψ⟫ := by
    rw [inner_toEuclideanLin_eq_dotProduct, hu]
  have hdot_ne : ⟪ψ, Matrix.toEuclideanLin C⁻¹ ψ⟫ ≠ 0 := (inner_toEuclideanLin_inv_pos hC hψ).ne'
  have hlam_dot : pseudoEigenvalue C ψ * (ψ.ofLp ⬝ᵥ u) = 1 := by
    rw [pseudoEigenvalue_apply, hdot, inv_mul_cancel₀ hdot_ne]
  rw [dirDecompCovPsi_apply, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    Matrix.mul_nonsing_inv _ hdet, Matrix.mul_smul, mul_vecMulVec, hCu,
    Matrix.smul_mul, Matrix.vecMulVec_mul, hψCinv,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.vecMulVec_mul_vecMulVec,
    Matrix.vecMulVec_smul, smul_smul]
  have hcoeff :
      (1 / σ_i ^ 2 - 1) * pseudoEigenvalue C ψ + (σ_i ^ 2 - 1) * pseudoEigenvalue C ψ +
        (σ_i ^ 2 - 1) * pseudoEigenvalue C ψ *
          ((1 / σ_i ^ 2 - 1) * pseudoEigenvalue C ψ) * (ψ.ofLp ⬝ᵥ u) = 0 := by
    have hrew : (σ_i ^ 2 - 1) * pseudoEigenvalue C ψ *
          ((1 / σ_i ^ 2 - 1) * pseudoEigenvalue C ψ) * (ψ.ofLp ⬝ᵥ u) =
        (σ_i ^ 2 - 1) * (1 / σ_i ^ 2 - 1) * pseudoEigenvalue C ψ *
          (pseudoEigenvalue C ψ * (ψ.ofLp ⬝ᵥ u)) := by ring
    rw [hrew, hlam_dot, mul_one]
    field_simp [hσ]
    ring
  rw [← add_assoc, add_assoc 1, ← add_smul, add_assoc 1, ← add_smul, hcoeff, zero_smul, add_zero]

/-- Specialization of the Sherman–Morrison inverse to a unit eigenvector $\varphi_k$ of
$\mathcal{C}$ with eigenvalue $\lambda_k$:
$\mathcal{C}_i^{-1} = \mathcal{C}^{-1} + (1/\sigma_i^2 - 1)\lambda_k^{-1} \varphi_k \otimes
\varphi_k$. -/
theorem inv_dirDecompCovPsi_of_eigenvector {C : Matrix ι ι ℝ} (hC : C.PosDef)
    {φ_k : EuclideanSpace ℝ ι} (hφ : ‖φ_k‖ = 1) {lam_k : ℝ}
    (heig : Matrix.toEuclideanLin C φ_k = lam_k • φ_k) {σ_i : ℝ} (hσ : σ_i ≠ 0) :
    (dirDecompCovPsi C φ_k σ_i)⁻¹ =
      C⁻¹ + ((1 / σ_i ^ 2 - 1) * (1 / lam_k)) • Matrix.vecMulVec φ_k.ofLp φ_k.ofLp := by
  have hφ_ne : φ_k ≠ 0 := fun h0 ↦ by simp [h0] at hφ
  have hlam : lam_k ≠ 0 := (eigenvalue_pos_of_posDef hC hφ heig).ne'
  have hinv_vec : (Matrix.toEuclideanLin C⁻¹ φ_k).ofLp = lam_k⁻¹ • φ_k.ofLp :=
    congrArg WithLp.ofLp (toEuclideanLin_inv_of_eigenvector hC hlam heig)
  rw [inv_dirDecompCovPsi hC hφ_ne hσ, pseudoEigenvalue_of_eigenvector hC hφ heig, hinv_vec,
    Matrix.vecMulVec_smul, Matrix.smul_vecMulVec, smul_smul, smul_smul]
  congr 2
  field_simp [hlam]

/-- Orthogonal-complement projection form $\mathcal{C}^{-1}(I - \varphi_k \otimes \varphi_k) +
(\sigma_i^2 \lambda_k)^{-1} \varphi_k \otimes \varphi_k$ of the inverse component covariance along
a unit eigenvector $\varphi_k$. -/
theorem inv_dirDecompCovPsi_of_eigenvector_eq_proj_form {C : Matrix ι ι ℝ} (hC : C.PosDef)
    {φ_k : EuclideanSpace ℝ ι} (hφ : ‖φ_k‖ = 1) {lam_k : ℝ}
    (heig : Matrix.toEuclideanLin C φ_k = lam_k • φ_k) {σ_i : ℝ} (hσ : σ_i ≠ 0) :
    (dirDecompCovPsi C φ_k σ_i)⁻¹ =
      C⁻¹ * (1 - Matrix.vecMulVec φ_k.ofLp φ_k.ofLp) +
        (1 / (σ_i ^ 2 * lam_k)) • Matrix.vecMulVec φ_k.ofLp φ_k.ofLp := by
  have hlam : lam_k ≠ 0 := (eigenvalue_pos_of_posDef hC hφ heig).ne'
  have hinv_vec : C⁻¹ *ᵥ φ_k.ofLp = lam_k⁻¹ • φ_k.ofLp :=
    congrArg WithLp.ofLp (toEuclideanLin_inv_of_eigenvector hC hlam heig)
  rw [inv_dirDecompCovPsi_of_eigenvector hC hφ heig hσ, Matrix.mul_sub, Matrix.mul_one,
    mul_vecMulVec, hinv_vec, Matrix.smul_vecMulVec]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul]
  field_simp [hlam, hσ]
  ring

/-! ### Trace reduction and inverse Rayleigh quotient optimality -/

/-- Exact matrix trace formula $\mathrm{Tr}(\mathcal{C}_i) = \mathrm{Tr}(\mathcal{C}) +
(\sigma_i^2 - 1) \frac{\|\psi\|^2}{\langle \psi, \mathcal{C}^{-1}\psi \rangle}$ for the component
covariance along $\psi$. -/
theorem trace_dirDecompCovPsi (C : Matrix ι ι ℝ) (ψ : EuclideanSpace ℝ ι) (σ_i : ℝ) :
    (dirDecompCovPsi C ψ σ_i).trace =
      C.trace + (σ_i ^ 2 - 1) * (‖ψ‖ ^ 2 / ⟪ψ, Matrix.toEuclideanLin C⁻¹ ψ⟫) := by
  rw [dirDecompCovPsi_apply, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_vecMulVec,
    dotProduct_ofLp_self, pseudoEigenvalue_apply, smul_eq_mul, div_eq_mul_inv]
  ring

/-- Whenever $|\sigma_i| \le 1$, $\mathcal{C}$ is positive definite, and $\psi \neq 0$, the
component covariance trace satisfies $\mathrm{Tr}(\mathcal{C}_i) \le \mathrm{Tr}(\mathcal{C})$. -/
theorem trace_dirDecompCovPsi_le {C : Matrix ι ι ℝ} (hC : C.PosDef)
    {ψ : EuclideanSpace ℝ ι} (hψ : ψ ≠ 0) {σ_i : ℝ} (hσ : |σ_i| ≤ 1) :
    (dirDecompCovPsi C ψ σ_i).trace ≤ C.trace := by
  have hsq : σ_i ^ 2 ≤ 1 := by nlinarith [abs_le.mp hσ]
  have hquot_nonneg : 0 ≤ ‖ψ‖ ^ 2 / ⟪ψ, Matrix.toEuclideanLin C⁻¹ ψ⟫ :=
    div_nonneg (sq_nonneg _) (inner_toEuclideanLin_inv_pos hC hψ).le
  rw [trace_dirDecompCovPsi]
  nlinarith

/-- **Inverse Rayleigh quotient upper bound.** If $\langle x, \mathcal{C}x \rangle \le
\lambda_{\max} \|x\|^2$ for all $x$, then for positive-definite $\mathcal{C}$ and every nonzero
$\psi \neq 0$,
$\|\psi\|^2 / \langle \psi, \mathcal{C}^{-1}\psi \rangle \le \lambda_{\max}$. -/
theorem norm_sq_div_inner_toEuclideanLin_inv_le {C : Matrix ι ι ℝ} (hC : C.PosDef)
    {lam_max : ℝ} (hmax : ∀ x : EuclideanSpace ℝ ι, ⟪x, Matrix.toEuclideanLin C x⟫ ≤
      lam_max * ‖x‖ ^ 2)
    {ψ : EuclideanSpace ℝ ι} (hψ : ψ ≠ 0) :
    ‖ψ‖ ^ 2 / ⟪ψ, Matrix.toEuclideanLin C⁻¹ ψ⟫ ≤ lam_max := by
  let u : EuclideanSpace ℝ ι := Matrix.toEuclideanLin (CFC.sqrt C)⁻¹ ψ
  have hSu : Matrix.toEuclideanLin (CFC.sqrt C) u = ψ := by
    rw [← toEuclideanLin_mul_apply, sqrt_mul_sqrt_inv hC, toEuclideanLin_one_apply]
  have hu_Cu : ⟪u, Matrix.toEuclideanLin C u⟫ = ‖ψ‖ ^ 2 := by
    have h := Matrix.inner_toEuclideanLin_toEuclideanLin (CFC.sqrt C) (1 : Matrix ι ι ℝ) u
    rw [toEuclideanLin_one_apply, Matrix.mul_one,
      (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg C)).isHermitian.eq,
      CFC.sqrt_mul_sqrt_self C hC.posSemidef.nonneg, hSu, real_inner_self_eq_norm_sq] at h
    exact h.symm
  have hu_norm : ‖u‖ ^ 2 = ⟪ψ, Matrix.toEuclideanLin C⁻¹ ψ⟫ :=
    (inner_toEuclideanLin_inv_eq_norm_sq hC ψ).symm
  have hpos : 0 < ⟪ψ, Matrix.toEuclideanLin C⁻¹ ψ⟫ := inner_toEuclideanLin_inv_pos hC hψ
  rw [div_le_iff₀ hpos]
  have hbound := hmax u
  rwa [hu_Cu, hu_norm] at hbound

/-- At a unit eigenvector $\varphi_1$ with eigenvalue $\lambda_{\max}$, the inverse Rayleigh
quotient attains $\lambda_{\max}$. -/
theorem norm_sq_div_inner_toEuclideanLin_inv_eq_of_eigenvector {C : Matrix ι ι ℝ} (hC : C.PosDef)
    {φ_1 : EuclideanSpace ℝ ι} (hφ : ‖φ_1‖ = 1) {lam_max : ℝ}
    (heig : Matrix.toEuclideanLin C φ_1 = lam_max • φ_1) :
    ‖φ_1‖ ^ 2 / ⟪φ_1, Matrix.toEuclideanLin C⁻¹ φ_1⟫ = lam_max := by
  rw [hφ, one_pow, one_div, ← pseudoEigenvalue_apply, pseudoEigenvalue_of_eigenvector hC hφ heig]

/-- **Optimality of the dominant Karhunen–Loève direction for trace reduction.** Whenever
$|\sigma_i| \le 1$ and $\varphi_1$ is a unit eigenvector achieving the largest Rayleigh quotient
$\lambda_{\max}$ of $\mathcal{C}$, decomposing along $\varphi_1$ minimizes the component trace
$\mathrm{Tr}(\mathcal{C}_i)$ over all nonzero directions $\psi \neq 0$. -/
theorem trace_dirDecompCovPsi_eigenvector_le {C : Matrix ι ι ℝ} (hC : C.PosDef)
    {lam_max : ℝ} (hmax : ∀ x : EuclideanSpace ℝ ι, ⟪x, Matrix.toEuclideanLin C x⟫ ≤
      lam_max * ‖x‖ ^ 2)
    {φ_1 : EuclideanSpace ℝ ι} (hφ : ‖φ_1‖ = 1)
    (heig : Matrix.toEuclideanLin C φ_1 = lam_max • φ_1)
    {ψ : EuclideanSpace ℝ ι} (hψ : ψ ≠ 0) {σ_i : ℝ} (hσ : |σ_i| ≤ 1) :
    (dirDecompCovPsi C φ_1 σ_i).trace ≤ (dirDecompCovPsi C ψ σ_i).trace := by
  have hsq : σ_i ^ 2 - 1 ≤ 0 := by nlinarith [abs_le.mp hσ]
  have hray := norm_sq_div_inner_toEuclideanLin_inv_le hC hmax hψ
  rw [trace_dirDecompCovPsi, trace_dirDecompCovPsi,
    norm_sq_div_inner_toEuclideanLin_inv_eq_of_eigenvector hC hφ heig]
  nlinarith

end DirectionAlgebra

/-! ### Section 4.3: Infinite-dimensional Hilbert-space component covariance operators -/

section HilbertDirectionOperators

variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M]

/-- If $C : M \to_L[\mathbb{R}] M$ is self-adjoint, then the single-direction component covariance
operator `hilbertDirDecompCov C ψ lam σ_i` is self-adjoint. -/
theorem isSelfAdjoint_hilbertDirDecompCov {C : M →L[ℝ] M} (hC : IsSelfAdjoint C)
    (ψ : M) (lam σ_i : ℝ) :
    IsSelfAdjoint (hilbertDirDecompCov C ψ lam σ_i) := by
  have hrank : IsSelfAdjoint (InnerProductSpace.rankOne ℝ ψ ψ) := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff']
    exact InnerProductSpace.adjoint_rankOne ψ ψ
  have hsmul : IsSelfAdjoint (((σ_i ^ 2 - 1) * lam) • InnerProductSpace.rankOne ℝ ψ ψ) := by
    rw [isSelfAdjoint_iff, star_smul, star_trivial, hrank.star_eq]
  rw [hilbertDirDecompCov_def]
  exact hC.add hsmul

/-- If $C : M \to_L[\mathbb{R}] M$ belongs to the trace-class ideal, then so does the rank-one
updated component covariance operator `hilbertDirDecompCov C ψ lam σ_i`. -/
theorem hilbertDirDecompCov_mem_traceClass {C : M →L[ℝ] M}
    (hC : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule)
    (ψ : M) (lam σ_i : ℝ) :
    hilbertDirDecompCov C ψ lam σ_i ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule := by
  rw [hilbertDirDecompCov_def]
  exact Submodule.add_mem _ hC
    (Submodule.smul_mem _ _ (ContinuousLinearMap.rankOne_mem_traceClass ψ ψ))

/-- Lidskii–Schmidt trace formula $\mathrm{Tr}(\mathcal{C}_i) = \mathrm{Tr}(\mathcal{C}) +
(\sigma_i^2 - 1)\lambda \|\psi\|^2$ for a trace-class covariance operator $C$ on a real Hilbert
space $M$. -/
theorem operatorTrace_hilbertDirDecompCov {C : M →L[ℝ] M}
    (hC : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule)
    (ψ : M) (lam σ_i : ℝ) :
    (hilbertDirDecompCov C ψ lam σ_i).operatorTrace =
      C.operatorTrace + (σ_i ^ 2 - 1) * lam * ‖ψ‖ ^ 2 := by
  have hrank_tc :
      ((σ_i ^ 2 - 1) * lam) • InnerProductSpace.rankOne ℝ ψ ψ ∈
        ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule :=
    Submodule.smul_mem _ _ (ContinuousLinearMap.rankOne_mem_traceClass ψ ψ)
  rw [hilbertDirDecompCov_def, ContinuousLinearMap.operatorTrace_add_of_mem_traceClass hC hrank_tc,
    ContinuousLinearMap.operatorTrace_smul, ContinuousLinearMap.operatorTrace_rankOne,
    real_inner_self_eq_norm_sq]

/-- Whenever $|\sigma_i| \le 1$ and $\lambda \ge 0$, the canonical operator trace of
`hilbertDirDecompCov C ψ lam σ_i` does not exceed the operator trace of $C$. -/
theorem operatorTrace_hilbertDirDecompCov_le {C : M →L[ℝ] M}
    (hC : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule)
    (ψ : M) {lam σ_i : ℝ} (hσ : |σ_i| ≤ 1) (hlam : 0 ≤ lam) :
    (hilbertDirDecompCov C ψ lam σ_i).operatorTrace ≤ C.operatorTrace := by
  have hsq : σ_i ^ 2 ≤ 1 := by nlinarith [abs_le.mp hσ]
  have hprod : (σ_i ^ 2 - 1) * lam * ‖ψ‖ ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) hlam)
      (sq_nonneg _)
  rw [operatorTrace_hilbertDirDecompCov hC]
  linarith

/-- For a positive operator $C : M \to_L[\mathbb{R}] M$ and any direction $\psi = C w$ in the range
of $C$ with $\langle C w, w \rangle > 0$ and $\lambda = \langle C w, w \rangle^{-1}$, the component
covariance operator `hilbertDirDecompCov C ψ lam σ_i` is positive (`IsPositive`). -/
theorem isPositive_hilbertDirDecompCov_of_apply_eq {C : M →L[ℝ] M} (hC : C.IsPositive)
    {w ψ : M} (hψ : ψ = C w) (hw : 0 < ⟪C w, w⟫) {lam : ℝ} (hlam : lam = (⟪C w, w⟫)⁻¹)
    (σ_i : ℝ) :
    (hilbertDirDecompCov C ψ lam σ_i).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff']
  refine ⟨isSelfAdjoint_hilbertDirDecompCov hC.isSelfAdjoint ψ lam σ_i, fun x ↦ ?_⟩
  let t : ℝ := -⟪ψ, x⟫ / ⟪C w, w⟫
  have hquad : 0 ≤ ⟪C (x + t • w), x + t • w⟫ := by
    simpa using hC.re_inner_nonneg_left (x + t • w)
  have hsym : ⟪C x, w⟫ = ⟪ψ, x⟫ := by
    simpa [← hψ, real_inner_comm] using hC.isSymmetric x w
  have hCwx : ⟪C w, x⟫ = ⟪ψ, x⟫ := by rw [← hψ]
  have hexpand : ⟪C (x + t • w), x + t • w⟫ = ⟪C x, x⟫ - (⟪C w, w⟫)⁻¹ * ⟪ψ, x⟫ ^ 2 := by
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real, hsym, hCwx]
    dsimp only [t]
    field_simp [hw.ne']
    ring
  rw [hexpand] at hquad
  have hval : ⟪hilbertDirDecompCov C ψ lam σ_i x, x⟫ =
      (⟪C x, x⟫ - (⟪C w, w⟫)⁻¹ * ⟪ψ, x⟫ ^ 2) + σ_i ^ 2 * (⟪C w, w⟫)⁻¹ * ⟪ψ, x⟫ ^ 2 := by
    rw [hilbertDirDecompCov_apply, inner_add_left, inner_smul_left, RCLike.conj_to_real, hlam]
    ring
  rw [hval]
  have hterm : 0 ≤ σ_i ^ 2 * (⟪C w, w⟫)⁻¹ * ⟪ψ, x⟫ ^ 2 :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr hw.le)) (sq_nonneg _)
  linarith

/-- When $\psi$ is a unit eigenvector of a positive operator $C : M \to_L[\mathbb{R}] M$ with
$C \psi = \lambda \psi$ and $\|\psi\| = 1$, the component covariance operator
`hilbertDirDecompCov C ψ lam σ_i` is positive (`IsPositive`). -/
theorem isPositive_hilbertDirDecompCov_of_eigenvector {C : M →L[ℝ] M} (hC : C.IsPositive)
    {ψ : M} (hψ : ‖ψ‖ = 1) {lam : ℝ} (heig : C ψ = lam • ψ) (σ_i : ℝ) :
    (hilbertDirDecompCov C ψ lam σ_i).IsPositive := by
  have hlam_nn : 0 ≤ lam := by
    have h := hC.re_inner_nonneg_left ψ
    rw [RCLike.re_to_real, heig, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
      hψ, one_pow, mul_one] at h
    exact h
  rcases eq_or_lt_of_le hlam_nn with rfl | hlam_pos
  · simpa [hilbertDirDecompCov_def] using hC
  · refine isPositive_hilbertDirDecompCov_of_apply_eq hC (w := lam⁻¹ • ψ) ?_ ?_ ?_ σ_i
    · rw [map_smul, heig, inv_smul_smul₀ hlam_pos.ne']
    · rw [map_smul, heig, smul_smul, inv_mul_cancel₀ hlam_pos.ne', one_smul, inner_smul_right,
        real_inner_self_eq_norm_sq, hψ, one_pow, mul_one]
      exact inv_pos.mpr hlam_pos
    · rw [map_smul, heig, smul_smul, inv_mul_cancel₀ hlam_pos.ne', one_smul, inner_smul_right,
        real_inner_self_eq_norm_sq, hψ, one_pow, mul_one, inv_inv]

/-- On a second-countable complete real Hilbert space $M$, whenever $C$ is trace-class and
`hilbertDirDecompCov C ψ lam σ_i` is positive, the Gaussian measure
`hilbertGaussian (hilbertDirDecompMean mBar ψ lam μ_i) (hilbertDirDecompCov C ψ lam σ_i)` has
Bochner mean `hilbertDirDecompMean mBar ψ lam μ_i` and centered covariance operator
`hilbertDirDecompCov C ψ lam σ_i`. -/
theorem centeredCovarianceOperator_hilbertGaussian_hilbertDirDecomp
    [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    (mBar ψ : M) {C : M →L[ℝ] M}
    (hC_tc : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule)
    {lam : ℝ} (μ_i σ_i : ℝ)
    (hpos : (hilbertDirDecompCov C ψ lam σ_i).IsPositive) :
    (hilbertGaussian (hilbertDirDecompMean mBar ψ lam μ_i)
        (hilbertDirDecompCov C ψ lam σ_i))[id] = hilbertDirDecompMean mBar ψ lam μ_i ∧
      centeredCovarianceOperator (hilbertGaussian (hilbertDirDecompMean mBar ψ lam μ_i)
        (hilbertDirDecompCov C ψ lam σ_i)) = hilbertDirDecompCov C ψ lam σ_i :=
  ⟨integral_id_hilbertGaussian _ _,
    centeredCovarianceOperator_hilbertGaussian _ hpos
      (hilbertDirDecompCov_mem_traceClass hC_tc ψ lam σ_i)⟩

end HilbertDirectionOperators

end Papers.arxiv_2408_06615
