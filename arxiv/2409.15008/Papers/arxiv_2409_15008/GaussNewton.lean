module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Miani, Lorenzo Beretta, Søren
   Hauberg, "Sketched Lanczos uncertainty score: a low-memory summary of the Fisher
   information", arXiv:2409.15008 (v2), https://arxiv.org/abs/2409.15008. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Analysis.InnerProductSpace.FanDominance

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Attainment

/-!
# Generalized Gauss–Newton Matrices, Gaussian Uncertainty Scores, and Spectral Decompositions

Formalization of Section 2.0, Section 2.1, and Appendix B of Marco Miani, Lorenzo Beretta, and
Søren Hauberg, *"Sketched Lanczos uncertainty score: a low-memory summary of the Fisher
information"* (`arXiv:2409.15008v2`), under standard Lean axioms.

## Main declarations

- `paramJacobian`, `outputLossHessian`, `isSymm_outputLossHessian`, `sqLoss`,
  `outputLossHessian_sqLoss`, `ggnMatrix`, `datasetGGN`, `lossDatasetGGN`,
  `isSymm_lossDatasetGGN`, `lossDatasetGGN_sqLoss`, `posSemidef_lossDatasetGGN_sqLoss`,
  `stackedJacobian`, `blockDiagHessian`, `ggnMatrix_eq_stacked`, `ggnMatrix_mulVec`,
  `isSymm_ggnMatrix`, `posSemidef_ggnMatrix`, `rank_ggnMatrix_le`.
- `linearizedPred`, `linearizedPredFlip`, `uncertaintyScore`, `uncertaintyScore_nonneg`,
  `covariance_linearizedPred_eq`, `sum_variance_linearizedPred_eq_uncertaintyScore`,
  `integral_norm_sq_linearizedPred_sub_eq_uncertaintyScore`, `covEig`, `posDef_covEig`,
  `rangeProjector`, `covNoEig`, `posSemidef_covNoEig`, `mul_covNoEig_eq_zero`,
  `covNoEig_mul_eq_zero`, `range_toEuclideanLin_covNoEig_eq_ker`, `spectral_decomp_self`,
  `covEig_eq_spectral_sum`, `rangeProjector_eq_spectral_sum`, `covNoEig_eq_spectral_sum`.
- `frobenius_norm_sub_truncatedSVD_le_of_rank_le`, `l2_opNorm_sub_truncatedSVD_le_of_rank_le`,
  `mirsky_unitarilyInvariant_sub_truncatedSVD_le_of_rank_le`, `lowRankLaplaceCov_inv_eq_woodbury`,
  `mul_uncertaintyScore_covEig_lowRank`, `exists_gaussNewton_witness_fin_two`.

## Source correspondence

- `sections/02background.tex:2-12, 90-91` & `sections/appendix/extended_related_work.tex:42`:
  §1 Generalized Gauss–Newton (`GGN`) matrix, second-derivative output-loss Hessian, MSE
  instantiation, stacked form, matrix-free product, symmetry, PSD, and rank `≤ n * t`.
- `sections/02background.tex:29-62` & `sections/appendix/extended_related_work.tex:9-10`:
  §2 Gaussian linearized prediction covariance and variance, `covEig`, `rangeProjector`,
  `covNoEig`, zero-curvature kernel projection, and orthonormal spectral decompositions.
- `sections/02background.tex:90, 110`, `sections/appendix/lanczos.tex:8`, &
  `sections/appendix/extended_related_work.tex:26-30`: §3 Mirsky–Eckart–Young rank-`k`
  optimality in Frobenius, spectral operator, and arbitrary unitarily-invariant norms, together
  with the low-rank Laplace / SCOD Woodbury inverse and uncertainty score identities.

## Formalization notes

- `sections/02background.tex:40` (`arXiv:2409.15008v2`): the inline formula writes
  $f^L_\theta(x) = f_\theta(x) + J_{\theta^*}(x)(\theta^* - \theta)$ with $f_\theta(x)$ in place
  of $f_{\theta^*}(x)$ (whereas `sections/04related_work.tex:16` writes
  $f_{\theta^*}(x) + J_{\theta^*}(x)(\theta - \theta^*)$). Both sign conventions anchored at
  $f_{\theta^*}(x)$ are formalized as `linearizedPred` and `linearizedPredFlip`; see `README.md`
  (`## Formalization Notes`).
-/

public section
noncomputable section

namespace Papers.arxiv_2409_15008

open MeasureTheory ProbabilityTheory WithLp
open scoped BigOperators ContDiff InnerProductSpace Matrix MatrixOrder NNReal RealInnerProductSpace

/-! ### 1. Generalized Gauss–Newton (`GGN`) Matrix and Output-Loss Hessians -/

/-- Parameter Jacobian $J_\theta(x) \in \mathbb{R}^{t \times p}$ of $f$ at $(\theta, x)$. -/
def paramJacobian {p t : ℕ} {α : Type*}
    (f : EuclideanSpace ℝ (Fin p) → α → EuclideanSpace ℝ (Fin t))
    (θ : EuclideanSpace ℝ (Fin p)) (x : α) : Matrix (Fin t) (Fin p) ℝ :=
  Matrix.of fun i j ↦ (fderiv ℝ (fun θ' ↦ f θ' x) θ (EuclideanSpace.single j 1)) i

theorem paramJacobian_def {p t : ℕ} {α : Type*}
    (f : EuclideanSpace ℝ (Fin p) → α → EuclideanSpace ℝ (Fin t))
    (θ : EuclideanSpace ℝ (Fin p)) (x : α) : paramJacobian f θ x =
      Matrix.of fun i j ↦ (fderiv ℝ (fun θ' ↦ f θ' x) θ (EuclideanSpace.single j 1)) i := by
  rfl

@[simp] theorem paramJacobian_apply {p t : ℕ} {α : Type*}
    (f : EuclideanSpace ℝ (Fin p) → α → EuclideanSpace ℝ (Fin t))
    (θ : EuclideanSpace ℝ (Fin p)) (x : α) (i : Fin t) (j : Fin p) :
    paramJacobian f θ x i j =
      (fderiv ℝ (fun θ' ↦ f θ' x) θ (EuclideanSpace.single j 1)) i := by
  rfl

/-- The Euclidean linear map of `paramJacobian f θ x` equals `(fderiv ℝ (f · x) θ).toLinearMap`. -/
theorem toEuclideanLin_paramJacobian {p t : ℕ} {α : Type*}
    (f : EuclideanSpace ℝ (Fin p) → α → EuclideanSpace ℝ (Fin t))
    (θ : EuclideanSpace ℝ (Fin p)) (x : α) :
    (paramJacobian f θ x).toEuclideanLin = (fderiv ℝ (fun θ' ↦ f θ' x) θ).toLinearMap := by
  apply (EuclideanSpace.basisFun (Fin p) ℝ).toBasis.ext
  intro j
  ext i
  simp [Matrix.toLpLin_apply]

/-- Second Fréchet-derivative Hessian $H(x) = \nabla^2_z \ell(y, z) \in \mathbb{R}^{t \times t}$ of
an output loss $\ell(y, \cdot)$ at prediction $z \in \mathbb{R}^t$. -/
def outputLossHessian {t : ℕ} {β : Type*}
    (ℓ : β → EuclideanSpace ℝ (Fin t) → ℝ) (y : β) (z : EuclideanSpace ℝ (Fin t)) :
    Matrix (Fin t) (Fin t) ℝ :=
  Matrix.of fun i j ↦
    fderiv ℝ (fderiv ℝ (ℓ y)) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

theorem outputLossHessian_def {t : ℕ} {β : Type*}
    (ℓ : β → EuclideanSpace ℝ (Fin t) → ℝ) (y : β) (z : EuclideanSpace ℝ (Fin t)) :
    outputLossHessian ℓ y z = Matrix.of fun i j ↦
      fderiv ℝ (fderiv ℝ (ℓ y)) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  rfl

@[simp] theorem outputLossHessian_apply {t : ℕ} {β : Type*}
    (ℓ : β → EuclideanSpace ℝ (Fin t) → ℝ) (y : β) (z : EuclideanSpace ℝ (Fin t))
    (i j : Fin t) :
    outputLossHessian ℓ y z i j =
      fderiv ℝ (fderiv ℝ (ℓ y)) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  rfl

/-- By Schwarz's theorem, `outputLossHessian ℓ y z` is symmetric whenever `ℓ y` is $C^2$ at $z$. -/
theorem isSymm_outputLossHessian {t : ℕ} {β : Type*}
    {ℓ : β → EuclideanSpace ℝ (Fin t) → ℝ} {y : β} {z : EuclideanSpace ℝ (Fin t)}
    (hℓ : ContDiffAt ℝ 2 (ℓ y) z) : (outputLossHessian ℓ y z).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, outputLossHessian_apply, outputLossHessian_apply]
  exact hℓ.isSymmSndFDerivAt (by simp) (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)

/-- Half-squared Euclidean loss $\ell_{\mathrm{MSE}}(y, z) = \frac{1}{2} \|z - y\|_2^2$. -/
def sqLoss {t : ℕ} (y z : EuclideanSpace ℝ (Fin t)) : ℝ :=
  (1 / 2 : ℝ) * ‖z - y‖ ^ 2

theorem sqLoss_def {t : ℕ} (y z : EuclideanSpace ℝ (Fin t)) :
    sqLoss y z = (1 / 2 : ℝ) * ‖z - y‖ ^ 2 := by
  rfl

/-- The output-loss Hessian of `sqLoss` is identically $I_t$. -/
theorem outputLossHessian_sqLoss {t : ℕ} (y z : EuclideanSpace ℝ (Fin t)) :
    outputLossHessian sqLoss y z = 1 := by
  have hfderiv : fderiv ℝ (sqLoss y) = fun w ↦ innerSL ℝ (w - y) := by
    ext w v
    have hsub : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin t) ↦ u - y)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin t))) w :=
      (hasFDerivAt_id w).sub_const y
    have h1 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin t) ↦ ‖u - y‖ ^ 2)
        (2 • (innerSL ℝ (w - y)).comp (ContinuousLinearMap.id ℝ _)) w :=
      hsub.norm_sq
    have h2 : HasFDerivAt (sqLoss y)
        ((1 / 2 : ℝ) • (2 • (innerSL ℝ (w - y)).comp (ContinuousLinearMap.id ℝ _))) w := by
      unfold sqLoss
      exact h1.const_mul (1 / 2 : ℝ)
    rw [h2.fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_id, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
    ring
  have hsnd : HasFDerivAt (fderiv ℝ (sqLoss y)) (innerSL ℝ) z := by
    have hsub_fn : fderiv ℝ (sqLoss y) = fun w ↦ innerSL ℝ w - innerSL ℝ y := by
      funext w
      rw [hfderiv]
      exact map_sub (innerSL ℝ) w y
    rw [hsub_fn]
    exact (ContinuousLinearMap.hasFDerivAt (innerSL ℝ)).sub_const (innerSL ℝ y)
  ext i j
  rw [outputLossHessian_apply, hsnd.fderiv, Matrix.one_apply]
  change ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)⟫ =
    if i = j then 1 else 0
  by_cases hij : i = j
  · subst hij
    simp [EuclideanSpace.single]
  · simp [PiLp.inner_apply, EuclideanSpace.single, hij]

/-- Generalized Gauss–Newton (`GGN`) matrix $G = \sum_{i=1}^n J_i^\top H_i J_i$. -/
def ggnMatrix {n t p : ℕ} (J : Fin n → Matrix (Fin t) (Fin p) ℝ)
    (H : Fin n → Matrix (Fin t) (Fin t) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  ∑ i : Fin n, (J i)ᵀ * H i * J i

theorem ggnMatrix_def {n t p : ℕ} (J : Fin n → Matrix (Fin t) (Fin p) ℝ)
    (H : Fin n → Matrix (Fin t) (Fin t) ℝ) :
    ggnMatrix J H = ∑ i : Fin n, (J i)ᵀ * H i * J i := by
  rfl

/-- Specialization of `ggnMatrix` to Fréchet-derivative parameter Jacobians over dataset `x`. -/
def datasetGGN {n t p : ℕ} {α : Type*}
    (f : EuclideanSpace ℝ (Fin p) → α → EuclideanSpace ℝ (Fin t)) (θ : EuclideanSpace ℝ (Fin p))
    (x : Fin n → α) (H : Fin n → Matrix (Fin t) (Fin t) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  ggnMatrix (fun i ↦ paramJacobian f θ (x i)) H

theorem datasetGGN_def {n t p : ℕ} {α : Type*}
    (f : EuclideanSpace ℝ (Fin p) → α → EuclideanSpace ℝ (Fin t)) (θ : EuclideanSpace ℝ (Fin p))
    (x : Fin n → α) (H : Fin n → Matrix (Fin t) (Fin t) ℝ) :
    datasetGGN f θ x H = ggnMatrix (fun i ↦ paramJacobian f θ (x i)) H := by
  rfl

/-- End-to-end Generalized Gauss–Newton matrix $G_\theta = \sum_{i=1}^n J_\theta(x_i)^\top
\nabla^2_z \ell(y_i, f_\theta(x_i)) J_\theta(x_i)$ assembled from predictor `f`, loss `ℓ`, and
labeled dataset `(x, y)` (`sections/02background.tex:3-7`). -/
def lossDatasetGGN {n t p : ℕ} {α β : Type*}
    (f : EuclideanSpace ℝ (Fin p) → α → EuclideanSpace ℝ (Fin t))
    (ℓ : β → EuclideanSpace ℝ (Fin t) → ℝ) (θ : EuclideanSpace ℝ (Fin p))
    (x : Fin n → α) (y : Fin n → β) : Matrix (Fin p) (Fin p) ℝ :=
  datasetGGN f θ x (fun i ↦ outputLossHessian ℓ (y i) (f θ (x i)))

theorem lossDatasetGGN_def {n t p : ℕ} {α β : Type*}
    (f : EuclideanSpace ℝ (Fin p) → α → EuclideanSpace ℝ (Fin t))
    (ℓ : β → EuclideanSpace ℝ (Fin t) → ℝ) (θ : EuclideanSpace ℝ (Fin p))
    (x : Fin n → α) (y : Fin n → β) :
    lossDatasetGGN f ℓ θ x y =
      datasetGGN f θ x (fun i ↦ outputLossHessian ℓ (y i) (f θ (x i))) := by
  rfl

/-- Row-stacked dataset Jacobian $J = [J_1; \dots; J_n] \in \mathbb{R}^{(n \times t) \times p}$. -/
def stackedJacobian {n t p : ℕ} (J : Fin n → Matrix (Fin t) (Fin p) ℝ) :
    Matrix (Fin n × Fin t) (Fin p) ℝ :=
  Matrix.of fun idx j ↦ J idx.1 idx.2 j

theorem stackedJacobian_def {n t p : ℕ} (J : Fin n → Matrix (Fin t) (Fin p) ℝ) :
    stackedJacobian J = Matrix.of fun idx j ↦ J idx.1 idx.2 j := by
  rfl

@[simp] theorem stackedJacobian_apply {n t p : ℕ} (J : Fin n → Matrix (Fin t) (Fin p) ℝ)
    (idx : Fin n × Fin t) (j : Fin p) : stackedJacobian J idx j = J idx.1 idx.2 j := by
  rfl

/-- Block-diagonal dataset output-loss Hessian $\mathrm{diag}(H_1, \dots, H_n)$. -/
def blockDiagHessian {n t : ℕ} (H : Fin n → Matrix (Fin t) (Fin t) ℝ) :
    Matrix (Fin n × Fin t) (Fin n × Fin t) ℝ :=
  Matrix.of fun a b ↦ if a.1 = b.1 then H a.1 a.2 b.2 else 0

theorem blockDiagHessian_def {n t : ℕ} (H : Fin n → Matrix (Fin t) (Fin t) ℝ) :
    blockDiagHessian H = Matrix.of fun a b ↦ if a.1 = b.1 then H a.1 a.2 b.2 else 0 := by
  rfl

@[simp] theorem blockDiagHessian_apply {n t : ℕ} (H : Fin n → Matrix (Fin t) (Fin t) ℝ)
    (a b : Fin n × Fin t) :
    blockDiagHessian H a b = if a.1 = b.1 then H a.1 a.2 b.2 else 0 := by
  rfl

/-- Compact stacked factorization $G = J^\top H J$ of `ggnMatrix`. -/
theorem ggnMatrix_eq_stacked {n t p : ℕ} (J : Fin n → Matrix (Fin t) (Fin p) ℝ)
    (H : Fin n → Matrix (Fin t) (Fin t) ℝ) :
    ggnMatrix J H = (stackedJacobian J)ᵀ * blockDiagHessian H * stackedJacobian J := by
  ext r c
  simp only [ggnMatrix_def, Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply,
    stackedJacobian_apply, blockDiagHessian_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  congr 1
  simp [mul_ite]

/-- Matrix-vector product decomposition $G v = \sum_{i=1}^n J_i^\top (H_i (J_i v))$. -/
theorem ggnMatrix_mulVec {n t p : ℕ} (J : Fin n → Matrix (Fin t) (Fin p) ℝ)
    (H : Fin n → Matrix (Fin t) (Fin t) ℝ) (v : Fin p → ℝ) :
    ggnMatrix J H *ᵥ v = ∑ i : Fin n, (J i)ᵀ *ᵥ (H i *ᵥ (J i *ᵥ v)) := by
  rw [ggnMatrix_def, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Symmetry of `ggnMatrix J H` when every per-datum Hessian $H_i$ is symmetric. -/
theorem isSymm_ggnMatrix {n t p : ℕ} (J : Fin n → Matrix (Fin t) (Fin p) ℝ)
    {H : Fin n → Matrix (Fin t) (Fin t) ℝ} (hH : ∀ i, (H i).IsSymm) : (ggnMatrix J H).IsSymm := by
  rw [Matrix.IsSymm, ggnMatrix_def, Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, (hH i).eq, Matrix.mul_assoc]

/-- Symmetry of `lossDatasetGGN` whenever each per-datum output loss is $C^2$ at $f_\theta(x_i)$. -/
theorem isSymm_lossDatasetGGN {n t p : ℕ} {α β : Type*}
    (f : EuclideanSpace ℝ (Fin p) → α → EuclideanSpace ℝ (Fin t))
    {ℓ : β → EuclideanSpace ℝ (Fin t) → ℝ} (θ : EuclideanSpace ℝ (Fin p))
    (x : Fin n → α) (y : Fin n → β)
    (hℓ : ∀ i, ContDiffAt ℝ 2 (ℓ (y i)) (f θ (x i))) :
    (lossDatasetGGN f ℓ θ x y).IsSymm :=
  isSymm_ggnMatrix _ fun i ↦ isSymm_outputLossHessian (hℓ i)

/-- Positive semidefiniteness of `ggnMatrix J H` when every $H_i$ is positive semidefinite. -/
theorem posSemidef_ggnMatrix {n t p : ℕ} (J : Fin n → Matrix (Fin t) (Fin p) ℝ)
    {H : Fin n → Matrix (Fin t) (Fin t) ℝ} (hH : ∀ i, (H i).PosSemidef) :
    (ggnMatrix J H).PosSemidef := by
  rw [ggnMatrix_def]
  refine Finset.sum_induction _ Matrix.PosSemidef (fun _ _ ha hb ↦ ha.add hb)
    Matrix.PosSemidef.zero fun i _ ↦ ?_
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (hH i).conjTranspose_mul_mul_same (J i)

/-- Under squared Euclidean loss `sqLoss`, `lossDatasetGGN` reduces to the Gauss–Newton Jacobian
Gram sum $\sum_{i=1}^n J_\theta(x_i)^\top J_\theta(x_i)$. -/
theorem lossDatasetGGN_sqLoss {n t p : ℕ} {α : Type*}
    (f : EuclideanSpace ℝ (Fin p) → α → EuclideanSpace ℝ (Fin t))
    (θ : EuclideanSpace ℝ (Fin p)) (x : Fin n → α)
    (y : Fin n → EuclideanSpace ℝ (Fin t)) :
    lossDatasetGGN f sqLoss θ x y =
      ∑ i : Fin n, (paramJacobian f θ (x i))ᵀ * paramJacobian f θ (x i) := by
  rw [lossDatasetGGN_def, datasetGGN_def, ggnMatrix_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [outputLossHessian_sqLoss, Matrix.mul_one]

/-- Positive semidefiniteness of `lossDatasetGGN` under `sqLoss`. -/
theorem posSemidef_lossDatasetGGN_sqLoss {n t p : ℕ} {α : Type*}
    (f : EuclideanSpace ℝ (Fin p) → α → EuclideanSpace ℝ (Fin t))
    (θ : EuclideanSpace ℝ (Fin p)) (x : Fin n → α)
    (y : Fin n → EuclideanSpace ℝ (Fin t)) :
    (lossDatasetGGN f sqLoss θ x y).PosSemidef := by
  rw [lossDatasetGGN_def, datasetGGN_def]
  refine posSemidef_ggnMatrix _ fun i ↦ ?_
  rw [outputLossHessian_sqLoss]
  exact Matrix.PosDef.one.posSemidef

/-- Overparameterized GGN rank bound: $\mathrm{rank}(G) \le n t$. -/
theorem rank_ggnMatrix_le {n t p : ℕ} (J : Fin n → Matrix (Fin t) (Fin p) ℝ)
    (H : Fin n → Matrix (Fin t) (Fin t) ℝ) : (ggnMatrix J H).rank ≤ n * t := by
  rw [ggnMatrix_eq_stacked, Matrix.mul_assoc]
  exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans_eq (by simp))

/-! ### 2. Uncertainty Score, Gaussian Variance, $M_{\mathrm{eig}}$, and $M_{\mathrm{noeig}}$ -/

/-- First-order Taylor linearization $f_{\theta^*}(x) + J_x(\theta - \theta^*)$. -/
def linearizedPred {p t : ℕ} (fStar : EuclideanSpace ℝ (Fin t)) (Jx : Matrix (Fin t) (Fin p) ℝ)
    (θStar θ : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin t) :=
  fStar + Jx.toEuclideanLin (θ - θStar)

theorem linearizedPred_def {p t : ℕ} (fStar : EuclideanSpace ℝ (Fin t))
    (Jx : Matrix (Fin t) (Fin p) ℝ) (θStar θ : EuclideanSpace ℝ (Fin p)) :
    linearizedPred fStar Jx θStar θ = fStar + Jx.toEuclideanLin (θ - θStar) := by
  rfl

@[simp] theorem linearizedPred_apply {p t : ℕ} (fStar : EuclideanSpace ℝ (Fin t))
    (Jx : Matrix (Fin t) (Fin p) ℝ) (θStar θ : EuclideanSpace ℝ (Fin p)) (j : Fin t) :
    linearizedPred fStar Jx θStar θ j = fStar j + (Jx.toEuclideanLin (θ - θStar)) j := by
  rfl

/-- Sign-flipped affine linearization $f_{\theta^*}(x) + J_x(\theta^* - \theta)$. -/
def linearizedPredFlip {p t : ℕ} (fStar : EuclideanSpace ℝ (Fin t)) (Jx : Matrix (Fin t) (Fin p) ℝ)
    (θStar θ : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin t) :=
  fStar + Jx.toEuclideanLin (θStar - θ)

theorem linearizedPredFlip_def {p t : ℕ} (fStar : EuclideanSpace ℝ (Fin t))
    (Jx : Matrix (Fin t) (Fin p) ℝ) (θStar θ : EuclideanSpace ℝ (Fin p)) :
    linearizedPredFlip fStar Jx θStar θ = fStar + Jx.toEuclideanLin (θStar - θ) := by
  rfl

@[simp] theorem linearizedPredFlip_apply {p t : ℕ} (fStar : EuclideanSpace ℝ (Fin t))
    (Jx : Matrix (Fin t) (Fin p) ℝ) (θStar θ : EuclideanSpace ℝ (Fin p)) (j : Fin t) :
    linearizedPredFlip fStar Jx θStar θ j = fStar j + (Jx.toEuclideanLin (θStar - θ)) j := by
  rfl

/-- Predictive Jacobian uncertainty score $\mathrm{Tr}(J_x M J_x^\top)$. -/
def uncertaintyScore {p t : ℕ} (Jx : Matrix (Fin t) (Fin p) ℝ) (M : Matrix (Fin p) (Fin p) ℝ) :
    ℝ :=
  (Jx * M * Jxᵀ).trace

theorem uncertaintyScore_def {p t : ℕ} (Jx : Matrix (Fin t) (Fin p) ℝ)
    (M : Matrix (Fin p) (Fin p) ℝ) : uncertaintyScore Jx M = (Jx * M * Jxᵀ).trace := by
  rfl

/-- For positive-semidefinite $M$, `uncertaintyScore Jx M` is nonnegative. -/
theorem uncertaintyScore_nonneg {p t : ℕ} (Jx : Matrix (Fin t) (Fin p) ℝ)
    {M : Matrix (Fin p) (Fin p) ℝ} (hM : M.PosSemidef) : 0 ≤ uncertaintyScore Jx M := by
  have hPSD : (Jx * M * Jxᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hM.mul_mul_conjTranspose_same Jx
  rw [uncertaintyScore_def, Matrix.trace]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  simpa [Matrix.diag_apply, dotProduct, Matrix.mulVec_single_one, Pi.single_apply] using
    hPSD.re_dotProduct_nonneg (Pi.single j 1)

private def jacobianRow {p t : ℕ} (Jx : Matrix (Fin t) (Fin p) ℝ) (j : Fin t) :
    EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 fun i ↦ Jx j i

private lemma toEuclideanLin_apply_eq_inner_jacobianRow {p t : ℕ} (Jx : Matrix (Fin t) (Fin p) ℝ)
    (v : EuclideanSpace ℝ (Fin p)) (j : Fin t) :
    (Jx.toEuclideanLin v) j = ⟪jacobianRow Jx j, v⟫ := by
  simp [jacobianRow, PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]

private lemma dotProduct_mulVec_jacobianRow_pair {p t : ℕ} (Jx : Matrix (Fin t) (Fin p) ℝ)
    (M : Matrix (Fin p) (Fin p) ℝ) (i j : Fin t) :
    (jacobianRow Jx i).ofLp ⬝ᵥ M *ᵥ (jacobianRow Jx j).ofLp = (Jx * M * Jxᵀ) i j := by
  simp only [jacobianRow, dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  ring

private lemma linearizedPredFlip_eq_neg {p t : ℕ} (fStar : EuclideanSpace ℝ (Fin t))
    (Jx : Matrix (Fin t) (Fin p) ℝ) (θStar θ : EuclideanSpace ℝ (Fin p)) :
    linearizedPredFlip fStar Jx θStar θ = linearizedPred fStar (-Jx) θStar θ := by
  simp [linearizedPredFlip_def, linearizedPred_def, Matrix.toEuclideanLin]

private lemma uncertaintyScore_neg {p t : ℕ} (Jx : Matrix (Fin t) (Fin p) ℝ)
    (M : Matrix (Fin p) (Fin p) ℝ) : uncertaintyScore (-Jx) M = uncertaintyScore Jx M := by
  simp [uncertaintyScore_def]

/-- Entrywise $t \times t$ predictive covariance matrix identity under $\mathcal{N}(\theta^*, M)$:
$\mathrm{Cov}_{\theta \sim \mathcal{N}(\theta^*, M)}[(f^L_\theta(x))_i, (f^L_\theta(x))_j] =
(J_x M J_x^\top)_{i, j}$. -/
theorem covariance_linearizedPred_eq {p t : ℕ}
    (fStar : EuclideanSpace ℝ (Fin t)) (Jx : Matrix (Fin t) (Fin p) ℝ)
    (θStar : EuclideanSpace ℝ (Fin p)) {M : Matrix (Fin p) (Fin p) ℝ} (hM : M.PosSemidef)
    (i j : Fin t) :
    ProbabilityTheory.covariance
        (fun θ ↦ (linearizedPred fStar Jx θStar θ) i)
        (fun θ ↦ (linearizedPred fStar Jx θStar θ) j)
        (multivariateGaussian θStar M) =
      (Jx * M * Jxᵀ) i j := by
  have hlin (r : Fin t) :
      (fun θ : EuclideanSpace ℝ (Fin p) ↦ (linearizedPred fStar Jx θStar θ) r) =
        fun θ ↦ (fStar r - ⟪jacobianRow Jx r, θStar⟫) + ⟪jacobianRow Jx r, θ⟫ := by
    ext θ
    simp only [linearizedPred_apply, map_sub, PiLp.sub_apply,
      toEuclideanLin_apply_eq_inner_jacobianRow]
    ring
  have hint (r : Fin t) : Integrable (fun θ : EuclideanSpace ℝ (Fin p) ↦ ⟪jacobianRow Jx r, θ⟫)
      (multivariateGaussian θStar M) :=
    ((IsGaussian.memLp_two_id (μ := multivariateGaussian θStar M)).const_inner
      (jacobianRow Jx r)).integrable one_le_two
  rw [hlin i, hlin j,
    covariance_const_add_left (hint i) _,
    covariance_const_add_right (hint j) _,
    ← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
    covarianceBilin_multivariateGaussian hM, dotProduct_mulVec_jacobianRow_pair]

/-- Exact coordinatewise predictive variance identity under $\mathcal{N}(\theta^*, M)$. -/
theorem sum_variance_linearizedPred_eq_uncertaintyScore {p t : ℕ}
    (fStar : EuclideanSpace ℝ (Fin t)) (Jx : Matrix (Fin t) (Fin p) ℝ)
    (θStar : EuclideanSpace ℝ (Fin p)) {M : Matrix (Fin p) (Fin p) ℝ} (hM : M.PosSemidef) :
    ∑ j : Fin t,
        variance (fun θ ↦ (linearizedPred fStar Jx θStar θ) j) (multivariateGaussian θStar M) =
      uncertaintyScore Jx M := by
  rw [uncertaintyScore_def, Matrix.trace]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hmeas : Measurable (fun θ ↦ (linearizedPred fStar Jx θStar θ) j) := by
    simp only [linearizedPred_apply]
    fun_prop
  rw [← covariance_self hmeas.aemeasurable,
    covariance_linearizedPred_eq fStar Jx θStar hM j j]
  rfl

/-- Expected squared Euclidean deviation under $\mathcal{N}(\theta^*, M)$. -/
theorem integral_norm_sq_linearizedPred_sub_eq_uncertaintyScore {p t : ℕ}
    (fStar : EuclideanSpace ℝ (Fin t)) (Jx : Matrix (Fin t) (Fin p) ℝ)
    (θStar : EuclideanSpace ℝ (Fin p)) {M : Matrix (Fin p) (Fin p) ℝ} (hM : M.PosSemidef) :
    (∫ θ, ‖linearizedPred fStar Jx θStar θ - fStar‖ ^ 2 ∂(multivariateGaussian θStar M)) =
      uncertaintyScore Jx M := by
  have hnorm : ∀ θ : EuclideanSpace ℝ (Fin p), ‖linearizedPred fStar Jx θStar θ - fStar‖ ^ 2 =
      ∑ j : Fin t, ⟪jacobianRow Jx j, θ - θStar⟫ ^ 2 := fun θ ↦ by
    rw [linearizedPred_def, add_sub_cancel_left, EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [toEuclideanLin_apply_eq_inner_jacobianRow]
  have hint : ∀ j : Fin t, Integrable (fun θ : EuclideanSpace ℝ (Fin p) ↦
      ⟪jacobianRow Jx j, θ - θStar⟫ ^ 2) (multivariateGaussian θStar M) := fun j ↦ by
    simpa [pow_two] using (((IsGaussian.memLp_two_id (μ := multivariateGaussian θStar M)).sub
      (memLp_const θStar)).const_inner (jacobianRow Jx j)).integrable_sq
  simp_rw [hnorm]
  rw [integral_finsetSum _ fun j _ ↦ hint j, uncertaintyScore_def, Matrix.trace]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcov := covarianceBilin_apply (μ := multivariateGaussian θStar M)
    IsGaussian.memLp_two_id (jacobianRow Jx j) (jacobianRow Jx j)
  rw [integral_id_multivariateGaussian', covarianceBilin_multivariateGaussian hM,
    dotProduct_mulVec_jacobianRow_pair] at hcov
  simpa [pow_two] using hcov.symm

/-- Coordinatewise Gaussian variance identity for `linearizedPredFlip`. -/
theorem sum_variance_linearizedPredFlip_eq_uncertaintyScore {p t : ℕ}
    (fStar : EuclideanSpace ℝ (Fin t)) (Jx : Matrix (Fin t) (Fin p) ℝ)
    (θStar : EuclideanSpace ℝ (Fin p)) {M : Matrix (Fin p) (Fin p) ℝ} (hM : M.PosSemidef) :
    ∑ j : Fin t,
        variance (fun θ ↦ (linearizedPredFlip fStar Jx θStar θ) j) (multivariateGaussian θStar M) =
      uncertaintyScore Jx M := by
  simp_rw [linearizedPredFlip_eq_neg]
  rw [sum_variance_linearizedPred_eq_uncertaintyScore fStar (-Jx) θStar hM, uncertaintyScore_neg]

/-- Expected squared deviation for `linearizedPredFlip` under $\mathcal{N}(\theta^*, M)$. -/
theorem integral_norm_sq_linearizedPredFlip_sub_eq_uncertaintyScore {p t : ℕ}
    (fStar : EuclideanSpace ℝ (Fin t)) (Jx : Matrix (Fin t) (Fin p) ℝ)
    (θStar : EuclideanSpace ℝ (Fin p)) {M : Matrix (Fin p) (Fin p) ℝ} (hM : M.PosSemidef) :
    (∫ θ, ‖linearizedPredFlip fStar Jx θStar θ - fStar‖ ^ 2 ∂(multivariateGaussian θStar M)) =
      uncertaintyScore Jx M := by
  simp_rw [linearizedPredFlip_eq_neg]
  rw [integral_norm_sq_linearizedPred_sub_eq_uncertaintyScore fStar (-Jx) θStar hM,
    uncertaintyScore_neg]

/-- Bayesian Laplace posterior covariance $M_{\mathrm{eig}} = (G + \alpha I_p)^{-1}$. -/
def covEig {p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ) (α : ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  (G + α • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹

theorem covEig_def {p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ) (α : ℝ) :
    covEig G α = (G + α • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹ := by
  rfl

/-- Adding $\alpha I_p$ with $\alpha > 0$ to positive-semidefinite $G$ is positive definite. -/
theorem posDef_add_smul_one_of_posSemidef {p : ℕ} {G : Matrix (Fin p) (Fin p) ℝ}
    (hG : G.PosSemidef) {α : ℝ} (hα : 0 < α) :
    (G + α • (1 : Matrix (Fin p) (Fin p) ℝ)).PosDef := by
  have hHerm : (G + α • (1 : Matrix (Fin p) (Fin p) ℝ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, hG.isHermitian.eq,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_smul, Matrix.transpose_one]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have hx_pos : 0 < star x ⬝ᵥ x := by
    rw [star_trivial, dotProduct]
    exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (x j))
      ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul]
  exact add_pos_of_nonneg_of_pos (by simpa using hG.re_dotProduct_nonneg x) (mul_pos hα hx_pos)

/-- For positive-semidefinite $G$ and $\alpha > 0$, `covEig G α` is positive definite. -/
theorem posDef_covEig {p : ℕ} {G : Matrix (Fin p) (Fin p) ℝ}
    (hG : G.PosSemidef) {α : ℝ} (hα : 0 < α) : (covEig G α).PosDef :=
  (posDef_add_smul_one_of_posSemidef hG hα).inv

/-- Orthogonal range projector $\Pi_G = G G^+$ via the Moore–Penrose pseudoinverse `Matrix.pinv`. -/
def rangeProjector {p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  G * G.pinv

theorem rangeProjector_def {p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ) :
    rangeProjector G = G * G.pinv := by
  rfl

/-- `rangeProjector G` is symmetric. -/
theorem isSymm_rangeProjector {p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ) :
    (rangeProjector G).IsSymm := by
  rw [Matrix.IsSymm, rangeProjector_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (Matrix.isHermitian_mul_pinv G).eq

/-- `rangeProjector G` is idempotent: $\Pi_G^2 = \Pi_G$. -/
theorem rangeProjector_mul_self {p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ) :
    rangeProjector G * rangeProjector G = rangeProjector G := by
  rw [rangeProjector_def, ← Matrix.mul_assoc, Matrix.mul_pinv_mul_self]

/-- `rangeProjector G` is positive semidefinite. -/
theorem posSemidef_rangeProjector {p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ) :
    (rangeProjector G).PosSemidef := by
  have h : rangeProjector G = (rangeProjector G)ᵀ * rangeProjector G := by
    rw [(isSymm_rangeProjector G).eq, rangeProjector_mul_self]
  rw [h]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self (rangeProjector G)

/-- The Euclidean range of `rangeProjector G` equals the Euclidean range of $G$. -/
theorem range_toEuclideanLin_rangeProjector {p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ) :
    LinearMap.range (rangeProjector G).toEuclideanLin = LinearMap.range G.toEuclideanLin := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    refine ⟨G.pinv.toEuclideanLin x, ?_⟩
    simp [rangeProjector_def, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  · rintro _ ⟨x, rfl⟩
    have hmul : rangeProjector G * G = G := by
      rw [rangeProjector_def, Matrix.mul_pinv_mul_self]
    refine ⟨G.toEuclideanLin x, ?_⟩
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same] using
      congrArg (fun M : Matrix (Fin p) (Fin p) ℝ ↦ M.toEuclideanLin x) hmul

/-- Eigenvalue-free zero-curvature covariance $M_{\mathrm{noeig}} = I_p - \Pi_G$. -/
def covNoEig {p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  1 - rangeProjector G

theorem covNoEig_def {p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ) :
    covNoEig G = 1 - rangeProjector G := by
  rfl

/-- `covNoEig G` is symmetric. -/
theorem isSymm_covNoEig {p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ) : (covNoEig G).IsSymm :=
  Matrix.isSymm_one.sub (isSymm_rangeProjector G)

/-- `covNoEig G` is idempotent: $M_{\mathrm{noeig}}^2 = M_{\mathrm{noeig}}$. -/
theorem covNoEig_mul_self {p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ) :
    covNoEig G * covNoEig G = covNoEig G := by
  rw [covNoEig_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.mul_one, rangeProjector_mul_self, sub_self, sub_zero]

/-- `covNoEig G` is positive semidefinite. -/
theorem posSemidef_covNoEig {p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ) : (covNoEig G).PosSemidef := by
  have h : covNoEig G = (covNoEig G)ᵀ * covNoEig G := by
    rw [(isSymm_covNoEig G).eq, covNoEig_mul_self]
  rw [h]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self (covNoEig G)

/-- For symmetric $G$, $G$ annihilates `covNoEig G` on the left ($G M_{\mathrm{noeig}} = 0$). -/
theorem mul_covNoEig_eq_zero {p : ℕ} {G : Matrix (Fin p) (Fin p) ℝ} (hG : G.IsSymm) :
    G * covNoEig G = 0 := by
  have hsymm : rangeProjector G * G = G := by
    rw [rangeProjector_def, Matrix.mul_pinv_mul_self]
  have hright : G * rangeProjector G = G := by
    simpa only [Matrix.transpose_mul, (isSymm_rangeProjector G).eq, hG.eq] using
      congrArg Matrix.transpose hsymm
  rw [covNoEig_def, Matrix.mul_sub, Matrix.mul_one, hright, sub_self]

/-- `covNoEig G` annihilates $G$ on the left ($M_{\mathrm{noeig}} G = 0$). -/
theorem covNoEig_mul_eq_zero {p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ) :
    covNoEig G * G = 0 := by
  rw [covNoEig_def, rangeProjector_def, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_pinv_mul_self, sub_self]

/-- Zero-curvature subspace characterization (`sections/02background.tex:52` &
`sections/appendix/extended_related_work.tex:9-10`): for symmetric $G$, the Euclidean range of
`covNoEig G` is the nullspace $\ker(G)$. -/
theorem range_toEuclideanLin_covNoEig_eq_ker {p : ℕ} {G : Matrix (Fin p) (Fin p) ℝ}
    (hG : G.IsSymm) :
    LinearMap.range (covNoEig G).toEuclideanLin = LinearMap.ker G.toEuclideanLin := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, Matrix.toEuclideanLin, ← LinearMap.comp_apply,
      ← Matrix.toLpLin_mul_same, mul_covNoEig_eq_zero hG, map_zero, LinearMap.zero_apply]
  · intro x hx
    rw [LinearMap.mem_ker] at hx
    refine ⟨x, ?_⟩
    have hpinv : (rangeProjector G).toEuclideanLin x = 0 := by
      have hcomm : rangeProjector G = G.pinvᵀ * G := by
        conv_lhs =>
          rw [← (isSymm_rangeProjector G).eq, rangeProjector_def, Matrix.transpose_mul, hG.eq]
      rw [hcomm, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
      change G.pinvᵀ.toEuclideanLin (G.toEuclideanLin x) = 0
      rw [hx, map_zero]
    simp [covNoEig_def, Matrix.toEuclideanLin, hpinv]

section SpectralDecompositions

private abbrev eigU {p : ℕ} {G : Matrix (Fin p) (Fin p) ℝ} (hG : G.IsHermitian) :
    Matrix (Fin p) (Fin p) ℝ :=
  hG.eigenvectorUnitary

private lemma eigU_mul_transpose {p : ℕ} {G : Matrix (Fin p) (Fin p) ℝ} (hG : G.IsHermitian) :
    eigU hG * (eigU hG)ᵀ = 1 := by
  simpa only [eigU, Unitary.coe_star, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] using
    Unitary.coe_mul_star_self hG.eigenvectorUnitary

private lemma eigU_transpose_mul {p : ℕ} {G : Matrix (Fin p) (Fin p) ℝ} (hG : G.IsHermitian) :
    (eigU hG)ᵀ * eigU hG = 1 := by
  simpa only [eigU, Unitary.coe_star, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] using
    Unitary.coe_star_mul_self hG.eigenvectorUnitary

private lemma eigU_conj_diagonal {p : ℕ} {G : Matrix (Fin p) (Fin p) ℝ} (hG : G.IsHermitian)
    (d : Fin p → ℝ) : eigU hG * Matrix.diagonal d * (eigU hG)ᵀ = ∑ i : Fin p,
      d i • Matrix.vecMulVec (hG.eigenvectorBasis i).ofLp (hG.eigenvectorBasis i).ofLp := by
  ext r c
  rw [Matrix.mul_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [eigU, Matrix.mul_diagonal, Matrix.transpose_apply,
    Matrix.IsHermitian.eigenvectorUnitary_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul]
  ring

private lemma eigU_conj_mul {p : ℕ} {G : Matrix (Fin p) (Fin p) ℝ} (hG : G.IsHermitian)
    (a b : Fin p → ℝ) :
    (eigU hG * Matrix.diagonal a * (eigU hG)ᵀ) * (eigU hG * Matrix.diagonal b * (eigU hG)ᵀ) =
      eigU hG * Matrix.diagonal (fun i ↦ a i * b i) * (eigU hG)ᵀ := by
  calc (eigU hG * Matrix.diagonal a * (eigU hG)ᵀ) * (eigU hG * Matrix.diagonal b * (eigU hG)ᵀ)
      = eigU hG * Matrix.diagonal a * ((eigU hG)ᵀ * eigU hG) * Matrix.diagonal b * (eigU hG)ᵀ := by
        simp only [Matrix.mul_assoc]
    _ = eigU hG * Matrix.diagonal (fun i ↦ a i * b i) * (eigU hG)ᵀ := by
      rw [eigU_transpose_mul hG, Matrix.mul_one, Matrix.mul_assoc _ (Matrix.diagonal a),
        Matrix.diagonal_mul_diagonal]

private lemma eq_eigU_conj_eigenvalues {p : ℕ} {G : Matrix (Fin p) (Fin p) ℝ}
    (hG : G.IsHermitian) : G = eigU hG * Matrix.diagonal hG.eigenvalues * (eigU hG)ᵀ := by
  simpa only [eigU, Unitary.conjStarAlgAut_apply, Unitary.coe_star, Function.comp_def,
    RCLike.ofReal_real_eq_id, id_eq, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] using hG.spectral_theorem

/-- Orthonormal outer-product eigendecomposition $G = \sum_{i=1}^p \lambda_i v_i v_i^\top$. -/
theorem spectral_decomp_self {p : ℕ} {G : Matrix (Fin p) (Fin p) ℝ} (hG : G.IsHermitian) :
    G = ∑ i : Fin p, hG.eigenvalues i •
      Matrix.vecMulVec (hG.eigenvectorBasis i).ofLp (hG.eigenvectorBasis i).ofLp := by
  conv_lhs => rw [eq_eigU_conj_eigenvalues hG]
  exact eigU_conj_diagonal hG hG.eigenvalues

/-- Eigendecomposition $M_{\mathrm{eig}} = \sum_{i=1}^p (\lambda_i + \alpha)^{-1} v_i v_i^\top$. -/
theorem covEig_eq_spectral_sum {p : ℕ} {G : Matrix (Fin p) (Fin p) ℝ}
    (hPSD : G.PosSemidef) {α : ℝ} (hα : 0 < α) :
    covEig G α = ∑ i : Fin p, (1 / (hPSD.isHermitian.eigenvalues i + α)) •
      Matrix.vecMulVec (hPSD.isHermitian.eigenvectorBasis i).ofLp
        (hPSD.isHermitian.eigenvectorBasis i).ofLp := by
  let hG := hPSD.isHermitian
  let d : Fin p → ℝ := fun i ↦ 1 / (hG.eigenvalues i + α)
  have hsum : G + α • (1 : Matrix (Fin p) (Fin p) ℝ) =
      eigU hG * Matrix.diagonal (fun i ↦ hG.eigenvalues i + α) * (eigU hG)ᵀ := by
    have hone : (1 : Matrix (Fin p) (Fin p) ℝ) = eigU hG * Matrix.diagonal (fun _ ↦ 1) *
        (eigU hG)ᵀ := by
      rw [Matrix.diagonal_one, Matrix.mul_one, eigU_mul_transpose hG]
    have hd : α • Matrix.diagonal (fun _ : Fin p ↦ (1 : ℝ)) = Matrix.diagonal fun _ ↦ α := by
      ext i j
      simp [Matrix.diagonal_apply, Matrix.one_apply]
    conv_lhs =>
      enter [1]
      rw [eq_eigU_conj_eigenvalues hG]
    conv_lhs =>
      enter [2, 2]
      rw [hone]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, hd, ← Matrix.add_mul, ← Matrix.mul_add,
      Matrix.diagonal_add]
  have hright : (G + α • (1 : Matrix (Fin p) (Fin p) ℝ)) *
      (eigU hG * Matrix.diagonal d * (eigU hG)ᵀ) = 1 := by
    have hd : (fun i ↦ (hG.eigenvalues i + α) * d i) = fun _ ↦ (1 : ℝ) :=
      funext fun i ↦
        mul_one_div_cancel (add_pos_of_nonneg_of_pos (hPSD.eigenvalues_nonneg i) hα).ne'
    rw [hsum, eigU_conj_mul hG, hd, Matrix.diagonal_one, Matrix.mul_one, eigU_mul_transpose hG]
  rw [covEig_def, Matrix.inv_eq_right_inv hright, eigU_conj_diagonal]

/-- Spectral decomposition $\Pi_G = \sum_{i=1}^p \mathbf{1}_{\{\lambda_i \ne 0\}} v_i v_i^\top$. -/
theorem rangeProjector_eq_spectral_sum {p : ℕ} {G : Matrix (Fin p) (Fin p) ℝ}
    (hG : G.IsHermitian) :
    rangeProjector G = ∑ i : Fin p, (if hG.eigenvalues i = 0 then (0 : ℝ) else 1) •
      Matrix.vecMulVec (hG.eigenvectorBasis i).ofLp (hG.eigenvectorBasis i).ofLp := by
  let P : Matrix (Fin p) (Fin p) ℝ :=
    eigU hG * Matrix.diagonal (fun i ↦ (hG.eigenvalues i)⁻¹) * (eigU hG)ᵀ
  have hG_eq := eq_eigU_conj_eigenvalues hG
  have hGP : G * P = eigU hG *
      Matrix.diagonal (fun i ↦ if hG.eigenvalues i = 0 then (0 : ℝ) else 1) * (eigU hG)ᵀ := by
    have hd : (fun i ↦ hG.eigenvalues i * (hG.eigenvalues i)⁻¹) =
        fun i ↦ if hG.eigenvalues i = 0 then (0 : ℝ) else 1 := by
      ext i
      split_ifs with hi
      · simp [hi]
      · exact mul_inv_cancel₀ hi
    exact (congrArg (· * P) hG_eq).trans ((eigU_conj_mul hG _ _).trans (by rw [hd]))
  have hPG : P * G = G * P := by
    have hd : (fun i ↦ (hG.eigenvalues i)⁻¹ * hG.eigenvalues i) =
        fun i ↦ hG.eigenvalues i * (hG.eigenvalues i)⁻¹ := funext fun _ ↦ mul_comm _ _
    exact (congrArg (P * ·) hG_eq).trans ((eigU_conj_mul hG _ _).trans
      (by
        rw [hd, ← eigU_conj_mul hG]
        exact (congrArg (· * P) hG_eq).symm))
  have hHerm : (G * P).IsHermitian := by
    rw [hGP, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      Matrix.mul_assoc]
  have hMP : G.IsMoorePenroseInverse P := by
    rw [Matrix.isMoorePenroseInverse_iff]
    refine ⟨?_, ?_, hHerm, hPG.symm ▸ hHerm⟩
    · have hd1 : (fun i ↦ (if hG.eigenvalues i = 0 then (0 : ℝ) else 1) * hG.eigenvalues i) =
          hG.eigenvalues := by
        ext i
        split_ifs with hi
        · simp [hi]
        · simp
      rw [hGP]
      exact (congrArg (_ * ·) hG_eq).trans ((eigU_conj_mul hG _ _).trans
        (by
          rw [hd1]
          exact hG_eq.symm))
    · have hd2 : (fun i ↦ (hG.eigenvalues i)⁻¹ *
          if hG.eigenvalues i = 0 then (0 : ℝ) else 1) = fun i ↦ (hG.eigenvalues i)⁻¹ := by
        ext i
        split_ifs with hi
        · simp [hi]
        · simp
      rw [Matrix.mul_assoc, hGP, eigU_conj_mul hG, hd2]
  rw [rangeProjector_def, ← hMP.eq_pinv, hGP, eigU_conj_diagonal]

/-- Spectral decomposition $M_{\mathrm{noeig}} = \sum_{i=1}^p \delta_{\{\lambda_i = 0\}} v_i
v_i^\top$. -/
theorem covNoEig_eq_spectral_sum {p : ℕ} {G : Matrix (Fin p) (Fin p) ℝ} (hG : G.IsHermitian) :
    covNoEig G = ∑ i : Fin p, (if hG.eigenvalues i = 0 then (1 : ℝ) else 0) •
      Matrix.vecMulVec (hG.eigenvectorBasis i).ofLp (hG.eigenvectorBasis i).ofLp := by
  have hone : (1 : Matrix (Fin p) (Fin p) ℝ) = ∑ i : Fin p, (1 : ℝ) •
      Matrix.vecMulVec (hG.eigenvectorBasis i).ofLp (hG.eigenvectorBasis i).ofLp := by
    rw [← eigU_conj_diagonal hG (fun _ ↦ 1), Matrix.diagonal_one, Matrix.mul_one,
      eigU_mul_transpose hG]
  rw [covNoEig_def, rangeProjector_eq_spectral_sum hG]
  conv_lhs =>
    enter [1]
    rw [hone]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← sub_smul]
  congr 1
  split_ifs
  · norm_num
  · norm_num

end SpectralDecompositions

/-! ### 3. Mirsky–Eckart–Young Rank-$k$ Optimality and Low-Rank Laplace Woodbury Identities -/

open scoped Matrix.Norms.Frobenius in
/-- Eckart–Young–Mirsky Frobenius rank-$k$ optimality: `G.truncatedSVD k` has rank at most $k$ and
minimizes $\|G - B\|_F$ among all matrices $B$ with $\mathrm{rank}(B) \le k$. -/
theorem frobenius_norm_sub_truncatedSVD_le_of_rank_le {p k : ℕ} (G B : Matrix (Fin p) (Fin p) ℝ)
    (hB : B.rank ≤ k) :
    (G.truncatedSVD k).rank ≤ k ∧ ‖G - G.truncatedSVD k‖ ≤ ‖G - B‖ := by
  refine ⟨G.rank_truncatedSVD_le k, (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_⟩
  rw [G.frobenius_norm_sub_truncatedSVD_sq k]
  exact G.sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le hB

open scoped Matrix.Norms.L2Operator in
/-- Eckart–Young spectral operator-norm rank-$k$ optimality (`sections/02background.tex:90`):
`G.truncatedSVD k` has rank at most $k$, achieves spectral error $\sigma_k(G)$, and minimizes
$\|G - B\|_{2 \to 2}$ among all matrices $B$ with $\mathrm{rank}(B) \le k$. -/
theorem l2_opNorm_sub_truncatedSVD_le_of_rank_le {p k : ℕ} (G B : Matrix (Fin p) (Fin p) ℝ)
    (hB : B.rank ≤ k) :
    (G.truncatedSVD k).rank ≤ k ∧
      ‖G - G.truncatedSVD k‖ = (G.toEuclideanLin).singularValues k ∧
      ‖G - G.truncatedSVD k‖ ≤ ‖G - B‖ := by
  refine ⟨G.rank_truncatedSVD_le k, G.l2_opNorm_sub_truncatedSVD k, ?_⟩
  rw [G.l2_opNorm_sub_truncatedSVD k]
  let T : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
    LinearMap.toContinuousLinearMap G.toEuclideanLin
  let R : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
    LinearMap.toContinuousLinearMap B.toEuclideanLin
  have hR_rank :
      (R : EuclideanSpace ℝ (Fin p) →ₗ[ℝ] EuclideanSpace ℝ (Fin p)).rank ≤ (k : Cardinal) := by
    rw [LinearMap.rank, ← Module.finrank_eq_rank]
    change (Module.finrank ℝ (LinearMap.range B.toEuclideanLin) : Cardinal) ≤ k
    exact_mod_cast (B.rank_eq_finrank_range_toEuclideanLin ▸ hB)
  have hle : (T.singularValue k : ℝ) ≤ ‖T - R‖ := by
    exact_mod_cast T.singularValue_le_nnnorm_sub hR_rank
  have hnorm : ‖T - R‖ = ‖G - B‖ := by
    rw [Matrix.l2_opNorm_def]
    congr 1
    ext x
    simp [T, R]
  rwa [T.singularValue_eq_linearMap_singularValues k, LinearMap.coe_toContinuousLinearMap,
    hnorm] at hle

private lemma singularValues_sub_truncatedSVD_le_of_rank_le {p k : ℕ}
    (G B : Matrix (Fin p) (Fin p) ℝ) (hB : B.rank ≤ k) (j : ℕ) :
    (G - G.truncatedSVD k).toEuclideanLin.singularValues j ≤
      (G - B).toEuclideanLin.singularValues j := by
  let E := EuclideanSpace ℝ (Fin p)
  let T : E →L[ℝ] E := LinearMap.toContinuousLinearMap G.toEuclideanLin
  let Rk : E →L[ℝ] E := LinearMap.toContinuousLinearMap (G.truncatedSVD k).toEuclideanLin
  let R : E →L[ℝ] E := LinearMap.toContinuousLinearMap B.toEuclideanLin
  let v := G.toEuclideanLin.rightSingularBasis
  let Uj := v.spanIndices {i | k ≤ (i : ℕ) ∧ (i : ℕ) < k + j}
  let Wkj := v.spanIndices {i | (i : ℕ) < k + j}
  have hUj_rank : ((T - Rk) ∘L Uj.starProjection : E →ₗ[ℝ] E).rank ≤ (j : Cardinal) := by
    refine (ContinuousLinearMap.rank_comp_starProjection_le (T - Rk) ?_)
    rw [← Module.finrank_eq_rank, v.finrank_spanIndices_set]
    have hsub : {i : Fin (Module.finrank ℝ E) | k ≤ (i : ℕ) ∧ (i : ℕ) < k + j}.ncard ≤ j := by
      rw [← Finset.coe_filter_univ, Set.ncard_coe_finset]
      let S_fin := Finset.univ.filter
        (fun i : Fin (Module.finrank ℝ E) ↦ k ≤ (i : ℕ) ∧ (i : ℕ) < k + j)
      let f : S_fin → Fin j := fun ⟨i, hi⟩ ↦
        ⟨(i : ℕ) - k, by
          obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hi).2
          omega⟩
      have hf : Function.Injective f := by
        rintro ⟨i₁, h₁⟩ ⟨i₂, h₂⟩ heq
        obtain ⟨h1a, _⟩ := (Finset.mem_filter.mp h₁).2
        obtain ⟨h2a, _⟩ := (Finset.mem_filter.mp h₂).2
        have hv_eq : (i₁ : ℕ) - k = (i₂ : ℕ) - k := congrArg Fin.val heq
        apply Subtype.ext
        apply Fin.ext
        dsimp only
        omega
      simpa using Fintype.card_le_of_injective f hf
    exact_mod_cast hsub
  have hproj_eq : (T - Rk) - (T - Rk) ∘L Uj.starProjection = T - T ∘L Wkj.starProjection := by
    apply ContinuousLinearMap.coe_injective
    apply v.toBasis.ext
    intro i
    rw [OrthonormalBasis.coe_toBasis]
    change ((T - Rk) - (T - Rk) ∘L Uj.starProjection) (v i) =
      (T - T ∘L Wkj.starProjection) (v i)
    let Vk := v.spanIndices {idx | (idx : ℕ) < k}
    have hRk_apply (x : E) : Rk x = T (Vk.starProjection x) := by
      simp [Rk, Matrix.truncatedSVD_def, T, Vk, v]
    simp only [sub_apply, ContinuousLinearMap.comp_apply, hRk_apply]
    by_cases hik : (i : ℕ) < k
    · have hmem_k : v i ∈ Vk := v.mem_spanIndices_of_mem hik
      have hmem_kj : v i ∈ Wkj := v.mem_spanIndices_of_mem (Nat.lt_add_right j hik)
      have horth_u : v i ∈ Ujᗮ := by
        rw [v.orthogonal_spanIndices]
        exact v.mem_spanIndices_of_mem fun h ↦ absurd hik (not_lt.mpr h.1)
      simp [Submodule.starProjection_eq_self_iff.mpr hmem_k,
        (Submodule.starProjection_apply_eq_zero_iff Uj).mpr horth_u,
        Submodule.starProjection_eq_self_iff.mpr hmem_kj]
    · have horth_k : v i ∈ Vkᗮ := by
        rw [v.orthogonal_spanIndices]
        exact v.mem_spanIndices_of_mem hik
      by_cases hikj : (i : ℕ) < k + j
      · have hmem_u : v i ∈ Uj := v.mem_spanIndices_of_mem ⟨not_lt.mp hik, hikj⟩
        have hmem_kj : v i ∈ Wkj := v.mem_spanIndices_of_mem hikj
        simp [Submodule.starProjection_eq_self_iff.mpr hmem_u,
          (Submodule.starProjection_apply_eq_zero_iff Vk).mpr horth_k,
          Submodule.starProjection_eq_self_iff.mpr hmem_kj]
      · have horth_u : v i ∈ Ujᗮ := by
          rw [v.orthogonal_spanIndices]
          exact v.mem_spanIndices_of_mem fun h ↦ hikj h.2
        have horth_kj : v i ∈ Wkjᗮ := by
          rw [v.orthogonal_spanIndices]
          exact v.mem_spanIndices_of_mem hikj
        simp [(Submodule.starProjection_apply_eq_zero_iff Vk).mpr horth_k,
          (Submodule.starProjection_apply_eq_zero_iff Uj).mpr horth_u,
          (Submodule.starProjection_apply_eq_zero_iff Wkj).mpr horth_kj]
  have htail : (T - Rk).singularValue j ≤ T.singularValue (k + j) := by
    refine ((T - Rk).singularValue_le_nnnorm_sub hUj_rank).trans ?_
    rw [hproj_eq]
    have hnn := T.nnnorm_sub_comp_rightSingularBasis_starProjection (k + j)
    dsimp only at hnn
    exact le_of_eq hnn
  have hR_rank : (R : E →ₗ[ℝ] E).rank ≤ (k : Cardinal) := by
    rw [LinearMap.rank, ← Module.finrank_eq_rank]
    change (Module.finrank ℝ (LinearMap.range B.toEuclideanLin) : Cardinal) ≤ k
    exact_mod_cast (B.rank_eq_finrank_range_toEuclideanLin ▸ hB)
  have hRk_zero : R.singularValue k = 0 :=
    R.singularValue_eq_zero_of_rank_le hR_rank
  have hsubadd : T.singularValue (k + j) ≤ (T - R).singularValue j := by
    have h1 := (T - R).singularValue_add_index_le R j k
    rw [sub_add_cancel, add_comm j k, hRk_zero, add_zero] at h1
    exact h1
  have hTRk : ((T - Rk : E →L[ℝ] E) : E →ₗ[ℝ] E) = (G - G.truncatedSVD k).toEuclideanLin := by
    ext x
    simp [T, Rk]
  have hTR : ((T - R : E →L[ℝ] E) : E →ₗ[ℝ] E) = (G - B).toEuclideanLin := by
    ext x
    simp [T, R]
  have hle_real : ((T - Rk).singularValue j : ℝ) ≤ ((T - R).singularValue j : ℝ) := by
    exact_mod_cast htail.trans hsubadd
  rwa [ContinuousLinearMap.singularValue_eq_linearMap_singularValues, hTRk,
    ContinuousLinearMap.singularValue_eq_linearMap_singularValues, hTR] at hle_real

/-- Mirsky's unitarily-invariant norm rank-$k$ optimality (`sections/02background.tex:110` &
`sections/appendix/lanczos.tex:8`, Mirsky 1960): `G.truncatedSVD k` minimizes
$N((G - B)_{\mathrm{Eucl}})$ simultaneously under *every* unitarily-invariant seminorm $N$ over all
matrices $B$ with $\mathrm{rank}(B) \le k$. -/
theorem mirsky_unitarilyInvariant_sub_truncatedSVD_le_of_rank_le {p k : ℕ}
    (N : TauCeti.UnitarilyInvariantSeminorm ℝ
      (EuclideanSpace ℝ (Fin p)) (EuclideanSpace ℝ (Fin p)))
    (G B : Matrix (Fin p) (Fin p) ℝ) (hB : B.rank ≤ k) :
    N (G - G.truncatedSVD k).toEuclideanLin ≤ N (G - B).toEuclideanLin := by
  refine N.map_le_of_kyFanSum_le fun r ↦ ?_
  rw [LinearMap.kyFanSum_def, LinearMap.kyFanSum_def]
  exact Finset.sum_le_sum fun j _ ↦ singularValues_sub_truncatedSVD_le_of_rank_le G B hB j

/-- Low-rank Laplace / SCOD Woodbury inverse identity: for column-orthonormal $U \in
\mathbb{R}^{p \times k}$, nonnegative diagonal entries $\lambda_j \ge 0$, and prior precision
$\alpha > 0$, $(U \mathrm{diag}(\lambda) U^\top + \alpha I_p)^{-1} = \alpha^{-1}(I_p -
U \mathrm{diag}(\lambda_j / (\lambda_j + \alpha)) U^\top)$. -/
theorem lowRankLaplaceCov_inv_eq_woodbury {p k : ℕ} {U : Matrix (Fin p) (Fin k) ℝ}
    (hU : Uᵀ * U = 1) {lam : Fin k → ℝ} (hlam : ∀ j, 0 ≤ lam j) {α : ℝ} (hα : 0 < α) :
    covEig (U * Matrix.diagonal lam * Uᵀ) α =
      α⁻¹ • (1 - U * Matrix.diagonal (fun j ↦ lam j / (lam j + α)) * Uᵀ) := by
  let w : Fin k → ℝ := fun j ↦ lam j / (lam j + α)
  let R : Matrix (Fin p) (Fin p) ℝ := α⁻¹ • (1 - U * Matrix.diagonal w * Uᵀ)
  have hright : (U * Matrix.diagonal lam * Uᵀ + α • (1 : Matrix (Fin p) (Fin p) ℝ)) * R = 1 := by
    have hmul : (U * Matrix.diagonal lam * Uᵀ) * (U * Matrix.diagonal w * Uᵀ) =
        U * Matrix.diagonal (fun j ↦ lam j * w j) * Uᵀ := by
      calc (U * Matrix.diagonal lam * Uᵀ) * (U * Matrix.diagonal w * Uᵀ)
          = U * Matrix.diagonal lam * (Uᵀ * U) * Matrix.diagonal w * Uᵀ := by
            simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun j ↦ lam j * w j) * Uᵀ := by
            rw [hU, Matrix.mul_one, Matrix.mul_assoc U, Matrix.diagonal_mul_diagonal]
    have hdiag : (fun j ↦ lam j - lam j * w j - α * w j) = fun _ ↦ 0 := funext fun j ↦ by
      have hpos : (lam j + α) ≠ 0 := (add_pos_of_nonneg_of_pos (hlam j) hα).ne'
      dsimp only [w]
      field_simp [hpos]
      ring
    have hinner : (U * Matrix.diagonal lam * Uᵀ + α • (1 : Matrix (Fin p) (Fin p) ℝ)) *
        (1 - U * Matrix.diagonal w * Uᵀ) = α • (1 : Matrix (Fin p) (Fin p) ℝ) := by
      rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one, Matrix.smul_mul,
        Matrix.one_mul, Matrix.smul_mul, Matrix.one_mul, hmul]
      have hsmul : α • (U * Matrix.diagonal w * Uᵀ) =
          U * Matrix.diagonal (fun j ↦ α * w j) * Uᵀ := by
        rw [← Matrix.smul_mul, ← Matrix.mul_smul]
        congr 2
        ext i j
        simp [Matrix.diagonal_apply]
      have hdiff : ∀ a b : Fin k → ℝ,
          U * Matrix.diagonal a * Uᵀ - U * Matrix.diagonal b * Uᵀ =
            U * Matrix.diagonal (fun j ↦ a j - b j) * Uᵀ := fun a b ↦ by
        rw [← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.diagonal_sub]
      rw [hsmul, hdiff, add_sub_left_comm, hdiff, hdiag, Matrix.diagonal_zero, Matrix.mul_zero,
        Matrix.zero_mul]
      simp
    dsimp only [R]
    rw [Matrix.mul_smul, hinner, smul_smul, inv_mul_cancel₀ hα.ne', one_smul]
  rw [covEig_def, Matrix.inv_eq_right_inv hright]

open scoped Matrix.Norms.Frobenius in
/-- Low-rank Laplace / SCOD predictive uncertainty score identity
(`sections/appendix/extended_related_work.tex:26-30`): for column-orthonormal $U$, $\lambda_j \ge
0$, and $\alpha > 0$, $\alpha \cdot \mathrm{uncertaintyScore}(J_x, M_{\mathrm{eig}}) =
\|J_x\|_F^2 - \sum_{j=1}^k \frac{\lambda_j}{\lambda_j + \alpha} \|(J_x U)_{\cdot, j}\|_2^2$. -/
theorem mul_uncertaintyScore_covEig_lowRank {p t k : ℕ} (Jx : Matrix (Fin t) (Fin p) ℝ)
    {U : Matrix (Fin p) (Fin k) ℝ} (hU : Uᵀ * U = 1) {lam : Fin k → ℝ}
    (hlam : ∀ j, 0 ≤ lam j) {α : ℝ} (hα : 0 < α) :
    α * uncertaintyScore Jx (covEig (U * Matrix.diagonal lam * Uᵀ) α) =
      ‖Jx‖ ^ 2 - ∑ j : Fin k, (lam j / (lam j + α)) * ∑ i : Fin t, (Jx * U) i j ^ 2 := by
  let w : Fin k → ℝ := fun j ↦ lam j / (lam j + α)
  let A : Matrix (Fin t) (Fin k) ℝ := Jx * U
  have hfrob : ‖Jx‖ ^ 2 = (Jx * Jxᵀ).trace := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity),
      Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs, sq, Matrix.transpose_apply]
  rw [uncertaintyScore_def, lowRankLaplaceCov_inv_eq_woodbury hU hlam hα,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul]
  have hexp : Jx * (1 - U * Matrix.diagonal w * Uᵀ) * Jxᵀ =
      Jx * Jxᵀ - A * Matrix.diagonal w * Aᵀ := by
    simp [A, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  rw [hexp, Matrix.trace_sub, hfrob]
  congr 1
  rw [Matrix.trace]
  have htr_row (i : Fin t) :
      (A * Matrix.diagonal w * Aᵀ).diag i = ∑ j : Fin k, w j * A i j ^ 2 := by
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mul_apply, Matrix.transpose_apply]
    simp only [Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    ring
  simp_rw [htr_row]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.mul_sum]

/-- Concrete non-degenerate `Fin 2` witness jointly inhabiting `lossDatasetGGN`, `ggnMatrix`,
`covEig`, `covNoEig`, and `uncertaintyScore`. -/
theorem exists_gaussNewton_witness_fin_two :
    ∃ (J : Fin 1 → Matrix (Fin 1) (Fin 2) ℝ) (H : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ)
      (Jx : Matrix (Fin 1) (Fin 2) ℝ),
      ggnMatrix J H ≠ 0 ∧ (ggnMatrix J H).PosSemidef ∧
        (covEig (ggnMatrix J H) 1).PosDef ∧ covNoEig (ggnMatrix J H) ≠ 0 ∧
        0 < uncertaintyScore Jx (covNoEig (ggnMatrix J H)) := by
  let J : Fin 1 → Matrix (Fin 1) (Fin 2) ℝ := fun _ ↦ Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  let H : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let Jx : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 1 then 1 else 0
  have hG_psd : (ggnMatrix J H).PosSemidef :=
    posSemidef_ggnMatrix J fun _ ↦ Matrix.PosDef.one.posSemidef
  have hG_ne : ggnMatrix J H ≠ 0 := fun h0 ↦ by
    have h00 : ggnMatrix J H 0 0 = 1 := by
      simp [ggnMatrix_def, J, H, Matrix.mul_apply]
    simp [h0] at h00
  have hrow : ∀ j : Fin 2, ggnMatrix J H 1 j = 0 := fun j ↦ by
    fin_cases j
    · simp [ggnMatrix_def, J, H, Matrix.mul_apply]
    · simp [ggnMatrix_def, J, H, Matrix.mul_apply]
  have hNoEig11 : covNoEig (ggnMatrix J H) 1 1 = 1 := by
    simp [covNoEig_def, rangeProjector_def, Matrix.mul_apply, hrow]
  have hNoEig_ne : covNoEig (ggnMatrix J H) ≠ 0 := fun h0 ↦ by
    simp [h0] at hNoEig11
  have hscore : uncertaintyScore Jx (covNoEig (ggnMatrix J H)) = 1 := by
    rw [uncertaintyScore_def, Matrix.trace]
    simp [Jx, Matrix.mul_apply, hNoEig11]
  exact ⟨J, H, Jx, hG_ne, hG_psd, posDef_covEig hG_psd zero_lt_one, hNoEig_ne, by linarith⟩

end Papers.arxiv_2409_15008
