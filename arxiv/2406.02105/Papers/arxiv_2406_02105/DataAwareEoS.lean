module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vignesh Kothapalli, Tom Tirer, "Can Kernel
   Methods Explain How the Data Affects Neural Collapse?", arXiv:2406.02105 (v3),
   https://arxiv.org/abs/2406.02105. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.GaussianProcess.NeuralKernel.Defs
import PaperLib.Statistics.GaussianProcess.NeuralKernel.PositiveSemidef
public import Papers.arxiv_2406_02105.SetupAndNC1
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Probability.Distributions.Gaussian.Pi

/-!
# Equations of State for Data-Aware Gaussian Process Kernels and Synthetic Datasets

This module formalizes Section 6.1 (`sec:eos`, Definition 6.1, Eq. (18), and the NNGP
initialization correspondence) and the synthetic Gaussian mixture datasets $\mathcal{D}_1(N, d_0)$
(Section 5.4, Eq. (17)) and $\mathcal{D}_2(N, d_0)$ (Appendix G, Eq. (156)) of Vignesh Kothapalli
and Tom Tirer, *"Can Kernel Methods Explain How the Data Affects Neural Collapse?"*
(`arXiv:2406.02105v3`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_02105.eosPreKernel` and
  `Papers.arxiv_2406_02105.eosPreKernelMatrix`: data-aware pre-activation kernel
  $K^{(1)}(\mathbf{x}, \mathbf{x}') = \mathbf{x}^\top \mathbf{C} \mathbf{x}'$ and its Gram matrix
  $\mathbf{K}^{(1)} = \mathbf{X}^\top \mathbf{C} \mathbf{X}$, together with matrix factorization
  (`eosPreKernelMatrix_eq_transpose_mul`), positive semidefiniteness
  (`posSemidef_eosPreKernelMatrix`), and Cauchy--Schwarz (`eosPreKernel_sq_le`).
* `Papers.arxiv_2406_02105.eosPostKernel`, `Papers.arxiv_2406_02105.eosPostKernelMatrix`,
  `Papers.arxiv_2406_02105.posSemidef_eosPostKernelMatrix`,
  `Papers.arxiv_2406_02105.posDef_eosPostKernelMatrix_add_ridge`, and
  `Papers.arxiv_2406_02105.isUnit_eosPostKernelMatrix_add_ridge`: data-aware $\mathrm{erf}$
  post-activation kernel $\mathbf{Q}^{(1)}$, positive semidefiniteness, and strict positive
  definiteness and invertibility of $\mathbf{Q}^{(1)} + \sigma^2 \mathbf{I}$.
* `Papers.arxiv_2406_02105.eosPredictor` and `Papers.arxiv_2406_02105.eosMatrixA`: kernel
  ridge regression predictor $\overline{\mathbf{f}}$ and backpropagated matrix
  $\mathbf{A}^{(1)}$ with symmetry (`isSymm_eosPostKernelMatrix`, `isSymm_eosMatrixA`).
* `Papers.arxiv_2406_02105.basisMatrixSingle`,
  `Papers.arxiv_2406_02105.eosDerivPostKernelEntry`,
  `Papers.arxiv_2406_02105.hasDerivAt_eosPostKernel`, and
  `Papers.arxiv_2406_02105.eosDerivPostKernelMatrix`: exact entrywise partial derivative
  $\partial_{C_{ab}} \mathbf{Q}^{(1)}$ proved via `HasDerivAt`.
* `Papers.arxiv_2406_02105.eosRhsInvCov`, `Papers.arxiv_2406_02105.IsEoSSolution`,
  `Papers.arxiv_2406_02105.nngpInitCov`, `Papers.arxiv_2406_02105.eosPreKernel_nngpInitCov`,
  `Papers.arxiv_2406_02105.eosPostKernel_nngpInitCov`,
  `Papers.arxiv_2406_02105.tendsto_eosRhsInvCov_atTop`,
  `Papers.arxiv_2406_02105.exists_eos_kernel_and_deriv_witness_fin_two`,
  `Papers.arxiv_2406_02105.exists_eos_solution_witness`, and
  `Papers.arxiv_2406_02105.exists_eos_solution_witness_fin_two`: Equations of State predicate,
  exact NNGP initialization match, $d_1 \to \infty$ limit, and concrete non-vacuity witnesses
  (including a non-degenerate $d_0 = 2, N = 2, d_1 = 2$ solution with $\mathbf{A}^{(1)} \ne 0$).
* `Papers.arxiv_2406_02105.constEuclideanVec`,
  `Papers.arxiv_2406_02105.datasetD1ClassMean`, `Papers.arxiv_2406_02105.datasetD1Label`,
  `Papers.arxiv_2406_02105.datasetD1ClassLaw`, `Papers.arxiv_2406_02105.datasetD1Measure`,
  `Papers.arxiv_2406_02105.datasetD2ClassMean`, `Papers.arxiv_2406_02105.datasetD2Label`,
  `Papers.arxiv_2406_02105.datasetD2ClassLaw`, and
  `Papers.arxiv_2406_02105.datasetD2Measure`: synthetic balanced Gaussian mixture datasets
  $\mathcal{D}_1(N, d_0)$ and $\mathcal{D}_2(N, d_0)$ with probability measure instances.

## Source correspondence

* Section 6.1 (`sec:eos`, Definition 6.1, Eq. (18)): `eosPreKernel`, `eosPreKernelMatrix`,
  `eosPostKernel`, `eosPostKernelMatrix`, `eosPredictor`, `eosMatrixA`,
  `eosDerivPostKernelEntry`, `hasDerivAt_eosPostKernel`, `eosDerivPostKernelMatrix`,
  `eosRhsInvCov`, `IsEoSSolution`.
* Section 6.1 ("Relationship with NNGP") and Section 5.1 (Eqs. (10)–(11)): `nngpInitCov`,
  `nngpInitCov_posDef`, `nngpInitCov_inv`, `eosPreKernel_nngpInitCov`,
  `eosPostKernel_nngpInitCov`, `tendsto_eosRhsInvCov_atTop`.
* Section 5.4 (`eq:dataset_D1`, Eq. (17)) and Appendix G (`eq:dataset_D2`, Eq. (156)):
  `constEuclideanVec`, `datasetD1ClassMean`, `datasetD1Label`, `datasetD1ClassLaw`,
  `datasetD1Measure`, `datasetD2ClassMean`, `datasetD2Label`, `datasetD2ClassLaw`,
  `datasetD2Measure`.

## Formalization Notes

None.
-/

@[expose] public section

open PaperLib
open scoped Matrix InnerProductSpace MatrixOrder Topology

noncomputable section

namespace Papers.arxiv_2406_02105

/-! ### Data-Aware Pre- and Post-Activation Kernel Matrices -/

/-- Data-aware layer-1 pre-activation kernel
$K^{(1)}(\mathbf{x}, \mathbf{x}') = \mathbf{x}^\top \mathbf{C} \mathbf{x}'$. -/
def eosPreKernel {d₀ : ℕ} (C : Matrix (Fin d₀) (Fin d₀) ℝ)
    (x x' : EuclideanSpace ℝ (Fin d₀)) : ℝ :=
  dotProduct x.ofLp (C.mulVec x'.ofLp)

theorem eosPreKernel_def {d₀ : ℕ} (C : Matrix (Fin d₀) (Fin d₀) ℝ)
    (x x' : EuclideanSpace ℝ (Fin d₀)) :
    eosPreKernel C x x' = dotProduct x.ofLp (C.mulVec x'.ofLp) :=
  rfl

theorem eosPreKernel_comm {d₀ : ℕ} {C : Matrix (Fin d₀) (Fin d₀) ℝ} (hC : C.IsSymm)
    (x x' : EuclideanSpace ℝ (Fin d₀)) :
    eosPreKernel C x x' = eosPreKernel C x' x := by
  rw [eosPreKernel_def, eosPreKernel_def, Matrix.dotProduct_mulVec, dotProduct_comm]
  congr 1
  rw [← Matrix.mulVec_transpose, hC.eq]

theorem eosPreKernel_self_nonneg {d₀ : ℕ} {C : Matrix (Fin d₀) (Fin d₀) ℝ}
    (hC : C.PosSemidef) (x : EuclideanSpace ℝ (Fin d₀)) :
    0 ≤ eosPreKernel C x x := by
  simpa only [eosPreKernel_def, star_trivial] using hC.dotProduct_mulVec_nonneg x.ofLp

theorem eosPreKernel_one {d₀ : ℕ} (x x' : EuclideanSpace ℝ (Fin d₀)) :
    eosPreKernel (1 : Matrix (Fin d₀) (Fin d₀) ℝ) x x' = ⟪x, x'⟫_ℝ := by
  rw [eosPreKernel_def, Matrix.one_mulVec, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct_comm]

theorem eosPreKernel_smul_matrix {d₀ : ℕ} (a : ℝ) (C : Matrix (Fin d₀) (Fin d₀) ℝ)
    (x x' : EuclideanSpace ℝ (Fin d₀)) :
    eosPreKernel (a • C) x x' = a * eosPreKernel C x x' := by
  rw [eosPreKernel_def, eosPreKernel_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

theorem eosPreKernel_add_matrix {d₀ : ℕ} (C₁ C₂ : Matrix (Fin d₀) (Fin d₀) ℝ)
    (x x' : EuclideanSpace ℝ (Fin d₀)) :
    eosPreKernel (C₁ + C₂) x x' = eosPreKernel C₁ x x' + eosPreKernel C₂ x x' := by
  rw [eosPreKernel_def, eosPreKernel_def, eosPreKernel_def, Matrix.add_mulVec, dotProduct_add]

/-- Data-aware layer-1 pre-activation kernel matrix
$\mathbf{K}^{(1)} \in \mathbb{R}^{N \times N}$ with entries
$[\mathbf{K}^{(1)}]_{ij} = \mathbf{x}_i^\top \mathbf{C} \mathbf{x}_j$. -/
def eosPreKernelMatrix {d₀ N : ℕ} (C : Matrix (Fin d₀) (Fin d₀) ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d₀)) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => eosPreKernel C (X i) (X j)

@[simp]
theorem eosPreKernelMatrix_apply {d₀ N : ℕ} (C : Matrix (Fin d₀) (Fin d₀) ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d₀)) (i j : Fin N) :
    eosPreKernelMatrix C X i j = eosPreKernel C (X i) (X j) :=
  rfl

/-- Matrix factorization $\mathbf{K}^{(1)} = \mathbf{X}^\top \mathbf{C} \mathbf{X}$, where the
columns of $\mathbf{X} \in \mathbb{R}^{d_0 \times N}$ are the sample vectors $\mathbf{x}_i$. -/
theorem eosPreKernelMatrix_eq_transpose_mul {d₀ N : ℕ} (C : Matrix (Fin d₀) (Fin d₀) ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d₀)) :
    eosPreKernelMatrix C X =
      (Matrix.of fun k i => X i k)ᵀ * C * (Matrix.of fun k i => X i k) := by
  ext i j
  simp only [eosPreKernelMatrix_apply, eosPreKernel_def, dotProduct, Matrix.mulVec,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

theorem isSymm_eosPreKernelMatrix {d₀ N : ℕ} {C : Matrix (Fin d₀) (Fin d₀) ℝ}
    (hC : C.IsSymm) (X : Fin N → EuclideanSpace ℝ (Fin d₀)) :
    (eosPreKernelMatrix C X).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, eosPreKernelMatrix_apply]
  exact eosPreKernel_comm hC (X j) (X i)

/-- If $\mathbf{C}$ is positive semidefinite, then the data-aware pre-activation Gram matrix
$\mathbf{K}^{(1)} = \mathbf{X}^\top \mathbf{C} \mathbf{X}$ is positive semidefinite. -/
theorem posSemidef_eosPreKernelMatrix {d₀ N : ℕ} {C : Matrix (Fin d₀) (Fin d₀) ℝ}
    (hC : C.PosSemidef) (X : Fin N → EuclideanSpace ℝ (Fin d₀)) :
    (eosPreKernelMatrix C X).PosSemidef := by
  rw [eosPreKernelMatrix_eq_transpose_mul]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hC.conjTranspose_mul_mul_same (Matrix.of fun k i => X i k)

/-- Cauchy--Schwarz inequality for the data-aware pre-activation kernel when $\mathbf{C}$ is
positive semidefinite: $(K^{(1)}(\mathbf{x}, \mathbf{x}'))^2 \le K^{(1)}(\mathbf{x}, \mathbf{x})
K^{(1)}(\mathbf{x}', \mathbf{x}')$. -/
theorem eosPreKernel_sq_le {d₀ : ℕ} {C : Matrix (Fin d₀) (Fin d₀) ℝ}
    (hC : C.PosSemidef) (x x' : EuclideanSpace ℝ (Fin d₀)) :
    eosPreKernel C x x' ^ 2 ≤ eosPreKernel C x x * eosPreKernel C x' x' := by
  let X : Fin 2 → EuclideanSpace ℝ (Fin d₀) := ![x, x']
  have hG : (eosPreKernelMatrix C X).PosSemidef := posSemidef_eosPreKernelMatrix hC X
  have hcs := hG.normSq_le 0 1
  simpa only [RCLike.normSq_eq_def', RCLike.re_to_real, Real.norm_eq_abs, sq_abs,
    eosPreKernelMatrix_apply, X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    using hcs

/-- Data-aware $\mathrm{erf}$ post-activation kernel
$Q^{(1)}(\mathbf{x}, \mathbf{x}') = \sigma_a^2 \kappa_{\mathrm{erf}}(K^{(1)}(\mathbf{x},
\mathbf{x}), K^{(1)}(\mathbf{x}', \mathbf{x}'), K^{(1)}(\mathbf{x}, \mathbf{x}'))$. -/
def eosPostKernel {d₀ : ℕ} (σ_a : ℝ) (C : Matrix (Fin d₀) (Fin d₀) ℝ)
    (x x' : EuclideanSpace ℝ (Fin d₀)) : ℝ :=
  σ_a ^ 2 * ProbabilityTheory.erfActivationKernel
    (eosPreKernel C x x) (eosPreKernel C x' x') (eosPreKernel C x x')

theorem eosPostKernel_def {d₀ : ℕ} (σ_a : ℝ) (C : Matrix (Fin d₀) (Fin d₀) ℝ)
    (x x' : EuclideanSpace ℝ (Fin d₀)) :
    eosPostKernel σ_a C x x' =
      σ_a ^ 2 * ProbabilityTheory.erfActivationKernel
        (eosPreKernel C x x) (eosPreKernel C x' x') (eosPreKernel C x x') :=
  rfl

theorem eosPostKernel_comm {d₀ : ℕ} (σ_a : ℝ) {C : Matrix (Fin d₀) (Fin d₀) ℝ}
    (hC : C.IsSymm) (x x' : EuclideanSpace ℝ (Fin d₀)) :
    eosPostKernel σ_a C x x' = eosPostKernel σ_a C x' x := by
  rw [eosPostKernel_def, eosPostKernel_def, eosPreKernel_comm hC x x',
    ProbabilityTheory.erfActivationKernel_comm]

/-- Data-aware $\mathrm{erf}$ post-activation kernel matrix
$\mathbf{Q}^{(1)} \in \mathbb{R}^{N \times N}$. -/
def eosPostKernelMatrix {d₀ N : ℕ} (σ_a : ℝ) (C : Matrix (Fin d₀) (Fin d₀) ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d₀)) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => eosPostKernel σ_a C (X i) (X j)

@[simp]
theorem eosPostKernelMatrix_apply {d₀ N : ℕ} (σ_a : ℝ) (C : Matrix (Fin d₀) (Fin d₀) ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d₀)) (i j : Fin N) :
    eosPostKernelMatrix σ_a C X i j = eosPostKernel σ_a C (X i) (X j) :=
  rfl

theorem isSymm_eosPostKernelMatrix {d₀ N : ℕ} (σ_a : ℝ)
    {C : Matrix (Fin d₀) (Fin d₀) ℝ} (hC : C.IsSymm)
    (X : Fin N → EuclideanSpace ℝ (Fin d₀)) :
    (eosPostKernelMatrix σ_a C X).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, eosPostKernelMatrix_apply]
  exact eosPostKernel_comm σ_a hC (X j) (X i)

theorem isHermitian_eosPostKernelMatrix {d₀ N : ℕ} (σ_a : ℝ)
    {C : Matrix (Fin d₀) (Fin d₀) ℝ} (hC : C.IsSymm)
    (X : Fin N → EuclideanSpace ℝ (Fin d₀)) :
    (eosPostKernelMatrix σ_a C X).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_eosPostKernelMatrix σ_a hC X)

/-- If $\mathbf{C}$ is positive semidefinite, then the data-aware $\mathrm{erf}$ post-activation
kernel matrix $\mathbf{Q}^{(1)}$ is positive semidefinite. -/
theorem posSemidef_eosPostKernelMatrix {d₀ N : ℕ} (σ_a : ℝ)
    {C : Matrix (Fin d₀) (Fin d₀) ℝ} (hC : C.PosSemidef)
    (X : Fin N → EuclideanSpace ℝ (Fin d₀)) :
    (eosPostKernelMatrix σ_a C X).PosSemidef := by
  have hK : (eosPreKernelMatrix C X).PosSemidef := posSemidef_eosPreKernelMatrix hC X
  have hM : (Matrix.of fun i j =>
      ProbabilityTheory.erfActivationKernel
        (eosPreKernelMatrix C X i i) (eosPreKernelMatrix C X j j)
        (eosPreKernelMatrix C X i j)).PosSemidef :=
    ProbabilityTheory.posSemidef_erfActivationKernel_matrix hK
  have heq : eosPostKernelMatrix σ_a C X =
      (σ_a ^ 2) • Matrix.of fun i j =>
        ProbabilityTheory.erfActivationKernel
          (eosPreKernelMatrix C X i i) (eosPreKernelMatrix C X j j)
          (eosPreKernelMatrix C X i j) := by
    ext i j
    simp [eosPostKernel_def]
  rw [heq]
  exact hM.smul (sq_nonneg σ_a)

/-- For $\mathbf{C} \succeq 0$ and $\sigma > 0$, the regularized post-activation kernel matrix
$\mathbf{Q}^{(1)} + \sigma^2 \mathbf{I}_N$ is strictly positive definite. -/
theorem posDef_eosPostKernelMatrix_add_ridge {d₀ N : ℕ} (σ_a : ℝ) {σ : ℝ}
    {C : Matrix (Fin d₀) (Fin d₀) ℝ} (hC : C.PosSemidef) (hσ : 0 < σ)
    (X : Fin N → EuclideanSpace ℝ (Fin d₀)) :
    (eosPostKernelMatrix σ_a C X + (σ ^ 2) • (1 : Matrix (Fin N) (Fin N) ℝ)).PosDef :=
  Matrix.PosDef.posSemidef_add (posSemidef_eosPostKernelMatrix σ_a hC X)
    (Matrix.PosDef.one.smul (sq_pos_of_pos hσ))

/-- For $\mathbf{C} \succeq 0$ and $\sigma > 0$, the regularized post-activation kernel matrix
$\mathbf{Q}^{(1)} + \sigma^2 \mathbf{I}_N$ is invertible (`IsUnit`). -/
theorem isUnit_eosPostKernelMatrix_add_ridge {d₀ N : ℕ} (σ_a : ℝ) {σ : ℝ}
    {C : Matrix (Fin d₀) (Fin d₀) ℝ} (hC : C.PosSemidef) (hσ : 0 < σ)
    (X : Fin N → EuclideanSpace ℝ (Fin d₀)) :
    IsUnit (eosPostKernelMatrix σ_a C X + (σ ^ 2) • (1 : Matrix (Fin N) (Fin N) ℝ)) :=
  (posDef_eosPostKernelMatrix_add_ridge σ_a hC hσ X).isUnit

/-! ### EoS Predictor and Backpropagated Matrix -/

/-- EoS kernel ridge regression predictor
$\overline{\mathbf{f}} = \mathbf{Q}^{(1)} (\mathbf{Q}^{(1)} + \sigma^2 \mathbf{I}_N)^{-1}
\mathbf{y}$. -/
def eosPredictor {d₀ N : ℕ} (σ_a σ : ℝ) (C : Matrix (Fin d₀) (Fin d₀) ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d₀)) (y : Fin N → ℝ) : Fin N → ℝ :=
  (eosPostKernelMatrix σ_a C X *
    (eosPostKernelMatrix σ_a C X + (σ ^ 2) • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹).mulVec y

theorem eosPredictor_def {d₀ N : ℕ} (σ_a σ : ℝ) (C : Matrix (Fin d₀) (Fin d₀) ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d₀)) (y : Fin N → ℝ) :
    eosPredictor σ_a σ C X y =
      (eosPostKernelMatrix σ_a C X *
        (eosPostKernelMatrix σ_a C X + (σ ^ 2) • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹).mulVec y :=
  rfl

/-- Backpropagated matrix
$\mathbf{A}^{(1)} = -\sigma^{-4}(\mathbf{y} - \overline{\mathbf{f}})
(\mathbf{y} - \overline{\mathbf{f}})^\top + (\mathbf{Q}^{(1)} + \sigma^2 \mathbf{I}_N)^{-1}$. -/
def eosMatrixA {d₀ N : ℕ} (σ_a σ : ℝ) (C : Matrix (Fin d₀) (Fin d₀) ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d₀)) (y : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  -((1 / σ ^ 4) • Matrix.vecMulVec (y - eosPredictor σ_a σ C X y)
      (y - eosPredictor σ_a σ C X y)) +
    (eosPostKernelMatrix σ_a C X + (σ ^ 2) • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹

theorem eosMatrixA_def {d₀ N : ℕ} (σ_a σ : ℝ) (C : Matrix (Fin d₀) (Fin d₀) ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d₀)) (y : Fin N → ℝ) :
    eosMatrixA σ_a σ C X y =
      -((1 / σ ^ 4) • Matrix.vecMulVec (y - eosPredictor σ_a σ C X y)
          (y - eosPredictor σ_a σ C X y)) +
        (eosPostKernelMatrix σ_a C X + (σ ^ 2) • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ :=
  rfl

/-- Kernel ridge regression residual identity
$\mathbf{y} - \overline{\mathbf{f}} = \sigma^2 (\mathbf{Q}^{(1)} + \sigma^2 \mathbf{I}_N)^{-1}
\mathbf{y}$ for $\mathbf{C} \succeq 0$ and $\sigma > 0$. -/
theorem sub_eosPredictor_eq {d₀ N : ℕ} (σ_a : ℝ) {σ : ℝ}
    {C : Matrix (Fin d₀) (Fin d₀) ℝ} (hC : C.PosSemidef) (hσ : 0 < σ)
    (X : Fin N → EuclideanSpace ℝ (Fin d₀)) (y : Fin N → ℝ) :
    y - eosPredictor σ_a σ C X y =
      (σ ^ 2) • (eosPostKernelMatrix σ_a C X +
        (σ ^ 2) • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹.mulVec y := by
  let Q := eosPostKernelMatrix σ_a C X
  let M := Q + (σ ^ 2) • (1 : Matrix (Fin N) (Fin N) ℝ)
  have hM : IsUnit M.det :=
    (Matrix.isUnit_iff_isUnit_det M).mp (isUnit_eosPostKernelMatrix_add_ridge σ_a hC hσ X)
  have hQ : Q = M - (σ ^ 2) • (1 : Matrix (Fin N) (Fin N) ℝ) := by simp [M]
  have hmul : Q * M⁻¹ = (1 : Matrix (Fin N) (Fin N) ℝ) - (σ ^ 2) • M⁻¹ := by
    rw [hQ, Matrix.sub_mul, Matrix.mul_nonsing_inv M hM, Matrix.smul_mul, Matrix.one_mul]
  rw [eosPredictor_def]
  change y - (Q * M⁻¹).mulVec y = (σ ^ 2) • M⁻¹.mulVec y
  rw [hmul, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, sub_sub_cancel]

private lemma isSymm_vecMulVec_self {N : ℕ} (r : Fin N → ℝ) :
    (Matrix.vecMulVec r r).IsSymm := by
  ext i j
  simp [Matrix.vecMulVec_apply, mul_comm]

theorem isSymm_eosMatrixA {d₀ N : ℕ} (σ_a σ : ℝ)
    {C : Matrix (Fin d₀) (Fin d₀) ℝ} (hC : C.IsSymm)
    (X : Fin N → EuclideanSpace ℝ (Fin d₀)) (y : Fin N → ℝ) :
    (eosMatrixA σ_a σ C X y).IsSymm := by
  have hQ : (eosPostKernelMatrix σ_a C X).IsSymm := isSymm_eosPostKernelMatrix σ_a hC X
  have hM : (eosPostKernelMatrix σ_a C X + (σ ^ 2) • (1 : Matrix (Fin N) (Fin N) ℝ)).IsSymm :=
    hQ.add (Matrix.isSymm_one.smul (σ ^ 2))
  rw [eosMatrixA_def]
  exact ((isSymm_vecMulVec_self _).smul (1 / σ ^ 4)).neg.add hM.inv

theorem isHermitian_eosMatrixA {d₀ N : ℕ} (σ_a σ : ℝ)
    {C : Matrix (Fin d₀) (Fin d₀) ℝ} (hC : C.IsSymm)
    (X : Fin N → EuclideanSpace ℝ (Fin d₀)) (y : Fin N → ℝ) :
    (eosMatrixA σ_a σ C X y).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_eosMatrixA σ_a σ hC X y)

/-! ### Exact Partial Derivative $\partial_{C_{ab}} \mathbf{Q}^{(1)}$ -/

/-- Standard matrix unit $\mathbf{E}_{ab} \in \mathbb{R}^{d_0 \times d_0}$ with $1$ at entry
$(a, b)$ and $0$ elsewhere. -/
def basisMatrixSingle {d₀ : ℕ} (a b : Fin d₀) : Matrix (Fin d₀) (Fin d₀) ℝ :=
  Matrix.of fun i j => if i = a ∧ j = b then 1 else 0

@[simp]
theorem basisMatrixSingle_apply {d₀ : ℕ} (a b i j : Fin d₀) :
    basisMatrixSingle a b i j = if i = a ∧ j = b then 1 else 0 :=
  rfl

@[simp]
theorem eosPreKernel_basisMatrixSingle {d₀ : ℕ} (a b : Fin d₀)
    (x x' : EuclideanSpace ℝ (Fin d₀)) :
    eosPreKernel (basisMatrixSingle a b) x x' = x a * x' b := by
  simp only [eosPreKernel_def, dotProduct, Matrix.mulVec, basisMatrixSingle_apply]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro j _ hj
      simp [hj]
    · intro hb
      exact absurd (Finset.mem_univ b) hb
  · intro i _ hi
    simp [hi]
  · intro ha
    exact absurd (Finset.mem_univ a) ha

theorem eosPreKernel_add_smul_basisMatrixSingle {d₀ : ℕ}
    (C : Matrix (Fin d₀) (Fin d₀) ℝ) (a b : Fin d₀)
    (x x' : EuclideanSpace ℝ (Fin d₀)) (t : ℝ) :
    eosPreKernel (C + t • basisMatrixSingle a b) x x' =
      eosPreKernel C x x' + t * (x a * x' b) := by
  rw [eosPreKernel_add_matrix, eosPreKernel_smul_matrix, eosPreKernel_basisMatrixSingle]

/-- Closed-form partial derivative $\partial_{C_{ab}} Q^{(1)}(\mathbf{x}, \mathbf{x}')$:
$$\sigma_a^2 \kappa_{\mathrm{erf}'}(u, v, c)\left(x_a x'_b - \frac{c \, x_a x_b}{1 + 2u} -
\frac{c \, x'_a x'_b}{1 + 2v}\right),$$
where $u = K^{(1)}(\mathbf{x}, \mathbf{x})$, $v = K^{(1)}(\mathbf{x}', \mathbf{x}')$, and
$c = K^{(1)}(\mathbf{x}, \mathbf{x}')$. -/
def eosDerivPostKernelEntry {d₀ : ℕ} (σ_a : ℝ) (C : Matrix (Fin d₀) (Fin d₀) ℝ)
    (x x' : EuclideanSpace ℝ (Fin d₀)) (a b : Fin d₀) : ℝ :=
  σ_a ^ 2 * ProbabilityTheory.erfDerivActivationKernel
      (eosPreKernel C x x) (eosPreKernel C x' x') (eosPreKernel C x x') *
    (x a * x' b - eosPreKernel C x x' * (x a * x b) / (1 + 2 * eosPreKernel C x x) -
      eosPreKernel C x x' * (x' a * x' b) / (1 + 2 * eosPreKernel C x' x'))

theorem eosDerivPostKernelEntry_def {d₀ : ℕ} (σ_a : ℝ) (C : Matrix (Fin d₀) (Fin d₀) ℝ)
    (x x' : EuclideanSpace ℝ (Fin d₀)) (a b : Fin d₀) :
    eosDerivPostKernelEntry σ_a C x x' a b =
      σ_a ^ 2 * ProbabilityTheory.erfDerivActivationKernel
          (eosPreKernel C x x) (eosPreKernel C x' x') (eosPreKernel C x x') *
        (x a * x' b - eosPreKernel C x x' * (x a * x b) / (1 + 2 * eosPreKernel C x x) -
          eosPreKernel C x x' * (x' a * x' b) / (1 + 2 * eosPreKernel C x' x')) :=
  rfl

private lemma hasDerivAt_erfActivationKernel_linear (σ_a u₀ v₀ c₀ u' v' c' : ℝ)
    (hu₀ : 0 ≤ u₀) (hv₀ : 0 ≤ v₀) (hc₀ : c₀ ^ 2 ≤ u₀ * v₀) :
    HasDerivAt
      (fun t : ℝ => σ_a ^ 2 * ProbabilityTheory.erfActivationKernel
        (u₀ + t * u') (v₀ + t * v') (c₀ + t * c'))
      (σ_a ^ 2 * ProbabilityTheory.erfDerivActivationKernel u₀ v₀ c₀ *
        (c' - c₀ * u' / (1 + 2 * u₀) - c₀ * v' / (1 + 2 * v₀))) 0 := by
  have hu : HasDerivAt (fun t : ℝ => u₀ + t * u') u' 0 := by
    simpa only [one_mul] using ((hasDerivAt_id' (0 : ℝ)).mul_const u').const_add u₀
  have hv : HasDerivAt (fun t : ℝ => v₀ + t * v') v' 0 := by
    simpa only [one_mul] using ((hasDerivAt_id' (0 : ℝ)).mul_const v').const_add v₀
  have hc : HasDerivAt (fun t : ℝ => c₀ + t * c') c' 0 := by
    simpa only [one_mul] using ((hasDerivAt_id' (0 : ℝ)).mul_const c').const_add c₀
  have h1u : HasDerivAt (fun t : ℝ => 1 + 2 * (u₀ + t * u')) (2 * u') 0 :=
    (hu.const_mul 2).const_add 1
  have h1v : HasDerivAt (fun t : ℝ => 1 + 2 * (v₀ + t * v')) (2 * v') 0 :=
    (hv.const_mul 2).const_add 1
  have h1u0_pos : 0 < 1 + 2 * u₀ := by linarith
  have h1v0_pos : 0 < 1 + 2 * v₀ := by linarith
  have h1u_ne : 1 + 2 * (u₀ + 0 * u') ≠ 0 := by simpa using h1u0_pos.ne'
  have h1v_ne : 1 + 2 * (v₀ + 0 * v') ≠ 0 := by simpa using h1v0_pos.ne'
  have hp := h1u.sqrt h1u_ne
  have hq := h1v.sqrt h1v_ne
  have hD := hp.mul hq
  have hnum : HasDerivAt (fun t : ℝ => 2 * (c₀ + t * c')) (2 * c') 0 := hc.const_mul 2
  set sU := Real.sqrt (1 + 2 * u₀)
  set sV := Real.sqrt (1 + 2 * v₀)
  have hsU_pos : 0 < sU := Real.sqrt_pos.2 h1u0_pos
  have hsV_pos : 0 < sV := Real.sqrt_pos.2 h1v0_pos
  have hD0_pos : 0 < sU * sV := mul_pos hsU_pos hsV_pos
  have hD0_ne : Real.sqrt (1 + 2 * (u₀ + 0 * u')) * Real.sqrt (1 + 2 * (v₀ + 0 * v')) ≠ 0 := by
    simpa [sU, sV] using hD0_pos.ne'
  have hz := hnum.div hD hD0_ne
  have hΔ : 1 ≤ (1 + 2 * u₀) * (1 + 2 * v₀) - 4 * c₀ ^ 2 := by nlinarith
  have hΔ_pos : 0 < (1 + 2 * u₀) * (1 + 2 * v₀) - 4 * c₀ ^ 2 := by linarith
  have hD0_sq : (sU * sV) ^ 2 = (1 + 2 * u₀) * (1 + 2 * v₀) := by
    rw [mul_pow, Real.sq_sqrt h1u0_pos.le, Real.sq_sqrt h1v0_pos.le]
  set z₀ := 2 * (c₀ + 0 * c') /
    (Real.sqrt (1 + 2 * (u₀ + 0 * u')) * Real.sqrt (1 + 2 * (v₀ + 0 * v')))
  have hz₀_eq : z₀ = 2 * c₀ / (sU * sV) := by simp [z₀, sU, sV]
  have hz_sq : z₀ ^ 2 < 1 := by
    rw [hz₀_eq, div_pow, div_lt_one (sq_pos_of_pos hD0_pos), hD0_sq]
    linarith
  have hz_ne_neg1 : z₀ ≠ -1 := by
    rintro h
    rw [h] at hz_sq
    norm_num at hz_sq
  have hz_ne_one : z₀ ≠ 1 := by
    rintro h
    rw [h] at hz_sq
    norm_num at hz_sq
  have hasin := ((Real.hasDerivAt_arcsin hz_ne_neg1 hz_ne_one).comp 0 hz).const_mul
    (σ_a ^ 2 * (2 / Real.pi))
  have hfun_eq :
      (fun t : ℝ => σ_a ^ 2 * ProbabilityTheory.erfActivationKernel
        (u₀ + t * u') (v₀ + t * v') (c₀ + t * c')) =
      (fun t : ℝ => (σ_a ^ 2 * (2 / Real.pi)) *
        (Real.arcsin ∘ ((fun t : ℝ => 2 * (c₀ + t * c')) /
          ((fun t : ℝ => Real.sqrt (1 + 2 * (u₀ + t * u'))) *
            (fun t : ℝ => Real.sqrt (1 + 2 * (v₀ + t * v')))))) t) := by
    ext t
    simp only [ProbabilityTheory.erfActivationKernel_def, Function.comp_apply,
      Pi.div_apply, Pi.mul_apply, mul_assoc]
  have hasin' := hasin.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq hfun_eq)
  convert hasin' using 1
  have h1mz :
      1 - z₀ ^ 2 = ((1 + 2 * u₀) * (1 + 2 * v₀) - 4 * c₀ ^ 2) / (sU * sV) ^ 2 := by
    rw [hz₀_eq, div_pow, one_sub_div (sq_pos_of_pos hD0_pos).ne', hD0_sq]
    ring
  have hsqrt_1mz :
      Real.sqrt (1 - z₀ ^ 2) =
        Real.sqrt ((1 + 2 * u₀) * (1 + 2 * v₀) - 4 * c₀ ^ 2) / (sU * sV) := by
    rw [h1mz, Real.sqrt_div hΔ_pos.le, Real.sqrt_sq hD0_pos.le]
  have hsU_sq : sU * sU = 1 + 2 * u₀ := Real.mul_self_sqrt h1u0_pos.le
  have hsV_sq : sV * sV = 1 + 2 * v₀ := Real.mul_self_sqrt h1v0_pos.le
  have hsΔ_ne : Real.sqrt ((1 + 2 * u₀) * (1 + 2 * v₀) - 4 * c₀ ^ 2) ≠ 0 :=
    (Real.sqrt_pos.2 hΔ_pos).ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  simp only [Pi.mul_apply, zero_mul, add_zero, ProbabilityTheory.erfDerivActivationKernel_def]
  change _ = (σ_a ^ 2 * (2 / Real.pi)) * ((1 / Real.sqrt (1 - z₀ ^ 2)) *
    ((2 * c' * (sU * sV) - 2 * c₀ * (2 * u' / (2 * sU) * sV + sU * (2 * v' / (2 * sV)))) /
      (sU * sV) ^ 2))
  rw [hsqrt_1mz]
  have hsU_ne : sU ≠ 0 := hsU_pos.ne'
  have hsV_ne : sV ≠ 0 := hsV_pos.ne'
  calc
    σ_a ^ 2 * (4 / Real.pi / Real.sqrt ((1 + 2 * u₀) * (1 + 2 * v₀) - 4 * c₀ ^ 2)) *
        (c' - c₀ * u' / (1 + 2 * u₀) - c₀ * v' / (1 + 2 * v₀))
      = σ_a ^ 2 * (4 / Real.pi / Real.sqrt ((1 + 2 * u₀) * (1 + 2 * v₀) - 4 * c₀ ^ 2)) *
          (c' - c₀ * u' / (sU * sU) - c₀ * v' / (sV * sV)) := by
          rw [hsU_sq, hsV_sq]
    _ = (σ_a ^ 2 * (2 / Real.pi)) *
          ((1 / (Real.sqrt ((1 + 2 * u₀) * (1 + 2 * v₀) - 4 * c₀ ^ 2) / (sU * sV))) *
            ((2 * c' * (sU * sV) -
                2 * c₀ * (2 * u' / (2 * sU) * sV + sU * (2 * v' / (2 * sV)))) /
              (sU * sV) ^ 2)) := by
          field_simp [hpi, hsΔ_ne, hsU_ne, hsV_ne]
          ring

/-- Exact directional derivative of $C \mapsto Q^{(1)}(\mathbf{x}, \mathbf{x}')$ along the
coordinate matrix unit $\mathbf{E}_{ab}$ at any positive-semidefinite matrix $\mathbf{C}$. -/
theorem hasDerivAt_eosPostKernel {d₀ : ℕ} (σ_a : ℝ)
    {C : Matrix (Fin d₀) (Fin d₀) ℝ} (hC : C.PosSemidef)
    (x x' : EuclideanSpace ℝ (Fin d₀)) (a b : Fin d₀) :
    HasDerivAt (fun t : ℝ => eosPostKernel σ_a (C + t • basisMatrixSingle a b) x x')
      (eosDerivPostKernelEntry σ_a C x x' a b) 0 := by
  have heq :
      (fun t : ℝ => eosPostKernel σ_a (C + t • basisMatrixSingle a b) x x') =
      (fun t : ℝ => σ_a ^ 2 * ProbabilityTheory.erfActivationKernel
        (eosPreKernel C x x + t * (x a * x b))
        (eosPreKernel C x' x' + t * (x' a * x' b))
        (eosPreKernel C x x' + t * (x a * x' b))) := by
    ext t
    simp only [eosPostKernel_def, eosPreKernel_add_smul_basisMatrixSingle]
  rw [heq, eosDerivPostKernelEntry_def]
  exact hasDerivAt_erfActivationKernel_linear σ_a
    (eosPreKernel C x x) (eosPreKernel C x' x') (eosPreKernel C x x')
    (x a * x b) (x' a * x' b) (x a * x' b)
    (eosPreKernel_self_nonneg hC x) (eosPreKernel_self_nonneg hC x')
    (eosPreKernel_sq_le hC x x')

/-- Entrywise partial derivative matrix $\partial_{C_{ab}} \mathbf{Q}^{(1)} \in
\mathbb{R}^{N \times N}$. -/
def eosDerivPostKernelMatrix {d₀ N : ℕ} (σ_a : ℝ) (C : Matrix (Fin d₀) (Fin d₀) ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d₀)) (a b : Fin d₀) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => eosDerivPostKernelEntry σ_a C (X i) (X j) a b

@[simp]
theorem eosDerivPostKernelMatrix_apply {d₀ N : ℕ} (σ_a : ℝ) (C : Matrix (Fin d₀) (Fin d₀) ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d₀)) (a b : Fin d₀) (i j : Fin N) :
    eosDerivPostKernelMatrix σ_a C X a b i j = eosDerivPostKernelEntry σ_a C (X i) (X j) a b :=
  rfl

theorem transpose_eosDerivPostKernelMatrix {d₀ N : ℕ} (σ_a : ℝ)
    {C : Matrix (Fin d₀) (Fin d₀) ℝ} (hC : C.IsSymm)
    (X : Fin N → EuclideanSpace ℝ (Fin d₀)) (a b : Fin d₀) :
    (eosDerivPostKernelMatrix σ_a C X a b)ᵀ = eosDerivPostKernelMatrix σ_a C X b a := by
  ext i j
  simp only [Matrix.transpose_apply, eosDerivPostKernelMatrix_apply, eosDerivPostKernelEntry_def,
    eosPreKernel_comm hC (X j) (X i), ProbabilityTheory.erfDerivActivationKernel_comm]
  ring

/-! ### Equations of State, NNGP Initialization Match, and Non-Vacuity Witness -/

/-- Right-hand side of the inverse-covariance Equation of State:
$$\frac{d_0}{\sigma_w^2} \mathbf{I}_{d_0} + \frac{1}{d_1} \left(\mathrm{tr}\!\left(\mathbf{A}^{(1)}
\partial_{C_{ab}} \mathbf{Q}^{(1)}\right)\right)_{a, b}.$$ -/
def eosRhsInvCov {d₀ N : ℕ} (σ_w σ_a σ : ℝ) (d₁ : ℕ)
    (X : Fin N → EuclideanSpace ℝ (Fin d₀)) (y : Fin N → ℝ)
    (C : Matrix (Fin d₀) (Fin d₀) ℝ) : Matrix (Fin d₀) (Fin d₀) ℝ :=
  ((d₀ : ℝ) / σ_w ^ 2) • (1 : Matrix (Fin d₀) (Fin d₀) ℝ) +
    (1 / (d₁ : ℝ)) • Matrix.of fun a b =>
      Matrix.trace (eosMatrixA σ_a σ C X y * eosDerivPostKernelMatrix σ_a C X a b)

theorem eosRhsInvCov_def {d₀ N : ℕ} (σ_w σ_a σ : ℝ) (d₁ : ℕ)
    (X : Fin N → EuclideanSpace ℝ (Fin d₀)) (y : Fin N → ℝ)
    (C : Matrix (Fin d₀) (Fin d₀) ℝ) :
    eosRhsInvCov σ_w σ_a σ d₁ X y C =
      ((d₀ : ℝ) / σ_w ^ 2) • (1 : Matrix (Fin d₀) (Fin d₀) ℝ) +
        (1 / (d₁ : ℝ)) • Matrix.of fun a b =>
          Matrix.trace (eosMatrixA σ_a σ C X y * eosDerivPostKernelMatrix σ_a C X a b) :=
  rfl

theorem isSymm_eosRhsInvCov {d₀ N : ℕ} (σ_w σ_a σ : ℝ) (d₁ : ℕ)
    {C : Matrix (Fin d₀) (Fin d₀) ℝ} (hC : C.IsSymm)
    (X : Fin N → EuclideanSpace ℝ (Fin d₀)) (y : Fin N → ℝ) :
    (eosRhsInvCov σ_w σ_a σ d₁ X y C).IsSymm := by
  have hA : (eosMatrixA σ_a σ C X y).IsSymm := isSymm_eosMatrixA σ_a σ hC X y
  have hsymm_mat :
      (Matrix.of fun a b : Fin d₀ =>
        Matrix.trace (eosMatrixA σ_a σ C X y * eosDerivPostKernelMatrix σ_a C X a b)).IsSymm := by
    ext a b
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, hA.eq,
      transpose_eosDerivPostKernelMatrix σ_a hC X b a, Matrix.trace_mul_comm]
  rw [eosRhsInvCov_def]
  exact (Matrix.isSymm_one.smul _).add (hsymm_mat.smul _)

/-- Solution predicate for the two-layer $\mathrm{erf}$ Equations of State: all model/regularization
parameters are non-degenerate ($0 < d_0$, $0 < d_1$, $\sigma_w \ne 0$, $0 < \sigma$), $\mathbf{C}$
is strictly positive definite, and
$\mathbf{C}^{-1} = \frac{d_0}{\sigma_w^2}\mathbf{I}_{d_0} + \frac{1}{d_1}
\left(\mathrm{tr}\!\left(\mathbf{A}^{(1)}\partial_{C_{ab}}\mathbf{Q}^{(1)}\right)\right)_{a,b}$. -/
def IsEoSSolution {d₀ N : ℕ} (σ_w σ_a σ : ℝ) (d₁ : ℕ)
    (X : Fin N → EuclideanSpace ℝ (Fin d₀)) (y : Fin N → ℝ)
    (C : Matrix (Fin d₀) (Fin d₀) ℝ) : Prop :=
  0 < d₀ ∧ 0 < d₁ ∧ σ_w ≠ 0 ∧ 0 < σ ∧ C.PosDef ∧ C⁻¹ = eosRhsInvCov σ_w σ_a σ d₁ X y C

theorem isEoSSolution_def {d₀ N : ℕ} (σ_w σ_a σ : ℝ) (d₁ : ℕ)
    (X : Fin N → EuclideanSpace ℝ (Fin d₀)) (y : Fin N → ℝ)
    (C : Matrix (Fin d₀) (Fin d₀) ℝ) :
    IsEoSSolution σ_w σ_a σ d₁ X y C ↔
      0 < d₀ ∧ 0 < d₁ ∧ σ_w ≠ 0 ∧ 0 < σ ∧ C.PosDef ∧ C⁻¹ = eosRhsInvCov σ_w σ_a σ d₁ X y C :=
  Iff.rfl

theorem isEoSSolution_iff {d₀ N : ℕ} (σ_w σ_a σ : ℝ) (d₁ : ℕ)
    (X : Fin N → EuclideanSpace ℝ (Fin d₀)) (y : Fin N → ℝ)
    (C : Matrix (Fin d₀) (Fin d₀) ℝ) :
    IsEoSSolution σ_w σ_a σ d₁ X y C ↔
      0 < d₀ ∧ 0 < d₁ ∧ σ_w ≠ 0 ∧ 0 < σ ∧ C.PosDef ∧ C⁻¹ = eosRhsInvCov σ_w σ_a σ d₁ X y C :=
  Iff.rfl

theorem IsEoSSolution.d₀_pos {d₀ N : ℕ} {σ_w σ_a σ : ℝ} {d₁ : ℕ}
    {X : Fin N → EuclideanSpace ℝ (Fin d₀)} {y : Fin N → ℝ}
    {C : Matrix (Fin d₀) (Fin d₀) ℝ}
    (h : IsEoSSolution σ_w σ_a σ d₁ X y C) : 0 < d₀ := h.1

theorem IsEoSSolution.d₁_pos {d₀ N : ℕ} {σ_w σ_a σ : ℝ} {d₁ : ℕ}
    {X : Fin N → EuclideanSpace ℝ (Fin d₀)} {y : Fin N → ℝ}
    {C : Matrix (Fin d₀) (Fin d₀) ℝ}
    (h : IsEoSSolution σ_w σ_a σ d₁ X y C) : 0 < d₁ := h.2.1

theorem IsEoSSolution.σ_w_ne_zero {d₀ N : ℕ} {σ_w σ_a σ : ℝ} {d₁ : ℕ}
    {X : Fin N → EuclideanSpace ℝ (Fin d₀)} {y : Fin N → ℝ}
    {C : Matrix (Fin d₀) (Fin d₀) ℝ}
    (h : IsEoSSolution σ_w σ_a σ d₁ X y C) : σ_w ≠ 0 := h.2.2.1

theorem IsEoSSolution.σ_pos {d₀ N : ℕ} {σ_w σ_a σ : ℝ} {d₁ : ℕ}
    {X : Fin N → EuclideanSpace ℝ (Fin d₀)} {y : Fin N → ℝ}
    {C : Matrix (Fin d₀) (Fin d₀) ℝ}
    (h : IsEoSSolution σ_w σ_a σ d₁ X y C) : 0 < σ := h.2.2.2.1

theorem IsEoSSolution.posDef {d₀ N : ℕ} {σ_w σ_a σ : ℝ} {d₁ : ℕ}
    {X : Fin N → EuclideanSpace ℝ (Fin d₀)} {y : Fin N → ℝ}
    {C : Matrix (Fin d₀) (Fin d₀) ℝ}
    (h : IsEoSSolution σ_w σ_a σ d₁ X y C) : C.PosDef := h.2.2.2.2.1

theorem IsEoSSolution.inv_eq_rhs {d₀ N : ℕ} {σ_w σ_a σ : ℝ} {d₁ : ℕ}
    {X : Fin N → EuclideanSpace ℝ (Fin d₀)} {y : Fin N → ℝ}
    {C : Matrix (Fin d₀) (Fin d₀) ℝ}
    (h : IsEoSSolution σ_w σ_a σ d₁ X y C) : C⁻¹ = eosRhsInvCov σ_w σ_a σ d₁ X y C :=
  h.2.2.2.2.2

theorem IsEoSSolution.eq_inv_rhs {d₀ N : ℕ} {σ_w σ_a σ : ℝ} {d₁ : ℕ}
    {X : Fin N → EuclideanSpace ℝ (Fin d₀)} {y : Fin N → ℝ}
    {C : Matrix (Fin d₀) (Fin d₀) ℝ}
    (h : IsEoSSolution σ_w σ_a σ d₁ X y C) :
    C = (eosRhsInvCov σ_w σ_a σ d₁ X y C)⁻¹ := by
  rw [← h.inv_eq_rhs,
    Matrix.nonsing_inv_nonsing_inv C ((Matrix.isUnit_iff_isUnit_det C).mp h.posDef.isUnit)]

/-- NNGP weight covariance initialization $\mathbf{C}_{\mathrm{GP}} =
\frac{\sigma_w^2}{d_0} \mathbf{I}_{d_0}$. -/
def nngpInitCov (σ_w : ℝ) (d₀ : ℕ) : Matrix (Fin d₀) (Fin d₀) ℝ :=
  (σ_w ^ 2 / (d₀ : ℝ)) • (1 : Matrix (Fin d₀) (Fin d₀) ℝ)

theorem nngpInitCov_def (σ_w : ℝ) (d₀ : ℕ) :
    nngpInitCov σ_w d₀ = (σ_w ^ 2 / (d₀ : ℝ)) • (1 : Matrix (Fin d₀) (Fin d₀) ℝ) :=
  rfl

theorem nngpInitCov_posSemidef (σ_w : ℝ) (d₀ : ℕ) :
    (nngpInitCov σ_w d₀).PosSemidef :=
  Matrix.PosSemidef.one.smul (by positivity)

/-- When $0 < d_0$ and $\sigma_w \ne 0$, the NNGP initialization covariance matrix
$\mathbf{C}_{\mathrm{GP}} = \frac{\sigma_w^2}{d_0} \mathbf{I}_{d_0}$ is strictly positive definite.
-/
theorem nngpInitCov_posDef {σ_w : ℝ} {d₀ : ℕ} (hd₀ : 0 < d₀) (hσ : σ_w ≠ 0) :
    (nngpInitCov σ_w d₀).PosDef :=
  Matrix.PosDef.one.smul (div_pos (sq_pos_of_ne_zero hσ) (Nat.cast_pos.mpr hd₀))

private lemma inv_smul_one {n : ℕ} {a b : ℝ} (hab : b * a = 1) :
    (a • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ = b • (1 : Matrix (Fin n) (Fin n) ℝ) :=
  Matrix.inv_eq_left_inv (by rw [smul_mul_smul_comm, mul_one, hab, one_smul])

/-- Inverse of the NNGP initialization covariance matrix:
$\mathbf{C}_{\mathrm{GP}}^{-1} = \frac{d_0}{\sigma_w^2} \mathbf{I}_{d_0}$. -/
theorem nngpInitCov_inv {σ_w : ℝ} {d₀ : ℕ} (hd₀ : 0 < d₀) (hσ : σ_w ≠ 0) :
    (nngpInitCov σ_w d₀)⁻¹ = ((d₀ : ℝ) / σ_w ^ 2) • (1 : Matrix (Fin d₀) (Fin d₀) ℝ) := by
  rw [nngpInitCov_def]
  have hd₀_ne : (d₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd₀.ne'
  have hσ_ne : σ_w ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  exact inv_smul_one (by field_simp [hd₀_ne, hσ_ne])

/-- At $\mathbf{C} = \mathbf{C}_{\mathrm{GP}}$, the EoS pre-activation kernel matches the NNGP
pre-activation kernel $K_{\mathrm{GP}}^{(1)}(\mathbf{x}, \mathbf{x}') =
\frac{\sigma_w^2}{d_0} \langle \mathbf{x}, \mathbf{x}' \rangle$ at $\sigma_b = 0$. -/
theorem eosPreKernel_nngpInitCov (σ_w : ℝ) {d₀ : ℕ}
    (x x' : EuclideanSpace ℝ (Fin d₀)) :
    eosPreKernel (nngpInitCov σ_w d₀) x x' = (σ_w ^ 2 / (d₀ : ℝ)) * ⟪x, x'⟫_ℝ := by
  rw [nngpInitCov_def, eosPreKernel_smul_matrix, eosPreKernel_one]

/-- At $\mathbf{C} = \mathbf{C}_{\mathrm{GP}}$, the EoS post-activation kernel matches the NNGP
$\mathrm{erf}$ post-activation kernel $Q_{\mathrm{GP-Erf}}^{(1)}(\mathbf{x}, \mathbf{x}')$
(scaled by $\sigma_a^2$) at $\sigma_b = 0$. -/
theorem eosPostKernel_nngpInitCov (σ_w σ_a : ℝ) {d₀ : ℕ}
    (x x' : EuclideanSpace ℝ (Fin d₀)) :
    eosPostKernel σ_a (nngpInitCov σ_w d₀) x x' =
      σ_a ^ 2 * ProbabilityTheory.erfActivationKernel
        ((σ_w ^ 2 / (d₀ : ℝ)) * ⟪x, x⟫_ℝ)
        ((σ_w ^ 2 / (d₀ : ℝ)) * ⟪x', x'⟫_ℝ)
        ((σ_w ^ 2 / (d₀ : ℝ)) * ⟪x, x'⟫_ℝ) := by
  simp only [eosPostKernel_def, eosPreKernel_nngpInitCov]

/-- Ridge-reduced form of `eosMatrixA` for $\mathbf{C} \succeq 0$ and $\sigma > 0$, cancelling the
$\sigma^{-4}$ singularity via $\mathbf{y} - \overline{\mathbf{f}} =
\sigma^2 (\mathbf{Q}^{(1)} + \sigma^2 \mathbf{I}_N)^{-1} \mathbf{y}$. -/
theorem eosMatrixA_eq_of_pos {d₀ N : ℕ} (σ_a : ℝ) {σ : ℝ}
    {C : Matrix (Fin d₀) (Fin d₀) ℝ} (hC : C.PosSemidef) (hσ : 0 < σ)
    (X : Fin N → EuclideanSpace ℝ (Fin d₀)) (y : Fin N → ℝ) :
    let M := eosPostKernelMatrix σ_a C X + (σ ^ 2) • (1 : Matrix (Fin N) (Fin N) ℝ)
    eosMatrixA σ_a σ C X y =
      -(Matrix.vecMulVec (M⁻¹.mulVec y) (M⁻¹.mulVec y)) + M⁻¹ := by
  intro M
  rw [eosMatrixA_def, sub_eosPredictor_eq σ_a hC hσ X y]
  change -((1 / σ ^ 4) • Matrix.vecMulVec ((σ ^ 2) • M⁻¹.mulVec y)
    ((σ ^ 2) • M⁻¹.mulVec y)) + M⁻¹ = _
  have hvec :
      Matrix.vecMulVec ((σ ^ 2) • M⁻¹.mulVec y) ((σ ^ 2) • M⁻¹.mulVec y) =
        (σ ^ 4) • Matrix.vecMulVec (M⁻¹.mulVec y) (M⁻¹.mulVec y) := by
    ext i j
    simp [Matrix.vecMulVec_apply]
    ring
  have hσ4 : σ ^ 4 ≠ 0 := pow_ne_zero 4 hσ.ne'
  rw [hvec, smul_smul, one_div_mul_cancel hσ4, one_smul]

/-- Infinite-width limit $d_1 \to \infty$: for non-degenerate parameters ($0 < d_0$,
$\sigma_w \ne 0$, $0 < \sigma$) and $\mathbf{C} \succeq 0$, the right-hand side of the
inverse-covariance Equation of State converges to $\mathbf{C}_{\mathrm{GP}}^{-1} =
\frac{d_0}{\sigma_w^2} \mathbf{I}_{d_0}$. -/
theorem tendsto_eosRhsInvCov_atTop_nngpInitCov_inv {d₀ N : ℕ} (hd₀ : 0 < d₀)
    {σ_w : ℝ} (hσw : σ_w ≠ 0) (σ_a : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (X : Fin N → EuclideanSpace ℝ (Fin d₀)) (y : Fin N → ℝ)
    {C : Matrix (Fin d₀) (Fin d₀) ℝ} (hC : C.PosSemidef) :
    Filter.Tendsto (fun d₁ : ℕ => eosRhsInvCov σ_w σ_a σ d₁ X y C) Filter.atTop
      (nhds (nngpInitCov σ_w d₀)⁻¹) := by
  have hlim : Filter.Tendsto (fun d₁ : ℕ => 1 / (d₁ : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  let M := eosPostKernelMatrix σ_a C X + (σ ^ 2) • (1 : Matrix (Fin N) (Fin N) ℝ)
  have heq :
      (fun d₁ : ℕ => eosRhsInvCov σ_w σ_a σ d₁ X y C) =
        fun d₁ : ℕ =>
          (nngpInitCov σ_w d₀)⁻¹ +
            (1 / (d₁ : ℝ)) • Matrix.of fun a b =>
              Matrix.trace
                ((-(Matrix.vecMulVec (M⁻¹.mulVec y) (M⁻¹.mulVec y)) + M⁻¹) *
                  eosDerivPostKernelMatrix σ_a C X a b) := by
    ext d₁ a b
    simp only [eosRhsInvCov_def, nngpInitCov_inv hd₀ hσw, eosMatrixA_eq_of_pos σ_a hC hσ X y]
    rfl
  rw [heq]
  simpa only [add_zero] using
    tendsto_const_nhds.add (hlim.zero_smul_const
      (Matrix.of fun a b =>
        Matrix.trace
          ((-(Matrix.vecMulVec (M⁻¹.mulVec y) (M⁻¹.mulVec y)) + M⁻¹) *
            eosDerivPostKernelMatrix σ_a C X a b)))

/-- As hidden width $d_1 \to \infty$, `eosRhsInvCov` converges to
$\frac{d_0}{\sigma_w^2} \mathbf{I}_{d_0}$. -/
theorem tendsto_eosRhsInvCov_atTop {d₀ N : ℕ} (hd₀ : 0 < d₀)
    {σ_w : ℝ} (hσw : σ_w ≠ 0) (σ_a : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (X : Fin N → EuclideanSpace ℝ (Fin d₀)) (y : Fin N → ℝ)
    {C : Matrix (Fin d₀) (Fin d₀) ℝ} (hC : C.PosSemidef) :
    Filter.Tendsto (fun d₁ : ℕ => eosRhsInvCov σ_w σ_a σ d₁ X y C) Filter.atTop
      (nhds (((d₀ : ℝ) / σ_w ^ 2) • (1 : Matrix (Fin d₀) (Fin d₀) ℝ))) := by
  rw [← nngpInitCov_inv hd₀ hσw]
  exact tendsto_eosRhsInvCov_atTop_nngpInitCov_inv hd₀ hσw σ_a hσ X y hC

private def witnessFinTwoX : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[1, 0], !₂[0, 1]]

private lemma witnessFinTwoX_apply (i k : Fin 2) :
    witnessFinTwoX i k = if i = k then 1 else 0 := by
  fin_cases i <;> fin_cases k <;> rfl

private lemma witnessFinTwoX_ofLp_apply (i k : Fin 2) :
    (witnessFinTwoX i).ofLp k = if i = k then 1 else 0 := by
  fin_cases i <;> fin_cases k <;> rfl

private lemma eosPreKernel_witnessFinTwoX (i j : Fin 2) :
    eosPreKernel (nngpInitCov 1 2) (witnessFinTwoX i) (witnessFinTwoX j) =
      if i = j then 1 / 2 else 0 := by
  rw [eosPreKernel_nngpInitCov, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [witnessFinTwoX_apply]

/-- Concrete $2 \times 2$ (`d₀ = 2, N = 2`) non-vacuity witness on orthonormal inputs
$\mathbf{x}_0 = (1, 0)$, $\mathbf{x}_1 = (0, 1)$, labels $\mathbf{y} = (-1, 1)$, and
initialization covariance $\mathbf{C}_0 = \mathbf{C}_{\mathrm{GP}}(1, 2) = \frac{1}{2}\mathbf{I}_2$,
explicitly evaluating $\mathbf{K}^{(1)}$, $\mathbf{Q}^{(1)}$, strict positive definiteness of
$\mathbf{Q}^{(1)} + \sigma^2 \mathbf{I}_2$, $\overline{\mathbf{f}}$, $\mathbf{A}^{(1)}$, and
$\partial_{C_{ab}} \mathbf{Q}^{(1)}$. -/
theorem exists_eos_kernel_and_deriv_witness_fin_two :
    ∃ (X : Fin 2 → EuclideanSpace ℝ (Fin 2)) (y : Fin 2 → ℝ)
      (C₀ : Matrix (Fin 2) (Fin 2) ℝ),
      C₀ = nngpInitCov 1 2 ∧
      C₀.PosDef ∧
      eosPreKernelMatrix C₀ X = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      eosPostKernelMatrix 1 C₀ X = (1 / 3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      (eosPostKernelMatrix 1 C₀ X + ((1 : ℝ) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef ∧
      eosPredictor 1 1 C₀ X y = ![-1 / 4, 1 / 4] ∧
      eosMatrixA 1 1 C₀ X y = Matrix.of ![![3 / 16, 9 / 16], ![9 / 16, 3 / 16]] ∧
      eosDerivPostKernelMatrix 1 C₀ X 0 0 =
        Matrix.of ![![2 / (Real.pi * Real.sqrt 3), 0], ![0, 0]] ∧
      eosDerivPostKernelMatrix 1 C₀ X 0 1 =
        Matrix.of ![![0, 2 / Real.pi], ![0, 0]] := by
  let X : Fin 2 → EuclideanSpace ℝ (Fin 2) := witnessFinTwoX
  let y : Fin 2 → ℝ := ![-1, 1]
  let C₀ : Matrix (Fin 2) (Fin 2) ℝ := nngpInitCov 1 2
  have hC₀_pos : C₀.PosDef := nngpInitCov_posDef (by decide) one_ne_zero
  have hpre : eosPreKernelMatrix C₀ X = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    rw [eosPreKernelMatrix_apply]
    change eosPreKernel (nngpInitCov 1 2) (witnessFinTwoX i) (witnessFinTwoX j) = _
    rw [eosPreKernel_witnessFinTwoX i j]
    simp [Matrix.one_apply]
  have harcsin : Real.arcsin (1 / 2) = Real.pi / 6 := by
    rw [← Real.sin_pi_div_six, Real.arcsin_sin] <;> linarith [Real.pi_pos]
  have herf_half : ProbabilityTheory.erfActivationKernel (1 / 2) (1 / 2) (1 / 2) = 1 / 3 := by
    rw [ProbabilityTheory.erfActivationKernel_self (by norm_num)]
    have harg : 2 * (1 / 2 : ℝ) / (1 + 2 * (1 / 2)) = 1 / 2 := by norm_num
    rw [harg, harcsin]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
    ring
  have hpost : eosPostKernelMatrix 1 C₀ X = (1 / 3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    rw [eosPostKernelMatrix_apply, eosPostKernel_def, one_pow, one_mul]
    change ProbabilityTheory.erfActivationKernel
        (eosPreKernel (nngpInitCov 1 2) (witnessFinTwoX i) (witnessFinTwoX i))
        (eosPreKernel (nngpInitCov 1 2) (witnessFinTwoX j) (witnessFinTwoX j))
        (eosPreKernel (nngpInitCov 1 2) (witnessFinTwoX i) (witnessFinTwoX j)) =
      ((1 / 3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j
    rw [eosPreKernel_witnessFinTwoX i i, eosPreKernel_witnessFinTwoX j j,
      eosPreKernel_witnessFinTwoX i j]
    fin_cases i <;> fin_cases j
    · simpa [one_div] using herf_half
    · simp
    · simp
    · simpa [one_div] using herf_half
  have hridge_pos :
      (eosPostKernelMatrix 1 C₀ X + ((1 : ℝ) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef :=
    posDef_eosPostKernelMatrix_add_ridge 1 hC₀_pos.posSemidef zero_lt_one X
  have hridge_eq :
      eosPostKernelMatrix 1 C₀ X + ((1 : ℝ) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
        (4 / 3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hpost, ← add_smul]
    norm_num
  have hinv_eq :
      (eosPostKernelMatrix 1 C₀ X + ((1 : ℝ) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ =
        (3 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hridge_eq]
    exact inv_smul_one (by norm_num)
  have hpred : eosPredictor 1 1 C₀ X y = ![-1 / 4, 1 / 4] := by
    rw [eosPredictor_def, hinv_eq, hpost, smul_mul_smul_comm, mul_one]
    ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, y] <;>
      norm_num
  have hmatA : eosMatrixA 1 1 C₀ X y = Matrix.of ![![3 / 16, 9 / 16], ![9 / 16, 3 / 16]] := by
    rw [eosMatrixA_def, hpred, hinv_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [y] <;>
      norm_num
  have herfD_diag :
      ProbabilityTheory.erfDerivActivationKernel (1 / 2) (1 / 2) (1 / 2) =
        4 / (Real.pi * Real.sqrt 3) := by
    rw [ProbabilityTheory.erfDerivActivationKernel_self (1 / 2)]
    have h3 : (1 + 4 * (1 / 2 : ℝ)) = 3 := by norm_num
    rw [h3, div_div]
  have herfD_off :
      ProbabilityTheory.erfDerivActivationKernel (1 / 2) (1 / 2) 0 = 2 / Real.pi := by
    rw [ProbabilityTheory.erfDerivActivationKernel_def]
    have hsq : Real.sqrt ((1 + 2 * (1 / 2 : ℝ)) * (1 + 2 * (1 / 2)) - 4 * 0 ^ 2) = 2 := by
      rw [show (1 + 2 * (1 / 2 : ℝ)) * (1 + 2 * (1 / 2)) - 4 * 0 ^ 2 = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [hsq]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
    ring
  have hentry (i j a b : Fin 2) :
      eosDerivPostKernelEntry 1 C₀ (X i) (X j) a b =
        ProbabilityTheory.erfDerivActivationKernel
            (1 / 2) (1 / 2) (if i = j then 1 / 2 else 0) *
          ((if i = a then 1 else 0) * (if j = b then 1 else 0) -
            (if i = j then 1 / 2 else 0) *
              ((if i = a then 1 else 0) * (if i = b then 1 else 0)) / 2 -
            (if i = j then 1 / 2 else 0) *
              ((if j = a then 1 else 0) * (if j = b then 1 else 0)) / 2) := by
    change eosDerivPostKernelEntry 1 (nngpInitCov 1 2)
      (witnessFinTwoX i) (witnessFinTwoX j) a b = _
    rw [eosDerivPostKernelEntry_def, one_pow, one_mul,
      eosPreKernel_witnessFinTwoX i i, eosPreKernel_witnessFinTwoX j j,
      eosPreKernel_witnessFinTwoX i j, witnessFinTwoX_ofLp_apply i a,
      witnessFinTwoX_ofLp_apply j b, witnessFinTwoX_ofLp_apply i b,
      witnessFinTwoX_ofLp_apply j a]
    simp only [↓reduceIte]
    norm_num
  have hderiv00 :
      eosDerivPostKernelMatrix 1 C₀ X 0 0 =
        Matrix.of ![![2 / (Real.pi * Real.sqrt 3), 0], ![0, 0]] := by
    ext i j
    rw [eosDerivPostKernelMatrix_apply, hentry]
    fin_cases i <;> fin_cases j
    · change _ = 2 / (Real.pi * Real.sqrt 3)
      simp only [Fin.zero_eta, ↓reduceIte, herfD_diag]
      ring
    · simp
    · simp
    · simp
  have hderiv01 :
      eosDerivPostKernelMatrix 1 C₀ X 0 1 =
        Matrix.of ![![0, 2 / Real.pi], ![0, 0]] := by
    ext i j
    rw [eosDerivPostKernelMatrix_apply, hentry]
    fin_cases i <;> fin_cases j
    · simp
    · change _ = 2 / Real.pi
      simp only [Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, ↓reduceIte, herfD_off]
      ring
    · simp
    · simp
  exact ⟨X, y, C₀, rfl, hC₀_pos, hpre, hpost, hridge_pos, hpred, hmatA, hderiv00, hderiv01⟩

private def antipodalFinTwoX : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[-1, 0], !₂[1, 0]]

private lemma antipodalFinTwoX_zero (i : Fin 2) :
    antipodalFinTwoX i 0 = if i = 0 then -1 else 1 := by
  fin_cases i <;> rfl

private lemma antipodalFinTwoX_one (i : Fin 2) :
    antipodalFinTwoX i 1 = 0 := by
  fin_cases i <;> rfl

private lemma eosPreKernel_antipodalFinTwoX (c : ℝ) (i j : Fin 2) :
    eosPreKernel (Matrix.diagonal ![c, (1 / 2 : ℝ)]) (antipodalFinTwoX i) (antipodalFinTwoX j) =
      if i = j then c else -c := by
  rw [eosPreKernel_def]
  fin_cases i <;> fin_cases j <;>
    simp [antipodalFinTwoX, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma eosDerivPostKernelMatrix_antipodalFinTwoX_ne (c : ℝ) {a b : Fin 2}
    (hab : a ≠ 0 ∨ b ≠ 0) :
    eosDerivPostKernelMatrix 1 (Matrix.diagonal ![c, (1 / 2 : ℝ)]) antipodalFinTwoX a b = 0 := by
  ext i j
  rw [eosDerivPostKernelMatrix_apply, eosDerivPostKernelEntry_def]
  have hz :
      antipodalFinTwoX i a * antipodalFinTwoX j b = 0 ∧
      antipodalFinTwoX i a * antipodalFinTwoX i b = 0 ∧
      antipodalFinTwoX j a * antipodalFinTwoX j b = 0 := by
    fin_cases a <;> fin_cases b
    · rcases hab with ha | hb
      · exact absurd rfl ha
      · exact absurd rfl hb
    · simp [antipodalFinTwoX_one]
    · simp [antipodalFinTwoX_one]
    · simp [antipodalFinTwoX_one]
  rw [hz.1, hz.2.1, hz.2.2]
  simp

private lemma eosRhsInvCov_antipodalFinTwoX {c : ℝ} (hc : 0 < c) :
    let C := Matrix.diagonal ![c, (1 / 2 : ℝ)]
    let q := (2 / Real.pi) * Real.arcsin (2 * c / (1 + 2 * c))
    let d := (4 / (Real.pi * Real.sqrt (1 + 4 * c))) * (1 / (1 + 2 * c))
    eosRhsInvCov 1 1 1 2 antipodalFinTwoX ![-1, 1] C =
      Matrix.diagonal ![2 + ((2 * q - 1) / (1 + 2 * q) ^ 2) * d, 2] ∧
      eosMatrixA 1 1 C antipodalFinTwoX ![-1, 1] 0 1 =
        (1 + q + 2 * q ^ 2) / (1 + 2 * q) ^ 2 := by
  intro C q d
  have hC_pos : C.PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro i; fin_cases i <;> simp [hc]
  have hq_nonneg : 0 ≤ q := by
    dsimp only [q]
    exact mul_nonneg (by positivity) (Real.arcsin_nonneg.mpr (by positivity))
  have h12q_pos : 0 < 1 + 2 * q := by linarith
  have h12q_ne : 1 + 2 * q ≠ 0 := h12q_pos.ne'
  have hpost (i j : Fin 2) :
      eosPostKernelMatrix 1 C antipodalFinTwoX i j = if i = j then q else -q := by
    rw [eosPostKernelMatrix_apply, eosPostKernel_def, one_pow, one_mul,
      eosPreKernel_antipodalFinTwoX, eosPreKernel_antipodalFinTwoX, eosPreKernel_antipodalFinTwoX]
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero,
      ↓reduceIte, ProbabilityTheory.erfActivationKernel_neg_right,
      ProbabilityTheory.erfActivationKernel_self hc.le] <;> rfl
  let M : Matrix (Fin 2) (Fin 2) ℝ :=
    eosPostKernelMatrix 1 C antipodalFinTwoX + ((1 : ℝ) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let N_inv : Matrix (Fin 2) (Fin 2) ℝ :=
    (1 / (1 + 2 * q)) • Matrix.of ![![1 + q, q], ![q, 1 + q]]
  have hM_mul : N_inv * M = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [N_inv, M, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.add_apply, hpost,
        one_pow, one_smul, Matrix.one_apply, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero,
        ↓reduceIte, smul_eq_mul] <;>
      field_simp [h12q_ne] <;> ring
  have hM_inv : M⁻¹ = N_inv := Matrix.inv_eq_left_inv hM_mul
  have hmv : M⁻¹.mulVec ![-1, 1] = ![-(1 / (1 + 2 * q)), 1 / (1 + 2 * q)] := by
    rw [hM_inv]
    ext i
    fin_cases i <;>
      simp only [N_inv, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.smul_apply,
        Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        smul_eq_mul] <;>
      field_simp [h12q_ne] <;> ring
  have hA_eq := eosMatrixA_eq_of_pos 1 hC_pos.posSemidef zero_lt_one antipodalFinTwoX ![-1, 1]
  have hA00 : eosMatrixA 1 1 C antipodalFinTwoX ![-1, 1] 0 0 =
      (3 * q + 2 * q ^ 2) / (1 + 2 * q) ^ 2 := by
    rw [hA_eq]
    change (-(Matrix.vecMulVec (M⁻¹.mulVec ![-1, 1]) (M⁻¹.mulVec ![-1, 1])) + M⁻¹) 0 0 = _
    rw [hmv, hM_inv]
    simp only [N_inv, Matrix.add_apply, Matrix.neg_apply, Matrix.vecMulVec_apply,
      Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, smul_eq_mul]
    field_simp [h12q_ne]; ring
  have hA11 : eosMatrixA 1 1 C antipodalFinTwoX ![-1, 1] 1 1 =
      (3 * q + 2 * q ^ 2) / (1 + 2 * q) ^ 2 := by
    rw [hA_eq]
    change (-(Matrix.vecMulVec (M⁻¹.mulVec ![-1, 1]) (M⁻¹.mulVec ![-1, 1])) + M⁻¹) 1 1 = _
    rw [hmv, hM_inv]
    simp only [N_inv, Matrix.add_apply, Matrix.neg_apply, Matrix.vecMulVec_apply,
      Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    field_simp [h12q_ne]; ring
  have hA01 : eosMatrixA 1 1 C antipodalFinTwoX ![-1, 1] 0 1 =
      (1 + q + 2 * q ^ 2) / (1 + 2 * q) ^ 2 := by
    rw [hA_eq]
    change (-(Matrix.vecMulVec (M⁻¹.mulVec ![-1, 1]) (M⁻¹.mulVec ![-1, 1])) + M⁻¹) 0 1 = _
    rw [hmv, hM_inv]
    simp only [N_inv, Matrix.add_apply, Matrix.neg_apply, Matrix.vecMulVec_apply,
      Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    field_simp [h12q_ne]; ring
  have hA10 : eosMatrixA 1 1 C antipodalFinTwoX ![-1, 1] 1 0 =
      (1 + q + 2 * q ^ 2) / (1 + 2 * q) ^ 2 := by
    rw [← (isSymm_eosMatrixA 1 1 (Matrix.isSymm_diagonal _) antipodalFinTwoX ![-1, 1]).eq]
    exact hA01
  have hdQ00 (i j : Fin 2) :
      eosDerivPostKernelMatrix 1 C antipodalFinTwoX 0 0 i j = if i = j then d else -d := by
    rw [eosDerivPostKernelMatrix_apply, eosDerivPostKernelEntry_def, one_pow, one_mul,
      eosPreKernel_antipodalFinTwoX, eosPreKernel_antipodalFinTwoX, eosPreKernel_antipodalFinTwoX]
    have h12c : 1 + 2 * c ≠ 0 := by linarith
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, ↓reduceIte,
        antipodalFinTwoX_zero, ProbabilityTheory.erfDerivActivationKernel_neg_right,
        ProbabilityTheory.erfDerivActivationKernel_self, d] <;>
      (rw [div_div]; field_simp [h12c]; ring)
  have htr00 :
      Matrix.trace (eosMatrixA 1 1 C antipodalFinTwoX ![-1, 1] *
        eosDerivPostKernelMatrix 1 C antipodalFinTwoX 0 0) =
      2 * ((2 * q - 1) / (1 + 2 * q) ^ 2) * d := by
    rw [Matrix.trace, Fin.sum_univ_two]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, hA00, hA01, hA10, hA11,
      hdQ00, zero_ne_one, one_ne_zero, ↓reduceIte]
    field_simp [h12q_ne]; ring
  refine ⟨?_, hA01⟩
  ext a b
  rw [eosRhsInvCov_def]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, Nat.cast_ofNat, one_pow,
    div_one, smul_eq_mul]
  fin_cases a <;> fin_cases b
  · simp only [Fin.zero_eta, Matrix.one_apply_eq, Matrix.diagonal_apply_eq, Matrix.cons_val_zero,
      htr00, mul_one]
    ring
  · simp only [Fin.zero_eta, Fin.mk_one]
    rw [show eosDerivPostKernelMatrix 1 C antipodalFinTwoX 0 1 = 0 from
      eosDerivPostKernelMatrix_antipodalFinTwoX_ne c (Or.inr one_ne_zero)]
    simp [zero_ne_one]
  · simp only [Fin.zero_eta, Fin.mk_one]
    rw [show eosDerivPostKernelMatrix 1 C antipodalFinTwoX 1 0 = 0 from
      eosDerivPostKernelMatrix_antipodalFinTwoX_ne c (Or.inl one_ne_zero)]
    simp [one_ne_zero]
  · simp only [Fin.mk_one]
    rw [show eosDerivPostKernelMatrix 1 C antipodalFinTwoX 1 1 = 0 from
      eosDerivPostKernelMatrix_antipodalFinTwoX_ne c (Or.inl one_ne_zero)]
    simp

/-- Concrete two-class, two-dimensional, width-two (`d₀ = 2, N = 2, d₁ = 2`) witness inhabiting
`IsEoSSolution` with antipodal inputs $\mathbf{x}_0 = (-1, 0)$, $\mathbf{x}_1 = (1, 0)$, opposite
labels $\mathbf{y} = (-1, 1)$, nonzero finite-width adaptation matrix $\mathbf{A}^{(1)} \ne 0$,
and strictly positive-definite covariance $\mathbf{C} \ne \mathbf{C}_{\mathrm{GP}}(1, 2)$. -/
theorem exists_eos_solution_witness_fin_two :
    ∃ (X : Fin 2 → EuclideanSpace ℝ (Fin 2)) (y : Fin 2 → ℝ)
      (C : Matrix (Fin 2) (Fin 2) ℝ),
      X 0 ≠ X 1 ∧ y = ![-1, 1] ∧
      IsEoSSolution 1 1 1 2 X y C ∧
      eosMatrixA 1 1 C X y ≠ 0 ∧
      C ≠ nngpInitCov 1 2 := by
  let qf : ℝ → ℝ := fun c => (2 / Real.pi) * Real.arcsin (2 * c / (1 + 2 * c))
  let df : ℝ → ℝ := fun c => (4 / (Real.pi * Real.sqrt (1 + 4 * c))) * (1 / (1 + 2 * c))
  let g : ℝ → ℝ := fun c => 1 / c - (2 + ((2 * qf c - 1) / (1 + 2 * qf c) ^ 2) * df c)
  have hqf_cont : ContinuousOn qf (Set.Icc (1 / 2 : ℝ) 1) := by
    refine continuousOn_const.mul (Real.continuous_arcsin.comp_continuousOn ?_)
    exact (continuousOn_const.mul continuousOn_id).div
      (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
      fun x hx => by linarith [hx.1]
  have hdf_cont : ContinuousOn df (Set.Icc (1 / 2 : ℝ) 1) := by
    refine ((continuousOn_const.div (continuousOn_const.mul
        (Real.continuous_sqrt.comp_continuousOn
          (continuousOn_const.add (continuousOn_const.mul continuousOn_id))))
        fun x hx => mul_ne_zero Real.pi_ne_zero
          (Real.sqrt_ne_zero'.mpr (show 0 < 1 + 4 * x by linarith [hx.1]))).mul
      (continuousOn_const.div (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
        fun x hx => by linarith [hx.1]))
  have hqf_nonneg {x : ℝ} (hx : x ∈ Set.Icc (1 / 2 : ℝ) 1) : 0 ≤ qf x := by
    have hx0 : 0 < x := by linarith [hx.1]
    exact mul_nonneg (by positivity) (Real.arcsin_nonneg.mpr (by positivity))
  have hg_cont : ContinuousOn g (Set.Icc (1 / 2 : ℝ) 1) := by
    refine (continuousOn_const.div continuousOn_id fun x hx =>
      show x ≠ 0 by linarith [hx.1]).sub
      (continuousOn_const.add (((((continuousOn_const.mul hqf_cont).sub continuousOn_const).div
        ((continuousOn_const.add (continuousOn_const.mul hqf_cont)).pow 2)
        fun x hx => pow_ne_zero 2 (show 1 + 2 * qf x ≠ 0 by linarith [hqf_nonneg hx])).mul
        hdf_cont)))
  have harcsin_half : Real.arcsin (1 / 2) = Real.pi / 6 := by
    rw [← Real.sin_pi_div_six, Real.arcsin_sin] <;> linarith [Real.pi_pos]
  have hqf_half : qf (1 / 2) = 1 / 3 := by
    dsimp only [qf]
    rw [show 2 * (1 / 2 : ℝ) / (1 + 2 * (1 / 2)) = 1 / 2 by norm_num, harcsin_half]
    field_simp [Real.pi_ne_zero]; ring
  have hdf_half_pos : 0 < df (1 / 2) := by
    dsimp only [df]
    have hpos : 0 < Real.pi * Real.sqrt (1 + 4 * (1 / 2 : ℝ)) :=
      mul_pos Real.pi_pos (Real.sqrt_pos.mpr (by norm_num))
    positivity
  have hg_half_pos : 0 < g (1 / 2) := by
    dsimp only [g]
    rw [hqf_half]
    have hneg : ((2 * (1 / 3 : ℝ) - 1) / (1 + 2 * (1 / 3)) ^ 2) = -3 / 25 := by norm_num
    rw [hneg]
    linarith
  have hqf_one_bd : 0 ≤ qf 1 ∧ qf 1 ≤ 1 := by
    refine ⟨hqf_nonneg ⟨by norm_num, le_rfl⟩, ?_⟩
    dsimp only [qf]
    have hle : Real.arcsin (2 * (1 : ℝ) / (1 + 2 * 1)) ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
    have hpi : 0 < Real.pi := Real.pi_pos
    calc (2 / Real.pi) * Real.arcsin (2 * (1 : ℝ) / (1 + 2 * 1))
        ≤ (2 / Real.pi) * (Real.pi / 2) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 1 := by field_simp [hpi.ne']
  have hdf_one_bd : 0 ≤ df 1 ∧ df 1 < 1 := by
    dsimp only [df]
    have hsqrt5 : (2 : ℝ) ≤ Real.sqrt (1 + 4 * (1 : ℝ)) := by
      have h4 : (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      rw [h4]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hpi2 : (2 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
    refine ⟨by positivity, ?_⟩
    have hden : (4 : ℝ) < Real.pi * Real.sqrt (1 + 4 * (1 : ℝ)) := by nlinarith
    have h1 : 4 / (Real.pi * Real.sqrt (1 + 4 * (1 : ℝ))) < 1 := (div_lt_one (by linarith)).mpr hden
    nlinarith
  have hg_one_neg : g 1 < 0 := by
    dsimp only [g]
    have h12q_pos : 0 < (1 + 2 * qf 1) ^ 2 := sq_pos_of_pos (by linarith [hqf_one_bd.1])
    have hcoef_ge : -1 ≤ (2 * qf 1 - 1) / (1 + 2 * qf 1) ^ 2 := by
      rw [le_div_iff₀ h12q_pos]
      nlinarith [hqf_one_bd.1, sq_nonneg (qf 1)]
    have hprod_gt : -1 < ((2 * qf 1 - 1) / (1 + 2 * qf 1) ^ 2) * df 1 := by
      rcases le_or_gt 0 ((2 * qf 1 - 1) / (1 + 2 * qf 1) ^ 2) with hnn | hneg
      · linarith [mul_nonneg hnn hdf_one_bd.1]
      · have h1 : ((2 * qf 1 - 1) / (1 + 2 * qf 1) ^ 2) * 1 <
            ((2 * qf 1 - 1) / (1 + 2 * qf 1) ^ 2) * df 1 :=
          mul_lt_mul_of_neg_left hdf_one_bd.2 hneg
        linarith
    have h1div : (1 : ℝ) / 1 = 1 := by norm_num
    linarith
  have hzero_mem : (0 : ℝ) ∈ Set.Icc (g 1) (g (1 / 2)) := ⟨hg_one_neg.le, hg_half_pos.le⟩
  obtain ⟨c, hc_mem, hc_eq⟩ :=
    intermediate_value_Icc' (by norm_num : (1 / 2 : ℝ) ≤ 1) hg_cont hzero_mem
  have hc_pos : 0 < c := by linarith [hc_mem.1]
  have hc_ne_half : c ≠ 1 / 2 := by
    intro h; subst h; linarith [hc_eq, hg_half_pos]
  let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![c, (1 / 2 : ℝ)]
  have hC_pos : C.PosDef := by
    rw [Matrix.posDef_diagonal_iff]; intro i; fin_cases i <;> simp [hc_pos]
  have hC_inv : C⁻¹ = Matrix.diagonal ![1 / c, 2] := by
    refine Matrix.inv_eq_left_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [C, hc_pos.ne']
  obtain ⟨hrhs, hA01⟩ := eosRhsInvCov_antipodalFinTwoX hc_pos
  have h1c_eq : 1 / c = 2 + ((2 * qf c - 1) / (1 + 2 * qf c) ^ 2) * df c := by
    dsimp only [g] at hc_eq; linarith
  have hsol : IsEoSSolution 1 1 1 2 antipodalFinTwoX ![-1, 1] C := by
    refine ⟨by decide, by decide, one_ne_zero, zero_lt_one, hC_pos, ?_⟩
    rw [hC_inv, hrhs]
    congr 1; ext i; fin_cases i
    · exact h1c_eq
    · rfl
  have hA_ne : eosMatrixA 1 1 C antipodalFinTwoX ![-1, 1] ≠ 0 := by
    intro h0
    have h01 : eosMatrixA 1 1 C antipodalFinTwoX ![-1, 1] 0 1 = 0 := by simp [h0]
    rw [hA01] at h01
    have hq_nn : 0 ≤ qf c := hqf_nonneg hc_mem
    have hpos : 0 < (1 + qf c + 2 * qf c ^ 2) / (1 + 2 * qf c) ^ 2 := by positivity
    linarith
  have hC_ne : C ≠ nngpInitCov 1 2 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp only [C, nngpInitCov_def, Matrix.diagonal_apply_eq, Matrix.cons_val_zero,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, one_pow, Nat.cast_ofNat] at h00
    exact hc_ne_half h00
  have hX_ne : antipodalFinTwoX 0 ≠ antipodalFinTwoX 1 := by
    intro h
    have h0 : antipodalFinTwoX 0 0 = antipodalFinTwoX 1 0 := by rw [h]
    simp only [antipodalFinTwoX_zero, ↓reduceIte] at h0
    norm_num at h0
  exact ⟨antipodalFinTwoX, ![-1, 1], C, hX_ne, rfl, hsol, hA_ne, hC_ne⟩

/-- Single-sample witness directly inhabiting `IsEoSSolution` at $d_0 = 1, N = 1, d_1 = 1$. -/
theorem exists_eos_solution_witness :
    ∃ (X : Fin 1 → EuclideanSpace ℝ (Fin 1)) (y : Fin 1 → ℝ)
      (C : Matrix (Fin 1) (Fin 1) ℝ),
      X ≠ 0 ∧ y ≠ 0 ∧ IsEoSSolution 1 1 1 1 X y C := by
  let X : Fin 1 → EuclideanSpace ℝ (Fin 1) := ![!₂[1]]
  let C : Matrix (Fin 1) (Fin 1) ℝ := 1
  let q : ℝ := eosPostKernelMatrix 1 C X 0 0
  let y : Fin 1 → ℝ := ![Real.sqrt (q + 1)]
  have hq_nonneg : 0 ≤ q := by
    rw [show q = eosPostKernelMatrix 1 C X 0 0 from rfl, eosPostKernelMatrix_apply,
      eosPostKernel_def, one_pow, one_mul]
    have hpre : eosPreKernel C (X 0) (X 0) = 1 := by
      rw [eosPreKernel_one, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one]
      simp [X]
    rw [hpre, ProbabilityTheory.erfActivationKernel_self (by norm_num)]
    exact mul_nonneg (by positivity) (Real.arcsin_nonneg.mpr (by norm_num))
  have hq1_pos : 0 < q + 1 := by linarith
  let M : Matrix (Fin 1) (Fin 1) ℝ :=
    eosPostKernelMatrix 1 C X + ((1 : ℝ) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  have hM_eq : M = (q + 1) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp [M, q]
  have hM_inv : M⁻¹ = (q + 1)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [hM_eq]; exact inv_smul_one (inv_mul_cancel₀ hq1_pos.ne')
  have hA_zero : eosMatrixA 1 1 C X y = 0 := by
    rw [eosMatrixA_eq_of_pos 1 Matrix.PosSemidef.one zero_lt_one X y]
    change -(Matrix.vecMulVec (M⁻¹.mulVec y) (M⁻¹.mulVec y)) + M⁻¹ = 0
    ext i j; fin_cases i; fin_cases j
    have hmv : M⁻¹.mulVec y 0 = (q + 1)⁻¹ * Real.sqrt (q + 1) := by
      rw [hM_inv]; simp [Matrix.mulVec, dotProduct, y]
    change -((M⁻¹.mulVec y 0) * (M⁻¹.mulVec y 0)) + M⁻¹ 0 0 = 0
    rw [hmv, hM_inv]
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    rw [show ((q + 1)⁻¹ * Real.sqrt (q + 1)) * ((q + 1)⁻¹ * Real.sqrt (q + 1)) =
        (q + 1)⁻¹ * (q + 1)⁻¹ * (Real.sqrt (q + 1) * Real.sqrt (q + 1)) by ring,
      Real.mul_self_sqrt hq1_pos.le, inv_mul_cancel_right₀ hq1_pos.ne']
    ring
  have hX_ne : X ≠ 0 := by
    intro h; have h0 : X 0 0 = 0 := by simp [h]
    simp [X] at h0
  have hy_ne : y ≠ 0 := by
    intro h; have h0 : y 0 = 0 := congrFun h 0
    simp only [y, Matrix.cons_val_zero] at h0
    linarith [Real.sqrt_pos.mpr hq1_pos]
  refine ⟨X, y, C, hX_ne, hy_ne, Nat.zero_lt_one, Nat.zero_lt_one, one_ne_zero, zero_lt_one,
    Matrix.PosDef.one, ?_⟩
  rw [eosRhsInvCov_def, hA_zero]; ext a b; simp [C]

/-! ### Synthetic Gaussian Mixture Datasets $\mathcal{D}_1(N, d_0)$ and $\mathcal{D}_2(N, d_0)$ -/

/-- Constant vector $a \cdot \mathbf{1}_{d_0} \in \mathbb{R}^{d_0}$ in
`EuclideanSpace ℝ (Fin d₀)`. -/
def constEuclideanVec (d₀ : ℕ) (a : ℝ) : EuclideanSpace ℝ (Fin d₀) :=
  WithLp.toLp 2 (fun _ => a)

@[simp]
theorem constEuclideanVec_apply (d₀ : ℕ) (a : ℝ) (i : Fin d₀) :
    constEuclideanVec d₀ a i = a :=
  rfl

private lemma datasetCov_posSemidef (d₀ : ℕ) :
    ((1 / 4 : ℝ) • (1 : Matrix (Fin d₀) (Fin d₀) ℝ)).PosSemidef :=
  Matrix.PosSemidef.one.smul (by norm_num)

/-- Class mean multipliers $(-2, 2)$ for the balanced two-class dataset $\mathcal{D}_1(N, d_0)$. -/
def datasetD1ClassMean : Fin 2 → ℝ := ![-2, 2]

@[simp]
theorem datasetD1ClassMean_zero : datasetD1ClassMean 0 = -2 := rfl

@[simp]
theorem datasetD1ClassMean_one : datasetD1ClassMean 1 = 2 := rfl

/-- Scalar target labels $(-1, 1)$ for the balanced two-class dataset $\mathcal{D}_1(N, d_0)$. -/
def datasetD1Label : Fin 2 → ℝ := ![-1, 1]

@[simp]
theorem datasetD1Label_zero : datasetD1Label 0 = -1 := rfl

@[simp]
theorem datasetD1Label_one : datasetD1Label 1 = 1 := rfl

/-- Class-$c$ sample distribution $\mathcal{N}(\mu_c \mathbf{1}_{d_0}, \frac{1}{4}\mathbf{I}_{d_0})$
for $\mathcal{D}_1(N, d_0)$ ($c \in \{0, 1\}$). -/
def datasetD1ClassLaw (d₀ : ℕ) (c : Fin 2) :
    MeasureTheory.Measure (EuclideanSpace ℝ (Fin d₀)) :=
  ProbabilityTheory.multivariateGaussian
    (constEuclideanVec d₀ (datasetD1ClassMean c))
    ((1 / 4 : ℝ) • (1 : Matrix (Fin d₀) (Fin d₀) ℝ))

/-- Joint product distribution over $N = 2m$ balanced samples of $\mathcal{D}_1(N, d_0)$. -/
def datasetD1Measure (m d₀ : ℕ) :
    MeasureTheory.Measure (((_ : Fin 2) × Fin m) → EuclideanSpace ℝ (Fin d₀)) :=
  MeasureTheory.Measure.pi fun p => datasetD1ClassLaw d₀ p.1

/-- `datasetD1ClassLaw` is a probability measure on `EuclideanSpace ℝ (Fin d₀)`. -/
instance instIsProbabilityMeasureDatasetD1ClassLaw (d₀ : ℕ) (c : Fin 2) :
    MeasureTheory.IsProbabilityMeasure (datasetD1ClassLaw d₀ c) := by
  rw [datasetD1ClassLaw]
  infer_instance

/-- `datasetD1Measure` is a probability measure over balanced $N = 2m$ two-class samples. -/
instance instIsProbabilityMeasureDatasetD1Measure (m d₀ : ℕ) :
    MeasureTheory.IsProbabilityMeasure (datasetD1Measure m d₀) := by
  rw [datasetD1Measure]
  infer_instance

theorem integral_id_datasetD1ClassLaw (d₀ : ℕ) (c : Fin 2) :
    ∫ x, x ∂(datasetD1ClassLaw d₀ c) = constEuclideanVec d₀ (datasetD1ClassMean c) := by
  rw [datasetD1ClassLaw, ProbabilityTheory.integral_id_multivariateGaussian]

theorem variance_eval_datasetD1ClassLaw (d₀ : ℕ) (c : Fin 2) (i : Fin d₀) :
    ProbabilityTheory.variance (fun x => x i) (datasetD1ClassLaw d₀ c) = 1 / 4 := by
  rw [datasetD1ClassLaw,
    ProbabilityTheory.variance_eval_multivariateGaussian (datasetCov_posSemidef d₀)]
  simp

/-- Class mean multipliers $(-6, -2, 2, 6)$ for the balanced four-class dataset
$\mathcal{D}_2(N, d_0)$. -/
def datasetD2ClassMean : Fin 4 → ℝ := ![-6, -2, 2, 6]

@[simp]
theorem datasetD2ClassMean_zero : datasetD2ClassMean 0 = -6 := rfl

@[simp]
theorem datasetD2ClassMean_one : datasetD2ClassMean 1 = -2 := rfl

@[simp]
theorem datasetD2ClassMean_two : datasetD2ClassMean 2 = 2 := rfl

@[simp]
theorem datasetD2ClassMean_three : datasetD2ClassMean 3 = 6 := rfl

/-- Scalar target labels $(-3, -1, 1, 3)$ for the balanced four-class dataset
$\mathcal{D}_2(N, d_0)$. -/
def datasetD2Label : Fin 4 → ℝ := ![-3, -1, 1, 3]

@[simp]
theorem datasetD2Label_zero : datasetD2Label 0 = -3 := rfl

@[simp]
theorem datasetD2Label_one : datasetD2Label 1 = -1 := rfl

@[simp]
theorem datasetD2Label_two : datasetD2Label 2 = 1 := rfl

@[simp]
theorem datasetD2Label_three : datasetD2Label 3 = 3 := rfl

/-- Class-$c$ sample distribution $\mathcal{N}(\mu_c \mathbf{1}_{d_0}, \frac{1}{4}\mathbf{I}_{d_0})$
for $\mathcal{D}_2(N, d_0)$ ($c \in \{0, 1, 2, 3\}$). -/
def datasetD2ClassLaw (d₀ : ℕ) (c : Fin 4) :
    MeasureTheory.Measure (EuclideanSpace ℝ (Fin d₀)) :=
  ProbabilityTheory.multivariateGaussian
    (constEuclideanVec d₀ (datasetD2ClassMean c))
    ((1 / 4 : ℝ) • (1 : Matrix (Fin d₀) (Fin d₀) ℝ))

/-- Joint product distribution over $N = 4m$ balanced samples of $\mathcal{D}_2(N, d_0)$. -/
def datasetD2Measure (m d₀ : ℕ) :
    MeasureTheory.Measure (((_ : Fin 4) × Fin m) → EuclideanSpace ℝ (Fin d₀)) :=
  MeasureTheory.Measure.pi fun p => datasetD2ClassLaw d₀ p.1

/-- `datasetD2ClassLaw` is a probability measure on `EuclideanSpace ℝ (Fin d₀)`. -/
instance instIsProbabilityMeasureDatasetD2ClassLaw (d₀ : ℕ) (c : Fin 4) :
    MeasureTheory.IsProbabilityMeasure (datasetD2ClassLaw d₀ c) := by
  rw [datasetD2ClassLaw]
  infer_instance

/-- `datasetD2Measure` is a probability measure over balanced $N = 4m$ four-class samples. -/
instance instIsProbabilityMeasureDatasetD2Measure (m d₀ : ℕ) :
    MeasureTheory.IsProbabilityMeasure (datasetD2Measure m d₀) := by
  rw [datasetD2Measure]
  infer_instance

theorem integral_id_datasetD2ClassLaw (d₀ : ℕ) (c : Fin 4) :
    ∫ x, x ∂(datasetD2ClassLaw d₀ c) = constEuclideanVec d₀ (datasetD2ClassMean c) := by
  rw [datasetD2ClassLaw, ProbabilityTheory.integral_id_multivariateGaussian]

theorem variance_eval_datasetD2ClassLaw (d₀ : ℕ) (c : Fin 4) (i : Fin d₀) :
    ProbabilityTheory.variance (fun x => x i) (datasetD2ClassLaw d₀ c) = 1 / 4 := by
  rw [datasetD2ClassLaw,
    ProbabilityTheory.variance_eval_multivariateGaussian (datasetCov_posSemidef d₀)]
  simp

/-- Total sample count $N = 2m$ for balanced two-class datasets $\mathcal{D}_1(N, d_0)$. -/
theorem totalSamples_datasetD1 (m : ℕ) :
    totalSamples (fun _ : Fin 2 => m) = 2 * m := by
  rw [totalSamples_succ, totalSamples_succ, totalSamples_zero]
  omega

/-- Total sample count $N = 4m$ for balanced four-class datasets $\mathcal{D}_2(N, d_0)$. -/
theorem totalSamples_datasetD2 (m : ℕ) :
    totalSamples (fun _ : Fin 4 => m) = 4 * m := by
  rw [totalSamples_succ, totalSamples_succ, totalSamples_succ, totalSamples_succ,
    totalSamples_zero]
  omega

end Papers.arxiv_2406_02105
