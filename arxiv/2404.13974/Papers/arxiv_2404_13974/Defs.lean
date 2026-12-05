module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuelei Lin, Jiamei Dong, Sean Hon, "A
   single-sided all-at-once preconditioning for linear system from a non-local evolutionary
   equation with weakly singular kernels", arXiv:2404.13974 (v1),
   https://arxiv.org/abs/2404.13974. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.DiagDominant
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.GMRES
public import PaperLib.NumericalAnalysis.LinearAlgebra.TauMatrix
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Discretization Operators, $\tau$-Preconditioners, and GMRES Iterates

This module defines the temporal L1 discretization, spatial Riesz fractional difference stencil
axioms, multidimensional Kronecker grid operators, all-at-once linear system, single-sided and
auxiliary two-sided $\tau$-preconditioners, GMRES residual sequences, condition-number upper-bound
function, and block-diagonal solver operators for Xuelei Lin, Jiamei Dong, and Sean Hon, *A
single-sided all-at-once preconditioning for linear system from a non-local evolutionary equation
with weakly singular kernels*, `arXiv:2404.13974v1`, under standard Lean axioms.

## Main declarations

- **Temporal L1 discretization**: `Papers.arxiv_2404_13974.temporalStep`,
  `Papers.arxiv_2404_13974.l1Scale`, `Papers.arxiv_2404_13974.l1Weight`,
  `Papers.arxiv_2404_13974.l1InitWeight`, `Papers.arxiv_2404_13974.temporalToeplitz`.
- **Spatial weights and grid operators**: `Papers.arxiv_2404_13974.spatialStep`,
  `Papers.arxiv_2404_13974.spatialScale`, `Papers.arxiv_2404_13974.propertyOneTerm`,
  `Papers.arxiv_2404_13974.propertyOneInf`, `Papers.arxiv_2404_13974.IsSpatialSchemeWeights`,
  `Papers.arxiv_2404_13974.GridIndex`, `Papers.arxiv_2404_13974.mPrefix`,
  `Papers.arxiv_2404_13974.mSuffix`, `Papers.arxiv_2404_13974.kroneckerInsert`,
  `Papers.arxiv_2404_13974.multiKronecker`, `Papers.arxiv_2404_13974.spatialToeplitz`,
  `Papers.arxiv_2404_13974.spatialMatrix`, `Papers.arxiv_2404_13974.allAtOnceMatrix`.
- **$\tau$-preconditioners, spectral symbols, and GMRES residuals**:
  `Papers.arxiv_2404_13974.multiSineTransform`, `Papers.arxiv_2404_13974.tauSpatialMatrixEta`,
  `Papers.arxiv_2404_13974.tauSpatialMatrix`, `Papers.arxiv_2404_13974.tauDirEigenvalue`,
  `Papers.arxiv_2404_13974.tauLambdaMatrix`, `Papers.arxiv_2404_13974.tauMinBound`,
  `Papers.arxiv_2404_13974.unscaledTauDirEigenvalue`,
  `Papers.arxiv_2404_13974.unscaledTauLambdaMatrix`,
  `Papers.arxiv_2404_13974.unscaledTauMinBound`,
  `Papers.arxiv_2404_13974.tauPreconditionerEta`, `Papers.arxiv_2404_13974.tauPreconditioner`,
  `Papers.arxiv_2404_13974.leftPreconditionerEta`,
  `Papers.arxiv_2404_13974.rightPreconditionerEta`,
  `Papers.arxiv_2404_13974.leftPreconditioner`, `Papers.arxiv_2404_13974.rightPreconditioner`,
  `Papers.arxiv_2404_13974.singleSidedMatrix`, `Papers.arxiv_2404_13974.twoSidedMatrixEta`,
  `Papers.arxiv_2404_13974.twoSidedMatrix`, `Papers.arxiv_2404_13974.singleSidedIterate`,
  `Papers.arxiv_2404_13974.twoSidedIterate`, `Papers.arxiv_2404_13974.singleSidedResidual`,
  `Papers.arxiv_2404_13974.twoSidedResidual`, `Papers.arxiv_2404_13974.condBoundNu`.
- **Fast implementation operators**: `Papers.arxiv_2404_13974.tildeLambdaMatrix`,
  `Papers.arxiv_2404_13974.tildeEigenvalue`, `Papers.arxiv_2404_13974.shiftedTemporalBlock`.

## Source correspondence

- `main.tex` (`arXiv:2404.13974v1`):
  - Section 2.1 (`\label{convlqdra}`, lines 164–176): `temporalStep`, `l1Scale`, `l1Weight`,
    `l1InitWeight`, `temporalToeplitz`.
  - Section 2.2 (`\label{spatialapp}`, lines 178–199): `spatialStep`,
    `propertyOneTerm`, `propertyOneInf`, `IsSpatialSchemeWeights`.
  - Section 2.3 (`\label{aaosystem}`, lines 201–230): `GridIndex`,
    `spatialScale`, `mPrefix`, `mSuffix`, `kroneckerInsert`, `multiKronecker`, `spatialToeplitz`,
    `spatialMatrix`, `allAtOnceMatrix`.
  - Section 3 (`\label{btaudef}`, lines 268–371, 543–570): `multiSineTransform`,
    `tauSpatialMatrixEta`,
    `tauSpatialMatrix`, `tauDirEigenvalue`, `tauLambdaMatrix`, `tauMinBound`,
    `unscaledTauDirEigenvalue`, `unscaledTauLambdaMatrix`, `unscaledTauMinBound`,
    `tauPreconditionerEta`, `tauPreconditioner`, `leftPreconditionerEta`, `rightPreconditionerEta`,
    `leftPreconditioner`, `rightPreconditioner`, `singleSidedMatrix`, `twoSidedMatrixEta`,
    `twoSidedMatrix`, `singleSidedIterate`, `twoSidedIterate`, `singleSidedResidual`,
    `twoSidedResidual`, `condBoundNu`.
  - Section 4 (`\label{btaudiagreform}`, lines 696–736):
    `tildeLambdaMatrix`, `tildeEigenvalue`, `shiftedTemporalBlock`.

## Formalization notes

In `main.tex` (`arXiv:2404.13974v1`) lines 275–277, lines 310–315, and
lines 365–371, the printed formulas for $\lambda_{i,j}$ and $\check{c}$
omit the positive directional diffusion coefficient $c_i$ entering $\mathbf{B}_\tau$ through
$\eta_i = c_i / h_i^{\beta_i}$. Both the diffusion-scaled definitions (`tauDirEigenvalue`,
`tauLambdaMatrix`, `tauMinBound`) and the literal unscaled expressions (`unscaledTauDirEigenvalue`,
`unscaledTauLambdaMatrix`, `unscaledTauMinBound`) are provided here; see
`Papers/arxiv_2404_13974/README.md` (`## Formalization Notes`).
-/

public section

open scoped Kronecker Matrix MatrixOrder

namespace Papers.arxiv_2404_13974

/-! ### 1. Temporal L1 Discretization -/

/-- Uniform temporal step size $\mu = T / N$. -/
noncomputable def temporalStep (T : ℝ) (N : ℕ) : ℝ := T / (N : ℝ)

theorem temporalStep_def (T : ℝ) (N : ℕ) : temporalStep T N = T / (N : ℝ) := by rfl

/-- Scaling factor $[\Gamma(2 - \alpha) \mu^\alpha]^{-1}$ of the temporal L1 Caputo scheme. -/
noncomputable def l1Scale (α T : ℝ) (N : ℕ) : ℝ :=
  (Real.Gamma (2 - α) * (temporalStep T N) ^ α)⁻¹

theorem l1Scale_def (α T : ℝ) (N : ℕ) :
    l1Scale α T N = (Real.Gamma (2 - α) * (temporalStep T N) ^ α)⁻¹ := by rfl

/-- Temporal L1 convolution weights $l_k^{(\alpha)}$ for $k \ge 0$. -/
noncomputable def l1Weight (α T : ℝ) (N : ℕ) : ℕ → ℝ
  | 0 => l1Scale α T N
  | k + 1 => l1Scale α T N *
      (((k + 2 : ℝ) ^ (1 - α)) - 2 * ((k + 1 : ℝ) ^ (1 - α)) + ((k : ℝ) ^ (1 - α)))

@[simp, grind =]
theorem l1Weight_zero (α T : ℝ) (N : ℕ) : l1Weight α T N 0 = l1Scale α T N := by rfl

@[simp, grind =]
theorem l1Weight_succ (α T : ℝ) (N : ℕ) (k : ℕ) :
    l1Weight α T N (k + 1) = l1Scale α T N *
      (((k + 2 : ℝ) ^ (1 - α)) - 2 * ((k + 1 : ℝ) ^ (1 - α)) + ((k : ℝ) ^ (1 - α))) := by rfl

/-- Initial-value weight $l^{(n, \alpha)} = [(n - 1)^{1 - \alpha} - n^{1 - \alpha}]
[\Gamma(2 - \alpha) \mu^\alpha]^{-1}$ of the temporal L1 discretization at time step $n$. -/
noncomputable def l1InitWeight (α T : ℝ) (N : ℕ) (n : ℕ) : ℝ :=
  (((n - 1 : ℕ) : ℝ) ^ (1 - α) - (n : ℝ) ^ (1 - α)) * l1Scale α T N

theorem l1InitWeight_def (α T : ℝ) (N : ℕ) (n : ℕ) :
    l1InitWeight α T N n = (((n - 1 : ℕ) : ℝ) ^ (1 - α) - (n : ℝ) ^ (1 - α)) * l1Scale α T N := by
      rfl

/-- Lower triangular Toeplitz matrix $\mathbf{T} \in \mathbb{R}^{N \times N}$ of the temporal L1
discretization, with first column $(l_0^{(\alpha)}, \dots, l_{N-1}^{(\alpha)})^{\mathrm{T}}$. -/
noncomputable def temporalToeplitz (α T : ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ if j.1 ≤ i.1 then l1Weight α T N (i.1 - j.1) else 0

theorem temporalToeplitz_def (α T : ℝ) (N : ℕ) :
    temporalToeplitz α T N =
      Matrix.of fun i j ↦ if j.1 ≤ i.1 then l1Weight α T N (i.1 - j.1) else 0 := by rfl

@[simp, grind =]
theorem temporalToeplitz_apply (α T : ℝ) (N : ℕ) (i j : Fin N) :
    temporalToeplitz α T N i j = if j.1 ≤ i.1 then l1Weight α T N (i.1 - j.1) else 0 := by rfl

/-- Diagonal entries of `temporalToeplitz α T N` equal $l_0^{(\alpha)}$. -/
theorem temporalToeplitz_diag (α T : ℝ) (N : ℕ) (i : Fin N) :
    temporalToeplitz α T N i i = l1Weight α T N 0 := by simp

/-! ### 2. Spatial Discretization Weights and Multidimensional Grid Operators -/

/-- Uniform spatial step size $h_i = (\hat{a}_i - \check{a}_i) / (m_i + 1)$ along direction $i$. -/
noncomputable def spatialStep (a_lo a_hi : ℝ) (m : ℕ) : ℝ := (a_hi - a_lo) / ((m : ℝ) + 1)

theorem spatialStep_def (a_lo a_hi : ℝ) (m : ℕ) :
    spatialStep a_lo a_hi m = (a_hi - a_lo) / ((m : ℝ) + 1) := by rfl

/-- Directional scaling coefficient $\eta_i = c_i / h_i^{\beta_i}$ in the spatial operator. -/
noncomputable def spatialScale (c a_lo a_hi β : ℝ) (m : ℕ) : ℝ :=
  c / (spatialStep a_lo a_hi m) ^ β

theorem spatialScale_def (c a_lo a_hi β : ℝ) (m : ℕ) :
    spatialScale c a_lo a_hi β m = c / (spatialStep a_lo a_hi m) ^ β := by rfl

/-- Scaled symmetric partial-sum expression $(m + 1)^\beta (w_0 + 2 \sum_{k=1}^{m-1} w_k)$
for Riesz fractional difference stencil weights. -/
noncomputable def propertyOneTerm (β : ℝ) (w : ℕ → ℝ) (m : ℕ+) : ℝ :=
  ((m : ℝ) + 1) ^ β * (w 0 + 2 * ∑ k ∈ Finset.Ico 1 (m : ℕ), w k)

theorem propertyOneTerm_def (β : ℝ) (w : ℕ → ℝ) (m : ℕ+) :
    propertyOneTerm β w m = ((m : ℝ) + 1) ^ β * (w 0 + 2 * ∑ k ∈ Finset.Ico 1 (m : ℕ), w k) := by
      rfl

@[simp, grind =]
theorem propertyOneTerm_one (β : ℝ) (w : ℕ → ℝ) : propertyOneTerm β w 1 = (2 : ℝ) ^ β * w 0 := by
  simp [propertyOneTerm_def]; norm_num

/-- Infimum over all positive grid sizes $m \in \mathbb{N}^+$ of `propertyOneTerm β w m`. -/
noncomputable def propertyOneInf (β : ℝ) (w : ℕ → ℝ) : ℝ := sInf (Set.range (propertyOneTerm β w))

theorem propertyOneInf_def (β : ℝ) (w : ℕ → ℝ) :
    propertyOneInf β w = sInf (Set.range (propertyOneTerm β w)) := by rfl

/-- Structural conditions on spatial fractional-derivative stencil weights $w : \mathbb{N} \to
\mathbb{R}$ of order $\beta$: positive center weight $w_0 > 0$, nonpositive off-center weights
$w_k \le 0$ for $k \ge 1$, strictly positive scaled partial-sum infimum `propertyOneInf β w > 0`,
and off-center monotonicity $w_k \le w_{k+1}$ for $k \ge 1$. -/
class IsSpatialSchemeWeights (β : ℝ) (w : ℕ → ℝ) : Prop where
  /-- Positivity of the center weight $w_0 > 0$. -/
  w_zero_pos : 0 < w 0
  /-- Nonpositivity of off-center weights $w_k \le 0$ for $k \ge 1$. -/
  w_nonpos : ∀ k : ℕ, 1 ≤ k → w k ≤ 0
  /-- Strict positivity of $\inf_{m \ge 1} (m + 1)^\beta (w_0 + 2 \sum_{k=1}^{m-1} w_k)$. -/
  inf_pos : 0 < propertyOneInf β w
  /-- Off-center monotonicity $w_k \le w_{k+1}$ for $k \ge 1$. -/
  mono_from_one : ∀ k : ℕ, 1 ≤ k → w k ≤ w (k + 1)

/-- Multi-index type `(i : Fin d) → Fin (m i)` for interior nodes of a $d$-dimensional mesh. -/
abbrev GridIndex {d : ℕ} (m : Fin d → ℕ) := (i : Fin d) → Fin (m i)

/-- Prefix grid-size product $m_i^- = \prod_{j < i} m_j$. -/
def mPrefix {d : ℕ} (m : Fin d → ℕ) (i : Fin d) : ℕ := ∏ j ∈ Finset.univ.filter (· < i), m j

theorem mPrefix_def {d : ℕ} (m : Fin d → ℕ) (i : Fin d) :
    mPrefix m i = ∏ j ∈ Finset.univ.filter (· < i), m j := by rfl

/-- Suffix grid-size product $m_i^+ = \prod_{j > i} m_j$. -/
def mSuffix {d : ℕ} (m : Fin d → ℕ) (i : Fin d) : ℕ := ∏ j ∈ Finset.univ.filter (i < ·), m j

theorem mSuffix_def {d : ℕ} (m : Fin d → ℕ) (i : Fin d) :
    mSuffix m i = ∏ j ∈ Finset.univ.filter (i < ·), m j := by rfl

/-- Single-direction Kronecker insertion representing $\mathbf{I}_{m_i^-} \otimes \mathbf{W} \otimes
\mathbf{I}_{m_i^+}$ directly on `GridIndex m`. -/
def kroneckerInsert {d : ℕ} {m : Fin d → ℕ} (i : Fin d) (W : Matrix (Fin (m i)) (Fin (m i)) ℝ) :
    Matrix (GridIndex m) (GridIndex m) ℝ :=
  Matrix.of fun x y ↦ if ∀ j : Fin d, j ≠ i → x j = y j then W (x i) (y i) else 0

theorem kroneckerInsert_def {d : ℕ} {m : Fin d → ℕ} (i : Fin d)
    (W : Matrix (Fin (m i)) (Fin (m i)) ℝ) :
    kroneckerInsert i W =
      Matrix.of fun x y ↦ if ∀ j : Fin d, j ≠ i → x j = y j then W (x i) (y i) else 0 := by rfl

@[simp, grind =]
theorem kroneckerInsert_apply {d : ℕ} {m : Fin d → ℕ} (i : Fin d)
    (W : Matrix (Fin (m i)) (Fin (m i)) ℝ) (x y : GridIndex m) :
    kroneckerInsert i W x y = if ∀ j : Fin d, j ≠ i → x j = y j then W (x i) (y i) else 0 := by rfl

/-- Multidimensional Kronecker product $\bigotimes_{i=1}^d \mathbf{M}_i$ on `GridIndex m`. -/
def multiKronecker {d : ℕ} {m : Fin d → ℕ} (M : ∀ i : Fin d, Matrix (Fin (m i)) (Fin (m i)) ℝ) :
    Matrix (GridIndex m) (GridIndex m) ℝ :=
  Matrix.of fun x y ↦ ∏ i : Fin d, M i (x i) (y i)

theorem multiKronecker_def {d : ℕ} {m : Fin d → ℕ}
    (M : ∀ i : Fin d, Matrix (Fin (m i)) (Fin (m i)) ℝ) :
    multiKronecker M = Matrix.of fun x y ↦ ∏ i : Fin d, M i (x i) (y i) := by rfl

@[simp, grind =]
theorem multiKronecker_apply {d : ℕ} {m : Fin d → ℕ}
    (M : ∀ i : Fin d, Matrix (Fin (m i)) (Fin (m i)) ℝ) (x y : GridIndex m) :
    multiKronecker M x y = ∏ i : Fin d, M i (x i) (y i) := by rfl

/-- Symmetric Toeplitz spatial stencil matrix $\mathbf{W}_m^{(\beta)} \in \mathbb{R}^{m \times m}$
generated by $w : \mathbb{N} \to \mathbb{R}$. -/
def spatialToeplitz (m : ℕ) (w : ℕ → ℝ) : Matrix (Fin m) (Fin m) ℝ := Matrix.symmToeplitz m w

theorem spatialToeplitz_def (m : ℕ) (w : ℕ → ℝ) :
    spatialToeplitz m w = Matrix.symmToeplitz m w := by rfl

@[simp, grind =]
theorem spatialToeplitz_apply (m : ℕ) (w : ℕ → ℝ) (i j : Fin m) :
    spatialToeplitz m w i j = w (Int.natAbs ((i.1 : ℤ) - j.1)) := by rfl

/-- Spatial discretization matrix $\mathbf{B} = \sum_{i=1}^d \eta_i \mathbf{I}_{m_i^-} \otimes
\mathbf{W}_{m_i}^{(\beta_i)} \otimes \mathbf{I}_{m_i^+}$. -/
noncomputable def spatialMatrix {d : ℕ} (c a_lo a_hi β : Fin d → ℝ) (w : Fin d → ℕ → ℝ)
    (m : Fin d → ℕ) : Matrix (GridIndex m) (GridIndex m) ℝ :=
  ∑ i : Fin d, spatialScale (c i) (a_lo i) (a_hi i) (β i) (m i) •
    kroneckerInsert i (spatialToeplitz (m i) (w i))

theorem spatialMatrix_def {d : ℕ} (c a_lo a_hi β : Fin d → ℝ) (w : Fin d → ℕ → ℝ) (m : Fin d → ℕ) :
    spatialMatrix c a_lo a_hi β w m =
      ∑ i : Fin d, spatialScale (c i) (a_lo i) (a_hi i) (β i) (m i) •
        kroneckerInsert i (spatialToeplitz (m i) (w i)) := by rfl

/-- All-at-once space-time matrix $\mathbf{A} = \mathbf{B} \otimes \mathbf{I}_N + \mathbf{I}_J
\otimes \mathbf{T}$ on `GridIndex m × Fin N`. -/
noncomputable def allAtOnceMatrix {d : ℕ} (α T : ℝ) (N : ℕ) (c a_lo a_hi β : Fin d → ℝ)
    (w : Fin d → ℕ → ℝ) (m : Fin d → ℕ) :
    Matrix (GridIndex m × Fin N) (GridIndex m × Fin N) ℝ :=
  spatialMatrix c a_lo a_hi β w m ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ) +
    (1 : Matrix (GridIndex m) (GridIndex m) ℝ) ⊗ₖ temporalToeplitz α T N

theorem allAtOnceMatrix_def {d : ℕ} (α T : ℝ) (N : ℕ) (c a_lo a_hi β : Fin d → ℝ)
    (w : Fin d → ℕ → ℝ) (m : Fin d → ℕ) :
    allAtOnceMatrix α T N c a_lo a_hi β w m =
      spatialMatrix c a_lo a_hi β w m ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ) +
        (1 : Matrix (GridIndex m) (GridIndex m) ℝ) ⊗ₖ temporalToeplitz α T N := by rfl

/-! ### 3. $\tau$-Preconditioners, Sine Diagonalization Symbols, and GMRES Iterates -/

/-- Multidimensional Type-I discrete sine transform
$\mathbf{S} = \bigotimes_{i=1}^d \mathbf{S}_{m_i}$ on `GridIndex m`. -/
noncomputable def multiSineTransform {d : ℕ} (m : Fin d → ℕ) :
    Matrix (GridIndex m) (GridIndex m) ℝ :=
  multiKronecker fun i ↦ Matrix.sineTransform (m i)

theorem multiSineTransform_def {d : ℕ} (m : Fin d → ℕ) :
    multiSineTransform m = multiKronecker fun i ↦ Matrix.sineTransform (m i) := by rfl

/-- Parameterized $\tau$-approximation $\mathbf{B}_{\tau, \eta} = \eta \sum_{i=1}^d \eta_i
\mathbf{I}_{m_i^-} \otimes \tau(\mathbf{W}_{m_i}^{(\beta_i)}) \otimes \mathbf{I}_{m_i^+}$. -/
noncomputable def tauSpatialMatrixEta {d : ℕ} (η : ℝ) (c a_lo a_hi β : Fin d → ℝ)
    (w : Fin d → ℕ → ℝ) (m : Fin d → ℕ) : Matrix (GridIndex m) (GridIndex m) ℝ :=
  η • ∑ i : Fin d, spatialScale (c i) (a_lo i) (a_hi i) (β i) (m i) •
    kroneckerInsert i (Matrix.tauMatrix (m i) (w i))

theorem tauSpatialMatrixEta_def {d : ℕ} (η : ℝ) (c a_lo a_hi β : Fin d → ℝ)
    (w : Fin d → ℕ → ℝ) (m : Fin d → ℕ) :
    tauSpatialMatrixEta η c a_lo a_hi β w m =
      η • ∑ i : Fin d, spatialScale (c i) (a_lo i) (a_hi i) (β i) (m i) •
        kroneckerInsert i (Matrix.tauMatrix (m i) (w i)) := by rfl

/-- Spatial $\tau$-approximation matrix $\mathbf{B}_\tau = \mathbf{B}_{\tau, \sqrt{3}/2}$. -/
noncomputable def tauSpatialMatrix {d : ℕ} (c a_lo a_hi β : Fin d → ℝ) (w : Fin d → ℕ → ℝ)
    (m : Fin d → ℕ) : Matrix (GridIndex m) (GridIndex m) ℝ :=
  tauSpatialMatrixEta (Real.sqrt 3 / 2) c a_lo a_hi β w m

theorem tauSpatialMatrix_def {d : ℕ} (c a_lo a_hi β : Fin d → ℝ) (w : Fin d → ℕ → ℝ)
    (m : Fin d → ℕ) :
    tauSpatialMatrix c a_lo a_hi β w m =
      tauSpatialMatrixEta (Real.sqrt 3 / 2) c a_lo a_hi β w m := by rfl

/-- Diffusion-scaled directional $\tau$-eigenvalues $\lambda_{i, j} = \eta_i q_{i, j} =
(c_i / h_i^{\beta_i}) \bigl(w_0^{(\beta_i)} + 2 \sum_{k=1}^{m_i-1} w_k^{(\beta_i)}
\cos(\pi (j + 1) k / (m_i + 1))\bigr)$. -/
noncomputable def tauDirEigenvalue (c a_lo a_hi β : ℝ) (w : ℕ → ℝ) (m : ℕ) : Fin m → ℝ :=
  fun j ↦ spatialScale c a_lo a_hi β m * Matrix.tauEigenvalues m w j

theorem tauDirEigenvalue_def (c a_lo a_hi β : ℝ) (w : ℕ → ℝ) (m : ℕ) :
    tauDirEigenvalue c a_lo a_hi β w m =
      fun j ↦ spatialScale c a_lo a_hi β m * Matrix.tauEigenvalues m w j := by rfl

@[simp, grind =]
theorem tauDirEigenvalue_apply (c a_lo a_hi β : ℝ) (w : ℕ → ℝ) (m : ℕ) (j : Fin m) :
    tauDirEigenvalue c a_lo a_hi β w m j =
      spatialScale c a_lo a_hi β m * Matrix.tauEigenvalues m w j := by rfl

/-- Diagonal matrix $\mathbf{\Lambda} = \sum_{i=1}^d \mathbf{I}_{m_i^-} \otimes \mathbf{\Lambda}_i
\otimes \mathbf{I}_{m_i^+}$ satisfying $\mathbf{B}_\tau = \frac{\sqrt{3}}{2} \mathbf{S}
\mathbf{\Lambda} \mathbf{S}$ for general positive diffusion coefficients $c_i > 0$. -/
noncomputable def tauLambdaMatrix {d : ℕ} (c a_lo a_hi β : Fin d → ℝ) (w : Fin d → ℕ → ℝ)
    (m : Fin d → ℕ) : Matrix (GridIndex m) (GridIndex m) ℝ :=
  ∑ i : Fin d, kroneckerInsert i
    (Matrix.diagonal (tauDirEigenvalue (c i) (a_lo i) (a_hi i) (β i) (w i) (m i)))

theorem tauLambdaMatrix_def {d : ℕ} (c a_lo a_hi β : Fin d → ℝ) (w : Fin d → ℕ → ℝ)
    (m : Fin d → ℕ) :
    tauLambdaMatrix c a_lo a_hi β w m =
      ∑ i : Fin d, kroneckerInsert i
        (Matrix.diagonal (tauDirEigenvalue (c i) (a_lo i) (a_hi i) (β i) (w i) (m i))) := by rfl

/-- Mesh-independent lower bound constant $\check{c} = \frac{\sqrt{3}}{2} \sum_{i=1}^d
\frac{c_i}{(\hat{a}_i - \check{a}_i)^{\beta_i}} \inf_{m \ge 1} (m + 1)^{\beta_i}
(w_0^{(\beta_i)} + 2 \sum_{k=1}^{m-1} w_k^{(\beta_i)})$ for $\lambda_{\min}(\mathbf{B}_\tau)$. -/
noncomputable def tauMinBound {d : ℕ} (c a_lo a_hi β : Fin d → ℝ) (w : Fin d → ℕ → ℝ) : ℝ :=
  (Real.sqrt 3 / 2) * ∑ i : Fin d,
    (c i / (a_hi i - a_lo i) ^ (β i)) * propertyOneInf (β i) (w i)

theorem tauMinBound_def {d : ℕ} (c a_lo a_hi β : Fin d → ℝ) (w : Fin d → ℕ → ℝ) :
    tauMinBound c a_lo a_hi β w =
      (Real.sqrt 3 / 2) * ∑ i : Fin d,
        (c i / (a_hi i - a_lo i) ^ (β i)) * propertyOneInf (β i) (w i) := by rfl

/-- Literal unscaled directional $\tau$-eigenvalue expression $(1 / h_i^{\beta_i}) q_{i, j}$
corresponding to `c_i = 1`. -/
noncomputable def unscaledTauDirEigenvalue (a_lo a_hi β : ℝ) (w : ℕ → ℝ) (m : ℕ) : Fin m → ℝ :=
  tauDirEigenvalue 1 a_lo a_hi β w m

theorem unscaledTauDirEigenvalue_def (a_lo a_hi β : ℝ) (w : ℕ → ℝ) (m : ℕ) :
    unscaledTauDirEigenvalue a_lo a_hi β w m = tauDirEigenvalue 1 a_lo a_hi β w m := by rfl

@[simp, grind =]
theorem unscaledTauDirEigenvalue_apply (a_lo a_hi β : ℝ) (w : ℕ → ℝ) (m : ℕ) (j : Fin m) :
    unscaledTauDirEigenvalue a_lo a_hi β w m j =
      (1 / (spatialStep a_lo a_hi m) ^ β) * Matrix.tauEigenvalues m w j := by rfl

/-- Literal unscaled diagonal matrix $\mathbf{\Lambda}_{\mathrm{unscaled}}$ corresponding to
`c_i = 1`. -/
noncomputable def unscaledTauLambdaMatrix {d : ℕ} (a_lo a_hi β : Fin d → ℝ) (w : Fin d → ℕ → ℝ)
    (m : Fin d → ℕ) : Matrix (GridIndex m) (GridIndex m) ℝ :=
  tauLambdaMatrix (fun _ ↦ 1) a_lo a_hi β w m

theorem unscaledTauLambdaMatrix_def {d : ℕ} (a_lo a_hi β : Fin d → ℝ) (w : Fin d → ℕ → ℝ)
    (m : Fin d → ℕ) :
    unscaledTauLambdaMatrix a_lo a_hi β w m =
      tauLambdaMatrix (fun _ ↦ 1) a_lo a_hi β w m := by rfl

/-- Literal unscaled constant $\check{c}_{\mathrm{unscaled}} = \frac{\sqrt{3}}{2} \sum_{i=1}^d
\frac{1}{(\hat{a}_i - \check{a}_i)^{\beta_i}} \inf_{m \ge 1} (m + 1)^{\beta_i}
(w_0^{(\beta_i)} + 2 \sum_{k=1}^{m-1} w_k^{(\beta_i)})$ corresponding to `c_i = 1`. -/
noncomputable def unscaledTauMinBound {d : ℕ} (a_lo a_hi β : Fin d → ℝ) (w : Fin d → ℕ → ℝ) : ℝ :=
  tauMinBound (fun _ ↦ 1) a_lo a_hi β w

theorem unscaledTauMinBound_def {d : ℕ} (a_lo a_hi β : Fin d → ℝ) (w : Fin d → ℕ → ℝ) :
    unscaledTauMinBound a_lo a_hi β w = tauMinBound (fun _ ↦ 1) a_lo a_hi β w := by rfl

/-- Parameterized single-sided $\tau$-preconditioner $\mathbf{P}_\eta = \mathbf{I}_J \otimes
\mathbf{T} + \mathbf{B}_{\tau, \eta} \otimes \mathbf{I}_N$. -/
noncomputable def tauPreconditionerEta {d : ℕ} (η α T : ℝ) (N : ℕ) (c a_lo a_hi β : Fin d → ℝ)
    (w : Fin d → ℕ → ℝ) (m : Fin d → ℕ) :
    Matrix (GridIndex m × Fin N) (GridIndex m × Fin N) ℝ :=
  (1 : Matrix (GridIndex m) (GridIndex m) ℝ) ⊗ₖ temporalToeplitz α T N +
    tauSpatialMatrixEta η c a_lo a_hi β w m ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)

theorem tauPreconditionerEta_def {d : ℕ} (η α T : ℝ) (N : ℕ) (c a_lo a_hi β : Fin d → ℝ)
    (w : Fin d → ℕ → ℝ) (m : Fin d → ℕ) :
    tauPreconditionerEta η α T N c a_lo a_hi β w m =
      (1 : Matrix (GridIndex m) (GridIndex m) ℝ) ⊗ₖ temporalToeplitz α T N +
        tauSpatialMatrixEta η c a_lo a_hi β w m ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ) := by rfl

/-- Single-sided $\tau$-preconditioner $\mathbf{P} = \mathbf{I}_J \otimes \mathbf{T} +
\mathbf{B}_\tau \otimes \mathbf{I}_N = \mathbf{P}_{\sqrt{3}/2}$. -/
noncomputable def tauPreconditioner {d : ℕ} (α T : ℝ) (N : ℕ) (c a_lo a_hi β : Fin d → ℝ)
    (w : Fin d → ℕ → ℝ) (m : Fin d → ℕ) :
    Matrix (GridIndex m × Fin N) (GridIndex m × Fin N) ℝ :=
  tauPreconditionerEta (Real.sqrt 3 / 2) α T N c a_lo a_hi β w m

theorem tauPreconditioner_def {d : ℕ} (α T : ℝ) (N : ℕ) (c a_lo a_hi β : Fin d → ℝ)
    (w : Fin d → ℕ → ℝ) (m : Fin d → ℕ) :
    tauPreconditioner α T N c a_lo a_hi β w m =
      tauPreconditionerEta (Real.sqrt 3 / 2) α T N c a_lo a_hi β w m := by rfl

/-- Parameterized auxiliary left preconditioner $\mathbf{P}_{l, \eta} =
\mathbf{B}_{\tau, \eta}^{-1/2} \otimes \mathbf{T} + \mathbf{B}_{\tau, \eta}^{1/2} \otimes
\mathbf{I}_N$. -/
noncomputable def leftPreconditionerEta {d : ℕ} (η α T : ℝ) (N : ℕ) (c a_lo a_hi β : Fin d → ℝ)
    (w : Fin d → ℕ → ℝ) (m : Fin d → ℕ) :
    Matrix (GridIndex m × Fin N) (GridIndex m × Fin N) ℝ :=
  (CFC.sqrt (tauSpatialMatrixEta η c a_lo a_hi β w m))⁻¹ ⊗ₖ temporalToeplitz α T N +
    CFC.sqrt (tauSpatialMatrixEta η c a_lo a_hi β w m) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)

theorem leftPreconditionerEta_def {d : ℕ} (η α T : ℝ) (N : ℕ) (c a_lo a_hi β : Fin d → ℝ)
    (w : Fin d → ℕ → ℝ) (m : Fin d → ℕ) :
    leftPreconditionerEta η α T N c a_lo a_hi β w m =
      (CFC.sqrt (tauSpatialMatrixEta η c a_lo a_hi β w m))⁻¹ ⊗ₖ temporalToeplitz α T N +
        CFC.sqrt (tauSpatialMatrixEta η c a_lo a_hi β w m) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ) := by
          rfl

/-- Parameterized auxiliary right preconditioner $\mathbf{P}_{r, \eta} =
\mathbf{B}_{\tau, \eta}^{1/2} \otimes \mathbf{I}_N$. -/
noncomputable def rightPreconditionerEta {d : ℕ} (η : ℝ) (N : ℕ) (c a_lo a_hi β : Fin d → ℝ)
    (w : Fin d → ℕ → ℝ) (m : Fin d → ℕ) :
    Matrix (GridIndex m × Fin N) (GridIndex m × Fin N) ℝ :=
  CFC.sqrt (tauSpatialMatrixEta η c a_lo a_hi β w m) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)

theorem rightPreconditionerEta_def {d : ℕ} (η : ℝ) (N : ℕ) (c a_lo a_hi β : Fin d → ℝ)
    (w : Fin d → ℕ → ℝ) (m : Fin d → ℕ) :
    rightPreconditionerEta η N c a_lo a_hi β w m =
      CFC.sqrt (tauSpatialMatrixEta η c a_lo a_hi β w m) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ) := by rfl

/-- Auxiliary left preconditioner $\mathbf{P}_l = \mathbf{P}_{l, \sqrt{3}/2}$. -/
noncomputable def leftPreconditioner {d : ℕ} (α T : ℝ) (N : ℕ) (c a_lo a_hi β : Fin d → ℝ)
    (w : Fin d → ℕ → ℝ) (m : Fin d → ℕ) :
    Matrix (GridIndex m × Fin N) (GridIndex m × Fin N) ℝ :=
  leftPreconditionerEta (Real.sqrt 3 / 2) α T N c a_lo a_hi β w m

theorem leftPreconditioner_def {d : ℕ} (α T : ℝ) (N : ℕ) (c a_lo a_hi β : Fin d → ℝ)
    (w : Fin d → ℕ → ℝ) (m : Fin d → ℕ) :
    leftPreconditioner α T N c a_lo a_hi β w m =
      leftPreconditionerEta (Real.sqrt 3 / 2) α T N c a_lo a_hi β w m := by rfl

/-- Auxiliary right preconditioner $\mathbf{P}_r = \mathbf{P}_{r, \sqrt{3}/2}$. -/
noncomputable def rightPreconditioner {d : ℕ} (N : ℕ) (c a_lo a_hi β : Fin d → ℝ)
    (w : Fin d → ℕ → ℝ) (m : Fin d → ℕ) :
    Matrix (GridIndex m × Fin N) (GridIndex m × Fin N) ℝ :=
  rightPreconditionerEta (Real.sqrt 3 / 2) N c a_lo a_hi β w m

theorem rightPreconditioner_def {d : ℕ} (N : ℕ) (c a_lo a_hi β : Fin d → ℝ)
    (w : Fin d → ℕ → ℝ) (m : Fin d → ℕ) :
    rightPreconditioner N c a_lo a_hi β w m =
      rightPreconditionerEta (Real.sqrt 3 / 2) N c a_lo a_hi β w m := by rfl

/-- Single-sided preconditioned system matrix $\mathbf{P}^{-1} \mathbf{A}$. -/
noncomputable def singleSidedMatrix {d : ℕ} (α T : ℝ) (N : ℕ) (c a_lo a_hi β : Fin d → ℝ)
    (w : Fin d → ℕ → ℝ) (m : Fin d → ℕ) :
    Matrix (GridIndex m × Fin N) (GridIndex m × Fin N) ℝ :=
  (tauPreconditioner α T N c a_lo a_hi β w m)⁻¹ * allAtOnceMatrix α T N c a_lo a_hi β w m

theorem singleSidedMatrix_def {d : ℕ} (α T : ℝ) (N : ℕ) (c a_lo a_hi β : Fin d → ℝ)
    (w : Fin d → ℕ → ℝ) (m : Fin d → ℕ) :
    singleSidedMatrix α T N c a_lo a_hi β w m =
      (tauPreconditioner α T N c a_lo a_hi β w m)⁻¹ * allAtOnceMatrix α T N c a_lo a_hi β w m := by
        rfl

/-- Parameterized two-sided preconditioned system matrix
$\mathbf{P}_{l, \eta}^{-1} \mathbf{A} \mathbf{P}_{r, \eta}^{-1}$. -/
noncomputable def twoSidedMatrixEta {d : ℕ} (η α T : ℝ) (N : ℕ) (c a_lo a_hi β : Fin d → ℝ)
    (w : Fin d → ℕ → ℝ) (m : Fin d → ℕ) :
    Matrix (GridIndex m × Fin N) (GridIndex m × Fin N) ℝ :=
  (leftPreconditionerEta η α T N c a_lo a_hi β w m)⁻¹ *
    allAtOnceMatrix α T N c a_lo a_hi β w m *
    (rightPreconditionerEta η N c a_lo a_hi β w m)⁻¹

theorem twoSidedMatrixEta_def {d : ℕ} (η α T : ℝ) (N : ℕ) (c a_lo a_hi β : Fin d → ℝ)
    (w : Fin d → ℕ → ℝ) (m : Fin d → ℕ) :
    twoSidedMatrixEta η α T N c a_lo a_hi β w m =
      (leftPreconditionerEta η α T N c a_lo a_hi β w m)⁻¹ *
        allAtOnceMatrix α T N c a_lo a_hi β w m *
        (rightPreconditionerEta η N c a_lo a_hi β w m)⁻¹ := by rfl

/-- Auxiliary two-sided preconditioned system matrix
$\mathbf{P}_l^{-1} \mathbf{A} \mathbf{P}_r^{-1} =
\mathbf{P}_{l, \sqrt{3}/2}^{-1} \mathbf{A} \mathbf{P}_{r, \sqrt{3}/2}^{-1}$. -/
noncomputable def twoSidedMatrix {d : ℕ} (α T : ℝ) (N : ℕ) (c a_lo a_hi β : Fin d → ℝ)
    (w : Fin d → ℕ → ℝ) (m : Fin d → ℕ) :
    Matrix (GridIndex m × Fin N) (GridIndex m × Fin N) ℝ :=
  twoSidedMatrixEta (Real.sqrt 3 / 2) α T N c a_lo a_hi β w m

theorem twoSidedMatrix_def {d : ℕ} (α T : ℝ) (N : ℕ) (c a_lo a_hi β : Fin d → ℝ)
    (w : Fin d → ℕ → ℝ) (m : Fin d → ℕ) :
    twoSidedMatrix α T N c a_lo a_hi β w m =
      twoSidedMatrixEta (Real.sqrt 3 / 2) α T N c a_lo a_hi β w m := by rfl

/-- The $j$-th GMRES iterate $\mathbf{u}_j$ for the single-sided preconditioned system
$\mathbf{P}^{-1} \mathbf{A} \mathbf{u} = \mathbf{P}^{-1} \mathbf{f}$ from initial guess
$\mathbf{u}_0$. -/
noncomputable def singleSidedIterate {d : ℕ} (α T : ℝ) (N : ℕ) (c a_lo a_hi β : Fin d → ℝ)
    (w : Fin d → ℕ → ℝ) (m : Fin d → ℕ)
    (f u₀ : EuclideanSpace ℝ (GridIndex m × Fin N)) (j : ℕ) :
    EuclideanSpace ℝ (GridIndex m × Fin N) :=
  (singleSidedMatrix α T N c a_lo a_hi β w m).gmresIterate
    ((tauPreconditioner α T N c a_lo a_hi β w m)⁻¹.toEuclideanLin f) u₀ j

theorem singleSidedIterate_def {d : ℕ} (α T : ℝ) (N : ℕ) (c a_lo a_hi β : Fin d → ℝ)
    (w : Fin d → ℕ → ℝ) (m : Fin d → ℕ)
    (f u₀ : EuclideanSpace ℝ (GridIndex m × Fin N)) (j : ℕ) :
    singleSidedIterate α T N c a_lo a_hi β w m f u₀ j =
      (singleSidedMatrix α T N c a_lo a_hi β w m).gmresIterate
        ((tauPreconditioner α T N c a_lo a_hi β w m)⁻¹.toEuclideanLin f) u₀ j := by rfl

/-- The $j$-th GMRES iterate $\hat{\mathbf{u}}_j$ for the two-sided preconditioned system
$\mathbf{P}_l^{-1} \mathbf{A} \mathbf{P}_r^{-1} \hat{\mathbf{u}} = \mathbf{P}_l^{-1} \mathbf{f}$
from initial guess $\hat{\mathbf{u}}_0$. -/
noncomputable def twoSidedIterate {d : ℕ} (α T : ℝ) (N : ℕ) (c a_lo a_hi β : Fin d → ℝ)
    (w : Fin d → ℕ → ℝ) (m : Fin d → ℕ)
    (f uHat₀ : EuclideanSpace ℝ (GridIndex m × Fin N)) (j : ℕ) :
    EuclideanSpace ℝ (GridIndex m × Fin N) :=
  (twoSidedMatrix α T N c a_lo a_hi β w m).gmresIterate
    ((leftPreconditioner α T N c a_lo a_hi β w m)⁻¹.toEuclideanLin f) uHat₀ j

theorem twoSidedIterate_def {d : ℕ} (α T : ℝ) (N : ℕ) (c a_lo a_hi β : Fin d → ℝ)
    (w : Fin d → ℕ → ℝ) (m : Fin d → ℕ)
    (f uHat₀ : EuclideanSpace ℝ (GridIndex m × Fin N)) (j : ℕ) :
    twoSidedIterate α T N c a_lo a_hi β w m f uHat₀ j =
      (twoSidedMatrix α T N c a_lo a_hi β w m).gmresIterate
        ((leftPreconditioner α T N c a_lo a_hi β w m)⁻¹.toEuclideanLin f) uHat₀ j := by rfl

/-- Residual vector $\mathbf{r}_j = \mathbf{P}^{-1} \mathbf{f} - \mathbf{P}^{-1} \mathbf{A}
\mathbf{u}_j$ at the $j$-th GMRES step for the single-sided preconditioned system. -/
noncomputable def singleSidedResidual {d : ℕ} (α T : ℝ) (N : ℕ) (c a_lo a_hi β : Fin d → ℝ)
    (w : Fin d → ℕ → ℝ) (m : Fin d → ℕ)
    (f u₀ : EuclideanSpace ℝ (GridIndex m × Fin N)) (j : ℕ) :
    EuclideanSpace ℝ (GridIndex m × Fin N) :=
  (tauPreconditioner α T N c a_lo a_hi β w m)⁻¹.toEuclideanLin f -
    (singleSidedMatrix α T N c a_lo a_hi β w m).toEuclideanLin
      (singleSidedIterate α T N c a_lo a_hi β w m f u₀ j)

theorem singleSidedResidual_def {d : ℕ} (α T : ℝ) (N : ℕ) (c a_lo a_hi β : Fin d → ℝ)
    (w : Fin d → ℕ → ℝ) (m : Fin d → ℕ)
    (f u₀ : EuclideanSpace ℝ (GridIndex m × Fin N)) (j : ℕ) :
    singleSidedResidual α T N c a_lo a_hi β w m f u₀ j =
      (tauPreconditioner α T N c a_lo a_hi β w m)⁻¹.toEuclideanLin f -
        (singleSidedMatrix α T N c a_lo a_hi β w m).toEuclideanLin
          (singleSidedIterate α T N c a_lo a_hi β w m f u₀ j) := by rfl

/-- Residual vector $\hat{\mathbf{r}}_j = \mathbf{P}_l^{-1} \mathbf{f} -
\mathbf{P}_l^{-1} \mathbf{A} \mathbf{P}_r^{-1} \hat{\mathbf{u}}_j$ at the $j$-th GMRES step for
the auxiliary two-sided preconditioned system. -/
noncomputable def twoSidedResidual {d : ℕ} (α T : ℝ) (N : ℕ) (c a_lo a_hi β : Fin d → ℝ)
    (w : Fin d → ℕ → ℝ) (m : Fin d → ℕ)
    (f uHat₀ : EuclideanSpace ℝ (GridIndex m × Fin N)) (j : ℕ) :
    EuclideanSpace ℝ (GridIndex m × Fin N) :=
  (leftPreconditioner α T N c a_lo a_hi β w m)⁻¹.toEuclideanLin f -
    (twoSidedMatrix α T N c a_lo a_hi β w m).toEuclideanLin
      (twoSidedIterate α T N c a_lo a_hi β w m f uHat₀ j)

theorem twoSidedResidual_def {d : ℕ} (α T : ℝ) (N : ℕ) (c a_lo a_hi β : Fin d → ℝ)
    (w : Fin d → ℕ → ℝ) (m : Fin d → ℕ)
    (f uHat₀ : EuclideanSpace ℝ (GridIndex m × Fin N)) (j : ℕ) :
    twoSidedResidual α T N c a_lo a_hi β w m f uHat₀ j =
      (leftPreconditioner α T N c a_lo a_hi β w m)⁻¹.toEuclideanLin f -
        (twoSidedMatrix α T N c a_lo a_hi β w m).toEuclideanLin
          (twoSidedIterate α T N c a_lo a_hi β w m f uHat₀ j) := by rfl

/-- Condition-number upper-bound function
$\nu(\eta) = \sqrt{\frac{3 \max\{1/(2\eta), 2\eta, 1\}}{\min\{1/(2\eta), 2\eta/3, 1\}}}$. -/
noncomputable def condBoundNu (η : ℝ) : ℝ :=
  Real.sqrt ((3 * max (max (1 / (2 * η)) (2 * η)) 1) / (min (min (1 / (2 * η)) (2 * η / 3)) 1))

theorem condBoundNu_def (η : ℝ) :
    condBoundNu η =
      Real.sqrt ((3 * max (max (1 / (2 * η)) (2 * η)) 1) /
        (min (min (1 / (2 * η)) (2 * η / 3)) 1)) := by rfl

/-! ### 4. Fast Implementation Operators -/

/-- Scaled diagonal eigenvalue matrix $\tilde{\mathbf{\Lambda}} = \frac{\sqrt{3}}{2}
\mathbf{\Lambda}$ satisfying $\mathbf{B}_\tau = \mathbf{S} \tilde{\mathbf{\Lambda}} \mathbf{S}$. -/
noncomputable def tildeLambdaMatrix {d : ℕ} (c a_lo a_hi β : Fin d → ℝ) (w : Fin d → ℕ → ℝ)
    (m : Fin d → ℕ) : Matrix (GridIndex m) (GridIndex m) ℝ :=
  (Real.sqrt 3 / 2) • tauLambdaMatrix c a_lo a_hi β w m

theorem tildeLambdaMatrix_def {d : ℕ} (c a_lo a_hi β : Fin d → ℝ) (w : Fin d → ℕ → ℝ)
    (m : Fin d → ℕ) :
    tildeLambdaMatrix c a_lo a_hi β w m =
      (Real.sqrt 3 / 2) • tauLambdaMatrix c a_lo a_hi β w m := by rfl

/-- Diagonal entry $\tilde{\lambda}_x = \frac{\sqrt{3}}{2} \sum_{i=1}^d \lambda_{i, x_i}$ of
$\tilde{\mathbf{\Lambda}}$ at spatial multi-index $x \in \mathrm{GridIndex}\, m$. -/
noncomputable def tildeEigenvalue {d : ℕ} (c a_lo a_hi β : Fin d → ℝ) (w : Fin d → ℕ → ℝ)
    (m : Fin d → ℕ) (x : GridIndex m) : ℝ :=
  (Real.sqrt 3 / 2) * ∑ i : Fin d,
    tauDirEigenvalue (c i) (a_lo i) (a_hi i) (β i) (w i) (m i) (x i)

theorem tildeEigenvalue_def {d : ℕ} (c a_lo a_hi β : Fin d → ℝ) (w : Fin d → ℕ → ℝ)
    (m : Fin d → ℕ) (x : GridIndex m) :
    tildeEigenvalue c a_lo a_hi β w m x =
      (Real.sqrt 3 / 2) * ∑ i : Fin d,
        tauDirEigenvalue (c i) (a_lo i) (a_hi i) (β i) (w i) (m i) (x i) := by rfl

/-- Shifted lower-triangular Toeplitz temporal block $\tilde{\mathbf{T}}_x = \mathbf{T} +
\tilde{\lambda}_x \mathbf{I}_N$ appearing in the block-diagonal inversion of $\mathbf{P}$. -/
noncomputable def shiftedTemporalBlock {d : ℕ} (α T : ℝ) (N : ℕ) (c a_lo a_hi β : Fin d → ℝ)
    (w : Fin d → ℕ → ℝ) (m : Fin d → ℕ) (x : GridIndex m) : Matrix (Fin N) (Fin N) ℝ :=
  temporalToeplitz α T N + tildeEigenvalue c a_lo a_hi β w m x • (1 : Matrix (Fin N) (Fin N) ℝ)

theorem shiftedTemporalBlock_def {d : ℕ} (α T : ℝ) (N : ℕ) (c a_lo a_hi β : Fin d → ℝ)
    (w : Fin d → ℕ → ℝ) (m : Fin d → ℕ) (x : GridIndex m) :
    shiftedTemporalBlock α T N c a_lo a_hi β w m x =
      temporalToeplitz α T N +
        tildeEigenvalue c a_lo a_hi β w m x • (1 : Matrix (Fin N) (Fin N) ℝ) := by rfl

end Papers.arxiv_2404_13974
