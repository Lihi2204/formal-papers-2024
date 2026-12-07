module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Johnson-Vázquez, Alexander W.
   Hsu, Peng Zheng, Aleksandr Aravkin, "Corrected Correlation Estimates for Meta-Analysis",
   arXiv:2404.11678 (v2), https://arxiv.org/abs/2404.11678v2. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Definitions for Greenland–Longnecker and Hamling Correlation Estimators

Core pseudo-count maps, correlation and covariance estimators, Greenland–Longnecker (GL) Newton
and convex entropic objectives, and Hamling odds-ratio (OR) and relative-risk (RR) nonlinear
equation systems for within-study meta-analysis correlation estimation (`arXiv:2404.11678v2`).

## Main declarations

* `Papers.arxiv_2404_11678.glRefCases`, `Papers.arxiv_2404_11678.glRefNonCases`,
  `Papers.arxiv_2404_11678.glAltNonCases`: GL reference and alternative pseudo-count maps.
* `Papers.arxiv_2404_11678.orPairwiseCorr`, `Papers.arxiv_2404_11678.rrPairwiseCorr`,
  `Papers.arxiv_2404_11678.orCorrMatrix`, `Papers.arxiv_2404_11678.rrCorrMatrix`,
  `Papers.arxiv_2404_11678.correctedCovMatrix`: within-study log-OR and log-RR correlation and
  covariance matrices.
* `Papers.arxiv_2404_11678.entropicDist`, `Papers.arxiv_2404_11678.glORGrad`,
  `Papers.arxiv_2404_11678.glORHessian`, `Papers.arxiv_2404_11678.glORNewtonStep`,
  `Papers.arxiv_2404_11678.glORDomain`, `Papers.arxiv_2404_11678.glORInterior`,
  `Papers.arxiv_2404_11678.glORObjective`, `Papers.arxiv_2404_11678.glRRGrad`,
  `Papers.arxiv_2404_11678.glRRDomain`, `Papers.arxiv_2404_11678.glRRInterior`,
  `Papers.arxiv_2404_11678.glRRObjective`: GL Newton operators and convex entropic objectives for
  log-OR and log-RR models.
* `Papers.arxiv_2404_11678.hamlingORControls`, `Papers.arxiv_2404_11678.hamlingORCases`,
  `Papers.arxiv_2404_11678.IsHamlingORSolution`,
  `Papers.arxiv_2404_11678.hamlingORDiscriminant`,
  `Papers.arxiv_2404_11678.hamlingORRatioSol`, `Papers.arxiv_2404_11678.hamlingRRCases`,
  `Papers.arxiv_2404_11678.hamlingRRTotals`, `Papers.arxiv_2404_11678.IsHamlingRRSolution`,
  `Papers.arxiv_2404_11678.IsFeasibleHamlingRRSolution`,
  `Papers.arxiv_2404_11678.hamlingRRDiscriminant`: Hamling OR and RR pseudo-count equations and
  equivariant closed-form quantities.

## Source correspondence

From `main.tex` (`arXiv:2404.11678v2`):

* `\label{table:notation}`, `\label{eq:corrRR}`:
  `glRefCases`, `glRefNonCases`, `glAltNonCases`, `orPairwiseCorr`, `rrPairwiseCorr`,
  `orCorrMatrix`, `rrCorrMatrix`, `correctedCovMatrix`.
* `\label{sec:GL}`, `\label{entropic_fn}`: `entropicDist`, `glORGrad`, `glORResidual`,
  `glORHessian`, `glORNewtonStep`, `glORNewtonDiff`, `glORDomain`, `glORInterior`,
  `glORObjective`.
* `\label{sec:RR}`, `\label{opt:rr}`: `glRRGrad`,
  `glRRDomain`, `glRRInterior`, `glRRObjective`.
* `\label{sec:hamling}`, `\label{eq:nlEqs}`: `hamlingExposureRatio`, `hamlingORVar`,
  `hamlingControlProp`, `hamlingControlCaseRatio`, `hamlingRelSqError`, `hamlingORControls`,
  `hamlingORCases`, `hamlingORResidual₁`, `hamlingORResidual₂`, `IsHamlingORSolution`,
  `hamlingInvSum`, `hamlingSum`, `hamlingORDiscriminant`, `hamlingORRatioSol`,
  `hamlingORRefControlsSol`, `hamlingORRefCasesSol`.
* `\label{sec:hamlingRR}`, `\label{eq:nlEqsLogs}`: `hamlingRRVar`,
  `hamlingRRCases`, `hamlingRRTotals`, `IsHamlingRRSolution`, `IsFeasibleHamlingRRSolution`,
  `hamlingRRDiscriminant`, `hamlingRRRatioPlus`, `hamlingRRRatioMinus`,
  `hamlingRRRefTotalsOfRatio`, `hamlingRRRefCasesOfRatio`.

## Formalization Notes

In the equal-variance RR characterization, both roots `± √D` of the
quadratic ratio equation are defined here via `hamlingRRRatioPlus` and `hamlingRRRatioMinus`; see
`Papers/arxiv_2404_11678/HamlingRR.lean` and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2404_11678

open scoped Matrix

/-! ### Part 1: GL Pseudo-Count Maps and Correlation/Covariance Estimators -/

section CorrelationAndPseudoCounts

variable {n : ℕ}

/-- Reference-group pseudo-cases $a_0(A) = M_1 - \sum_{i=1}^n A_i$ determined by total cases
$M_1$ and alternative-exposure pseudo-cases $A$. -/
def glRefCases (M₁ : ℝ) (A : Fin n → ℝ) : ℝ :=
  M₁ - ∑ i, A i

theorem glRefCases_def (M₁ : ℝ) :
    glRefCases (n := n) M₁ = fun A ↦ M₁ - ∑ i, A i := by rfl

@[simp]
theorem glRefCases_apply (M₁ : ℝ) (A : Fin n → ℝ) :
    glRefCases M₁ A = M₁ - ∑ i, A i := by rfl

/-- Reference-group pseudo-controls $b_0(A) = n_0 - a_0(A)$ determined by total reference
subjects $n_0$, total cases $M_1$, and alternative-exposure pseudo-cases $A$. -/
def glRefNonCases (M₁ n₀ : ℝ) (A : Fin n → ℝ) : ℝ :=
  n₀ - glRefCases M₁ A

theorem glRefNonCases_def (M₁ n₀ : ℝ) (A : Fin n → ℝ) :
    glRefNonCases M₁ n₀ A = n₀ - glRefCases M₁ A := by rfl

@[simp]
theorem glRefNonCases_apply (M₁ n₀ : ℝ) (A : Fin n → ℝ) :
    glRefNonCases M₁ n₀ A = n₀ - (M₁ - ∑ i, A i) := by rfl

/-- Alternative-exposure pseudo-controls $B(A) = N_+ - A$ determined by exposure group totals
$N_+$ and pseudo-cases $A$. -/
def glAltNonCases (Npos A : Fin n → ℝ) : Fin n → ℝ :=
  Npos - A

theorem glAltNonCases_def (Npos A : Fin n → ℝ) :
    glAltNonCases Npos A = Npos - A := by rfl

@[simp]
theorem glAltNonCases_apply (Npos A : Fin n → ℝ) (i : Fin n) :
    glAltNonCases Npos A i = Npos i - A i := by rfl

/-- Asymptotic off-diagonal correlation formula for two log odds-ratio estimates sharing reference
pseudo-counts $(a_0, b_0)$ with exposure pseudo-counts $(A_i, B_i)$ and $(A_j, B_j)$. -/
noncomputable def orPairwiseCorr (a₀ b₀ Aᵢ Bᵢ Aⱼ Bⱼ : ℝ) : ℝ :=
  (1 / a₀ + 1 / b₀) /
    (Real.sqrt (1 / a₀ + 1 / b₀ + 1 / Aᵢ + 1 / Bᵢ) *
      Real.sqrt (1 / a₀ + 1 / b₀ + 1 / Aⱼ + 1 / Bⱼ))

theorem orPairwiseCorr_def (a₀ b₀ Aᵢ Bᵢ Aⱼ Bⱼ : ℝ) :
    orPairwiseCorr a₀ b₀ Aᵢ Bᵢ Aⱼ Bⱼ =
      (1 / a₀ + 1 / b₀) /
        (Real.sqrt (1 / a₀ + 1 / b₀ + 1 / Aᵢ + 1 / Bᵢ) *
          Real.sqrt (1 / a₀ + 1 / b₀ + 1 / Aⱼ + 1 / Bⱼ)) := by rfl

/-- Asymptotic off-diagonal correlation formula for two log relative-risk estimates sharing
reference pseudo-cases $a_0$ and reference total $b_0$ with exposure pseudo-cases $(A_i, A_j)$
and exposure totals $(B_i, B_j)$. -/
noncomputable def rrPairwiseCorr (a₀ b₀ Aᵢ Bᵢ Aⱼ Bⱼ : ℝ) : ℝ :=
  (1 / a₀ - 1 / b₀) /
    (Real.sqrt (1 / a₀ - 1 / b₀ + 1 / Aᵢ - 1 / Bᵢ) *
      Real.sqrt (1 / a₀ - 1 / b₀ + 1 / Aⱼ - 1 / Bⱼ))

theorem rrPairwiseCorr_def (a₀ b₀ Aᵢ Bᵢ Aⱼ Bⱼ : ℝ) :
    rrPairwiseCorr a₀ b₀ Aᵢ Bᵢ Aⱼ Bⱼ =
      (1 / a₀ - 1 / b₀) /
        (Real.sqrt (1 / a₀ - 1 / b₀ + 1 / Aᵢ - 1 / Bᵢ) *
          Real.sqrt (1 / a₀ - 1 / b₀ + 1 / Aⱼ - 1 / Bⱼ)) := by rfl

/-- Within-study correlation matrix for $n$ log odds-ratio estimates with unit diagonal and
off-diagonal entries given by `orPairwiseCorr`. -/
noncomputable def orCorrMatrix (a₀ b₀ : ℝ) (A B : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else orPairwiseCorr a₀ b₀ (A i) (B i) (A j) (B j)

theorem orCorrMatrix_def (a₀ b₀ : ℝ) (A B : Fin n → ℝ) :
    orCorrMatrix a₀ b₀ A B =
      Matrix.of fun i j ↦
        if i = j then 1 else orPairwiseCorr a₀ b₀ (A i) (B i) (A j) (B j) := by rfl

theorem orCorrMatrix_apply (a₀ b₀ : ℝ) (A B : Fin n → ℝ) (i j : Fin n) :
    orCorrMatrix a₀ b₀ A B i j =
      if i = j then 1 else orPairwiseCorr a₀ b₀ (A i) (B i) (A j) (B j) := by rfl

@[simp]
theorem orCorrMatrix_diag (a₀ b₀ : ℝ) (A B : Fin n → ℝ) (i : Fin n) :
    orCorrMatrix a₀ b₀ A B i i = 1 := by
  simp [orCorrMatrix]

theorem orCorrMatrix_offDiag (a₀ b₀ : ℝ) (A B : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) :
    orCorrMatrix a₀ b₀ A B i j = orPairwiseCorr a₀ b₀ (A i) (B i) (A j) (B j) := by
  simp [orCorrMatrix, hij]

/-- Within-study correlation matrix for $n$ log relative-risk estimates with unit diagonal and
off-diagonal entries given by `rrPairwiseCorr`. -/
noncomputable def rrCorrMatrix (a₀ b₀ : ℝ) (A B : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else rrPairwiseCorr a₀ b₀ (A i) (B i) (A j) (B j)

theorem rrCorrMatrix_def (a₀ b₀ : ℝ) (A B : Fin n → ℝ) :
    rrCorrMatrix a₀ b₀ A B =
      Matrix.of fun i j ↦
        if i = j then 1 else rrPairwiseCorr a₀ b₀ (A i) (B i) (A j) (B j) := by rfl

theorem rrCorrMatrix_apply (a₀ b₀ : ℝ) (A B : Fin n → ℝ) (i j : Fin n) :
    rrCorrMatrix a₀ b₀ A B i j =
      if i = j then 1 else rrPairwiseCorr a₀ b₀ (A i) (B i) (A j) (B j) := by rfl

@[simp]
theorem rrCorrMatrix_diag (a₀ b₀ : ℝ) (A B : Fin n → ℝ) (i : Fin n) :
    rrCorrMatrix a₀ b₀ A B i i = 1 := by
  simp [rrCorrMatrix]

theorem rrCorrMatrix_offDiag (a₀ b₀ : ℝ) (A B : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) :
    rrCorrMatrix a₀ b₀ A B i j = rrPairwiseCorr a₀ b₀ (A i) (B i) (A j) (B j) := by
  simp [rrCorrMatrix, hij]

/-- Variance-covariance matrix $C_{ij} = r_{ij} \sqrt{V_i V_j}$ formed by scaling an estimated
correlation matrix $R$ with reported variances $V$. -/
noncomputable def correctedCovMatrix
    (R : Matrix (Fin n) (Fin n) ℝ) (V : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ R i j * Real.sqrt (V i * V j)

theorem correctedCovMatrix_def (R : Matrix (Fin n) (Fin n) ℝ) (V : Fin n → ℝ) :
    correctedCovMatrix R V = Matrix.of fun i j ↦ R i j * Real.sqrt (V i * V j) := by rfl

@[simp]
theorem correctedCovMatrix_apply (R : Matrix (Fin n) (Fin n) ℝ) (V : Fin n → ℝ) (i j : Fin n) :
    correctedCovMatrix R V i j = R i j * Real.sqrt (V i * V j) := by rfl

end CorrelationAndPseudoCounts

/-! ### Part 2: GL Newton Operators and Entropic Convex Objectives -/

section GLFormulations

variable {n : ℕ}

/-- Scalar entropic distance function $f(x) = x \log x - x$ (with $f(0) = 0$ via Mathlib's
`Real.log 0 = 0`). -/
noncomputable def entropicDist (x : ℝ) : ℝ :=
  x * Real.log x - x

theorem entropicDist_def (x : ℝ) : entropicDist x = x * Real.log x - x := by rfl

@[simp]
theorem entropicDist_zero : entropicDist 0 = 0 := by
  simp [entropicDist]

@[simp]
theorem entropicDist_one : entropicDist 1 = -1 := by
  simp [entropicDist]

/-- GL log odds-ratio root-finding / gradient map
$g(A)_i = -L_i - \log a_0(A) - \log B_i(A) + \log A_i + \log b_0(A)$. -/
noncomputable def glORGrad (M₁ n₀ : ℝ) (Npos L A : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ -L i - Real.log (glRefCases M₁ A) - Real.log (glAltNonCases Npos A i) +
    Real.log (A i) + Real.log (glRefNonCases M₁ n₀ A)

theorem glORGrad_def (M₁ n₀ : ℝ) (Npos L A : Fin n → ℝ) :
    glORGrad M₁ n₀ Npos L A =
      fun i ↦ -L i - Real.log (glRefCases M₁ A) - Real.log (glAltNonCases Npos A i) +
        Real.log (A i) + Real.log (glRefNonCases M₁ n₀ A) := by rfl

@[simp]
theorem glORGrad_apply (M₁ n₀ : ℝ) (Npos L A : Fin n → ℝ) (i : Fin n) :
    glORGrad M₁ n₀ Npos L A i =
      -L i - Real.log (M₁ - ∑ j, A j) - Real.log (Npos i - A i) +
        Real.log (A i) + Real.log (n₀ - (M₁ - ∑ j, A j)) := by rfl

/-- Residual vector $e(A) = -g(A) = L + \log a_0(A)\mathbf{1} + \log B(A) - \log A -
\log b_0(A)\mathbf{1}$ used in the GL Newton loop. -/
noncomputable def glORResidual (M₁ n₀ : ℝ) (Npos L A : Fin n → ℝ) : Fin n → ℝ :=
  -glORGrad M₁ n₀ Npos L A

theorem glORResidual_def (M₁ n₀ : ℝ) (Npos L A : Fin n → ℝ) :
    glORResidual M₁ n₀ Npos L A = -glORGrad M₁ n₀ Npos L A := by rfl

@[simp]
theorem glORResidual_apply (M₁ n₀ : ℝ) (Npos L A : Fin n → ℝ) (i : Fin n) :
    glORResidual M₁ n₀ Npos L A i = -glORGrad M₁ n₀ Npos L A i := by rfl

/-- Jacobian matrix $H(A)$ of `glORGrad` (and Hessian of `glORObjective`), with off-diagonal
entries $c_0 = 1/a_0(A) + 1/b_0(A)$ and diagonal entries $c_i + c_0$ where
$c_i = 1/A_i + 1/B_i(A)$. -/
noncomputable def glORHessian (M₁ n₀ : ℝ) (Npos A : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  let c₀ := 1 / glRefCases M₁ A + 1 / glRefNonCases M₁ n₀ A
  Matrix.of fun i j ↦
    (if i = j then 1 / A i + 1 / glAltNonCases Npos A i else 0) + c₀

theorem glORHessian_def (M₁ n₀ : ℝ) (Npos A : Fin n → ℝ) :
    glORHessian M₁ n₀ Npos A =
      Matrix.of fun i j ↦
        (if i = j then 1 / A i + 1 / glAltNonCases Npos A i else 0) +
          (1 / glRefCases M₁ A + 1 / glRefNonCases M₁ n₀ A) := by rfl

theorem glORHessian_apply (M₁ n₀ : ℝ) (Npos A : Fin n → ℝ) (i j : Fin n) :
    glORHessian M₁ n₀ Npos A i j =
      (if i = j then 1 / A i + 1 / glAltNonCases Npos A i else 0) +
        (1 / glRefCases M₁ A + 1 / glRefNonCases M₁ n₀ A) := by rfl

@[simp]
theorem glORHessian_diag (M₁ n₀ : ℝ) (Npos A : Fin n → ℝ) (i : Fin n) :
    glORHessian M₁ n₀ Npos A i i =
      (1 / A i + 1 / (Npos i - A i)) +
        (1 / (M₁ - ∑ j, A j) + 1 / (n₀ - (M₁ - ∑ j, A j))) := by
  simp [glORHessian]

theorem glORHessian_offDiag (M₁ n₀ : ℝ) (Npos A : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) :
    glORHessian M₁ n₀ Npos A i j =
      1 / (M₁ - ∑ k, A k) + 1 / (n₀ - (M₁ - ∑ k, A k)) := by
  simp [glORHessian, hij]

/-- Single Newton update $A_{\mathrm{next}} = A - H(A)^{-1} g(A) = A + H(A)^{-1} e(A)$ of the GL
algorithm. -/
noncomputable def glORNewtonStep (M₁ n₀ : ℝ) (Npos L A : Fin n → ℝ) : Fin n → ℝ :=
  A - (glORHessian M₁ n₀ Npos A)⁻¹ *ᵥ glORGrad M₁ n₀ Npos L A

theorem glORNewtonStep_def (M₁ n₀ : ℝ) (Npos L A : Fin n → ℝ) :
    glORNewtonStep M₁ n₀ Npos L A =
      A - (glORHessian M₁ n₀ Npos A)⁻¹ *ᵥ glORGrad M₁ n₀ Npos L A := by rfl

/-- Euclidean step norm $\|H(A)^{-1} e(A)\|_2$ used as the stopping criterion in the GL Newton
algorithm. -/
noncomputable def glORNewtonDiff (M₁ n₀ : ℝ) (Npos L A : Fin n → ℝ) : ℝ :=
  ‖WithLp.toLp 2 ((glORHessian M₁ n₀ Npos A)⁻¹ *ᵥ glORResidual M₁ n₀ Npos L A)‖

theorem glORNewtonDiff_def (M₁ n₀ : ℝ) (Npos L A : Fin n → ℝ) :
    glORNewtonDiff M₁ n₀ Npos L A =
      ‖WithLp.toLp 2 ((glORHessian M₁ n₀ Npos A)⁻¹ *ᵥ glORResidual M₁ n₀ Npos L A)‖ := by rfl

/-- Closed feasible polytope for the GL odds-ratio convex program:
$0 \le A_i \le (N_+)_i$, $a_0(A) \ge 0$, and $b_0(A) \ge 0$. -/
def glORDomain (M₁ n₀ : ℝ) (Npos : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {A | (∀ i, 0 ≤ A i ∧ A i ≤ Npos i) ∧ 0 ≤ glRefCases M₁ A ∧ 0 ≤ glRefNonCases M₁ n₀ A}

theorem glORDomain_def (M₁ n₀ : ℝ) (Npos : Fin n → ℝ) :
    glORDomain M₁ n₀ Npos =
      {A | (∀ i, 0 ≤ A i ∧ A i ≤ Npos i) ∧
        0 ≤ glRefCases M₁ A ∧ 0 ≤ glRefNonCases M₁ n₀ A} := by rfl

@[simp]
theorem mem_glORDomain_iff {M₁ n₀ : ℝ} {Npos A : Fin n → ℝ} :
    A ∈ glORDomain M₁ n₀ Npos ↔
      (∀ i, 0 ≤ A i ∧ A i ≤ Npos i) ∧
        0 ≤ M₁ - ∑ i, A i ∧ 0 ≤ n₀ - (M₁ - ∑ i, A i) := by rfl

/-- Strictly positive interior feasible set for the GL odds-ratio root-finding problem:
$0 < A_i < (N_+)_i$, $a_0(A) > 0$, and $b_0(A) > 0$. -/
def glORInterior (M₁ n₀ : ℝ) (Npos : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {A | (∀ i, 0 < A i ∧ A i < Npos i) ∧ 0 < glRefCases M₁ A ∧ 0 < glRefNonCases M₁ n₀ A}

theorem glORInterior_def (M₁ n₀ : ℝ) (Npos : Fin n → ℝ) :
    glORInterior M₁ n₀ Npos =
      {A | (∀ i, 0 < A i ∧ A i < Npos i) ∧
        0 < glRefCases M₁ A ∧ 0 < glRefNonCases M₁ n₀ A} := by rfl

@[simp]
theorem mem_glORInterior_iff {M₁ n₀ : ℝ} {Npos A : Fin n → ℝ} :
    A ∈ glORInterior M₁ n₀ Npos ↔
      (∀ i, 0 < A i ∧ A i < Npos i) ∧
        0 < M₁ - ∑ i, A i ∧ 0 < n₀ - (M₁ - ∑ i, A i) := by rfl

/-- Integrated convex entropic objective $G(A)$ for GL odds-ratio pseudo-count estimation. -/
noncomputable def glORObjective (M₁ n₀ : ℝ) (Npos L A : Fin n → ℝ) : ℝ :=
  -(L ⬝ᵥ A) + entropicDist (glRefCases M₁ A) +
    (∑ i, entropicDist (glAltNonCases Npos A i)) +
    (∑ i, entropicDist (A i)) +
    entropicDist (glRefNonCases M₁ n₀ A)

theorem glORObjective_def (M₁ n₀ : ℝ) (Npos L A : Fin n → ℝ) :
    glORObjective M₁ n₀ Npos L A =
      -(L ⬝ᵥ A) + entropicDist (glRefCases M₁ A) +
        (∑ i, entropicDist (glAltNonCases Npos A i)) +
        (∑ i, entropicDist (A i)) +
        entropicDist (glRefNonCases M₁ n₀ A) := by rfl

/-- GL log relative-risk root-finding / gradient map
$h(A)_i = -(L_R)_i + \log A_i - \log (N_+)_i - \log a_0(A) + \log n_0$. -/
noncomputable def glRRGrad (M₁ n₀ : ℝ) (Npos LR A : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ -LR i + Real.log (A i) - Real.log (Npos i) - Real.log (glRefCases M₁ A) + Real.log n₀

theorem glRRGrad_def (M₁ n₀ : ℝ) (Npos LR A : Fin n → ℝ) :
    glRRGrad M₁ n₀ Npos LR A =
      fun i ↦ -LR i + Real.log (A i) - Real.log (Npos i) -
        Real.log (glRefCases M₁ A) + Real.log n₀ := by rfl

@[simp]
theorem glRRGrad_apply (M₁ n₀ : ℝ) (Npos LR A : Fin n → ℝ) (i : Fin n) :
    glRRGrad M₁ n₀ Npos LR A i =
      -LR i + Real.log (A i) - Real.log (Npos i) -
        Real.log (M₁ - ∑ j, A j) + Real.log n₀ := by rfl

/-- Closed feasible simplex for the GL relative-risk convex program:
$A_i \ge 0$ for all $i$ and $a_0(A) = M_1 - \sum_i A_i \ge 0$. -/
def glRRDomain (M₁ : ℝ) : Set (Fin n → ℝ) :=
  {A | (∀ i, 0 ≤ A i) ∧ 0 ≤ glRefCases M₁ A}

theorem glRRDomain_def (M₁ : ℝ) :
    glRRDomain (n := n) M₁ = {A | (∀ i, 0 ≤ A i) ∧ 0 ≤ glRefCases M₁ A} := by rfl

@[simp]
theorem mem_glRRDomain_iff {M₁ : ℝ} {A : Fin n → ℝ} :
    A ∈ glRRDomain M₁ ↔ (∀ i, 0 ≤ A i) ∧ 0 ≤ M₁ - ∑ i, A i := by rfl

/-- Strictly positive interior simplex for the GL relative-risk root-finding problem:
$A_i > 0$ for all $i$ and $a_0(A) = M_1 - \sum_i A_i > 0$. -/
def glRRInterior (M₁ : ℝ) : Set (Fin n → ℝ) :=
  {A | (∀ i, 0 < A i) ∧ 0 < glRefCases M₁ A}

theorem glRRInterior_def (M₁ : ℝ) :
    glRRInterior (n := n) M₁ = {A | (∀ i, 0 < A i) ∧ 0 < glRefCases M₁ A} := by rfl

@[simp]
theorem mem_glRRInterior_iff {M₁ : ℝ} {A : Fin n → ℝ} :
    A ∈ glRRInterior M₁ ↔ (∀ i, 0 < A i) ∧ 0 < M₁ - ∑ i, A i := by rfl

/-- Integrated convex entropic objective $H(A)$ for GL relative-risk pseudo-count estimation. -/
noncomputable def glRRObjective (M₁ n₀ : ℝ) (Npos LR A : Fin n → ℝ) : ℝ :=
  A ⬝ᵥ (fun i ↦ -LR i - Real.log (Npos i) + Real.log n₀) +
    (∑ i, entropicDist (A i)) + entropicDist (glRefCases M₁ A)

theorem glRRObjective_def (M₁ n₀ : ℝ) (Npos LR A : Fin n → ℝ) :
    glRRObjective M₁ n₀ Npos LR A =
      A ⬝ᵥ (fun i ↦ -LR i - Real.log (Npos i) + Real.log n₀) +
        (∑ i, entropicDist (A i)) + entropicDist (glRefCases M₁ A) := by rfl

end GLFormulations

/-! ### Part 3: Hamling Odds-Ratio and Relative-Risk Formulations -/

section HamlingFormulations

variable {n : ℕ}

/-- Exposure effect ratio $R_i = (A_i b_0) / (a_0 B_i)$ from pseudo-counts $(a_0, b_0, A, B)$
(odds ratio when $b_0, B_i$ are controls; relative risk when $b_0, B_i$ are group totals). -/
noncomputable def hamlingExposureRatio (a₀ b₀ : ℝ) (A B : Fin n → ℝ) (i : Fin n) : ℝ :=
  A i * b₀ / (a₀ * B i)

theorem hamlingExposureRatio_def (a₀ b₀ : ℝ) (A B : Fin n → ℝ) (i : Fin n) :
    hamlingExposureRatio a₀ b₀ A B i = A i * b₀ / (a₀ * B i) := by rfl

@[simp]
theorem hamlingExposureRatio_apply (a₀ b₀ : ℝ) (A B : Fin n → ℝ) (i : Fin n) :
    hamlingExposureRatio a₀ b₀ A B i = A i * b₀ / (a₀ * B i) := by rfl

/-- Asymptotic variance $V_i = 1/a_0 + 1/b_0 + 1/A_i + 1/B_i$ of the $i$-th log odds ratio. -/
noncomputable def hamlingORVar (a₀ b₀ : ℝ) (A B : Fin n → ℝ) (i : Fin n) : ℝ :=
  1 / a₀ + 1 / b₀ + 1 / A i + 1 / B i

theorem hamlingORVar_def (a₀ b₀ : ℝ) (A B : Fin n → ℝ) (i : Fin n) :
    hamlingORVar a₀ b₀ A B i = 1 / a₀ + 1 / b₀ + 1 / A i + 1 / B i := by rfl

@[simp]
theorem hamlingORVar_apply (a₀ b₀ : ℝ) (A B : Fin n → ℝ) (i : Fin n) :
    hamlingORVar a₀ b₀ A B i = 1 / a₀ + 1 / b₀ + 1 / A i + 1 / B i := by rfl

/-- Asymptotic variance $V_i = 1/a_0 - 1/b_0 + 1/A_i - 1/B_i$ of the $i$-th log relative risk,
where $b_0$ and $B_i$ denote reference and exposure group totals. -/
noncomputable def hamlingRRVar (a₀ b₀ : ℝ) (A B : Fin n → ℝ) (i : Fin n) : ℝ :=
  1 / a₀ - 1 / b₀ + 1 / A i - 1 / B i

theorem hamlingRRVar_def (a₀ b₀ : ℝ) (A B : Fin n → ℝ) (i : Fin n) :
    hamlingRRVar a₀ b₀ A B i = 1 / a₀ - 1 / b₀ + 1 / A i - 1 / B i := by rfl

@[simp]
theorem hamlingRRVar_apply (a₀ b₀ : ℝ) (A B : Fin n → ℝ) (i : Fin n) :
    hamlingRRVar a₀ b₀ A B i = 1 / a₀ - 1 / b₀ + 1 / A i - 1 / B i := by rfl

/-- Reference proportion $p = b_0 / (b_0 + \sum_{i=1}^n B_i)$ among all controls (OR) or among all
subjects (RR). -/
noncomputable def hamlingControlProp (b₀ : ℝ) (B : Fin n → ℝ) : ℝ :=
  b₀ / (b₀ + ∑ i, B i)

theorem hamlingControlProp_def (b₀ : ℝ) (B : Fin n → ℝ) :
    hamlingControlProp b₀ B = b₀ / (b₀ + ∑ i, B i) := by rfl

@[simp]
theorem hamlingControlProp_apply (b₀ : ℝ) (B : Fin n → ℝ) :
    hamlingControlProp b₀ B = b₀ / (b₀ + ∑ i, B i) := by rfl

/-- Total-controls-to-cases (OR) or total-subjects-to-cases (RR) ratio
$z = (b_0 + \sum_{i=1}^n B_i) / (a_0 + \sum_{i=1}^n A_i)$. -/
noncomputable def hamlingControlCaseRatio (a₀ b₀ : ℝ) (A B : Fin n → ℝ) : ℝ :=
  (b₀ + ∑ i, B i) / (a₀ + ∑ i, A i)

theorem hamlingControlCaseRatio_def (a₀ b₀ : ℝ) (A B : Fin n → ℝ) :
    hamlingControlCaseRatio a₀ b₀ A B = (b₀ + ∑ i, B i) / (a₀ + ∑ i, A i) := by rfl

@[simp]
theorem hamlingControlCaseRatio_apply (a₀ b₀ : ℝ) (A B : Fin n → ℝ) :
    hamlingControlCaseRatio a₀ b₀ A B = (b₀ + ∑ i, B i) / (a₀ + ∑ i, A i) := by rfl

/-- Squared relative error $((p - p') / p)^2 + ((z - z') / z)^2$ minimized by the Hamling
algorithm. -/
noncomputable def hamlingRelSqError (p z p' z' : ℝ) : ℝ :=
  ((p - p') / p) ^ 2 + ((z - z') / z) ^ 2

theorem hamlingRelSqError_def (p z p' z' : ℝ) :
    hamlingRelSqError p z p' z' = ((p - p') / p) ^ 2 + ((z - z') / z) ^ 2 := by rfl

/-- Reconstructed Hamling odds-ratio exposure controls
$B_i(a_0, b_0) = (1 + b_0 / (a_0 R_i)) / (V_i - 1/a_0 - 1/b_0)$. -/
noncomputable def hamlingORControls (R V : Fin n → ℝ) (a₀ b₀ : ℝ) (i : Fin n) : ℝ :=
  (1 + b₀ / (a₀ * R i)) / (V i - 1 / a₀ - 1 / b₀)

theorem hamlingORControls_def (R V : Fin n → ℝ) (a₀ b₀ : ℝ) :
    hamlingORControls R V a₀ b₀ =
      fun i ↦ (1 + b₀ / (a₀ * R i)) / (V i - 1 / a₀ - 1 / b₀) := by rfl

@[simp]
theorem hamlingORControls_apply (R V : Fin n → ℝ) (a₀ b₀ : ℝ) (i : Fin n) :
    hamlingORControls R V a₀ b₀ i = (1 + b₀ / (a₀ * R i)) / (V i - 1 / a₀ - 1 / b₀) := by rfl

/-- Reconstructed Hamling odds-ratio exposure cases
$A_i(a_0, b_0) = (1 + a_0 R_i / b_0) / (V_i - 1/a_0 - 1/b_0)$. -/
noncomputable def hamlingORCases (R V : Fin n → ℝ) (a₀ b₀ : ℝ) (i : Fin n) : ℝ :=
  (1 + a₀ * R i / b₀) / (V i - 1 / a₀ - 1 / b₀)

theorem hamlingORCases_def (R V : Fin n → ℝ) (a₀ b₀ : ℝ) :
    hamlingORCases R V a₀ b₀ =
      fun i ↦ (1 + a₀ * R i / b₀) / (V i - 1 / a₀ - 1 / b₀) := by rfl

@[simp]
theorem hamlingORCases_apply (R V : Fin n → ℝ) (a₀ b₀ : ℝ) (i : Fin n) :
    hamlingORCases R V a₀ b₀ i = (1 + a₀ * R i / b₀) / (V i - 1 / a₀ - 1 / b₀) := by rfl

/-- First Hamling OR residual $f_1(a_0, b_0) = \frac{1-p}{p} b_0 - \sum_{i=1}^n B_i(a_0, b_0)$. -/
noncomputable def hamlingORResidual₁ (R V : Fin n → ℝ) (p a₀ b₀ : ℝ) : ℝ :=
  (1 - p) / p * b₀ - ∑ i, hamlingORControls R V a₀ b₀ i

theorem hamlingORResidual₁_def (R V : Fin n → ℝ) (p a₀ b₀ : ℝ) :
    hamlingORResidual₁ R V p a₀ b₀ =
      (1 - p) / p * b₀ - ∑ i, hamlingORControls R V a₀ b₀ i := by rfl

/-- Second Hamling OR residual
$f_2(a_0, b_0) = \frac{1}{zp} b_0 - a_0 - \sum_{i=1}^n A_i(a_0, b_0)$. -/
noncomputable def hamlingORResidual₂ (R V : Fin n → ℝ) (p z a₀ b₀ : ℝ) : ℝ :=
  1 / (z * p) * b₀ - a₀ - ∑ i, hamlingORCases R V a₀ b₀ i

theorem hamlingORResidual₂_def (R V : Fin n → ℝ) (p z a₀ b₀ : ℝ) :
    hamlingORResidual₂ R V p z a₀ b₀ =
      1 / (z * p) * b₀ - a₀ - ∑ i, hamlingORCases R V a₀ b₀ i := by rfl

/-- Predicate that $(a_0, b_0)$ solves the two-equation Hamling odds-ratio nonlinear system with
non-vanishing variance denominators $V_i - 1/a_0 - 1/b_0 \neq 0$. -/
def IsHamlingORSolution (R V : Fin n → ℝ) (p z a₀ b₀ : ℝ) : Prop :=
  (∀ i, V i - 1 / a₀ - 1 / b₀ ≠ 0) ∧
    (1 - p) / p * b₀ = (∑ i, hamlingORControls R V a₀ b₀ i) ∧
    1 / (z * p) * b₀ - a₀ = ∑ i, hamlingORCases R V a₀ b₀ i

@[simp]
theorem isHamlingORSolution_iff {R V : Fin n → ℝ} {p z a₀ b₀ : ℝ} :
    IsHamlingORSolution R V p z a₀ b₀ ↔
      (∀ i, V i - 1 / a₀ - 1 / b₀ ≠ 0) ∧
        (1 - p) / p * b₀ = (∑ i, hamlingORControls R V a₀ b₀ i) ∧
        1 / (z * p) * b₀ - a₀ = ∑ i, hamlingORCases R V a₀ b₀ i := by rfl

/-- Sum of reciprocal effect ratios $r_1 = \sum_{i=1}^n 1 / R_i$. -/
noncomputable def hamlingInvSum (R : Fin n → ℝ) : ℝ :=
  ∑ i, 1 / R i

theorem hamlingInvSum_def (R : Fin n → ℝ) : hamlingInvSum R = ∑ i, 1 / R i := by rfl

@[simp]
theorem hamlingInvSum_apply (R : Fin n → ℝ) : hamlingInvSum R = ∑ i, 1 / R i := by rfl

/-- Sum of effect ratios $r_2 = \sum_{i=1}^n R_i$. -/
def hamlingSum (R : Fin n → ℝ) : ℝ :=
  ∑ i, R i

theorem hamlingSum_def (R : Fin n → ℝ) : hamlingSum R = ∑ i, R i := by rfl

@[simp]
theorem hamlingSum_apply (R : Fin n → ℝ) : hamlingSum R = ∑ i, R i := by rfl

/-- Quadratic discriminant $D$ of the equal-variance Hamling odds-ratio system. -/
noncomputable def hamlingORDiscriminant (n : ℕ) (R : Fin n → ℝ) (p z : ℝ) : ℝ :=
  let m : ℝ := n
  let r₁ := hamlingInvSum R
  let r₂ := hamlingSum R
  m ^ 2 * p ^ 2 * z ^ 2 - 2 * m ^ 2 * p * z ^ 2 + 2 * m ^ 2 * p * z +
    m ^ 2 * z ^ 2 - 2 * m ^ 2 * z + m ^ 2 -
    2 * m * p ^ 2 * r₁ * z ^ 2 + 2 * m * p * r₁ * z ^ 2 + 2 * m * p * r₁ * z +
    p ^ 2 * r₁ ^ 2 * z ^ 2 - 4 * p * r₁ * r₂ * z + 4 * r₁ * r₂ * z

theorem hamlingORDiscriminant_def (n : ℕ) (R : Fin n → ℝ) (p z : ℝ) :
    hamlingORDiscriminant n R p z =
      (n : ℝ) ^ 2 * p ^ 2 * z ^ 2 - 2 * (n : ℝ) ^ 2 * p * z ^ 2 + 2 * (n : ℝ) ^ 2 * p * z +
        (n : ℝ) ^ 2 * z ^ 2 - 2 * (n : ℝ) ^ 2 * z + (n : ℝ) ^ 2 -
        2 * (n : ℝ) * p ^ 2 * hamlingInvSum R * z ^ 2 +
        2 * (n : ℝ) * p * hamlingInvSum R * z ^ 2 +
        2 * (n : ℝ) * p * hamlingInvSum R * z +
        p ^ 2 * hamlingInvSum R ^ 2 * z ^ 2 -
        4 * p * hamlingInvSum R * hamlingSum R * z +
        4 * hamlingInvSum R * hamlingSum R * z := by rfl

/-- Closed-form positive ratio $c = a_0 / b_0$ for the equal-variance Hamling odds-ratio system. -/
noncomputable def hamlingORRatioSol (n : ℕ) (R : Fin n → ℝ) (p z : ℝ) : ℝ :=
  let m : ℝ := n
  let r₁ := hamlingInvSum R
  let r₂ := hamlingSum R
  (m * p * z - m * z + m - p * r₁ * z + Real.sqrt (hamlingORDiscriminant n R p z)) /
    (2 * z * (m * p + (1 - p) * r₂))

theorem hamlingORRatioSol_def (n : ℕ) (R : Fin n → ℝ) (p z : ℝ) :
    hamlingORRatioSol n R p z =
      ((n : ℝ) * p * z - (n : ℝ) * z + (n : ℝ) - p * hamlingInvSum R * z +
          Real.sqrt (hamlingORDiscriminant n R p z)) /
        (2 * z * ((n : ℝ) * p + (1 - p) * hamlingSum R)) := by rfl

/-- Closed-form reference-group controls $b_0$ for the equal-variance Hamling odds-ratio system
with common variance $v > 0$. -/
noncomputable def hamlingORRefControlsSol (n : ℕ) (R : Fin n → ℝ) (v p z : ℝ) : ℝ :=
  let c := hamlingORRatioSol n R p z
  (1 / v) * (p / (1 - p) * ((n : ℝ) + hamlingInvSum R / c) + 1 + 1 / c)

theorem hamlingORRefControlsSol_def (n : ℕ) (R : Fin n → ℝ) (v p z : ℝ) :
    hamlingORRefControlsSol n R v p z =
      (1 / v) * (p / (1 - p) * ((n : ℝ) + hamlingInvSum R / hamlingORRatioSol n R p z) +
        1 + 1 / hamlingORRatioSol n R p z) := by rfl

/-- Closed-form reference-group cases $a_0 = c b_0$ for the equal-variance Hamling odds-ratio
system with common variance $v > 0$. -/
noncomputable def hamlingORRefCasesSol (n : ℕ) (R : Fin n → ℝ) (v p z : ℝ) : ℝ :=
  hamlingORRatioSol n R p z * hamlingORRefControlsSol n R v p z

theorem hamlingORRefCasesSol_def (n : ℕ) (R : Fin n → ℝ) (v p z : ℝ) :
    hamlingORRefCasesSol n R v p z =
      hamlingORRatioSol n R p z * hamlingORRefControlsSol n R v p z := by rfl

/-- Reconstructed Hamling relative-risk exposure cases
$A_i(a_0, b_0) = (1 - a_0 R_i / b_0) / (V_i - 1/a_0 + 1/b_0)$. -/
noncomputable def hamlingRRCases (R V : Fin n → ℝ) (a₀ b₀ : ℝ) (i : Fin n) : ℝ :=
  (1 - a₀ * R i / b₀) / (V i - 1 / a₀ + 1 / b₀)

theorem hamlingRRCases_def (R V : Fin n → ℝ) (a₀ b₀ : ℝ) :
    hamlingRRCases R V a₀ b₀ =
      fun i ↦ (1 - a₀ * R i / b₀) / (V i - 1 / a₀ + 1 / b₀) := by rfl

@[simp]
theorem hamlingRRCases_apply (R V : Fin n → ℝ) (a₀ b₀ : ℝ) (i : Fin n) :
    hamlingRRCases R V a₀ b₀ i = (1 - a₀ * R i / b₀) / (V i - 1 / a₀ + 1 / b₀) := by rfl

/-- Reconstructed Hamling relative-risk exposure group totals
$B_i(a_0, b_0) = (b_0 / (a_0 R_i) - 1) / (V_i - 1/a_0 + 1/b_0)$. -/
noncomputable def hamlingRRTotals (R V : Fin n → ℝ) (a₀ b₀ : ℝ) (i : Fin n) : ℝ :=
  (b₀ / (a₀ * R i) - 1) / (V i - 1 / a₀ + 1 / b₀)

theorem hamlingRRTotals_def (R V : Fin n → ℝ) (a₀ b₀ : ℝ) :
    hamlingRRTotals R V a₀ b₀ =
      fun i ↦ (b₀ / (a₀ * R i) - 1) / (V i - 1 / a₀ + 1 / b₀) := by rfl

@[simp]
theorem hamlingRRTotals_apply (R V : Fin n → ℝ) (a₀ b₀ : ℝ) (i : Fin n) :
    hamlingRRTotals R V a₀ b₀ i = (b₀ / (a₀ * R i) - 1) / (V i - 1 / a₀ + 1 / b₀) := by rfl

/-- Predicate that $(a_0, b_0)$ solves the two-equation Hamling relative-risk nonlinear system
with non-vanishing denominators $V_i - 1/a_0 + 1/b_0 \neq 0$. -/
def IsHamlingRRSolution (R V : Fin n → ℝ) (p z a₀ b₀ : ℝ) : Prop :=
  (∀ i, V i - 1 / a₀ + 1 / b₀ ≠ 0) ∧
    (1 - p) / p * b₀ = (∑ i, hamlingRRTotals R V a₀ b₀ i) ∧
    1 / (z * p) * b₀ - a₀ = ∑ i, hamlingRRCases R V a₀ b₀ i

@[simp]
theorem isHamlingRRSolution_iff {R V : Fin n → ℝ} {p z a₀ b₀ : ℝ} :
    IsHamlingRRSolution R V p z a₀ b₀ ↔
      (∀ i, V i - 1 / a₀ + 1 / b₀ ≠ 0) ∧
        (1 - p) / p * b₀ = (∑ i, hamlingRRTotals R V a₀ b₀ i) ∧
        1 / (z * p) * b₀ - a₀ = ∑ i, hamlingRRCases R V a₀ b₀ i := by rfl

/-- Full pseudo-count feasibility for the Hamling relative-risk nonlinear system:
$0 < a_0 < b_0$, positive variance denominators $V_i - 1/a_0 + 1/b_0 > 0$, and strictly valid
exposure cases vs. totals $0 < A_i(a_0, b_0) < B_i(a_0, b_0)$ solving `IsHamlingRRSolution`. -/
def IsFeasibleHamlingRRSolution (R V : Fin n → ℝ) (p z a₀ b₀ : ℝ) : Prop :=
  0 < a₀ ∧ a₀ < b₀ ∧
    (∀ i, 0 < V i - 1 / a₀ + 1 / b₀) ∧
    (∀ i, 0 < hamlingRRCases R V a₀ b₀ i ∧
      hamlingRRCases R V a₀ b₀ i < hamlingRRTotals R V a₀ b₀ i) ∧
    IsHamlingRRSolution R V p z a₀ b₀

@[simp]
theorem isFeasibleHamlingRRSolution_iff {R V : Fin n → ℝ} {p z a₀ b₀ : ℝ} :
    IsFeasibleHamlingRRSolution R V p z a₀ b₀ ↔
      0 < a₀ ∧ a₀ < b₀ ∧
        (∀ i, 0 < V i - 1 / a₀ + 1 / b₀) ∧
        (∀ i, 0 < hamlingRRCases R V a₀ b₀ i ∧
          hamlingRRCases R V a₀ b₀ i < hamlingRRTotals R V a₀ b₀ i) ∧
        IsHamlingRRSolution R V p z a₀ b₀ := by rfl

/-- Quadratic discriminant
$D = (n(pz - z - 1) - r_1 z p)^2 - 4 r_1 (n z p + r_2 z - r_2 p z)$
of the equal-variance Hamling relative-risk system. -/
noncomputable def hamlingRRDiscriminant (n : ℕ) (R : Fin n → ℝ) (p z : ℝ) : ℝ :=
  let m : ℝ := n
  let r₁ := hamlingInvSum R
  let r₂ := hamlingSum R
  (m * (p * z - z - 1) - r₁ * z * p) ^ 2 - 4 * r₁ * (m * z * p + r₂ * z - r₂ * p * z)

theorem hamlingRRDiscriminant_def (n : ℕ) (R : Fin n → ℝ) (p z : ℝ) :
    hamlingRRDiscriminant n R p z =
      ((n : ℝ) * (p * z - z - 1) - hamlingInvSum R * z * p) ^ 2 -
        4 * hamlingInvSum R *
          ((n : ℝ) * z * p + hamlingSum R * z - hamlingSum R * p * z) := by rfl

/-- Upper quadratic root $c_+ = (n(z - pz + 1) + p r_1 z + \sqrt{D}) / (2 z (n p + (1 - p) r_2))$
for the equal-variance Hamling relative-risk ratio equation. -/
noncomputable def hamlingRRRatioPlus (n : ℕ) (R : Fin n → ℝ) (p z : ℝ) : ℝ :=
  let m : ℝ := n
  let r₁ := hamlingInvSum R
  let r₂ := hamlingSum R
  (m * (z - p * z + 1) + p * r₁ * z + Real.sqrt (hamlingRRDiscriminant n R p z)) /
    (2 * z * (m * p + (1 - p) * r₂))

theorem hamlingRRRatioPlus_def (n : ℕ) (R : Fin n → ℝ) (p z : ℝ) :
    hamlingRRRatioPlus n R p z =
      ((n : ℝ) * (z - p * z + 1) + p * hamlingInvSum R * z +
          Real.sqrt (hamlingRRDiscriminant n R p z)) /
        (2 * z * ((n : ℝ) * p + (1 - p) * hamlingSum R)) := by rfl

/-- Lower quadratic root $c_- = (n(z - pz + 1) + p r_1 z - \sqrt{D}) / (2 z (n p + (1 - p) r_2))$
for the equal-variance Hamling relative-risk ratio equation. -/
noncomputable def hamlingRRRatioMinus (n : ℕ) (R : Fin n → ℝ) (p z : ℝ) : ℝ :=
  let m : ℝ := n
  let r₁ := hamlingInvSum R
  let r₂ := hamlingSum R
  (m * (z - p * z + 1) + p * r₁ * z - Real.sqrt (hamlingRRDiscriminant n R p z)) /
    (2 * z * (m * p + (1 - p) * r₂))

theorem hamlingRRRatioMinus_def (n : ℕ) (R : Fin n → ℝ) (p z : ℝ) :
    hamlingRRRatioMinus n R p z =
      ((n : ℝ) * (z - p * z + 1) + p * hamlingInvSum R * z -
          Real.sqrt (hamlingRRDiscriminant n R p z)) /
        (2 * z * ((n : ℝ) * p + (1 - p) * hamlingSum R)) := by rfl

/-- Reconstructed reference-group total
$b_0(c) = \frac{1}{v c}\left(\frac{p}{1 - p}(r_1 - c n) + (1 - c)\right)$
for a candidate ratio $c = a_0 / b_0$ in the equal-variance Hamling relative-risk system. -/
noncomputable def hamlingRRRefTotalsOfRatio (n : ℕ) (R : Fin n → ℝ) (v p c : ℝ) : ℝ :=
  (1 / (v * c)) * (p / (1 - p) * (hamlingInvSum R - c * (n : ℝ)) + (1 - c))

theorem hamlingRRRefTotalsOfRatio_def (n : ℕ) (R : Fin n → ℝ) (v p c : ℝ) :
    hamlingRRRefTotalsOfRatio n R v p c =
      (1 / (v * c)) * (p / (1 - p) * (hamlingInvSum R - c * (n : ℝ)) + (1 - c)) := by rfl

/-- Reconstructed reference-group cases $a_0(c) = c \, b_0(c)$ for a candidate ratio $c$ in the
equal-variance Hamling relative-risk system. -/
noncomputable def hamlingRRRefCasesOfRatio (n : ℕ) (R : Fin n → ℝ) (v p c : ℝ) : ℝ :=
  c * hamlingRRRefTotalsOfRatio n R v p c

theorem hamlingRRRefCasesOfRatio_def (n : ℕ) (R : Fin n → ℝ) (v p c : ℝ) :
    hamlingRRRefCasesOfRatio n R v p c = c * hamlingRRRefTotalsOfRatio n R v p c := by rfl

end HamlingFormulations

end Papers.arxiv_2404_11678
