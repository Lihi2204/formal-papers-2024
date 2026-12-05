module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Schmitz, Manuel Schaller, Matthias
   Voigt, Karl Worthmann, "Fast and memory-efficient optimization for large-scale data-driven
   predictive control", arXiv:2402.13090 (v1), https://arxiv.org/abs/2402.13090. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.AugmentedLagrangian.LinearAugmentedLagrangian
public import Papers.arxiv_2402_13090.BFGSTermination
public import Papers.arxiv_2402_13090.DFTFactorization
public import Papers.arxiv_2402_13090.OCPEquivalence

/-!
# Augmented Lagrangian Subproblem, DeePC BFGS Termination, and Matrix-Free DFT Coupling

This module formalizes the augmented Lagrangian subproblem model, quadratic expansion and constant-
term discrepancy analysis, Euclidean Fréchet gradient, finite-rank BFGS subproblem termination, and
matrix-free DFT evaluation from Section 4 (`main.tex`, lines 296–370) of Philipp Schmitz, Manuel
Schaller, Matthias Voigt, and Karl Worthmann, *"Fast and memory-efficient optimization for
large-scale data-driven predictive control"* (`arXiv:2402.13090v1`):

1. **Augmented Lagrangian objective and quadratic expansion**: `augLagrangian`, its Hilbert-space
   bridge `augLagrangian_eq_linearAugLagrangian` to `Optimization.linearAugLagrangian`, quadratic
   model coefficients (`augLagHessian`, `augLagLinearVec`, `augLagConst`), the repaired quadratic
   identity `augLagrangian_eq_expanded` (`augLagrangian_eq_quadModel`), and the exact difference
   formula and controllable DeePC counterexample for the constant-term sign discrepancy in the
   displayed expansion (`main.tex:304–306`).
2. **Subproblem gradient, DeePC BFGS termination, and matrix-free DFT evaluation**:
   `augLagrangianGrad`, genuine Euclidean Fréchet gradient `hasGradientAt_augLagrangian`, positive
   semidefiniteness, kernel invariance, rank invariance, and range compatibility of `augLagHessian`,
   direct $\le m L + n$-step termination of the inner BFGS solver on rank-deficient DeePC
   subproblems (`deePC_bfgsQuadSeq_terminates_le_rank`, `deePC_bfgsQuadRun_converges_le_rank`), and
   matrix-free DFT evaluation of $\mathcal{S} z$ and $\nabla_z \mathcal{L}(z, \lambda; \mu)$
   (`dftDeePCMatrixSMulVec`, `dftAugLagrangianGrad`).

## Main declarations

- `Papers.«arxiv-2402.13090».augLagrangian`,
  `Papers.«arxiv-2402.13090».augLagrangian_eq_linearAugLagrangian`,
  `Papers.«arxiv-2402.13090».augLagHessian`, `Papers.«arxiv-2402.13090».augLagLinearVec`,
  `Papers.«arxiv-2402.13090».augLagConst`, `Papers.«arxiv-2402.13090».augLagrangian_eq_expanded`,
  `Papers.«arxiv-2402.13090».augLagrangian_eq_quadModel`,
  `Papers.«arxiv-2402.13090».augLagrangianPaperLiteralQuadratic`,
  `Papers.«arxiv-2402.13090».augLagrangian_sub_paperLiteralQuadratic`,
  `Papers.«arxiv-2402.13090».augLagrangian_eq_paperLiteralQuadratic_iff`,
  `Papers.«arxiv-2402.13090».deePC_shiftData_augLagrangian_ne_paperLiteralQuadratic`.
- `Papers.«arxiv-2402.13090».augLagrangianGrad`,
  `Papers.«arxiv-2402.13090».augLagrangianGrad_eq_quadGrad`,
  `Papers.«arxiv-2402.13090».hasGradientAt_augLagrangian`,
  `Papers.«arxiv-2402.13090».posSemidef_augLagHessian`,
  `Papers.«arxiv-2402.13090».ker_augLagHessian_eq_ker`,
  `Papers.«arxiv-2402.13090».rank_augLagHessian_eq_rank`,
  `Papers.«arxiv-2402.13090».augLagLinearVec_mem_range_augLagHessian`,
  `Papers.«arxiv-2402.13090».exists_isMinOn_augLagrangian`,
  `Papers.«arxiv-2402.13090».deePC_bfgsQuadSeq_terminates_le_rank`,
  `Papers.«arxiv-2402.13090».deePC_bfgsQuadRun_converges_le_rank`,
  `Papers.«arxiv-2402.13090».dftDeePCMatrixSMulVec`,
  `Papers.«arxiv-2402.13090».dftDeePCMatrixSMulVec_eq`,
  `Papers.«arxiv-2402.13090».dftAugLagrangianGrad`,
  `Papers.«arxiv-2402.13090».dftAugLagrangianGrad_eq`.

## Source correspondence

In `main.tex` (`arXiv:2402.13090v1`):
- Section 4.1, augmented Lagrangian definition and quadratic expansion (`main.tex:301–312`):
  `augLagrangian`, `augLagrangian_eq_linearAugLagrangian`, `augLagHessian`, `augLagLinearVec`,
  `augLagConst`, `augLagrangian_eq_expanded`, `augLagrangian_eq_quadModel`,
  `augLagrangianPaperLiteralQuadratic`, `augLagrangian_sub_paperLiteralQuadratic`,
  `deePC_shiftData_augLagrangian_ne_paperLiteralQuadratic`.
- Section 4.2 and Section 3.2 DFT–BFGS coupling (`main.tex:260, 297, 333–370`):
  `augLagrangianGrad`, `hasGradientAt_augLagrangian`, `deePC_bfgsQuadSeq_terminates_le_rank`,
  `deePC_bfgsQuadRun_converges_le_rank`, `dftDeePCMatrixSMulVec_eq`, `dftAugLagrangianGrad_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2402_13090

open Filter Matrix Optimization Set Topology
open scoped InnerProductSpace Kronecker

/-! ### 1. Augmented Lagrangian function and quadratic expansion -/

section AugmentedLagrangianModel

/-- Augmented Lagrangian function
`L(z, λ; μ) = (1 / 2) zᵀ S z + (μ / 2) ‖P z - x⁰‖₂² - λᵀ (P z - x⁰)` for the linearly constrained
quadratic program `min_z (1 / 2) zᵀ S z` subject to `P z = x⁰`. -/
noncomputable def augLagrangian {n q : ℕ} (S : Matrix (Fin q) (Fin q) ℝ)
    (P : Matrix (Fin n) (Fin q) ℝ) (xInit : Fin n → ℝ)
    (z : Fin q → ℝ) (lam : Fin n → ℝ) (mu : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (z ⬝ᵥ (S *ᵥ z)) +
    (mu / 2) * ‖WithLp.toLp 2 (P *ᵥ z - xInit)‖ ^ 2 -
    lam ⬝ᵥ (P *ᵥ z - xInit)

/-- Definitional unfolding of `augLagrangian`. -/
theorem augLagrangian_def {n q : ℕ} (S : Matrix (Fin q) (Fin q) ℝ)
    (P : Matrix (Fin n) (Fin q) ℝ) (xInit : Fin n → ℝ)
    (z : Fin q → ℝ) (lam : Fin n → ℝ) (mu : ℝ) :
    augLagrangian S P xInit z lam mu =
      (1 / 2 : ℝ) * (z ⬝ᵥ (S *ᵥ z)) +
        (mu / 2) * ‖WithLp.toLp 2 (P *ᵥ z - xInit)‖ ^ 2 -
        lam ⬝ᵥ (P *ᵥ z - xInit) := rfl

private lemma norm_sq_toLp_eq_dotProduct {d : ℕ} (v : Fin d → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [dotProduct, sq]

/-- Exact bridge from `augLagrangian` (using the sign convention `-λᵀ (P z - x⁰)`) to
`Optimization.linearAugLagrangian` on `EuclideanSpace ℝ (Fin q)` and `EuclideanSpace ℝ (Fin n)`
with dual argument `-WithLp.toLp 2 lam`. -/
theorem augLagrangian_eq_linearAugLagrangian {n q : ℕ} (S : Matrix (Fin q) (Fin q) ℝ)
    (P : Matrix (Fin n) (Fin q) ℝ) (xInit : Fin n → ℝ)
    (z : Fin q → ℝ) (lam : Fin n → ℝ) (mu : ℝ) :
    augLagrangian S P xInit z lam mu =
      linearAugLagrangian (fun w : EuclideanSpace ℝ (Fin q) ↦ docpCost S w.ofLp)
        (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin P))
        (WithLp.toLp 2 xInit) mu (WithLp.toLp 2 z) (-WithLp.toLp 2 lam) := by
  rw [augLagrangian_def, linearAugLagrangian_def, docpCost_def]
  have hP : LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin P) (WithLp.toLp 2 z) -
      WithLp.toLp 2 xInit = WithLp.toLp 2 (P *ᵥ z - xInit) := by
    ext i
    rfl
  rw [hP, inner_neg_left, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct_comm (P *ᵥ z - xInit) lam]
  ring

/-- Augmented Lagrangian Hessian matrix `S + μ Pᵀ P`. -/
def augLagHessian {n q : ℕ} (S : Matrix (Fin q) (Fin q) ℝ) (P : Matrix (Fin n) (Fin q) ℝ)
    (mu : ℝ) : Matrix (Fin q) (Fin q) ℝ :=
  S + mu • (Pᵀ * P)

/-- Definitional unfolding of `augLagHessian`. -/
theorem augLagHessian_def {n q : ℕ} (S : Matrix (Fin q) (Fin q) ℝ) (P : Matrix (Fin n) (Fin q) ℝ)
    (mu : ℝ) :
    augLagHessian S P mu = S + mu • (Pᵀ * P) := rfl

@[simp, grind =]
theorem augLagHessian_apply {n q : ℕ} (S : Matrix (Fin q) (Fin q) ℝ)
    (P : Matrix (Fin n) (Fin q) ℝ) (mu : ℝ) (i j : Fin q) :
    augLagHessian S P mu i j = S i j + mu * (Pᵀ * P) i j := rfl

/-- Linear cost vector `Pᵀ (μ x⁰ + λ)` in the quadratic expansion of `augLagrangian`. -/
def augLagLinearVec {n q : ℕ} (P : Matrix (Fin n) (Fin q) ℝ) (xInit lam : Fin n → ℝ)
    (mu : ℝ) : Fin q → ℝ :=
  Pᵀ *ᵥ (mu • xInit + lam)

/-- Definitional unfolding of `augLagLinearVec`. -/
theorem augLagLinearVec_def {n q : ℕ} (P : Matrix (Fin n) (Fin q) ℝ) (xInit lam : Fin n → ℝ)
    (mu : ℝ) :
    augLagLinearVec P xInit lam mu = Pᵀ *ᵥ (mu • xInit + lam) := rfl

@[simp, grind =]
theorem augLagLinearVec_apply {n q : ℕ} (P : Matrix (Fin n) (Fin q) ℝ) (xInit lam : Fin n → ℝ)
    (mu : ℝ) (j : Fin q) :
    augLagLinearVec P xInit lam mu j = (Pᵀ *ᵥ (mu • xInit + lam)) j := rfl

/-- Constant term `((μ / 2) x⁰ + λ)ᵀ x⁰` in the quadratic expansion of `augLagrangian`. -/
noncomputable def augLagConst {n : ℕ} (xInit lam : Fin n → ℝ) (mu : ℝ) : ℝ :=
  ((mu / 2) • xInit + lam) ⬝ᵥ xInit

/-- Definitional unfolding of `augLagConst`. -/
theorem augLagConst_def {n : ℕ} (xInit lam : Fin n → ℝ) (mu : ℝ) :
    augLagConst xInit lam mu = ((mu / 2) • xInit + lam) ⬝ᵥ xInit := rfl

/-- Expanded quadratic identity for `augLagrangian`:
`L(z, λ; μ) = (1 / 2) zᵀ (S + μ Pᵀ P) z - (μ x⁰ + λ)ᵀ P z + ((μ / 2) x⁰ + λ)ᵀ x⁰`. -/
theorem augLagrangian_eq_expanded {n q : ℕ} (S : Matrix (Fin q) (Fin q) ℝ)
    (P : Matrix (Fin n) (Fin q) ℝ) (xInit : Fin n → ℝ)
    (z : Fin q → ℝ) (lam : Fin n → ℝ) (mu : ℝ) :
    augLagrangian S P xInit z lam mu =
      (1 / 2 : ℝ) * (z ⬝ᵥ ((S + mu • (Pᵀ * P)) *ᵥ z)) -
        (mu • xInit + lam) ⬝ᵥ (P *ᵥ z) +
        ((mu / 2) • xInit + lam) ⬝ᵥ xInit := by
  rw [augLagrangian_def, norm_sq_toLp_eq_dotProduct]
  have hPz : (P *ᵥ z) ⬝ᵥ (P *ᵥ z) = z ⬝ᵥ ((Pᵀ * P) *ᵥ z) := by
    rw [← mulVec_mulVec, dotProduct_transpose_mulVec, dotProduct_comm]
  have hcomm : xInit ⬝ᵥ (P *ᵥ z) = (P *ᵥ z) ⬝ᵥ xInit := dotProduct_comm _ _
  simp only [sub_dotProduct, dotProduct_sub, add_mulVec, smul_mulVec, dotProduct_add,
    dotProduct_smul, add_dotProduct, smul_dotProduct, smul_eq_mul, hPz, hcomm]
  ring

/-- Exact identification of `augLagrangian S P xInit z lam mu` with `quadModel` for Hessian
`augLagHessian S P mu`, linear vector `augLagLinearVec P xInit lam mu`, and constant term
`augLagConst xInit lam mu`. -/
theorem augLagrangian_eq_quadModel {n q : ℕ} (S : Matrix (Fin q) (Fin q) ℝ)
    (P : Matrix (Fin n) (Fin q) ℝ) (xInit : Fin n → ℝ)
    (z : Fin q → ℝ) (lam : Fin n → ℝ) (mu : ℝ) :
    augLagrangian S P xInit z lam mu =
      quadModel (augLagHessian S P mu) (augLagLinearVec P xInit lam mu)
        (augLagConst xInit lam mu) z := by
  rw [augLagrangian_eq_expanded, quadModel_def, augLagHessian_def, augLagLinearVec_def,
    augLagConst_def, dotProduct_comm (Pᵀ *ᵥ (mu • xInit + lam)) z, dotProduct_transpose_mulVec]

/-- Quadratic expression differing from `augLagrangian` by a minus sign on `lam` in the
`z`-independent constant term `((μ / 2) • xInit - lam) ⬝ᵥ xInit`. -/
noncomputable def augLagrangianPaperLiteralQuadratic {n q : ℕ} (S : Matrix (Fin q) (Fin q) ℝ)
    (P : Matrix (Fin n) (Fin q) ℝ) (xInit : Fin n → ℝ)
    (z : Fin q → ℝ) (lam : Fin n → ℝ) (mu : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (z ⬝ᵥ ((S + mu • (Pᵀ * P)) *ᵥ z)) -
    (mu • xInit + lam) ⬝ᵥ (P *ᵥ z) +
    ((mu / 2) • xInit - lam) ⬝ᵥ xInit

/-- Definitional unfolding of `augLagrangianPaperLiteralQuadratic`. -/
theorem augLagrangianPaperLiteralQuadratic_def {n q : ℕ} (S : Matrix (Fin q) (Fin q) ℝ)
    (P : Matrix (Fin n) (Fin q) ℝ) (xInit : Fin n → ℝ)
    (z : Fin q → ℝ) (lam : Fin n → ℝ) (mu : ℝ) :
    augLagrangianPaperLiteralQuadratic S P xInit z lam mu =
      (1 / 2 : ℝ) * (z ⬝ᵥ ((S + mu • (Pᵀ * P)) *ᵥ z)) -
        (mu • xInit + lam) ⬝ᵥ (P *ᵥ z) +
        ((mu / 2) • xInit - lam) ⬝ᵥ xInit := rfl

/-- Exact constant-term difference `2 * (lam ⬝ᵥ xInit)` between `augLagrangian` and
`augLagrangianPaperLiteralQuadratic`. -/
theorem augLagrangian_sub_paperLiteralQuadratic {n q : ℕ} (S : Matrix (Fin q) (Fin q) ℝ)
    (P : Matrix (Fin n) (Fin q) ℝ) (xInit : Fin n → ℝ)
    (z : Fin q → ℝ) (lam : Fin n → ℝ) (mu : ℝ) :
    augLagrangian S P xInit z lam mu -
        augLagrangianPaperLiteralQuadratic S P xInit z lam mu =
      2 * (lam ⬝ᵥ xInit) := by
  simp only [augLagrangian_eq_expanded, augLagrangianPaperLiteralQuadratic_def,
    add_dotProduct, sub_dotProduct, smul_dotProduct, smul_eq_mul]
  ring

/-- `augLagrangian` agrees with `augLagrangianPaperLiteralQuadratic` if and only if `lam` and
`xInit` are orthogonal (`lam ⬝ᵥ xInit = 0`). -/
@[simp, grind =]
theorem augLagrangian_eq_paperLiteralQuadratic_iff {n q : ℕ} (S : Matrix (Fin q) (Fin q) ℝ)
    (P : Matrix (Fin n) (Fin q) ℝ) (xInit : Fin n → ℝ)
    (z : Fin q → ℝ) (lam : Fin n → ℝ) (mu : ℝ) :
    augLagrangian S P xInit z lam mu =
        augLagrangianPaperLiteralQuadratic S P xInit z lam mu ↔
      lam ⬝ᵥ xInit = 0 := by
  rw [← sub_eq_zero, augLagrangian_sub_paperLiteralQuadratic, mul_eq_zero]
  simp

/-- Concrete intended-domain DeePC counterexample on the controllable `2`-state shift-register
system `(shiftControllableA, shiftControllableB)` (`n = 2, m = 1, L = 2, N = 7`) with persistently
exciting data `(shiftDataX, shiftDataU)`, `Q = 1`, `R = 1`, `mu = 1`, `xInit = ![1, 0]`,
`lam = ![1, 0]`, and `z = 0`: all standing assumptions hold simultaneously while
`augLagrangian ≠ augLagrangianPaperLiteralQuadratic`. -/
theorem deePC_shiftData_augLagrangian_ne_paperLiteralQuadratic :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let S := deePCMatrixS 2 Q R shiftDataX shiftDataU
    let P := deePCMatrixP 2 shiftDataX
    Matrix.IsControllable shiftControllableA shiftControllableB ∧
      IsLTITrajectory shiftControllableA shiftControllableB shiftDataX shiftDataU ∧
      IsPersistentlyExciting (2 + 2) shiftDataU ∧
      Q.PosDef ∧ R.PosDef ∧ (0 : ℝ) < 1 ∧
      augLagrangian S P ![1, 0] 0 ![1, 0] 1 ≠
        augLagrangianPaperLiteralQuadratic S P ![1, 0] 0 ![1, 0] 1 := by
  dsimp only
  refine ⟨isControllable_shiftControllable, isLTITrajectory_shiftData,
    isPersistentlyExciting_shiftDataU, Matrix.PosDef.one, Matrix.PosDef.one, zero_lt_one, ?_⟩
  rw [ne_eq, augLagrangian_eq_paperLiteralQuadratic_iff]
  norm_num [dotProduct, Fin.sum_univ_two]

end AugmentedLagrangianModel

/-! ### 2. Subproblem gradient, DeePC BFGS specialization, and matrix-free DFT evaluation -/

section SubproblemAndDFT

/-- Primal gradient `∇_z L(z, λ; μ) = (S + μ Pᵀ P) z - Pᵀ (μ x⁰ + λ)` of `augLagrangian`. -/
def augLagrangianGrad {n q : ℕ} (S : Matrix (Fin q) (Fin q) ℝ)
    (P : Matrix (Fin n) (Fin q) ℝ) (xInit : Fin n → ℝ)
    (z : Fin q → ℝ) (lam : Fin n → ℝ) (mu : ℝ) : Fin q → ℝ :=
  (S + mu • (Pᵀ * P)) *ᵥ z - Pᵀ *ᵥ (mu • xInit + lam)

/-- Definitional unfolding of `augLagrangianGrad`. -/
theorem augLagrangianGrad_def {n q : ℕ} (S : Matrix (Fin q) (Fin q) ℝ)
    (P : Matrix (Fin n) (Fin q) ℝ) (xInit : Fin n → ℝ)
    (z : Fin q → ℝ) (lam : Fin n → ℝ) (mu : ℝ) :
    augLagrangianGrad S P xInit z lam mu =
      (S + mu • (Pᵀ * P)) *ᵥ z - Pᵀ *ᵥ (mu • xInit + lam) := rfl

@[simp, grind =]
theorem augLagrangianGrad_apply {n q : ℕ} (S : Matrix (Fin q) (Fin q) ℝ)
    (P : Matrix (Fin n) (Fin q) ℝ) (xInit : Fin n → ℝ)
    (z : Fin q → ℝ) (lam : Fin n → ℝ) (mu : ℝ) (j : Fin q) :
    augLagrangianGrad S P xInit z lam mu j =
      ((S + mu • (Pᵀ * P)) *ᵥ z) j - (Pᵀ *ᵥ (mu • xInit + lam)) j := rfl

/-- Identification of `augLagrangianGrad` with `quadGrad` on `(augLagHessian, augLagLinearVec)`. -/
theorem augLagrangianGrad_eq_quadGrad {n q : ℕ} (S : Matrix (Fin q) (Fin q) ℝ)
    (P : Matrix (Fin n) (Fin q) ℝ) (xInit : Fin n → ℝ)
    (z : Fin q → ℝ) (lam : Fin n → ℝ) (mu : ℝ) :
    augLagrangianGrad S P xInit z lam mu =
      quadGrad (augLagHessian S P mu) (augLagLinearVec P xInit lam mu) z := by
  rw [augLagrangianGrad_def, quadGrad_def, augLagHessian_def, augLagLinearVec_def]

/-- Multiplier-residual form of `augLagrangianGrad`:
`∇_z L(z, λ; μ) = S z - Pᵀ (λ - μ (P z - x⁰))`. -/
theorem augLagrangianGrad_eq_mulVec_sub_transpose {n q : ℕ} (S : Matrix (Fin q) (Fin q) ℝ)
    (P : Matrix (Fin n) (Fin q) ℝ) (xInit : Fin n → ℝ)
    (z : Fin q → ℝ) (lam : Fin n → ℝ) (mu : ℝ) :
    augLagrangianGrad S P xInit z lam mu =
      S *ᵥ z - Pᵀ *ᵥ (lam - mu • (P *ᵥ z - xInit)) := by
  ext j
  simp only [augLagrangianGrad_def, add_mulVec, smul_mulVec, ← mulVec_mulVec, mulVec_add,
    mulVec_sub, mulVec_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Symmetry of `augLagHessian S P mu` whenever `S` is symmetric. -/
theorem isSymm_augLagHessian {n q : ℕ} {S : Matrix (Fin q) (Fin q) ℝ} (hS : S.IsSymm)
    (P : Matrix (Fin n) (Fin q) ℝ) (mu : ℝ) :
    (augLagHessian S P mu).IsSymm := by
  rw [augLagHessian_def]
  have hgram : (Pᵀ * P).IsSymm := by
    rw [IsSymm, transpose_mul, transpose_transpose]
  exact hS.add (hgram.smul mu)

/-- Euclidean Fréchet gradient of `w ↦ augLagrangian S P xInit w.ofLp lam mu` on
`EuclideanSpace ℝ (Fin q)` for symmetric `S`. -/
theorem hasGradientAt_augLagrangian {n q : ℕ} {S : Matrix (Fin q) (Fin q) ℝ} (hS : S.IsSymm)
    (P : Matrix (Fin n) (Fin q) ℝ) (xInit : Fin n → ℝ)
    (lam : Fin n → ℝ) (mu : ℝ) (z : EuclideanSpace ℝ (Fin q)) :
    HasGradientAt (fun w : EuclideanSpace ℝ (Fin q) ↦ augLagrangian S P xInit w.ofLp lam mu)
      (WithLp.toLp 2 (augLagrangianGrad S P xInit z.ofLp lam mu)) z := by
  have hfun : (fun w : EuclideanSpace ℝ (Fin q) ↦ augLagrangian S P xInit w.ofLp lam mu) =
      fun w : EuclideanSpace ℝ (Fin q) ↦
        quadModel (augLagHessian S P mu) (augLagLinearVec P xInit lam mu)
          (augLagConst xInit lam mu) w.ofLp :=
    funext fun w ↦ augLagrangian_eq_quadModel S P xInit w.ofLp lam mu
  rw [hfun, augLagrangianGrad_eq_quadGrad]
  exact hasGradientAt_quadModel (isSymm_augLagHessian hS P mu) _ _ z

/-- Positive semidefiniteness of `augLagHessian S P mu = S + μ Pᵀ P` for `S.PosSemidef` and
`0 ≤ mu`. -/
theorem posSemidef_augLagHessian {n q : ℕ} {S : Matrix (Fin q) (Fin q) ℝ} (hS : S.PosSemidef)
    (P : Matrix (Fin n) (Fin q) ℝ) {mu : ℝ} (hmu : 0 ≤ mu) :
    (augLagHessian S P mu).PosSemidef := by
  rw [augLagHessian_def]
  have hgram : (Pᵀ * P).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self P
  exact hS.add (hgram.smul hmu)

/-- Kernel invariance `ker(S + μ Pᵀ P) = ker(S)` whenever `S.PosSemidef`, `ker(S) ≤ ker(P)`, and
`0 ≤ mu`. -/
theorem ker_augLagHessian_eq_ker {n q : ℕ} {S : Matrix (Fin q) (Fin q) ℝ}
    {P : Matrix (Fin n) (Fin q) ℝ} {mu : ℝ}
    (hS : S.PosSemidef) (hker : LinearMap.ker S.mulVecLin ≤ LinearMap.ker P.mulVecLin)
    (hmu : 0 ≤ mu) :
    LinearMap.ker (augLagHessian S P mu).mulVecLin = LinearMap.ker S.mulVecLin := by
  ext z
  simp only [LinearMap.mem_ker, mulVecLin_apply]
  constructor
  · intro hz
    rw [augLagHessian_def, add_mulVec, smul_mulVec] at hz
    have hdot : z ⬝ᵥ (S *ᵥ z + mu • ((Pᵀ * P) *ᵥ z)) = 0 := by rw [hz, dotProduct_zero]
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul, ← mulVec_mulVec,
      dotProduct_transpose_mulVec] at hdot
    have hS_nn : 0 ≤ z ⬝ᵥ (S *ᵥ z) := by
      simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg z
    have hP_nn : 0 ≤ mu * ((P *ᵥ z) ⬝ᵥ (P *ᵥ z)) :=
      mul_nonneg hmu (by simpa only [star_trivial] using dotProduct_self_star_nonneg (P *ᵥ z))
    have hS_zero : star z ⬝ᵥ (S *ᵥ z) = 0 := by
      rw [star_trivial]
      linarith
    exact hS.dotProduct_mulVec_zero_iff.mp hS_zero
  · intro hz
    have hPz : P *ᵥ z = 0 := hker hz
    rw [augLagHessian_def, add_mulVec, smul_mulVec, ← mulVec_mulVec, hz, hPz, mulVec_zero,
      smul_zero, add_zero]

/-- Rank invariance `rank(S + μ Pᵀ P) = rank(S)` whenever `S.PosSemidef`, `ker(S) ≤ ker(P)`, and
`0 ≤ mu`. -/
theorem rank_augLagHessian_eq_rank {n q : ℕ} {S : Matrix (Fin q) (Fin q) ℝ}
    {P : Matrix (Fin n) (Fin q) ℝ} {mu : ℝ}
    (hS : S.PosSemidef) (hker : LinearMap.ker S.mulVecLin ≤ LinearMap.ker P.mulVecLin)
    (hmu : 0 ≤ mu) :
    (augLagHessian S P mu).rank = S.rank := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (augLagHessian S P mu).mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker S.mulVecLin
  change (augLagHessian S P mu).rank +
    Module.finrank ℝ (LinearMap.ker (augLagHessian S P mu).mulVecLin) = _ at h1
  change S.rank + Module.finrank ℝ (LinearMap.ker S.mulVecLin) = _ at h2
  rw [ker_augLagHessian_eq_ker hS hker hmu] at h1
  omega

private lemma transpose_mulVec_mem_range_of_isSymm_of_ker_le {n q : ℕ}
    {A : Matrix (Fin q) (Fin q) ℝ} {P : Matrix (Fin n) (Fin q) ℝ}
    (hA : A.IsSymm) (hker : LinearMap.ker A.mulVecLin ≤ LinearMap.ker P.mulVecLin)
    (v : Fin n → ℝ) :
    Pᵀ *ᵥ v ∈ LinearMap.range A.mulVecLin := by
  let R_A : Submodule ℝ (EuclideanSpace ℝ (Fin q)) := LinearMap.range (Matrix.toEuclideanLin A)
  have hmem : WithLp.toLp 2 (Pᵀ *ᵥ v) ∈ R_Aᗮᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    have hAu : A *ᵥ u.ofLp = 0 := by
      have horth := (Submodule.mem_orthogonal R_A u).mp hu
        (Matrix.toEuclideanLin A (WithLp.toLp 2 (A *ᵥ u.ofLp))) ⟨WithLp.toLp 2 (A *ᵥ u.ofLp), rfl⟩
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at horth
      have hself : u.ofLp ⬝ᵥ (A *ᵥ (A *ᵥ u.ofLp)) = (A *ᵥ u.ofLp) ⬝ᵥ (A *ᵥ u.ofLp) := by
        rw [hA.dotProduct_mulVec_comm]
      have h0 : star (A *ᵥ u.ofLp) ⬝ᵥ (A *ᵥ u.ofLp) = 0 := by
        rw [star_trivial, ← hself]
        exact horth
      exact dotProduct_star_self_eq_zero.mp h0
    have hPu : P *ᵥ u.ofLp = 0 := hker hAu
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm,
      dotProduct_transpose_mulVec, hPu, dotProduct_zero]
  rw [Submodule.orthogonal_orthogonal] at hmem
  obtain ⟨w, hw⟩ := hmem
  exact ⟨w.ofLp, congrArg WithLp.ofLp hw⟩

/-- Range compatibility `augLagLinearVec P xInit lam mu ∈ range(augLagHessian S P mu)` under
`S.PosSemidef`, `ker(S) ≤ ker(P)`, and `0 ≤ mu`, guaranteeing that the unconstrained augmented
Lagrangian subproblem is solvable for every `xInit` and `lam`. -/
theorem augLagLinearVec_mem_range_augLagHessian {n q : ℕ} {S : Matrix (Fin q) (Fin q) ℝ}
    {P : Matrix (Fin n) (Fin q) ℝ} {mu : ℝ}
    (hS : S.PosSemidef) (hker : LinearMap.ker S.mulVecLin ≤ LinearMap.ker P.mulVecLin)
    (hmu : 0 ≤ mu) (xInit lam : Fin n → ℝ) :
    augLagLinearVec P xInit lam mu ∈ LinearMap.range (augLagHessian S P mu).mulVecLin := by
  rw [augLagLinearVec_def]
  have hkerH : LinearMap.ker (augLagHessian S P mu).mulVecLin ≤ LinearMap.ker P.mulVecLin := by
    rw [ker_augLagHessian_eq_ker hS hker hmu]
    exact hker
  exact transpose_mulVec_mem_range_of_isSymm_of_ker_le
    (isSymm_augLagHessian hS.isHermitian.isSymm P mu) hkerH (mu • xInit + lam)

/-- Existence of a global minimizer `zStar` of `z ↦ augLagrangian S P xInit z lam mu` with zero
gradient under `S.PosSemidef`, `ker(S) ≤ ker(P)`, and `0 ≤ mu`. -/
theorem exists_isMinOn_augLagrangian {n q : ℕ} {S : Matrix (Fin q) (Fin q) ℝ}
    {P : Matrix (Fin n) (Fin q) ℝ} {mu : ℝ}
    (hS : S.PosSemidef) (hker : LinearMap.ker S.mulVecLin ≤ LinearMap.ker P.mulVecLin)
    (hmu : 0 ≤ mu) (xInit lam : Fin n → ℝ) :
    ∃ zStar : Fin q → ℝ,
      IsMinOn (fun z ↦ augLagrangian S P xInit z lam mu) Set.univ zStar ∧
        augLagrangianGrad S P xInit zStar lam mu = 0 := by
  obtain ⟨zStar, hzStar⟩ := augLagLinearVec_mem_range_augLagHessian hS hker hmu xInit lam
  have hgrad : quadGrad (augLagHessian S P mu) (augLagLinearVec P xInit lam mu) zStar = 0 := by
    rw [quadGrad_def]
    exact sub_eq_zero.mpr hzStar
  have hmin : IsMinOn (quadModel (augLagHessian S P mu) (augLagLinearVec P xInit lam mu)
      (augLagConst xInit lam mu)) Set.univ zStar :=
    (isMinOn_quadModel_univ_iff_quadGrad_eq_zero (posSemidef_augLagHessian hS P hmu) _ _
      zStar).mpr hgrad
  have hfun : (fun z ↦ augLagrangian S P xInit z lam mu) =
      quadModel (augLagHessian S P mu) (augLagLinearVec P xInit lam mu)
        (augLagConst xInit lam mu) :=
    funext fun z ↦ augLagrangian_eq_quadModel S P xInit z lam mu
  refine ⟨zStar, ?_, ?_⟩
  · rwa [hfun]
  · rwa [augLagrangianGrad_eq_quadGrad]

/-- Direct DeePC specialization of exact BFGS finite termination: for `1 ≤ L`, controllable
`(A, B)`, LTI data `(xTilde, uTilde)` with `uTilde` persistently exciting of order `L + n`,
`Q.PosDef`, `R.PosDef`, `0 ≤ mu`, and `st₀.H.PosDef`, the exact BFGS sequence on the DeePC
augmented Lagrangian reaches a global minimizer in at most `m * L + n` iterations, even when
`deePCMatrixS` is rank-deficient (`m * L + n < N - L + 1`). -/
theorem deePC_bfgsQuadSeq_terminates_le_rank {n m N L : ℕ} (hL : 1 ≤ L)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hctrl : Matrix.IsControllable A B)
    {xTilde : Fin N → Fin n → ℝ} {uTilde : Fin N → Fin m → ℝ}
    (htraj : IsLTITrajectory A B xTilde uTilde)
    (hpe : IsPersistentlyExciting (L + n) uTilde)
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef)
    (xInit lam : Fin n → ℝ) {mu : ℝ} (hmu : 0 ≤ mu)
    {st₀ : BFGSQuadState (N - L + 1)} (hH₀ : st₀.H.PosDef) :
    let S := deePCMatrixS L Q R xTilde uTilde
    let P := deePCMatrixP L xTilde
    let H_AL := augLagHessian S P mu
    let b_AL := augLagLinearVec P xInit lam mu
    ∃ j ≤ m * L + n,
      augLagrangianGrad S P xInit (bfgsQuadSeq H_AL b_AL st₀ j).z lam mu = 0 ∧
        IsMinOn (fun z ↦ augLagrangian S P xInit z lam mu) Set.univ
          (bfgsQuadSeq H_AL b_AL st₀ j).z := by
  intro S P H_AL b_AL
  have hS_psd := posSemidef_deePCMatrixS L hQ hR xTilde uTilde
  have hker := ker_deePCMatrixS_le_ker_deePCMatrixP L hQ hR xTilde uTilde
  have hH_psd := posSemidef_augLagHessian hS_psd P hmu
  have hb_mem := augLagLinearVec_mem_range_augLagHessian hS_psd hker hmu xInit lam
  have hrank : H_AL.rank = m * L + n :=
    (rank_augLagHessian_eq_rank hS_psd hker hmu).trans
      (rank_deePCMatrixS hL hctrl htraj hpe hQ hR)
  obtain ⟨j, hj_le, hg0, hmin⟩ := exists_le_rank_quadGrad_bfgsQuadSeq_eq_zero hH_psd hb_mem hH₀
  have hfun : (fun z ↦ augLagrangian S P xInit z lam mu) =
      quadModel H_AL b_AL (augLagConst xInit lam mu) :=
    funext fun z ↦ augLagrangian_eq_quadModel S P xInit z lam mu
  refine ⟨j, hrank ▸ hj_le, ?_, ?_⟩
  · rw [augLagrangianGrad_eq_quadGrad]
    exact hg0
  · rw [hfun]
    exact hmin (augLagConst xInit lam mu)

/-- Direct DeePC specialization of stopping-tolerance BFGS convergence: for every `0 < ε`,
`bfgsQuadRun` satisfies `‖WithLp.toLp 2 (augLagrangianGrad ...)‖ < ε` within `m * L + n` steps. -/
theorem deePC_bfgsQuadRun_converges_le_rank {n m N L : ℕ} (hL : 1 ≤ L)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hctrl : Matrix.IsControllable A B)
    {xTilde : Fin N → Fin n → ℝ} {uTilde : Fin N → Fin m → ℝ}
    (htraj : IsLTITrajectory A B xTilde uTilde)
    (hpe : IsPersistentlyExciting (L + n) uTilde)
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef)
    (xInit lam : Fin n → ℝ) {mu ε : ℝ} (hmu : 0 ≤ mu) (hε : 0 < ε)
    {st₀ : BFGSQuadState (N - L + 1)} (hH₀ : st₀.H.PosDef) :
    let S := deePCMatrixS L Q R xTilde uTilde
    let P := deePCMatrixP L xTilde
    let H_AL := augLagHessian S P mu
    let b_AL := augLagLinearVec P xInit lam mu
    ∃ j ≤ m * L + n,
      ‖WithLp.toLp 2 (augLagrangianGrad S P xInit
        (bfgsQuadRun H_AL b_AL ε st₀ j).z lam mu)‖ < ε := by
  intro S P H_AL b_AL
  have hS_psd := posSemidef_deePCMatrixS L hQ hR xTilde uTilde
  have hker := ker_deePCMatrixS_le_ker_deePCMatrixP L hQ hR xTilde uTilde
  have hH_psd := posSemidef_augLagHessian hS_psd P hmu
  have hb_mem := augLagLinearVec_mem_range_augLagHessian hS_psd hker hmu xInit lam
  have hrank : H_AL.rank = m * L + n :=
    (rank_augLagHessian_eq_rank hS_psd hker hmu).trans
      (rank_deePCMatrixS hL hctrl htraj hpe hQ hR)
  obtain ⟨j, hj_le, hj_lt⟩ := exists_le_rank_bfgsQuadRun_converged hH_psd hb_mem hH₀ hε
  refine ⟨j, hrank ▸ hj_le, ?_⟩
  rwa [augLagrangianGrad_eq_quadGrad]

/-- Matrix-free DFT evaluation of `deePCMatrixS L Q R xTilde uTilde *ᵥ z`, assembled solely from
`dftHankelMulVec`, `dftHankelTransposeMulVec`, `(1 ⊗ₖ Q)`, and `(1 ⊗ₖ R)` without forming
`blockHankel` or `deePCMatrixS`. -/
noncomputable def dftDeePCMatrixSMulVec {n m N : ℕ} [NeZero N] (L : ℕ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (xTilde : Fin N → Fin n → ℝ) (uTilde : Fin N → Fin m → ℝ)
    (z : Fin (N - L + 1) → ℝ) : Fin (N - L + 1) → ℝ :=
  let xTraj := dftHankelMulVec L xTilde z
  let uTraj := dftHankelMulVec L uTilde z
  dftHankelTransposeMulVec L xTilde (((1 : Matrix (Fin L) (Fin L) ℝ) ⊗ₖ Q) *ᵥ xTraj) +
    dftHankelTransposeMulVec L uTilde (((1 : Matrix (Fin L) (Fin L) ℝ) ⊗ₖ R) *ᵥ uTraj)

/-- Definitional unfolding of `dftDeePCMatrixSMulVec`. -/
theorem dftDeePCMatrixSMulVec_def {n m N : ℕ} [NeZero N] (L : ℕ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (xTilde : Fin N → Fin n → ℝ) (uTilde : Fin N → Fin m → ℝ)
    (z : Fin (N - L + 1) → ℝ) :
    dftDeePCMatrixSMulVec L Q R xTilde uTilde z =
      dftHankelTransposeMulVec L xTilde
        (((1 : Matrix (Fin L) (Fin L) ℝ) ⊗ₖ Q) *ᵥ dftHankelMulVec L xTilde z) +
      dftHankelTransposeMulVec L uTilde
        (((1 : Matrix (Fin L) (Fin L) ℝ) ⊗ₖ R) *ᵥ dftHankelMulVec L uTilde z) := rfl

/-- Exact agreement between `dftDeePCMatrixSMulVec` and `deePCMatrixS L Q R xTilde uTilde *ᵥ z` for
`1 ≤ L ≤ N`. -/
theorem dftDeePCMatrixSMulVec_eq {n m N L : ℕ} [NeZero N] (hL : 1 ≤ L) (hLN : L ≤ N)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (xTilde : Fin N → Fin n → ℝ) (uTilde : Fin N → Fin m → ℝ)
    (z : Fin (N - L + 1) → ℝ) :
    dftDeePCMatrixSMulVec L Q R xTilde uTilde z =
      deePCMatrixS L Q R xTilde uTilde *ᵥ z := by
  rw [dftDeePCMatrixSMulVec_def,
    dftHankelMulVec_eq_blockHankel_mulVec hL hLN xTilde z,
    dftHankelMulVec_eq_blockHankel_mulVec hL hLN uTilde z,
    dftHankelTransposeMulVec_eq_transpose_mulVec hL hLN xTilde,
    dftHankelTransposeMulVec_eq_transpose_mulVec hL hLN uTilde,
    deePCMatrixS_eq_add, add_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
    ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]

/-- Matrix-free DFT evaluation of the DeePC augmented Lagrangian gradient `∇_z L(z, λ; μ)` without
forming `blockHankel`, `deePCMatrixS`, or `deePCMatrixP`. -/
noncomputable def dftAugLagrangianGrad {n m N : ℕ} [NeZero N] (L : ℕ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (xTilde : Fin N → Fin n → ℝ) (uTilde : Fin N → Fin m → ℝ)
    (xInit : Fin n → ℝ) (z : Fin (N - L + 1) → ℝ) (lam : Fin n → ℝ) (mu : ℝ) :
    Fin (N - L + 1) → ℝ :=
  let pz := initialBlockProj n L *ᵥ dftHankelMulVec L xTilde z
  let dualVec := mu • (pz - xInit) - lam
  dftDeePCMatrixSMulVec L Q R xTilde uTilde z +
    dftHankelTransposeMulVec L xTilde ((initialBlockProj n L)ᵀ *ᵥ dualVec)

/-- Definitional unfolding of `dftAugLagrangianGrad`. -/
theorem dftAugLagrangianGrad_def {n m N : ℕ} [NeZero N] (L : ℕ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (xTilde : Fin N → Fin n → ℝ) (uTilde : Fin N → Fin m → ℝ)
    (xInit : Fin n → ℝ) (z : Fin (N - L + 1) → ℝ) (lam : Fin n → ℝ) (mu : ℝ) :
    dftAugLagrangianGrad L Q R xTilde uTilde xInit z lam mu =
      let pz := initialBlockProj n L *ᵥ dftHankelMulVec L xTilde z
      let dualVec := mu • (pz - xInit) - lam
      dftDeePCMatrixSMulVec L Q R xTilde uTilde z +
        dftHankelTransposeMulVec L xTilde
          ((initialBlockProj n L)ᵀ *ᵥ dualVec) := rfl

/-- Exact agreement between `dftAugLagrangianGrad` and `augLagrangianGrad` on the DeePC matrices
`deePCMatrixS` and `deePCMatrixP` for `1 ≤ L ≤ N`. -/
theorem dftAugLagrangianGrad_eq {n m N L : ℕ} [NeZero N] (hL : 1 ≤ L) (hLN : L ≤ N)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (xTilde : Fin N → Fin n → ℝ) (uTilde : Fin N → Fin m → ℝ)
    (xInit : Fin n → ℝ) (z : Fin (N - L + 1) → ℝ) (lam : Fin n → ℝ) (mu : ℝ) :
    dftAugLagrangianGrad L Q R xTilde uTilde xInit z lam mu =
      augLagrangianGrad (deePCMatrixS L Q R xTilde uTilde) (deePCMatrixP L xTilde)
        xInit z lam mu := by
  rw [dftAugLagrangianGrad_def]
  dsimp only
  rw [dftDeePCMatrixSMulVec_eq hL hLN,
    dftHankelMulVec_eq_blockHankel_mulVec hL hLN xTilde z,
    dftHankelTransposeMulVec_eq_transpose_mulVec hL hLN xTilde]
  set P := deePCMatrixP L xTilde
  have hpz : initialBlockProj n L *ᵥ (blockHankel L xTilde *ᵥ z) = P *ᵥ z := by
    rw [show P = initialBlockProj n L * blockHankel L xTilde from
      deePCMatrixP_def L xTilde, mulVec_mulVec]
  rw [hpz]
  have hpt : ∀ v : Fin n → ℝ,
      (blockHankel L xTilde)ᵀ *ᵥ ((initialBlockProj n L)ᵀ *ᵥ v) = Pᵀ *ᵥ v := by
    intro v
    rw [show P = initialBlockProj n L * blockHankel L xTilde from
      deePCMatrixP_def L xTilde, transpose_mul, mulVec_mulVec]
  rw [hpt, augLagrangianGrad_eq_mulVec_sub_transpose]
  have hneg : mu • (P *ᵥ z - xInit) - lam = -(lam - mu • (P *ᵥ z - xInit)) := by abel
  rw [hneg, mulVec_neg, ← sub_eq_add_neg]

end SubproblemAndDFT

end Papers.arxiv_2402_13090
