module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erin Carson, Ieva Daužickaitė,
   "A Comparison of Mixed Precision Iterative Refinement Approaches for Least-Squares Problems",
   arXiv:2405.18363 (v2), https://arxiv.org/abs/2405.18363v2
   (DOI: https://doi.org/10.1137/24m1664927, SIAM J. Matrix Anal. Appl., 2025). Original paper
   copyright (c) 2024-2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2405_18363.LeastSquaresSystem
public import Papers.arxiv_2405_18363.SemiNormal
public import Papers.arxiv_2405_18363.AugmentedSystem

import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Combined Least-Squares and Augmented Iterative Refinement and Cross-Method Synthesis

Formalization of Section 6 (`\label{sec:combining_ls_augmented}`, Algorithm 6.1
`\label{alg:combined_approach}`), the preconditioned subproblem equivalences of Section 7.2
(`lines 1064–1065`), and the cross-method theoretical comparison and decision tree of Section 8
(`\label{sec:summary}`, Figure 8.1 `\label{fig:tree}`) of Carson and Daužickaitė, *A Comparison
of Mixed Precision Iterative Refinement Approaches for Least-Squares Problems*
(`arXiv:2405.18363v2`):

1. **Block inverse of $\widetilde{A}$ and mixed correction formula (`augmentedMatrix_inv_blocks`,
   `combinedMixedCorrection`, `combinedMixedCorrection_eq_augmentedExactCorrection`)**:
   explicit $2 \times 2$ block inverse $\widetilde{A}^{-1} = \begin{pmatrix} P_N & (A^\dagger)^T \\
   A^\dagger & -(A^T A)^{-1} \end{pmatrix}$ with $P_N = I - A A^\dagger$ and equivalence of
   `\eqref{eq:corrections_mixed_approach}` with `augmentedExactCorrection`.
2. **Three decoupled least-squares subproblems (`combinedSubproblemDr1`, `combinedSubproblemDx1`,
   `combinedSubproblemDr2`, `combinedSubproblemDx2`)**:
   - `\eqref{eq:ls_problem_dr1}`: $\delta r_i^{(1)} = (A^\dagger)^T g_i$ is the unique minimum-norm
     least-squares solution to the underdetermined problem $\min_{y_1} \|g_i - A^T y_1\|_2$;
   - `\eqref{eq:ls_problem_dx1}`: $\delta x_i^{(1)} = A^\dagger f_i$ is the unique least-squares
     solution to $\min_{y_2} \|f_i - A y_2\|_2$, with residual $f_i - A \delta x_i^{(1)} = P_N f_i$;
   - `\eqref{eq:ls_problem_dx2}`: $\delta x_i^{(2)} = -(A^T A)^{-1} g_i = -R^{-1} R^{-T} g_i$
     solves $R^T R y_3 = -g_i$ and equals $A^\dagger r_i$ when $g_i = -A^T r_i$.
3. **Algorithm 6.1 (`combinedExactStep`, `combinedExactStep_eq_truePair`,
   `combinedExactStep_consistent_residual`) and residual sensitivity**: exact one-step
   convergence to $(r^*, x^*)$ and Golub–Wilkinson residual sensitivity of the $\delta x_i^{(2)}$
   subproblem (`combinedSubproblemDx2_perturbed_trueSol_bound`,
   `combinedSubproblemDx2_golubWilkinson_obstruction`).
4. **Preconditioned subproblems (Section 7.2, `rightPrecond_leastSquares_iff`,
   `leftPrecond_underdetermined_minNorm_eq`)**: invariance of the least-squares and minimum-norm
   underdetermined subproblems under right and left preconditioning by $R$.
5. **Cross-method synthesis, decision tree, and intended-domain non-vacuity (`LSIRMethod`,
   `selectLSIRMethod`, `selectLSIRMethod_spec`,
   `semiNormal_beats_golubWilkinson_when_prec_sufficient`,
   `augmented_beats_semiNormal_for_small_residual`,
   `optimal_augmented_scaling_reduces_cond_sq_to_linear`,
   `joint_lsir_methods_nonvacuous_witness`)**: formalization of Figure 8.1,
   the regime comparisons of Section 8, and a concrete $3 \times 2$ non-degenerate witness
   simultaneously inhabiting all four approaches.

## Main declarations

- `Papers.arxiv_2405_18363.augmentedMatrix_inv_blocks`,
  `Papers.arxiv_2405_18363.combinedMixedCorrection`,
  `Papers.arxiv_2405_18363.combinedMixedCorrection_eq_augmentedExactCorrection`.
- `Papers.arxiv_2405_18363.combinedSubproblemDr1`,
  `Papers.arxiv_2405_18363.isLeastSquaresSol_transpose_combinedSubproblemDr1`,
  `Papers.arxiv_2405_18363.norm_combinedSubproblemDr1_le`,
  `Papers.arxiv_2405_18363.combinedSubproblemDx1`,
  `Papers.arxiv_2405_18363.isLeastSquaresSol_combinedSubproblemDx1_iff`,
  `Papers.arxiv_2405_18363.combinedSubproblemDr2`,
  `Papers.arxiv_2405_18363.combinedSubproblemDr2_eq_sub`,
  `Papers.arxiv_2405_18363.combinedSubproblemDx2`,
  `Papers.arxiv_2405_18363.combinedSubproblemDx2_eq_inv_qr`,
  `Papers.arxiv_2405_18363.combinedSubproblemDx2_at_augmentedResidual_eq_pinv`.
- `Papers.arxiv_2405_18363.combinedExactStep`,
  `Papers.arxiv_2405_18363.combinedExactStep_eq_augmentedExactStep`,
  `Papers.arxiv_2405_18363.combinedExactStep_eq_truePair`,
  `Papers.arxiv_2405_18363.combinedExactStep_consistent_residual`,
  `Papers.arxiv_2405_18363.combinedSubproblemDx2_perturbed_trueSol_bound`,
  `Papers.arxiv_2405_18363.combinedSubproblemDx2_golubWilkinson_obstruction`.
- `Papers.arxiv_2405_18363.rightPrecond_leastSquares_iff`,
  `Papers.arxiv_2405_18363.leftPrecond_underdetermined_minNorm_eq`.
- `Papers.arxiv_2405_18363.SemiNormalLimitCond`,
  `Papers.arxiv_2405_18363.LSIRMethod`, `Papers.arxiv_2405_18363.selectLSIRMethod`,
  `Papers.arxiv_2405_18363.selectLSIRMethod_spec`,
  `Papers.arxiv_2405_18363.semiNormal_beats_golubWilkinson_when_prec_sufficient`,
  `Papers.arxiv_2405_18363.augmented_beats_semiNormal_for_small_residual`,
  `Papers.arxiv_2405_18363.optimal_augmented_scaling_reduces_cond_sq_to_linear`,
  `Papers.arxiv_2405_18363.joint_lsir_methods_nonvacuous_witness`.

## Source correspondence & errata

- `main_final.tex`: Section 6 (`lines 755–838`,
  `\eqref{eq:corrections_mixed_approach}`–`\eqref{eq:ls_problem_dx2}`, Algorithm 6.1
  `\label{alg:combined_approach}`), Section 7.2 (`lines 1064–1065`), and Section 8
  (`lines 1289–1340`, Figure 8.1 `\label{fig:tree}`).
- Source discrepancies: None.
-/

public section

open PaperLib PaperLib.Matrix
open scoped Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2405_18363

/-! ### 1. Block inverse of $\widetilde{A}$ and mixed correction formula
`\eqref{eq:corrections_mixed_approach}` -/

section CombinedDefinitions

private lemma toEuclideanLin_mul_apply {m n p : Type*} [Fintype n] [Fintype p]
    [DecidableEq n] [DecidableEq p] (A : Matrix m n ℝ) (B : Matrix n p ℝ)
    (x : EuclideanSpace ℝ p) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) :=
  WithLp.ofLp_injective 2 (by simp [Matrix.mulVec_mulVec])

private lemma one_toEuclideanLin_apply {n : Type*} [Fintype n] [DecidableEq n]
    (v : EuclideanSpace ℝ n) :
    (1 : Matrix n n ℝ).toEuclideanLin v = v :=
  WithLp.ofLp_injective 2 (Matrix.one_mulVec v.ofLp)

private lemma isUnit_transpose_mul_self_det {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {A : Matrix m n ℝ} (hA : Function.Injective A.mulVec) :
    IsUnit (Aᵀ * A).det := by
  have hu : IsUnit (Aᵀ * A) := by
    refine Matrix.mulVec_injective_iff_isUnit.mp fun v w hvw ↦ ?_
    have h0 : (Aᵀ * A) *ᵥ (v - w) = 0 := by rw [Matrix.mulVec_sub, hvw, sub_self]
    have hdot : (A *ᵥ (v - w)) ⬝ᵥ (A *ᵥ (v - w)) = 0 := by
      calc (A *ᵥ (v - w)) ⬝ᵥ (A *ᵥ (v - w))
          = (v - w) ⬝ᵥ ((Aᵀ * A) *ᵥ (v - w)) := by
              rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
                ← Matrix.transpose_transpose A, Matrix.vecMul_transpose, Matrix.transpose_transpose,
                dotProduct_comm]
        _ = 0 := by rw [h0, dotProduct_zero]
    have hAvw : A *ᵥ (v - w) = 0 := dotProduct_self_eq_zero.mp hdot
    exact sub_eq_zero.mp (hA (by simp [hAvw]))
  exact (Matrix.isUnit_iff_isUnit_det (Aᵀ * A)).mp hu

private lemma pinv_transpose_eq_mul_inv {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {A : Matrix m n ℝ} (hA : Function.Injective A.mulVec) :
    A.pinvᵀ = A * (Aᵀ * A)⁻¹ := by
  have hpinv : A.pinv = (Aᵀ * A)⁻¹ * Aᵀ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.pinv_eq_of_mulVec_injective hA
  rw [hpinv, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_nonsing_inv,
    Matrix.transpose_mul, Matrix.transpose_transpose]

/-- **Explicit block inverse of $\widetilde{A}$**:
when $A \in \mathbb{R}^{m \times n}$ has full column rank,
$\widetilde{A}^{-1} = \begin{pmatrix} P_N & (A^\dagger)^T \\
A^\dagger & -(A^T A)^{-1} \end{pmatrix}$
where $P_N = I - A A^\dagger = A.\mathrm{complRangeProjector}$. -/
theorem augmentedMatrix_inv_blocks {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {A : Matrix m n ℝ} (hA : Function.Injective A.mulVec) :
    (augmentedMatrix A)⁻¹ =
      Matrix.fromBlocks (1 - A * A.pinv) A.pinvᵀ A.pinv (-(Aᵀ * A)⁻¹) := by
  rw [Matrix.augmentedMatrix_inv hA, Matrix.complRangeProjector_def]

/-- Mixed-approach correction pair
`[δr_i; δx_i] = [P_N f_i + (A†)ᵀ g_i; A† f_i - (Aᵀ A)⁻¹ g_i]` where `(f_i, g_i)` is the
augmented residual. -/
@[expose] noncomputable def combinedMixedCorrection {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (rx : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) :=
  let fg := augmentedResidual A b rx
  (A.complRangeProjector.toEuclideanLin fg.1 + A.pinvᵀ.toEuclideanLin fg.2,
    A.pinv.toEuclideanLin fg.1 - (Aᵀ * A)⁻¹.toEuclideanLin fg.2)

theorem combinedMixedCorrection_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (rx : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    combinedMixedCorrection A b rx =
      (A.complRangeProjector.toEuclideanLin (augmentedResidual A b rx).1 +
          A.pinvᵀ.toEuclideanLin (augmentedResidual A b rx).2,
        A.pinv.toEuclideanLin (augmentedResidual A b rx).1 -
          (Aᵀ * A)⁻¹.toEuclideanLin (augmentedResidual A b rx).2) := rfl

/-- Equivalence of `combinedMixedCorrection` with `augmentedExactCorrection`. -/
theorem combinedMixedCorrection_eq_augmentedExactCorrection {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (rx : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    combinedMixedCorrection A b rx = augmentedExactCorrection A b rx := rfl

/-! ### 2. Three decoupled least-squares subproblems
`\eqref{eq:ls_problem_dr1}`–`\eqref{eq:ls_problem_dx2}` -/

/-- First decoupled subproblem: minimum-norm solution `δr_i^{(1)} = (A†)ᵀ g_i` to the
underdetermined least-squares problem $\min_{y_1} \|g_i - A^T y_1\|_2$. -/
@[expose] noncomputable def combinedSubproblemDr1 {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (g : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  A.pinvᵀ.toEuclideanLin g

theorem combinedSubproblemDr1_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (g : EuclideanSpace ℝ (Fin n)) :
    combinedSubproblemDr1 A g = A.pinvᵀ.toEuclideanLin g := rfl

/-- Under full column rank, $A^T$ is surjective and $\delta r_i^{(1)} = (A^\dagger)^T g$ solves
$A^T \delta r_i^{(1)} = g$ exactly. -/
theorem transpose_mulVec_combinedSubproblemDr1 {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : Function.Injective A.mulVec) (g : EuclideanSpace ℝ (Fin n)) :
    Aᵀ.toEuclideanLin (combinedSubproblemDr1 A g) = g := by
  have hdet : IsUnit (Aᵀ * A).det := isUnit_transpose_mul_self_det hA
  rw [combinedSubproblemDr1_def, pinv_transpose_eq_mul_inv hA, ← toEuclideanLin_mul_apply,
    ← Matrix.mul_assoc, Matrix.mul_nonsing_inv (Aᵀ * A) hdet, one_toEuclideanLin_apply]

/-- $\delta r_i^{(1)} = (A^\dagger)^T g$ is a least-squares minimizer of
`\min_{y_1} ‖g - Aᵀ y_1‖_2` with zero residual. -/
theorem isLeastSquaresSol_transpose_combinedSubproblemDr1 {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : Function.Injective A.mulVec)
    (g : EuclideanSpace ℝ (Fin n)) :
    Matrix.IsLeastSquaresSol Aᵀ g (combinedSubproblemDr1 A g) := by
  intro y
  rw [transpose_mulVec_combinedSubproblemDr1 hA, sub_self, norm_zero]
  exact norm_nonneg _

/-- **Unique minimum-norm characterization of `combinedSubproblemDr1`**:
for any least-squares minimizer `y₁` of $\min_{y_1} \|g - A^T y_1\|_2$ (equivalently `Aᵀ y₁ = g`),
`‖combinedSubproblemDr1 A g‖ ≤ ‖y₁‖`, with equality iff `y₁ = combinedSubproblemDr1 A g`. -/
theorem norm_combinedSubproblemDr1_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : Function.Injective A.mulVec) (g : EuclideanSpace ℝ (Fin n))
    {y₁ : EuclideanSpace ℝ (Fin m)} (hy₁ : Matrix.IsLeastSquaresSol Aᵀ g y₁) :
    ‖combinedSubproblemDr1 A g‖ ≤ ‖y₁‖ ∧
      (‖combinedSubproblemDr1 A g‖ = ‖y₁‖ ↔ y₁ = combinedSubproblemDr1 A g) := by
  set r₁ := combinedSubproblemDr1 A g
  have hATy₁ : Aᵀ.toEuclideanLin y₁ = g := by
    have hle := hy₁ r₁
    rw [transpose_mulVec_combinedSubproblemDr1 hA, sub_self, norm_zero] at hle
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)
  have horth : inner ℝ r₁ (y₁ - r₁) = 0 := by
    have hpinvT : r₁ = A.toEuclideanLin ((Aᵀ * A)⁻¹.toEuclideanLin g) := by
      dsimp only [r₁]; rw [combinedSubproblemDr1_def, pinv_transpose_eq_mul_inv hA,
        toEuclideanLin_mul_apply]
    rw [EuclideanSpace.inner_eq_star_dotProduct, hpinvT]
    simp only [star_trivial, Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp]
    rw [Matrix.dotProduct_mulVec, ← Matrix.transpose_transpose A, Matrix.vecMul_transpose,
      Matrix.transpose_transpose]
    have hsub0 : Aᵀ *ᵥ (y₁.ofLp - r₁.ofLp) = 0 := by
      rw [Matrix.mulVec_sub]
      have h1 : Aᵀ *ᵥ y₁.ofLp = g.ofLp := congrArg WithLp.ofLp hATy₁
      have h2 : Aᵀ *ᵥ r₁.ofLp = g.ofLp :=
        congrArg WithLp.ofLp (transpose_mulVec_combinedSubproblemDr1 hA g)
      rw [h1, h2, sub_self]
    have hr1_eq : WithLp.toLp 2 (A *ᵥ (Aᵀ * A)⁻¹ *ᵥ g.ofLp) = r₁ := by
      rw [hpinvT]; rfl
    rw [hr1_eq, WithLp.ofLp_sub, hsub0, zero_dotProduct]
  have hpyth : ‖y₁‖ ^ 2 = ‖r₁‖ ^ 2 + ‖y₁ - r₁‖ ^ 2 := by
    have heq : y₁ = r₁ + (y₁ - r₁) := (add_sub_cancel r₁ y₁).symm
    calc ‖y₁‖ ^ 2 = ‖r₁ + (y₁ - r₁)‖ ^ 2 := by rw [← heq]
      _ = ‖r₁‖ ^ 2 + 2 * inner ℝ r₁ (y₁ - r₁) + ‖y₁ - r₁‖ ^ 2 := norm_add_sq_real r₁ (y₁ - r₁)
      _ = ‖r₁‖ ^ 2 + ‖y₁ - r₁‖ ^ 2 := by rw [horth]; ring
  have hle : ‖r₁‖ ≤ ‖y₁‖ := by
    have hsq_le : ‖r₁‖ ^ 2 ≤ ‖y₁‖ ^ 2 := by nlinarith [sq_nonneg ‖y₁ - r₁‖]
    nlinarith [norm_nonneg r₁, norm_nonneg y₁]
  refine ⟨hle, ⟨fun heq_norm ↦ ?_, fun h ↦ by rw [h]⟩⟩
  have hsq_eq : ‖r₁‖ ^ 2 = ‖y₁‖ ^ 2 := by rw [heq_norm]
  have hdiff_sq : ‖y₁ - r₁‖ ^ 2 = 0 := by linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq))

/-- Second decoupled subproblem: least-squares solution `δx_i^{(1)} = A† f_i` to
$\min_{y_2} \|f_i - A y_2\|_2$. -/
@[expose] noncomputable def combinedSubproblemDx1 {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n) :=
  A.pinv.toEuclideanLin f

theorem combinedSubproblemDx1_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin m)) :
    combinedSubproblemDx1 A f = A.pinv.toEuclideanLin f := rfl

/-- Under full column rank, `y₂` minimizes `‖f - A y₂‖_2` iff `y₂ = combinedSubproblemDx1 A f`. -/
theorem isLeastSquaresSol_combinedSubproblemDx1_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : Function.Injective A.mulVec) (f : EuclideanSpace ℝ (Fin m))
    (y₂ : EuclideanSpace ℝ (Fin n)) :
    Matrix.IsLeastSquaresSol A f y₂ ↔ y₂ = combinedSubproblemDx1 A f := by
  rw [combinedSubproblemDx1_def, ← trueSol_def]
  exact isLeastSquaresSol_iff_eq_trueSol hA

/-- Null-space projection residual update $\delta r_i^{(2)} = P_N f_i$. -/
@[expose] noncomputable def combinedSubproblemDr2 {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  A.complRangeProjector.toEuclideanLin f

theorem combinedSubproblemDr2_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin m)) :
    combinedSubproblemDr2 A f = A.complRangeProjector.toEuclideanLin f := rfl

/-- **Residual formula for $P_N f_i$**: `P_N f_i = f_i - A δx_i^{(1)}`, so
`combinedSubproblemDr2` equals the residual of `combinedSubproblemDx1`. -/
theorem combinedSubproblemDr2_eq_sub {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin m)) :
    combinedSubproblemDr2 A f = f - A.toEuclideanLin (combinedSubproblemDx1 A f) := by
  rw [combinedSubproblemDr2_def, combinedSubproblemDx1_def, Matrix.complRangeProjector_def,
    ← toEuclideanLin_mul_apply]
  ext i
  simp [Matrix.toEuclideanLin]

/-- Range of $P_N$: $A^T (P_N f) = 0$ for every $f \in \mathbb{R}^m$. -/
theorem transpose_mulVec_combinedSubproblemDr2 {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin m)) :
    Aᵀ.toEuclideanLin (combinedSubproblemDr2 A f) = 0 := by
  rw [combinedSubproblemDr2_def, ← toEuclideanLin_mul_apply,
    Matrix.transpose_mul_complRangeProjector]
  ext j; simp [Matrix.toEuclideanLin]

/-- Third decoupled subproblem: normal-equation correction
`δx_i^{(2)} = -(Aᵀ A)⁻¹ g_i`. -/
@[expose] noncomputable def combinedSubproblemDx2 {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (g : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  -((Aᵀ * A)⁻¹.toEuclideanLin g)

theorem combinedSubproblemDx2_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (g : EuclideanSpace ℝ (Fin n)) :
    combinedSubproblemDx2 A g = -((Aᵀ * A)⁻¹.toEuclideanLin g) := rfl

/-- **QR semi-normal characterization of `combinedSubproblemDx2`**:
when $A = Q_1 R$ with $Q_1^T Q_1 = I_n$ and $R$ invertible,
`combinedSubproblemDx2 A g = -(R⁻¹ * R⁻ᵀ) g` and `(Rᵀ * R) (combinedSubproblemDx2 A g) = -g`. -/
theorem combinedSubproblemDx2_eq_inv_qr {m n : ℕ} {A Q₁ : Matrix (Fin m) (Fin n) ℝ}
    (hQ₁ : Q₁.IsUnitaryCols) {R : Matrix (Fin n) (Fin n) ℝ} (hR : IsUnit R)
    (hA : A = Q₁ * R) (g : EuclideanSpace ℝ (Fin n)) :
    combinedSubproblemDx2 A g = -((R⁻¹ * (Rᵀ)⁻¹).toEuclideanLin g) ∧
      (Rᵀ * R).toEuclideanLin (combinedSubproblemDx2 A g) = -g := by
  have hQ₁T : Q₁ᵀ * Q₁ = 1 := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isUnitaryCols_iff.mp hQ₁
  have hgram : Aᵀ * A = Rᵀ * R := by
    calc Aᵀ * A = Rᵀ * (Q₁ᵀ * Q₁) * R := by
          rw [hA]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Rᵀ * R := by rw [hQ₁T, Matrix.mul_one]
  have hdetR : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR
  have hdetRT : IsUnit Rᵀ.det := Matrix.det_transpose R ▸ hdetR
  have hinv : (Aᵀ * A)⁻¹ = R⁻¹ * (Rᵀ)⁻¹ := by rw [hgram, Matrix.mul_inv_rev]
  refine ⟨by rw [combinedSubproblemDx2_def, hinv], ?_⟩
  rw [combinedSubproblemDx2_def, hgram, map_neg, ← toEuclideanLin_mul_apply,
    Matrix.mul_nonsing_inv (Rᵀ * R) (by rw [Matrix.det_mul]; exact hdetRT.mul hdetR)]
  ext j; simp [Matrix.toEuclideanLin]

/-- **Equivalence of `combinedSubproblemDx2` with solving $\min_{y_3} \|r_i - A y_3\|_2$**:
when `g_i = (augmentedResidual A b (r_i, x_i)).2 = -Aᵀ r_i`, `combinedSubproblemDx2 A g_i = A† r_i`,
which is the unique least-squares solution to $\min_{y_3} \|r_i - A y_3\|_2$. -/
theorem combinedSubproblemDx2_at_augmentedResidual_eq_pinv {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : Function.Injective A.mulVec)
    (b r_i : EuclideanSpace ℝ (Fin m)) (x_i : EuclideanSpace ℝ (Fin n)) :
    combinedSubproblemDx2 A (augmentedResidual A b (r_i, x_i)).2 = A.pinv.toEuclideanLin r_i ∧
      ∀ y₃ : EuclideanSpace ℝ (Fin n),
        Matrix.IsLeastSquaresSol A r_i y₃ ↔
          y₃ = combinedSubproblemDx2 A (augmentedResidual A b (r_i, x_i)).2 := by
  have hpinv : A.pinv = (Aᵀ * A)⁻¹ * Aᵀ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.pinv_eq_of_mulVec_injective hA
  have heq : combinedSubproblemDx2 A (augmentedResidual A b (r_i, x_i)).2 =
      A.pinv.toEuclideanLin r_i := by
    rw [combinedSubproblemDx2_def, augmentedResidual_snd, map_neg, neg_neg, hpinv,
      toEuclideanLin_mul_apply]
  refine ⟨heq, fun y₃ ↦ ?_⟩
  rw [heq, isLeastSquaresSol_iff_eq_trueSol hA, trueSol_def]

end CombinedDefinitions

/-! ### 3. Algorithm 6.1 and residual sensitivity -/

section CombinedAlgorithm

/-- One exact iteration `(r_{i+1}, x_{i+1})` of the combined least-squares and augmented
approach via the three decoupled least-squares subproblems and null-space residual projection. -/
@[expose] noncomputable def combinedExactStep {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (rx : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) :=
  let fg := augmentedResidual A b rx
  let δx₁ := combinedSubproblemDx1 A fg.1
  let δx₂ := combinedSubproblemDx2 A fg.2
  let δr₁ := combinedSubproblemDr1 A fg.2
  let δr₂ := fg.1 - A.toEuclideanLin δx₁
  (rx.1 + (δr₁ + δr₂), rx.2 + (δx₁ + δx₂))

theorem combinedExactStep_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (rx : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    combinedExactStep A b rx =
      let fg := augmentedResidual A b rx
      (rx.1 + (combinedSubproblemDr1 A fg.2 +
          (fg.1 - A.toEuclideanLin (combinedSubproblemDx1 A fg.1))),
        rx.2 + (combinedSubproblemDx1 A fg.1 + combinedSubproblemDx2 A fg.2)) := rfl

/-- Exact equivalence of `combinedExactStep` with `augmentedExactStep`. -/
theorem combinedExactStep_eq_augmentedExactStep {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (rx : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    combinedExactStep A b rx = augmentedExactStep A b rx := by
  rw [combinedExactStep_def, augmentedExactStep_def, augmentedExactCorrection_def]
  dsimp only
  ext : 1
  · dsimp only
    rw [← combinedSubproblemDr2_eq_sub, combinedSubproblemDr2_def, combinedSubproblemDr1_def]
    abel
  · dsimp only
    rw [combinedSubproblemDx1_def, combinedSubproblemDx2_def, sub_eq_add_neg]

/-- **Exact one-step convergence of the combined approach**: under full column rank,
`combinedExactStep A b (r_i, x_i) = (trueResidual A b, trueSol A b)` for every `(r_i, x_i)`. -/
theorem combinedExactStep_eq_truePair {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : Function.Injective A.mulVec) (b : EuclideanSpace ℝ (Fin m))
    (rx : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    combinedExactStep A b rx = (trueResidual A b, trueSol A b) := by
  rw [combinedExactStep_eq_augmentedExactStep, augmentedExactStep_eq hA]

/-- **Initial consistent residual simplification (`r_0 = b - A x_0`)**:
when $r_0 = b - A x_0$, we have $f_0 = 0$, $\delta x_0^{(1)} = 0$, $\delta r_0^{(2)} = 0$,
$\delta x_0^{(2)} = x^* - x_0$, and $\delta r_0^{(1)} = r^* - r_0$. -/
theorem combinedExactStep_consistent_residual {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : Function.Injective A.mulVec) (b : EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    let r₀ := lsSystemResidual A b x₀
    let fg := augmentedResidual A b (r₀, x₀)
    fg.1 = 0 ∧
      combinedSubproblemDx1 A fg.1 = 0 ∧
      combinedSubproblemDr2 A fg.1 = 0 ∧
      combinedSubproblemDx2 A fg.2 = trueSol A b - x₀ ∧
      combinedSubproblemDr1 A fg.2 = trueResidual A b - r₀ ∧
      combinedExactStep A b (r₀, x₀) = (trueResidual A b, trueSol A b) := by
  intro r₀ fg
  have hfg1 : fg.1 = 0 := by simp [fg, r₀]
  have hdx1 : combinedSubproblemDx1 A fg.1 = 0 := by simp [combinedSubproblemDx1_def, hfg1]
  have hdr2 : combinedSubproblemDr2 A fg.1 = 0 := by simp [combinedSubproblemDr2_def, hfg1]
  have hdx2 : combinedSubproblemDx2 A fg.2 = trueSol A b - x₀ := by
    rw [(combinedSubproblemDx2_at_augmentedResidual_eq_pinv hA b r₀ x₀).1]
    dsimp only [r₀]
    rw [← lsSystemExactCorrection_def]
    exact lsSystemExactCorrection_eq_sub hA b x₀
  have hdr1 : combinedSubproblemDr1 A fg.2 = trueResidual A b - r₀ := by
    have hcorr := augmentedExactCorrection_eq_sub hA b (r₀, x₀)
    rw [augmentedExactCorrection_def] at hcorr
    have h1 := congrArg Prod.fst hcorr
    dsimp only at h1
    rw [hfg1, map_zero, zero_add] at h1
    exact h1
  exact ⟨hfg1, hdx1, hdr2, hdx2, hdr1, combinedExactStep_eq_truePair hA b (r₀, x₀)⟩

/-- Third decoupled subproblem: normal-equation correction
`δx_i^{(2)} = -(Aᵀ A)⁻¹ g_i`. -/
theorem combinedSubproblemDx2_perturbed_trueSol_bound {m n : ℕ}
    {A ΔA : Matrix (Fin m) (Fin n) ℝ} (hA : Function.Injective A.mulVec)
    (b : EuclideanSpace ℝ (Fin m)) (Δr : EuclideanSpace ℝ (Fin m)) {ε : ℝ}
    (hε_nn : 0 ≤ ε) (hΔA : ‖ΔA‖ ≤ ε * ‖A‖) (hΔr : ‖Δr‖ ≤ ε * ‖trueResidual A b‖)
    (hεκ : ε * rectCondNumber A < 1) :
    ‖lsSystemPerturbedCorrection A b (trueSol A b) ΔA Δr‖ ≤
      (ε / (1 - ε * rectCondNumber A)) *
        (rectCondNumber A + rectCondNumber A ^ 2 / (1 - ε * rectCondNumber A)) *
        (‖trueResidual A b‖ / ‖A‖) := by
  have h := (Matrix.wedin_leastSquares_perturbation hA (lsSystemResidual A b (trueSol A b)) Δr
    hε_nn hΔA (by simpa only [lsSystemResidual_trueSol] using hΔr) hεκ).2.2
  rw [lsSystemPerturbedCorrection_def]
  rw [← lsSystemExactCorrection_def, ← lsSystemCorrectionResidual_def] at h
  simpa only [lsSystemExactCorrection_trueSol, sub_zero, norm_zero, mul_zero, zero_add,
    lsSystemCorrectionResidual_eq_trueResidual, mul_assoc] using h

/-- **Golub–Wilkinson obstruction for `combinedSubproblemDx2`**:
whenever `1 < σ` and `0 < u` with `u * σ < 1`, there exist a full-column-rank matrix
`A : Matrix (Fin 3) (Fin 2) ℝ` with `rectCondNumber A = σ`, `b : EuclideanSpace ℝ (Fin 3)` with
`trueSol A b ≠ 0` and `¬ GolubWilkinsonCond A b`, and `ΔA` within `u` in both Frobenius and
spectral norms such that the perturbed update `δx̂_i^{(2)}` at `(r*, x*)` incurs relative error
`‖δx̂_i^{(2)}‖ / ‖x*‖ ≥ 1` (preventing working-accuracy recognition). -/
theorem combinedSubproblemDx2_golubWilkinson_obstruction {σ u : ℝ}
    (hσ : 1 < σ) (hu : 0 < u) (huσ : u * σ < 1) :
    let A : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![σ, 0], ![0, 1], ![0, 0]]
    Function.Injective A.mulVec ∧ rectCondNumber A = σ ∧
      ∃ (b : EuclideanSpace ℝ (Fin 3)) (ΔA : Matrix (Fin 3) (Fin 2) ℝ),
        trueSol A b ≠ 0 ∧
        Real.sqrt (∑ p : Fin 3, ∑ q : Fin 2, (ΔA p q) ^ 2) ≤
          u * Real.sqrt (∑ p : Fin 3, ∑ q : Fin 2, (A p q) ^ 2) ∧
        ‖ΔA‖ ≤ u * ‖A‖ ∧
        ¬ GolubWilkinsonCond A b ∧
        1 ≤ ‖lsSystemPerturbedCorrection A b (trueSol A b) ΔA 0‖ / ‖trueSol A b‖ := by
  intro A
  obtain ⟨hinjA, hcondA, b, ΔA, hx_ne, hfrob, hop, hngw, herr⟩ :=
    golubWilkinson_obstruction hσ hu huσ
  refine ⟨hinjA, hcondA, b, ΔA, hx_ne, hfrob, hop, hngw, ?_⟩
  have hstep_eq : lsSystemPerturbedStep A b (trueSol A b) ΔA 0 - trueSol A b =
      lsSystemPerturbedCorrection A b (trueSol A b) ΔA 0 := by
    rw [lsSystemPerturbedStep_def, add_sub_cancel_left]
  rwa [← hstep_eq]

end CombinedAlgorithm

/-! ### 4. Preconditioned subproblems in Section 7.2 (`lines 1064–1065`) -/

section PreconditionedSubproblems

/-- **Right preconditioning of overdetermined least-squares subproblems**:
for any nonsingular right preconditioner `R : Matrix (Fin n) (Fin n) ℝ` and any right-hand side
`v : EuclideanSpace ℝ (Fin m)`, `y_tilde = R y` minimizes `‖v - (A R⁻¹) y_tilde‖_2` iff `y`
minimizes `‖v - A y‖_2`. -/
theorem rightPrecond_leastSquares_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : IsUnit R) (v : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin n)) :
    Matrix.IsLeastSquaresSol (A * R⁻¹) v (R.toEuclideanLin y) ↔
      Matrix.IsLeastSquaresSol A v y := by
  have hdetR : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR
  have hARinv_apply (z : EuclideanSpace ℝ (Fin n)) :
      (A * R⁻¹).toEuclideanLin (R.toEuclideanLin z) = A.toEuclideanLin z := by
    rw [← toEuclideanLin_mul_apply, Matrix.mul_assoc, Matrix.nonsing_inv_mul R hdetR,
      Matrix.mul_one]
  refine ⟨fun h z ↦ ?_, fun h y_tilde ↦ ?_⟩
  · have h1 := h (R.toEuclideanLin z)
    rwa [hARinv_apply y, hARinv_apply z] at h1
  · set z := R⁻¹.toEuclideanLin y_tilde
    have hRz : R.toEuclideanLin z = y_tilde := by
      dsimp only [z]; rw [← toEuclideanLin_mul_apply, Matrix.mul_nonsing_inv R hdetR]
      exact WithLp.ofLp_injective 2 (Matrix.one_mulVec y_tilde.ofLp)
    have h1 := h z
    rwa [hARinv_apply y, ← hRz, hARinv_apply z]

/-- **Left preconditioning of the underdetermined minimum-norm subproblem**:
for any full-column-rank `A` and nonsingular `R`, left-preconditioning
$\min_{y_1} \|g - A^T y_1\|_2$ by `R⁻ᵀ` preserves both the consistent linear system
`R⁻ᵀ Aᵀ y₁ = R⁻ᵀ g` and its unique minimum-norm solution `combinedSubproblemDr1 A g = (A†)ᵀ g`. -/
theorem leftPrecond_underdetermined_minNorm_eq {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : Function.Injective A.mulVec) {R : Matrix (Fin n) (Fin n) ℝ} (hR : IsUnit R)
    (g : EuclideanSpace ℝ (Fin n)) :
    let g_pre := (Rᵀ)⁻¹.toEuclideanLin g
    let B_pre := (Rᵀ)⁻¹ * Aᵀ
    (∀ y₁ : EuclideanSpace ℝ (Fin m), B_pre.toEuclideanLin y₁ = g_pre ↔ Aᵀ.toEuclideanLin y₁ = g) ∧
      Matrix.IsLeastSquaresSol B_pre g_pre (combinedSubproblemDr1 A g) ∧
      ∀ y₁ : EuclideanSpace ℝ (Fin m),
        Matrix.IsLeastSquaresSol B_pre g_pre y₁ →
          ‖combinedSubproblemDr1 A g‖ ≤ ‖y₁‖ ∧
            (‖combinedSubproblemDr1 A g‖ = ‖y₁‖ ↔ y₁ = combinedSubproblemDr1 A g) := by
  intro g_pre B_pre
  have hdetRT : IsUnit Rᵀ.det := Matrix.det_transpose R ▸ (Matrix.isUnit_iff_isUnit_det R).mp hR
  have hsys : ∀ y₁ : EuclideanSpace ℝ (Fin m),
      B_pre.toEuclideanLin y₁ = g_pre ↔ Aᵀ.toEuclideanLin y₁ = g := by
    intro y₁
    dsimp only [B_pre, g_pre]
    rw [toEuclideanLin_mul_apply]
    refine ⟨fun h ↦ ?_, fun h ↦ congrArg ((Rᵀ)⁻¹.toEuclideanLin) h⟩
    have h' := congrArg (Rᵀ.toEuclideanLin) h
    rwa [← toEuclideanLin_mul_apply, Matrix.mul_nonsing_inv Rᵀ hdetRT, one_toEuclideanLin_apply,
      ← toEuclideanLin_mul_apply, Matrix.mul_nonsing_inv Rᵀ hdetRT,
      one_toEuclideanLin_apply] at h'
  have hls_iff : ∀ y₁ : EuclideanSpace ℝ (Fin m),
      Matrix.IsLeastSquaresSol B_pre g_pre y₁ ↔ Matrix.IsLeastSquaresSol Aᵀ g y₁ := by
    intro y₁
    refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
    · have h0 : B_pre.toEuclideanLin y₁ = g_pre := by
        have hle := hy (combinedSubproblemDr1 A g)
        rw [(hsys _).mpr (transpose_mulVec_combinedSubproblemDr1 hA g), sub_self, norm_zero] at hle
        exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)
      intro z; rw [(hsys y₁).mp h0, sub_self, norm_zero]; exact norm_nonneg _
    · have h0 : Aᵀ.toEuclideanLin y₁ = g := by
        have hle := hy (combinedSubproblemDr1 A g)
        rw [transpose_mulVec_combinedSubproblemDr1 hA g, sub_self, norm_zero] at hle
        exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)
      intro z; rw [(hsys y₁).mpr h0, sub_self, norm_zero]; exact norm_nonneg _
  exact ⟨hsys, (hls_iff _).mpr (isLeastSquaresSol_transpose_combinedSubproblemDr1 hA g),
    fun y₁ hy₁ ↦ norm_combinedSubproblemDr1_le hA g ((hls_iff y₁).mp hy₁)⟩

end PreconditionedSubproblems

/-! ### 5. Section 8 decision tree (Figure 8.1) and cross-method synthesis -/

section SummaryAndSynthesis

/-- **Limiting working-accuracy condition for two-precision semi-normal iterative refinement**:
$u_r \kappa_2(A)^2 \left(2 + \frac{\|r^*\|_2}{\|A\|_2 \|x^*\|_2}\right) < u$. -/
@[expose] def SemiNormalLimitCond {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (u u_r : ℝ) : Prop :=
  u_r * rectCondNumber A ^ 2 * (2 + ‖trueResidual A b‖ / (‖A‖ * ‖trueSol A b‖)) < u

theorem semiNormalLimitCond_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (u u_r : ℝ) :
    SemiNormalLimitCond A b u u_r =
      (u_r * rectCondNumber A ^ 2 *
        (2 + ‖trueResidual A b‖ / (‖A‖ * ‖trueSol A b‖)) < u) := rfl

@[simp, grind =] theorem semiNormalLimitCond_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {u u_r : ℝ} :
    SemiNormalLimitCond A b u u_r ↔
      u_r * rectCondNumber A ^ 2 *
        (2 + ‖trueResidual A b‖ / (‖A‖ * ‖trueSol A b‖)) < u := Iff.rfl

/-- The four mixed-precision least-squares iterative refinement methods:
- `lsSystem`: Least-squares system approach;
- `semiNormal`: Semi-normal equations approach;
- `augmented`: Augmented system approach;
- `combined`: Combined least-squares and augmented approach. -/
inductive LSIRMethod
  | lsSystem
  | semiNormal
  | augmented
  | combined
  deriving DecidableEq, Repr

/-- **Decision tree for selecting the least-squares iterative refinement method**:
- `refineBothXR`: whether both `x` and `r` must be refined (`true` = Yes, `false` = Just `x`);
- `illConditioned`: whether `A` is ill-conditioned or unknown (`true` = Yes/don't know,
  `false` = No);
- `largeResidual`: whether `‖r*‖_2` is large or unknown (`true` = Yes/don't know, `false` = No);
- `accurateRFactor`: whether an accurate `R`-factor is available (`true` = Yes, `false` = No);
- `iterativeOnly`: whether only an iterative least-squares solver can be run (`true` = Yes,
  `false` = No). -/
@[expose] def selectLSIRMethod (refineBothXR illConditioned largeResidual
    accurateRFactor iterativeOnly : Bool) : LSIRMethod :=
  if refineBothXR then
    if iterativeOnly then .combined else .augmented
  else
    if illConditioned then .augmented
    else if largeResidual then
      if accurateRFactor then .semiNormal else .augmented
    else .lsSystem

@[simp, grind =] theorem selectLSIRMethod_def (refineBothXR illConditioned largeResidual
    accurateRFactor iterativeOnly : Bool) :
    selectLSIRMethod refineBothXR illConditioned largeResidual accurateRFactor iterativeOnly =
      if refineBothXR then
        if iterativeOnly then .combined else .augmented
      else
        if illConditioned then .augmented
        else if largeResidual then
          if accurateRFactor then .semiNormal else .augmented
        else .lsSystem := rfl

/-- **Branch characterization of the method-selection decision tree**:
every branch of `selectLSIRMethod` matches the routing logic across all five Boolean decision
criteria. -/
theorem selectLSIRMethod_spec (refineBothXR illConditioned largeResidual
    accurateRFactor iterativeOnly : Bool) :
    (refineBothXR = true ∧ iterativeOnly = true →
      selectLSIRMethod refineBothXR illConditioned largeResidual accurateRFactor iterativeOnly =
        .combined) ∧
    (refineBothXR = true ∧ iterativeOnly = false →
      selectLSIRMethod refineBothXR illConditioned largeResidual accurateRFactor iterativeOnly =
        .augmented) ∧
    (refineBothXR = false ∧ illConditioned = true →
      selectLSIRMethod refineBothXR illConditioned largeResidual accurateRFactor iterativeOnly =
        .augmented) ∧
    (refineBothXR = false ∧ illConditioned = false ∧
        largeResidual = true ∧ accurateRFactor = true →
      selectLSIRMethod refineBothXR illConditioned largeResidual accurateRFactor iterativeOnly =
        .semiNormal) ∧
    (refineBothXR = false ∧ illConditioned = false ∧
        largeResidual = true ∧ accurateRFactor = false →
      selectLSIRMethod refineBothXR illConditioned largeResidual accurateRFactor iterativeOnly =
        .augmented) ∧
    (refineBothXR = false ∧ illConditioned = false ∧ largeResidual = false →
      selectLSIRMethod refineBothXR illConditioned largeResidual accurateRFactor iterativeOnly =
        .lsSystem) := by
  cases refineBothXR <;> cases illConditioned <;> cases largeResidual <;>
    cases accurateRFactor <;> cases iterativeOnly <;> simp [selectLSIRMethod]

/-- **Semi-normal vs. least-squares recognition separation**:
for any `1 < σ` and arbitrarily large relative residual ratio `ρ > 1 / σ^2`, on the canonical
`3 × 2` system `A = diag(σ, 1)` (padded with a zero row) and `b = A (1, 0)^T + (0, 0, σ ρ)^T`,
`GolubWilkinsonCond A b` fails (so the least-squares system approach lacks working-accuracy
recognition), whereas choosing `u_r = u^2` with `0 < u < (σ^2 * (2 + ρ))⁻¹` satisfies both
`SemiNormalRecognitionCond A b u` and `SemiNormalLimitCond A b u u_r`. -/
theorem semiNormal_beats_golubWilkinson_when_prec_sufficient {σ ρ : ℝ}
    (hσ : 1 < σ) (hρ : 1 / σ ^ 2 < ρ) :
    let A : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![σ, 0], ![0, 1], ![0, 0]]
    let b : EuclideanSpace ℝ (Fin 3) :=
      A.toEuclideanLin (WithLp.toLp 2 ![1, 0]) + WithLp.toLp 2 ![0, 0, σ * ρ]
    ¬ GolubWilkinsonCond A b ∧
      ∀ ⦃u : ℝ⦄, 0 < u → u * σ ^ 2 * (2 + ρ) < 1 →
        SemiNormalRecognitionCond A b u ∧ SemiNormalLimitCond A b u (u ^ 2) := by
  intro A b
  have hσ_pos : 0 < σ := zero_lt_one.trans hσ
  have hρ_pos : 0 < ρ := lt_trans (by positivity) hρ
  refine ⟨(@semiNormalRecognition_beats_golubWilkinson_fin_three_two σ ρ 1 hσ hρ_pos).2.2.2.2.1 hρ,
    fun u hu hu_bound ↦ ?_⟩
  have hlt1 : σ ^ 2 * ρ < u⁻¹ := by
    rw [inv_eq_one_div, lt_div_iff₀ hu]
    nlinarith [sq_pos_of_pos hσ_pos]
  obtain ⟨-, hcondA, -, hratio, -, hrec_fn⟩ :=
    @semiNormalRecognition_beats_golubWilkinson_fin_three_two σ ρ u hσ hρ_pos
  refine ⟨hrec_fn hu hlt1, ?_⟩
  rw [semiNormalLimitCond_iff, hcondA, hratio]
  have hsq_eq : u ^ 2 * σ ^ 2 * (2 + ρ) = u * (u * σ ^ 2 * (2 + ρ)) := by ring
  rw [hsq_eq]
  exact mul_lt_of_lt_one_right hu hu_bound

/-- **Augmented vs. semi-normal accuracy for ill-conditioned small-residual problems**:
when $u_r = u^2$ and $\kappa_2(A) \ge u^{-1/2}$ (so `SemiNormalLimitCond A b u (u^2)` cannot hold
because $u \kappa_2(A)^2 (2 + \rho_r) \ge 2 > 1$), the simplified augmented convergence condition
`AugmentedXConvCondSimplified A b u` still holds whenever
$\kappa_2(A)^2 \frac{\|r^*\|_2}{\|A\|_2 \|x^*\|_2} \le u^{-1}$ (e.g., when $\|r^*\|_2$ is
sufficiently small). -/
theorem augmented_beats_semiNormal_for_small_residual {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {u : ℝ}
    (hu : 0 < u) (hκ_large : u⁻¹ ≤ rectCondNumber A ^ 2)
    (hsmall_res : rectCondNumber A ^ 2 *
      (‖trueResidual A b‖ / (‖A‖ * ‖trueSol A b‖)) ≤ u⁻¹) :
    ¬ SemiNormalLimitCond A b u (u ^ 2) ∧ AugmentedXConvCondSimplified A b u := by
  have hρ_nn : 0 ≤ ‖trueResidual A b‖ / (‖A‖ * ‖trueSol A b‖) :=
    div_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have h1 : 1 ≤ u * rectCondNumber A ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hκ_large hu.le
    rwa [mul_inv_cancel₀ hu.ne'] at h
  have hnot_sn : ¬ SemiNormalLimitCond A b u (u ^ 2) := by
    rw [semiNormalLimitCond_iff]
    push Not
    have h2 : u ≤ u ^ 2 * rectCondNumber A ^ 2 := by nlinarith
    nlinarith [sq_nonneg u, sq_nonneg (rectCondNumber A)]
  exact ⟨hnot_sn, augmentedXConvCondSimplified_iff.mpr hsmall_res⟩

/-- **Optimal augmented scaling vs. quadratic condition-number sensitivity**:
under full column rank and `n < m`, optimal diagonal scaling
$\alpha_{\mathrm{opt}} = 2^{-1/2} \sigma_{\min}(A)$ reduces the augmented system condition
number from $\mathcal{O}(\kappa_2(A)^2)$ to
$\kappa_2(\widetilde{A}_{\alpha_{\mathrm{opt}}}) \le 2 \kappa_2(A)$. -/
theorem optimal_augmented_scaling_reduces_cond_sq_to_linear {m n : ℕ} [NeZero n]
    (hnm : n < m) {A : Matrix (Fin m) (Fin n) ℝ} (hA : Function.Injective A.mulVec) :
    let α_opt := 2 ^ (-(1 : ℝ) / 2) * A.minSingularValue
    rectCondNumber A ≤ (scaledAugmentedMatrix A α_opt).l2CondNumber ∧
      (scaledAugmentedMatrix A α_opt).l2CondNumber ≤ 2 * rectCondNumber A ∧
      ∀ {α : ℝ}, 0 < α →
        (scaledAugmentedMatrix A α_opt).l2CondNumber ≤
          (scaledAugmentedMatrix A α).l2CondNumber := by
  have h := optimal_scaling_l2CondNumber_scaledAugmentedMatrix hA
  exact ⟨h.2.1, h.2.2.1, fun {α} hα ↦ h.2.2.2 (by simpa using hnm) hα⟩

/-- **Joint intended-domain non-vacuity witness across all four LSIR approaches**:
on the concrete non-degenerate overdetermined matrix
$A = \begin{pmatrix} 2 & 0 \\ 0 & 1 \\ 0 & 0 \end{pmatrix} \in \mathbb{R}^{3 \times 2}$
with $\kappa_2(A) = 2 > 1$, right-hand side $b = (2, 1, 1/4)^T$ (giving nonzero $x^* = (1, 1)^T$
and nonzero residual $r^* = (0, 0, 1/4)^T$), working precision $u = 1/64$, residual precision
$u_r = u^2 = 1/4096$, QR factor $R = \mathrm{diag}(2, 1)$, and optimal scaling
$\alpha = 2^{-1/2}\sigma_{\min}(A) = 2^{-1/2}$:
1. $A$ has full column rank with $\kappa_2(A) = 2$, $x^* \ne 0$, and $r^* \ne 0$;
2. `GolubWilkinsonCond A b` holds;
3. `SemiNormalRecognitionCond A b u` and `SemiNormalLimitCond A b u u_r` hold;
4. `AugmentedXConvCondSimplified A b u` holds and $\kappa_2(\widetilde{A}_\alpha) \le 4$;
5. all four exact refinement operators (`lsSystemExactStep`, `semiNormalExactStep`,
   `augmentedExactStep`, `combinedExactStep`) converge in one step to $(r^*, x^*)$. -/
theorem joint_lsir_methods_nonvacuous_witness :
    let A : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![2, 0], ![0, 1], ![0, 0]]
    let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 0], ![0, 1]]
    let b : EuclideanSpace ℝ (Fin 3) :=
      A.toEuclideanLin (WithLp.toLp 2 ![1, 0]) + WithLp.toLp 2 ![0, 0, 1 / 4]
    let u : ℝ := 1 / 64
    let u_r : ℝ := u ^ 2
    let α : ℝ := 2 ^ (-(1 : ℝ) / 2) * A.minSingularValue
    Function.Injective A.mulVec ∧
      rectCondNumber A = 2 ∧
      trueSol A b ≠ 0 ∧
      trueResidual A b ≠ 0 ∧
      GolubWilkinsonCond A b ∧
      SemiNormalRecognitionCond A b u ∧
      SemiNormalLimitCond A b u u_r ∧
      AugmentedXConvCondSimplified A b u ∧
      (scaledAugmentedMatrix A α).l2CondNumber ≤ 2 * rectCondNumber A ∧
      (∀ x₀ : EuclideanSpace ℝ (Fin 2),
        lsSystemExactStep A b x₀ = trueSol A b ∧
        semiNormalExactStep A R b x₀ = trueSol A b) ∧
      (∀ rx₀ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2),
        augmentedExactStep A b rx₀ = (trueResidual A b, trueSol A b) ∧
        combinedExactStep A b rx₀ = (trueResidual A b, trueSol A b)) := by
  intro A R b u u_r α
  have hσ : (1 : ℝ) < 2 := by norm_num
  have hρ : (0 : ℝ) < 1 / 8 := by norm_num
  have hb_eq : b = A.toEuclideanLin (WithLp.toLp 2 ![1, 0]) +
      WithLp.toLp 2 ![0, 0, 2 * (1 / 8)] := by
    dsimp only [b]; norm_num
  obtain ⟨hinjA, hcondA, hx_ne, hratio, -, hrec_fn⟩ :=
    @semiNormalRecognition_beats_golubWilkinson_fin_three_two 2 (1 / 8) u hσ hρ
  rw [← hb_eq] at hx_ne hratio hrec_fn
  have hGW : GolubWilkinsonCond A b := by
    rw [golubWilkinsonCond_iff, hcondA, hratio]; norm_num
  have hSN_rec : SemiNormalRecognitionCond A b u :=
    hrec_fn (by dsimp only [u]; norm_num) (by dsimp only [u]; norm_num)
  have hSN_lim : SemiNormalLimitCond A b u u_r := by
    rw [semiNormalLimitCond_iff, hcondA, hratio]; dsimp only [u_r, u]; norm_num
  have hAug_conv : AugmentedXConvCondSimplified A b u := by
    rw [augmentedXConvCondSimplified_iff, hcondA, hratio]; dsimp only [u]; norm_num
  have hr_ne : trueResidual A b ≠ 0 := by
    intro hr0
    rw [hr0, norm_zero, zero_div] at hratio
    linarith
  have hscale := (optimal_augmented_scaling_reduces_cond_sq_to_linear
    (by decide : (2 : ℕ) < 3) hinjA).2.1
  let Q : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1], ![0, 0]]
  have hQ : Q.IsUnitaryCols := Matrix.isUnitaryCols_iff.mpr (by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q, Matrix.mul_apply, Fin.sum_univ_three])
  have hR : IsUnit R := by
    refine (Matrix.isUnit_iff_isUnit_det R).mpr ?_
    simp [R, Matrix.det_fin_two]
  have hAQR : A = Q * R := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, Q, R, Matrix.mul_apply]
  refine ⟨hinjA, hcondA, hx_ne, hr_ne, hGW, hSN_rec, hSN_lim, hAug_conv, hscale,
    fun x₀ ↦ ⟨lsSystemExactStep_eq_trueSol hinjA b x₀,
      semiNormalExactStep_eq_trueSol hQ hR hAQR b x₀⟩,
    fun rx₀ ↦ ⟨augmentedExactStep_eq hinjA b rx₀,
      combinedExactStep_eq_truePair hinjA b rx₀⟩⟩

end SummaryAndSynthesis

end Papers.arxiv_2405_18363
