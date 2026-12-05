module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annika Fürnsinn, Christian Ebenbauer, and
   Bahman Gharesifard, "Flexible-step MPC for Switched Linear Systems with No Quadratic Common
   Lyapunov Function", arXiv:2404.07870v2, https://arxiv.org/abs/2404.07870v2 (2025). Original
   paper copyright (c) 2024-2025 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import Papers.arxiv_2404_07870.Defs

import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Linear Systems, LMI Formulation of the Average Decrease Constraint, and Feasibility

This module formalizes Section 3 of Annika Fürnsinn, Christian Ebenbauer, and Bahman Gharesifard,
*Flexible-step MPC for Switched Linear Systems with No Quadratic Common Lyapunov Function*
(`arXiv:2404.07870v2`), casting the average decrease constraint for linear systems
`x^{k+1} = A x^k + B u^k` with quadratic candidate `V x = x ⬝ᵥ x` and linear feedback `u = K x` as
a Linear Matrix Inequality (LMI) and proving feasibility under Schur stability / open unit-disk
eigenvalues of `A + B * K`.

## Main declarations

- **Linear dynamics and quadratic Lyapunov candidates**: `Papers.arxiv_2404_07870.linearDynamics`,
  `Papers.arxiv_2404_07870.linearDynamics_zero_zero`,
  `Papers.arxiv_2404_07870.isContinuousOriginDynamics_linearDynamics`,
  `Papers.arxiv_2404_07870.quadLyapunov`, `Papers.arxiv_2404_07870.continuous_quadLyapunov`,
  `Papers.arxiv_2404_07870.isPosDefFun_quadLyapunov`, `Papers.arxiv_2404_07870.epsQuadDecay`,
  `Papers.arxiv_2404_07870.continuous_epsQuadDecay`,
  `Papers.arxiv_2404_07870.isPosDefFun_epsQuadDecay`,
  `Papers.arxiv_2404_07870.isRadiallyUnbounded_epsQuadDecay`,
  `Papers.arxiv_2404_07870.quadLyapunov_sub_epsQuadDecay_nonneg`.
- **Feedback rollout and LMI algebraic bridge**: `Papers.arxiv_2404_07870.feedbackControlMat`,
  `Papers.arxiv_2404_07870.controlMatRollout_linearDynamics_feedback`,
  `Papers.arxiv_2404_07870.stackedClosedLoopPow`,
  `Papers.arxiv_2404_07870.stackedClosedLoopPow_mulVec`,
  `Papers.arxiv_2404_07870.adcWeightBlockMatrix`,
  `Papers.arxiv_2404_07870.isSymm_adcWeightBlockMatrix`,
  `Papers.arxiv_2404_07870.posSemidef_adcWeightBlockMatrix_of_nonneg`,
  `Papers.arxiv_2404_07870.posSemidef_adcWeightBlockMatrix_iff`,
  `Papers.arxiv_2404_07870.trace_adcWeightBlockMatrix`,
  `Papers.arxiv_2404_07870.transpose_stackedClosedLoopPow_mul_adcWeightBlockMatrix_mul`,
  `Papers.arxiv_2404_07870.dotProduct_adcLMI_eq`, `Papers.arxiv_2404_07870.IsADCLMISolution`,
  `Papers.arxiv_2404_07870.IsADCLMISolution.isADCWeightVec`,
  `Papers.arxiv_2404_07870.isADCLMISolution_iff_trace`,
  `Papers.arxiv_2404_07870.isGeneralizedDCLFZero_of_isADCLMISolution`,
  `Papers.arxiv_2404_07870.isMPCFeasible_of_isADCLMISolution`.
- **Spectral characterizations and LMI feasibility**:
  `Papers.arxiv_2404_07870.isSchurStable_iff_forall_isRoot_charpoly_norm_lt_one`,
  `Papers.arxiv_2404_07870.isSchurStable_iff_forall_hasEigenvalue_norm_lt_one`,
  `Papers.arxiv_2404_07870.eventually_exists_isADCLMISolution_of_isSchurStable`,
  `Papers.arxiv_2404_07870.eventually_exists_pos_isADCLMISolution_of_isSchurStable`,
  `Papers.arxiv_2404_07870.exists_isADCLMISolution_of_eigenvalues_lt_one`,
  `Papers.arxiv_2404_07870.exists_isGeneralizedDCLFZero_of_eigenvalues_lt_one`.
- **Shared matrix verification helpers**:
  `Papers.arxiv_2404_07870.isSchurStable_of_linftyOpNorm_pow_lt_one`,
  `Papers.arxiv_2404_07870.posSemidef_finTwo_of_minors`,
  `Papers.arxiv_2404_07870.posSemidef_finThree_of_minors`.
- **Non-vacuity and sharpness witnesses**:
  `Papers.arxiv_2404_07870.exists_isADCLMISolution_two_not_one`.

## Source correspondence

- Specification file: `main.tex` (`arXiv:2404.07870v2`, Section 3).
- Equation (8): `Papers.arxiv_2404_07870.linearDynamics`,
  `Papers.arxiv_2404_07870.isContinuousOriginDynamics_linearDynamics`.
- Equation (9) and quadratic DCLF (`V(x) = ‖x‖²`, `α(x) = ε ‖x‖²`):
  `Papers.arxiv_2404_07870.quadLyapunov`, `Papers.arxiv_2404_07870.epsQuadDecay`,
  `Papers.arxiv_2404_07870.feedbackControlMat`,
  `Papers.arxiv_2404_07870.controlMatRollout_linearDynamics_feedback`.
- Stacked closed-loop matrix `Φ`, block-diagonal weight matrix `Λ`, and LMI system
  Equations (10)–(12): `Papers.arxiv_2404_07870.stackedClosedLoopPow`,
  `Papers.arxiv_2404_07870.adcWeightBlockMatrix`,
  `Papers.arxiv_2404_07870.transpose_stackedClosedLoopPow_mul_adcWeightBlockMatrix_mul`,
  `Papers.arxiv_2404_07870.dotProduct_adcLMI_eq`, `Papers.arxiv_2404_07870.IsADCLMISolution`,
  `Papers.arxiv_2404_07870.isADCLMISolution_iff_trace`,
  `Papers.arxiv_2404_07870.isGeneralizedDCLFZero_of_isADCLMISolution`,
  `Papers.arxiv_2404_07870.isMPCFeasible_of_isADCLMISolution`.
- Theorem 3.1 and single-step reduction Equation (13):
  `Papers.arxiv_2404_07870.isSchurStable_iff_forall_isRoot_charpoly_norm_lt_one`,
  `Papers.arxiv_2404_07870.isSchurStable_iff_forall_hasEigenvalue_norm_lt_one`,
  `Papers.arxiv_2404_07870.eventually_exists_isADCLMISolution_of_isSchurStable`,
  `Papers.arxiv_2404_07870.eventually_exists_pos_isADCLMISolution_of_isSchurStable`,
  `Papers.arxiv_2404_07870.exists_isADCLMISolution_of_eigenvalues_lt_one`,
  `Papers.arxiv_2404_07870.exists_isGeneralizedDCLFZero_of_eigenvalues_lt_one`.
-/

@[expose] public section

namespace Papers.arxiv_2404_07870

open scoped Matrix Topology

/-! ### Linear dynamics and quadratic Lyapunov candidates -/

section LinearQuadratic

/-- Discrete-time linear control dynamics `x ↦ u ↦ A *ᵥ x + B *ᵥ u`. -/
def linearDynamics {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (x : Fin n → ℝ) (u : Fin p → ℝ) : Fin n → ℝ :=
  A *ᵥ x + B *ᵥ u

/-- Definitional equality for `linearDynamics`. -/
theorem linearDynamics_def {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) :
    linearDynamics A B = fun x u ↦ A *ᵥ x + B *ᵥ u := rfl

/-- Pointwise evaluation of `linearDynamics`. -/
@[simp, grind =]
lemma linearDynamics_apply {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (x : Fin n → ℝ) (u : Fin p → ℝ) :
    linearDynamics A B x u = A *ᵥ x + B *ᵥ u := rfl

/-- Evaluating `linearDynamics` at zero state and zero input yields zero. -/
theorem linearDynamics_zero_zero {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) :
    linearDynamics A B 0 0 = 0 := by simp

/-- Unconstrained linear dynamics `linearDynamics A B` satisfy
`IsContinuousOriginDynamics`. -/
theorem isContinuousOriginDynamics_linearDynamics {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) :
    IsContinuousOriginDynamics (linearDynamics A B) Set.univ Set.univ := by
  rw [linearDynamics_def]
  exact isContinuousOriginDynamics_linear A B

private lemma dotProduct_self_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ x ⬝ᵥ x := by
  simpa [dotProduct] using Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)

/-- Quadratic Lyapunov candidate `V x = x ⬝ᵥ x` on `Fin n → ℝ`. -/
def quadLyapunov {n : ℕ} (x : Fin n → ℝ) : ℝ := x ⬝ᵥ x

/-- Definitional equality for `quadLyapunov`. -/
theorem quadLyapunov_def {n : ℕ} :
    (quadLyapunov : (Fin n → ℝ) → ℝ) = fun x ↦ x ⬝ᵥ x := rfl

/-- Pointwise evaluation of `quadLyapunov`. -/
@[simp, grind =]
lemma quadLyapunov_apply {n : ℕ} (x : Fin n → ℝ) :
    quadLyapunov x = x ⬝ᵥ x := rfl

/-- Continuity of `quadLyapunov`. -/
theorem continuous_quadLyapunov {n : ℕ} :
    Continuous (quadLyapunov : (Fin n → ℝ) → ℝ) := by
  simp only [quadLyapunov_def]; fun_prop

/-- Positive definiteness of `quadLyapunov` in the sense of `IsPosDefFun`. -/
theorem isPosDefFun_quadLyapunov {n : ℕ} :
    IsPosDefFun (quadLyapunov : (Fin n → ℝ) → ℝ) := by
  refine ⟨by simp, fun x hx ↦ ?_⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have hi_pos : 0 < x i * x i := mul_self_pos.mpr hi
  have hle : x i * x i ≤ x ⬝ᵥ x := by
    simpa [dotProduct] using Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (x j))
      (Finset.mem_univ i)
  exact lt_of_lt_of_le hi_pos hle

/-- Quadratic comparison function `α x = ε * (x ⬝ᵥ x)` used in the LMI average decrease
condition. -/
def epsQuadDecay {n : ℕ} (ε : ℝ) (x : Fin n → ℝ) : ℝ := ε * (x ⬝ᵥ x)

/-- Definitional equality for `epsQuadDecay`. -/
theorem epsQuadDecay_def {n : ℕ} (ε : ℝ) :
    (epsQuadDecay ε : (Fin n → ℝ) → ℝ) = fun x ↦ ε * (x ⬝ᵥ x) := rfl

/-- Pointwise evaluation of `epsQuadDecay`. -/
@[simp, grind =]
lemma epsQuadDecay_apply {n : ℕ} (ε : ℝ) (x : Fin n → ℝ) :
    epsQuadDecay ε x = ε * (x ⬝ᵥ x) := rfl

/-- Continuity of `epsQuadDecay`. -/
theorem continuous_epsQuadDecay {n : ℕ} (ε : ℝ) :
    Continuous (epsQuadDecay ε : (Fin n → ℝ) → ℝ) := by
  simp only [epsQuadDecay_def]; fun_prop

/-- Positive definiteness of `epsQuadDecay ε` when `0 < ε`. -/
theorem isPosDefFun_epsQuadDecay {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    IsPosDefFun (epsQuadDecay ε : (Fin n → ℝ) → ℝ) :=
  ⟨by simp, fun x hx ↦ mul_pos hε (isPosDefFun_quadLyapunov.pos hx)⟩

/-- Radial unboundedness of `epsQuadDecay ε` when `0 < ε`. -/
theorem isRadiallyUnbounded_epsQuadDecay {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    IsRadiallyUnbounded (epsQuadDecay ε : (Fin n → ℝ) → ℝ) := by
  rw [isRadiallyUnbounded_vec_iff]
  intro R
  refine ⟨√(max (R / ε) 0), fun x hx ↦ ?_⟩
  have hsq : √(max (R / ε) 0) ^ 2 ≤ (√(x ⬝ᵥ x)) ^ 2 := by
    nlinarith [Real.sqrt_nonneg (max (R / ε) 0), Real.sqrt_nonneg (x ⬝ᵥ x)]
  rw [Real.sq_sqrt (le_max_right _ _), Real.sq_sqrt (dotProduct_self_nonneg x)] at hsq
  have hdiv : R / ε ≤ x ⬝ᵥ x := (le_max_left (R / ε) 0).trans hsq
  calc R = ε * (R / ε) := by field_simp [hε.ne']
    _ ≤ ε * (x ⬝ᵥ x) := mul_le_mul_of_nonneg_left hdiv hε.le

/-- Dominance `0 ≤ quadLyapunov x - epsQuadDecay ε x` whenever `ε ≤ 1`. -/
theorem quadLyapunov_sub_epsQuadDecay_nonneg {n : ℕ} {ε : ℝ} (hε : ε ≤ 1) (x : Fin n → ℝ) :
    0 ≤ quadLyapunov x - epsQuadDecay ε x := by
  rw [quadLyapunov_apply, epsQuadDecay_apply]
  have hsub : 0 ≤ 1 - ε := sub_nonneg.mpr hε
  nlinarith [dotProduct_self_nonneg x]

end LinearQuadratic

/-! ### Feedback rollout, stacked closed-loop matrix, and LMI equivalence -/

section AlgebraicLMIBridge

/-- `m`-step state-feedback control matrix whose `j`-th column is `K *ᵥ ((A + B * K) ^ j *ᵥ x₀)`. -/
def feedbackControlMat {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (K : Matrix (Fin p) (Fin n) ℝ)
    (m : ℕ) (x₀ : Fin n → ℝ) : Matrix (Fin p) (Fin m) ℝ :=
  Matrix.of fun i j ↦ (K *ᵥ (((A + B * K) ^ j.1) *ᵥ x₀)) i

/-- Definitional equality for `feedbackControlMat`. -/
theorem feedbackControlMat_def {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (K : Matrix (Fin p) (Fin n) ℝ)
    (m : ℕ) (x₀ : Fin n → ℝ) :
    feedbackControlMat A B K m x₀ =
      Matrix.of fun i j ↦ (K *ᵥ (((A + B * K) ^ j.1) *ᵥ x₀)) i := rfl

/-- Entrywise evaluation of `feedbackControlMat`. -/
@[simp, grind =]
lemma feedbackControlMat_apply {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (K : Matrix (Fin p) (Fin n) ℝ)
    (m : ℕ) (x₀ : Fin n → ℝ) (i : Fin p) (j : Fin m) :
    feedbackControlMat A B K m x₀ i j = (K *ᵥ (((A + B * K) ^ j.1) *ᵥ x₀)) i := rfl

/-- Rolling out `linearDynamics A B` from `x₀` under
`feedbackControlMat A B K m x₀` yields `((A + B * K) ^ k) *ᵥ x₀` for `k ≤ m`. -/
theorem controlMatRollout_linearDynamics_feedback {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (K : Matrix (Fin p) (Fin n) ℝ) (m : ℕ)
    (x₀ : Fin n → ℝ) {k : ℕ} (hk : k ≤ m) :
    controlMatRollout (linearDynamics A B) x₀ (feedbackControlMat A B K m x₀) k =
      ((A + B * K) ^ k) *ᵥ x₀ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hlt : k < m := Nat.lt_of_succ_le hk
    rw [controlMatRollout_succ_of_lt _ _ _ hlt, ih (Nat.le_of_lt hlt), linearDynamics_apply]
    have hcol : controlMatCol (feedbackControlMat A B K m x₀) ⟨k, hlt⟩ =
        K *ᵥ (((A + B * K) ^ k) *ᵥ x₀) := by
      ext i; simp [controlMatCol_apply]
    rw [hcol, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      ← Matrix.add_mulVec, ← Matrix.add_mul, ← pow_succ']

/-- Stacked closed-loop matrix `Φ` whose `j`-th block row is `(A + B * K) ^ (j.1 + 1)`. -/
def stackedClosedLoopPow {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (K : Matrix (Fin p) (Fin n) ℝ) (m : ℕ) :
    Matrix (Fin n × Fin m) (Fin n) ℝ :=
  Matrix.of fun ij k ↦ ((A + B * K) ^ (ij.2.1 + 1)) ij.1 k

/-- Definitional equality for `stackedClosedLoopPow`. -/
theorem stackedClosedLoopPow_def {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (K : Matrix (Fin p) (Fin n) ℝ) (m : ℕ) :
    stackedClosedLoopPow A B K m =
      Matrix.of fun ij k ↦ ((A + B * K) ^ (ij.2.1 + 1)) ij.1 k := rfl

/-- Entrywise evaluation of `stackedClosedLoopPow`. -/
@[simp, grind =]
lemma stackedClosedLoopPow_apply {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (K : Matrix (Fin p) (Fin n) ℝ) (m : ℕ)
    (ij : Fin n × Fin m) (k : Fin n) :
    stackedClosedLoopPow A B K m ij k = ((A + B * K) ^ (ij.2.1 + 1)) ij.1 k := rfl

/-- Action of `stackedClosedLoopPow` on an initial state `x₀`: its `(i, j)` coordinate is
the `i`-th coordinate of `((A + B * K) ^ (j.1 + 1)) *ᵥ x₀`. -/
@[simp]
lemma stackedClosedLoopPow_mulVec {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (K : Matrix (Fin p) (Fin n) ℝ) (m : ℕ)
    (x₀ : Fin n → ℝ) :
    stackedClosedLoopPow A B K m *ᵥ x₀ =
      fun ij ↦ (((A + B * K) ^ (ij.2.1 + 1)) *ᵥ x₀) ij.1 := rfl

/-- Block-diagonal LMI weight matrix `Λ = diag((σ_1 / m) • I, ..., (σ_m / m) • I)`. -/
noncomputable def adcWeightBlockMatrix (n m : ℕ) (σ : Fin m → ℝ) :
    Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ :=
  Matrix.blockDiagonal fun j : Fin m ↦ (σ j / m) • (1 : Matrix (Fin n) (Fin n) ℝ)

/-- Definitional equality for `adcWeightBlockMatrix`. -/
theorem adcWeightBlockMatrix_def (n m : ℕ) (σ : Fin m → ℝ) :
    adcWeightBlockMatrix n m σ =
      Matrix.blockDiagonal fun j : Fin m ↦ (σ j / m) • (1 : Matrix (Fin n) (Fin n) ℝ) := rfl

private lemma adcWeightBlockMatrix_eq_diagonal (n m : ℕ) (σ : Fin m → ℝ) :
    adcWeightBlockMatrix n m σ = Matrix.diagonal fun ij : Fin n × Fin m ↦ σ ij.2 / m := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  rw [adcWeightBlockMatrix_def, Matrix.blockDiagonal_apply, Matrix.diagonal_apply]
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Prod.mk.injEq]
  by_cases hj : j₁ = j₂ <;> by_cases hi : i₁ = i₂ <;> simp [hj, hi]

/-- Entrywise evaluation of `adcWeightBlockMatrix`. -/
@[simp, grind =]
lemma adcWeightBlockMatrix_apply (n m : ℕ) (σ : Fin m → ℝ) (ij₁ ij₂ : Fin n × Fin m) :
    adcWeightBlockMatrix n m σ ij₁ ij₂ = if ij₁ = ij₂ then σ ij₁.2 / m else 0 := by
  rw [adcWeightBlockMatrix_eq_diagonal, Matrix.diagonal_apply]

/-- Symmetry of `adcWeightBlockMatrix`. -/
theorem isSymm_adcWeightBlockMatrix (n m : ℕ) (σ : Fin m → ℝ) :
    (adcWeightBlockMatrix n m σ).IsSymm := by
  ext ij₁ ij₂
  simp only [Matrix.transpose_apply, adcWeightBlockMatrix_apply]
  by_cases h : ij₁ = ij₂
  · simp [h]
  · simp [h, Ne.symm h]

/-- Nonnegative weights `0 ≤ σ j` guarantee positive semidefiniteness of
`adcWeightBlockMatrix`. -/
theorem posSemidef_adcWeightBlockMatrix_of_nonneg {n m : ℕ} {σ : Fin m → ℝ}
    (hσ : ∀ j, 0 ≤ σ j) :
    (adcWeightBlockMatrix n m σ).PosSemidef := by
  rw [adcWeightBlockMatrix_eq_diagonal, Matrix.posSemidef_diagonal_iff]
  intro ij
  exact div_nonneg (hσ ij.2) (Nat.cast_nonneg m)

/-- For `0 < n` and `0 < m`, `adcWeightBlockMatrix n m σ` is positive semidefinite if and
only if every weight satisfies `0 ≤ σ j`. -/
theorem posSemidef_adcWeightBlockMatrix_iff {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {σ : Fin m → ℝ} :
    (adcWeightBlockMatrix n m σ).PosSemidef ↔ ∀ j, 0 ≤ σ j := by
  rw [adcWeightBlockMatrix_eq_diagonal, Matrix.posSemidef_diagonal_iff]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  refine ⟨fun h j ↦ ?_, fun h ij ↦ div_nonneg (h ij.2) hm_pos.le⟩
  exact (div_nonneg_iff.mp (h (⟨0, hn⟩, j))).elim (fun h1 ↦ h1.1)
    fun h2 ↦ absurd h2.2 (not_le_of_gt hm_pos)

/-- Trace formula `(adcWeightBlockMatrix n m σ).trace = (n : ℝ) * ((∑ j : Fin m, σ j) / m)`. -/
theorem trace_adcWeightBlockMatrix (n m : ℕ) (σ : Fin m → ℝ) :
    (adcWeightBlockMatrix n m σ).trace = (n : ℝ) * ((∑ j : Fin m, σ j) / m) := by
  rw [adcWeightBlockMatrix_eq_diagonal, Matrix.trace_diagonal, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_div]

/-- Expansion of `Φᵀ * Λ * Φ` into the weighted sum of closed-loop Gram matrices
`∑ j : Fin m, (σ j / m) • (((A + B * K) ^ (j.1 + 1))ᵀ * ((A + B * K) ^ (j.1 + 1)))`. -/
theorem transpose_stackedClosedLoopPow_mul_adcWeightBlockMatrix_mul {n p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (K : Matrix (Fin p) (Fin n) ℝ) (m : ℕ) (σ : Fin m → ℝ) :
    (stackedClosedLoopPow A B K m)ᵀ * adcWeightBlockMatrix n m σ *
        stackedClosedLoopPow A B K m =
      ∑ j : Fin m, (σ j / m) •
        (((A + B * K) ^ (j.1 + 1))ᵀ * ((A + B * K) ^ (j.1 + 1))) := by
  ext a b
  rw [Matrix.mul_assoc, adcWeightBlockMatrix_eq_diagonal, Matrix.mul_apply, Matrix.sum_apply]
  simp_rw [Matrix.diagonal_mul]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply,
    stackedClosedLoopPow_apply, Matrix.mul_apply]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma isSymm_adcLMI {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (K : Matrix (Fin p) (Fin n) ℝ) (m : ℕ) (ε : ℝ)
    (σ : Fin m → ℝ) :
    (-((stackedClosedLoopPow A B K m)ᵀ * adcWeightBlockMatrix n m σ *
        stackedClosedLoopPow A B K m) + 1 - ε • 1).IsSymm := by
  refine ((Matrix.IsSymm.neg ?_).add Matrix.isSymm_one).sub (Matrix.isSymm_one.smul ε)
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    (isSymm_adcWeightBlockMatrix n m σ).eq, Matrix.mul_assoc]

/-- Exact quadratic form equivalence between `-(Φᵀ * Λ * Φ) + 1 - ε • 1` and the average
decrease expression `(1 - ε) * (x₀ ⬝ᵥ x₀) - (∑ j, σ j * ‖x^{j+1}‖^2) / m`. -/
theorem dotProduct_adcLMI_eq {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (K : Matrix (Fin p) (Fin n) ℝ) (m : ℕ) (ε : ℝ)
    (σ : Fin m → ℝ) (x₀ : Fin n → ℝ) :
    x₀ ⬝ᵥ ((-((stackedClosedLoopPow A B K m)ᵀ * adcWeightBlockMatrix n m σ *
        stackedClosedLoopPow A B K m) + 1 - ε • 1) *ᵥ x₀) =
      (1 - ε) * (x₀ ⬝ᵥ x₀) -
        (∑ j : Fin m, σ j * ((((A + B * K) ^ (j.1 + 1)) *ᵥ x₀) ⬝ᵥ
          (((A + B * K) ^ (j.1 + 1)) *ᵥ x₀))) / m := by
  rw [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_add, dotProduct_neg,
    dotProduct_smul, smul_eq_mul,
    transpose_stackedClosedLoopPow_mul_adcWeightBlockMatrix_mul,
    Matrix.sum_mulVec, dotProduct_sum]
  have hsum : (∑ j : Fin m, x₀ ⬝ᵥ (((σ j / m) • (((A + B * K) ^ (j.1 + 1))ᵀ *
        ((A + B * K) ^ (j.1 + 1)))) *ᵥ x₀)) =
      (∑ j : Fin m, σ j * ((((A + B * K) ^ (j.1 + 1)) *ᵥ x₀) ⬝ᵥ
        (((A + B * K) ^ (j.1 + 1)) *ᵥ x₀))) / m := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    ring
  rw [hsum]
  ring

/-- Feasibility predicate for the linear average-decrease-constraint LMI system: requires `0 < m`,
`0 < ε`, `ε < 1`, nonnegative weights `0 ≤ σ j`, positive semidefiniteness of
`-(Φᵀ * Λ * Φ) + 1 - ε • 1` and `Λ`, and average weight `1 ≤ (∑ j, σ j) / m`. -/
def IsADCLMISolution {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (K : Matrix (Fin p) (Fin n) ℝ) (m : ℕ) (ε : ℝ)
    (σ : Fin m → ℝ) : Prop :=
  0 < m ∧ 0 < ε ∧ ε < 1 ∧ (∀ j, 0 ≤ σ j) ∧
    (-((stackedClosedLoopPow A B K m)ᵀ * adcWeightBlockMatrix n m σ *
        stackedClosedLoopPow A B K m) + 1 - ε • 1).PosSemidef ∧
    (adcWeightBlockMatrix n m σ).PosSemidef ∧
    1 ≤ (∑ j : Fin m, σ j) / m

/-- Definitional equality for `IsADCLMISolution`. -/
theorem isADCLMISolution_def {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (K : Matrix (Fin p) (Fin n) ℝ) (m : ℕ) (ε : ℝ)
    (σ : Fin m → ℝ) :
    IsADCLMISolution A B K m ε σ =
      (0 < m ∧ 0 < ε ∧ ε < 1 ∧ (∀ j, 0 ≤ σ j) ∧
        (-((stackedClosedLoopPow A B K m)ᵀ * adcWeightBlockMatrix n m σ *
            stackedClosedLoopPow A B K m) + 1 - ε • 1).PosSemidef ∧
        (adcWeightBlockMatrix n m σ).PosSemidef ∧
        1 ≤ (∑ j : Fin m, σ j) / m) := rfl

/-- Characterization of `IsADCLMISolution`. -/
@[simp, grind =]
lemma isADCLMISolution_iff {n p : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin p) ℝ} {K : Matrix (Fin p) (Fin n) ℝ} {m : ℕ} {ε : ℝ}
    {σ : Fin m → ℝ} :
    IsADCLMISolution A B K m ε σ ↔
      0 < m ∧ 0 < ε ∧ ε < 1 ∧ (∀ j, 0 ≤ σ j) ∧
        (-((stackedClosedLoopPow A B K m)ᵀ * adcWeightBlockMatrix n m σ *
            stackedClosedLoopPow A B K m) + 1 - ε • 1).PosSemidef ∧
        (adcWeightBlockMatrix n m σ).PosSemidef ∧
        1 ≤ (∑ j : Fin m, σ j) / m := Iff.rfl

/-- An ADC LMI solution induces a valid `IsADCWeightVec`. -/
theorem IsADCLMISolution.isADCWeightVec {n p : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin p) ℝ} {K : Matrix (Fin p) (Fin n) ℝ} {m : ℕ} {ε : ℝ}
    {σ : Fin m → ℝ} (h : IsADCLMISolution A B K m ε σ) :
    IsADCWeightVec m σ :=
  ⟨h.1, h.2.2.2.1, h.2.2.2.2.2.2⟩

/-- When `0 < n`, the weight-average constraint `1 ≤ (∑ j, σ j) / m` in `IsADCLMISolution`
is equivalent to the trace bound `(n : ℝ) ≤ (adcWeightBlockMatrix n m σ).trace`. -/
theorem isADCLMISolution_iff_trace {n p : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin p) ℝ}
    {K : Matrix (Fin p) (Fin n) ℝ} {m : ℕ} {ε : ℝ} {σ : Fin m → ℝ} :
    IsADCLMISolution A B K m ε σ ↔
      0 < m ∧ 0 < ε ∧ ε < 1 ∧ (∀ j, 0 ≤ σ j) ∧
        (-((stackedClosedLoopPow A B K m)ᵀ * adcWeightBlockMatrix n m σ *
            stackedClosedLoopPow A B K m) + 1 - ε • 1).PosSemidef ∧
        (adcWeightBlockMatrix n m σ).PosSemidef ∧
        (n : ℝ) ≤ (adcWeightBlockMatrix n m σ).trace := by
  rw [isADCLMISolution_iff, trace_adcWeightBlockMatrix]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  simp only [le_mul_iff_one_le_right hn_pos]

private lemma adc_ineq_of_isADCLMISolution {n p : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin p) ℝ} {K : Matrix (Fin p) (Fin n) ℝ} {m : ℕ} {ε : ℝ}
    {σ : Fin m → ℝ} (hsol : IsADCLMISolution A B K m ε σ) {N : ℕ} (hmN : m ≤ N)
    (x₀ : Fin n → ℝ) :
    (∑ j : Fin m, σ j * quadLyapunov (controlMatRollout (linearDynamics A B) x₀
        (feedbackControlMat A B K N x₀) (j.1 + 1))) / m - quadLyapunov x₀ ≤
      -epsQuadDecay ε x₀ := by
  have hnonneg := hsol.2.2.2.2.1.dotProduct_mulVec_nonneg x₀
  rw [star_trivial, dotProduct_adcLMI_eq] at hnonneg
  have hsum : (∑ j : Fin m, σ j * quadLyapunov (controlMatRollout (linearDynamics A B) x₀
        (feedbackControlMat A B K N x₀) (j.1 + 1))) =
      ∑ j : Fin m, σ j * ((((A + B * K) ^ (j.1 + 1)) *ᵥ x₀) ⬝ᵥ
        (((A + B * K) ^ (j.1 + 1)) *ᵥ x₀)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [controlMatRollout_linearDynamics_feedback A B K N x₀ (by omega), quadLyapunov_apply]
  rw [hsum, quadLyapunov_apply, epsQuadDecay_apply]
  linarith

/-- Every `IsADCLMISolution` certifies `quadLyapunov` as a `q = 0` generalized
DCLF (`IsGeneralizedDCLFZero`) for `linearDynamics A B`. -/
theorem isGeneralizedDCLFZero_of_isADCLMISolution {n p : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin p) ℝ}
    {K : Matrix (Fin p) (Fin n) ℝ} {m : ℕ} {ε : ℝ} {σ : Fin m → ℝ}
    (hsol : IsADCLMISolution A B K m ε σ) :
    IsGeneralizedDCLFZero (linearDynamics A B) Set.univ Set.univ m σ quadLyapunov := by
  rw [isGeneralizedDCLFZero_univ_iff]
  refine ⟨continuous_quadLyapunov, isPosDefFun_quadLyapunov, hsol.isADCWeightVec,
    epsQuadDecay ε, continuous_epsQuadDecay ε, isRadiallyUnbounded_epsQuadDecay hsol.2.1,
    isPosDefFun_epsQuadDecay hsol.2.1,
    quadLyapunov_sub_epsQuadDecay_nonneg hsol.2.2.1.le, fun x₀ ↦ ?_⟩
  exact ⟨feedbackControlMat A B K m x₀, adc_ineq_of_isADCLMISolution hsol le_rfl x₀⟩

/-- Every `IsADCLMISolution` certifies `IsMPCFeasible` on unconstrained state
and input spaces (`q = 0`) using the feedback control matrix `feedbackControlMat A B K N x`
whenever `m ≤ Np ≤ N`. -/
theorem isMPCFeasible_of_isADCLMISolution {n p Np N m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin p) ℝ}
    {K : Matrix (Fin p) (Fin n) ℝ} {ε : ℝ} {σ : Fin m → ℝ}
    (hsol : IsADCLMISolution A B K m ε σ) (x : Fin n → ℝ)
    (uPrev : Matrix (Fin p) (Fin 0) ℝ) (hmNp : m ≤ Np) (hNpN : Np ≤ N) :
    IsMPCFeasible (linearDynamics A B) Set.univ Set.univ Set.univ Np N m 0 σ
      (fun z ↦ quadLyapunov z.1) (fun z ↦ epsQuadDecay ε z.1) x uPrev
      (feedbackControlMat A B K N x) := by
  rw [isMPCFeasible_iff_of_le (by omega)]
  refine ⟨Nat.zero_le Np, hmNp, hsol.1, hNpN, Set.Subset.rfl, by simp,
    isContinuousOriginDynamics_linearDynamics A B, hsol.isADCWeightVec, by simp, by simp,
    fun _ ↦ by simp, ?_⟩
  simpa using adc_ineq_of_isADCLMISolution hsol (hmNp.trans hNpN) x

end AlgebraicLMIBridge

/-! ### Spectral characterizations and LMI feasibility theorem -/

section MainTheorem

/-- Schur stability of a real matrix `M` holds if and only if every complex root `μ` of its
characteristic polynomial `M.charpoly.map Complex.ofRealHom` satisfies `‖μ‖ < 1`. -/
theorem isSchurStable_iff_forall_isRoot_charpoly_norm_lt_one {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) :
    M.IsSchurStable ↔
      ∀ μ : ℂ, (M.charpoly.map Complex.ofRealHom).IsRoot μ → ‖μ‖ < 1 := by
  rw [Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one]
  refine forall_congr' fun μ ↦ ?_
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map]

/-- Schur stability of a real matrix `M` holds if and only if every complex eigenvalue `μ` of
`(M.map Complex.ofRealHom).toLin'` satisfies `‖μ‖ < 1`. -/
theorem isSchurStable_iff_forall_hasEigenvalue_norm_lt_one {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) :
    M.IsSchurStable ↔
      ∀ μ : ℂ, Module.End.HasEigenvalue (M.map Complex.ofRealHom).toLin' μ → ‖μ‖ < 1 := by
  rw [Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one]
  refine forall_congr' fun μ ↦ ?_
  rw [Module.End.hasEigenvalue_iff_mem_spectrum, Matrix.spectrum_toLin']

private lemma exists_mulVec_dotProduct_bound_of_isSchurStable {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSchurStable) :
    ∃ C > 0, ∃ γ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (k : ℕ) (x : Fin n → ℝ),
        ((M ^ k) *ᵥ x) ⬝ᵥ ((M ^ k) *ᵥ x) ≤ C * (γ ^ 2) ^ k * (x ⬝ᵥ x) := by
  obtain ⟨B, hB, γ, hγ, hbound⟩ := Matrix.isSchurStable_iff_exists_mulVec_norm_bound.mp hM
  have hnorm_sq : ∀ y : Fin n → ℝ, ‖WithLp.toLp 2 y‖ ^ 2 = y ⬝ᵥ y := fun y ↦ by
    simpa [dotProduct, sq] using EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 y)
  refine ⟨B ^ 2, sq_pos_of_pos hB, γ, hγ, fun k x ↦ ?_⟩
  have hk := hbound k x
  have hsq : ‖WithLp.toLp 2 ((M ^ k) *ᵥ x)‖ ^ 2 ≤ (B * γ ^ k * ‖WithLp.toLp 2 x‖) ^ 2 := by
    have h1 : 0 ≤ ‖WithLp.toLp 2 ((M ^ k) *ᵥ x)‖ := norm_nonneg _
    have h2 : 0 ≤ B * γ ^ k * ‖WithLp.toLp 2 x‖ := h1.trans hk
    nlinarith
  rw [hnorm_sq, mul_pow, mul_pow, hnorm_sq, ← pow_mul, mul_comm k 2, pow_mul] at hsq
  exact hsq

private lemma eventually_pow_sq_bound (C : ℝ) {γ δ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ m ≥ N, C * (γ ^ 2) ^ m ≤ δ := by
  have hγ2_nn : 0 ≤ γ ^ 2 := sq_nonneg γ
  have hγ2_lt : γ ^ 2 < 1 := by nlinarith [hγ.1, hγ.2]
  have htend : Filter.Tendsto (fun m : ℕ ↦ C * (γ ^ 2) ^ m) Filter.atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ2_nn hγ2_lt).const_mul C
  exact Filter.eventually_atTop.mp ((htend.eventually (Iio_mem_nhds hδ)).mono
    fun _ (h : _ < δ) ↦ h.le)

/-- Whenever `A + B * K` is Schur stable and `0 < ε < 1`, there exists `m₀ > 0` such that for all
`m ≥ m₀` the single-endpoint weight choice `σ j = if j.1 + 1 = m then (m : ℝ) else 0` solves the
ADC LMI system. -/
theorem eventually_exists_isADCLMISolution_of_isSchurStable {n p : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin p) ℝ}
    {K : Matrix (Fin p) (Fin n) ℝ} (hstab : (A + B * K).IsSchurStable)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ m₀ > 0, ∀ m ≥ m₀, ∃ σ : Fin m → ℝ, IsADCLMISolution A B K m ε σ := by
  obtain ⟨C, _, γ, hγ, hbound⟩ := exists_mulVec_dotProduct_bound_of_isSchurStable hstab
  obtain ⟨N, hN⟩ := eventually_pow_sq_bound C hγ (sub_pos.mpr hε1)
  refine ⟨max N 1, lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1), fun m hm ↦ ?_⟩
  have hm_pos : 0 < m := lt_of_lt_of_le (lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1)) hm
  have hm_ge_N : N ≤ m := (le_max_left N 1).trans hm
  have hm_cast_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  let j₀ : Fin m := ⟨m - 1, Nat.sub_lt hm_pos Nat.zero_lt_one⟩
  have hj₀_eq : j₀.1 + 1 = m := Nat.sub_add_cancel hm_pos
  let σ : Fin m → ℝ := fun j ↦ if j.1 + 1 = m then (m : ℝ) else 0
  have hσ_nn : ∀ j, 0 ≤ σ j := fun j ↦ by
    dsimp only [σ]
    split_ifs <;> positivity
  have hsum_σ : ∑ j : Fin m, σ j = m := by
    rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [σ, show j.1 + 1 ≠ m from
        fun h ↦ hj (Fin.ext (by omega))])
      (fun h ↦ absurd (Finset.mem_univ j₀) h)]
    simp [σ, hj₀_eq]
  refine ⟨σ, hm_pos, hε0, hε1, hσ_nn, ?_, posSemidef_adcWeightBlockMatrix_of_nonneg hσ_nn, ?_⟩
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr (isSymm_adcLMI A B K m ε σ)) fun x₀ ↦ ?_
    rw [star_trivial, dotProduct_adcLMI_eq]
    have hsum_x : (∑ j : Fin m, σ j * ((((A + B * K) ^ (j.1 + 1)) *ᵥ x₀) ⬝ᵥ
          (((A + B * K) ^ (j.1 + 1)) *ᵥ x₀))) =
        (m : ℝ) * ((((A + B * K) ^ m) *ᵥ x₀) ⬝ᵥ (((A + B * K) ^ m) *ᵥ x₀)) := by
      rw [Finset.sum_eq_single j₀
        (fun j _ hj ↦ by simp [σ, show j.1 + 1 ≠ m from fun h ↦ hj (Fin.ext (by omega))])
        (fun h ↦ absurd (Finset.mem_univ j₀) h)]
      simp [σ, hj₀_eq]
    rw [hsum_x, mul_div_cancel_left₀ _ hm_cast_pos.ne']
    have hdec : (((A + B * K) ^ m) *ᵥ x₀) ⬝ᵥ (((A + B * K) ^ m) *ᵥ x₀) ≤
        (1 - ε) * (x₀ ⬝ᵥ x₀) :=
      (hbound m x₀).trans (mul_le_mul_of_nonneg_right (hN m hm_ge_N) (dotProduct_self_nonneg x₀))
    linarith
  · rw [hsum_σ, div_self hm_cast_pos.ne']

/-- Whenever `A + B * K` is Schur stable and `0 < ε < 1`, there exists `m₀ > 0` such that for all
`m ≥ m₀` there exists a strictly positive weight vector `σ` (`∀ j, 0 < σ j`) solving the ADC LMI
system. -/
theorem eventually_exists_pos_isADCLMISolution_of_isSchurStable {n p : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin p) ℝ}
    {K : Matrix (Fin p) (Fin n) ℝ} (hstab : (A + B * K).IsSchurStable)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ m₀ > 0, ∀ m ≥ m₀, ∃ σ : Fin m → ℝ, (∀ j, 0 < σ j) ∧ IsADCLMISolution A B K m ε σ := by
  obtain ⟨C, hC, γ, hγ, hbound⟩ := exists_mulVec_dotProduct_bound_of_isSchurStable hstab
  have hhalf_pos : 0 < (1 - ε) / 2 := half_pos (sub_pos.mpr hε1)
  obtain ⟨N, hN⟩ := eventually_pow_sq_bound C hγ hhalf_pos
  refine ⟨max N 1, lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1), fun m hm ↦ ?_⟩
  have hm_pos : 0 < m := lt_of_lt_of_le (lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1)) hm
  have hm_ge_N : N ≤ m := (le_max_left N 1).trans hm
  have hm_cast_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  let j₀ : Fin m := ⟨m - 1, Nat.sub_lt hm_pos Nat.zero_lt_one⟩
  have hj₀_eq : j₀.1 + 1 = m := Nat.sub_add_cancel hm_pos
  let δ : ℝ := (1 - ε) / (2 * C)
  have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hε1) (mul_pos two_pos hC)
  let σ : Fin m → ℝ := fun j ↦ if j.1 + 1 = m then (m : ℝ) else δ
  have hσ_pos : ∀ j, 0 < σ j := fun j ↦ by
    dsimp only [σ]
    split_ifs
    · exact hm_cast_pos
    · exact hδ_pos
  have hσ_nn : ∀ j, 0 ≤ σ j := fun j ↦ (hσ_pos j).le
  have hm_le_sum : (m : ℝ) ≤ ∑ j : Fin m, σ j := by
    have hle := Finset.single_le_sum (fun j _ ↦ hσ_nn j) (Finset.mem_univ j₀)
    simpa [σ, hj₀_eq] using hle
  refine ⟨σ, hσ_pos, hm_pos, hε0, hε1, hσ_nn, ?_,
    posSemidef_adcWeightBlockMatrix_of_nonneg hσ_nn, (one_le_div hm_cast_pos).mpr hm_le_sum⟩
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_adcLMI A B K m ε σ)) fun x₀ ↦ ?_
  rw [star_trivial, dotProduct_adcLMI_eq]
  let g : Fin m → ℝ := fun j ↦
    σ j * ((((A + B * K) ^ (j.1 + 1)) *ᵥ x₀) ⬝ᵥ (((A + B * K) ^ (j.1 + 1)) *ᵥ x₀))
  have hg_nn : ∀ j, 0 ≤ g j := fun j ↦ mul_nonneg (hσ_nn j) (dotProduct_self_nonneg _)
  have hg_j₀ : g j₀ ≤ (m : ℝ) * (((1 - ε) / 2) * (x₀ ⬝ᵥ x₀)) := by
    dsimp only [g, σ]
    simp only [hj₀_eq, ↓reduceIte]
    refine mul_le_mul_of_nonneg_left ?_ hm_cast_pos.le
    exact (hbound m x₀).trans
      (mul_le_mul_of_nonneg_right (hN m hm_ge_N) (dotProduct_self_nonneg x₀))
  have hγ2_le : γ ^ 2 ≤ 1 := by nlinarith [hγ.1, hγ.2]
  have hg_other : ∀ j ∈ Finset.univ.erase j₀, g j ≤ ((1 - ε) / 2) * (x₀ ⬝ᵥ x₀) := by
    intro j hj
    have hj_ne : j.1 + 1 ≠ m := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext (by omega))
    dsimp only [g, σ]
    simp only [hj_ne, ↓reduceIte]
    have hpow_le : (γ ^ 2) ^ (j.1 + 1) ≤ 1 := pow_le_one₀ (sq_nonneg γ) hγ2_le
    have hxk : (((A + B * K) ^ (j.1 + 1)) *ᵥ x₀) ⬝ᵥ (((A + B * K) ^ (j.1 + 1)) *ᵥ x₀) ≤
        C * (x₀ ⬝ᵥ x₀) := by
      calc (((A + B * K) ^ (j.1 + 1)) *ᵥ x₀) ⬝ᵥ
              (((A + B * K) ^ (j.1 + 1)) *ᵥ x₀)
          ≤ C * (γ ^ 2) ^ (j.1 + 1) * (x₀ ⬝ᵥ x₀) := hbound (j.1 + 1) x₀
        _ ≤ C * 1 * (x₀ ⬝ᵥ x₀) := by
            gcongr; exact dotProduct_self_nonneg x₀
        _ = C * (x₀ ⬝ᵥ x₀) := by ring
    calc δ * ((((A + B * K) ^ (j.1 + 1)) *ᵥ x₀) ⬝ᵥ (((A + B * K) ^ (j.1 + 1)) *ᵥ x₀))
        ≤ δ * (C * (x₀ ⬝ᵥ x₀)) := mul_le_mul_of_nonneg_left hxk hδ_pos.le
      _ = ((1 - ε) / 2) * (x₀ ⬝ᵥ x₀) := by dsimp only [δ]; field_simp [hC.ne']
  have hsum_erase : ∑ j ∈ Finset.univ.erase j₀, g j ≤ (m : ℝ) * (((1 - ε) / 2) * (x₀ ⬝ᵥ x₀)) := by
    calc ∑ j ∈ Finset.univ.erase j₀, g j
        ≤ ∑ _j ∈ Finset.univ.erase j₀, ((1 - ε) / 2) * (x₀ ⬝ᵥ x₀) := Finset.sum_le_sum hg_other
      _ ≤ ∑ _j : Fin m, ((1 - ε) / 2) * (x₀ ⬝ᵥ x₀) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            fun _ _ _ ↦ mul_nonneg hhalf_pos.le (dotProduct_self_nonneg x₀)
      _ = (m : ℝ) * (((1 - ε) / 2) * (x₀ ⬝ᵥ x₀)) := by simp [nsmul_eq_mul]
  have hsum_total : ∑ j : Fin m, g j ≤ (m : ℝ) * ((1 - ε) * (x₀ ⬝ᵥ x₀)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
    linarith
  have hdiv : (∑ j : Fin m, g j) / m ≤ (1 - ε) * (x₀ ⬝ᵥ x₀) :=
    (div_le_iff₀ hm_cast_pos).mpr (by simpa [mul_comm] using hsum_total)
  change 0 ≤ (1 - ε) * (x₀ ⬝ᵥ x₀) - (∑ j : Fin m, g j) / m
  linarith

/-- If every complex eigenvalue of `(A + B * K).map Complex.ofRealHom` has modulus strictly less
than `1` and `0 < ε < 1`, then there exist `m > 0` and nonnegative weights `σ : Fin m → ℝ` solving
the ADC LMI system. -/
theorem exists_isADCLMISolution_of_eigenvalues_lt_one {n p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (K : Matrix (Fin p) (Fin n) ℝ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hspec : ∀ μ ∈ spectrum ℂ ((A + B * K).map Complex.ofRealHom), ‖μ‖ < 1) :
    ∃ m > 0, ∃ σ : Fin m → ℝ, (∀ j, 0 ≤ σ j) ∧ IsADCLMISolution A B K m ε σ := by
  have hstab : (A + B * K).IsSchurStable :=
    Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one.mpr hspec
  obtain ⟨m₀, hm₀, hex⟩ := eventually_exists_isADCLMISolution_of_isSchurStable hstab hε0 hε1
  obtain ⟨σ, hsol⟩ := hex m₀ le_rfl
  exact ⟨m₀, hm₀, σ, hsol.2.2.2.1, hsol⟩

/-- Corollary: if every complex eigenvalue of `(A + B * K).map Complex.ofRealHom` has modulus
strictly less than `1`, then `quadLyapunov` is a `q = 0` generalized DCLF for
`linearDynamics A B` for some `m > 0` and `σ : Fin m → ℝ`. -/
theorem exists_isGeneralizedDCLFZero_of_eigenvalues_lt_one {n p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (K : Matrix (Fin p) (Fin n) ℝ)
    (hspec : ∀ μ ∈ spectrum ℂ ((A + B * K).map Complex.ofRealHom), ‖μ‖ < 1) :
    ∃ m > 0, ∃ σ : Fin m → ℝ,
      IsGeneralizedDCLFZero (linearDynamics A B) Set.univ Set.univ m σ quadLyapunov ∧
        HasGeneralizedDCLF (linearDynamics A B) Set.univ Set.univ m 0
          (fun z ↦ quadLyapunov z.1) := by
  obtain ⟨m, hm, σ, _, hsol⟩ := exists_isADCLMISolution_of_eigenvalues_lt_one A B K
    (ε := 1 / 2) (by norm_num) (by norm_num) hspec
  have hgdclf := isGeneralizedDCLFZero_of_isADCLMISolution hsol
  exact ⟨m, hm, σ, hgdclf, ⟨σ, isGeneralizedDCLF_zero_iff.mpr hgdclf⟩⟩

end MainTheorem

/-! ### Shared matrix verification helpers -/

section VerificationHelpers

private lemma matrix_mul_row_abs_sum_le {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} {a b : ℝ}
    (hb : 0 ≤ b) (hA : ∀ i : Fin n, ∑ j : Fin n, |A i j| ≤ a)
    (hB : ∀ i : Fin n, ∑ j : Fin n, |B i j| ≤ b) (i : Fin n) :
    ∑ k : Fin n, |(A * B) i k| ≤ a * b := by
  calc ∑ k : Fin n, |(A * B) i k|
      = ∑ k : Fin n, |∑ j : Fin n, A i j * B j k| := by simp [Matrix.mul_apply]
    _ ≤ ∑ k : Fin n, ∑ j : Fin n, |A i j| * |B j k| := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
          (Finset.sum_congr rfl fun j _ ↦ abs_mul _ _)
    _ = ∑ j : Fin n, |A i j| * ∑ k : Fin n, |B j k| := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ j : Fin n, |A i j| * b :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hB j) (abs_nonneg _)
    _ = (∑ j : Fin n, |A i j|) * b := (Finset.sum_mul _ _ _).symm
    _ ≤ a * b := mul_le_mul_of_nonneg_right (hA i) hb

/-- If a positive power `M ^ d` (`0 < d`) has every absolute row sum bounded by `r < 1`, then `M`
is Schur stable (`M.IsSchurStable`). -/
theorem isSchurStable_of_linftyOpNorm_pow_lt_one {n d : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hd : 0 < d) {r : ℝ} (hr : r < 1)
    (hrow : ∀ i : Fin n, ∑ j : Fin n, |(M ^ d) i j| ≤ r) :
    M.IsSchurStable := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Matrix.isSchurStable_of_isEmpty M
  have hr0 : 0 ≤ r := by
    have h0 := hrow ⟨0, hn⟩
    have hnn : 0 ≤ ∑ j : Fin n, |(M ^ d) ⟨0, hn⟩ j| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    exact hnn.trans h0
  have hpow_row : ∀ (q : ℕ) (i : Fin n), ∑ j : Fin n, |((M ^ d) ^ q) i j| ≤ r ^ q := by
    intro q
    induction q with
    | zero =>
      intro i
      simp [Matrix.one_apply, apply_ite abs]
    | succ q ih =>
      intro i
      rw [pow_succ]
      exact matrix_mul_row_abs_sum_le hr0 ih hrow i
  let Rmax : ℝ := ∑ a ∈ Finset.range d, ∑ i : Fin n, ∑ j : Fin n, |(M ^ a) i j|
  have hRmax_nn : 0 ≤ Rmax :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hrem_le : ∀ {rem : ℕ}, rem < d → ∀ i : Fin n, ∑ j : Fin n, |(M ^ rem) i j| ≤ Rmax := by
    intro rem hrem i
    have hi_le : ∑ j : Fin n, |(M ^ rem) i j| ≤
        ∑ a : Fin n, ∑ j : Fin n, |(M ^ rem) a j| :=
      Finset.single_le_sum (f := fun a : Fin n ↦ ∑ j : Fin n, |(M ^ rem) a j|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
    have hrem_le_sum : ∑ a : Fin n, ∑ j : Fin n, |(M ^ rem) a j| ≤ Rmax :=
      Finset.single_le_sum (f := fun a : ℕ ↦ ∑ i : Fin n, ∑ j : Fin n, |(M ^ a) i j|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        (Finset.mem_range.mpr hrem)
    exact hi_le.trans hrem_le_sum
  have hdiv_top : Filter.Tendsto (fun k : ℕ ↦ k / d) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro Q
    exact ⟨d * Q, fun k hk ↦ (Nat.le_div_iff_mul_le hd).mpr (by simpa [mul_comm] using hk)⟩
  have hr_tend : Filter.Tendsto (fun k : ℕ ↦ r ^ (k / d) * Rmax) Filter.atTop (𝓝 0) := by
    have hpow_t := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr).comp hdiv_top
    simpa using hpow_t.mul_const Rmax
  rw [Matrix.isSchurStable_iff]
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  simp only [Real.norm_eq_abs]
  refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun k ↦ ?_) hr_tend
  have hk_eq : M ^ k = (M ^ d) ^ (k / d) * M ^ (k % d) := by
    conv_lhs => rw [← Nat.div_add_mod k d, pow_add, pow_mul]
  rw [hk_eq]
  have hentry : |(((M ^ d) ^ (k / d) * M ^ (k % d)) i j)| ≤
      ∑ c : Fin n, |(((M ^ d) ^ (k / d) * M ^ (k % d)) i c)| :=
    Finset.single_le_sum (f := fun c : Fin n ↦ |(((M ^ d) ^ (k / d) * M ^ (k % d)) i c)|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
  exact hentry.trans (matrix_mul_row_abs_sum_le hRmax_nn (hpow_row (k / d))
    (hrem_le (Nat.mod_lt k hd)) i)

/-- Sylvester minor sufficiency for positive semidefiniteness of a symmetric `2 × 2` real matrix:
if `M.IsSymm`, `0 < M 0 0`, and `0 ≤ M 0 0 * M 1 1 - M 0 1 ^ 2`, then `M.PosSemidef`. -/
theorem posSemidef_finTwo_of_minors {M : Matrix (Fin 2) (Fin 2) ℝ} (hSymm : M.IsSymm)
    (h00 : 0 < M 0 0) (hdet : 0 ≤ M 0 0 * M 1 1 - M 0 1 ^ 2) :
    M.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr hSymm)
    fun x ↦ ?_
  rw [star_trivial]
  have h10 : M 1 0 = M 0 1 := hSymm.apply 0 1
  have hquad : x ⬝ᵥ (M *ᵥ x) =
      M 0 0 * (x 0) ^ 2 + 2 * M 0 1 * (x 0) * (x 1) + M 1 1 * (x 1) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, h10]
    ring
  have hid : M 0 0 * (x ⬝ᵥ (M *ᵥ x)) =
      (M 0 0 * x 0 + M 0 1 * x 1) ^ 2 + (M 0 0 * M 1 1 - M 0 1 ^ 2) * (x 1) ^ 2 := by
    rw [hquad]; ring
  have hprod : 0 ≤ (x ⬝ᵥ (M *ᵥ x)) * M 0 0 := by
    rw [mul_comm, hid]
    exact add_nonneg (sq_nonneg _) (mul_nonneg hdet (sq_nonneg _))
  exact nonneg_of_mul_nonneg_left hprod h00

/-- Sylvester minor sufficiency for positive semidefiniteness of a symmetric `3 × 3` real matrix:
if `M.IsSymm`, the leading `1 × 1` and `2 × 2` principal minors are strictly positive, and the
`3 × 3` determinant is nonnegative, then `M.PosSemidef`. -/
theorem posSemidef_finThree_of_minors {M : Matrix (Fin 3) (Fin 3) ℝ} (hSymm : M.IsSymm)
    (h00 : 0 < M 0 0) (h01 : 0 < M 0 0 * M 1 1 - M 0 1 ^ 2)
    (hdet : 0 ≤ M 0 0 * M 1 1 * M 2 2 + 2 * M 0 1 * M 1 2 * M 0 2 -
      M 0 0 * M 1 2 ^ 2 - M 1 1 * M 0 2 ^ 2 - M 2 2 * M 0 1 ^ 2) :
    M.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr hSymm)
    fun x ↦ ?_
  rw [star_trivial]
  have h10 : M 1 0 = M 0 1 := hSymm.apply 0 1
  have h20 : M 2 0 = M 0 2 := hSymm.apply 0 2
  have h21 : M 2 1 = M 1 2 := hSymm.apply 1 2
  have hquad : x ⬝ᵥ (M *ᵥ x) =
      M 0 0 * (x 0) ^ 2 + M 1 1 * (x 1) ^ 2 + M 2 2 * (x 2) ^ 2 +
        2 * M 0 1 * (x 0) * (x 1) + 2 * M 0 2 * (x 0) * (x 2) +
        2 * M 1 2 * (x 1) * (x 2) := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, h10, h20, h21]
    ring
  let d₂ : ℝ := M 0 0 * M 1 1 - M 0 1 ^ 2
  let d₃ : ℝ := M 0 0 * M 1 1 * M 2 2 + 2 * M 0 1 * M 1 2 * M 0 2 -
    M 0 0 * M 1 2 ^ 2 - M 1 1 * M 0 2 ^ 2 - M 2 2 * M 0 1 ^ 2
  have hid : M 0 0 * d₂ * (x ⬝ᵥ (M *ᵥ x)) =
      d₂ * (M 0 0 * x 0 + M 0 1 * x 1 + M 0 2 * x 2) ^ 2 +
        (d₂ * x 1 + (M 0 0 * M 1 2 - M 0 1 * M 0 2) * x 2) ^ 2 +
        M 0 0 * d₃ * (x 2) ^ 2 := by
    rw [hquad]; dsimp only [d₂, d₃]; ring
  have hprod : 0 ≤ (x ⬝ᵥ (M *ᵥ x)) * (M 0 0 * d₂) := by
    rw [mul_comm, hid]
    exact add_nonneg
      (add_nonneg (mul_nonneg h01.le (sq_nonneg _)) (sq_nonneg _))
      (mul_nonneg (mul_nonneg h00.le hdet) (sq_nonneg _))
  exact nonneg_of_mul_nonneg_left hprod (mul_pos h00 h01)

end VerificationHelpers

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete 2D witness demonstrating that horizon `m = 1` can be infeasible while `m = 2` is
feasible: for `A = [[0, 2], [1/4, 0]]`, `B = 0`, `K = 0`, and `ε = 1/2`, no `σ : Fin 1 → ℝ`
satisfies `IsADCLMISolution A B K 1 (1 / 2) σ`, whereas `σ = ![0, 2]` satisfies
`IsADCLMISolution A B K 2 (1 / 2) σ`. -/
theorem exists_isADCLMISolution_two_not_one :
    let A : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 2 else if i = 1 ∧ j = 0 then (1 / 4 : ℝ) else 0
    let B : Matrix (Fin 2) (Fin 1) ℝ := 0
    let K : Matrix (Fin 1) (Fin 2) ℝ := 0
    (¬ ∃ σ : Fin 1 → ℝ, IsADCLMISolution A B K 1 (1 / 2) σ) ∧
      (∃ σ : Fin 2 → ℝ, IsADCLMISolution A B K 2 (1 / 2) σ) := by
  intro A B K
  have hABK : A + B * K = A := by simp [B]
  constructor
  · rintro ⟨σ, hsol⟩
    have hσ0 : 1 ≤ σ 0 := by simpa using hsol.2.2.2.2.2.2
    let x₀ : Fin 2 → ℝ := ![0, 1]
    have hnonneg := hsol.2.2.2.2.1.dotProduct_mulVec_nonneg x₀
    rw [star_trivial, dotProduct_adcLMI_eq] at hnonneg
    have hAx₀ : ((A + B * K) ^ 1) *ᵥ x₀ = ![2, 0] := by
      rw [hABK, pow_one]
      ext i
      fin_cases i <;> simp [A, x₀, Matrix.mulVec, dotProduct]
    have hdot_x₀ : x₀ ⬝ᵥ x₀ = 1 := by norm_num [x₀, dotProduct, Fin.sum_univ_two]
    have hdot_Ax₀ : (((A + B * K) ^ 1) *ᵥ x₀) ⬝ᵥ (((A + B * K) ^ 1) *ᵥ x₀) = 4 := by
      rw [hAx₀]
      norm_num [dotProduct, Fin.sum_univ_two]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      Fin.coe_ofNat_eq_mod, Nat.zero_mod, zero_add, Nat.cast_one, div_one, hdot_x₀,
      hdot_Ax₀] at hnonneg
    linarith
  · refine ⟨![0, 2], by omega, by norm_num, by norm_num,
      fun j ↦ by fin_cases j <;> norm_num, ?_,
      posSemidef_adcWeightBlockMatrix_of_nonneg fun j ↦ by fin_cases j <;> norm_num,
      by norm_num [Fin.sum_univ_two]⟩
    have hA2 : (A + B * K) ^ 2 = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [hABK, pow_two]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply] <;> norm_num
    let L : Matrix (Fin 2) (Fin 2) ℝ :=
      -((stackedClosedLoopPow A B K 2)ᵀ * adcWeightBlockMatrix 2 2 ![0, 2] *
        stackedClosedLoopPow A B K 2) + 1 - (1 / 2 : ℝ) • 1
    have hLeq : L = (1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      dsimp only [L]
      rw [transpose_stackedClosedLoopPow_mul_adcWeightBlockMatrix_mul, Fin.sum_univ_two]
      simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, zero_add, Matrix.cons_val_zero, Nat.cast_ofNat,
        zero_div, zero_smul, Nat.one_mod, Nat.reduceAdd, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, hA2]
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> norm_num
    rw [show -((stackedClosedLoopPow A B K 2)ᵀ * adcWeightBlockMatrix 2 2 ![0, 2] *
        stackedClosedLoopPow A B K 2) + 1 - (1 / 2 : ℝ) • 1 = L from rfl, hLeq]
    exact posSemidef_finTwo_of_minors (Matrix.isSymm_one.smul (1 / 4 : ℝ))
      (by norm_num) (by norm_num)

end Witnesses

end Papers.arxiv_2404_07870
