module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brittany A. Erickson, "Approximating
   Analytic Spectra of Hyperbolic Systems with Summation-by-Parts Finite Difference Operators",
   arXiv:2412.05399, https://arxiv.org/abs/2412.05399. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SummationByParts.Operator
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef

import PaperLib.LinearAlgebra.Matrix.Kronecker
import TauCeti.LinearAlgebra.Matrix.PosDef.Kronecker

/-!
# SBP-SAT Semi-Discretization Carriers, Operators, and Weighted Hilbert Norm

Formalizes the two-component spatial summation-by-parts simultaneous-approximation-term (SBP-SAT)
operators, Kronecker constant-coefficient reductions, and weighted $\mathbf{H}$-norm operator bounds
from Section 5 (`\label{sec:discrete}`) of Brittany A. Erickson, `arXiv:2412.05399v3`.

## Main declarations

- `Papers.«arxiv-2412.05399»`:
  - `vecLeft`, `vecRight`, `twoCompHInner`, `sbpEnergy`, `twoCompHNorm`, `twoCompWeightMatrix`,
    `posDef_twoCompWeightMatrix`, `twoCompHInner_eq_dotProduct`, `twoCompDiffMatrix`,
    `waveSpeedBlockDiag`, `waveSpeedDerivBlock`, `skewWaveOp`, `couplingBlock`,
    `satPenaltyMatrix`, `satPenaltyMatrix_mulVec_entry`, `semiDiscreteOp`, `skewWaveOp_const`,
    `couplingBlock_const`.
  - `weightedEuclidEquiv`, `sbpMatrixHConj`, `sbpMatrixHNorm`, `abs_twoCompHInner_le`,
    `twoCompHNorm_mulVec_le_sbpMatrixHNorm`, `abs_twoCompHInner_mulVec_le`.

## Source correspondence

- `main.tex` (`arXiv:2412.05399v3`, Section 5 `\label{sec:discrete}`):
  - Discrete inner product and norm: `vecLeft`, `vecRight`, `twoCompHInner` (using the transpose
    on $\mathbf{u}_2$), `sbpEnergy`, `twoCompHNorm`.
  - Semi-discrete operators (`\eqref{eqn: discrete1}`, `\eqref{eqn: discrete2}`):
    `twoCompWeightMatrix`, `twoCompDiffMatrix`, `waveSpeedBlockDiag`, `waveSpeedDerivBlock`,
    `skewWaveOp`, `couplingBlock`, `satPenaltyMatrix`, `semiDiscreteOp`, `skewWaveOp_const`,
    `couplingBlock_const` (using the $(N + 1) \times (N + 1)$ identity matrix $\mathbf{I}$).
-/

public section

namespace Papers.arxiv_2412_05399

open scoped InnerProductSpace Kronecker Matrix Real
open NumericalAnalysis.SummationByParts

/-! ### 1. Two-Component Discrete SBP Carriers and Operators -/

section TwoComponentCarriers

/-- First characteristic component $\mathbf{w}_1 \in \mathbb{R}^{N+1}$ extracted from a stacked
two-component grid vector $\mathbf{W} = [\mathbf{w}_1^T\;\mathbf{w}_2^T]^T$. -/
def vecLeft {N : ℕ} (W : Fin 2 × Fin (N + 1) → ℝ) (i : Fin (N + 1)) : ℝ := W (0, i)

/-- Second characteristic component $\mathbf{w}_2 \in \mathbb{R}^{N+1}$ extracted from a stacked
two-component grid vector $\mathbf{W} = [\mathbf{w}_1^T\;\mathbf{w}_2^T]^T$. -/
def vecRight {N : ℕ} (W : Fin 2 × Fin (N + 1) → ℝ) (i : Fin (N + 1)) : ℝ := W (1, i)

theorem vecLeft_def {N : ℕ} (W : Fin 2 × Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    vecLeft W i = W (0, i) := by rfl
theorem vecRight_def {N : ℕ} (W : Fin 2 × Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    vecRight W i = W (1, i) := by rfl
@[simp, grind =] theorem vecLeft_apply {N : ℕ} (W : Fin 2 × Fin (N + 1) → ℝ)
    (i : Fin (N + 1)) : vecLeft W i = W (0, i) := by rfl
@[simp, grind =] theorem vecRight_apply {N : ℕ} (W : Fin 2 × Fin (N + 1) → ℝ)
    (i : Fin (N + 1)) : vecRight W i = W (1, i) := by rfl
@[simp, grind =] theorem vecLeft_add {N : ℕ} (U W : Fin 2 × Fin (N + 1) → ℝ) :
    vecLeft (U + W) = vecLeft U + vecLeft W := by rfl
@[simp, grind =] theorem vecRight_add {N : ℕ} (U W : Fin 2 × Fin (N + 1) → ℝ) :
    vecRight (U + W) = vecRight U + vecRight W := by rfl
@[simp, grind =] theorem vecLeft_sub {N : ℕ} (U W : Fin 2 × Fin (N + 1) → ℝ) :
    vecLeft (U - W) = vecLeft U - vecLeft W := by rfl
@[simp, grind =] theorem vecRight_sub {N : ℕ} (U W : Fin 2 × Fin (N + 1) → ℝ) :
    vecRight (U - W) = vecRight U - vecRight W := by rfl
@[simp, grind =] theorem vecLeft_neg {N : ℕ} (W : Fin 2 × Fin (N + 1) → ℝ) :
    vecLeft (-W) = -vecLeft W := by rfl
@[simp, grind =] theorem vecRight_neg {N : ℕ} (W : Fin 2 × Fin (N + 1) → ℝ) :
    vecRight (-W) = -vecRight W := by rfl
@[simp, grind =] theorem vecLeft_smul {N : ℕ} (c : ℝ) (W : Fin 2 × Fin (N + 1) → ℝ) :
    vecLeft (c • W) = c • vecLeft W := by rfl
@[simp, grind =] theorem vecRight_smul {N : ℕ} (c : ℝ) (W : Fin 2 × Fin (N + 1) → ℝ) :
    vecRight (c • W) = c • vecRight W := by rfl
@[simp, grind =] theorem vecLeft_zero {N : ℕ} :
    vecLeft (0 : Fin 2 × Fin (N + 1) → ℝ) = 0 := by rfl
@[simp, grind =] theorem vecRight_zero {N : ℕ} :
    vecRight (0 : Fin 2 × Fin (N + 1) → ℝ) = 0 := by rfl

/-- Two-component discrete $\mathbf{H}$-weighted inner product
$(\mathbf{U}, \mathbf{W})_{\mathbf{H}} = \langle \mathbf{u}_1, \mathbf{w}_1 \rangle_p +
\langle \mathbf{u}_2, \mathbf{w}_2 \rangle_p$. -/
def twoCompHInner {N : ℕ} (p : Fin (N + 1) → ℝ) (U W : Fin 2 × Fin (N + 1) → ℝ) : ℝ :=
  weightedInner p (vecLeft U) (vecLeft W) + weightedInner p (vecRight U) (vecRight W)

theorem twoCompHInner_def {N : ℕ} (p : Fin (N + 1) → ℝ) (U W : Fin 2 × Fin (N + 1) → ℝ) :
    twoCompHInner p U W =
      weightedInner p (vecLeft U) (vecLeft W) + weightedInner p (vecRight U) (vecRight W) := by rfl

/-- Symmetry of `twoCompHInner`. -/
theorem twoCompHInner_symm {N : ℕ} (p : Fin (N + 1) → ℝ) (U W : Fin 2 × Fin (N + 1) → ℝ) :
    twoCompHInner p U W = twoCompHInner p W U := by
  rw [twoCompHInner_def, twoCompHInner_def, weightedInner_symm p (vecLeft U),
    weightedInner_symm p (vecRight U)]

@[simp, grind =] theorem twoCompHInner_zero_left {N : ℕ} (p : Fin (N + 1) → ℝ)
    (W : Fin 2 × Fin (N + 1) → ℝ) : twoCompHInner p 0 W = 0 := by simp [twoCompHInner_def]
@[simp, grind =] theorem twoCompHInner_zero_right {N : ℕ} (p : Fin (N + 1) → ℝ)
    (U : Fin 2 × Fin (N + 1) → ℝ) : twoCompHInner p U 0 = 0 := by simp [twoCompHInner_def]

/-- Left additivity of `twoCompHInner`. -/
theorem twoCompHInner_add_left {N : ℕ} (p : Fin (N + 1) → ℝ)
    (U₁ U₂ W : Fin 2 × Fin (N + 1) → ℝ) :
    twoCompHInner p (U₁ + U₂) W = twoCompHInner p U₁ W + twoCompHInner p U₂ W := by
  simp only [twoCompHInner_def, weightedInner_def, vecLeft_add, vecRight_add, Pi.add_apply,
    add_mul, mul_add, Finset.sum_add_distrib]
  ring
/-- Right additivity of `twoCompHInner`. -/
theorem twoCompHInner_add_right {N : ℕ} (p : Fin (N + 1) → ℝ)
    (U W₁ W₂ : Fin 2 × Fin (N + 1) → ℝ) :
    twoCompHInner p U (W₁ + W₂) = twoCompHInner p U W₁ + twoCompHInner p U W₂ := by
  rw [twoCompHInner_symm, twoCompHInner_add_left, twoCompHInner_symm p W₁ U,
    twoCompHInner_symm p W₂ U]
/-- Left negation of `twoCompHInner`. -/
theorem twoCompHInner_neg_left {N : ℕ} (p : Fin (N + 1) → ℝ) (U W : Fin 2 × Fin (N + 1) → ℝ) :
    twoCompHInner p (-U) W = -twoCompHInner p U W := by
  simp only [twoCompHInner_def, weightedInner_def, vecLeft_neg, vecRight_neg, Pi.neg_apply,
    neg_mul, mul_neg, Finset.sum_neg_distrib]
  ring
/-- Right negation of `twoCompHInner`. -/
theorem twoCompHInner_neg_right {N : ℕ} (p : Fin (N + 1) → ℝ) (U W : Fin 2 × Fin (N + 1) → ℝ) :
    twoCompHInner p U (-W) = -twoCompHInner p U W := by
  rw [twoCompHInner_symm, twoCompHInner_neg_left, twoCompHInner_symm]
/-- Left scalar multiplication of `twoCompHInner`. -/
theorem twoCompHInner_smul_left {N : ℕ} (p : Fin (N + 1) → ℝ) (c : ℝ)
    (U W : Fin 2 × Fin (N + 1) → ℝ) :
    twoCompHInner p (c • U) W = c * twoCompHInner p U W := by
  simp only [twoCompHInner_def, weightedInner_def, vecLeft_smul, vecRight_smul, Pi.smul_apply,
    smul_eq_mul]
  have h1 (u v : Fin (N + 1) → ℝ) :
      ∑ i : Fin (N + 1), p i * (c * u i * v i) = c * ∑ i : Fin (N + 1), p i * (u i * v i) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h1, h1]; ring
/-- Right scalar multiplication of `twoCompHInner`. -/
theorem twoCompHInner_smul_right {N : ℕ} (p : Fin (N + 1) → ℝ) (c : ℝ)
    (U W : Fin 2 × Fin (N + 1) → ℝ) :
    twoCompHInner p U (c • W) = c * twoCompHInner p U W := by
  rw [twoCompHInner_symm, twoCompHInner_smul_left, twoCompHInner_symm]

/-- Squared discrete energy $\mathbf{E}_h = \|\mathbf{W}\|_{\mathbf{H}}^2 =
(\mathbf{W}, \mathbf{W})_{\mathbf{H}}$. -/
def sbpEnergy {N : ℕ} (p : Fin (N + 1) → ℝ) (W : Fin 2 × Fin (N + 1) → ℝ) : ℝ :=
  twoCompHInner p W W

theorem sbpEnergy_def {N : ℕ} (p : Fin (N + 1) → ℝ) (W : Fin 2 × Fin (N + 1) → ℝ) :
    sbpEnergy p W = twoCompHInner p W W := by rfl
/-- Non-negativity of `sbpEnergy` for non-negative quadrature weights. -/
theorem sbpEnergy_nonneg {N : ℕ} {p : Fin (N + 1) → ℝ} (hp : ∀ i, 0 ≤ p i)
    (W : Fin 2 × Fin (N + 1) → ℝ) : 0 ≤ sbpEnergy p W := by
  rw [sbpEnergy_def, twoCompHInner_def]
  exact add_nonneg (weightedNormSq_nonneg hp _) (weightedNormSq_nonneg hp _)
/-- Positive-definiteness of `sbpEnergy` when all quadrature weights are strictly positive. -/
theorem sbpEnergy_eq_zero_iff {N : ℕ} {p : Fin (N + 1) → ℝ} (hp : ∀ i, 0 < p i)
    (W : Fin 2 × Fin (N + 1) → ℝ) : sbpEnergy p W = 0 ↔ W = 0 := by
  rw [sbpEnergy_def, twoCompHInner_def, ← weightedNormSq_def, ← weightedNormSq_def,
    add_eq_zero_iff_of_nonneg (weightedNormSq_nonneg (fun i ↦ (hp i).le) _)
      (weightedNormSq_nonneg (fun i ↦ (hp i).le) _),
    weightedNormSq_eq_zero_iff hp, weightedNormSq_eq_zero_iff hp]
  constructor
  · rintro ⟨hL, hR⟩; ext ⟨a, i⟩
    fin_cases a
    · exact congr_fun hL i
    · exact congr_fun hR i
  · rintro rfl; exact ⟨rfl, rfl⟩
/-- Negating the state vector leaves `sbpEnergy` invariant. -/
theorem sbpEnergy_neg {N : ℕ} (p : Fin (N + 1) → ℝ) (W : Fin 2 × Fin (N + 1) → ℝ) :
    sbpEnergy p (-W) = sbpEnergy p W := by
  rw [sbpEnergy_def, twoCompHInner_neg_left, twoCompHInner_neg_right, neg_neg, sbpEnergy_def]

/-- Discrete $\mathbf{H}$-norm $\|\mathbf{W}\|_{\mathbf{H}} =
\sqrt{(\mathbf{W}, \mathbf{W})_{\mathbf{H}}}$. -/
noncomputable def twoCompHNorm {N : ℕ} (p : Fin (N + 1) → ℝ) (W : Fin 2 × Fin (N + 1) → ℝ) : ℝ :=
  Real.sqrt (sbpEnergy p W)

theorem twoCompHNorm_def {N : ℕ} (p : Fin (N + 1) → ℝ) (W : Fin 2 × Fin (N + 1) → ℝ) :
    twoCompHNorm p W = Real.sqrt (sbpEnergy p W) := by rfl
/-- Non-negativity of `twoCompHNorm`. -/
theorem twoCompHNorm_nonneg {N : ℕ} (p : Fin (N + 1) → ℝ) (W : Fin 2 × Fin (N + 1) → ℝ) :
    0 ≤ twoCompHNorm p W := Real.sqrt_nonneg _
/-- Squaring `twoCompHNorm` recovers `sbpEnergy` for non-negative weights. -/
theorem twoCompHNorm_sq {N : ℕ} {p : Fin (N + 1) → ℝ} (hp : ∀ i, 0 ≤ p i)
    (W : Fin 2 × Fin (N + 1) → ℝ) : twoCompHNorm p W ^ 2 = sbpEnergy p W :=
  Real.sq_sqrt (sbpEnergy_nonneg hp W)
/-- Symmetry of `twoCompHNorm` under negation. -/
theorem twoCompHNorm_neg {N : ℕ} (p : Fin (N + 1) → ℝ) (W : Fin 2 × Fin (N + 1) → ℝ) :
    twoCompHNorm p (-W) = twoCompHNorm p W := by
  rw [twoCompHNorm_def, twoCompHNorm_def, sbpEnergy_neg]
/-- Positive-definiteness of `twoCompHNorm` when all quadrature weights are strictly positive. -/
theorem twoCompHNorm_eq_zero_iff {N : ℕ} {p : Fin (N + 1) → ℝ} (hp : ∀ i, 0 < p i)
    (W : Fin 2 × Fin (N + 1) → ℝ) : twoCompHNorm p W = 0 ↔ W = 0 := by
  rw [twoCompHNorm_def, Real.sqrt_eq_zero (sbpEnergy_nonneg (fun i ↦ (hp i).le) W),
    sbpEnergy_eq_zero_iff hp]

/-- Two-component block weight matrix $\mathbf{H}_2 = \mathbf{I}_2 \otimes \mathbf{H}$. -/
def twoCompWeightMatrix {N : ℕ} (p : Fin (N + 1) → ℝ) :
    Matrix (Fin 2 × Fin (N + 1)) (Fin 2 × Fin (N + 1)) ℝ :=
  (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ Matrix.diagonal p

theorem twoCompWeightMatrix_def {N : ℕ} (p : Fin (N + 1) → ℝ) :
    twoCompWeightMatrix p = (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ Matrix.diagonal p := by rfl

/-- Positive definiteness of $\mathbf{H}_2 = \mathbf{I}_2 \otimes \mathrm{diag}(p)$ when
$p_i > 0$ for all $i$. -/
theorem posDef_twoCompWeightMatrix {N : ℕ} {p : Fin (N + 1) → ℝ} (hp : ∀ i, 0 < p i) :
    (twoCompWeightMatrix p).PosDef := by
  rw [twoCompWeightMatrix_def]
  exact Matrix.PosDef.one_kronecker (Matrix.posDef_diagonal_iff.mpr hp)

private lemma vec_twoCompWeightMatrix_mulVec {N : ℕ} (p : Fin (N + 1) → ℝ)
    (W : Fin 2 × Fin (N + 1) → ℝ) (a : Fin 2) (i : Fin (N + 1)) :
    (twoCompWeightMatrix p *ᵥ W) (a, i) = p i * W (a, i) := by
  rw [twoCompWeightMatrix_def]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
    Matrix.kronecker_apply, Matrix.one_apply, Matrix.diagonal_apply]
  fin_cases a <;> simp

/-- Matrix-vector quadratic representation
$(\mathbf{U}, \mathbf{W})_{\mathbf{H}} = \mathbf{U}^T (\mathbf{H}_2 \mathbf{W})$. -/
theorem twoCompHInner_eq_dotProduct {N : ℕ} (p : Fin (N + 1) → ℝ)
    (U W : Fin 2 × Fin (N + 1) → ℝ) :
    twoCompHInner p U W = U ⬝ᵥ (twoCompWeightMatrix p *ᵥ W) := by
  rw [twoCompHInner_def, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
    weightedInner_def, weightedInner_def]
  simp only [vec_twoCompWeightMatrix_mulVec, vecLeft_apply, vecRight_apply]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    (Finset.sum_congr rfl fun i _ ↦ ?_) <;> ring

/-- Two-component block differentiation matrix $\mathbf{D}_2 = \mathbf{I}_2 \otimes \mathbf{D}$. -/
def twoCompDiffMatrix {N : ℕ} (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    Matrix (Fin 2 × Fin (N + 1)) (Fin 2 × Fin (N + 1)) ℝ :=
  (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ D

theorem twoCompDiffMatrix_def {N : ℕ} (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    twoCompDiffMatrix D = (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ D := by rfl
/-- Left component of $\mathbf{D}_2 \mathbf{W}$ equals $\mathbf{D} \mathbf{w}_1$. -/
theorem vecLeft_twoCompDiffMatrix_mulVec {N : ℕ}
    (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (W : Fin 2 × Fin (N + 1) → ℝ) :
    vecLeft (twoCompDiffMatrix D *ᵥ W) = D *ᵥ vecLeft W := by
  ext i; simp [twoCompDiffMatrix_def, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Matrix.one_apply]
/-- Right component of $\mathbf{D}_2 \mathbf{W}$ equals $\mathbf{D} \mathbf{w}_2$. -/
theorem vecRight_twoCompDiffMatrix_mulVec {N : ℕ}
    (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (W : Fin 2 × Fin (N + 1) → ℝ) :
    vecRight (twoCompDiffMatrix D *ᵥ W) = D *ᵥ vecRight W := by
  ext i; simp [twoCompDiffMatrix_def, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Matrix.one_apply]
/-- Block diagonal wave-speed matrix $\mathbf{\Lambda} = \mathrm{diag}(-\bar{\mathbf{c}},
\bar{\mathbf{c}})$. -/
def waveSpeedBlockDiag {N : ℕ} (cBar : Fin (N + 1) → ℝ) :
    Matrix (Fin 2 × Fin (N + 1)) (Fin 2 × Fin (N + 1)) ℝ :=
  Matrix.diagonal fun k ↦ if k.1 = 0 then -cBar k.2 else cBar k.2
theorem waveSpeedBlockDiag_def {N : ℕ} (cBar : Fin (N + 1) → ℝ) :
    waveSpeedBlockDiag cBar =
      Matrix.diagonal fun k ↦ if k.1 = 0 then -cBar k.2 else cBar k.2 := by rfl
/-- Left component of $\mathbf{\Lambda} \mathbf{W}$ equals $-\bar{\mathbf{c}} \odot \mathbf{w}_1$.
-/
theorem vecLeft_waveSpeedBlockDiag_mulVec {N : ℕ} (cBar : Fin (N + 1) → ℝ)
    (W : Fin 2 × Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    vecLeft (waveSpeedBlockDiag cBar *ᵥ W) i = -(cBar i * vecLeft W i) := by
  simp [waveSpeedBlockDiag_def, Matrix.mulVec_diagonal]
/-- Right component of $\mathbf{\Lambda} \mathbf{W}$ equals $\bar{\mathbf{c}} \odot \mathbf{w}_2$.
-/
theorem vecRight_waveSpeedBlockDiag_mulVec {N : ℕ} (cBar : Fin (N + 1) → ℝ)
    (W : Fin 2 × Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    vecRight (waveSpeedBlockDiag cBar *ᵥ W) i = cBar i * vecRight W i := by
  simp [waveSpeedBlockDiag_def, Matrix.mulVec_diagonal]
/-- Block diagonal wave-speed derivative matrix
$\mathbf{M}_{\bar{c}} = \mathrm{diag}(-\mathbf{D}\bar{\mathbf{c}}, \mathbf{D}\bar{\mathbf{c}})$.
-/
def waveSpeedDerivBlock {N : ℕ} (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (cBar : Fin (N + 1) → ℝ) : Matrix (Fin 2 × Fin (N + 1)) (Fin 2 × Fin (N + 1)) ℝ :=
  Matrix.diagonal fun k ↦ if k.1 = 0 then -(D *ᵥ cBar) k.2 else (D *ᵥ cBar) k.2
theorem waveSpeedDerivBlock_def {N : ℕ} (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (cBar : Fin (N + 1) → ℝ) :
    waveSpeedDerivBlock D cBar =
      Matrix.diagonal fun k ↦ if k.1 = 0 then -(D *ᵥ cBar) k.2 else (D *ᵥ cBar) k.2 := by rfl
/-- Left component of $\mathbf{M}_{\bar{c}} \mathbf{W}$ equals
$-(\mathbf{D}\bar{\mathbf{c}}) \odot \mathbf{w}_1$. -/
theorem vecLeft_waveSpeedDerivBlock_mulVec {N : ℕ}
    (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (cBar : Fin (N + 1) → ℝ)
    (W : Fin 2 × Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    vecLeft (waveSpeedDerivBlock D cBar *ᵥ W) i = -((D *ᵥ cBar) i * vecLeft W i) := by
  simp [waveSpeedDerivBlock_def, Matrix.mulVec_diagonal]
/-- Right component of $\mathbf{M}_{\bar{c}} \mathbf{W}$ equals
$(\mathbf{D}\bar{\mathbf{c}}) \odot \mathbf{w}_2$. -/
theorem vecRight_waveSpeedDerivBlock_mulVec {N : ℕ}
    (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (cBar : Fin (N + 1) → ℝ)
    (W : Fin 2 × Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    vecRight (waveSpeedDerivBlock D cBar *ᵥ W) i = (D *ᵥ cBar) i * vecRight W i := by
  simp [waveSpeedDerivBlock_def, Matrix.mulVec_diagonal]
/-- Skew-symmetric split wave-speed advection operator
$\mathbf{\Lambda}_D = \tfrac{1}{2}(\mathbf{\Lambda}\mathbf{D}_2 + \mathbf{D}_2\mathbf{\Lambda})
- \tfrac{1}{2}\mathbf{M}_{\bar{c}}$. -/
noncomputable def skewWaveOp {N : ℕ} (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (cBar : Fin (N + 1) → ℝ) : Matrix (Fin 2 × Fin (N + 1)) (Fin 2 × Fin (N + 1)) ℝ :=
  (1 / 2 : ℝ) •
    (waveSpeedBlockDiag cBar * twoCompDiffMatrix D +
      twoCompDiffMatrix D * waveSpeedBlockDiag cBar) -
    (1 / 2 : ℝ) • waveSpeedDerivBlock D cBar
theorem skewWaveOp_def {N : ℕ} (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (cBar : Fin (N + 1) → ℝ) :
    skewWaveOp D cBar =
      (1 / 2 : ℝ) •
        (waveSpeedBlockDiag cBar * twoCompDiffMatrix D +
          twoCompDiffMatrix D * waveSpeedBlockDiag cBar) -
        (1 / 2 : ℝ) • waveSpeedDerivBlock D cBar := by rfl
/-- Left component of $\mathbf{\Lambda}_D \mathbf{W}$. -/
theorem vecLeft_skewWaveOp_mulVec {N : ℕ} (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (cBar : Fin (N + 1) → ℝ) (W : Fin 2 × Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    vecLeft (skewWaveOp D cBar *ᵥ W) i =
      (1 / 2 : ℝ) * (-(cBar i * (D *ᵥ vecLeft W) i) -
        (D *ᵥ (fun j ↦ cBar j * vecLeft W j)) i) -
        (1 / 2 : ℝ) * -((D *ᵥ cBar) i * vecLeft W i) := by
  rw [skewWaveOp_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    vecLeft_sub, vecLeft_smul, vecLeft_smul, vecLeft_add]
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  rw [vecLeft_waveSpeedBlockDiag_mulVec, vecLeft_twoCompDiffMatrix_mulVec,
    vecLeft_twoCompDiffMatrix_mulVec, vecLeft_waveSpeedDerivBlock_mulVec]
  have h1 : vecLeft (waveSpeedBlockDiag cBar *ᵥ W) = -(fun j ↦ cBar j * vecLeft W j) := by
    ext j; rw [Pi.neg_apply, vecLeft_waveSpeedBlockDiag_mulVec]
  rw [h1, Matrix.mulVec_neg, Pi.neg_apply]; ring
/-- Right component of $\mathbf{\Lambda}_D \mathbf{W}$. -/
theorem vecRight_skewWaveOp_mulVec {N : ℕ} (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (cBar : Fin (N + 1) → ℝ) (W : Fin 2 × Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    vecRight (skewWaveOp D cBar *ᵥ W) i =
      (1 / 2 : ℝ) * (cBar i * (D *ᵥ vecRight W) i +
        (D *ᵥ (fun j ↦ cBar j * vecRight W j)) i) -
        (1 / 2 : ℝ) * ((D *ᵥ cBar) i * vecRight W i) := by
  rw [skewWaveOp_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    vecRight_sub, vecRight_smul, vecRight_smul, vecRight_add]
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  rw [vecRight_waveSpeedBlockDiag_mulVec, vecRight_twoCompDiffMatrix_mulVec,
    vecRight_twoCompDiffMatrix_mulVec, vecRight_waveSpeedDerivBlock_mulVec]
  have h1 : vecRight (waveSpeedBlockDiag cBar *ᵥ W) = fun j ↦ cBar j * vecRight W j := by
    ext j; exact vecRight_waveSpeedBlockDiag_mulVec cBar W j
  rw [h1]
/-- Coupling block matrix $\tilde{\mathbf{B}} = \begin{pmatrix}\mathrm{diag}(\mathbf{a}) &
\mathrm{diag}(\mathbf{b}) \\ \mathrm{diag}(\mathbf{c}) & \mathrm{diag}(\mathbf{d})\end{pmatrix}$.
-/
def couplingBlock {N : ℕ} (a b c d : Fin (N + 1) → ℝ) :
    Matrix (Fin 2 × Fin (N + 1)) (Fin 2 × Fin (N + 1)) ℝ :=
  Matrix.of fun k l ↦
    if k.2 = l.2 then
      if k.1 = 0 then (if l.1 = 0 then a k.2 else b k.2)
      else (if l.1 = 0 then c k.2 else d k.2)
    else 0
theorem couplingBlock_def {N : ℕ} (a b c d : Fin (N + 1) → ℝ) :
    couplingBlock a b c d = Matrix.of fun k l ↦
      if k.2 = l.2 then
        if k.1 = 0 then (if l.1 = 0 then a k.2 else b k.2)
        else (if l.1 = 0 then c k.2 else d k.2)
      else 0 := by rfl
@[simp, grind =] theorem couplingBlock_apply {N : ℕ} (a b c d : Fin (N + 1) → ℝ)
    (k l : Fin 2 × Fin (N + 1)) :
    couplingBlock a b c d k l =
      if k.2 = l.2 then
        if k.1 = 0 then (if l.1 = 0 then a k.2 else b k.2)
        else (if l.1 = 0 then c k.2 else d k.2)
      else 0 := by rfl

/-- SAT boundary penalty operator $\mathbf{P}$ using inverse diagonal weights
$\mathbf{H}_2^{-1}$ and Kronecker boundary projectors. -/
noncomputable def satPenaltyMatrix {N : ℕ} (p : Fin (N + 1) → ℝ) (R₀ R_L α₀ α_L : ℝ) :
    Matrix (Fin 2 × Fin (N + 1)) (Fin 2 × Fin (N + 1)) ℝ :=
  α₀ • (twoCompWeightMatrix (fun i ↦ (p i)⁻¹) *
    (Matrix.single (1 : Fin 2) 1 (1 : ℝ) ⊗ₖ Matrix.single (0 : Fin (N + 1)) 0 1 -
      R₀ • (Matrix.single (1 : Fin 2) 0 (1 : ℝ) ⊗ₖ Matrix.single (0 : Fin (N + 1)) 0 1))) +
  α_L • (twoCompWeightMatrix (fun i ↦ (p i)⁻¹) *
    (Matrix.single (0 : Fin 2) 0 (1 : ℝ) ⊗ₖ
        Matrix.single (Fin.last N) (Fin.last N) (1 : ℝ) -
      R_L • (Matrix.single (0 : Fin 2) 1 (1 : ℝ) ⊗ₖ
        Matrix.single (Fin.last N) (Fin.last N) (1 : ℝ))))

theorem satPenaltyMatrix_def {N : ℕ} (p : Fin (N + 1) → ℝ) (R₀ R_L α₀ α_L : ℝ) :
    satPenaltyMatrix p R₀ R_L α₀ α_L =
      α₀ • (twoCompWeightMatrix (fun i ↦ (p i)⁻¹) *
        (Matrix.single (1 : Fin 2) 1 (1 : ℝ) ⊗ₖ Matrix.single (0 : Fin (N + 1)) 0 1 -
          R₀ • (Matrix.single (1 : Fin 2) 0 (1 : ℝ) ⊗ₖ
            Matrix.single (0 : Fin (N + 1)) 0 1))) +
      α_L • (twoCompWeightMatrix (fun i ↦ (p i)⁻¹) *
        (Matrix.single (0 : Fin 2) 0 (1 : ℝ) ⊗ₖ
            Matrix.single (Fin.last N) (Fin.last N) (1 : ℝ) -
          R_L • (Matrix.single (0 : Fin 2) 1 (1 : ℝ) ⊗ₖ
            Matrix.single (Fin.last N) (Fin.last N) (1 : ℝ)))) := by rfl

private lemma kronecker_single_mulVec {N : ℕ} (a₀ b₀ : Fin 2) (j₀ : Fin (N + 1))
    (W : Fin 2 × Fin (N + 1) → ℝ) (a : Fin 2) (i : Fin (N + 1)) :
    ((Matrix.single a₀ b₀ (1 : ℝ) ⊗ₖ Matrix.single j₀ j₀ (1 : ℝ)) *ᵥ W) (a, i) =
      if a = a₀ ∧ i = j₀ then W (b₀, j₀) else 0 := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
    Matrix.kronecker_apply, Matrix.single_apply]
  by_cases ha : a = a₀ <;> by_cases hi : i = j₀
  · rw [Finset.sum_eq_single j₀, Finset.sum_eq_single j₀]
    · fin_cases b₀ <;> simp [ha, hi]
    · intro j _ hj; simp [hj.symm]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · intro j _ hj; simp [hj.symm]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · have hne : j₀ ≠ i := fun h ↦ hi h.symm
    simp [ha, hi, hne]
  · have hne : a₀ ≠ a := fun h ↦ ha h.symm
    simp [ha, hi, hne]
  · have hne : a₀ ≠ a := fun h ↦ ha h.symm
    simp [ha, hi, hne]

/-- Entrywise formula for `(satPenaltyMatrix p R₀ R_L α₀ α_L *ᵥ W) (a, i)`. -/
theorem satPenaltyMatrix_mulVec_entry {N : ℕ} (p : Fin (N + 1) → ℝ)
    (R₀ R_L α₀ α_L : ℝ) (W : Fin 2 × Fin (N + 1) → ℝ) (a : Fin 2) (i : Fin (N + 1)) :
    (satPenaltyMatrix p R₀ R_L α₀ α_L *ᵥ W) (a, i) =
      (if a = 1 ∧ i = 0 then α₀ * (p 0)⁻¹ * (W (1, 0) - R₀ * W (0, 0)) else 0) +
        (if a = 0 ∧ i = Fin.last N then
          α_L * (p (Fin.last N))⁻¹ * (W (0, Fin.last N) - R_L * W (1, Fin.last N)) else 0) := by
  rw [satPenaltyMatrix_def]
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    ← Matrix.mulVec_mulVec, vec_twoCompWeightMatrix_mulVec, Matrix.sub_mulVec,
    Pi.sub_apply, kronecker_single_mulVec]
  fin_cases a <;> simp only [Fin.isValue]
  · by_cases hi : i = Fin.last N <;> simp [hi]; ring
  · by_cases hi : i = 0 <;> simp [hi]; ring

/-- Left component of $\mathbf{P} \mathbf{W}$ acts solely at the right boundary node $N$. -/
theorem vecLeft_satPenaltyMatrix_mulVec {N : ℕ} (p : Fin (N + 1) → ℝ) (R₀ R_L α₀ α_L : ℝ)
    (W : Fin 2 × Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    vecLeft (satPenaltyMatrix p R₀ R_L α₀ α_L *ᵥ W) i =
      if i = Fin.last N then
        α_L * (p (Fin.last N))⁻¹ * (vecLeft W (Fin.last N) - R_L * vecRight W (Fin.last N))
      else 0 := by
  rw [vecLeft_apply, satPenaltyMatrix_mulVec_entry]; simp [vecLeft_apply, vecRight_apply]

/-- Right component of $\mathbf{P} \mathbf{W}$ acts solely at the left boundary node $0$. -/
theorem vecRight_satPenaltyMatrix_mulVec {N : ℕ} (p : Fin (N + 1) → ℝ) (R₀ R_L α₀ α_L : ℝ)
    (W : Fin 2 × Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    vecRight (satPenaltyMatrix p R₀ R_L α₀ α_L *ᵥ W) i =
      if i = 0 then α₀ * (p 0)⁻¹ * (vecRight W 0 - R₀ * vecLeft W 0) else 0 := by
  rw [vecRight_apply, satPenaltyMatrix_mulVec_entry]; simp [vecLeft_apply, vecRight_apply]

/-- Exact inner product $(\mathbf{W}, \mathbf{P}\mathbf{W})_{\mathbf{H}}$ of the SAT penalty
matrix when weights are nonzero. -/
theorem twoCompHInner_satPenaltyMatrix_eq {N : ℕ} {p : Fin (N + 1) → ℝ}
    (hp : ∀ i, p i ≠ 0) (R₀ R_L α₀ α_L : ℝ) (W : Fin 2 × Fin (N + 1) → ℝ) :
    twoCompHInner p W (satPenaltyMatrix p R₀ R_L α₀ α_L *ᵥ W) =
      α₀ * vecRight W 0 * (vecRight W 0 - R₀ * vecLeft W 0) +
        α_L * vecLeft W (Fin.last N) *
          (vecLeft W (Fin.last N) - R_L * vecRight W (Fin.last N)) := by
  rw [twoCompHInner_def, weightedInner_def, weightedInner_def]
  have hL : ∑ i : Fin (N + 1),
      p i * (vecLeft W i * vecLeft (satPenaltyMatrix p R₀ R_L α₀ α_L *ᵥ W) i) =
      α_L * vecLeft W (Fin.last N) *
        (vecLeft W (Fin.last N) - R_L * vecRight W (Fin.last N)) := by
    simp_rw [vecLeft_satPenaltyMatrix_mulVec]
    rw [Finset.sum_eq_single (Fin.last N)]
    · simp only [↓reduceIte]; have hne := hp (Fin.last N); field_simp
    · intro j _ hj; simp [hj]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hR : ∑ i : Fin (N + 1),
      p i * (vecRight W i * vecRight (satPenaltyMatrix p R₀ R_L α₀ α_L *ᵥ W) i) =
      α₀ * vecRight W 0 * (vecRight W 0 - R₀ * vecLeft W 0) := by
    simp_rw [vecRight_satPenaltyMatrix_mulVec]
    rw [Finset.sum_eq_single 0]
    · simp only [↓reduceIte]; have hne := hp 0; field_simp
    · intro j _ hj; simp [hj]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hL, hR]; ring

/-- Full homogeneous SBP-SAT semi-discrete spatial operator
$\mathcal{D}_h = -\mathbf{\Lambda}_D + \tilde{\mathbf{B}} + \mathbf{P}$. -/
noncomputable def semiDiscreteOp {N : ℕ} (p : Fin (N + 1) → ℝ)
    (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (a b c d cBar : Fin (N + 1) → ℝ)
    (R₀ R_L α₀ α_L : ℝ) : Matrix (Fin 2 × Fin (N + 1)) (Fin 2 × Fin (N + 1)) ℝ :=
  -skewWaveOp D cBar + couplingBlock a b c d + satPenaltyMatrix p R₀ R_L α₀ α_L

theorem semiDiscreteOp_def {N : ℕ} (p : Fin (N + 1) → ℝ)
    (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (a b c d cBar : Fin (N + 1) → ℝ)
    (R₀ R_L α₀ α_L : ℝ) :
    semiDiscreteOp p D a b c d cBar R₀ R_L α₀ α_L =
      -skewWaveOp D cBar + couplingBlock a b c d + satPenaltyMatrix p R₀ R_L α₀ α_L := by rfl

/-- Boundary-data forcing vector from `\eqref{eqn: discrete1}`:
$-\alpha_0 h_0 \mathbf{H}_2^{-1}(E_2 \otimes e_0) -
\alpha_L h_L \mathbf{H}_2^{-1}(E_1 \otimes e_N)$. -/
noncomputable def satDataForcing {N : ℕ} (p : Fin (N + 1) → ℝ) (α₀ α_L h₀Val hLVal : ℝ) :
    Fin 2 × Fin (N + 1) → ℝ :=
  -(α₀ * h₀Val) • (twoCompWeightMatrix (fun i ↦ (p i)⁻¹) *ᵥ Pi.single ((1 : Fin 2), 0) (1 : ℝ)) -
    (α_L * hLVal) •
      (twoCompWeightMatrix (fun i ↦ (p i)⁻¹) *ᵥ Pi.single ((0 : Fin 2), Fin.last N) (1 : ℝ))

theorem satDataForcing_def {N : ℕ} (p : Fin (N + 1) → ℝ) (α₀ α_L h₀Val hLVal : ℝ) :
    satDataForcing p α₀ α_L h₀Val hLVal =
      -(α₀ * h₀Val) •
          (twoCompWeightMatrix (fun i ↦ (p i)⁻¹) *ᵥ Pi.single ((1 : Fin 2), 0) (1 : ℝ)) -
        (α_L * hLVal) •
          (twoCompWeightMatrix (fun i ↦ (p i)⁻¹) *ᵥ
            Pi.single ((0 : Fin 2), Fin.last N) (1 : ℝ)) := by rfl

/-- Entrywise formula for `satDataForcing`. -/
theorem satDataForcing_apply {N : ℕ} (p : Fin (N + 1) → ℝ) (α₀ α_L h₀Val hLVal : ℝ)
    (a : Fin 2) (i : Fin (N + 1)) :
    satDataForcing p α₀ α_L h₀Val hLVal (a, i) =
      (if a = 1 ∧ i = 0 then -(α₀ * (p 0)⁻¹ * h₀Val) else 0) +
        (if a = 0 ∧ i = Fin.last N then -(α_L * (p (Fin.last N))⁻¹ * hLVal) else 0) := by
  rw [satDataForcing_def]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, vec_twoCompWeightMatrix_mulVec,
    Pi.single_apply, Prod.mk.injEq]
  fin_cases a <;> simp only [Fin.isValue]
  · by_cases hi : i = Fin.last N <;> simp [hi]; ring
  · by_cases hi : i = 0 <;> simp [hi]; ring

/-- Combining `satPenaltyMatrix *ᵥ W` with `satDataForcing` yields the full SAT boundary
penalty expression in `\eqref{eqn: discrete1}` with `(w_{2,0} - R₀ w_{1,0} - h₀)` and
`(w_{1,N} - R_L w_{2,N} - h_L)`. -/
theorem satPenaltyMatrix_mulVec_add_satDataForcing {N : ℕ} (p : Fin (N + 1) → ℝ)
    (R₀ R_L α₀ α_L h₀Val hLVal : ℝ) (W : Fin 2 × Fin (N + 1) → ℝ)
    (a : Fin 2) (i : Fin (N + 1)) :
    (satPenaltyMatrix p R₀ R_L α₀ α_L *ᵥ W + satDataForcing p α₀ α_L h₀Val hLVal) (a, i) =
      (if a = 1 ∧ i = 0 then α₀ * (p 0)⁻¹ * (W (1, 0) - R₀ * W (0, 0) - h₀Val) else 0) +
        (if a = 0 ∧ i = Fin.last N then
          α_L * (p (Fin.last N))⁻¹ * (W (0, Fin.last N) - R_L * W (1, Fin.last N) - hLVal)
        else 0) := by
  rw [Pi.add_apply, satPenaltyMatrix_mulVec_entry, satDataForcing_apply]
  fin_cases a <;> simp only [Fin.isValue]
  · by_cases hi : i = Fin.last N <;> simp [hi]; ring
  · by_cases hi : i = 0 <;> simp [hi]; ring

/-- Full inhomogeneous semi-discrete RHS from `\eqref{eqn: discrete1}`. -/
noncomputable def semiDiscreteRHS {N : ℕ} (p : Fin (N + 1) → ℝ)
    (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (a b c d cBar : Fin (N + 1) → ℝ)
    (R₀ R_L α₀ α_L h₀Val hLVal : ℝ) (Ftilde W : Fin 2 × Fin (N + 1) → ℝ) :
    Fin 2 × Fin (N + 1) → ℝ :=
  semiDiscreteOp p D a b c d cBar R₀ R_L α₀ α_L *ᵥ W +
    satDataForcing p α₀ α_L h₀Val hLVal + Ftilde

theorem semiDiscreteRHS_def {N : ℕ} (p : Fin (N + 1) → ℝ)
    (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (a b c d cBar : Fin (N + 1) → ℝ)
    (R₀ R_L α₀ α_L h₀Val hLVal : ℝ) (Ftilde W : Fin 2 × Fin (N + 1) → ℝ) :
    semiDiscreteRHS p D a b c d cBar R₀ R_L α₀ α_L h₀Val hLVal Ftilde W =
      semiDiscreteOp p D a b c d cBar R₀ R_L α₀ α_L *ᵥ W +
        satDataForcing p α₀ α_L h₀Val hLVal + Ftilde := by rfl

/-- When boundary data and source vanish (`h₀ = h_L = 0`, `Ftilde = 0`), the inhomogeneous
semi-discrete RHS `\eqref{eqn: discrete1}` reduces to `\eqref{eqn: discrete2}`. -/
@[simp] theorem semiDiscreteRHS_zero_data {N : ℕ} (p : Fin (N + 1) → ℝ)
    (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (a b c d cBar : Fin (N + 1) → ℝ)
    (R₀ R_L α₀ α_L : ℝ) (W : Fin 2 × Fin (N + 1) → ℝ) :
    semiDiscreteRHS p D a b c d cBar R₀ R_L α₀ α_L 0 0 0 W =
      semiDiscreteOp p D a b c d cBar R₀ R_L α₀ α_L *ᵥ W := by
  ext ⟨a, i⟩
  rw [semiDiscreteRHS_def, Pi.add_apply, Pi.add_apply, satDataForcing_apply]
  simp

/-- Constant-coefficient Kronecker reduction $\mathbf{\Lambda}_D =
\mathrm{diag}(-c_0, c_0) \otimes \mathbf{D}$ whenever $\bar{c}$ is constant and
$\mathbf{D}\mathbf{1} = 0$. -/
theorem skewWaveOp_const {N : ℕ} (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (c₀ : ℝ)
    (hc : D *ᵥ (fun _ ↦ 1) = 0) :
    skewWaveOp D (fun _ ↦ c₀) = Matrix.diagonal ![-c₀, c₀] ⊗ₖ D := by
  have hderiv : D *ᵥ (fun _ ↦ c₀) = 0 := by
    have hsmul : (fun _ : Fin (N + 1) ↦ c₀) = c₀ • (fun _ ↦ (1 : ℝ)) := by ext i; simp
    rw [hsmul, Matrix.mulVec_smul, hc, smul_zero]
  have hM : waveSpeedDerivBlock D (fun _ ↦ c₀) = 0 := by
    ext ⟨a, i⟩ ⟨b, j⟩; rw [waveSpeedDerivBlock_def, Matrix.diagonal_apply]; simp [hderiv]
  have hLam : waveSpeedBlockDiag (fun _ ↦ c₀) =
      Matrix.diagonal ![-c₀, c₀] ⊗ₖ (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) := by
    ext ⟨a, i⟩ ⟨b, j⟩
    rw [waveSpeedBlockDiag_def, Matrix.diagonal_apply, Matrix.kronecker_apply,
      Matrix.diagonal_apply, Matrix.one_apply]
    fin_cases a <;> fin_cases b <;> by_cases hij : i = j <;> simp [hij]
  rw [skewWaveOp_def, hM, smul_zero, sub_zero, hLam, twoCompDiffMatrix_def,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.one_mul, Matrix.mul_one, ← two_smul ℝ (Matrix.diagonal ![-c₀, c₀] ⊗ₖ D), smul_smul]
  norm_num

/-- Constant-coefficient Kronecker reduction $\tilde{\mathbf{B}} =
\tilde{B}_0 \otimes \mathbf{I}$. -/
theorem couplingBlock_const {N : ℕ} (a₀ b₀ c₀ d₀ : ℝ) :
    couplingBlock (fun _ ↦ a₀) (fun _ ↦ b₀) (fun _ ↦ c₀) (fun _ ↦ d₀) =
      Matrix.of ![![a₀, b₀], ![c₀, d₀]] ⊗ₖ (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  rw [couplingBlock_apply, Matrix.kronecker_apply, Matrix.of_apply, Matrix.one_apply]
  fin_cases a <;> fin_cases b <;> by_cases hij : i = j <;> simp [hij]

end TwoComponentCarriers

/-! ### 2. Weighted Hilbert Norm and Operator Norm `sbpMatrixHNorm` -/

section WeightedHilbertNorm

/-- Isometric linear equivalence between $(\mathbb{R}^{2(N+1)}, \|\cdot\|_{\mathbf{H}})$ and
`EuclideanSpace ℝ (Fin 2 × Fin (N + 1))`, scaling component $(a, i)$ by $\sqrt{p_i}$. -/
noncomputable def weightedEuclidEquiv {N : ℕ} (p : Fin (N + 1) → ℝ) (hp : ∀ i, 0 < p i) :
    (Fin 2 × Fin (N + 1) → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2 × Fin (N + 1)) where
  toFun W := WithLp.toLp 2 (fun k ↦ Real.sqrt (p k.2) * W k)
  invFun x := fun k ↦ (Real.sqrt (p k.2))⁻¹ * x k
  map_add' U W := by ext k; simp [mul_add]
  map_smul' c W := by ext k; simp [mul_left_comm]
  left_inv W := by
    ext k; have hsq : Real.sqrt (p k.2) ≠ 0 := (Real.sqrt_pos.mpr (hp k.2)).ne'; simp [hsq]
  right_inv x := by
    ext k; have hsq : Real.sqrt (p k.2) ≠ 0 := (Real.sqrt_pos.mpr (hp k.2)).ne'; simp [hsq]

theorem weightedEuclidEquiv_def {N : ℕ} (p : Fin (N + 1) → ℝ) (hp : ∀ i, 0 < p i)
    (W : Fin 2 × Fin (N + 1) → ℝ) :
    weightedEuclidEquiv p hp W = WithLp.toLp 2 (fun k ↦ Real.sqrt (p k.2) * W k) := by rfl
@[simp, grind =] theorem weightedEuclidEquiv_apply {N : ℕ} (p : Fin (N + 1) → ℝ)
    (hp : ∀ i, 0 < p i) (W : Fin 2 × Fin (N + 1) → ℝ) (k : Fin 2 × Fin (N + 1)) :
    weightedEuclidEquiv p hp W k = Real.sqrt (p k.2) * W k := by rfl
@[simp, grind =] theorem weightedEuclidEquiv_symm_apply {N : ℕ} (p : Fin (N + 1) → ℝ)
    (hp : ∀ i, 0 < p i) (x : EuclideanSpace ℝ (Fin 2 × Fin (N + 1)))
    (k : Fin 2 × Fin (N + 1)) :
    (weightedEuclidEquiv p hp).symm x k = (Real.sqrt (p k.2))⁻¹ * x k := by rfl

/-- `weightedEuclidEquiv` pulls back the Euclidean inner product to `twoCompHInner`. -/
theorem inner_weightedEuclidEquiv {N : ℕ} (p : Fin (N + 1) → ℝ) (hp : ∀ i, 0 < p i)
    (U W : Fin 2 × Fin (N + 1) → ℝ) :
    ⟪weightedEuclidEquiv p hp U, weightedEuclidEquiv p hp W⟫_ℝ = twoCompHInner p U W := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type, Fin.sum_univ_two, twoCompHInner_def,
    weightedInner_def, weightedInner_def]
  simp only [RCLike.inner_apply, conj_trivial, weightedEuclidEquiv_apply, vecLeft_apply,
    vecRight_apply]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    (Finset.sum_congr rfl fun i _ ↦ ?_) <;>
  · rw [mul_mul_mul_comm, Real.mul_self_sqrt (hp i).le, mul_comm (W _)]

/-- Squared Euclidean norm under `weightedEuclidEquiv` equals `sbpEnergy`. -/
theorem norm_sq_weightedEuclidEquiv {N : ℕ} (p : Fin (N + 1) → ℝ) (hp : ∀ i, 0 < p i)
    (W : Fin 2 × Fin (N + 1) → ℝ) : ‖weightedEuclidEquiv p hp W‖ ^ 2 = sbpEnergy p W := by
  rw [← real_inner_self_eq_norm_sq, inner_weightedEuclidEquiv, sbpEnergy_def]
/-- Euclidean norm under `weightedEuclidEquiv` equals `twoCompHNorm`. -/
theorem norm_weightedEuclidEquiv {N : ℕ} (p : Fin (N + 1) → ℝ) (hp : ∀ i, 0 < p i)
    (W : Fin 2 × Fin (N + 1) → ℝ) : ‖weightedEuclidEquiv p hp W‖ = twoCompHNorm p W := by
  rw [twoCompHNorm_def, ← norm_sq_weightedEuclidEquiv p hp W, Real.sqrt_sq (norm_nonneg _)]
/-- Conjugated continuous linear operator on `EuclideanSpace ℝ (Fin 2 × Fin (N + 1))`
representing the action of matrix `M` in the $\mathbf{H}$-weighted Hilbert geometry. -/
noncomputable def sbpMatrixHConj {N : ℕ} (p : Fin (N + 1) → ℝ) (hp : ∀ i, 0 < p i)
    (M : Matrix (Fin 2 × Fin (N + 1)) (Fin 2 × Fin (N + 1)) ℝ) :
    EuclideanSpace ℝ (Fin 2 × Fin (N + 1)) →L[ℝ] EuclideanSpace ℝ (Fin 2 × Fin (N + 1)) :=
  ((weightedEuclidEquiv p hp).toLinearMap ∘ₗ M.mulVecLin ∘ₗ
    (weightedEuclidEquiv p hp).symm.toLinearMap).toContinuousLinearMap
theorem sbpMatrixHConj_def {N : ℕ} (p : Fin (N + 1) → ℝ) (hp : ∀ i, 0 < p i)
    (M : Matrix (Fin 2 × Fin (N + 1)) (Fin 2 × Fin (N + 1)) ℝ) :
    sbpMatrixHConj p hp M =
      ((weightedEuclidEquiv p hp).toLinearMap ∘ₗ M.mulVecLin ∘ₗ
        (weightedEuclidEquiv p hp).symm.toLinearMap).toContinuousLinearMap := by rfl
theorem sbpMatrixHConj_apply {N : ℕ} (p : Fin (N + 1) → ℝ) (hp : ∀ i, 0 < p i)
    (M : Matrix (Fin 2 × Fin (N + 1)) (Fin 2 × Fin (N + 1)) ℝ)
    (W : Fin 2 × Fin (N + 1) → ℝ) :
    sbpMatrixHConj p hp M (weightedEuclidEquiv p hp W) = weightedEuclidEquiv p hp (M *ᵥ W) := by
  simp [sbpMatrixHConj_def]
/-- Induced $\mathbf{H}$-weighted matrix operator norm
$\|M\|_{\mathbf{H}} = \sup_{\|W\|_{\mathbf{H}} = 1} \|MW\|_{\mathbf{H}}$ realized as the
operator norm of `sbpMatrixHConj p hp M`. -/
noncomputable def sbpMatrixHNorm {N : ℕ} (p : Fin (N + 1) → ℝ) (hp : ∀ i, 0 < p i)
    (M : Matrix (Fin 2 × Fin (N + 1)) (Fin 2 × Fin (N + 1)) ℝ) : ℝ :=
  ‖sbpMatrixHConj p hp M‖
theorem sbpMatrixHNorm_def {N : ℕ} (p : Fin (N + 1) → ℝ) (hp : ∀ i, 0 < p i)
    (M : Matrix (Fin 2 × Fin (N + 1)) (Fin 2 × Fin (N + 1)) ℝ) :
    sbpMatrixHNorm p hp M = ‖sbpMatrixHConj p hp M‖ := by rfl
/-- Non-negativity of `sbpMatrixHNorm`. -/
theorem sbpMatrixHNorm_nonneg {N : ℕ} (p : Fin (N + 1) → ℝ) (hp : ∀ i, 0 < p i)
    (M : Matrix (Fin 2 × Fin (N + 1)) (Fin 2 × Fin (N + 1)) ℝ) :
    0 ≤ sbpMatrixHNorm p hp M := norm_nonneg _
/-- Cauchy-Schwarz inequality for the two-component discrete $\mathbf{H}$-inner product. -/
theorem abs_twoCompHInner_le {N : ℕ} (p : Fin (N + 1) → ℝ) (hp : ∀ i, 0 < p i)
    (U W : Fin 2 × Fin (N + 1) → ℝ) :
    |twoCompHInner p U W| ≤ twoCompHNorm p U * twoCompHNorm p W := by
  rw [← inner_weightedEuclidEquiv p hp U W, ← norm_weightedEuclidEquiv p hp U,
    ← norm_weightedEuclidEquiv p hp W]
  exact abs_real_inner_le_norm _ _
/-- Operator-norm bound $\|MW\|_{\mathbf{H}} \le \|M\|_{\mathbf{H}} \|W\|_{\mathbf{H}}$. -/
theorem twoCompHNorm_mulVec_le_sbpMatrixHNorm {N : ℕ} (p : Fin (N + 1) → ℝ) (hp : ∀ i, 0 < p i)
    (M : Matrix (Fin 2 × Fin (N + 1)) (Fin 2 × Fin (N + 1)) ℝ)
    (W : Fin 2 × Fin (N + 1) → ℝ) :
    twoCompHNorm p (M *ᵥ W) ≤ sbpMatrixHNorm p hp M * twoCompHNorm p W := by
  rw [← norm_weightedEuclidEquiv p hp (M *ᵥ W), ← sbpMatrixHConj_apply p hp M W,
    sbpMatrixHNorm_def, ← norm_weightedEuclidEquiv p hp W]
  exact (sbpMatrixHConj p hp M).le_opNorm _
/-- Quadratic-form bound $|(W, MW)_{\mathbf{H}}| \le \|M\|_{\mathbf{H}} E_h(W)$. -/
theorem abs_twoCompHInner_mulVec_le {N : ℕ} (p : Fin (N + 1) → ℝ) (hp : ∀ i, 0 < p i)
    (M : Matrix (Fin 2 × Fin (N + 1)) (Fin 2 × Fin (N + 1)) ℝ)
    (W : Fin 2 × Fin (N + 1) → ℝ) :
    |twoCompHInner p W (M *ᵥ W)| ≤ sbpMatrixHNorm p hp M * sbpEnergy p W := by
  calc
    |twoCompHInner p W (M *ᵥ W)|
      ≤ twoCompHNorm p W * twoCompHNorm p (M *ᵥ W) := abs_twoCompHInner_le p hp W (M *ᵥ W)
    _ ≤ twoCompHNorm p W * (sbpMatrixHNorm p hp M * twoCompHNorm p W) :=
        mul_le_mul_of_nonneg_left (twoCompHNorm_mulVec_le_sbpMatrixHNorm p hp M W)
          (twoCompHNorm_nonneg p W)
    _ = sbpMatrixHNorm p hp M * (twoCompHNorm p W ^ 2) := by ring
    _ = sbpMatrixHNorm p hp M * sbpEnergy p W := by
        rw [twoCompHNorm_sq (fun i ↦ (hp i).le) W]

end WeightedHilbertNorm

end Papers.arxiv_2412_05399
