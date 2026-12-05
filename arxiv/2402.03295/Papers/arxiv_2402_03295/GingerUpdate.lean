module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongchang Hao, Yanshuai Cao, Lili Mou,
   "Ginger: An Efficient Curvature Approximation with Linear Complexity for General Neural
   Networks", arXiv:2402.03295 (v1), https://arxiv.org/abs/2402.03295. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.Matrix.Loewner.Basic
public import PaperLib.Analysis.Matrix.RayleighBound
public import PaperLib.LinearAlgebra.Matrix.Woodbury
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Basic
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Ginger Curvature Approximation, Woodbury Inversion, Eckart–Young Optimality, and Rank-1 SVD Update

Formalization of Section 2.3 (`sections/2-approach.tex`, lines 89–254) of arXiv:2402.03295v1
("Ginger: An Efficient Curvature Approximation with Linear Complexity for General Neural Networks")
under standard Lean axioms.

## Main declarations

* **Core operators & Woodbury**: `gingerUndamped`, `gingerMatrix`, `gingerDiagK`,
  `gingerSigmaOfK`, `gingerDrT`, `gingerDrTMatrix`, `gingerMatrix_posDef`,
  `gingerMatrix_inv_eq_woodbury`, and the monotone bijection between $\sigma$ and $K_\gamma$.
* **Sherman–Morrison EMA inverse**: `gingerBeta`, `gingerIdealComplement`, `gingerIdealInv`,
  `gingerIdealInv_eq_inv_ema`, `gingerIdealComplement_posSemidef`,
  `inv_smul_one_sub_gingerIdealComplement_posDef`, `eigenvalues₀_gingerIdealComplement_lt`.
* **Eckart–Young optimality**: PSD singular-value / eigenvalue identity and global infimum
  attainment in `Matrix.Norms.L2Operator` and `Matrix.Norms.Frobenius`.
* **Rank-1 SVD update & invariant**: `gingerRank1Update`, corrected `gingerUpd`,
  `IsGingerUpdateStep`, `gingerTrajectory`, and `gingerTrajectory_invariant`.

## Source correspondence (`sections/2-approach.tex`, lines 89–254)

* Eq. (`eq:dampened-ggn`): `gingerUndamped`, `gingerMatrix`.
* Eq. (`eq:woodbury`, `eq:ksigma`, `eq:sigma-k`): `gingerDiagK`, `gingerSigmaOfK`, `gingerDrT`,
  `gingerDrTMatrix`, `gingerMatrix_inv_eq_woodbury`.
* Eq. (`eq:trueinv`, `eq:complement-eig-bounds`): `gingerBeta` uses the exact Sherman–Morrison
  coefficient $(\alpha^{-1} - 1) / (\alpha + (1 - \alpha) h^\top g)$ matching Algorithm 1 line 214
  (instead of the missing `- 1` and $t$ vs $t-1$ index in line 122); `gingerIdealComplement`,
  `gingerIdealInv`, `gingerIdealInv_eq_inv_ema`.
* Brand rank-1 SVD (lines 147–170) & `r1u`/`upd` (Algorithm 1): `gingerRank1Update`, corrected
  `gingerUpd` ($h$ at $\gamma/\alpha$ and $K_{\gamma/\alpha}$ scaled by $\alpha^{-1}$ per
  Eq. (`eq:trueinv`)), `IsGingerUpdateStep`, `gingerTrajectory`, and
  `gingerTrajectory_invariant`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2402_03295

open Matrix
open scoped MatrixOrder InnerProductSpace

/-! ### 1. Core Ginger Operators and Woodbury Inversion -/

section CoreOperators

private lemma isHermitian_mul_diag_transpose {d τ : ℕ} (U : Matrix (Fin d) (Fin τ) ℝ)
    (δ : Fin τ → ℝ) : (U * diagonal δ * Uᵀ).IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, diagonal_transpose, Matrix.mul_assoc]

private lemma isHermitian_smul_one {d : ℕ} (c : ℝ) :
    (c • (1 : Matrix (Fin d) (Fin d) ℝ)).IsHermitian := by
  rw [IsHermitian]; ext i j; by_cases hij : i = j <;> simp [hij, eq_comm]

private lemma inv_smul_one {d : ℕ} {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ = c⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  let _ : Invertible c := invertibleOfNonzero hc
  simpa [invOf_eq_inv] using Matrix.inv_smul (1 : Matrix (Fin d) (Fin d) ℝ) c (by simp)

private lemma isHermitian_eigenbasis_quad_sub {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.IsHermitian) (c : ℝ) (i : Fin (Fintype.card (Fin d))) :
    let b := (isSymmetric_toEuclideanLin_iff.mpr hS).eigenvectorBasis finrank_euclideanSpace
    star (b i).ofLp ⬝ᵥ (c • (1 : Matrix (Fin d) (Fin d) ℝ) - S) *ᵥ (b i).ofLp =
      c - hS.eigenvalues₀ i := by
  intro b; have hT := isSymmetric_toEuclideanLin_iff.mpr hS
  have heig : S.toEuclideanLin (b i) = hS.eigenvalues₀ i • b i :=
    hT.apply_eigenvectorBasis finrank_euclideanSpace i
  have h1 : ⟪b i, (c • (1 : Matrix (Fin d) (Fin d) ℝ) - S).toEuclideanLin (b i)⟫_ℝ =
      c - hS.eigenvalues₀ i := by
    rw [map_sub, map_smul, toEuclideanLin, toLpLin_one, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, heig, inner_sub_right, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one, mul_one]
  rw [← h1]; simp only [PiLp.inner_apply, toLpLin_apply, RCLike.inner_apply, conj_trivial,
    star_trivial, dotProduct]; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Low-rank undamped Ginger GGN approximation `U * diagonal σ * Uᵀ`. -/
def gingerUndamped {d τ : ℕ} (U : Matrix (Fin d) (Fin τ) ℝ) (σ : Fin τ → ℝ) :
    Matrix (Fin d) (Fin d) ℝ := U * diagonal σ * Uᵀ
/-- Definitional unfolding of `gingerUndamped`. -/
theorem gingerUndamped_def {d τ : ℕ} (U : Matrix (Fin d) (Fin τ) ℝ) (σ : Fin τ → ℝ) :
    gingerUndamped U σ = U * diagonal σ * Uᵀ := rfl
/-- At `σ = 0`, `gingerUndamped U 0 = 0`. -/
@[simp] theorem gingerUndamped_zero_sigma {d τ : ℕ} (U : Matrix (Fin d) (Fin τ) ℝ) :
    gingerUndamped U (0 : Fin τ → ℝ) = 0 := by simp [gingerUndamped]
/-- The undamped Ginger matrix `U * diagonal σ * Uᵀ` is symmetric (`IsHermitian`). -/
theorem gingerUndamped_isHermitian {d τ : ℕ} (U : Matrix (Fin d) (Fin τ) ℝ) (σ : Fin τ → ℝ) :
    (gingerUndamped U σ).IsHermitian := isHermitian_mul_diag_transpose U σ
/-- Transpose of `gingerUndamped U σ` equals itself. -/
@[simp] theorem gingerUndamped_transpose {d τ : ℕ} (U : Matrix (Fin d) (Fin τ) ℝ) (σ : Fin τ → ℝ) :
    (gingerUndamped U σ)ᵀ = gingerUndamped U σ := (gingerUndamped_isHermitian U σ).eq
/-- When `∀ i, 0 ≤ σ i`, `gingerUndamped U σ` is positive semidefinite. -/
theorem gingerUndamped_posSemidef {d τ : ℕ} (U : Matrix (Fin d) (Fin τ) ℝ) {σ : Fin τ → ℝ}
    (hσ : ∀ i, 0 ≤ σ i) : (gingerUndamped U σ).PosSemidef := by
  simpa only [gingerUndamped_def, conjTranspose_eq_transpose_of_trivial] using
    (PosSemidef.diagonal hσ).mul_mul_conjTranspose_same U

/-- Damped Ginger GGN matrix `γ • 1 + U * diagonal σ * Uᵀ`. -/
def gingerMatrix {d τ : ℕ} (γ : ℝ) (U : Matrix (Fin d) (Fin τ) ℝ) (σ : Fin τ → ℝ) :
    Matrix (Fin d) (Fin d) ℝ := γ • (1 : Matrix (Fin d) (Fin d) ℝ) + gingerUndamped U σ
/-- Definitional unfolding of `gingerMatrix`. -/
theorem gingerMatrix_def {d τ : ℕ} (γ : ℝ) (U : Matrix (Fin d) (Fin τ) ℝ) (σ : Fin τ → ℝ) :
    gingerMatrix γ U σ = γ • (1 : Matrix (Fin d) (Fin d) ℝ) + gingerUndamped U σ := rfl
/-- At `σ = 0`, `gingerMatrix γ U 0 = γ • 1`. -/
@[simp] theorem gingerMatrix_zero_sigma {d τ : ℕ} (γ : ℝ) (U : Matrix (Fin d) (Fin τ) ℝ) :
    gingerMatrix γ U (0 : Fin τ → ℝ) = γ • (1 : Matrix (Fin d) (Fin d) ℝ) := by simp [gingerMatrix]
/-- `gingerMatrix γ U σ` is symmetric (`IsHermitian`). -/
theorem gingerMatrix_isHermitian {d τ : ℕ} (γ : ℝ) (U : Matrix (Fin d) (Fin τ) ℝ)
    (σ : Fin τ → ℝ) : (gingerMatrix γ U σ).IsHermitian :=
  (isHermitian_smul_one γ).add (gingerUndamped_isHermitian U σ)
/-- Transpose of `gingerMatrix γ U σ` equals itself. -/
@[simp] theorem gingerMatrix_transpose {d τ : ℕ} (γ : ℝ) (U : Matrix (Fin d) (Fin τ) ℝ)
    (σ : Fin τ → ℝ) : (gingerMatrix γ U σ)ᵀ = gingerMatrix γ U σ :=
  (gingerMatrix_isHermitian γ U σ).eq
/-- For `0 < γ` and `∀ i, 0 ≤ σ i`, `gingerMatrix γ U σ` is positive definite. -/
theorem gingerMatrix_posDef {d τ : ℕ} {γ : ℝ} (hγ : 0 < γ) (U : Matrix (Fin d) (Fin τ) ℝ)
    {σ : Fin τ → ℝ} (hσ : ∀ i, 0 ≤ σ i) : (gingerMatrix γ U σ).PosDef :=
  (Matrix.PosDef.one.smul hγ).add_posSemidef (gingerUndamped_posSemidef U hσ)
/-- For `0 < γ` and `∀ i, 0 ≤ σ i`, `gingerMatrix γ U σ` is invertible (`IsUnit`). -/
theorem gingerMatrix_isUnit {d τ : ℕ} {γ : ℝ} (hγ : 0 < γ) (U : Matrix (Fin d) (Fin τ) ℝ)
    {σ : Fin τ → ℝ} (hσ : ∀ i, 0 ≤ σ i) : IsUnit (gingerMatrix γ U σ) :=
  (gingerMatrix_posDef hγ U hσ).isUnit

/-- Woodbury diagonal factor `K_γ(i) = σ_i / (γ^2 + γ * σ_i)`. -/
def gingerDiagK {τ : ℕ} (γ : ℝ) (σ : Fin τ → ℝ) (i : Fin τ) : ℝ := σ i / (γ ^ 2 + γ * σ i)
/-- Definitional unfolding of `gingerDiagK`. -/
theorem gingerDiagK_def {τ : ℕ} (γ : ℝ) (σ : Fin τ → ℝ) (i : Fin τ) :
    gingerDiagK γ σ i = σ i / (γ ^ 2 + γ * σ i) := rfl
/-- At `σ = 0`, `gingerDiagK γ 0 = 0`. -/
@[simp] theorem gingerDiagK_zero {τ : ℕ} (γ : ℝ) : gingerDiagK γ (0 : Fin τ → ℝ) = 0 := by
  ext i; simp [gingerDiagK]

/-- Inverse eigenvalue map `σ(k) = γ^2 * k / (1 - γ * k)` matching `gingerDiagK`. -/
def gingerSigmaOfK {τ : ℕ} (γ : ℝ) (k : Fin τ → ℝ) (i : Fin τ) : ℝ := γ ^ 2 * k i / (1 - γ * k i)
/-- Definitional unfolding of `gingerSigmaOfK`. -/
theorem gingerSigmaOfK_def {τ : ℕ} (γ : ℝ) (k : Fin τ → ℝ) (i : Fin τ) :
    gingerSigmaOfK γ k i = γ ^ 2 * k i / (1 - γ * k i) := rfl
/-- At `k = 0`, `gingerSigmaOfK γ 0 = 0`. -/
@[simp] theorem gingerSigmaOfK_zero {τ : ℕ} (γ : ℝ) : gingerSigmaOfK γ (0 : Fin τ → ℝ) = 0 := by
  ext i; simp [gingerSigmaOfK]

/-- Ginger query direction operator `γ⁻¹ • g - U *ᵥ (K_γ * (Uᵀ *ᵥ g))`. -/
def gingerDrT {d τ : ℕ} (γ : ℝ) (U : Matrix (Fin d) (Fin τ) ℝ) (σ : Fin τ → ℝ)
    (g : Fin d → ℝ) : Fin d → ℝ := γ⁻¹ • g - U *ᵥ (fun i ↦ gingerDiagK γ σ i * (Uᵀ *ᵥ g) i)
/-- Definitional unfolding of `gingerDrT`. -/
theorem gingerDrT_def {d τ : ℕ} (γ : ℝ) (U : Matrix (Fin d) (Fin τ) ℝ) (σ : Fin τ → ℝ)
    (g : Fin d → ℝ) :
    gingerDrT γ U σ g = γ⁻¹ • g - U *ᵥ (fun i ↦ gingerDiagK γ σ i * (Uᵀ *ᵥ g) i) := rfl
/-- At `σ = 0`, `gingerDrT γ U 0 g = γ⁻¹ • g`. -/
@[simp] theorem gingerDrT_zero_sigma {d τ : ℕ} (γ : ℝ) (U : Matrix (Fin d) (Fin τ) ℝ)
    (g : Fin d → ℝ) : gingerDrT γ U (0 : Fin τ → ℝ) g = γ⁻¹ • g := by
  rw [gingerDrT_def, show (fun i ↦ gingerDiagK γ (0 : Fin τ → ℝ) i * (Uᵀ *ᵥ g) i) = 0 by
    ext i; simp, mulVec_zero, sub_zero]

/-- Explicit matrix form `γ⁻¹ • 1 - U * diagonal (gingerDiagK γ σ) * Uᵀ` of `gingerDrT`. -/
def gingerDrTMatrix {d τ : ℕ} (γ : ℝ) (U : Matrix (Fin d) (Fin τ) ℝ) (σ : Fin τ → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  γ⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) - U * diagonal (gingerDiagK γ σ) * Uᵀ
/-- Definitional unfolding of `gingerDrTMatrix`. -/
theorem gingerDrTMatrix_def {d τ : ℕ} (γ : ℝ) (U : Matrix (Fin d) (Fin τ) ℝ) (σ : Fin τ → ℝ) :
    gingerDrTMatrix γ U σ =
      γ⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) - U * diagonal (gingerDiagK γ σ) * Uᵀ := rfl
/-- At `σ = 0`, `gingerDrTMatrix γ U 0 = γ⁻¹ • 1`. -/
@[simp] theorem gingerDrTMatrix_zero_sigma {d τ : ℕ} (γ : ℝ) (U : Matrix (Fin d) (Fin τ) ℝ) :
    gingerDrTMatrix γ U (0 : Fin τ → ℝ) = γ⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  simp [gingerDrTMatrix]
/-- `gingerDrTMatrix γ U σ` is symmetric (`IsHermitian`). -/
theorem gingerDrTMatrix_isHermitian {d τ : ℕ} (γ : ℝ) (U : Matrix (Fin d) (Fin τ) ℝ)
    (σ : Fin τ → ℝ) : (gingerDrTMatrix γ U σ).IsHermitian :=
  (isHermitian_smul_one γ⁻¹).sub (isHermitian_mul_diag_transpose U _)
/-- Matrix-vector action of `gingerDrTMatrix` equals `gingerDrT`. -/
@[simp] theorem gingerDrTMatrix_mulVec {d τ : ℕ} (γ : ℝ) (U : Matrix (Fin d) (Fin τ) ℝ)
    (σ : Fin τ → ℝ) (g : Fin d → ℝ) : gingerDrTMatrix γ U σ *ᵥ g = gingerDrT γ U σ g := by
  rw [gingerDrTMatrix_def, gingerDrT_def, sub_mulVec, smul_mulVec, one_mulVec,
    ← mulVec_mulVec, ← mulVec_mulVec]
  congr 2; exact funext (mulVec_diagonal (gingerDiagK γ σ) (Uᵀ *ᵥ g))

/-- Matrix identity `(γ^2 • 1 + γ • diagonal σ)⁻¹ * diagonal σ = diagonal (gingerDiagK γ σ)`. -/
theorem gingerDiagK_eq_inv_mul {τ : ℕ} {γ : ℝ} (hγ : 0 < γ) {σ : Fin τ → ℝ} (hσ : ∀ i, 0 ≤ σ i) :
    (γ ^ 2 • (1 : Matrix (Fin τ) (Fin τ) ℝ) + γ • diagonal σ)⁻¹ * diagonal σ =
      diagonal (gingerDiagK γ σ) := by
  have hpos : ∀ i, 0 < γ ^ 2 + γ * σ i := fun i ↦
    add_pos_of_pos_of_nonneg (sq_pos_of_pos hγ) (mul_nonneg hγ.le (hσ i))
  have hinv : (diagonal (fun i ↦ γ ^ 2 + γ * σ i))⁻¹ =
      diagonal (fun i ↦ (γ ^ 2 + γ * σ i)⁻¹) := by
    refine inv_eq_right_inv ?_; rw [diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
    · subst hij; simp [(hpos i).ne']
    · simp [hij]
  rw [show γ ^ 2 • (1 : Matrix (Fin τ) (Fin τ) ℝ) + γ • diagonal σ =
      diagonal (fun i ↦ γ ^ 2 + γ * σ i) by ext i j; by_cases hij : i = j <;> simp [hij],
    hinv, diagonal_mul_diagonal]
  congr 1; ext i; rw [inv_mul_eq_div, gingerDiagK_def]

/-- **Woodbury inversion identity** for `gingerMatrix` when `Uᵀ * U = 1`, `0 < γ`, and
`∀ i, 0 ≤ σ i` (valid including `σ i = 0` and `τ = 0`). -/
theorem gingerMatrix_inv_eq_woodbury {d τ : ℕ} {γ : ℝ} (hγ : 0 < γ)
    {U : Matrix (Fin d) (Fin τ) ℝ} (hU : Uᵀ * U = 1) {σ : Fin τ → ℝ} (hσ : ∀ i, 0 ≤ σ i) :
    (gingerMatrix γ U σ)⁻¹ = gingerDrTMatrix γ U σ := by
  refine inv_eq_right_inv ?_; have hdiag : γ⁻¹ • diagonal σ - γ • diagonal (gingerDiagK γ σ) -
      diagonal σ * diagonal (gingerDiagK γ σ) = (0 : Matrix (Fin τ) (Fin τ) ℝ) := by
    ext i j; rcases eq_or_ne i j with rfl | hij
    · simp only [Matrix.sub_apply, Matrix.smul_apply, diagonal_apply_eq, smul_eq_mul,
        diagonal_mul_diagonal, Matrix.zero_apply, gingerDiagK_def]
      have hsum : γ + σ i ≠ 0 := (add_pos_of_pos_of_nonneg hγ (hσ i)).ne'
      rw [show γ ^ 2 + γ * σ i = γ * (γ + σ i) by ring]; field_simp [hγ.ne', hsum]; ring
    · simp [hij]
  calc gingerMatrix γ U σ * gingerDrTMatrix γ U σ
      = (γ * γ⁻¹) • (1 : Matrix (Fin d) (Fin d) ℝ) +
          U * (γ⁻¹ • diagonal σ - γ • diagonal (gingerDiagK γ σ) -
            diagonal σ * (Uᵀ * U) * diagonal (gingerDiagK γ σ)) * Uᵀ := by
          rw [gingerMatrix_def, gingerDrTMatrix_def, gingerUndamped_def, Matrix.mul_sub,
            Matrix.add_mul, Matrix.add_mul]
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.one_mul, Matrix.mul_one, smul_smul, Matrix.mul_assoc]
          rw [mul_comm γ⁻¹ γ]; abel_nf
    _ = 1 := by
          rw [mul_inv_cancel₀ hγ.ne', one_smul, hU, Matrix.mul_one, hdiag, Matrix.mul_zero,
            Matrix.zero_mul, add_zero]

/-- Vector-query corollary of `gingerMatrix_inv_eq_woodbury`:
`(gingerMatrix γ U σ)⁻¹ *ᵥ g = gingerDrT γ U σ g`. -/
theorem gingerMatrix_inv_mulVec_eq_gingerDrT {d τ : ℕ} {γ : ℝ} (hγ : 0 < γ)
    {U : Matrix (Fin d) (Fin τ) ℝ} (hU : Uᵀ * U = 1) {σ : Fin τ → ℝ} (hσ : ∀ i, 0 ≤ σ i)
    (g : Fin d → ℝ) : (gingerMatrix γ U σ)⁻¹ *ᵥ g = gingerDrT γ U σ g := by
  rw [gingerMatrix_inv_eq_woodbury hγ hU hσ, gingerDrTMatrix_mulVec]

/-- Agreement of `gingerDrTMatrix` with `Matrix.PosDef.woodbury_inv_eq_sub'` when `∀ i, 0 < σ i`. -/
theorem gingerMatrix_inv_eq_posDef_woodbury {d τ : ℕ} {γ : ℝ} (hγ : 0 < γ)
    {U : Matrix (Fin d) (Fin τ) ℝ} (hU : Uᵀ * U = 1) {σ : Fin τ → ℝ} (hσ : ∀ i, 0 < σ i) :
    let P : Matrix (Fin d) (Fin d) ℝ := γ • 1; let Q : Matrix (Fin τ) (Fin τ) ℝ := diagonal σ
    P⁻¹ - P⁻¹ * U * (Q⁻¹ + Uᴴ * P⁻¹ * U)⁻¹ * Uᴴ * P⁻¹ = gingerDrTMatrix γ U σ := by
  intro P Q
  have hwood := (Matrix.PosDef.one.smul hγ).woodbury_inv_eq_sub' (Matrix.PosDef.diagonal hσ) U
  rw [← hwood, show P + U * Q * Uᴴ = gingerMatrix γ U σ by
    simp [P, Q, gingerMatrix, gingerUndamped, conjTranspose_eq_transpose_of_trivial],
    gingerMatrix_inv_eq_woodbury hγ hU fun i ↦ (hσ i).le]

/-- For `0 < γ` and `0 ≤ σ i`, `0 ≤ gingerDiagK γ σ i`. -/
theorem gingerDiagK_nonneg {τ : ℕ} {γ : ℝ} (hγ : 0 < γ) {σ : Fin τ → ℝ} (hσ : ∀ i, 0 ≤ σ i)
    (i : Fin τ) : 0 ≤ gingerDiagK γ σ i :=
  div_nonneg (hσ i) (add_nonneg (sq_nonneg γ) (mul_nonneg hγ.le (hσ i)))

/-- For `0 < γ` and `0 ≤ σ i`, `gingerDiagK γ σ i < γ⁻¹`. -/
theorem gingerDiagK_lt_inv {τ : ℕ} {γ : ℝ} (hγ : 0 < γ) {σ : Fin τ → ℝ} (hσ : ∀ i, 0 ≤ σ i)
    (i : Fin τ) : gingerDiagK γ σ i < γ⁻¹ := by
  rw [gingerDiagK_def, div_lt_iff₀ (add_pos_of_pos_of_nonneg (sq_pos_of_pos hγ)
    (mul_nonneg hγ.le (hσ i)))]
  calc σ i < γ + σ i := by linarith
    _ = γ⁻¹ * (γ ^ 2 + γ * σ i) := by field_simp [hγ.ne']

/-- Left inverse `gingerSigmaOfK γ (gingerDiagK γ σ) i = σ i` when `0 < γ` and `0 ≤ σ i`. -/
theorem gingerSigmaOfK_gingerDiagK {τ : ℕ} {γ : ℝ} (hγ : 0 < γ) {σ : Fin τ → ℝ}
    (hσ : ∀ i, 0 ≤ σ i) (i : Fin τ) : gingerSigmaOfK γ (gingerDiagK γ σ) i = σ i := by
  have hsum : γ + σ i ≠ 0 := (add_pos_of_pos_of_nonneg hγ (hσ i)).ne'
  rw [gingerSigmaOfK_def, gingerDiagK_def, show γ ^ 2 + γ * σ i = γ * (γ + σ i) by ring,
    show 1 - γ * (σ i / (γ * (γ + σ i))) = γ / (γ + σ i) by field_simp [hγ.ne', hsum]; ring]
  field_simp [hγ.ne', hsum]

private lemma one_sub_mul_pos_of_lt_inv {γ k : ℝ} (hγ : 0 < γ) (hk : k < γ⁻¹) : 0 < 1 - γ * k := by
  linarith [(mul_lt_mul_of_pos_left hk hγ).trans_eq (mul_inv_cancel₀ hγ.ne')]

/-- Right inverse `gingerDiagK γ (gingerSigmaOfK γ k) i = k i` when `0 < γ` and `k i < γ⁻¹`. -/
theorem gingerDiagK_gingerSigmaOfK {τ : ℕ} {γ : ℝ} (hγ : 0 < γ) {k : Fin τ → ℝ}
    (hk : ∀ i, k i < γ⁻¹) (i : Fin τ) : gingerDiagK γ (gingerSigmaOfK γ k) i = k i := by
  have h1 := one_sub_mul_pos_of_lt_inv hγ (hk i)
  rw [gingerDiagK_def, gingerSigmaOfK_def, show γ ^ 2 + γ * (γ ^ 2 * k i / (1 - γ * k i)) =
    γ ^ 2 / (1 - γ * k i) by field_simp [h1.ne']; ring]
  field_simp [h1.ne', hγ.ne']

/-- Nonnegativity of `gingerSigmaOfK γ k i` when `0 < γ`, `0 ≤ k i`, and `k i < γ⁻¹`. -/
theorem gingerSigmaOfK_nonneg {τ : ℕ} {γ : ℝ} (hγ : 0 < γ) {k : Fin τ → ℝ}
    (hk0 : ∀ i, 0 ≤ k i) (hk1 : ∀ i, k i < γ⁻¹) (i : Fin τ) : 0 ≤ gingerSigmaOfK γ k i :=
  div_nonneg (mul_nonneg (sq_nonneg γ) (hk0 i)) (one_sub_mul_pos_of_lt_inv hγ (hk1 i)).le

/-- Order equivalence on `[0, ∞)`: `gingerDiagK γ σ i ≤ gingerDiagK γ σ j ↔ σ i ≤ σ j`. -/
theorem gingerDiagK_le_iff {τ : ℕ} {γ : ℝ} (hγ : 0 < γ) {σ : Fin τ → ℝ} (hσ : ∀ i, 0 ≤ σ i)
    (i j : Fin τ) : gingerDiagK γ σ i ≤ gingerDiagK γ σ j ↔ σ i ≤ σ j := by
  rw [gingerDiagK_def, gingerDiagK_def, div_le_div_iff₀
    (add_pos_of_pos_of_nonneg (sq_pos_of_pos hγ) (mul_nonneg hγ.le (hσ i)))
    (add_pos_of_pos_of_nonneg (sq_pos_of_pos hγ) (mul_nonneg hγ.le (hσ j)))]
  have hsq : 0 < γ ^ 2 := sq_pos_of_pos hγ; constructor <;> intro h <;> nlinarith

/-- Pointwise monotonicity of `s ↦ s / (γ^2 + γ * s)` on `[0, ∞)`. -/
theorem gingerDiagK_mono {γ s₁ s₂ : ℝ} (hγ : 0 < γ) (hs₁ : 0 ≤ s₁) (hle : s₁ ≤ s₂) :
    s₁ / (γ ^ 2 + γ * s₁) ≤ s₂ / (γ ^ 2 + γ * s₂) := (gingerDiagK_le_iff hγ (σ := ![s₁, s₂])
    (fun i ↦ by fin_cases i; exacts [hs₁, hs₁.trans hle]) 0 1).mpr hle

/-- Order equivalence for `gingerSigmaOfK`: on `(-∞, γ⁻¹)`,
`gingerSigmaOfK γ k i ≤ gingerSigmaOfK γ k j ↔ k i ≤ k j`. -/
theorem gingerSigmaOfK_le_iff {τ : ℕ} {γ : ℝ} (hγ : 0 < γ) {k : Fin τ → ℝ}
    (hk : ∀ i, k i < γ⁻¹) (i j : Fin τ) :
    gingerSigmaOfK γ k i ≤ gingerSigmaOfK γ k j ↔ k i ≤ k j := by
  rw [gingerSigmaOfK_def, gingerSigmaOfK_def,
    div_le_div_iff₀ (one_sub_mul_pos_of_lt_inv hγ (hk i)) (one_sub_mul_pos_of_lt_inv hγ (hk j))]
  have hsq : 0 < γ ^ 2 := sq_pos_of_pos hγ; constructor <;> intro h <;> nlinarith

/-- Pointwise monotonicity of `k ↦ γ^2 * k / (1 - γ * k)` on `(-∞, γ⁻¹)`. -/
theorem gingerSigmaOfK_mono_on {γ k₁ k₂ : ℝ} (hγ : 0 < γ) (hk₂ : k₂ < γ⁻¹) (hle : k₁ ≤ k₂) :
    γ ^ 2 * k₁ / (1 - γ * k₁) ≤ γ ^ 2 * k₂ / (1 - γ * k₂) :=
  (gingerSigmaOfK_le_iff hγ (k := ![k₁, k₂])
    (fun i ↦ by fin_cases i; exacts [hle.trans_lt hk₂, hk₂]) 0 1).mpr hle

/-- `gingerDiagK γ` preserves `Antitone` ordering on nonnegative vectors. -/
theorem gingerDiagK_antitone {τ : ℕ} {γ : ℝ} (hγ : 0 < γ) {σ : Fin τ → ℝ}
    (hσ : ∀ i, 0 ≤ σ i) (hanti : Antitone σ) : Antitone (gingerDiagK γ σ) :=
  fun i j hij ↦ (gingerDiagK_le_iff hγ hσ j i).mpr (hanti hij)

/-- `gingerSigmaOfK γ` preserves `Antitone` ordering on vectors bounded strictly below `γ⁻¹`. -/
theorem gingerSigmaOfK_antitone {τ : ℕ} {γ : ℝ} (hγ : 0 < γ) {k : Fin τ → ℝ}
    (hk : ∀ i, k i < γ⁻¹) (hanti : Antitone k) : Antitone (gingerSigmaOfK γ k) :=
  fun i j hij ↦ (gingerSigmaOfK_le_iff hγ hk j i).mpr (hanti hij)

end CoreOperators

/-! ### 2. Corrected Sherman–Morrison EMA Inverse and Complement Bounds -/

section ShermanMorrisonEMA

/-- Corrected Sherman–Morrison rank-1 step coefficient `(α⁻¹ - 1) / (α + (1 - α) * (h ⬝ᵥ g))`. -/
def gingerBeta {d : ℕ} (α : ℝ) (h g : Fin d → ℝ) : ℝ := (α⁻¹ - 1) / (α + (1 - α) * (h ⬝ᵥ g))
/-- Definitional unfolding of `gingerBeta`. -/
theorem gingerBeta_def {d : ℕ} (α : ℝ) (h g : Fin d → ℝ) :
    gingerBeta α h g = (α⁻¹ - 1) / (α + (1 - α) * (h ⬝ᵥ g)) := rfl

/-- Complement matrix `U * diagonal (α⁻¹ * K_{γ/α}) * Uᵀ + β • (h ⊗ h)` subtracted from
`γ⁻¹ • 1` in the exact EMA inverse update. -/
def gingerIdealComplement {d τ : ℕ} (γ α : ℝ) (U : Matrix (Fin d) (Fin τ) ℝ)
    (σ : Fin τ → ℝ) (g : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  let h := gingerDrT (γ / α) U σ g
  U * diagonal (fun i ↦ α⁻¹ * gingerDiagK (γ / α) σ i) * Uᵀ + gingerBeta α h g • vecMulVec h h
/-- Definitional unfolding of `gingerIdealComplement`. -/
theorem gingerIdealComplement_def {d τ : ℕ} (γ α : ℝ) (U : Matrix (Fin d) (Fin τ) ℝ)
    (σ : Fin τ → ℝ) (g : Fin d → ℝ) :
    gingerIdealComplement γ α U σ g = let h := gingerDrT (γ / α) U σ g
      U * diagonal (fun i ↦ α⁻¹ * gingerDiagK (γ / α) σ i) * Uᵀ +
        gingerBeta α h g • vecMulVec h h := rfl
/-- `gingerIdealComplement` is always symmetric (`IsHermitian`). -/
theorem gingerIdealComplement_isHermitian {d τ : ℕ} (γ α : ℝ) (U : Matrix (Fin d) (Fin τ) ℝ)
    (σ : Fin τ → ℝ) (g : Fin d → ℝ) : (gingerIdealComplement γ α U σ g).IsHermitian :=
  (isHermitian_mul_diag_transpose U _).add
    (by rw [IsHermitian]; ext i j; simp [vecMulVec_apply, mul_comm])

/-- Ideal (untruncated) inverse EMA curvature matrix `γ⁻¹ • 1 - gingerIdealComplement γ α U σ g`. -/
def gingerIdealInv {d τ : ℕ} (γ α : ℝ) (U : Matrix (Fin d) (Fin τ) ℝ) (σ : Fin τ → ℝ)
    (g : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  γ⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) - gingerIdealComplement γ α U σ g
/-- Definitional unfolding of `gingerIdealInv`. -/
theorem gingerIdealInv_def {d τ : ℕ} (γ α : ℝ) (U : Matrix (Fin d) (Fin τ) ℝ) (σ : Fin τ → ℝ)
    (g : Fin d → ℝ) : gingerIdealInv γ α U σ g =
      γ⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) - gingerIdealComplement γ α U σ g := rfl

private lemma dotProduct_gingerDrT_nonneg {d τ : ℕ} {γ α : ℝ} (hγ : 0 < γ) (hα₀ : 0 < α)
    {U : Matrix (Fin d) (Fin τ) ℝ} (hU : Uᵀ * U = 1) {σ : Fin τ → ℝ} (hσ : ∀ i, 0 ≤ σ i)
    (g : Fin d → ℝ) : 0 ≤ gingerDrT (γ / α) U σ g ⬝ᵥ g := by
  have hinv_psd := (gingerMatrix_posDef (div_pos hγ hα₀) U hσ).inv.posSemidef
  rw [← gingerMatrix_inv_mulVec_eq_gingerDrT (div_pos hγ hα₀) hU hσ g, dotProduct_comm]
  simpa only [star_trivial] using hinv_psd.dotProduct_mulVec_nonneg g

/-- Positivity of `α + (1 - α) * (h ⬝ᵥ g)` for `0 < α < 1`, `0 < γ`, `Uᵀ * U = 1`, `0 ≤ σ`. -/
theorem gingerBeta_denom_pos {d τ : ℕ} {γ α : ℝ} (hγ : 0 < γ) (hα₀ : 0 < α) (hα₁ : α < 1)
    {U : Matrix (Fin d) (Fin τ) ℝ} (hU : Uᵀ * U = 1) {σ : Fin τ → ℝ} (hσ : ∀ i, 0 ≤ σ i)
    (g : Fin d → ℝ) : 0 < α + (1 - α) * (gingerDrT (γ / α) U σ g ⬝ᵥ g) := by
  linarith [mul_nonneg (sub_nonneg.mpr hα₁.le) (dotProduct_gingerDrT_nonneg hγ hα₀ hU hσ g)]
/-- Strict positivity of `gingerBeta` for `0 < α < 1`, `0 < γ`, `Uᵀ * U = 1`, `∀ i, 0 ≤ σ i`. -/
theorem gingerBeta_pos {d τ : ℕ} {γ α : ℝ} (hγ : 0 < γ) (hα₀ : 0 < α) (hα₁ : α < 1)
    {U : Matrix (Fin d) (Fin τ) ℝ} (hU : Uᵀ * U = 1) {σ : Fin τ → ℝ} (hσ : ∀ i, 0 ≤ σ i)
    (g : Fin d → ℝ) : 0 < gingerBeta α (gingerDrT (γ / α) U σ g) g :=
  div_pos (sub_pos.mpr (one_lt_inv₀ hα₀ |>.mpr hα₁)) (gingerBeta_denom_pos hγ hα₀ hα₁ hU hσ g)
/-- Nonnegativity of `gingerBeta` for `0 < α < 1`, `0 < γ`, `Uᵀ * U = 1`, `∀ i, 0 ≤ σ i`. -/
theorem gingerBeta_nonneg {d τ : ℕ} {γ α : ℝ} (hγ : 0 < γ) (hα₀ : 0 < α) (hα₁ : α < 1)
    {U : Matrix (Fin d) (Fin τ) ℝ} (hU : Uᵀ * U = 1) {σ : Fin τ → ℝ} (hσ : ∀ i, 0 ≤ σ i)
    (g : Fin d → ℝ) : 0 ≤ gingerBeta α (gingerDrT (γ / α) U σ g) g :=
  (gingerBeta_pos hγ hα₀ hα₁ hU hσ g).le

/-- **Exact Sherman–Morrison EMA inverse identity**:
`(γ • 1 + α • gingerUndamped U σ + (1 - α) • vecMulVec g g)⁻¹ = gingerIdealInv γ α U σ g`. -/
theorem gingerIdealInv_eq_inv_ema {d τ : ℕ} {γ α : ℝ} (hγ : 0 < γ) (hα₀ : 0 < α) (hα₁ : α < 1)
    {U : Matrix (Fin d) (Fin τ) ℝ} (hU : Uᵀ * U = 1) {σ : Fin τ → ℝ} (hσ : ∀ i, 0 ≤ σ i)
    (g : Fin d → ℝ) : (γ • (1 : Matrix (Fin d) (Fin d) ℝ) + α • gingerUndamped U σ +
        (1 - α) • vecMulVec g g)⁻¹ = gingerIdealInv γ α U σ g := by
  set M := gingerMatrix (γ / α) U σ; have hM := gingerMatrix_posDef (div_pos hγ hα₀) U hσ
  set P := α • M
  have hP_eq : P = γ • (1 : Matrix (Fin d) (Fin d) ℝ) + α • gingerUndamped U σ := by
    simp only [P, M, gingerMatrix, smul_add, smul_smul, mul_div_cancel₀ _ hα₀.ne']
  have hP : P.PosDef := hM.smul hα₀; have hP_inv : P⁻¹ = α⁻¹ • M⁻¹ := by
    let _ : Invertible α := invertibleOfNonzero hα₀.ne'
    simpa [P, invOf_eq_inv] using Matrix.inv_smul M α ((isUnit_iff_isUnit_det M).mp hM.isUnit)
  have hM_inv := gingerMatrix_inv_eq_woodbury (div_pos hγ hα₀) hU hσ
  have hP_inv_exp : P⁻¹ = γ⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) -
      U * diagonal (fun i ↦ α⁻¹ * gingerDiagK (γ / α) σ i) * Uᵀ := by
    rw [hP_inv, hM_inv, gingerDrTMatrix_def, smul_sub, smul_smul, inv_div,
      show α⁻¹ * (α / γ) = γ⁻¹ by field_simp [hα₀.ne'], ← Matrix.smul_mul, ← Matrix.mul_smul,
      ← diagonal_smul]; rfl
  set h := gingerDrT (γ / α) U σ g
  have hP_mul : P⁻¹ *ᵥ g = α⁻¹ • h := by rw [hP_inv, smul_mulVec, hM_inv, gingerDrTMatrix_mulVec]
  have hP_vecMul : g ᵥ* P⁻¹ = α⁻¹ • h := by
    rw [← mulVec_transpose, ← conjTranspose_eq_transpose_of_trivial, hP.inv.isHermitian.eq, hP_mul]
  have hden_pos := gingerBeta_denom_pos hγ hα₀ hα₁ hU hσ g
  have hden : 1 + (1 - α) * (g ⬝ᵥ (P⁻¹ *ᵥ g)) ≠ 0 := by
    rw [hP_mul, dotProduct_smul, smul_eq_mul, dotProduct_comm g h,
      show 1 + (1 - α) * (α⁻¹ * (h ⬝ᵥ g)) = (α + (1 - α) * (h ⬝ᵥ g)) / α by
        field_simp [hα₀.ne']]; exact (div_pos hden_pos hα₀).ne'
  rw [← hP_eq, sherman_morrison_inv_add_smul_vecMulVec hP.isUnit (1 - α) hden,
    hP_mul, hP_vecMul, hP_inv_exp, gingerIdealInv_def, gingerIdealComplement_def,
    show ((1 - α) / (1 + (1 - α) * (g ⬝ᵥ (α⁻¹ • h)))) • vecMulVec (α⁻¹ • h) (α⁻¹ • h) =
        gingerBeta α h g • vecMulVec h h by
      rw [vecMulVec_smul, smul_vecMulVec, smul_smul, smul_smul, dotProduct_smul, smul_eq_mul,
        dotProduct_comm g h, gingerBeta_def]; congr 1; field_simp [hα₀.ne', hden_pos.ne'], sub_sub]

/-- Positive semidefiniteness of `gingerIdealComplement`: `0 ⪯ S_t`. -/
theorem gingerIdealComplement_posSemidef {d τ : ℕ} {γ α : ℝ} (hγ : 0 < γ) (hα₀ : 0 < α)
    (hα₁ : α < 1) {U : Matrix (Fin d) (Fin τ) ℝ} (hU : Uᵀ * U = 1) {σ : Fin τ → ℝ}
    (hσ : ∀ i, 0 ≤ σ i) (g : Fin d → ℝ) : (gingerIdealComplement γ α U σ g).PosSemidef := by
  rw [gingerIdealComplement_def]; have hk : ∀ i, 0 ≤ α⁻¹ * gingerDiagK (γ / α) σ i := fun i ↦
    mul_nonneg (inv_nonneg.mpr hα₀.le) (gingerDiagK_nonneg (div_pos hγ hα₀) hσ i)
  have hvv : (vecMulVec (gingerDrT (γ / α) U σ g) (gingerDrT (γ / α) U σ g)).PosSemidef := by
    simpa using posSemidef_vecMulVec_self_star (gingerDrT (γ / α) U σ g)
  refine PosSemidef.add ?_ (hvv.smul (gingerBeta_nonneg hγ hα₀ hα₁ hU hσ g))
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (PosSemidef.diagonal hk).mul_mul_conjTranspose_same U

/-- Strict upper Loewner bound `S_t ≺ γ⁻¹ I`, i.e., `(γ⁻¹ • 1 - gingerIdealComplement).PosDef`. -/
theorem inv_smul_one_sub_gingerIdealComplement_posDef {d τ : ℕ} {γ α : ℝ} (hγ : 0 < γ)
    (hα₀ : 0 < α) (hα₁ : α < 1) {U : Matrix (Fin d) (Fin τ) ℝ} (hU : Uᵀ * U = 1)
    {σ : Fin τ → ℝ} (hσ : ∀ i, 0 ≤ σ i) (g : Fin d → ℝ) :
    (γ⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) - gingerIdealComplement γ α U σ g).PosDef := by
  rw [← gingerIdealInv_def, ← gingerIdealInv_eq_inv_ema hγ hα₀ hα₁ hU hσ g]
  have hvv : (vecMulVec g g).PosSemidef := by simpa using posSemidef_vecMulVec_self_star g
  exact (((Matrix.PosDef.one.smul hγ).add_posSemidef
    ((gingerUndamped_posSemidef U hσ).smul hα₀.le)).add_posSemidef
      (hvv.smul (sub_nonneg.mpr hα₁.le))).inv

/-- All sorted eigenvalues of `gingerIdealComplement` are nonnegative. -/
theorem eigenvalues₀_gingerIdealComplement_nonneg {d τ : ℕ} {γ α : ℝ} (hγ : 0 < γ)
    (hα₀ : 0 < α) (hα₁ : α < 1) {U : Matrix (Fin d) (Fin τ) ℝ} (hU : Uᵀ * U = 1)
    {σ : Fin τ → ℝ} (hσ : ∀ i, 0 ≤ σ i) (g : Fin d → ℝ) (i : Fin (Fintype.card (Fin d))) :
    0 ≤ (gingerIdealComplement_isHermitian γ α U σ g).eigenvalues₀ i :=
  (gingerIdealComplement_posSemidef hγ hα₀ hα₁ hU hσ g).eigenvalues₀_nonneg i

/-- All sorted eigenvalues of `gingerIdealComplement` are strictly less than `γ⁻¹`. -/
theorem eigenvalues₀_gingerIdealComplement_lt {d τ : ℕ} {γ α : ℝ} (hγ : 0 < γ) (hα₀ : 0 < α)
    (hα₁ : α < 1) {U : Matrix (Fin d) (Fin τ) ℝ} (hU : Uᵀ * U = 1) {σ : Fin τ → ℝ}
    (hσ : ∀ i, 0 ≤ σ i) (g : Fin d → ℝ) (i : Fin (Fintype.card (Fin d))) :
    (gingerIdealComplement_isHermitian γ α U σ g).eigenvalues₀ i < γ⁻¹ := by
  set S := gingerIdealComplement γ α U σ g; have hSH := gingerIdealComplement_isHermitian γ α U σ g
  set b := (isSymmetric_toEuclideanLin_iff.mpr hSH).eigenvectorBasis finrank_euclideanSpace
  have hpos := (inv_smul_one_sub_gingerIdealComplement_posDef hγ hα₀ hα₁ hU hσ g).re_dotProduct_pos
    (x := (b i).ofLp) fun hx ↦ by
      have h1 := b.orthonormal.1 i
      rw [show b i = 0 from PiLp.ext fun j ↦ congrFun hx j, norm_zero] at h1; norm_num at h1
  rw [isHermitian_eigenbasis_quad_sub hSH γ⁻¹ i] at hpos; simp only [RCLike.re_to_real] at hpos
  linarith

end ShermanMorrisonEMA

/-! ### 3. Eckart–Young Optimality for PSD Top-`τ` Eigen-Truncations -/

section EckartYoungOptimality

/-- For a PSD `S : Matrix (Fin d) (Fin d) ℝ`, operator singular values equal `eigenvalues₀`. -/
theorem posSemidef_singularValues_eq_eigenvalues₀ {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) (j : Fin (Fintype.card (Fin d))) :
    (toEuclideanLin S).singularValues j = hS.isHermitian.eigenvalues₀ j := by
  have hT := isSymmetric_toEuclideanLin_iff.mpr hS.isHermitian
  set b := hT.eigenvectorBasis finrank_euclideanSpace
  have heig : ∀ k : Fin (Fintype.card (Fin d)),
      (LinearMap.adjoint (toEuclideanLin S) ∘ₗ toEuclideanLin S) (b k) =
        ((hS.isHermitian.eigenvalues₀ k ^ 2 : ℝ) : ℝ) • b k := fun k ↦ by
    rw [← toEuclideanLin_conjTranspose_eq_adjoint, hS.isHermitian.eq, LinearMap.comp_apply,
      hT.apply_eigenvectorBasis finrank_euclideanSpace k, map_smul,
      hT.apply_eigenvectorBasis finrank_euclideanSpace k, smul_smul, sq]; rfl
  have hanti : Antitone (fun k ↦ hS.isHermitian.eigenvalues₀ k ^ 2) := fun a b hab ↦
    pow_le_pow_left₀ (hS.eigenvalues₀_nonneg b) (hS.isHermitian.eigenvalues₀_antitone hab) 2
  exact (sq_eq_sq₀ ((toEuclideanLin S).singularValues_nonneg _) (hS.eigenvalues₀_nonneg j)).mp
    ((toEuclideanLin S).sq_singularValues_eq_of_adjoint_comp_self_eigenbasis b hanti heig j)

/-- Singular values of a PSD matrix `S` at arbitrary index `k : ℕ`. -/
theorem posSemidef_singularValues_nat {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    (k : ℕ) : (toEuclideanLin S).singularValues k =
      if hk : k < d then hS.isHermitian.eigenvalues₀ ⟨k, by rw [Fintype.card_fin]; exact hk⟩
      else 0 := by
  split_ifs with hk
  · simpa using posSemidef_singularValues_eq_eigenvalues₀ hS ⟨k, by rw [Fintype.card_fin]; exact hk⟩
  · exact (toEuclideanLin S).singularValues_of_finrank_le
      (by rw [finrank_euclideanSpace_fin]; exact le_of_not_gt hk)

/-- Algebraic error reduction between the ideal EMA inverse and a candidate Ginger inverse. -/
theorem gingerIdealInv_sub_gingerMatrix_inv {d τ : ℕ} {γ α : ℝ} (hγ : 0 < γ)
    (U : Matrix (Fin d) (Fin τ) ℝ) (σ : Fin τ → ℝ) (g : Fin d → ℝ)
    {U' : Matrix (Fin d) (Fin τ) ℝ} (hU' : U'ᵀ * U' = 1) {σ' : Fin τ → ℝ} (hσ' : ∀ i, 0 ≤ σ' i) :
    gingerIdealInv γ α U σ g - (gingerMatrix γ U' σ')⁻¹ =
      -(gingerIdealComplement γ α U σ g - U' * diagonal (gingerDiagK γ σ') * U'ᵀ) := by
  rw [gingerIdealInv_def, gingerMatrix_inv_eq_woodbury hγ hU' hσ', gingerDrTMatrix_def]; abel
open scoped Matrix.Norms.L2Operator in
/-- `L2Operator` norm equivalence between inverse error and complement low-rank error. -/
theorem l2_opNorm_gingerIdealInv_sub_inv_eq {d τ : ℕ} {γ α : ℝ} (hγ : 0 < γ)
    (U : Matrix (Fin d) (Fin τ) ℝ) (σ : Fin τ → ℝ) (g : Fin d → ℝ)
    {U' : Matrix (Fin d) (Fin τ) ℝ} (hU' : U'ᵀ * U' = 1) {σ' : Fin τ → ℝ} (hσ' : ∀ i, 0 ≤ σ' i) :
    ‖gingerIdealInv γ α U σ g - (gingerMatrix γ U' σ')⁻¹‖ =
      ‖gingerIdealComplement γ α U σ g - U' * diagonal (gingerDiagK γ σ') * U'ᵀ‖ := by
  rw [gingerIdealInv_sub_gingerMatrix_inv hγ U σ g hU' hσ', norm_neg]
open scoped Matrix.Norms.Frobenius in
/-- `Frobenius` norm equivalence between inverse error and complement low-rank error. -/
theorem frobenius_norm_gingerIdealInv_sub_inv_eq {d τ : ℕ} {γ α : ℝ} (hγ : 0 < γ)
    (U : Matrix (Fin d) (Fin τ) ℝ) (σ : Fin τ → ℝ) (g : Fin d → ℝ)
    {U' : Matrix (Fin d) (Fin τ) ℝ} (hU' : U'ᵀ * U' = 1) {σ' : Fin τ → ℝ} (hσ' : ∀ i, 0 ≤ σ' i) :
    ‖gingerIdealInv γ α U σ g - (gingerMatrix γ U' σ')⁻¹‖ =
      ‖gingerIdealComplement γ α U σ g - U' * diagonal (gingerDiagK γ σ') * U'ᵀ‖ := by
  rw [gingerIdealInv_sub_gingerMatrix_inv hγ U σ g hU' hσ', norm_neg]
/-- Any factorized matrix `U * diagonal k * Uᵀ` (`U : Matrix (Fin d) (Fin τ) ℝ`) has rank `≤ τ`. -/
theorem rank_mul_diagonal_transpose_le {d τ : ℕ} (U : Matrix (Fin d) (Fin τ) ℝ) (k : Fin τ → ℝ) :
    (U * diagonal k * Uᵀ).rank ≤ τ := (Matrix.rank_mul_le_left _ _).trans
    ((Matrix.rank_mul_le_left _ _).trans (U.rank_le_card_width.trans_eq (Fintype.card_fin τ)))

private lemma antitone_eq_of_card_filter_eq {m : ℕ} {f g : Fin m → ℝ} (hf : Antitone f)
    (hg : Antitone g) (hcard : ∀ r : ℝ, (Finset.univ.filter fun i : Fin m ↦ f i = r).card =
      (Finset.univ.filter fun i : Fin m ↦ g i = r).card) : f = g := by
  classical
  have hge (c : ℝ) : (Finset.univ.filter fun i : Fin m ↦ c ≤ f i).card =
      (Finset.univ.filter fun i : Fin m ↦ c ≤ g i).card := by
    let R := (Finset.univ.image f ∪ Finset.univ.image g).filter (fun r ↦ c ≤ r)
    have hsum (φ : Fin m → ℝ) (hφ : ∀ i, φ i ∈ Finset.univ.image f ∪ Finset.univ.image g) :
        (Finset.univ.filter fun i : Fin m ↦ c ≤ φ i).card =
          ∑ r ∈ R, (Finset.univ.filter fun i : Fin m ↦ φ i = r).card := by
      rw [Finset.card_eq_sum_card_fiberwise fun i hi ↦
        Finset.mem_filter.mpr ⟨hφ i, (Finset.mem_filter.mp hi).2⟩]
      refine Finset.sum_congr rfl fun r hr ↦ congrArg Finset.card (Finset.ext fun i ↦ ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ (Finset.mem_filter.mp hr).2, h⟩⟩
    rw [hsum f (fun i ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))),
      hsum g (fun i ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))]
    exact Finset.sum_congr rfl fun r _ ↦ hcard r
  ext i; by_contra hne
  suffices hlt : ∀ {a b : Fin m → ℝ}, Antitone a → Antitone b → (∀ c,
      (Finset.univ.filter fun j : Fin m ↦ c ≤ a j).card =
        (Finset.univ.filter fun j : Fin m ↦ c ≤ b j).card) → a i < b i → False by
    rcases lt_or_gt_of_ne hne with h | h <;>
      [exact hlt hf hg hge h; exact hlt hg hf (fun c ↦ (hge c).symm) h]
  intro a b ha hb hcab hlt; have hsub1 : (Finset.univ.filter fun j : Fin m ↦ b i ≤ a j) ⊆
      Finset.univ.filter fun j : Fin m ↦ (j : ℕ) < i := fun j hj ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    by_contra hle; linarith [ha (Fin.le_def.mpr (Nat.le_of_not_lt hle))]
  have hsub2 : Finset.Iic i ⊆ Finset.univ.filter fun j : Fin m ↦ b i ≤ b j := fun j hj ↦ by
    simp only [Finset.mem_Iic, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hb hj
  have hci := ((Fin.card_Iic i).symm.trans_le (Finset.card_le_card hsub2)).trans_eq
    (hcab (b i)).symm |>.trans ((Finset.card_le_card hsub1).trans_eq Fin.card_filter_val_lt)
  omega

private lemma hermitian_spectral_decomposition {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (b : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m))) (δ : Fin m → ℝ)
    (hb : ∀ j : Fin m, A.toEuclideanLin (b j) = δ j • b j) :
    let U_b := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis.toMatrix b.toBasis
    U_bᵀ * U_b = 1 ∧ A * U_b = U_b * diagonal δ ∧ A = U_b * diagonal δ * U_bᵀ := by
  intro U_b
  have hU_mem := (EuclideanSpace.basisFun (Fin m) ℝ).toMatrix_orthonormalBasis_mem_unitary b
  have hU_mul : U_bᵀ * U_b = 1 := by
    simpa [U_b, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      mem_unitaryGroup_iff'.mp hU_mem
  have hAU : A * U_b = U_b * diagonal δ := by
    apply Matrix.toEuclideanLin.injective
    refine (EuclideanSpace.basisFun (Fin m) ℝ).toBasis.ext fun j ↦ ?_
    have hUcol : toEuclideanLin U_b (EuclideanSpace.basisFun (Fin m) ℝ j) = b j := by
      ext r; simp [U_b, toEuclideanLin, toLpLin_apply, Module.Basis.toMatrix_apply]
    have h1 : (toEuclideanLin (A * U_b)) ((EuclideanSpace.basisFun (Fin m) ℝ).toBasis j) =
        A.toEuclideanLin (b j) := by simp [toEuclideanLin, toLpLin_mul_same, ← hUcol]
    have h2 : (toEuclideanLin (U_b * diagonal δ))
        ((EuclideanSpace.basisFun (Fin m) ℝ).toBasis j) = δ j • b j := by
      rw [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]; change (toEuclideanLin U_b)
        ((toEuclideanLin (diagonal δ)) (EuclideanSpace.basisFun (Fin m) ℝ j)) = _
      rw [show (toEuclideanLin (diagonal δ)) (EuclideanSpace.basisFun (Fin m) ℝ j) =
        δ j • EuclideanSpace.basisFun (Fin m) ℝ j by ext r; simp [toEuclideanLin, toLpLin_apply],
        map_smul, hUcol]
    rw [h1, h2, hb j]
  exact ⟨hU_mul, hAU, calc A = A * 1 := (Matrix.mul_one A).symm
    _ = A * (U_b * U_bᵀ) := by
        simpa [U_b, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
          congrArg (A * ·) (mem_unitaryGroup_iff.mp hU_mem).symm
    _ = U_b * diagonal δ * U_bᵀ := by rw [← Matrix.mul_assoc, hAU]⟩

private lemma orthonormalCols_toLp {d m : ℕ} {U : Matrix (Fin d) (Fin m) ℝ} (hU : Uᵀ * U = 1) :
    Orthonormal ℝ (fun i ↦ WithLp.toLp 2 (fun r ↦ U r i)) := by
  rw [orthonormal_iff_ite]; intro i j
  simpa [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.one_apply, mul_comm] using congrFun (congrFun hU i) j

private lemma orthonormalCols_basis_extension {d m : ℕ} (hm : m ≤ d)
    {U_t : Matrix (Fin d) (Fin m) ℝ} (hU : U_tᵀ * U_t = 1) (w : OrthonormalBasis (Fin (d - m)) ℝ
      (Submodule.span ℝ (Set.range fun i : Fin m ↦ WithLp.toLp 2 (fun r ↦ U_t r i)))ᗮ) :
    let u : Fin m → EuclideanSpace ℝ (Fin d) := fun i ↦ WithLp.toLp 2 (fun r ↦ U_t r i)
    ∃ b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)),
      (∀ j : Fin d, b j = if hj : j.1 < m then u ⟨j.1, hj⟩
        else (w ⟨j.1 - m, by omega⟩ : EuclideanSpace ℝ (Fin d))) ∧
      (∀ (δ : Fin m → ℝ) (j : Fin d), (U_t * diagonal δ * U_tᵀ).toEuclideanLin (b j) =
        (if hj : j.1 < m then δ ⟨j.1, hj⟩ else 0) • b j) := by
  classical
  intro u; have hu := orthonormalCols_toLp hU; rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨EuclideanSpace.basisFun (Fin 0) ℝ, fun j ↦ Fin.elim0 j, fun _ j ↦ Fin.elim0 j⟩
  let _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩; let V₀ := Submodule.span ℝ (Set.range u)
  let v : Fin d → EuclideanSpace ℝ (Fin d) := fun j ↦
    if hj : j.1 < m then u ⟨j.1, hj⟩ else (w ⟨j.1 - m, by omega⟩ : EuclideanSpace ℝ (Fin d))
  have hv : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]; intro i j; dsimp only [v]
    by_cases hi : i.1 < m <;> by_cases hj : j.1 < m <;> simp only [hi, hj, ↓reduceDIte]
    · simpa [show (⟨i.1, hi⟩ : Fin m) = ⟨j.1, hj⟩ ↔ i = j by simp [Fin.ext_iff]] using
        orthonormal_iff_ite.mp hu ⟨i.1, hi⟩ ⟨j.1, hj⟩
    · simp [(Submodule.mem_orthogonal V₀ _).mp (w ⟨j.1 - m, by omega⟩).2 _
        (Submodule.subset_span ⟨⟨i.1, hi⟩, rfl⟩), show i ≠ j from fun h ↦ hj (h ▸ hi)]
    · rw [real_inner_comm, (Submodule.mem_orthogonal V₀ _).mp (w ⟨i.1 - m, by omega⟩).2 _
        (Submodule.subset_span ⟨⟨j.1, hj⟩, rfl⟩)]; simp [show i ≠ j from fun h ↦ hi (h ▸ hj)]
    · simpa [show (⟨i.1 - m, by omega⟩ : Fin (d - m)) = ⟨j.1 - m, by omega⟩ ↔ i = j by
        simp only [Fin.ext_iff]; omega] using
          orthonormal_iff_ite.mp w.orthonormal ⟨i.1 - m, by omega⟩ ⟨j.1 - m, by omega⟩
  let b0 := basisOfOrthonormalOfCardEqFinrank hv (by rw [finrank_euclideanSpace])
  have hb0 : ∀ k, b0 k = v k := fun k ↦ by simp [b0]
  let b := b0.toOrthonormalBasis (by rw [show (⇑b0) = v from funext hb0]; exact hv)
  have hb_apply : ∀ j, b j = v j := fun j ↦ by simp [b, hb0]
  have hUt_mul (x : EuclideanSpace ℝ (Fin d)) (i : Fin m) : (U_tᵀ *ᵥ x.ofLp) i = ⟪u i, x⟫_ℝ := by
    simp only [u, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  refine ⟨b, hb_apply, fun δ j ↦ ?_⟩; rw [hb_apply]; dsimp only [v]; split_ifs with hj
  · have hUtx : U_tᵀ *ᵥ (u ⟨j.1, hj⟩).ofLp = Pi.single ⟨j.1, hj⟩ 1 := by
      ext i; rw [hUt_mul _ i]; simpa [Pi.single_apply, eq_comm] using
        orthonormal_iff_ite.mp hu i ⟨j.1, hj⟩
    ext r; change ((U_t * diagonal δ * U_tᵀ) *ᵥ (u ⟨j.1, hj⟩).ofLp) r = _
    rw [show (U_t * diagonal δ * U_tᵀ) *ᵥ (u ⟨j.1, hj⟩).ofLp = δ ⟨j.1, hj⟩ • (u ⟨j.1, hj⟩).ofLp by
      rw [← mulVec_mulVec, ← mulVec_mulVec, hUtx]; ext a
      simp [u, Matrix.mulVec, dotProduct, diagonal, Pi.single_apply, mul_comm]]; rfl
  · have hUtx : U_tᵀ *ᵥ (w ⟨j.1 - m, by omega⟩ : EuclideanSpace ℝ (Fin d)).ofLp = 0 := by
      ext i; rw [hUt_mul _ i]; exact (Submodule.mem_orthogonal V₀ _).mp (w ⟨j.1 - m, by omega⟩).2 _
        (Submodule.subset_span ⟨i, rfl⟩)
    ext r; change ((U_t * diagonal δ * U_tᵀ) *ᵥ
      (w ⟨j.1 - m, by omega⟩ : EuclideanSpace ℝ (Fin d)).ofLp) r =
        ((0 : ℝ) • (w ⟨j.1 - m, by omega⟩ : EuclideanSpace ℝ (Fin d)).ofLp) r
    rw [show (U_t * diagonal δ * U_tᵀ) *ᵥ
        (w ⟨j.1 - m, by omega⟩ : EuclideanSpace ℝ (Fin d)).ofLp = 0 by
      rw [← mulVec_mulVec, ← mulVec_mulVec, hUtx, mulVec_zero, mulVec_zero],
      Pi.zero_apply, zero_smul, Pi.zero_apply]

private lemma psd_sub_topTrunc_eigenbasis {d τ : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) (hτ : τ ≤ d) {U_t : Matrix (Fin d) (Fin τ) ℝ} (hU : U_tᵀ * U_t = 1)
    {K_t : Fin τ → ℝ} (hK : ∀ (i : Fin τ) (hi : i.1 < Fintype.card (Fin d)),
      K_t i = hS.isHermitian.eigenvalues₀ ⟨i.1, hi⟩)
    (hEig : S * U_t = U_t * diagonal K_t) :
    ∃ b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)),
      ∀ j : Fin d, (S - U_t * diagonal K_t * U_tᵀ).toEuclideanLin (b j) =
        (if _ : j.1 < τ then (0 : ℝ)
          else hS.isHermitian.eigenvalues₀ ⟨j.1, by rw [Fintype.card_fin]; exact j.2⟩) • b j := by
  classical
  let u : Fin τ → EuclideanSpace ℝ (Fin d) := fun i ↦ WithLp.toLp 2 (fun r ↦ U_t r i)
  let V₀ := Submodule.span ℝ (Set.range u); have hV₀_perp_dim : Module.finrank ℝ V₀ᗮ = d - τ := by
    have hsum := Submodule.finrank_add_finrank_orthogonal V₀
    rw [finrank_span_eq_card (orthonormalCols_toLp hU).linearIndependent, Fintype.card_fin,
      finrank_euclideanSpace_fin] at hsum; omega
  have hSu (i : Fin τ) : S.toEuclideanLin (u i) = K_t i • u i := by
    ext r; have hmul := congrFun (congrFun hEig r) i; rw [Matrix.mul_diagonal] at hmul
    simpa [toEuclideanLin, toLpLin_apply, u, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      mul_comm] using hmul
  have hSV₀ : ∀ x ∈ V₀, S.toEuclideanLin x ∈ V₀ := fun x hx ↦ by
    refine Submodule.span_induction (p := fun y _ ↦ S.toEuclideanLin y ∈ V₀)
      (fun _ hy ↦ ?_) (by rw [map_zero]; exact Submodule.zero_mem _)
      (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
      (fun _ _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ _ ha) hx
    obtain ⟨i, rfl⟩ := hy; rw [hSu i]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hSsym := isSymmetric_toEuclideanLin_iff.mpr hS.isHermitian
  have hSV₀_perp : ∀ x ∈ V₀ᗮ, S.toEuclideanLin x ∈ V₀ᗮ := fun x hx y hy ↦ by
    rw [← hSsym y x]; exact (Submodule.mem_orthogonal V₀ x).mp hx _ (hSV₀ y hy)
  let T_perp : V₀ᗮ →ₗ[ℝ] V₀ᗮ := S.toEuclideanLin.restrict hSV₀_perp
  have hT_perp : T_perp.IsSymmetric := fun x y ↦ hSsym x.1 y.1
  let w := hT_perp.eigenvectorBasis hV₀_perp_dim; let μ := hT_perp.eigenvalues hV₀_perp_dim
  obtain ⟨b, hb_apply, hproj_all⟩ := orthonormalCols_basis_extension hτ hU w
  let ν : Fin d → ℝ := fun j ↦ if hj : j.1 < τ then K_t ⟨j.1, hj⟩ else μ ⟨j.1 - τ, by omega⟩
  have hSb (j : Fin d) : S.toEuclideanLin (b j) = ν j • b j := by
    rw [hb_apply]; dsimp only [ν]; split_ifs with hj
    · exact hSu ⟨j.1, hj⟩
    · exact congrArg Subtype.val (hT_perp.apply_eigenvectorBasis hV₀_perp_dim ⟨j.1 - τ, by omega⟩)
  let π := Tuple.sortDesc ν; have heig_eq : hSsym.eigenvalues finrank_euclideanSpace_fin = ν ∘ π :=
    hSsym.eigenvalues_eq_of_eigenbasis finrank_euclideanSpace_fin (b.reindex π.symm)
      (Tuple.antitone_sortDesc ν) fun j ↦ by simpa [OrthonormalBasis.reindex_apply] using hSb (π j)
  let eig : Fin d → ℝ := hSsym.eigenvalues finrank_euclideanSpace_fin
  have heig_val (j : Fin d) :
      eig j = hS.isHermitian.eigenvalues₀ ⟨j.1, by rw [Fintype.card_fin]; exact j.2⟩ :=
    (Fin.ext rfl : Fin.cast (Fintype.card_fin d).symm j =
      ⟨j.1, by rw [Fintype.card_fin]; exact j.2⟩) ▸
      hSsym.eigenvalues_cast finrank_euclideanSpace_fin finrank_euclideanSpace
        (Fintype.card_fin d).symm j
  have hcard_tail (r : ℝ) : (Finset.univ.filter fun k : Fin (d - τ) ↦ μ k = r).card =
      (Finset.univ.filter fun k : Fin (d - τ) ↦ eig ⟨τ + k.1, by omega⟩ = r).card := by
    let e := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hτ))
    have hsplit (φ : Fin d → ℝ) : (Finset.univ.filter fun j : Fin d ↦ φ j = r).card =
        (Finset.univ.filter fun i : Fin τ ↦ φ ⟨i.1, by omega⟩ = r).card +
          (Finset.univ.filter fun k : Fin (d - τ) ↦ φ ⟨τ + k.1, by omega⟩ = r).card := by
      simp_rw [Finset.card_filter]
      rw [← Equiv.sum_comp e (fun j : Fin d ↦ if φ j = r then (1 : ℕ) else 0),
        Fintype.sum_sum_type]
      simp [e, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.castAdd, Fin.natAdd]; rfl
    have hbij : (Finset.univ.filter fun j : Fin d ↦ ν j = r).card =
        (Finset.univ.filter fun j : Fin d ↦ eig j = r).card := by
      rw [show (Finset.univ.filter fun j : Fin d ↦ eig j = r) =
          Finset.univ.filter fun j : Fin d ↦ (ν ∘ π) j = r by simp only [eig, heig_eq]]
      exact (Finset.card_bij (fun j _ ↦ π j) (fun _ hj ↦ by simpa [Finset.mem_filter] using hj)
        (fun _ _ _ _ h ↦ π.injective h)
        (fun j hj ↦ ⟨π.symm j, by simpa [Finset.mem_filter] using hj, by simp⟩)).symm
    have hhead : (Finset.univ.filter fun i : Fin τ ↦ ν ⟨i.1, by omega⟩ = r).card =
        (Finset.univ.filter fun i : Fin τ ↦ eig ⟨i.1, by omega⟩ = r).card := by
      congr 1; ext i; simp [ν, heig_val, hK i (by rw [Fintype.card_fin]; omega)]
    rw [hsplit ν, hsplit eig, hhead,
      show (Finset.univ.filter fun k : Fin (d - τ) ↦ ν ⟨τ + k.1, by omega⟩ = r) =
        Finset.univ.filter fun k : Fin (d - τ) ↦ μ k = r by ext k; simp [ν]] at hbij; omega
  have hμ_eq : μ = fun k : Fin (d - τ) ↦ eig ⟨τ + k.1, by omega⟩ :=
    antitone_eq_of_card_filter_eq (hT_perp.eigenvalues_antitone hV₀_perp_dim)
      (fun a b hab ↦ hSsym.eigenvalues_antitone finrank_euclideanSpace_fin
        (Fin.le_def.mpr (by have := Fin.le_def.mp hab; simp only; omega))) hcard_tail
  refine ⟨b, fun j ↦ ?_⟩; rw [map_sub, LinearMap.sub_apply, hSb j, hproj_all K_t j]
  split_ifs with hj
  · simp [ν, hj]
  · have h1 : ν j = eig j := by
      rw [show ν j = μ ⟨j.1 - τ, by have := j.2; omega⟩ by simp [ν, hj], hμ_eq]
      exact congrArg eig (by have := j.2; ext; dsimp; omega)
    rw [h1, heig_val, zero_smul, sub_zero]

open scoped Matrix.Norms.L2Operator in
/-- **Exact spectral error of any top-`τ` eigen-truncation** of a PSD matrix `S`. -/
theorem l2_opNorm_posSemidef_sub_topTrunc {d τ : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) (hτ : τ ≤ d) {U_t : Matrix (Fin d) (Fin τ) ℝ} (hU : U_tᵀ * U_t = 1)
    {K_t : Fin τ → ℝ} (hK : ∀ (i : Fin τ) (hi : i.1 < Fintype.card (Fin d)),
      K_t i = hS.isHermitian.eigenvalues₀ ⟨i.1, hi⟩)
    (hEig : S * U_t = U_t * diagonal K_t) : ‖S - U_t * diagonal K_t * U_tᵀ‖ =
      if h : τ < d then hS.isHermitian.eigenvalues₀ ⟨τ, by rw [Fintype.card_fin]; exact h⟩
      else 0 := by
  obtain ⟨b, hb⟩ := psd_sub_topTrunc_eigenbasis hS hτ hU hK hEig
  set A := S - U_t * diagonal K_t * U_tᵀ
  set M := if h : τ < d then hS.isHermitian.eigenvalues₀ ⟨τ, by rw [Fintype.card_fin]; exact h⟩
    else 0
  have hM : 0 ≤ M := by
    dsimp only [M]; split_ifs with h <;> [exact hS.eigenvalues₀_nonneg _; exact le_rfl]
  let δ : Fin d → ℝ := fun j ↦ if _ : j.1 < τ then 0
    else hS.isHermitian.eigenvalues₀ ⟨j.1, by rw [Fintype.card_fin]; exact j.2⟩
  have hδ (j : Fin d) : 0 ≤ δ j ∧ δ j ≤ M := by
    dsimp only [δ, M]; split_ifs with hj hτd hτd
    · exact ⟨le_rfl, hS.eigenvalues₀_nonneg _⟩
    · exact ⟨le_rfl, le_rfl⟩
    · exact ⟨hS.eigenvalues₀_nonneg _,
        hS.isHermitian.eigenvalues₀_antitone (by simpa [Fin.le_def] using Nat.le_of_not_lt hj)⟩
    · omega
  refine le_antisymm ?_ ?_
  · rw [Matrix.l2_opNorm_def]; refine ContinuousLinearMap.opNorm_le_bound _ hM fun x ↦ ?_
    have hsq : ‖A.toEuclideanLin x‖ ^ 2 ≤ (M * ‖x‖) ^ 2 := by
      rw [LinearMap.sq_norm_apply_eq_sum_of_eigenbasis A.toEuclideanLin b hb x, mul_pow,
        ← show ∑ j : Fin d, ‖b.repr x j‖ ^ 2 = ‖x‖ ^ 2 by
          simpa only [b.repr_apply_apply] using b.sum_sq_norm_inner_right x, Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
        (by simpa [δ, Real.norm_eq_abs] using pow_le_pow_left₀ (hδ j).1 (hδ j).2 2) (sq_nonneg _)
    exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hM (norm_nonneg x)) hsq
  · dsimp only [M]; split_ifs with h
    · have hnorm1 : ‖b ⟨τ, h⟩‖ = 1 := b.orthonormal.1 ⟨τ, h⟩
      have hle := A.l2_opNorm_mulVec (b ⟨τ, h⟩); have hval : A.toEuclideanLin (b ⟨τ, h⟩) =
          hS.isHermitian.eigenvalues₀ ⟨τ, by rw [Fintype.card_fin]; exact h⟩ • b ⟨τ, h⟩ := by
        simpa [Nat.lt_irrefl] using hb ⟨τ, h⟩
      rw [show ‖(EuclideanSpace.equiv (Fin d) ℝ).symm (A *ᵥ (b ⟨τ, h⟩).ofLp)‖ =
          ‖A.toEuclideanLin (b ⟨τ, h⟩)‖ from rfl, hval, norm_smul, hnorm1, mul_one,
        Real.norm_eq_abs, abs_of_nonneg (hS.eigenvalues₀_nonneg _)] at hle
      simpa [hnorm1] using hle
    · exact norm_nonneg A

open scoped Matrix.Norms.Frobenius in
/-- **Exact squared Frobenius error of any top-`τ` eigen-truncation** of a PSD matrix `S`. -/
theorem frobenius_norm_sq_posSemidef_sub_topTrunc {d τ : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) (hτ : τ ≤ d) {U_t : Matrix (Fin d) (Fin τ) ℝ} (hU : U_tᵀ * U_t = 1)
    {K_t : Fin τ → ℝ} (hK : ∀ (i : Fin τ) (hi : i.1 < Fintype.card (Fin d)),
      K_t i = hS.isHermitian.eigenvalues₀ ⟨i.1, hi⟩)
    (hEig : S * U_t = U_t * diagonal K_t) : ‖S - U_t * diagonal K_t * U_tᵀ‖ ^ 2 =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card (Fin d)) ↦ τ ≤ (j : ℕ)),
        (hS.isHermitian.eigenvalues₀ j) ^ 2 := by
  obtain ⟨b, hb⟩ := psd_sub_topTrunc_eigenbasis hS hτ hU hK hEig
  set A := S - U_t * diagonal K_t * U_tᵀ
  have hAH : A.IsHermitian := hS.isHermitian.sub (isHermitian_mul_diag_transpose U_t K_t)
  let δ : Fin d → ℝ := fun j ↦ if _ : j.1 < τ then 0
    else hS.isHermitian.eigenvalues₀ ⟨j.1, by rw [Fintype.card_fin]; exact j.2⟩
  let U_b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.toMatrix b.toBasis
  obtain ⟨hU_mul, _, hA_eq⟩ := hermitian_spectral_decomposition A b δ hb
  have hATA : (Aᵀ * A).trace = ∑ j : Fin d, δ j ^ 2 := by
    rw [← conjTranspose_eq_transpose_of_trivial, hAH.eq]
    calc (A * A).trace
        = ((U_b * diagonal δ * U_bᵀ) * (U_b * diagonal δ * U_bᵀ)).trace := by rw [← hA_eq]
      _ = (U_b * (diagonal δ * (U_bᵀ * U_b) * diagonal δ) * U_bᵀ).trace := by
          simp only [Matrix.mul_assoc]
      _ = (U_b * (diagonal δ * diagonal δ) * U_bᵀ).trace := by rw [hU_mul, Matrix.mul_one]
      _ = (U_bᵀ * U_b * (diagonal δ * diagonal δ)).trace := Matrix.trace_mul_cycle _ _ _
      _ = ∑ j : Fin d, δ j ^ 2 := by
          rw [hU_mul, Matrix.one_mul]; simp [diagonal_mul_diagonal, Matrix.trace, sq]
  rw [← real_inner_self_eq_norm_sq, frobenius_inner_eq_trace_conjTranspose_mul,
    conjTranspose_eq_transpose_of_trivial, hATA]
  have happly (j : Fin d) : δ j ^ 2 = if τ ≤ (j : ℕ) then
      (hS.isHermitian.eigenvalues₀ ⟨j.1, by rw [Fintype.card_fin]; exact j.2⟩) ^ 2 else 0 := by
    dsimp only [δ]; split_ifs with h1 h2 <;> [omega; simp; rfl; omega]
  simp_rw [happly, ← Finset.sum_filter]
  refine Finset.sum_bij (fun j _ ↦ ⟨j.1, by rw [Fintype.card_fin]; exact j.2⟩)
    (fun j hj ↦ by simpa [Finset.mem_filter] using hj)
    (fun _ _ _ _ h ↦ by simpa [Fin.ext_iff] using h)
    (fun k hk ↦ ⟨⟨k.1, Nat.lt_of_lt_of_eq k.2 (Fintype.card_fin d)⟩,
      by simpa [Finset.mem_filter] using (Finset.mem_filter.mp hk).2, by ext; rfl⟩)
    (fun _ _ ↦ rfl)

open scoped Matrix.Norms.L2Operator in
/-- **Eckart–Young `L2Operator` optimality** for any top-`τ` eigen-truncation of PSD `S`. -/
theorem l2_opNorm_posSemidef_sub_topTrunc_le {d τ : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) (hτ : τ ≤ d) {U_t : Matrix (Fin d) (Fin τ) ℝ} (hU : U_tᵀ * U_t = 1)
    {K_t : Fin τ → ℝ} (hK : ∀ (i : Fin τ) (hi : i.1 < Fintype.card (Fin d)),
      K_t i = hS.isHermitian.eigenvalues₀ ⟨i.1, hi⟩)
    (hEig : S * U_t = U_t * diagonal K_t) {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.rank ≤ τ) :
    ‖S - U_t * diagonal K_t * U_tᵀ‖ ≤ ‖S - B‖ := by
  rw [l2_opNorm_posSemidef_sub_topTrunc hS hτ hU hK hEig, ← posSemidef_singularValues_nat hS τ]
  let TS := toEuclideanCLM (𝕜 := ℝ) S; let TB := toEuclideanCLM (𝕜 := ℝ) B
  have hTB : (TB : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).rank ≤ τ := by
    rw [rank_coe_toEuclideanCLM]; exact_mod_cast hB
  have hsv := TS.singularValue_le_nnnorm_sub hTB
  rw [← NNReal.coe_le_coe, TS.singularValue_eq_linearMap_singularValues τ, coe_nnNorm,
    coe_toEuclideanCLM_eq_toEuclideanLin] at hsv
  simpa only [TS, TB, ← map_sub, Matrix.l2_opNorm_toEuclideanCLM] using hsv

open scoped Matrix.Norms.Frobenius in
/-- **Eckart–Young / Mirsky `Frobenius` optimality** for any top-`τ` eigen-truncation of PSD `S`. -/
theorem frobenius_norm_posSemidef_sub_topTrunc_le {d τ : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) (hτ : τ ≤ d) {U_t : Matrix (Fin d) (Fin τ) ℝ} (hU : U_tᵀ * U_t = 1)
    {K_t : Fin τ → ℝ} (hK : ∀ (i : Fin τ) (hi : i.1 < Fintype.card (Fin d)),
      K_t i = hS.isHermitian.eigenvalues₀ ⟨i.1, hi⟩)
    (hEig : S * U_t = U_t * diagonal K_t) {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.rank ≤ τ) :
    ‖S - U_t * diagonal K_t * U_tᵀ‖ ≤ ‖S - B‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_posSemidef_sub_topTrunc hS hτ hU hK hEig]
  have heq : ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card (Fin d)) ↦ τ ≤ (j : ℕ)),
      (hS.isHermitian.eigenvalues₀ j) ^ 2 = ∑ j ∈ Finset.univ.filter (fun j :
        Fin (min (Fintype.card (Fin d)) (Fintype.card (Fin d))) ↦ τ ≤ (j : ℕ)),
      ((toEuclideanLin S).singularValues j) ^ 2 := Finset.sum_bij (fun j _ ↦ ⟨j.1, lt_min j.2 j.2⟩)
      (fun j hj ↦ by simpa [Finset.mem_filter] using hj)
      (fun _ _ _ _ h ↦ by simpa [Fin.ext_iff] using h)
      (fun k hk ↦ ⟨⟨k.1, lt_of_lt_of_le k.2 (min_le_left _ _)⟩,
        by simpa [Finset.mem_filter] using (Finset.mem_filter.mp hk).2, by ext; rfl⟩)
      (fun j _ ↦ by rw [posSemidef_singularValues_eq_eigenvalues₀ hS j])
  exact heq.trans_le (sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le S hB)

end EckartYoungOptimality

/-! ### 4. Brand Rank-1 SVD Update, Corrected `gingerUpd`, and Trajectory Spectral Invariant -/

section Rank1UpdateAndInvariant

/-- Positive semidefiniteness of `U * diagonal k * Uᵀ + vecMulVec v v` when `∀ i, 0 ≤ k i`. -/
theorem gingerUndamped_add_vecMulVec_posSemidef {d τ : ℕ} (U : Matrix (Fin d) (Fin τ) ℝ)
    {k : Fin τ → ℝ} (hk : ∀ i, 0 ≤ k i) (v : Fin d → ℝ) :
    (U * diagonal k * Uᵀ + vecMulVec v v).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    ((PosSemidef.diagonal hk).mul_mul_conjTranspose_same U).add
      (by simpa using posSemidef_vecMulVec_self_star v)

/-- Existence of a unit vector orthogonal to all `τ` columns of `U` whenever `τ < d`. -/
theorem exists_unit_ortho_cols {d τ : ℕ} (hτ : τ < d) (U : Matrix (Fin d) (Fin τ) ℝ) :
    ∃ p : Fin d → ℝ, ‖WithLp.toLp 2 p‖ = 1 ∧ Uᵀ *ᵥ p = 0 := by
  let L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin τ) := toEuclideanLin Uᵀ
  have hle : Module.finrank ℝ (LinearMap.range L) ≤ τ :=
    (Submodule.finrank_le _).trans (by rw [finrank_euclideanSpace_fin])
  have hker : 0 < Module.finrank ℝ (LinearMap.ker L) := by
    have hrk := LinearMap.finrank_range_add_finrank_ker L; rw [finrank_euclideanSpace_fin] at hrk
    omega
  have hne : LinearMap.ker L ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hker; exact lt_irrefl 0 hker
  obtain ⟨x, hxmem, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨WithLp.ofLp (‖x‖⁻¹ • x), by
    change ‖‖x‖⁻¹ • x‖ = 1
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)], ?_⟩
  have hLx : Uᵀ *ᵥ WithLp.ofLp x = 0 := by
    ext i; simpa [L, toEuclideanLin, toLpLin_apply] using
      congrArg (fun y : EuclideanSpace ℝ (Fin τ) ↦ y.ofLp i) (LinearMap.mem_ker.mp hxmem)
  rw [WithLp.ofLp_smul, mulVec_smul, hLx, smul_zero]

/-- Normalized orthogonal direction `p` used in Brand's rank-1 SVD extension of `U` by `v`. -/
def gingerRank1OrthoDir {d τ : ℕ} (U : Matrix (Fin d) (Fin τ) ℝ) (v : Fin d → ℝ) : Fin d → ℝ :=
  let _ := Classical.propDecidable
  let p_perp := v - U *ᵥ (Uᵀ *ᵥ v); let r := ‖WithLp.toLp 2 p_perp‖
  if 0 < r then r⁻¹ • p_perp
  else if h : ∃ p : Fin d → ℝ, ‖WithLp.toLp 2 p‖ = 1 ∧ Uᵀ *ᵥ p = 0 then Classical.choose h else 0
/-- Column-extended matrix `U_ext = [U | p]` of shape `d × (τ + 1)`. -/
def gingerRank1ExtendU {d τ : ℕ} (U : Matrix (Fin d) (Fin τ) ℝ) (p : Fin d → ℝ) :
    Matrix (Fin d) (Fin (τ + 1)) ℝ := Matrix.of fun i j ↦ Fin.lastCases (p i) (fun j' ↦ U i j') j
/-- Upper-triangular rank-1 factor `R_t = [[I_τ, w], [0, r]]` of shape `(τ + 1) × (τ + 1)`. -/
def gingerRank1FactorR {τ : ℕ} (w : Fin τ → ℝ) (r : ℝ) : Matrix (Fin (τ + 1)) (Fin (τ + 1)) ℝ :=
  Matrix.of fun a b ↦ Fin.lastCases (Fin.lastCases r (fun _ ↦ 0) b)
    (fun a' ↦ Fin.lastCases (w a') (fun b' ↦ if a' = b' then 1 else 0) b) a
/-- Symmetric `(τ + 1) × (τ + 1)` core matrix `C_t = R_t * diag (k, 1) * R_tᵀ`. -/
def gingerRank1Core {d τ : ℕ} (U : Matrix (Fin d) (Fin τ) ℝ) (k : Fin τ → ℝ) (v : Fin d → ℝ) :
    Matrix (Fin (τ + 1)) (Fin (τ + 1)) ℝ :=
  let R := gingerRank1FactorR (Uᵀ *ᵥ v) ‖WithLp.toLp 2 (v - U *ᵥ (Uᵀ *ᵥ v))‖
  R * diagonal (Fin.lastCases (motive := fun _ ↦ ℝ) 1 k) * Rᵀ
/-- `gingerRank1Core` is always symmetric (`IsHermitian`). -/
theorem gingerRank1Core_isHermitian {d τ : ℕ} (U : Matrix (Fin d) (Fin τ) ℝ) (k : Fin τ → ℝ)
    (v : Fin d → ℝ) : (gingerRank1Core U k v).IsHermitian := isHermitian_mul_diag_transpose _ _
/-- `gingerRank1Core` is PSD whenever `∀ i, 0 ≤ k i`. -/
theorem gingerRank1Core_posSemidef {d τ : ℕ} (U : Matrix (Fin d) (Fin τ) ℝ) {k : Fin τ → ℝ}
    (hk : ∀ i, 0 ≤ k i) (v : Fin d → ℝ) : (gingerRank1Core U k v).PosSemidef := by
  have hd : ∀ a : Fin (τ + 1), 0 ≤ Fin.lastCases (motive := fun _ ↦ ℝ) 1 k a := fun a ↦ by
    rcases Fin.eq_castSucc_or_eq_last a with ⟨a', rfl⟩ | rfl <;> simp [hk]
  have h := (PosSemidef.diagonal hd).mul_mul_conjTranspose_same
    (gingerRank1FactorR (Uᵀ *ᵥ v) ‖WithLp.toLp 2 (v - U *ᵥ (Uᵀ *ᵥ v))‖)
  rwa [conjTranspose_eq_transpose_of_trivial] at h

/-- Untruncated `(τ + 1)`-dimensional rank-1 SVD update returning `(U', K')`. -/
def gingerRank1Full {d τ : ℕ} (U : Matrix (Fin d) (Fin τ) ℝ) (k : Fin τ → ℝ) (v : Fin d → ℝ) :
    Matrix (Fin d) (Fin (τ + 1)) ℝ × (Fin (τ + 1) → ℝ) :=
  let hT := isSymmetric_toEuclideanLin_iff.mpr (gingerRank1Core_isHermitian U k v)
  let V := (EuclideanSpace.basisFun (Fin (τ + 1)) ℝ).toBasis.toMatrix
    (hT.eigenvectorBasis finrank_euclideanSpace_fin).toBasis
  (gingerRank1ExtendU U (gingerRank1OrthoDir U v) * V, hT.eigenvalues finrank_euclideanSpace_fin)
/-- Brand rank-1 SVD update (`r1u`): exact sorted top-`τ` eigen-truncation `(U', K')`
of `U * diagonal k * Uᵀ + vecMulVec v v`. -/
def gingerRank1Update {d τ : ℕ} (U : Matrix (Fin d) (Fin τ) ℝ) (k : Fin τ → ℝ) (v : Fin d → ℝ) :
    Matrix (Fin d) (Fin τ) ℝ × (Fin τ → ℝ) :=
  let full := gingerRank1Full U k v; (full.1.submatrix id Fin.castSucc, fun i ↦ full.2 i.castSucc)
private lemma gingerRank1OrthoDir_spec {d τ : ℕ} (hτ : τ < d) {U : Matrix (Fin d) (Fin τ) ℝ}
    (hU : Uᵀ * U = 1) (v : Fin d → ℝ) :
    let p := gingerRank1OrthoDir U v; let r := ‖WithLp.toLp 2 (v - U *ᵥ (Uᵀ *ᵥ v))‖
    ‖WithLp.toLp 2 p‖ = 1 ∧ Uᵀ *ᵥ p = 0 ∧ v = U *ᵥ (Uᵀ *ᵥ v) + r • p := by
  classical
  dsimp only [gingerRank1OrthoDir]; set p_perp := v - U *ᵥ (Uᵀ *ᵥ v)
  set r := ‖WithLp.toLp 2 p_perp‖; by_cases hr : 0 < r
  · simp only [hr, ↓reduceIte]; refine ⟨?_, ?_, ?_⟩
    · change ‖r⁻¹ • WithLp.toLp 2 p_perp‖ = 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), inv_mul_cancel₀ hr.ne']
    · rw [mulVec_smul, mulVec_sub, mulVec_mulVec, hU, one_mulVec, sub_self, smul_zero]
    · rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]; exact (add_sub_cancel _ _).symm
  · have hr0 : r = 0 := le_antisymm (not_lt.mp hr) (norm_nonneg _)
    have hp0 : p_perp = 0 := congrArg WithLp.ofLp (norm_eq_zero.mp hr0)
    have hex := exists_unit_ortho_cols hτ U; simp only [hr, ↓reduceIte, hex, ↓reduceDIte]
    exact ⟨(Classical.choose_spec hex).1, (Classical.choose_spec hex).2,
      by rw [hr0, zero_smul, add_zero]; exact sub_eq_zero.mp hp0⟩

private lemma gingerRank1ExtendU_isOrthonormalCols {d τ : ℕ} {U : Matrix (Fin d) (Fin τ) ℝ}
    (hU : Uᵀ * U = 1) {p : Fin d → ℝ} (hp1 : ‖WithLp.toLp 2 p‖ = 1) (hpU : Uᵀ *ᵥ p = 0) :
    (gingerRank1ExtendU U p)ᵀ * gingerRank1ExtendU U p = 1 := by
  ext a b; rw [Matrix.mul_apply]; rcases Fin.eq_castSucc_or_eq_last a with ⟨a', rfl⟩ | rfl <;>
    rcases Fin.eq_castSucc_or_eq_last b with ⟨b', rfl⟩ | rfl
  · simpa [gingerRank1ExtendU, Matrix.mul_apply, Matrix.one_apply, Fin.castSucc_inj] using
      congrFun (congrFun hU a') b'
  · simpa [gingerRank1ExtendU, Matrix.one_apply, Fin.castSucc_ne_last, Matrix.mulVec,
      dotProduct] using congrFun hpU a'
  · simpa [gingerRank1ExtendU, Matrix.one_apply, (Fin.castSucc_ne_last b').symm, Matrix.mulVec,
      dotProduct, mul_comm] using congrFun hpU b'
  · have hsq := (EuclideanSpace.norm_sq_eq (WithLp.toLp 2 p)).symm
    rw [hp1, one_pow] at hsq; simpa [gingerRank1ExtendU, sq] using hsq

private lemma gingerRank1ExtendU_mul_factorR {d τ : ℕ} (U : Matrix (Fin d) (Fin τ) ℝ)
    (p : Fin d → ℝ) (w : Fin τ → ℝ) (r : ℝ) :
    gingerRank1ExtendU U p * gingerRank1FactorR w r = gingerRank1ExtendU U (U *ᵥ w + r • p) := by
  ext i b; rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  rcases Fin.eq_castSucc_or_eq_last b with ⟨b', rfl⟩ | rfl <;>
    simp [gingerRank1ExtendU, gingerRank1FactorR, Fin.lastCases_castSucc, Fin.lastCases_last,
      Matrix.mulVec, dotProduct, mul_comm]

private lemma gingerRank1ExtendU_mul_core_mul_transpose {d τ : ℕ} (hτ : τ < d)
    {U : Matrix (Fin d) (Fin τ) ℝ} (hU : Uᵀ * U = 1) (k : Fin τ → ℝ) (v : Fin d → ℝ) :
    let U_ext := gingerRank1ExtendU U (gingerRank1OrthoDir U v)
    U_ext * gingerRank1Core U k v * U_extᵀ = U * diagonal k * Uᵀ + vecMulVec v v := by
  intro U_ext; obtain ⟨_, _, hv⟩ := gingerRank1OrthoDir_spec hτ hU v
  have hUR : U_ext * gingerRank1FactorR (Uᵀ *ᵥ v) ‖WithLp.toLp 2 (v - U *ᵥ (Uᵀ *ᵥ v))‖ =
      gingerRank1ExtendU U v := by rw [gingerRank1ExtendU_mul_factorR, ← hv]
  have hfull : U_ext * gingerRank1Core U k v * U_extᵀ =
      gingerRank1ExtendU U v * diagonal (Fin.lastCases (motive := fun _ ↦ ℝ) 1 k) *
        (gingerRank1ExtendU U v)ᵀ := by
    dsimp only [gingerRank1Core]
    rw [show U_ext * (gingerRank1FactorR (Uᵀ *ᵥ v) _ * diagonal _ * _) * U_extᵀ =
        (U_ext * gingerRank1FactorR (Uᵀ *ᵥ v) ‖WithLp.toLp 2 (v - U *ᵥ (Uᵀ *ᵥ v))‖) *
          diagonal (Fin.lastCases (motive := fun _ ↦ ℝ) 1 k) *
          (U_ext * gingerRank1FactorR (Uᵀ *ᵥ v) ‖WithLp.toLp 2 (v - U *ᵥ (Uᵀ *ᵥ v))‖)ᵀ by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc], hUR]
  rw [hfull, show gingerRank1ExtendU U v * diagonal (Fin.lastCases (motive := fun _ ↦ ℝ) 1 k) =
      Matrix.of fun i b ↦ gingerRank1ExtendU U v i b *
        Fin.lastCases (motive := fun _ ↦ ℝ) 1 k b by ext i b; rw [Matrix.mul_diagonal]; rfl,
    show U * diagonal k = Matrix.of fun i a ↦ U i a * k a by ext i a; rw [Matrix.mul_diagonal]; rfl]
  ext i j; simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Matrix.add_apply,
    vecMulVec_apply]
  rw [Fin.sum_univ_castSucc]; simp [gingerRank1ExtendU, Fin.lastCases_castSucc, Fin.lastCases_last]

private lemma orthonormal_eigenvectors_extend_zero {d m : ℕ} (hm : m ≤ d)
    {U' : Matrix (Fin d) (Fin m) ℝ} (hU' : U'ᵀ * U' = 1) {K' : Fin m → ℝ}
    (hK'0 : ∀ i, 0 ≤ K' i) (hK'a : Antitone K') : let S := U' * diagonal K' * U'ᵀ
    ∃ hS : S.PosSemidef, ∀ (j : Fin m) (hj : j.1 < Fintype.card (Fin d)),
      K' j = hS.isHermitian.eigenvalues₀ ⟨j.1, hj⟩ := by
  classical
  intro S; have hS : S.PosSemidef := by
    simpa only [S, conjTranspose_eq_transpose_of_trivial] using
      (PosSemidef.diagonal hK'0).mul_mul_conjTranspose_same U'
  refine ⟨hS, fun j hj ↦ ?_⟩
  let V₀' := Submodule.span ℝ (Set.range fun i : Fin m ↦ WithLp.toLp 2 fun r ↦ U' r i)
  have hdim : Module.finrank ℝ V₀'ᗮ = d - m := by
    have hsum := Submodule.finrank_add_finrank_orthogonal V₀'
    rw [finrank_span_eq_card (orthonormalCols_toLp hU').linearIndependent, Fintype.card_fin,
      finrank_euclideanSpace_fin] at hsum; omega
  obtain ⟨b, _, hproj⟩ :=
    orthonormalCols_basis_extension hm hU' ((stdOrthonormalBasis ℝ V₀'ᗮ).reindex (finCongr hdim))
  let ν' : Fin d → ℝ := fun k ↦ if hk : k.1 < m then K' ⟨k.1, hk⟩ else 0
  have hν_anti : Antitone ν' := fun a b hab ↦ by
    dsimp only [ν']; by_cases ha : a.1 < m <;> by_cases hb' : b.1 < m <;>
      simp only [ha, hb', ↓reduceDIte]
    · exact hK'a (Fin.le_def.mpr (Fin.le_def.mp hab))
    · exact hK'0 _
    · exfalso; have := Fin.le_def.mp hab; omega
    · exact le_rfl
  have hSb : ∀ k : Fin d, S.toEuclideanLin (b k) = ν' k • b k := fun k ↦ by
    simpa only [S, ν'] using hproj K' k
  have hSsym := isSymmetric_toEuclideanLin_iff.mpr hS.isHermitian
  have heig_eq := hSsym.eigenvalues_eq_of_eigenbasis finrank_euclideanSpace_fin b hν_anti hSb
  have hcast := hSsym.eigenvalues_cast finrank_euclideanSpace_fin finrank_euclideanSpace
    (Fintype.card_fin d).symm ⟨j.1, lt_of_lt_of_le j.2 hm⟩
  rw [show K' j = ν' ⟨j.1, lt_of_lt_of_le j.2 hm⟩ by simp [ν', j.2],
    ← congrFun heig_eq ⟨j.1, lt_of_lt_of_le j.2 hm⟩, hcast]; rfl

/-- Spectral and algebraic correctness of `gingerRank1Full`. -/
theorem gingerRank1Full_spec {d τ : ℕ} (hτ : τ < d) {U : Matrix (Fin d) (Fin τ) ℝ}
    (hU : Uᵀ * U = 1) {k : Fin τ → ℝ} (hk : ∀ i, 0 ≤ k i) (v : Fin d → ℝ) :
    let (U', K') := gingerRank1Full U k v; let S := U * diagonal k * Uᵀ + vecMulVec v v
    have hS : S.PosSemidef := gingerUndamped_add_vecMulVec_posSemidef U hk v
    U'ᵀ * U' = 1 ∧ (∀ j, 0 ≤ K' j) ∧ Antitone K' ∧ S = U' * diagonal K' * U'ᵀ ∧
      (∀ (j : Fin (τ + 1)) (hj : j.1 < Fintype.card (Fin d)),
        K' j = hS.isHermitian.eigenvalues₀ ⟨j.1, hj⟩) := by
  dsimp only [gingerRank1Full]; set U_ext := gingerRank1ExtendU U (gingerRank1OrthoDir U v)
  set C := gingerRank1Core U k v; have hC_psd := gingerRank1Core_posSemidef U hk v
  set hT := isSymmetric_toEuclideanLin_iff.mpr (gingerRank1Core_isHermitian U k v)
  set b := hT.eigenvectorBasis (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := τ + 1))
  set V := (EuclideanSpace.basisFun (Fin (τ + 1)) ℝ).toBasis.toMatrix b.toBasis
  set K' := hT.eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := τ + 1))
  obtain ⟨hV_mul, _, hC_eq⟩ := hermitian_spectral_decomposition C b K'
    (fun j ↦ hT.apply_eigenvectorBasis finrank_euclideanSpace_fin j)
  obtain ⟨hp1, hpU, _⟩ := gingerRank1OrthoDir_spec hτ hU v
  have hU'_mul : (U_ext * V)ᵀ * (U_ext * V) = 1 := by
    calc (U_ext * V)ᵀ * (U_ext * V) = Vᵀ * (U_extᵀ * U_ext) * V := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [gingerRank1ExtendU_isOrthonormalCols hU hp1 hpU, Matrix.mul_one, hV_mul]
  have hK'0 : ∀ j, 0 ≤ K' j := fun j ↦ by
    change 0 ≤ hT.eigenvalues finrank_euclideanSpace_fin j
    rw [hT.eigenvalues_cast finrank_euclideanSpace_fin finrank_euclideanSpace
      (Fintype.card_fin (τ + 1)).symm j]; exact hC_psd.eigenvalues₀_nonneg _
  have hS_eq : U * diagonal k * Uᵀ + vecMulVec v v = (U_ext * V) * diagonal K' * (U_ext * V)ᵀ := by
    rw [← gingerRank1ExtendU_mul_core_mul_transpose hτ hU k v]
    change U_ext * C * U_extᵀ = (U_ext * V) * diagonal K' * (U_ext * V)ᵀ
    rw [hC_eq]; simp only [V, Matrix.transpose_mul, Matrix.mul_assoc]
  obtain ⟨_, hKeig⟩ := orthonormal_eigenvectors_extend_zero (Nat.succ_le_of_lt hτ) hU'_mul hK'0
    (hT.eigenvalues_antitone finrank_euclideanSpace_fin)
  exact ⟨hU'_mul, hK'0, hT.eigenvalues_antitone finrank_euclideanSpace_fin, hS_eq,
    fun j hj ↦ by simpa only [← hS_eq] using hKeig j hj⟩

/-- Spectral, algebraic, and eigen-truncation correctness of `gingerRank1Update` (`r1u`). -/
theorem gingerRank1Update_spec {d τ : ℕ} (hτ : τ < d) {U : Matrix (Fin d) (Fin τ) ℝ}
    (hU : Uᵀ * U = 1) {k : Fin τ → ℝ} (hk : ∀ i, 0 ≤ k i) (v : Fin d → ℝ) :
    let (U_new, K_new) := gingerRank1Update U k v; let S := U * diagonal k * Uᵀ + vecMulVec v v
    have hS : S.PosSemidef := gingerUndamped_add_vecMulVec_posSemidef U hk v
    U_newᵀ * U_new = 1 ∧ (∀ i, 0 ≤ K_new i) ∧ Antitone K_new ∧
      (∀ (i : Fin τ) (hi : i.1 < Fintype.card (Fin d)),
        K_new i = hS.isHermitian.eigenvalues₀ ⟨i.1, hi⟩) ∧ S * U_new = U_new * diagonal K_new := by
  dsimp only [gingerRank1Update]; set full := gingerRank1Full U k v
  obtain ⟨hU'_mul, hK'0, hK'a, hS_eq, hKeig⟩ := gingerRank1Full_spec hτ hU hk v
  change full.1ᵀ * full.1 = 1 at hU'_mul; change ∀ j, 0 ≤ full.2 j at hK'0
  change Antitone full.2 at hK'a; change _ = full.1 * diagonal full.2 * full.1ᵀ at hS_eq
  refine ⟨by ext a b; simpa [Matrix.mul_apply, Matrix.one_apply, Fin.castSucc_inj] using
      congrFun (congrFun hU'_mul a.castSucc) b.castSucc,
    fun i ↦ hK'0 i.castSucc, fun _ _ hab ↦ hK'a (Fin.castSucc_le_castSucc_iff.mpr hab),
    fun i hi ↦ hKeig i.castSucc hi, ?_⟩
  have hS_full : (U * diagonal k * Uᵀ + vecMulVec v v) * full.1 = full.1 * diagonal full.2 := by
    rw [hS_eq, Matrix.mul_assoc, Matrix.mul_assoc, hU'_mul, Matrix.mul_one]
  ext r j; have hcol := congrFun (congrFun hS_full r) j.castSucc
  rw [Matrix.mul_diagonal] at hcol; rw [Matrix.mul_diagonal]; simpa [Matrix.mul_apply] using hcol

open scoped Matrix.Norms.L2Operator in
/-- `gingerRank1Update` attains the Eckart–Young infimum in `Matrix.Norms.L2Operator`. -/
theorem gingerRank1Update_optimal_l2 {d τ : ℕ} (hτ : τ < d) {U : Matrix (Fin d) (Fin τ) ℝ}
    (hU : Uᵀ * U = 1) {k : Fin τ → ℝ} (hk : ∀ i, 0 ≤ k i) (v : Fin d → ℝ)
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.rank ≤ τ) :
    let (U_new, K_new) := gingerRank1Update U k v
    ‖U * diagonal k * Uᵀ + vecMulVec v v - U_new * diagonal K_new * U_newᵀ‖ ≤
      ‖U * diagonal k * Uᵀ + vecMulVec v v - B‖ := by
  dsimp only; obtain ⟨hUnew, _, _, hKeig, hMul⟩ := gingerRank1Update_spec hτ hU hk v
  exact l2_opNorm_posSemidef_sub_topTrunc_le (gingerUndamped_add_vecMulVec_posSemidef U hk v)
    hτ.le hUnew hKeig hMul hB

open scoped Matrix.Norms.Frobenius in
/-- `gingerRank1Update` attains the Eckart–Young / Mirsky infimum in `Matrix.Norms.Frobenius`. -/
theorem gingerRank1Update_optimal_frobenius {d τ : ℕ} (hτ : τ < d) {U : Matrix (Fin d) (Fin τ) ℝ}
    (hU : Uᵀ * U = 1) {k : Fin τ → ℝ} (hk : ∀ i, 0 ≤ k i) (v : Fin d → ℝ)
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.rank ≤ τ) :
    let (U_new, K_new) := gingerRank1Update U k v
    ‖U * diagonal k * Uᵀ + vecMulVec v v - U_new * diagonal K_new * U_newᵀ‖ ≤
      ‖U * diagonal k * Uᵀ + vecMulVec v v - B‖ := by
  dsimp only; obtain ⟨hUnew, _, _, hKeig, hMul⟩ := gingerRank1Update_spec hτ hU hk v
  exact frobenius_norm_posSemidef_sub_topTrunc_le (gingerUndamped_add_vecMulVec_posSemidef U hk v)
    hτ.le hUnew hKeig hMul hB

/-- Corrected Ginger rank-1 update step `upd`: evaluates `h = gingerDrT (γ / α) U σ g`, scales
`K_{γ/α}` by `α⁻¹`, applies `gingerRank1Update` with `√β • h`, and converts back to `σ'` via
`gingerSigmaOfK γ`. -/
def gingerUpd {d τ : ℕ} (γ α : ℝ) (U : Matrix (Fin d) (Fin τ) ℝ) (σ : Fin τ → ℝ)
    (g : Fin d → ℝ) : Matrix (Fin d) (Fin τ) ℝ × (Fin τ → ℝ) :=
  let h := gingerDrT (γ / α) U σ g
  let (U', K') := gingerRank1Update U (fun i ↦ α⁻¹ * gingerDiagK (γ / α) σ i)
    (Real.sqrt (gingerBeta α h g) • h)
  (U', gingerSigmaOfK γ K')

/-- Specification predicate for any exact top-`τ` sorted eigen-truncation `(U', σ')` of
`gingerIdealComplement γ α U σ g`. -/
def IsGingerUpdateStep {d τ : ℕ} (γ α : ℝ) (U : Matrix (Fin d) (Fin τ) ℝ) (σ : Fin τ → ℝ)
    (g : Fin d → ℝ) (U' : Matrix (Fin d) (Fin τ) ℝ) (σ' : Fin τ → ℝ) : Prop :=
  let S := gingerIdealComplement γ α U σ g
  have hS : S.IsHermitian := gingerIdealComplement_isHermitian γ α U σ g
  τ ≤ d ∧ U'ᵀ * U' = 1 ∧ (∀ i, 0 ≤ σ' i) ∧ Antitone σ' ∧
    (∀ (i : Fin τ) (hi : i.1 < Fintype.card (Fin d)),
      gingerDiagK γ σ' i = hS.eigenvalues₀ ⟨i.1, hi⟩) ∧ S * U' = U' * diagonal (gingerDiagK γ σ')

/-- `gingerUpd` satisfies `IsGingerUpdateStep` when `τ < d`, `0 < γ`, `0 < α < 1`, `Uᵀ * U = 1`,
and `0 ≤ σ`. -/
theorem gingerUpd_satisfies_isGingerUpdateStep {d τ : ℕ} {γ α : ℝ} (hτ : τ < d) (hγ : 0 < γ)
    (hα₀ : 0 < α) (hα₁ : α < 1) {U : Matrix (Fin d) (Fin τ) ℝ} (hU : Uᵀ * U = 1)
    {σ : Fin τ → ℝ} (hσ : ∀ i, 0 ≤ σ i) (g : Fin d → ℝ) :
    let (U', σ') := gingerUpd γ α U σ g; IsGingerUpdateStep γ α U σ g U' σ' := by
  dsimp only [gingerUpd, IsGingerUpdateStep]
  set h := gingerDrT (γ / α) U σ g; set K_ga : Fin τ → ℝ := fun i ↦ α⁻¹ * gingerDiagK (γ / α) σ i
  set β := gingerBeta α h g; have hk0 : ∀ i, 0 ≤ K_ga i := fun i ↦
    mul_nonneg (inv_nonneg.mpr hα₀.le) (gingerDiagK_nonneg (div_pos hγ hα₀) hσ i)
  have hS_eq : U * diagonal K_ga * Uᵀ + vecMulVec (Real.sqrt β • h) (Real.sqrt β • h) =
      gingerIdealComplement γ α U σ g := by
    rw [gingerIdealComplement_def, vecMulVec_smul, smul_vecMulVec, smul_smul,
      Real.mul_self_sqrt (gingerBeta_nonneg hγ hα₀ hα₁ hU hσ g)]
  obtain ⟨hU', hK'0, hK'a, hK'eig, hMul⟩ := gingerRank1Update_spec hτ hU hk0 (Real.sqrt β • h)
  have hK'lt : ∀ i, (gingerRank1Update U K_ga (Real.sqrt β • h)).2 i < γ⁻¹ := fun i ↦ by
    have hi : i.1 < Fintype.card (Fin d) := by rw [Fintype.card_fin]; exact lt_trans i.2 hτ
    dsimp only [gingerRank1Update] at hK'eig ⊢; rw [hK'eig i hi]
    simpa only [← hS_eq] using eigenvalues₀_gingerIdealComplement_lt hγ hα₀ hα₁ hU hσ g ⟨i.1, hi⟩
  have hK_back : gingerDiagK γ (gingerSigmaOfK γ (gingerRank1Update U K_ga (Real.sqrt β • h)).2) =
      (gingerRank1Update U K_ga (Real.sqrt β • h)).2 :=
    funext fun i ↦ gingerDiagK_gingerSigmaOfK hγ hK'lt i
  refine ⟨hτ.le, hU', fun i ↦ gingerSigmaOfK_nonneg hγ hK'0 hK'lt i,
    gingerSigmaOfK_antitone hγ hK'lt hK'a, fun i hi ↦ ?_, by rw [hK_back, ← hS_eq]; exact hMul⟩
  rw [hK_back]; dsimp only [gingerRank1Update] at hK'eig ⊢; simpa only [hS_eq] using hK'eig i hi

open scoped Matrix.Norms.L2Operator in
/-- Any `IsGingerUpdateStep` attains the Eckart–Young infimum in `Matrix.Norms.L2Operator`. -/
theorem isGingerUpdateStep_optimal_l2 {d τ : ℕ} {γ α : ℝ} (hγ : 0 < γ) (hα₀ : 0 < α)
    (hα₁ : α < 1) {U : Matrix (Fin d) (Fin τ) ℝ} (hU : Uᵀ * U = 1) {σ : Fin τ → ℝ}
    (hσ : ∀ i, 0 ≤ σ i) (g : Fin d → ℝ) {U' : Matrix (Fin d) (Fin τ) ℝ} {σ' : Fin τ → ℝ}
    (hstep : IsGingerUpdateStep γ α U σ g U' σ') {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.rank ≤ τ) : ‖gingerIdealInv γ α U σ g - (gingerMatrix γ U' σ')⁻¹‖ ≤
      ‖gingerIdealInv γ α U σ g - (γ⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) - B)‖ := by
  rcases hstep with ⟨hτ, hU', hσ', _, hK, hEig⟩
  rw [l2_opNorm_gingerIdealInv_sub_inv_eq hγ U σ g hU' hσ',
    show gingerIdealInv γ α U σ g - (γ⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) - B) =
      -(gingerIdealComplement γ α U σ g - B) by rw [gingerIdealInv_def]; abel, norm_neg]
  exact l2_opNorm_posSemidef_sub_topTrunc_le (gingerIdealComplement_posSemidef hγ hα₀ hα₁ hU hσ g)
    hτ hU' hK hEig hB

open scoped Matrix.Norms.Frobenius in
/-- Any `IsGingerUpdateStep` attains the Eckart–Young infimum in `Matrix.Norms.Frobenius`. -/
theorem isGingerUpdateStep_optimal_frobenius {d τ : ℕ} {γ α : ℝ} (hγ : 0 < γ) (hα₀ : 0 < α)
    (hα₁ : α < 1) {U : Matrix (Fin d) (Fin τ) ℝ} (hU : Uᵀ * U = 1) {σ : Fin τ → ℝ}
    (hσ : ∀ i, 0 ≤ σ i) (g : Fin d → ℝ) {U' : Matrix (Fin d) (Fin τ) ℝ} {σ' : Fin τ → ℝ}
    (hstep : IsGingerUpdateStep γ α U σ g U' σ') {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.rank ≤ τ) : ‖gingerIdealInv γ α U σ g - (gingerMatrix γ U' σ')⁻¹‖ ≤
      ‖gingerIdealInv γ α U σ g - (γ⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) - B)‖ := by
  rcases hstep with ⟨hτ, hU', hσ', _, hK, hEig⟩
  rw [frobenius_norm_gingerIdealInv_sub_inv_eq hγ U σ g hU' hσ',
    show gingerIdealInv γ α U σ g - (γ⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) - B) =
      -(gingerIdealComplement γ α U σ g - B) by rw [gingerIdealInv_def]; abel, norm_neg]
  exact frobenius_norm_posSemidef_sub_topTrunc_le
    (gingerIdealComplement_posSemidef hγ hα₀ hα₁ hU hσ g) hτ hU' hK hEig hB

/-- Loewner bound `U * Uᵀ ≤ 1` whenever `Uᵀ * U = 1`. -/
theorem mul_transpose_le_one_of_isOrthonormalCols {d τ : ℕ} {U : Matrix (Fin d) (Fin τ) ℝ}
    (hU : Uᵀ * U = 1) : U * Uᵀ ≤ (1 : Matrix (Fin d) (Fin d) ℝ) := by
  rw [Matrix.le_iff]; set P := (1 : Matrix (Fin d) (Fin d) ℝ) - U * Uᵀ; have hPP : Pᵀ * P = P := by
    rw [show Pᵀ = P by simp [P, Matrix.transpose_mul]]
    calc (1 - U * Uᵀ) * (1 - U * Uᵀ)
        = 1 - U * Uᵀ - U * Uᵀ + U * (Uᵀ * U) * Uᵀ := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
            Matrix.mul_assoc]; abel
      _ = 1 - U * Uᵀ := by rw [hU, Matrix.mul_one, sub_add_cancel]
  rw [← hPP]
  simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_transpose_mul_self P

/-- Loewner bound `gingerUndamped U σ ≤ M • 1` when `Uᵀ * U = 1`, `0 ≤ M`, and `∀ i, σ i ≤ M`. -/
theorem gingerUndamped_le_smul_one {d τ : ℕ} {U : Matrix (Fin d) (Fin τ) ℝ} (hU : Uᵀ * U = 1)
    {M : ℝ} (hM : 0 ≤ M) {σ : Fin τ → ℝ} (hσ : ∀ i, σ i ≤ M) :
    gingerUndamped U σ ≤ M • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  rw [Matrix.le_iff]
  have hd : diagonal (fun i ↦ M - σ i) = M • (1 : Matrix (Fin τ) (Fin τ) ℝ) - diagonal σ := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [show M • (1 : Matrix (Fin d) (Fin d) ℝ) - gingerUndamped U σ =
      M • (1 - U * Uᵀ) + U * diagonal (fun i ↦ M - σ i) * Uᵀ by
    rw [hd, gingerUndamped_def, Matrix.mul_sub, Matrix.sub_mul, _root_.smul_sub,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]; abel]
  exact ((Matrix.le_iff.mp (mul_transpose_le_one_of_isOrthonormalCols hU)).smul hM).add
    (by simpa only [conjTranspose_eq_transpose_of_trivial] using
      (PosSemidef.diagonal fun i ↦ sub_nonneg.mpr (hσ i)).mul_mul_conjTranspose_same U)

/-- Loewner rank-1 bound `vecMulVec g g ≤ (M_d ^ 2) • 1` whenever `‖g‖_2 ≤ M_d`. -/
theorem vecMulVec_le_norm_sq_smul_one {d : ℕ} {g : Fin d → ℝ} {M_d : ℝ}
    (hg : ‖WithLp.toLp 2 g‖ ≤ M_d) :
    vecMulVec g g ≤ (M_d ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  rw [Matrix.le_iff]; refine PosSemidef.of_dotProduct_mulVec_nonneg ((isHermitian_smul_one _).sub
    (by rw [IsHermitian]; ext i j; simp [vecMulVec_apply, mul_comm])) fun x ↦ ?_
  have hnorm_sq : g ⬝ᵥ g ≤ M_d ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg (WithLp.toLp 2 g)) hg 2
    rw [EuclideanSpace.norm_sq_eq] at h1; simpa [dotProduct, sq] using h1
  have hcs : (g ⬝ᵥ x) ^ 2 ≤ (g ⬝ᵥ g) * (x ⬝ᵥ x) := by
    simpa only [dotProduct, ← sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ g x
  have hmv : vecMulVec g g *ᵥ x = (g ⬝ᵥ x) • g := by
    ext i; simp only [Matrix.mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [show star x ⬝ᵥ ((M_d ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) - vecMulVec g g) *ᵥ x =
      M_d ^ 2 * (x ⬝ᵥ x) - (g ⬝ᵥ x) ^ 2 by
    rw [sub_mulVec, smul_mulVec, one_mulVec, hmv, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      star_trivial, dotProduct_smul, smul_eq_mul, dotProduct_comm x g]; ring]
  have hxx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right hnorm_sq hxx]

/-- If `S.IsHermitian` and `S ≤ c • 1`, then every eigenvalue `hS.eigenvalues₀ i ≤ c`. -/
theorem eigenvalues₀_le_of_le_smul_one {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsHermitian)
    {c : ℝ} (hle : S ≤ c • (1 : Matrix (Fin d) (Fin d) ℝ)) (i : Fin (Fintype.card (Fin d))) :
    hS.eigenvalues₀ i ≤ c := by
  set b := (isSymmetric_toEuclideanLin_iff.mpr hS).eigenvectorBasis finrank_euclideanSpace
  have hpsd := (Matrix.le_iff.mp hle).dotProduct_mulVec_nonneg (b i).ofLp
  rw [isHermitian_eigenbasis_quad_sub hS c i] at hpsd; linarith

/-- Key complement Loewner upper bound: when `‖WithLp.toLp 2 g‖ ≤ M_d` and `∀ i, 0 ≤ σ i ≤ M_d^2`,
`gingerIdealComplement γ α U σ g ≤ (M_d^2 / (γ^2 + γ * M_d^2)) • 1`. -/
theorem gingerIdealComplement_le_diagK_smul_one {d τ : ℕ} {γ α M_d : ℝ} (hγ : 0 < γ)
    (hα₀ : 0 < α) (hα₁ : α < 1) (hM : 0 ≤ M_d) {U : Matrix (Fin d) (Fin τ) ℝ} (hU : Uᵀ * U = 1)
    {σ : Fin τ → ℝ} (hσ₀ : ∀ i, 0 ≤ σ i) (hσM : ∀ i, σ i ≤ M_d ^ 2) {g : Fin d → ℝ}
    (hg : ‖WithLp.toLp 2 g‖ ≤ M_d) : gingerIdealComplement γ α U σ g ≤
      (M_d ^ 2 / (γ ^ 2 + γ * M_d ^ 2)) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  set E := γ • (1 : Matrix (Fin d) (Fin d) ℝ) + α • gingerUndamped U σ + (1 - α) • vecMulVec g g
  have hE_le : E ≤ (γ + M_d ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    have h1 := (Matrix.le_iff.mp (gingerUndamped_le_smul_one hU (pow_nonneg hM 2) hσM)).smul hα₀.le
    have h2 := (Matrix.le_iff.mp (vecMulVec_le_norm_sq_smul_one hg)).smul (sub_nonneg.mpr hα₁.le)
    rw [Matrix.le_iff]; have hsum := h1.add h2; simp only [_root_.smul_sub, smul_smul] at hsum
    rwa [show (γ + M_d ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) - E =
        ((α * M_d ^ 2) • 1 - α • gingerUndamped U σ) +
          (((1 - α) * M_d ^ 2) • 1 - (1 - α) • vecMulVec g g) by
      dsimp only [E]; rw [show γ + M_d ^ 2 = γ + α * M_d ^ 2 + (1 - α) * M_d ^ 2 by ring,
        add_smul, add_smul]; abel]
  have hgg : (vecMulVec g g).PosSemidef := by simpa using posSemidef_vecMulVec_self_star g
  have hE_pd : E.PosDef := ((Matrix.PosDef.one.smul hγ).add_posSemidef
    ((gingerUndamped_posSemidef U hσ₀).smul hα₀.le)).add_posSemidef
      (hgg.smul (sub_nonneg.mpr hα₁.le))
  have hinv_le := hE_pd.inv_le_inv hE_le
  rw [inv_smul_one (add_pos_of_pos_of_nonneg hγ (pow_nonneg hM 2)).ne',
    gingerIdealInv_eq_inv_ema hγ hα₀ hα₁ hU hσ₀ g, gingerIdealInv_def] at hinv_le
  have hsub : γ⁻¹ - (γ + M_d ^ 2)⁻¹ = M_d ^ 2 / (γ ^ 2 + γ * M_d ^ 2) := by
    have hden : γ ^ 2 + γ * M_d ^ 2 ≠ 0 := by positivity
    have hsum : γ + M_d ^ 2 ≠ 0 := by positivity
    field_simp [hγ.ne', hden, hsum]; ring
  rw [Matrix.le_iff, show (M_d ^ 2 / (γ ^ 2 + γ * M_d ^ 2)) • (1 : Matrix (Fin d) (Fin d) ℝ) -
      gingerIdealComplement γ α U σ g =
      γ⁻¹ • 1 - gingerIdealComplement γ α U σ g - (γ + M_d ^ 2)⁻¹ • 1 by
    rw [← hsub, sub_smul]; abel]; exact Matrix.le_iff.mp hinv_le

/-- **Invariance of `0 ≤ σ' i ≤ M_d^2`** under `IsGingerUpdateStep` for `‖g‖_2 ≤ M_d`. -/
theorem isGingerUpdateStep_preserves_bound {d τ : ℕ} {γ α M_d : ℝ} (hγ : 0 < γ) (hα₀ : 0 < α)
    (hα₁ : α < 1) (hM : 0 ≤ M_d) {U : Matrix (Fin d) (Fin τ) ℝ} (hU : Uᵀ * U = 1)
    {σ : Fin τ → ℝ} (hσ₀ : ∀ i, 0 ≤ σ i) (hσM : ∀ i, σ i ≤ M_d ^ 2) {g : Fin d → ℝ}
    (hg : ‖WithLp.toLp 2 g‖ ≤ M_d) {U' : Matrix (Fin d) (Fin τ) ℝ} {σ' : Fin τ → ℝ}
    (hstep : IsGingerUpdateStep γ α U σ g U' σ') (i : Fin τ) : 0 ≤ σ' i ∧ σ' i ≤ M_d ^ 2 := by
  rcases hstep with ⟨hτ, _, hσ'₀, _, hK, _⟩; refine ⟨hσ'₀ i, ?_⟩
  have hi : i.1 < Fintype.card (Fin d) := by rw [Fintype.card_fin]; exact lt_of_lt_of_le i.2 hτ
  have hK_le : gingerDiagK γ σ' i ≤ M_d ^ 2 / (γ ^ 2 + γ * M_d ^ 2) := by
    rw [hK i hi]; exact eigenvalues₀_le_of_le_smul_one (gingerIdealComplement_isHermitian γ α U σ g)
      (gingerIdealComplement_le_diagK_smul_one hγ hα₀ hα₁ hM hU hσ₀ hσM hg) ⟨i.1, hi⟩
  have hL := gingerSigmaOfK_gingerDiagK hγ hσ'₀ i
  have hR := gingerSigmaOfK_gingerDiagK hγ (σ := fun _ : Fin 1 ↦ M_d ^ 2)
    (fun _ ↦ pow_nonneg hM 2) 0
  rw [gingerSigmaOfK_def, gingerDiagK_def] at hL hR; rw [← hL, ← hR]
  exact gingerSigmaOfK_mono_on hγ
    (gingerDiagK_lt_inv hγ (σ := fun _ : Fin 1 ↦ M_d ^ 2) (fun _ ↦ pow_nonneg hM 2) 0) hK_le

/-- Two-sided Loewner sandwich `((γ + M_d^2)⁻¹ • 1 ≤ (gingerMatrix γ U σ)⁻¹ ≤ γ⁻¹ • 1)` when
`Uᵀ * U = 1` and `∀ i, 0 ≤ σ i ≤ M_d^2`. -/
theorem gingerMatrix_inv_loewner_sandwich {d τ : ℕ} {γ M_d : ℝ} (hγ : 0 < γ)
    {U : Matrix (Fin d) (Fin τ) ℝ} (hU : Uᵀ * U = 1) {σ : Fin τ → ℝ} (hσ₀ : ∀ i, 0 ≤ σ i)
    (hσM : ∀ i, σ i ≤ M_d ^ 2) :
    (γ + M_d ^ 2)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ (gingerMatrix γ U σ)⁻¹ ∧
      (gingerMatrix γ U σ)⁻¹ ≤ γ⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  have hlow : γ • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ gingerMatrix γ U σ := by
    rw [Matrix.le_iff, gingerMatrix_def, add_sub_cancel_left]; exact gingerUndamped_posSemidef U hσ₀
  have hhigh : gingerMatrix γ U σ ≤ (γ + M_d ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [Matrix.le_iff, gingerMatrix_def, add_smul]; simpa only [add_sub_add_left_eq_sub] using
      Matrix.le_iff.mp (gingerUndamped_le_smul_one hU (sq_nonneg M_d) hσM)
  rw [← inv_smul_one (add_pos_of_pos_of_nonneg hγ (sq_nonneg M_d)).ne', ← inv_smul_one hγ.ne']
  exact ⟨(gingerMatrix_posDef hγ U hσ₀).inv_le_inv hhigh,
    (Matrix.PosDef.one.smul hγ).inv_le_inv hlow⟩

/-- Exact spectral bounds for `(gingerMatrix γ U σ)⁻¹` when `τ < d`, `Uᵀ * U = 1`, and
`∀ i, 0 ≤ σ i ≤ M_d^2`: `λ_min ≥ (γ + M_d^2)⁻¹ > 0` and `λ_max = γ⁻¹`. -/
theorem eigenvalues₀_gingerMatrix_inv_bounds {d τ : ℕ} (hτ : τ < d) {γ M_d : ℝ} (hγ : 0 < γ)
    {U : Matrix (Fin d) (Fin τ) ℝ} (hU : Uᵀ * U = 1) {σ : Fin τ → ℝ}
    (hσ₀ : ∀ i, 0 ≤ σ i) (hσM : ∀ i, σ i ≤ M_d ^ 2) :
    let hInv : ((gingerMatrix γ U σ)⁻¹).IsHermitian :=
      (gingerMatrix_posDef hγ U hσ₀).inv.isHermitian
    let _ : Nonempty (Fin d) := ⟨⟨0, Nat.zero_lt_of_lt hτ⟩⟩
    0 < (γ + M_d ^ 2)⁻¹ ∧ (γ + M_d ^ 2)⁻¹ ≤ hInv.eigenvalues₀
        ⟨Fintype.card (Fin d) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ∧
      hInv.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = γ⁻¹ := by
  intro hInv _; obtain ⟨hlow, hhigh⟩ := gingerMatrix_inv_loewner_sandwich hγ hU hσ₀ hσM
  refine ⟨inv_pos.mpr (add_pos_of_pos_of_nonneg hγ (sq_nonneg M_d)), ?_, ?_⟩
  · set b := (isSymmetric_toEuclideanLin_iff.mpr hInv).eigenvectorBasis finrank_euclideanSpace
    let idx : Fin (Fintype.card (Fin d)) :=
      ⟨Fintype.card (Fin d) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    have hpsd := (Matrix.le_iff.mp hlow).dotProduct_mulVec_nonneg (b idx).ofLp
    rw [show ((gingerMatrix γ U σ)⁻¹ - (γ + M_d ^ 2)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) =
        -((γ + M_d ^ 2)⁻¹ • 1 - (gingerMatrix γ U σ)⁻¹) by abel, neg_mulVec, dotProduct_neg,
      isHermitian_eigenbasis_quad_sub hInv (γ + M_d ^ 2)⁻¹ idx, neg_sub] at hpsd; linarith
  · refine le_antisymm (eigenvalues₀_le_of_le_smul_one hInv hhigh ⟨0, Fintype.card_pos⟩) ?_
    obtain ⟨p, hp1, hpU⟩ := exists_unit_ortho_cols hτ U
    let pv : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 p
    have hmul_p : ((gingerMatrix γ U σ)⁻¹).toEuclideanLin pv = γ⁻¹ • pv := by
      ext r; have hv : (gingerMatrix γ U σ)⁻¹ *ᵥ p = γ⁻¹ • p := by
        rw [gingerMatrix_inv_eq_woodbury hγ hU hσ₀, gingerDrTMatrix_mulVec, gingerDrT_def,
          show (fun i ↦ gingerDiagK γ σ i * (Uᵀ *ᵥ p) i) = 0 by ext i; simp [hpU],
          mulVec_zero, sub_zero]
      simpa [pv, toEuclideanLin, toLpLin_apply] using congrFun hv r
    have hray := hInv.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq pv
    rwa [hmul_p, inner_smul_right, real_inner_self_eq_norm_sq, hp1, one_pow, mul_one,
      mul_one] at hray

/-- Iterative Ginger trajectory starting from `(U₀, 0)` and applying `gingerUpd` along `g`. -/
def gingerTrajectory {d τ : ℕ} (γ α : ℝ) (U₀ : Matrix (Fin d) (Fin τ) ℝ) (g : ℕ → Fin d → ℝ) :
    ℕ → Matrix (Fin d) (Fin τ) ℝ × (Fin τ → ℝ)
  | 0 => (U₀, 0)
  | t + 1 => let prev := gingerTrajectory γ α U₀ g t; gingerUpd γ α prev.1 prev.2 (g t)
/-- Base step `gingerTrajectory γ α U₀ g 0 = (U₀, 0)`. -/
@[simp] theorem gingerTrajectory_zero {d τ : ℕ} (γ α : ℝ) (U₀ : Matrix (Fin d) (Fin τ) ℝ)
    (g : ℕ → Fin d → ℝ) : gingerTrajectory γ α U₀ g 0 = (U₀, 0) := rfl
/-- Recursive step `gingerTrajectory γ α U₀ g (t + 1) = gingerUpd ...`. -/
@[simp] theorem gingerTrajectory_succ {d τ : ℕ} (γ α : ℝ) (U₀ : Matrix (Fin d) (Fin τ) ℝ)
    (g : ℕ → Fin d → ℝ) (t : ℕ) : gingerTrajectory γ α U₀ g (t + 1) =
    gingerUpd γ α (gingerTrajectory γ α U₀ g t).1 (gingerTrajectory γ α U₀ g t).2 (g t) := rfl

/-- **Key inductive spectral invariant**: for `τ < d`, `0 < γ`, `0 < α < 1`,
`0 < M_d`, `U₀ᵀ * U₀ = 1`, and `∀ t, ‖g t‖₂ ≤ M_d`, every iterate `(U_t, σ_t)` satisfies
`U_tᵀ * U_t = 1`, `0 ≤ σ_t i ≤ M_d^2`, `Antitone σ_t`, the two-sided Loewner sandwich, and
`λ_min ≥ (γ + M_d^2)⁻¹ > 0`, `λ_max = γ⁻¹`. -/
theorem gingerTrajectory_invariant {d τ : ℕ} (hτ : τ < d) {γ α M_d : ℝ} (hγ : 0 < γ)
    (hα₀ : 0 < α) (hα₁ : α < 1) (hM : 0 < M_d) {U₀ : Matrix (Fin d) (Fin τ) ℝ}
    (hU₀ : U₀ᵀ * U₀ = 1) (g : ℕ → Fin d → ℝ) (hg : ∀ t, ‖WithLp.toLp 2 (g t)‖ ≤ M_d) (t : ℕ) :
    let U_t := (gingerTrajectory γ α U₀ g t).1; let σ_t := (gingerTrajectory γ α U₀ g t).2
    let hInv : ((gingerMatrix γ U_t σ_t)⁻¹).IsHermitian := (gingerMatrix_isHermitian γ U_t σ_t).inv
    let _ : Nonempty (Fin d) := ⟨⟨0, Nat.zero_lt_of_lt hτ⟩⟩
    U_tᵀ * U_t = 1 ∧ (∀ i, 0 ≤ σ_t i ∧ σ_t i ≤ M_d ^ 2) ∧ Antitone σ_t ∧
      (γ + M_d ^ 2)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ (gingerMatrix γ U_t σ_t)⁻¹ ∧
      (gingerMatrix γ U_t σ_t)⁻¹ ≤ γ⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) ∧
      0 < (γ + M_d ^ 2)⁻¹ ∧ (γ + M_d ^ 2)⁻¹ ≤ hInv.eigenvalues₀
        ⟨Fintype.card (Fin d) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ∧
      hInv.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = γ⁻¹ := by
  have hstate : ∀ n, (gingerTrajectory γ α U₀ g n).1ᵀ * (gingerTrajectory γ α U₀ g n).1 = 1 ∧
      (∀ i, 0 ≤ (gingerTrajectory γ α U₀ g n).2 i ∧ (gingerTrajectory γ α U₀ g n).2 i ≤ M_d ^ 2) ∧
      Antitone (gingerTrajectory γ α U₀ g n).2 := fun n ↦ by
    induction n with
    | zero => exact ⟨hU₀, fun _ ↦ ⟨le_rfl, pow_nonneg hM.le 2⟩, fun _ _ _ ↦ le_rfl⟩
    | succ n ih =>
      rcases ih with ⟨hUn, hσn, _⟩
      have hstep := gingerUpd_satisfies_isGingerUpdateStep hτ hγ hα₀ hα₁ hUn (fun i ↦ (hσn i).1)
        (g n)
      rcases id hstep with ⟨_, hU', _, hanti', _, _⟩
      exact ⟨hU', fun i ↦ isGingerUpdateStep_preserves_bound hγ hα₀ hα₁ hM.le hUn
        (fun j ↦ (hσn j).1) (fun j ↦ (hσn j).2) (hg n) hstep i, hanti'⟩
  obtain ⟨hUt, hσt, hanti⟩ := hstate t
  obtain ⟨hlow, hhigh⟩ := gingerMatrix_inv_loewner_sandwich hγ hUt (fun i ↦ (hσt i).1)
    (fun i ↦ (hσt i).2)
  obtain ⟨hpos, hmin, hmax⟩ := eigenvalues₀_gingerMatrix_inv_bounds hτ hγ hUt (fun i ↦ (hσt i).1)
    (fun i ↦ (hσt i).2); exact ⟨hUt, hσt, hanti, hlow, hhigh, hpos, hmin, hmax⟩

end Rank1UpdateAndInvariant

/-! ### 5. Non-Vacuity Witness on `Fin 2` -/

section NonVacuityWitness

/-- Concrete `Fin 2` witness (`τ = 1`, `α = 1 / 2`, `γ = 1`): from `U₀ = [[1], [0]]` and gradients
`g 0 = ![1, 1]`, `g (t + 1) = ![1, -1]`, the trajectory keeps all invariants and hits `σ₁ 0 = 1`. -/
theorem nonvacuity_fin2_gingerUpdate : let U₀ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    let g : ℕ → Fin 2 → ℝ := fun t ↦ if t = 0 then ![1, 1] else ![1, -1]
    U₀ᵀ * U₀ = 1 ∧ (∀ t, ‖WithLp.toLp 2 (g t)‖ ≤ (2 : ℝ)) ∧
      (gingerTrajectory (1 : ℝ) (1 / 2) U₀ g 1).2 0 = 1 ∧
      (∀ t, let U_t := (gingerTrajectory (1 : ℝ) (1 / 2) U₀ g t).1
        let σ_t := (gingerTrajectory (1 : ℝ) (1 / 2) U₀ g t).2
        U_tᵀ * U_t = 1 ∧ (∀ i, 0 ≤ σ_t i ∧ σ_t i ≤ 4) ∧
          (5⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ (gingerMatrix 1 U_t σ_t)⁻¹ ∧
          (gingerMatrix 1 U_t σ_t)⁻¹ ≤ (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  let U₀ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
  let g : ℕ → Fin 2 → ℝ := fun t ↦ if t = 0 then ![1, 1] else ![1, -1]
  have hU₀ : U₀ᵀ * U₀ = 1 := by
    ext a b; fin_cases a; fin_cases b; simp [U₀, Matrix.mul_apply, Fin.sum_univ_two]
  have hg : ∀ t, ‖WithLp.toLp 2 (g t)‖ ≤ (2 : ℝ) := fun t ↦ by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) ?_
    rw [EuclideanSpace.norm_sq_eq]; dsimp only [g]
    split_ifs <;> simp [Fin.sum_univ_two] <;> norm_num
  have hσ1 : (gingerTrajectory (1 : ℝ) (1 / 2) U₀ g 1).2 0 = 1 := by
    rcases gingerUpd_satisfies_isGingerUpdateStep (d := 2) (τ := 1) (by omega) (γ := 1)
      (by norm_num) (α := 1 / 2) (by norm_num) (by norm_num) hU₀ (σ := 0) (fun _ ↦ le_rfl)
      (g 0) with ⟨_, _, hσ'0, _, hK, _⟩
    have hK0 := hK 0 (by rw [Fintype.card_fin]; omega)
    set S := gingerIdealComplement (1 : ℝ) (1 / 2) U₀ 0 (g 0)
    have hSH : S.IsHermitian := gingerIdealComplement_isHermitian _ _ _ _ _
    have hS_eq : S = vecMulVec (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) := by
      have hh : gingerDrT (1 / (1 / 2 : ℝ)) U₀ 0 (g 0) = fun _ : Fin 2 ↦ (1 / 2 : ℝ) := by
        ext i; fin_cases i <;> simp [g]
      have hβ : gingerBeta (1 / 2 : ℝ) (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (g 0) = 1 := by
        simp only [gingerBeta_def, g, ↓reduceIte, dotProduct, Fin.sum_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
      change gingerIdealComplement _ _ _ _ _ = _; rw [gingerIdealComplement_def, hh]
      dsimp only; rw [hβ]; ext i j; simp [vecMulVec_apply]
    have hle : hSH.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; omega⟩ ≤ 1 / 2 := by
      have hnorm : ‖WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 / 2 : ℝ))‖ ≤ 1 / Real.sqrt 2 := by
        refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
        rw [EuclideanSpace.norm_sq_eq, div_pow, one_pow, Real.sq_sqrt (by norm_num)]; simp; norm_num
      have hS_le : S ≤ (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        rw [hS_eq]; simpa [show (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) by
            rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]]
          using vecMulVec_le_norm_sq_smul_one hnorm
      exact eigenvalues₀_le_of_le_smul_one hSH hS_le ⟨0, by rw [Fintype.card_fin]; omega⟩
    have hge : 1 / 2 ≤ hSH.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; omega⟩ := by
      let v₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ ↦ 1 / Real.sqrt 2
      have hv₀ : ‖v₀‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [v₀]
      have hSv₀ : S.toEuclideanLin v₀ = (1 / 2 : ℝ) • v₀ := by
        ext i; fin_cases i <;>
          (dsimp [v₀]; rw [hS_eq]; simp [Matrix.mulVec, dotProduct, vecMulVec_apply]; ring)
      have hray := hSH.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq v₀
      rwa [hSv₀, inner_smul_right, real_inner_self_eq_norm_sq, hv₀, mul_one, mul_one] at hray
    set σ₁ := (gingerTrajectory (1 : ℝ) (1 / 2) U₀ g 1).2
    have hback := gingerSigmaOfK_gingerDiagK (γ := 1) (by norm_num) hσ'0 0
    change gingerSigmaOfK 1 (gingerDiagK 1 σ₁) 0 = σ₁ 0 at hback
    rw [← hback, gingerSigmaOfK_def, show gingerDiagK 1 σ₁ 0 = 1 / 2 from
      hK0.trans (le_antisymm hle hge)]; norm_num
  refine ⟨hU₀, hg, hσ1, fun t ↦ ?_⟩
  rcases gingerTrajectory_invariant (d := 2) (τ := 1) (by omega) (γ := 1) (by norm_num)
    (α := 1 / 2) (by norm_num) (by norm_num) (M_d := 2) (by norm_num) hU₀ g hg t with
    ⟨hUt, hσt, _, hlow, hhigh, _⟩
  exact ⟨hUt, fun i ↦ by simpa [show (2 : ℝ) ^ 2 = 4 by norm_num] using hσt i,
    by simpa [show ((1 : ℝ) + 2 ^ 2)⁻¹ = 5⁻¹ by norm_num] using hlow, by simpa using hhigh⟩

end NonVacuityWitness

end Papers.arxiv_2402_03295
