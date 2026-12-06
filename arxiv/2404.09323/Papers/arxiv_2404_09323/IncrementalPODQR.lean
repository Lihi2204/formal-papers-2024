module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuejian Li, John R. Singler, Xiaoming He,
   "Incremental data compression for PDE-constrained optimization with a data assimilation
   application", arXiv:2404.09323, https://arxiv.org/abs/2404.09323. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_09323.WeightedSVD

import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Incremental POD Online QR Decomposition and Core SVD Updates

Formalization of Section 2.2 (`\label{incremental}`) of Xuejian Li, John R. Singler, and
Xiaoming He, "Incremental data compression for PDE-constrained optimization with a data
assimilation application" (`arXiv:2404.09323`), built on
`Papers.arxiv_2404_09323.WeightedSVD`.

## Main declarations

* `Papers.arxiv_2404_09323.IncrementalPOD.appendCol`, `appendCols`, `appendDiagId`,
  `svTruncateCols`, `svTruncateMatrix`, `ipodResidual`, `ipodResidualNorm`, `ipodUnitResidual`,
  `ipodAuxMatrix`, `ipodQRMatrix`: block matrix constructors, weighted residuals, and online QR
  factors.
* `Papers.arxiv_2404_09323.IncrementalPOD.transpose_appendCol_mul_self_ipodUnitResidual`,
  `appendCol_eq_ipodQR`, `ipod_qr_decomposition`, `appendCols_mul_eq_block`,
  `appendDiagId_mul_eq_rowBlock`, `isCoreWeightedSVD_blockPTruncate`,
  `isCoreWeightedSVD_exactUpdate`, `ipodAuxMatrix_singularValues_interlace`,
  `isCoreWeightedSVD_svTruncate`: online QR decomposition, exact and `p`-truncated iPOD SVD
  updates, Cauchy singular-value interlacing, and `SV`-truncation preservation.

## Source correspondence

Section 2.2 (`\label{incremental}`) of `sn-article.tex`:
`\label{start}`, `\label{CD}`, `\label{ptt}`, `\label{2dnew}`, `\label{PODupdate3}`,
`\label{2dnew1}`, `\label{lm}`, `\label{PODupdate2}`, `\label{PODupdate}`.

## Formalization notes: None.
-/

@[expose] public section

open scoped InnerProductSpace ENNReal NNReal Matrix

namespace Papers.arxiv_2404_09323.IncrementalPOD

section BlockMatrices
variable {m n j l d s : ℕ}

/-- Append a single column `u : Fin m → ℝ` to `U : Matrix (Fin m) (Fin j) ℝ`. -/
def appendCol (U : Matrix (Fin m) (Fin j) ℝ) (u : Fin m → ℝ) : Matrix (Fin m) (Fin (j + 1)) ℝ :=
  Matrix.of fun i k ↦ Fin.snoc (α := fun _ ↦ ℝ) (U i) (u i) k

theorem appendCol_def (U : Matrix (Fin m) (Fin j) ℝ) (u : Fin m → ℝ) :
    appendCol U u = Matrix.of fun i k ↦ Fin.snoc (α := fun _ ↦ ℝ) (U i) (u i) k := rfl

@[simp, grind =] theorem appendCol_castSucc (U : Matrix (Fin m) (Fin j) ℝ) (u : Fin m → ℝ)
    (i : Fin m) (c : Fin j) : appendCol U u i c.castSucc = U i c := by simp [appendCol_def]

@[simp, grind =] theorem appendCol_last (U : Matrix (Fin m) (Fin j) ℝ) (u : Fin m → ℝ)
    (i : Fin m) : appendCol U u i (Fin.last j) = u i := by simp [appendCol_def]

@[simp, grind =] theorem transpose_appendCol_castSucc (U : Matrix (Fin m) (Fin j) ℝ)
    (u : Fin m → ℝ) (c : Fin j) : (appendCol U u)ᵀ c.castSucc = Uᵀ c := by ext i; simp

@[simp, grind =] theorem transpose_appendCol_last (U : Matrix (Fin m) (Fin j) ℝ) (u : Fin m → ℝ) :
    (appendCol U u)ᵀ (Fin.last j) = u := by ext i; simp

@[simp] theorem appendCol_zero : appendCol (0 : Matrix (Fin m) (Fin j) ℝ) (0 : Fin m → ℝ) = 0 := by
  ext i k; refine Fin.lastCases ?_ (fun _ ↦ ?_) k <;> simp

@[simp] theorem appendCol_add (U₁ U₂ : Matrix (Fin m) (Fin j) ℝ) (u₁ u₂ : Fin m → ℝ) :
    appendCol (U₁ + U₂) (u₁ + u₂) = appendCol U₁ u₁ + appendCol U₂ u₂ := by
  ext i k; refine Fin.lastCases ?_ (fun _ ↦ ?_) k <;> simp

@[simp] theorem appendCol_sub (U₁ U₂ : Matrix (Fin m) (Fin j) ℝ) (u₁ u₂ : Fin m → ℝ) :
    appendCol (U₁ - U₂) (u₁ - u₂) = appendCol U₁ u₁ - appendCol U₂ u₂ := by
  ext i k; refine Fin.lastCases ?_ (fun _ ↦ ?_) k <;> simp

/-- Append a block `B : Matrix (Fin m) (Fin d) ℝ` of columns to `U : Matrix (Fin m) (Fin j) ℝ`. -/
def appendCols (U : Matrix (Fin m) (Fin j) ℝ) (B : Matrix (Fin m) (Fin d) ℝ) :
    Matrix (Fin m) (Fin (j + d)) ℝ := Matrix.of fun i k ↦ Fin.addCases (U i) (B i) k

theorem appendCols_def (U : Matrix (Fin m) (Fin j) ℝ) (B : Matrix (Fin m) (Fin d) ℝ) :
    appendCols U B = Matrix.of fun i k ↦ Fin.addCases (U i) (B i) k := rfl

@[simp, grind =] theorem appendCols_castAdd (U : Matrix (Fin m) (Fin j) ℝ)
    (B : Matrix (Fin m) (Fin d) ℝ) (i : Fin m) (c : Fin j) :
    appendCols U B i (Fin.castAdd d c) = U i c := by simp [appendCols_def]

@[simp, grind =] theorem appendCols_natAdd (U : Matrix (Fin m) (Fin j) ℝ)
    (B : Matrix (Fin m) (Fin d) ℝ) (i : Fin m) (c : Fin d) :
    appendCols U B i (Fin.natAdd j c) = B i c := by simp [appendCols_def]

/-- Block-diagonal matrix `diag(W, I_d) : Matrix (Fin (j + d)) (Fin (l + d)) ℝ`. -/
def appendDiagId (W : Matrix (Fin j) (Fin l) ℝ) (d : ℕ) : Matrix (Fin (j + d)) (Fin (l + d)) ℝ :=
  Matrix.of fun r c ↦ Fin.addCases (fun r₁ ↦ Fin.addCases (fun c₁ ↦ W r₁ c₁) (fun _ ↦ 0) c)
    (fun r₂ ↦ Fin.addCases (fun _ ↦ 0) (fun c₂ ↦ (1 : Matrix (Fin d) (Fin d) ℝ) r₂ c₂) c) r

theorem appendDiagId_def (W : Matrix (Fin j) (Fin l) ℝ) (d : ℕ) :
    appendDiagId W d = Matrix.of fun r c ↦ Fin.addCases
      (fun r₁ ↦ Fin.addCases (fun c₁ ↦ W r₁ c₁) (fun _ ↦ 0) c)
      (fun r₂ ↦ Fin.addCases (fun _ ↦ 0) (fun c₂ ↦ (1 : Matrix (Fin d) (Fin d) ℝ) r₂ c₂) c) r :=
  rfl

@[simp, grind =] theorem appendDiagId_castAdd_castAdd (W : Matrix (Fin j) (Fin l) ℝ) (r : Fin j)
    (c : Fin l) : appendDiagId W d (Fin.castAdd d r) (Fin.castAdd d c) = W r c := by
  simp [appendDiagId_def]

@[simp, grind =] theorem appendDiagId_castAdd_natAdd (W : Matrix (Fin j) (Fin l) ℝ) (r : Fin j)
    (c : Fin d) : appendDiagId W d (Fin.castAdd d r) (Fin.natAdd l c) = 0 := by
  simp [appendDiagId_def]

@[simp, grind =] theorem appendDiagId_natAdd_castAdd (W : Matrix (Fin j) (Fin l) ℝ) (r : Fin d)
    (c : Fin l) : appendDiagId W d (Fin.natAdd j r) (Fin.castAdd d c) = 0 := by
  simp [appendDiagId_def]

@[simp, grind =] theorem appendDiagId_natAdd_natAdd (W : Matrix (Fin j) (Fin l) ℝ) (r c : Fin d) :
    appendDiagId W d (Fin.natAdd j r) (Fin.natAdd l c) =
      (1 : Matrix (Fin d) (Fin d) ℝ) r c := by simp [appendDiagId_def]

@[simp] theorem transpose_appendDiagId (W : Matrix (Fin j) (Fin l) ℝ) :
    (appendDiagId W d)ᵀ = appendDiagId Wᵀ d := by
  ext r c; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) r <;>
    refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) c <;> simp [Matrix.one_apply, eq_comm]

@[simp] theorem appendDiagId_mul_appendDiagId {k : ℕ} (W₁ : Matrix (Fin j) (Fin l) ℝ)
    (W₂ : Matrix (Fin l) (Fin k) ℝ) :
    appendDiagId W₁ d * appendDiagId W₂ d = appendDiagId (W₁ * W₂) d := by
  ext r c; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) r <;>
    refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) c <;>
    simp [Matrix.mul_apply, Fin.sum_univ_add, Matrix.one_apply]

@[simp] theorem appendDiagId_one : appendDiagId (1 : Matrix (Fin l) (Fin l) ℝ) d = 1 := by
  ext r c; refine Fin.addCases (fun r₁ ↦ ?_) (fun r₂ ↦ ?_) r <;>
    refine Fin.addCases (fun c₁ ↦ ?_) (fun c₂ ↦ ?_) c
  · simp [Matrix.one_apply, Fin.ext_iff]
  · simp [show Fin.castAdd d r₁ ≠ Fin.natAdd l c₂ from fun h ↦ by
      have hv := congrArg Fin.val h; simp at hv; omega]
  · simp [show Fin.natAdd l r₂ ≠ Fin.castAdd d c₁ from fun h ↦ by
      have hv := congrArg Fin.val h; simp at hv; omega]
  · simp [Matrix.one_apply, Fin.ext_iff]

/-- Row-block update formula for `diag(W, I_d) * W_Q`. -/
theorem appendDiagId_mul_eq_rowBlock (W : Matrix (Fin j) (Fin l) ℝ)
    (W_Q : Matrix (Fin (l + d)) (Fin s) ℝ) :
    (∀ (r : Fin j) (k : Fin s), (appendDiagId W d * W_Q) (Fin.castAdd d r) k =
      (W * W_Q.submatrix (Fin.castAdd d) id) r k) ∧
    (∀ (r : Fin d) (k : Fin s), (appendDiagId W d * W_Q) (Fin.natAdd j r) k =
      W_Q (Fin.natAdd l r) k) := by
  refine ⟨fun _ _ ↦ ?_, fun _ _ ↦ ?_⟩ <;>
    simp [Matrix.mul_apply, Fin.sum_univ_add, Matrix.one_apply]

/-- Truncate the final column of an `(l + 1)`-column matrix, retaining columns `0, ..., l - 1`. -/
def svTruncateCols (A : Matrix (Fin m) (Fin (l + 1)) ℝ) : Matrix (Fin m) (Fin l) ℝ :=
  Matrix.of fun i k ↦ A i k.castSucc

theorem svTruncateCols_def (A : Matrix (Fin m) (Fin (l + 1)) ℝ) :
    svTruncateCols A = Matrix.of fun i k ↦ A i k.castSucc := rfl

@[simp, grind =] theorem svTruncateCols_apply (A : Matrix (Fin m) (Fin (l + 1)) ℝ)
    (i : Fin m) (k : Fin l) : svTruncateCols A i k = A i k.castSucc := rfl

@[simp] theorem mul_svTruncateCols {p : ℕ} (A : Matrix (Fin p) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin (l + 1)) ℝ) :
    A * svTruncateCols B = svTruncateCols (A * B) := by ext i k; simp [Matrix.mul_apply]

/-- Rank-`l` SV-truncated matrix `V_{(:, 1:l)} * diag(σ_{1:l}) * W_{(:, 1:l)}ᵀ`. -/
def svTruncateMatrix (V : Matrix (Fin m) (Fin (l + 1)) ℝ) (σ : Fin (l + 1) → ℝ)
    (W : Matrix (Fin n) (Fin (l + 1)) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  svTruncateCols V * Matrix.diagonal (Fin.init σ) * (svTruncateCols W)ᵀ

theorem svTruncateMatrix_def (V : Matrix (Fin m) (Fin (l + 1)) ℝ) (σ : Fin (l + 1) → ℝ)
    (W : Matrix (Fin n) (Fin (l + 1)) ℝ) :
    svTruncateMatrix V σ W =
      svTruncateCols V * Matrix.diagonal (Fin.init σ) * (svTruncateCols W)ᵀ := rfl
end BlockMatrices

section OnlineQRAndUpdates
variable {m j l d s : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}

/-- Weighted orthogonal projection residual `u - (V * (Vᵀ * M)) *ᵥ u` of a new snapshot `u`. -/
def ipodResidual (M : Matrix (Fin m) (Fin m) ℝ) (V : Matrix (Fin m) (Fin l) ℝ)
    (u : Fin m → ℝ) : Fin m → ℝ := u - (V * (Vᵀ * M)) *ᵥ u

theorem ipodResidual_def (M : Matrix (Fin m) (Fin m) ℝ) (V : Matrix (Fin m) (Fin l) ℝ)
    (u : Fin m → ℝ) : ipodResidual M V u = u - (V * (Vᵀ * M)) *ᵥ u := rfl

@[simp, grind =] theorem ipodResidual_apply (M : Matrix (Fin m) (Fin m) ℝ)
    (V : Matrix (Fin m) (Fin l) ℝ) (u : Fin m → ℝ) (i : Fin m) :
    ipodResidual M V u i = u i - ((V * (Vᵀ * M)) *ᵥ u) i := rfl

/-- `M`-weighted norm `p = ‖u - V V* u‖_{ℝ^m_M}` of the iPOD projection residual. -/
noncomputable def ipodResidualNorm (hM : M.PosDef) (V : Matrix (Fin m) (Fin l) ℝ)
    (u : Fin m → ℝ) : ℝ :=
  ‖(WeightedEuclidean.ofVec (ipodResidual M V u) : WeightedEuclidean M hM)‖

theorem ipodResidualNorm_def (hM : M.PosDef) (V : Matrix (Fin m) (Fin l) ℝ) (u : Fin m → ℝ) :
    ipodResidualNorm hM V u =
      ‖(WeightedEuclidean.ofVec (ipodResidual M V u) : WeightedEuclidean M hM)‖ := rfl

/-- The iPOD projection residual norm is nonnegative. -/
theorem ipodResidualNorm_nonneg (hM : M.PosDef) (V : Matrix (Fin m) (Fin l) ℝ) (u : Fin m → ℝ) :
    0 ≤ ipodResidualNorm hM V u := norm_nonneg _

/-- Normalized residual vector `e = p⁻¹ • (u - V V* u)` in `ℝ^m_M`. -/
noncomputable def ipodUnitResidual (hM : M.PosDef) (V : Matrix (Fin m) (Fin l) ℝ)
    (u : Fin m → ℝ) : Fin m → ℝ := (ipodResidualNorm hM V u)⁻¹ • ipodResidual M V u

theorem ipodUnitResidual_def (hM : M.PosDef) (V : Matrix (Fin m) (Fin l) ℝ) (u : Fin m → ℝ) :
    ipodUnitResidual hM V u = (ipodResidualNorm hM V u)⁻¹ • ipodResidual M V u := rfl

/-- Auxiliary `(l + 1) × (l + 1)` upper-arrow matrix `[[diag σ, b], [0, p]]` in the iPOD QR step. -/
def ipodAuxMatrix (σ : Fin l → ℝ) (b : Fin l → ℝ) (p : ℝ) :
    Matrix (Fin (l + 1)) (Fin (l + 1)) ℝ :=
  Matrix.of fun r c ↦ Fin.snoc (α := fun _ ↦ ℝ)
    (fun r₁ ↦ Fin.snoc (α := fun _ ↦ ℝ) (fun c₁ ↦ Matrix.diagonal σ r₁ c₁) (b r₁) c)
    (Fin.snoc (α := fun _ ↦ ℝ) (fun _ ↦ 0) p c) r

theorem ipodAuxMatrix_def (σ : Fin l → ℝ) (b : Fin l → ℝ) (p : ℝ) :
    ipodAuxMatrix σ b p = Matrix.of fun r c ↦ Fin.snoc (α := fun _ ↦ ℝ)
      (fun r₁ ↦ Fin.snoc (α := fun _ ↦ ℝ) (fun c₁ ↦ Matrix.diagonal σ r₁ c₁) (b r₁) c)
      (Fin.snoc (α := fun _ ↦ ℝ) (fun _ ↦ 0) p c) r := rfl

@[simp, grind =] theorem ipodAuxMatrix_castSucc_castSucc (σ : Fin l → ℝ) (b : Fin l → ℝ) (p : ℝ)
    (r c : Fin l) : ipodAuxMatrix σ b p r.castSucc c.castSucc = Matrix.diagonal σ r c := by
  simp [ipodAuxMatrix_def]

@[simp, grind =] theorem ipodAuxMatrix_castSucc_last (σ : Fin l → ℝ) (b : Fin l → ℝ) (p : ℝ)
    (r : Fin l) : ipodAuxMatrix σ b p r.castSucc (Fin.last l) = b r := by simp [ipodAuxMatrix_def]

@[simp, grind =] theorem ipodAuxMatrix_last_castSucc (σ : Fin l → ℝ) (b : Fin l → ℝ) (p : ℝ)
    (c : Fin l) : ipodAuxMatrix σ b p (Fin.last l) c.castSucc = 0 := by simp [ipodAuxMatrix_def]

@[simp, grind =] theorem ipodAuxMatrix_last_last (σ : Fin l → ℝ) (b : Fin l → ℝ) (p : ℝ) :
    ipodAuxMatrix σ b p (Fin.last l) (Fin.last l) = p := by simp [ipodAuxMatrix_def]

/-- Concrete `(l + 1) × (l + 1)` QR middle factor `[[diag σ, Vᵀ M u], [0, p]]` for `u`. -/
noncomputable def ipodQRMatrix (hM : M.PosDef) (V : Matrix (Fin m) (Fin l) ℝ) (σ : Fin l → ℝ)
    (u : Fin m → ℝ) : Matrix (Fin (l + 1)) (Fin (l + 1)) ℝ :=
  ipodAuxMatrix σ ((Vᵀ * M) *ᵥ u) (ipodResidualNorm hM V u)

theorem ipodQRMatrix_def (hM : M.PosDef) (V : Matrix (Fin m) (Fin l) ℝ) (σ : Fin l → ℝ)
    (u : Fin m → ℝ) :
    ipodQRMatrix hM V σ u = ipodAuxMatrix σ ((Vᵀ * M) *ᵥ u) (ipodResidualNorm hM V u) := rfl

private theorem mulVec_ipodResidual_eq_zero {V : Matrix (Fin m) (Fin l) ℝ} (hV : Vᵀ * M * V = 1)
    (u : Fin m → ℝ) : (Vᵀ * M) *ᵥ ipodResidual M V u = 0 := by
  rw [ipodResidual_def, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
    show (Vᵀ * M) * (V * (Vᵀ * M)) = (Vᵀ * M * V) * (Vᵀ * M) by simp [Matrix.mul_assoc],
    hV, Matrix.one_mul, sub_self]

/-- When `Vᵀ * M * V = 1` and `0 < ipodResidualNorm hM V u`, `[V  e]` is `M`-orthonormal. -/
theorem transpose_appendCol_mul_self_ipodUnitResidual (hM : M.PosDef)
    {V : Matrix (Fin m) (Fin l) ℝ} {u : Fin m → ℝ}
    (hV : Vᵀ * M * V = 1) (hp : 0 < ipodResidualNorm hM V u) :
    (appendCol V (ipodUnitResidual hM V u))ᵀ * M * appendCol V (ipodUnitResidual hM V u) = 1 := by
  have horth : (Vᵀ * M) *ᵥ ipodUnitResidual hM V u = 0 := by
    rw [ipodUnitResidual_def, Matrix.mulVec_smul, mulVec_ipodResidual_eq_zero hV, smul_zero]
  have hunit : ipodUnitResidual hM V u ⬝ᵥ M *ᵥ ipodUnitResidual hM V u = 1 := by
    rw [← WeightedEuclidean.toVec_ofVec (M := M) (hM := hM) (ipodUnitResidual hM V u),
      ← WeightedEuclidean.norm_sq_eq, ipodUnitResidual_def]
    have hsmul : (WeightedEuclidean.ofVec ((ipodResidualNorm hM V u)⁻¹ • ipodResidual M V u) :
        WeightedEuclidean M hM) =
        (ipodResidualNorm hM V u)⁻¹ • WeightedEuclidean.ofVec (ipodResidual M V u) := rfl
    rw [hsmul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), ← ipodResidualNorm_def,
      inv_mul_cancel₀ hp.ne', one_pow]
  ext r c; refine Fin.lastCases ?_ (fun r₁ ↦ ?_) r <;> refine Fin.lastCases ?_ (fun c₁ ↦ ?_) c
  · rw [Matrix.mul_assoc]; simpa [Matrix.mul_apply, dotProduct, Matrix.mulVec] using hunit
  · have hsym : ipodUnitResidual hM V u ⬝ᵥ M *ᵥ Vᵀ c₁ =
        ((Vᵀ * M) *ᵥ ipodUnitResidual hM V u) c₁ :=
      calc ipodUnitResidual hM V u ⬝ᵥ M *ᵥ Vᵀ c₁
          = (Vᵀ c₁ ᵥ* Mᵀ) ⬝ᵥ ipodUnitResidual hM V u := by
              rw [dotProduct_comm, Matrix.vecMul_transpose]
        _ = Vᵀ c₁ ⬝ᵥ M *ᵥ ipodUnitResidual hM V u := by
              rw [hM.isHermitian.isSymm.eq, ← Matrix.dotProduct_mulVec]
        _ = ((Vᵀ * M) *ᵥ ipodUnitResidual hM V u) c₁ := by rw [← Matrix.mulVec_mulVec]; rfl
    have hentry : ((appendCol V (ipodUnitResidual hM V u))ᵀ * M *
        appendCol V (ipodUnitResidual hM V u)) (Fin.last l) c₁.castSucc =
        ipodUnitResidual hM V u ⬝ᵥ M *ᵥ Vᵀ c₁ := by
      rw [Matrix.mul_assoc]; simp [Matrix.mul_apply, dotProduct, Matrix.mulVec]
    rw [hentry, hsym, horth, Pi.zero_apply, Matrix.one_apply_ne (Fin.ne_of_gt c₁.castSucc_lt_last)]
  · have hentry : ((appendCol V (ipodUnitResidual hM V u))ᵀ * M *
        appendCol V (ipodUnitResidual hM V u)) r₁.castSucc (Fin.last l) =
        ((Vᵀ * M) *ᵥ ipodUnitResidual hM V u) r₁ := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]
    rw [hentry, horth, Pi.zero_apply, Matrix.one_apply_ne (Fin.ne_of_lt r₁.castSucc_lt_last)]
  · rw [show ((appendCol V (ipodUnitResidual hM V u))ᵀ * M *
      appendCol V (ipodUnitResidual hM V u)) r₁.castSucc c₁.castSucc = (Vᵀ * M * V) r₁ c₁ by
        simp [Matrix.mul_apply], hV]; simp [Matrix.one_apply]

/-- Online QR factorization `[U  u] = [V  e] * ipodQRMatrix * diag(Wᵀ, 1)`. -/
theorem appendCol_eq_ipodQR (hM : M.PosDef) {U : Matrix (Fin m) (Fin j) ℝ}
    {V : Matrix (Fin m) (Fin l) ℝ} {σ : Fin l → ℝ} {W : Matrix (Fin j) (Fin l) ℝ}
    (hU : U = V * Matrix.diagonal σ * Wᵀ) (u : Fin m → ℝ) :
    appendCol U u =
      appendCol V (ipodUnitResidual hM V u) * ipodQRMatrix hM V σ u * (appendDiagId W 1)ᵀ := by
  have hpe : ipodResidualNorm hM V u • ipodUnitResidual hM V u = ipodResidual M V u := by
    by_cases hp0 : ipodResidualNorm hM V u = 0
    · have hres0 : ipodResidual M V u = 0 := by
        rw [ipodResidualNorm_def, norm_eq_zero] at hp0; exact congrArg WeightedEuclidean.toVec hp0
      simp [hp0, hres0]
    · rw [ipodUnitResidual_def, smul_smul, mul_inv_cancel₀ hp0, one_smul]
  have hcast_l (x : Fin l) : (x.castSucc : Fin (l + 1)) = Fin.castAdd 1 x := rfl
  have hlast_l : (Fin.last l : Fin (l + 1)) = Fin.natAdd l 0 := Fin.ext (by simp)
  ext i k; refine Fin.lastCases ?_ (fun c ↦ ?_) k
  · rw [appendCol_last, show (Fin.last j : Fin (j + 1)) = Fin.natAdd j 0 from Fin.ext (by simp),
      transpose_appendDiagId]
    simp only [Matrix.mul_apply, Fin.sum_univ_castSucc, appendCol_castSucc, appendCol_last,
      ipodQRMatrix_def, ipodAuxMatrix_castSucc_castSucc, ipodAuxMatrix_castSucc_last,
      ipodAuxMatrix_last_castSucc, ipodAuxMatrix_last_last]
    simp only [hcast_l, hlast_l, appendDiagId_castAdd_natAdd, appendDiagId_natAdd_natAdd,
      Matrix.one_apply_eq, mul_zero, mul_one, Finset.sum_const_zero, zero_add, add_zero]
    have hproj := congrFun (Matrix.mulVec_mulVec u V (Vᵀ * M)) i
    have hpe_i := congrFun hpe i
    simp only [Pi.smul_apply, smul_eq_mul, ipodResidual_apply] at hpe_i
    linarith [show ∑ x : Fin l, V i x * ((Vᵀ * M) *ᵥ u) x = ((V * (Vᵀ * M)) *ᵥ u) i from hproj]
  · rw [appendCol_castSucc, hU, show (c.castSucc : Fin (j + 1)) = Fin.castAdd 1 c from rfl,
      transpose_appendDiagId]
    simp only [Matrix.mul_apply, Fin.sum_univ_castSucc, appendCol_castSucc, appendCol_last,
      ipodQRMatrix_def, ipodAuxMatrix_castSucc_castSucc, ipodAuxMatrix_castSucc_last,
      ipodAuxMatrix_last_castSucc, ipodAuxMatrix_last_last]
    simp only [hcast_l, hlast_l, appendDiagId_castAdd_castAdd, appendDiagId_natAdd_castAdd,
      Matrix.transpose_apply, mul_zero, add_zero]

/-- Combined online `M`-weighted QR decomposition of `[U  u]`. -/
theorem ipod_qr_decomposition (hM : M.PosDef) {U : Matrix (Fin m) (Fin j) ℝ}
    {V : Matrix (Fin m) (Fin l) ℝ} {σ : Fin l → ℝ} {W : Matrix (Fin j) (Fin l) ℝ}
    (hU : U = V * Matrix.diagonal σ * Wᵀ) (hV : Vᵀ * M * V = 1) {u : Fin m → ℝ}
    (hp : 0 < ipodResidualNorm hM V u) :
    (appendCol V (ipodUnitResidual hM V u))ᵀ * M * appendCol V (ipodUnitResidual hM V u) = 1 ∧
      appendCol U u = appendCol V (ipodUnitResidual hM V u) *
        (ipodQRMatrix hM V σ u * (appendDiagId W 1)ᵀ) ∧
      appendCol U u =
        appendCol V (ipodUnitResidual hM V u) * ipodQRMatrix hM V σ u * (appendDiagId W 1)ᵀ :=
  ⟨transpose_appendCol_mul_self_ipodUnitResidual hM hV hp,
    (appendCol_eq_ipodQR hM hU u).trans (Matrix.mul_assoc _ _ _), appendCol_eq_ipodQR hM hU u⟩

/-- Block `p`-truncation factorization `[U  V*B] = V * [diag σ  B] * diag(Wᵀ, I_d)`. -/
theorem appendCols_mul_eq_block {U : Matrix (Fin m) (Fin j) ℝ} {V : Matrix (Fin m) (Fin l) ℝ}
    {σ : Fin l → ℝ} {W : Matrix (Fin j) (Fin l) ℝ} (hU : U = V * Matrix.diagonal σ * Wᵀ)
    (B : Matrix (Fin l) (Fin d) ℝ) :
    appendCols U (V * B) = V * appendCols (Matrix.diagonal σ) B * (appendDiagId W d)ᵀ := by
  ext i k; rw [transpose_appendDiagId]; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) k
  · rw [appendCols_castAdd, hU]; simp [Matrix.mul_apply, Fin.sum_univ_add]
  · rw [appendCols_natAdd]; simp [Matrix.mul_apply, Fin.sum_univ_add, Matrix.one_apply]

private theorem posDef_one_fin (n : ℕ) : (1 : Matrix (Fin n) (Fin n) ℝ).PosDef := by
  rw [← Matrix.diagonal_one]; exact Matrix.posDef_diagonal_iff.mpr fun _ ↦ zero_lt_one

/-- Block `p`-truncation SVD update preserving core `M`-weighted SVD structure on `[U  V*B]`. -/
theorem isCoreWeightedSVD_blockPTruncate {U : Matrix (Fin m) (Fin j) ℝ}
    {V : Matrix (Fin m) (Fin l) ℝ} {σ : Fin l → ℝ} {W : Matrix (Fin j) (Fin l) ℝ}
    {B : Matrix (Fin l) (Fin d) ℝ} {V_Q : Matrix (Fin l) (Fin s) ℝ} {σ_Q : Fin s → ℝ}
    {W_Q : Matrix (Fin (l + d)) (Fin s) ℝ} (hU : U = V * Matrix.diagonal σ * Wᵀ)
    (hV : Vᵀ * M * V = 1) (hW : Wᵀ * W = 1)
    (hQ : IsCoreWeightedSVD 1 (appendCols (Matrix.diagonal σ) B) V_Q σ_Q W_Q) :
    IsCoreWeightedSVD M (appendCols U (V * B)) (V * V_Q) σ_Q (appendDiagId W d * W_Q) := by
  obtain ⟨hQ_eq, hVQ, hWQ, hanti, hpos⟩ := hQ
  refine ⟨?_, ?_, ?_, hanti, hpos⟩
  · rw [appendCols_mul_eq_block hU B, hQ_eq, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
  · rw [show (V * V_Q)ᵀ * M * (V * V_Q) = V_Qᵀ * (Vᵀ * M * V) * V_Q by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc], hV]; exact hVQ
  · rw [show (appendDiagId W d * W_Q)ᵀ * (appendDiagId W d * W_Q) =
      W_Qᵀ * ((appendDiagId W d)ᵀ * appendDiagId W d) * W_Q by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc],
      transpose_appendDiagId, appendDiagId_mul_appendDiagId, hW, appendDiagId_one,
      Matrix.mul_one, hWQ]

/-- Exact iPOD SVD update producing an exact core `M`-weighted SVD of `[U  u]`. -/
theorem isCoreWeightedSVD_exactUpdate (hM : M.PosDef) {U : Matrix (Fin m) (Fin j) ℝ}
    {V : Matrix (Fin m) (Fin l) ℝ} {σ : Fin l → ℝ} {W : Matrix (Fin j) (Fin l) ℝ}
    {u : Fin m → ℝ} {V_Q W_Q : Matrix (Fin (l + 1)) (Fin s) ℝ} {σ_Q : Fin s → ℝ}
    (hU : U = V * Matrix.diagonal σ * Wᵀ) (hV : Vᵀ * M * V = 1) (hW : Wᵀ * W = 1)
    (hp : 0 < ipodResidualNorm hM V u)
    (hQ : IsCoreWeightedSVD 1 (ipodQRMatrix hM V σ u) V_Q σ_Q W_Q) :
    IsCoreWeightedSVD M (appendCol U u)
      (appendCol V (ipodUnitResidual hM V u) * V_Q) σ_Q (appendDiagId W 1 * W_Q) := by
  obtain ⟨hQ_eq, hVQ, hWQ, hanti, hpos⟩ := hQ
  have hVe := transpose_appendCol_mul_self_ipodUnitResidual hM hV hp
  refine ⟨?_, ?_, ?_, hanti, hpos⟩
  · rw [appendCol_eq_ipodQR hM hU u, hQ_eq, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
  · rw [show (appendCol V (ipodUnitResidual hM V u) * V_Q)ᵀ * M *
      (appendCol V (ipodUnitResidual hM V u) * V_Q) =
      V_Qᵀ * ((appendCol V (ipodUnitResidual hM V u))ᵀ * M *
        appendCol V (ipodUnitResidual hM V u)) * V_Q by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc], hVe]; exact hVQ
  · rw [show (appendDiagId W 1 * W_Q)ᵀ * (appendDiagId W 1 * W_Q) =
      W_Qᵀ * ((appendDiagId W 1)ᵀ * appendDiagId W 1) * W_Q by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc],
      transpose_appendDiagId, appendDiagId_mul_appendDiagId, hW, appendDiagId_one,
      Matrix.mul_one, hWQ]

/-- Singular value interlacing and residual bound for `ipodAuxMatrix σ b p`:
`μ (Fin.last l) ≤ p`, `μ i.succ ≤ σ i`, and `σ i ≤ μ i.castSucc` for every `i : Fin l`. -/
theorem ipodAuxMatrix_singularValues_interlace {σ : Fin l → ℝ} {b : Fin l → ℝ} {p : ℝ}
    {V_Q W_Q : Matrix (Fin (l + 1)) (Fin (l + 1)) ℝ} {μ : Fin (l + 1) → ℝ}
    (hσ_anti : Antitone σ) (hσ_pos : ∀ i : Fin l, 0 < σ i) (hp : 0 < p)
    (hQ : IsCoreWeightedSVD 1 (ipodAuxMatrix σ b p) V_Q μ W_Q) :
    μ (Fin.last l) ≤ p ∧ (∀ i : Fin l, μ i.succ ≤ σ i) ∧ (∀ i : Fin l, σ i ≤ μ i.castSucc) := by
  let h1_l := posDef_one_fin l; let h1_l1 := posDef_one_fin (l + 1)
  let T := weightedMatrixOp h1_l1 (ipodAuxMatrix σ b p)
  let D := weightedMatrixOp h1_l (Matrix.diagonal σ)
  have hD_svd : IsCoreWeightedSVD 1 (Matrix.diagonal σ) 1 σ 1 :=
    ⟨by simp, by simp, by simp, hσ_anti, hσ_pos⟩
  have hT_sv (k : Fin (l + 1)) : (T.singularValue k.1 : ℝ) = μ k := by
    rw [T.singularValue_eq_linearMap_singularValues]
    simpa [k.2] using hQ.singularValues_eq h1_l1 k.1
  have hD_sv (i : Fin l) : (D.singularValue i.1 : ℝ) = σ i := by
    rw [D.singularValue_eq_linearMap_singularValues]
    simpa [i.2] using hD_svd.singularValues_eq h1_l i.1
  let iotaDom : EuclideanSpace ℝ (Fin l) →L[ℝ] EuclideanSpace ℝ (Fin (l + 1)) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x ↦ WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) x.ofLp 0)
        map_add' := fun _ _ ↦ by ext k; refine Fin.lastCases ?_ (fun _ ↦ ?_) k <;> simp
        map_smul' := fun _ _ ↦ by ext k; refine Fin.lastCases ?_ (fun _ ↦ ?_) k <;> simp }
  let projDom : EuclideanSpace ℝ (Fin (l + 1)) →L[ℝ] EuclideanSpace ℝ (Fin l) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun y ↦ WithLp.toLp 2 fun i ↦ y.ofLp i.castSucc
        map_add' := fun _ _ ↦ by ext i; simp
        map_smul' := fun _ _ ↦ by ext i; simp }
  let iotaCod : WeightedEuclidean 1 h1_l →L[ℝ] WeightedEuclidean 1 h1_l1 :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x ↦ WeightedEuclidean.ofVec (Fin.snoc (α := fun _ ↦ ℝ) x.toVec 0)
        map_add' := fun _ _ ↦ by ext k; refine Fin.lastCases ?_ (fun _ ↦ ?_) k <;> simp
        map_smul' := fun _ _ ↦ by ext k; refine Fin.lastCases ?_ (fun _ ↦ ?_) k <;> simp }
  let projCod : WeightedEuclidean 1 h1_l1 →L[ℝ] WeightedEuclidean 1 h1_l :=
    LinearMap.toContinuousLinearMap
      { toFun := fun y ↦ WeightedEuclidean.ofVec fun i ↦ y.toVec i.castSucc
        map_add' := fun _ _ ↦ by ext i; simp
        map_smul' := fun _ _ ↦ by ext i; simp }
  have hiotaDom_norm : ‖iotaDom‖₊ ≤ 1 := ContinuousLinearMap.opNNNorm_le_bound _ 1 fun x ↦ by
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_one, one_mul]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
      simp [iotaDom])
  have hprojDom_norm : ‖projDom‖₊ ≤ 1 := ContinuousLinearMap.opNNNorm_le_bound _ 1 fun y ↦ by
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_one, one_mul]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
      simpa [projDom] using sq_nonneg ‖y.ofLp (Fin.last l)‖)
  have hiotaCod_norm : ‖iotaCod‖₊ ≤ 1 := ContinuousLinearMap.opNNNorm_le_bound _ 1 fun x ↦ by
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_one, one_mul]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
      rw [WeightedEuclidean.norm_sq_eq, WeightedEuclidean.norm_sq_eq]
      simp [iotaCod, dotProduct, Fin.sum_univ_castSucc])
  have hprojCod_norm : ‖projCod‖₊ ≤ 1 := ContinuousLinearMap.opNNNorm_le_bound _ 1 fun y ↦ by
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_one, one_mul]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [WeightedEuclidean.norm_sq_eq, WeightedEuclidean.norm_sq_eq]
    simp only [projCod, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      WeightedEuclidean.toVec_ofVec, Matrix.one_mulVec, dotProduct, Fin.sum_univ_castSucc]
    linarith [mul_self_nonneg (y.toVec (Fin.last l))]
  refine ⟨?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · let S' := iotaCod ∘L projCod ∘L T; let R' := T - S'
    have hS'_rank : S'.rank ≤ l := by
      rw [show S'.rank = _ from (Module.finrank_eq_rank _ _).symm]
      exact Nat.cast_le.mpr ((Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)).trans
        (iotaCod.toLinearMap.finrank_range_le.trans WeightedEuclidean.finrank_eq.le))
    have hR'_norm : ‖R'‖ ≤ p := ContinuousLinearMap.opNorm_le_bound _ hp.le fun y ↦ by
      refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hp.le (norm_nonneg _))).mp ?_
      rw [WeightedEuclidean.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Matrix.one_mulVec,
        dotProduct, Fin.sum_univ_castSucc]
      have hvec (k : Fin (l + 1)) :
          (R' y).toVec k = if k = Fin.last l then p * y.ofLp (Fin.last l) else 0 := by
        refine Fin.lastCases ?_ (fun c ↦ ?_) k
        · simp [R', S', T, iotaCod, projCod, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
        · simp [R', S', iotaCod, projCod, Fin.ne_of_lt c.castSucc_lt_last]
      have hsum0 : ∑ c : Fin l, (R' y).toVec c.castSucc * (R' y).toVec c.castSucc = 0 :=
        Finset.sum_eq_zero fun c _ ↦ by simp [hvec c.castSucc, Fin.ne_of_lt c.castSucc_lt_last]
      simp only [hsum0, zero_add, hvec (Fin.last l), reduceIte, Fin.sum_univ_castSucc]
      have hnn : 0 ≤ ∑ c : Fin l, ‖y.ofLp c.castSucc‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hyl : ‖y.ofLp (Fin.last l)‖ ^ 2 = y.ofLp (Fin.last l) ^ 2 := by
        rw [Real.norm_eq_abs, sq_abs]
      nlinarith
    have hadd : T.singularValue l ≤ ‖R'‖₊ := by
      simpa [R', add_sub_cancel, ContinuousLinearMap.singularValue_eq_zero_of_rank_le hS'_rank]
        using ContinuousLinearMap.singularValue_add_index_le S' R' l 0
    have hreal : (T.singularValue l : ℝ) ≤ ‖R'‖ := by exact_mod_cast hadd
    linarith [show (T.singularValue l : ℝ) = μ (Fin.last l) from hT_sv (Fin.last l)]
  · let S := iotaCod ∘L D ∘L projDom; let R := T - S
    let vcol : WeightedEuclidean 1 h1_l1 :=
      WeightedEuclidean.ofVec (Fin.snoc (α := fun _ ↦ ℝ) b p)
    have hR_eq (y : EuclideanSpace ℝ (Fin (l + 1))) : R y = y.ofLp (Fin.last l) • vcol := by
      ext k; refine Fin.lastCases ?_ (fun _ ↦ ?_) k
      · simp [R, S, T, iotaCod, vcol, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, mul_comm]
      · simp [R, S, T, D, iotaCod, projDom, vcol, Matrix.mulVec, dotProduct,
          Fin.sum_univ_castSucc, Matrix.diagonal_apply, mul_comm]
    have hR_rank : R.rank ≤ (1 : ℕ) := by
      classical
      have hsub : LinearMap.range R.toLinearMap ≤
          Submodule.span ℝ (({vcol} : Finset _) : Set _) := by
        rintro _ ⟨y, rfl⟩; rw [Finset.coe_singleton]
        exact Submodule.mem_span_singleton.mpr ⟨y.ofLp (Fin.last l), (hR_eq y).symm⟩
      rw [show R.rank = _ from (Module.finrank_eq_rank _ _).symm]
      exact Nat.cast_le.mpr ((Submodule.finrank_mono hsub).trans
        ((finrank_span_finset_le_card _).trans (by simp)))
    have hS_le : S.singularValue i.1 ≤ D.singularValue i.1 :=
      (ContinuousLinearMap.singularValue_comp_comp_le iotaCod D projDom i.1).trans (by
        calc ‖iotaCod‖₊ * D.singularValue i.1 * ‖projDom‖₊
            ≤ 1 * D.singularValue i.1 * 1 := by gcongr
          _ = D.singularValue i.1 := by simp)
    have hadd : T.singularValue (i.1 + 1) ≤ S.singularValue i.1 := by
      simpa [R, add_sub_cancel, ContinuousLinearMap.singularValue_eq_zero_of_rank_le hR_rank]
        using ContinuousLinearMap.singularValue_add_index_le S R i.1 1
    have hreal : (T.singularValue (i.1 + 1) : ℝ) ≤ (D.singularValue i.1 : ℝ) :=
      NNReal.coe_le_coe.mpr (hadd.trans hS_le)
    linarith [show (T.singularValue (i.1 + 1) : ℝ) = μ i.succ from hT_sv i.succ, hD_sv i]
  · have hD_eq : D = projCod ∘L T ∘L iotaDom := by
      ext x k; simp [D, T, projCod, iotaDom, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
    have hle : D.singularValue i.1 ≤ T.singularValue i.1 := by
      rw [hD_eq]
      exact (ContinuousLinearMap.singularValue_comp_comp_le projCod T iotaDom i.1).trans
        (by calc ‖projCod‖₊ * T.singularValue i.1 * ‖iotaDom‖₊
              ≤ 1 * T.singularValue i.1 * 1 := by gcongr
            _ = T.singularValue i.1 := by simp)
    have hreal : (D.singularValue i.1 : ℝ) ≤ (T.singularValue i.1 : ℝ) := NNReal.coe_le_coe.mpr hle
    linarith [show (T.singularValue i.1 : ℝ) = μ i.castSucc from hT_sv i.castSucc, hD_sv i]

/-- Truncating the `(l + 1)`-th singular component yields a rank-`l` core `M`-weighted SVD. -/
theorem isCoreWeightedSVD_svTruncate {n : ℕ} {U : Matrix (Fin m) (Fin n) ℝ}
    {V : Matrix (Fin m) (Fin (l + 1)) ℝ} {σ : Fin (l + 1) → ℝ}
    {W : Matrix (Fin n) (Fin (l + 1)) ℝ} (hSVD : IsCoreWeightedSVD M U V σ W) :
    IsCoreWeightedSVD M (svTruncateMatrix V σ W)
      (svTruncateCols V) (Fin.init σ) (svTruncateCols W) := by
  obtain ⟨_, hVMV, hWW, hanti, hpos⟩ := hSVD
  refine ⟨rfl, ?_, ?_, fun _ _ hik ↦ hanti (Fin.castSucc_le_castSucc_iff.mpr hik),
    fun i ↦ hpos i.castSucc⟩
  · ext i k; rw [show ((svTruncateCols V)ᵀ * M * svTruncateCols V) i k =
      (Vᵀ * M * V) i.castSucc k.castSucc by simp [Matrix.mul_apply], hVMV]; simp [Matrix.one_apply]
  · ext i k; rw [show ((svTruncateCols W)ᵀ * svTruncateCols W) i k =
      (Wᵀ * W) i.castSucc k.castSucc by simp [Matrix.mul_apply], hWW]; simp [Matrix.one_apply]
end OnlineQRAndUpdates

end Papers.arxiv_2404_09323.IncrementalPOD
