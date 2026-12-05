module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carmela Scalone, Lukas Einkemmer, Jonas
   Kusch, Ryan G. McClarren, "A Multi-fidelity Adaptive Dynamical Low-Rank Based Optimization
   Algorithm for Fission Criticality Problems", arXiv:2409.14938,
   https://arxiv.org/abs/2409.14938, DOI: https://doi.org/10.1007/s10915-025-02907-z. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.TensorProduct.ModeProduct
public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import PaperLib.NumericalAnalysis.LinearAlgebra.MultitermSylvester

/-!
# Dynamical Low-Rank Power Method for Multigroup Neutron Diffusion Criticality

Formalization of Section 1.1 (*A low rank power method*) and Remark 2 of Scalone, Einkemmer,
Kusch, and McClarren, *A multi-fidelity adaptive dynamical low-rank based optimization algorithm for
fission criticality problems* (`template.tex`, lines 358–388 and
477–480), built over `Mathlib`, `TauCeti.Analysis.Matrix.Frobenius`, and `PaperLib`.

## Main declarations

* **Representation & normalization**: `lowRankEval`, `isOrthonormalCols_iff_isUnitaryCols`,
  `frobeniusInner_lowRankEval_eq`, `frobeniusNorm_lowRankEval_eq`, `rank_lowRankEval_le`, `basisK`,
  `basisL`, `normalizeCore`, `norm_normalizeCore_eq_one`, `frobeniusNorm_lowRankEval_normalizeCore`,
  `lowRankEval_eq_smul_normalizeCore`, `dlrpConverged`.
* **Projected operators**: `projOp`, `lossSysOp`, `fissionSysOp`,
  `twoSidedProjOp_multitermSylvesterMap`, `twoSidedProjOp_lossSysOp`,
  `twoSidedProjOp_fissionSysOp`.
* **K-step, L-step, S-step & Errata 3b / 3c**: `kStepSwappedSigmaF`, `kStepSwappedSigma`,
  `IsKStepSwappedSol`, `erratum3b_swapped_kStep_false`, `IsKStepSol`,
  `isKStepSol_iff_twoSidedProjOp`, `isKStepSol_tfae`, `kStep_pythagorean`,
  `existsUnique_kStepSol`, `lStepUntransposedEq`, `erratum3c_untransposed_lStep_false`,
  `IsLStepSol`, `isLStepSol_iff_twoSidedProjOp`, `isLStepSol_tfae`, `lStep_pythagorean`,
  `existsUnique_lStepSol`, `overlapLeft`, `overlapRight`, `sProj`, `lowRankEval_sProj`,
  `IsSStepSol`, `isSStepSol_iff_twoSidedProjOp`, `isSStepSol_tfae`, `sStep_pythagorean`,
  `existsUnique_sStepSol`, `sStepSol_ne_zero_of_rhs_ne_zero`.
* **QR extraction & full-rank recovery**: `thinQRQ`, `thinQRR`, `thinQR_spec`, `dlrpStepQRFactor`,
  `dlrpStepQRFactor_spec`, `kStep_fullRank_recovery`, `lStep_fullRank_recovery`,
  `sStep_fullRank_recovery`, `dlrpStep_fullRank_exact_recovery`.
* **Remark 2 & witness**: `dlrp_dim_le`, `dlrp_dim_lt`, `dlrp_finrank_and_card_dims`,
  `exists_fin_two_nonSymm_dlrp_step_witness`.

## Source correspondence

Corresponds to `template.tex`, Section 1.1 (`lines 358–388`) and
Remark 2 (`lines 477–480`).

## Formalization Notes

* **Erratum 3b (`template.tex`, line 367)**: Swapped `\Sigma_{(\ell)}` and
  `\widetilde{\Sigma}_f^{(\ell)}` in `\widehat{\Sigma}_{f,n}^{(\ell)}` and
  `\widehat{\Sigma}_n^{(\ell)}`; disproved in `erratum3b_swapped_kStep_false`, repaired in
  `IsKStepSol`.
* **Erratum 3c (`template.tex`, line 371)**: Untransposed L-step matrix equation is ill-typed for
  `r ≠ Nx` or `r ≠ G` and false for non-symmetric `\Sigma^{(\ell)}` even when `r = Nx = G`;
  disproved in `erratum3c_untransposed_lStep_false`, repaired in `IsLStepSol`.
-/

@[expose] public section

namespace Papers.arxiv_2409_14938

open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Rank-r DLRP representation and Frobenius normalization -/

section Representation

/-- Rank-`r` dynamical low-rank representation `X * S * Wᵀ` in `Matrix (Fin Nx) (Fin G) ℝ`. -/
def lowRankEval {Nx G r : ℕ} (X : Matrix (Fin Nx) (Fin r) ℝ) (S : Matrix (Fin r) (Fin r) ℝ)
    (W : Matrix (Fin G) (Fin r) ℝ) : Matrix (Fin Nx) (Fin G) ℝ := X * S * Wᵀ

/-- Definitional expansion of `Papers.arxiv_2409_14938.lowRankEval`. -/
theorem lowRankEval_def {Nx G r : ℕ} (X : Matrix (Fin Nx) (Fin r) ℝ)
    (S : Matrix (Fin r) (Fin r) ℝ) (W : Matrix (Fin G) (Fin r) ℝ) :
    lowRankEval X S W = X * S * Wᵀ := rfl
@[simp, grind =]
theorem lowRankEval_apply {Nx G r : ℕ} (X : Matrix (Fin Nx) (Fin r) ℝ)
    (S : Matrix (Fin r) (Fin r) ℝ) (W : Matrix (Fin G) (Fin r) ℝ) :
    lowRankEval X S W = X * S * Wᵀ := rfl

/-- Over `ℝ`, orthonormal columns (`Qᵀ * Q = 1`) and unitary columns (`Qᴴ * Q = 1`) coincide. -/
theorem isOrthonormalCols_iff_isUnitaryCols {m n : Type*} [Fintype m] [DecidableEq n]
    (Q : Matrix m n ℝ) : Q.IsOrthonormalCols ↔ Q.IsUnitaryCols := by
  rw [Matrix.isOrthonormalCols_iff, Matrix.isUnitaryCols_iff,
    Matrix.conjTranspose_eq_transpose_of_trivial]

/-- Orthonormal factors `X`, `W` preserve the real Frobenius inner product on `lowRankEval`. -/
theorem frobeniusInner_lowRankEval_eq {Nx G r : ℕ} {X : Matrix (Fin Nx) (Fin r) ℝ}
    {W : Matrix (Fin G) (Fin r) ℝ} (hX : X.IsOrthonormalCols) (hW : W.IsOrthonormalCols)
    (S₁ S₂ : Matrix (Fin r) (Fin r) ℝ) :
    ⟪lowRankEval X S₁ W, lowRankEval X S₂ W⟫_ℝ = ⟪S₁, S₂⟫_ℝ := by
  rw [lowRankEval_apply, lowRankEval_apply, Matrix.frobenius_inner_twoSided_mul,
    Matrix.mul_assoc Xᵀ (X * S₂ * Wᵀ) W, Matrix.mul_assoc (X * S₂) Wᵀ W,
    Matrix.isOrthonormalCols_iff.mp hW, Matrix.mul_one, ← Matrix.mul_assoc Xᵀ X S₂,
    Matrix.isOrthonormalCols_iff.mp hX, Matrix.one_mul]

/-- Orthonormal factors `X`, `W` preserve the Frobenius norm: `‖lowRankEval X S W‖ = ‖S‖`. -/
theorem frobeniusNorm_lowRankEval_eq {Nx G r : ℕ} {X : Matrix (Fin Nx) (Fin r) ℝ}
    {W : Matrix (Fin G) (Fin r) ℝ} (hX : X.IsOrthonormalCols) (hW : W.IsOrthonormalCols)
    (S : Matrix (Fin r) (Fin r) ℝ) : ‖lowRankEval X S W‖ = ‖S‖ := by
  have hsq : ‖lowRankEval X S W‖ ^ 2 = ‖S‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    exact frobeniusInner_lowRankEval_eq hX hW S S
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Rank upper bound: `(lowRankEval X S W).rank ≤ r`. -/
theorem rank_lowRankEval_le {Nx G r : ℕ} (X : Matrix (Fin Nx) (Fin r) ℝ)
    (S : Matrix (Fin r) (Fin r) ℝ) (W : Matrix (Fin G) (Fin r) ℝ) :
    (lowRankEval X S W).rank ≤ r := by
  rw [lowRankEval_apply]
  exact ((X * S).rank_mul_le_left Wᵀ).trans ((X.rank_mul_le_left S).trans X.rank_le_width)

/-- K-step spatial factor product `K = X * S`. -/
def basisK {Nx r : ℕ} (X : Matrix (Fin Nx) (Fin r) ℝ) (S : Matrix (Fin r) (Fin r) ℝ) :
    Matrix (Fin Nx) (Fin r) ℝ := X * S

/-- Definitional expansion of `Papers.arxiv_2409_14938.basisK`. -/
theorem basisK_def {Nx r : ℕ} (X : Matrix (Fin Nx) (Fin r) ℝ) (S : Matrix (Fin r) (Fin r) ℝ) :
    basisK X S = X * S := rfl
@[simp, grind =]
theorem basisK_apply {Nx r : ℕ} (X : Matrix (Fin Nx) (Fin r) ℝ) (S : Matrix (Fin r) (Fin r) ℝ) :
    basisK X S = X * S := rfl

/-- L-step energy-group factor product `L = W * Sᵀ`. -/
def basisL {G r : ℕ} (W : Matrix (Fin G) (Fin r) ℝ) (S : Matrix (Fin r) (Fin r) ℝ) :
    Matrix (Fin G) (Fin r) ℝ := W * Sᵀ

/-- Definitional expansion of `Papers.arxiv_2409_14938.basisL`. -/
theorem basisL_def {G r : ℕ} (W : Matrix (Fin G) (Fin r) ℝ) (S : Matrix (Fin r) (Fin r) ℝ) :
    basisL W S = W * Sᵀ := rfl
@[simp, grind =]
theorem basisL_apply {G r : ℕ} (W : Matrix (Fin G) (Fin r) ℝ) (S : Matrix (Fin r) (Fin r) ℝ) :
    basisL W S = W * Sᵀ := rfl

/-- Reconstructing `lowRankEval` from `basisK`: `basisK X S * Wᵀ = lowRankEval X S W`. -/
theorem basisK_mul_transpose {Nx G r : ℕ} (X : Matrix (Fin Nx) (Fin r) ℝ)
    (S : Matrix (Fin r) (Fin r) ℝ) (W : Matrix (Fin G) (Fin r) ℝ) :
    basisK X S * Wᵀ = lowRankEval X S W := rfl

/-- Reconstructing `lowRankEval` from `basisL`: `X * (basisL W S)ᵀ = lowRankEval X S W`. -/
theorem mul_basisL_transpose {Nx G r : ℕ} (X : Matrix (Fin Nx) (Fin r) ℝ)
    (S : Matrix (Fin r) (Fin r) ℝ) (W : Matrix (Fin G) (Fin r) ℝ) :
    X * (basisL W S)ᵀ = lowRankEval X S W := by
  rw [basisL_apply, Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mul_assoc,
    lowRankEval_apply]

/-- Frobenius-normalized core matrix `‖S‖⁻¹ • S`. -/
noncomputable def normalizeCore {r : ℕ} (S : Matrix (Fin r) (Fin r) ℝ) :
    Matrix (Fin r) (Fin r) ℝ := (‖S‖)⁻¹ • S

/-- Definitional expansion of `Papers.arxiv_2409_14938.normalizeCore`. -/
theorem normalizeCore_def {r : ℕ} (S : Matrix (Fin r) (Fin r) ℝ) :
    normalizeCore S = (‖S‖)⁻¹ • S := rfl
@[simp, grind =]
theorem normalizeCore_apply {r : ℕ} (S : Matrix (Fin r) (Fin r) ℝ) :
    normalizeCore S = (‖S‖)⁻¹ • S := rfl

/-- If `S ≠ 0`, its normalized core `normalizeCore S` has unit Frobenius norm `1`. -/
theorem norm_normalizeCore_eq_one {r : ℕ} {S : Matrix (Fin r) (Fin r) ℝ} (hS : S ≠ 0) :
    ‖normalizeCore S‖ = 1 := by
  have hpos : 0 < ‖S‖ := norm_pos_iff.mpr hS
  rw [normalizeCore_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
    inv_mul_cancel₀ hpos.ne']

/-- If `X`, `W` have orthonormal columns and `S ≠ 0`, `‖lowRankEval X (normalizeCore S) W‖ = 1`. -/
theorem frobeniusNorm_lowRankEval_normalizeCore {Nx G r : ℕ} {X : Matrix (Fin Nx) (Fin r) ℝ}
    {W : Matrix (Fin G) (Fin r) ℝ} (hX : X.IsOrthonormalCols) (hW : W.IsOrthonormalCols)
    {S : Matrix (Fin r) (Fin r) ℝ} (hS : S ≠ 0) :
    ‖lowRankEval X (normalizeCore S) W‖ = 1 :=
  (frobeniusNorm_lowRankEval_eq hX hW (normalizeCore S)).trans (norm_normalizeCore_eq_one hS)

/-- Scaling recovery: `lowRankEval X S W = ‖S‖ • lowRankEval X (normalizeCore S) W`. -/
theorem lowRankEval_eq_smul_normalizeCore {Nx G r : ℕ} (X : Matrix (Fin Nx) (Fin r) ℝ)
    {S : Matrix (Fin r) (Fin r) ℝ} (hS : S ≠ 0) (W : Matrix (Fin G) (Fin r) ℝ) :
    lowRankEval X S W = ‖S‖ • lowRankEval X (normalizeCore S) W := by
  have hpos : 0 < ‖S‖ := norm_pos_iff.mpr hS
  rw [lowRankEval_apply, lowRankEval_apply, normalizeCore_apply, Matrix.mul_smul,
    Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]

/-- Stopping criterion `|kNext - kCur| ≤ θ` for the dynamical low-rank power iteration. -/
def dlrpConverged (kCur kNext θ : ℝ) : Prop := |kNext - kCur| ≤ θ

/-- Definitional expansion of `Papers.arxiv_2409_14938.dlrpConverged`. -/
theorem dlrpConverged_def (kCur kNext θ : ℝ) :
    dlrpConverged kCur kNext θ ↔ |kNext - kCur| ≤ θ := Iff.rfl
@[simp, grind =]
theorem dlrpConverged_iff (kCur kNext θ : ℝ) :
    dlrpConverged kCur kNext θ ↔ |kNext - kCur| ≤ θ := Iff.rfl
end Representation

/-! ### 2. Projected multiterm Sylvester operators and two-sided commutation -/

section ProjectedOperators

/-- Galerkin basis projection `Qᵀ * A * Q` of a square operator `A` onto `Q`. -/
def projOp {m k : Type*} [Fintype m] (Q : Matrix m k ℝ) (A : Matrix m m ℝ) : Matrix k k ℝ :=
  Qᵀ * A * Q

/-- Definitional expansion of `Papers.arxiv_2409_14938.projOp`. -/
theorem projOp_def {m k : Type*} [Fintype m] (Q : Matrix m k ℝ) (A : Matrix m m ℝ) :
    projOp Q A = Qᵀ * A * Q := rfl
@[simp, grind =]
theorem projOp_apply {m k : Type*} [Fintype m] (Q : Matrix m k ℝ) (A : Matrix m m ℝ) :
    projOp Q A = Qᵀ * A * Q := rfl
@[grind =]
theorem projOp_one {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m m ℝ) :
    projOp (1 : Matrix m m ℝ) A = A := by
  rw [projOp_apply, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]

/-- Transposing `projOp Q A` transposes `A`. -/
theorem projOp_transpose {m k : Type*} [Fintype m] (Q : Matrix m k ℝ) (A : Matrix m m ℝ) :
    (projOp Q A)ᵀ = projOp Q Aᵀ := by
  rw [projOp_apply, projOp_apply, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.mul_assoc]

/-- Left-hand loss operator `Φ ↦ -∑ p, Dmat p * Φ * Mmat p + ∑ ℓ, ρMat ℓ * Φ * sigmaMat ℓ`. -/
def lossSysOp {ιPair ιMat m n : Type*} [Fintype ιPair] [Fintype ιMat] [Fintype m] [Fintype n]
    (Dmat : ιPair → Matrix m m ℝ) (Mmat : ιPair → Matrix n n ℝ)
    (ρMat : ιMat → Matrix m m ℝ) (sigmaMat : ιMat → Matrix n n ℝ) :
    Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ :=
  -Matrix.multitermSylvesterMap Dmat Mmat + Matrix.multitermSylvesterMap ρMat sigmaMat

/-- Definitional expansion of `Papers.arxiv_2409_14938.lossSysOp`. -/
theorem lossSysOp_def {ιPair ιMat m n : Type*} [Fintype ιPair] [Fintype ιMat] [Fintype m]
    [Fintype n] (Dmat : ιPair → Matrix m m ℝ) (Mmat : ιPair → Matrix n n ℝ)
    (ρMat : ιMat → Matrix m m ℝ) (sigmaMat : ιMat → Matrix n n ℝ) :
    (lossSysOp Dmat Mmat ρMat sigmaMat : Matrix m n ℝ → Matrix m n ℝ) =
      fun Φ ↦ -Matrix.multitermSylvesterMap Dmat Mmat Φ +
        Matrix.multitermSylvesterMap ρMat sigmaMat Φ := rfl
@[simp, grind =]
theorem lossSysOp_apply {ιPair ιMat m n : Type*} [Fintype ιPair] [Fintype ιMat] [Fintype m]
    [Fintype n] (Dmat : ιPair → Matrix m m ℝ) (Mmat : ιPair → Matrix n n ℝ)
    (ρMat : ιMat → Matrix m m ℝ) (sigmaMat : ιMat → Matrix n n ℝ) (Φ : Matrix m n ℝ) :
    lossSysOp Dmat Mmat ρMat sigmaMat Φ =
      -Matrix.multitermSylvesterMap Dmat Mmat Φ +
        Matrix.multitermSylvesterMap ρMat sigmaMat Φ := rfl

/-- Right-hand fission source operator `Φ ↦ ∑ ℓ, ρMat ℓ * Φ * sigmaFMat ℓ`. -/
def fissionSysOp {ιMat m n : Type*} [Fintype ιMat] [Fintype m] [Fintype n]
    (ρMat : ιMat → Matrix m m ℝ) (sigmaFMat : ιMat → Matrix n n ℝ) :
    Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ :=
  Matrix.multitermSylvesterMap ρMat sigmaFMat

/-- Definitional expansion of `Papers.arxiv_2409_14938.fissionSysOp`. -/
theorem fissionSysOp_def {ιMat m n : Type*} [Fintype ιMat] [Fintype m] [Fintype n]
    (ρMat : ιMat → Matrix m m ℝ) (sigmaFMat : ιMat → Matrix n n ℝ) :
    (fissionSysOp ρMat sigmaFMat : Matrix m n ℝ → Matrix m n ℝ) =
      Matrix.multitermSylvesterMap ρMat sigmaFMat := rfl
@[simp, grind =]
theorem fissionSysOp_apply {ιMat m n : Type*} [Fintype ιMat] [Fintype m] [Fintype n]
    (ρMat : ιMat → Matrix m m ℝ) (sigmaFMat : ιMat → Matrix n n ℝ) (Φ : Matrix m n ℝ) :
    fissionSysOp ρMat sigmaFMat Φ = Matrix.multitermSylvesterMap ρMat sigmaFMat Φ := rfl

/-- Two-sided projection commutes with `Matrix.multitermSylvesterMap`. -/
theorem twoSidedProjOp_multitermSylvesterMap {ι m n p q : Type*} [Fintype ι] [Fintype m]
    [Fintype n] [Fintype p] [Fintype q] (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ)
    (P_l : Matrix m p ℝ) (P_r : Matrix n q ℝ) (S : Matrix p q ℝ) :
    Matrix.twoSidedProjOp (Matrix.multitermSylvesterMap A B) P_l P_r S =
      Matrix.multitermSylvesterMap (fun i ↦ projOp P_l (A i)) (fun i ↦ projOp P_r (B i)) S := by
  rw [Matrix.twoSidedProjOp_apply, Matrix.multitermSylvesterMap_apply,
    Matrix.multitermSylvesterMap_apply, Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by simp only [projOp_apply, Matrix.mul_assoc]

/-- **Fundamental Two-Sided Projection Commutation Theorem for `lossSysOp`**. -/
theorem twoSidedProjOp_lossSysOp {ιPair ιMat m n p q : Type*} [Fintype ιPair] [Fintype ιMat]
    [Fintype m] [Fintype n] [Fintype p] [Fintype q] (Dmat : ιPair → Matrix m m ℝ)
    (Mmat : ιPair → Matrix n n ℝ) (ρMat : ιMat → Matrix m m ℝ) (sigmaMat : ιMat → Matrix n n ℝ)
    (X : Matrix m p ℝ) (W : Matrix n q ℝ) (S : Matrix p q ℝ) :
    Matrix.twoSidedProjOp (lossSysOp Dmat Mmat ρMat sigmaMat) X W S =
      lossSysOp (fun k ↦ projOp X (Dmat k)) (fun k ↦ projOp W (Mmat k))
        (fun ℓ ↦ projOp X (ρMat ℓ)) (fun ℓ ↦ projOp W (sigmaMat ℓ)) S := by
  rw [Matrix.twoSidedProjOp_apply, lossSysOp_apply, lossSysOp_apply, Matrix.mul_add,
    Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul,
    ← Matrix.twoSidedProjOp_apply (Matrix.multitermSylvesterMap Dmat Mmat) X W S,
    ← Matrix.twoSidedProjOp_apply (Matrix.multitermSylvesterMap ρMat sigmaMat) X W S,
    twoSidedProjOp_multitermSylvesterMap, twoSidedProjOp_multitermSylvesterMap]

/-- **Fundamental Two-Sided Projection Commutation Theorem for `fissionSysOp`**. -/
theorem twoSidedProjOp_fissionSysOp {ιMat m n p q : Type*} [Fintype ιMat] [Fintype m]
    [Fintype n] [Fintype p] [Fintype q] (ρMat : ιMat → Matrix m m ℝ)
    (sigmaFMat : ιMat → Matrix n n ℝ) (X : Matrix m p ℝ) (W : Matrix n q ℝ) (S : Matrix p q ℝ) :
    Xᵀ * fissionSysOp ρMat sigmaFMat (X * S * Wᵀ) * W =
      fissionSysOp (fun ℓ ↦ projOp X (ρMat ℓ)) (fun ℓ ↦ projOp W (sigmaFMat ℓ)) S := by
  rw [fissionSysOp_apply, fissionSysOp_apply,
    ← Matrix.twoSidedProjOp_apply (Matrix.multitermSylvesterMap ρMat sigmaFMat) X W S,
    twoSidedProjOp_multitermSylvesterMap]
end ProjectedOperators

/-! ### 3. K-step, Erratum 3b, Galerkin optimality, and unique solvability -/

section KStep
variable {ιPair ιMat : Type*} {Nx G r : ℕ}

/-- Paper's verbatim swapped definition (`template.tex`, line 367) of `\widehat{\Sigma}_{f,n}`. -/
def kStepSwappedSigmaF (W : Matrix (Fin G) (Fin r) ℝ)
    (sigmaMat : ιMat → Matrix (Fin G) (Fin G) ℝ) (ℓ : ιMat) : Matrix (Fin r) (Fin r) ℝ :=
  projOp W (sigmaMat ℓ)

/-- Definitional expansion of `Papers.arxiv_2409_14938.kStepSwappedSigmaF`. -/
theorem kStepSwappedSigmaF_def (W : Matrix (Fin G) (Fin r) ℝ)
    (sigmaMat : ιMat → Matrix (Fin G) (Fin G) ℝ) (ℓ : ιMat) :
    kStepSwappedSigmaF W sigmaMat ℓ = projOp W (sigmaMat ℓ) := rfl
@[simp, grind =]
theorem kStepSwappedSigmaF_apply (W : Matrix (Fin G) (Fin r) ℝ)
    (sigmaMat : ιMat → Matrix (Fin G) (Fin G) ℝ) (ℓ : ιMat) :
    kStepSwappedSigmaF W sigmaMat ℓ = projOp W (sigmaMat ℓ) := rfl

/-- Paper's verbatim swapped definition (`template.tex`, line 367) of `\widehat{\Sigma}_n`. -/
def kStepSwappedSigma (W : Matrix (Fin G) (Fin r) ℝ)
    (sigmaFMat : ιMat → Matrix (Fin G) (Fin G) ℝ) (ℓ : ιMat) : Matrix (Fin r) (Fin r) ℝ :=
  projOp W (sigmaFMat ℓ)

/-- Definitional expansion of `Papers.arxiv_2409_14938.kStepSwappedSigma`. -/
theorem kStepSwappedSigma_def (W : Matrix (Fin G) (Fin r) ℝ)
    (sigmaFMat : ιMat → Matrix (Fin G) (Fin G) ℝ) (ℓ : ιMat) :
    kStepSwappedSigma W sigmaFMat ℓ = projOp W (sigmaFMat ℓ) := rfl
@[simp, grind =]
theorem kStepSwappedSigma_apply (W : Matrix (Fin G) (Fin r) ℝ)
    (sigmaFMat : ιMat → Matrix (Fin G) (Fin G) ℝ) (ℓ : ιMat) :
    kStepSwappedSigma W sigmaFMat ℓ = projOp W (sigmaFMat ℓ) := rfl

/-- Paper's verbatim K-step equation (`template.tex`, lines 366–367) using the swapped projections
`kStepSwappedSigma` and `kStepSwappedSigmaF`. -/
def IsKStepSwappedSol [Fintype ιPair] [Fintype ιMat] (Dmat : ιPair → Matrix (Fin Nx) (Fin Nx) ℝ)
    (Mmat : ιPair → Matrix (Fin G) (Fin G) ℝ) (ρMat : ιMat → Matrix (Fin Nx) (Fin Nx) ℝ)
    (sigmaMat sigmaFMat : ιMat → Matrix (Fin G) (Fin G) ℝ) (W : Matrix (Fin G) (Fin r) ℝ)
    (Kcur Knext : Matrix (Fin Nx) (Fin r) ℝ) : Prop :=
  lossSysOp Dmat (fun p ↦ projOp W (Mmat p)) ρMat (kStepSwappedSigma W sigmaFMat) Knext =
    fissionSysOp ρMat (kStepSwappedSigmaF W sigmaMat) Kcur

/-- Definitional expansion of `Papers.arxiv_2409_14938.IsKStepSwappedSol`. -/
theorem isKStepSwappedSol_def [Fintype ιPair] [Fintype ιMat]
    (Dmat : ιPair → Matrix (Fin Nx) (Fin Nx) ℝ) (Mmat : ιPair → Matrix (Fin G) (Fin G) ℝ)
    (ρMat : ιMat → Matrix (Fin Nx) (Fin Nx) ℝ)
    (sigmaMat sigmaFMat : ιMat → Matrix (Fin G) (Fin G) ℝ)
    (W : Matrix (Fin G) (Fin r) ℝ) (Kcur Knext : Matrix (Fin Nx) (Fin r) ℝ) :
    IsKStepSwappedSol Dmat Mmat ρMat sigmaMat sigmaFMat W Kcur Knext ↔
      lossSysOp Dmat (fun p ↦ projOp W (Mmat p)) ρMat (kStepSwappedSigma W sigmaFMat) Knext =
        fissionSysOp ρMat (kStepSwappedSigmaF W sigmaMat) Kcur := Iff.rfl
@[simp, grind =]
theorem isKStepSwappedSol_iff [Fintype ιPair] [Fintype ιMat]
    (Dmat : ιPair → Matrix (Fin Nx) (Fin Nx) ℝ) (Mmat : ιPair → Matrix (Fin G) (Fin G) ℝ)
    (ρMat : ιMat → Matrix (Fin Nx) (Fin Nx) ℝ)
    (sigmaMat sigmaFMat : ιMat → Matrix (Fin G) (Fin G) ℝ)
    (W : Matrix (Fin G) (Fin r) ℝ) (Kcur Knext : Matrix (Fin Nx) (Fin r) ℝ) :
    IsKStepSwappedSol Dmat Mmat ρMat sigmaMat sigmaFMat W Kcur Knext ↔
      lossSysOp Dmat (fun p ↦ projOp W (Mmat p)) ρMat (kStepSwappedSigma W sigmaFMat) Knext =
        fissionSysOp ρMat (kStepSwappedSigmaF W sigmaMat) Kcur := Iff.rfl

/-- **Repaired K-step equation** (`template.tex`, lines 366–367):
`-\sum D K^{n+1} (W^T M W) + \sum \rho K^{n+1} (W^T \Sigma W) =`
`\sum \rho K^n (W^T \widetilde{\Sigma}_f W)`. -/
def IsKStepSol [Fintype ιPair] [Fintype ιMat] (Dmat : ιPair → Matrix (Fin Nx) (Fin Nx) ℝ)
    (Mmat : ιPair → Matrix (Fin G) (Fin G) ℝ) (ρMat : ιMat → Matrix (Fin Nx) (Fin Nx) ℝ)
    (sigmaMat sigmaFMat : ιMat → Matrix (Fin G) (Fin G) ℝ) (W : Matrix (Fin G) (Fin r) ℝ)
    (Kcur Knext : Matrix (Fin Nx) (Fin r) ℝ) : Prop :=
  lossSysOp Dmat (fun p ↦ projOp W (Mmat p)) ρMat (fun ℓ ↦ projOp W (sigmaMat ℓ)) Knext =
    fissionSysOp ρMat (fun ℓ ↦ projOp W (sigmaFMat ℓ)) Kcur

/-- Definitional expansion of `Papers.arxiv_2409_14938.IsKStepSol`. -/
theorem isKStepSol_def [Fintype ιPair] [Fintype ιMat]
    (Dmat : ιPair → Matrix (Fin Nx) (Fin Nx) ℝ) (Mmat : ιPair → Matrix (Fin G) (Fin G) ℝ)
    (ρMat : ιMat → Matrix (Fin Nx) (Fin Nx) ℝ)
    (sigmaMat sigmaFMat : ιMat → Matrix (Fin G) (Fin G) ℝ)
    (W : Matrix (Fin G) (Fin r) ℝ) (Kcur Knext : Matrix (Fin Nx) (Fin r) ℝ) :
    IsKStepSol Dmat Mmat ρMat sigmaMat sigmaFMat W Kcur Knext ↔
      lossSysOp Dmat (fun p ↦ projOp W (Mmat p)) ρMat (fun ℓ ↦ projOp W (sigmaMat ℓ)) Knext =
        fissionSysOp ρMat (fun ℓ ↦ projOp W (sigmaFMat ℓ)) Kcur := Iff.rfl
@[simp, grind =]
theorem isKStepSol_iff [Fintype ιPair] [Fintype ιMat]
    (Dmat : ιPair → Matrix (Fin Nx) (Fin Nx) ℝ) (Mmat : ιPair → Matrix (Fin G) (Fin G) ℝ)
    (ρMat : ιMat → Matrix (Fin Nx) (Fin Nx) ℝ)
    (sigmaMat sigmaFMat : ιMat → Matrix (Fin G) (Fin G) ℝ)
    (W : Matrix (Fin G) (Fin r) ℝ) (Kcur Knext : Matrix (Fin Nx) (Fin r) ℝ) :
    IsKStepSol Dmat Mmat ρMat sigmaMat sigmaFMat W Kcur Knext ↔
      lossSysOp Dmat (fun p ↦ projOp W (Mmat p)) ρMat (fun ℓ ↦ projOp W (sigmaMat ℓ)) Knext =
        fissionSysOp ρMat (fun ℓ ↦ projOp W (sigmaFMat ℓ)) Kcur := Iff.rfl

/-- Equivalence between `IsKStepSol` and the two-sided projected system. -/
theorem isKStepSol_iff_twoSidedProjOp [Fintype ιPair] [Fintype ιMat]
    (Dmat : ιPair → Matrix (Fin Nx) (Fin Nx) ℝ) (Mmat : ιPair → Matrix (Fin G) (Fin G) ℝ)
    (ρMat : ιMat → Matrix (Fin Nx) (Fin Nx) ℝ)
    (sigmaMat sigmaFMat : ιMat → Matrix (Fin G) (Fin G) ℝ)
    (W : Matrix (Fin G) (Fin r) ℝ) (Kcur Knext : Matrix (Fin Nx) (Fin r) ℝ) :
    IsKStepSol Dmat Mmat ρMat sigmaMat sigmaFMat W Kcur Knext ↔
      Matrix.twoSidedProjOp (lossSysOp Dmat Mmat ρMat sigmaMat) 1 W Knext =
        (1 : Matrix (Fin Nx) (Fin Nx) ℝ)ᵀ * fissionSysOp ρMat sigmaFMat (Kcur * Wᵀ) * W := by
  rw [isKStepSol_iff, twoSidedProjOp_lossSysOp, ← Matrix.one_mul (Kcur * Wᵀ),
    ← Matrix.mul_assoc 1 Kcur Wᵀ, twoSidedProjOp_fissionSysOp]
  simp only [projOp_one]

/-- Residual-orthogonality equivalence for the K-step equation. -/
theorem isKStepSol_iff_residual_orthog [Fintype ιPair] [Fintype ιMat]
    (Dmat : ιPair → Matrix (Fin Nx) (Fin Nx) ℝ) (Mmat : ιPair → Matrix (Fin G) (Fin G) ℝ)
    (ρMat : ιMat → Matrix (Fin Nx) (Fin Nx) ℝ)
    (sigmaMat sigmaFMat : ιMat → Matrix (Fin G) (Fin G) ℝ)
    (W : Matrix (Fin G) (Fin r) ℝ) (Kcur Knext : Matrix (Fin Nx) (Fin r) ℝ) :
    IsKStepSol Dmat Mmat ρMat sigmaMat sigmaFMat W Kcur Knext ↔
      (1 : Matrix (Fin Nx) (Fin Nx) ℝ)ᵀ * (fissionSysOp ρMat sigmaFMat (Kcur * Wᵀ) -
        lossSysOp Dmat Mmat ρMat sigmaMat (Knext * Wᵀ)) * W = 0 := by
  rw [isKStepSol_iff_twoSidedProjOp, Matrix.twoSidedProjOp_apply, Matrix.one_mul,
    Matrix.mul_sub, Matrix.sub_mul, sub_eq_zero, eq_comm]

/-- **Erratum 3b disproof (`template.tex`, line 367)**: when `\widetilde{\Sigma}_f = 0`,
`\Sigma = I`, `D = 0`, `\rho = I`, `K^n = [[1], [1]]` on `Nx = G = 2`, `r = 1`, the paper's
verbatim swapped K-step equation has no solution, whereas `IsKStepSol` is uniquely solved by `0`.
-/
theorem erratum3b_swapped_kStep_false :
    let Dmat : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 0
    let Mmat : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 0
    let ρMat : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let sigmaMat : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let sigmaFMat : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 0
    let W : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then (1 : ℝ) else 0
    let Kcur : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    W.IsOrthonormalCols ∧
      (¬ ∃ Knext, IsKStepSwappedSol Dmat Mmat ρMat sigmaMat sigmaFMat W Kcur Knext) ∧
      (∃! Knext, IsKStepSol Dmat Mmat ρMat sigmaMat sigmaFMat W Kcur Knext) ∧
      IsKStepSol Dmat Mmat ρMat sigmaMat sigmaFMat W Kcur 0 := by
  intro Dmat Mmat ρMat sigmaMat sigmaFMat W Kcur
  have hW : W.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]; ext i j; fin_cases i; fin_cases j
    simp only [W, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_two,
      Fin.isValue, ↓reduceIte, mul_one, one_ne_zero, mul_zero, add_zero, Matrix.one_apply_eq]
  have hproj0 : projOp W (0 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
    rw [projOp_apply, Matrix.mul_zero, Matrix.zero_mul]
  have hproj1 : projOp W (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
    rw [projOp_apply, Matrix.mul_one, Matrix.isOrthonormalCols_iff.mp hW]
  have hnone : ¬ ∃ Knext, IsKStepSwappedSol Dmat Mmat ρMat sigmaMat sigmaFMat W Kcur Knext := by
    rintro ⟨Knext, hsol⟩
    rw [isKStepSwappedSol_iff, lossSysOp_apply, fissionSysOp_apply,
      Matrix.multitermSylvesterMap_apply, Matrix.multitermSylvesterMap_apply,
      Matrix.multitermSylvesterMap_apply] at hsol
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      kStepSwappedSigma_apply, kStepSwappedSigmaF_apply, Dmat, Mmat, ρMat, sigmaMat, sigmaFMat,
      hproj0, hproj1, Matrix.zero_mul, Matrix.mul_zero, neg_zero, zero_add,
      Matrix.one_mul, Matrix.mul_one] at hsol
    have h00 := congr_fun₂ hsol 0 0; simp only [Kcur, Matrix.zero_apply, Matrix.of_apply] at h00
    exact zero_ne_one h00
  have hzero : IsKStepSol Dmat Mmat ρMat sigmaMat sigmaFMat W Kcur 0 := by
    rw [isKStepSol_iff, lossSysOp_apply, fissionSysOp_apply, Matrix.multitermSylvesterMap_apply,
      Matrix.multitermSylvesterMap_apply, Matrix.multitermSylvesterMap_apply]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Dmat, ρMat, sigmaMat,
      sigmaFMat, hproj0, Matrix.zero_mul, Matrix.mul_zero, neg_zero, zero_add]
  have huniq : ∃! Knext, IsKStepSol Dmat Mmat ρMat sigmaMat sigmaFMat W Kcur Knext := by
    refine ⟨0, hzero, fun Knext hK ↦ ?_⟩; dsimp only at hK
    rw [isKStepSol_iff, lossSysOp_apply, fissionSysOp_apply, Matrix.multitermSylvesterMap_apply,
      Matrix.multitermSylvesterMap_apply, Matrix.multitermSylvesterMap_apply] at hK
    simpa only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Dmat, Mmat, ρMat,
      sigmaMat, sigmaFMat, hproj0, hproj1, Matrix.zero_mul, Matrix.mul_zero, neg_zero, zero_add,
      Matrix.one_mul, Matrix.mul_one] using hK
  exact ⟨hW, hnone, huniq, hzero⟩

/-- **Four-way Galerkin TFAE for the K-step**. -/
theorem isKStepSol_tfae [Fintype ιPair] [Fintype ιMat]
    (Dmat : ιPair → Matrix (Fin Nx) (Fin Nx) ℝ) (Mmat : ιPair → Matrix (Fin G) (Fin G) ℝ)
    (ρMat : ιMat → Matrix (Fin Nx) (Fin Nx) ℝ)
    (sigmaMat sigmaFMat : ιMat → Matrix (Fin G) (Fin G) ℝ)
    (hSymm : ∀ U V : Matrix (Fin Nx) (Fin G) ℝ,
      ⟪lossSysOp Dmat Mmat ρMat sigmaMat U, V⟫_ℝ = ⟪U, lossSysOp Dmat Mmat ρMat sigmaMat V⟫_ℝ)
    (hNonneg : ∀ U : Matrix (Fin Nx) (Fin G) ℝ, 0 ≤ ⟪U, lossSysOp Dmat Mmat ρMat sigmaMat U⟫_ℝ)
    {W : Matrix (Fin G) (Fin r) ℝ} {Kcur Knext : Matrix (Fin Nx) (Fin r) ℝ}
    {Φ_star : Matrix (Fin Nx) (Fin G) ℝ}
    (hSol : lossSysOp Dmat Mmat ρMat sigmaMat Φ_star = fissionSysOp ρMat sigmaFMat (Kcur * Wᵀ)) :
    List.TFAE
      [IsKStepSol Dmat Mmat ρMat sigmaMat sigmaFMat W Kcur Knext,
       Matrix.twoSidedProjOp (lossSysOp Dmat Mmat ρMat sigmaMat) 1 W Knext =
         (1 : Matrix (Fin Nx) (Fin Nx) ℝ)ᵀ * fissionSysOp ρMat sigmaFMat (Kcur * Wᵀ) * W,
       (1 : Matrix (Fin Nx) (Fin Nx) ℝ)ᵀ * (fissionSysOp ρMat sigmaFMat (Kcur * Wᵀ) -
         lossSysOp Dmat Mmat ρMat sigmaMat (Knext * Wᵀ)) * W = 0,
       ∀ Z : Matrix (Fin Nx) (Fin r) ℝ,
         Matrix.symmQuadFunctional (lossSysOp Dmat Mmat ρMat sigmaMat)
           (fissionSysOp ρMat sigmaFMat (Kcur * Wᵀ)) (Knext * Wᵀ) ≤
           Matrix.symmQuadFunctional (lossSysOp Dmat Mmat ρMat sigmaMat)
             (fissionSysOp ρMat sigmaFMat (Kcur * Wᵀ)) (Z * Wᵀ),
       ∀ Z : Matrix (Fin Nx) (Fin r) ℝ,
         Matrix.opEnergyNorm (lossSysOp Dmat Mmat ρMat sigmaMat) (Φ_star - Knext * Wᵀ) ≤
           Matrix.opEnergyNorm (lossSysOp Dmat Mmat ρMat sigmaMat) (Φ_star - Z * Wᵀ)] := by
  have htfae := Matrix.twoSidedGalerkin_tfae hSymm hNonneg hSol
    (1 : Matrix (Fin Nx) (Fin Nx) ℝ) W Knext (X := 0)
  simp only [zero_add, Matrix.one_mul] at htfae
  tfae_have 1 ↔ 2 := isKStepSol_iff_twoSidedProjOp Dmat Mmat ρMat sigmaMat sigmaFMat W Kcur Knext
  tfae_have 1 ↔ 3 := isKStepSol_iff_residual_orthog Dmat Mmat ρMat sigmaMat sigmaFMat W Kcur Knext
  tfae_have 4 ↔ 3 := htfae.out 1 2
  tfae_have 3 ↔ 5 := htfae.out 2 3
  tfae_finish

/-- **K-step Pythagorean decomposition** in operator energy quadratic form. -/
theorem kStep_pythagorean [Fintype ιPair] [Fintype ιMat]
    (Dmat : ιPair → Matrix (Fin Nx) (Fin Nx) ℝ) (Mmat : ιPair → Matrix (Fin G) (Fin G) ℝ)
    (ρMat : ιMat → Matrix (Fin Nx) (Fin Nx) ℝ)
    (sigmaMat sigmaFMat : ιMat → Matrix (Fin G) (Fin G) ℝ)
    (hSymm : ∀ U V : Matrix (Fin Nx) (Fin G) ℝ,
      ⟪lossSysOp Dmat Mmat ρMat sigmaMat U, V⟫_ℝ = ⟪U, lossSysOp Dmat Mmat ρMat sigmaMat V⟫_ℝ)
    {W : Matrix (Fin G) (Fin r) ℝ} {Kcur Knext : Matrix (Fin Nx) (Fin r) ℝ}
    {Φ_star : Matrix (Fin Nx) (Fin G) ℝ}
    (hSol : lossSysOp Dmat Mmat ρMat sigmaMat Φ_star = fissionSysOp ρMat sigmaFMat (Kcur * Wᵀ))
    (hK : IsKStepSol Dmat Mmat ρMat sigmaMat sigmaFMat W Kcur Knext)
    (Z : Matrix (Fin Nx) (Fin r) ℝ) :
    Matrix.opEnergyQuad (lossSysOp Dmat Mmat ρMat sigmaMat) (Φ_star - Z * Wᵀ) =
      Matrix.opEnergyQuad (lossSysOp Dmat Mmat ρMat sigmaMat) (Φ_star - Knext * Wᵀ) +
        Matrix.opEnergyQuad (lossSysOp Dmat Mmat ρMat sigmaMat) ((Knext - Z) * Wᵀ) := by
  have horth :=
    (isKStepSol_iff_residual_orthog Dmat Mmat ρMat sigmaMat sigmaFMat W Kcur Knext).mp hK
  have hpy := Matrix.twoSidedGalerkin_pythagorean hSymm hSol (1 : Matrix (Fin Nx) (Fin Nx) ℝ) W
    (X := 0) (α₀ := Knext) (by simpa only [zero_add, Matrix.one_mul] using horth) Z
  simpa only [zero_add, Matrix.one_mul] using hpy

/-- **Unique solvability of the K-step**: under strict Frobenius positivity of `lossSysOp` and
orthonormal columns of `W`, `IsKStepSol` has a unique solution `Knext`. -/
theorem existsUnique_kStepSol [Fintype ιPair] [Fintype ιMat]
    (Dmat : ιPair → Matrix (Fin Nx) (Fin Nx) ℝ) (Mmat : ιPair → Matrix (Fin G) (Fin G) ℝ)
    (ρMat : ιMat → Matrix (Fin Nx) (Fin Nx) ℝ)
    (sigmaMat sigmaFMat : ιMat → Matrix (Fin G) (Fin G) ℝ)
    (hPos : ∀ U : Matrix (Fin Nx) (Fin G) ℝ, U ≠ 0 → 0 < ⟪U, lossSysOp Dmat Mmat ρMat sigmaMat U⟫_ℝ)
    {W : Matrix (Fin G) (Fin r) ℝ} (hW : W.IsOrthonormalCols)
    (Kcur : Matrix (Fin Nx) (Fin r) ℝ) :
    ∃! Knext : Matrix (Fin Nx) (Fin r) ℝ,
      IsKStepSol Dmat Mmat ρMat sigmaMat sigmaFMat W Kcur Knext := by
  have hcond : ∀ Knext : Matrix (Fin Nx) (Fin r) ℝ,
      IsKStepSol Dmat Mmat ρMat sigmaMat sigmaFMat W Kcur Knext ↔
        (1 : Matrix (Fin Nx) (Fin Nx) ℝ)ᵀ *
          (fissionSysOp ρMat sigmaFMat (Kcur * Wᵀ) -
            lossSysOp Dmat Mmat ρMat sigmaMat
              (0 + (1 : Matrix (Fin Nx) (Fin Nx) ℝ) * Knext * Wᵀ)) * W = 0 := fun Knext ↦ by
    rw [zero_add, Matrix.one_mul]
    exact isKStepSol_iff_residual_orthog Dmat Mmat ρMat sigmaMat sigmaFMat W Kcur Knext
  obtain ⟨K₀, hK₀, hK₀_uniq⟩ := Matrix.existsUnique_twoSidedGalerkin_coeff hPos
    (fissionSysOp ρMat sigmaFMat (Kcur * Wᵀ)) 0
    Matrix.isOrthonormalCols_one.mulVec_injective hW.mulVec_injective
  exact ⟨K₀, (hcond K₀).mpr hK₀, fun Knext hK ↦ hK₀_uniq Knext ((hcond Knext).mp hK)⟩
end KStep

/-! ### 4. L-step, Erratum 3c, Galerkin optimality, and unique solvability -/

section LStep
variable {ιPair ιMat : Type*} {Nx G r : ℕ}

/-- Paper's verbatim untransposed L-step equation (`template.tex`, line 371) in `r = Nx = G`. -/
def lStepUntransposedEq [Fintype ιPair] [Fintype ιMat] {n : ℕ}
    (Dmat Mmat : ιPair → Matrix (Fin n) (Fin n) ℝ)
    (ρMat sigmaMat sigmaFMat : ιMat → Matrix (Fin n) (Fin n) ℝ)
    (X Lcur Lnext : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  lossSysOp (fun p ↦ projOp X (Dmat p)) Mmat (fun ℓ ↦ projOp X (ρMat ℓ)) sigmaMat Lnext =
    fissionSysOp (fun ℓ ↦ projOp X (ρMat ℓ)) sigmaFMat Lcur

/-- Definitional expansion of `Papers.arxiv_2409_14938.lStepUntransposedEq`. -/
theorem lStepUntransposedEq_def [Fintype ιPair] [Fintype ιMat] {n : ℕ}
    (Dmat Mmat : ιPair → Matrix (Fin n) (Fin n) ℝ)
    (ρMat sigmaMat sigmaFMat : ιMat → Matrix (Fin n) (Fin n) ℝ)
    (X Lcur Lnext : Matrix (Fin n) (Fin n) ℝ) :
    lStepUntransposedEq Dmat Mmat ρMat sigmaMat sigmaFMat X Lcur Lnext ↔
      lossSysOp (fun p ↦ projOp X (Dmat p)) Mmat (fun ℓ ↦ projOp X (ρMat ℓ)) sigmaMat Lnext =
        fissionSysOp (fun ℓ ↦ projOp X (ρMat ℓ)) sigmaFMat Lcur := Iff.rfl
@[simp, grind =]
theorem lStepUntransposedEq_iff [Fintype ιPair] [Fintype ιMat] {n : ℕ}
    (Dmat Mmat : ιPair → Matrix (Fin n) (Fin n) ℝ)
    (ρMat sigmaMat sigmaFMat : ιMat → Matrix (Fin n) (Fin n) ℝ)
    (X Lcur Lnext : Matrix (Fin n) (Fin n) ℝ) :
    lStepUntransposedEq Dmat Mmat ρMat sigmaMat sigmaFMat X Lcur Lnext ↔
      lossSysOp (fun p ↦ projOp X (Dmat p)) Mmat (fun ℓ ↦ projOp X (ρMat ℓ)) sigmaMat Lnext =
        fissionSysOp (fun ℓ ↦ projOp X (ρMat ℓ)) sigmaFMat Lcur := Iff.rfl

/-- **Repaired L-step equation** (`template.tex`, line 371):
`-\sum M^T L^{n+1} (X^T D X)^T + \sum \Sigma^T L^{n+1} (X^T \rho X)^T =`
`\sum \widetilde{\Sigma}_f^T L^n (X^T \rho X)^T`. -/
def IsLStepSol [Fintype ιPair] [Fintype ιMat] (Dmat : ιPair → Matrix (Fin Nx) (Fin Nx) ℝ)
    (Mmat : ιPair → Matrix (Fin G) (Fin G) ℝ) (ρMat : ιMat → Matrix (Fin Nx) (Fin Nx) ℝ)
    (sigmaMat sigmaFMat : ιMat → Matrix (Fin G) (Fin G) ℝ) (X : Matrix (Fin Nx) (Fin r) ℝ)
    (Lcur Lnext : Matrix (Fin G) (Fin r) ℝ) : Prop :=
  lossSysOp (fun p ↦ (Mmat p)ᵀ) (fun p ↦ (projOp X (Dmat p))ᵀ)
    (fun ℓ ↦ (sigmaMat ℓ)ᵀ) (fun ℓ ↦ (projOp X (ρMat ℓ))ᵀ) Lnext =
    fissionSysOp (fun ℓ ↦ (sigmaFMat ℓ)ᵀ) (fun ℓ ↦ (projOp X (ρMat ℓ))ᵀ) Lcur

/-- Definitional expansion of `Papers.arxiv_2409_14938.IsLStepSol`. -/
theorem isLStepSol_def [Fintype ιPair] [Fintype ιMat]
    (Dmat : ιPair → Matrix (Fin Nx) (Fin Nx) ℝ) (Mmat : ιPair → Matrix (Fin G) (Fin G) ℝ)
    (ρMat : ιMat → Matrix (Fin Nx) (Fin Nx) ℝ)
    (sigmaMat sigmaFMat : ιMat → Matrix (Fin G) (Fin G) ℝ)
    (X : Matrix (Fin Nx) (Fin r) ℝ) (Lcur Lnext : Matrix (Fin G) (Fin r) ℝ) :
    IsLStepSol Dmat Mmat ρMat sigmaMat sigmaFMat X Lcur Lnext ↔
      lossSysOp (fun p ↦ (Mmat p)ᵀ) (fun p ↦ (projOp X (Dmat p))ᵀ)
        (fun ℓ ↦ (sigmaMat ℓ)ᵀ) (fun ℓ ↦ (projOp X (ρMat ℓ))ᵀ) Lnext =
        fissionSysOp (fun ℓ ↦ (sigmaFMat ℓ)ᵀ) (fun ℓ ↦ (projOp X (ρMat ℓ))ᵀ) Lcur := Iff.rfl
@[simp, grind =]
theorem isLStepSol_iff [Fintype ιPair] [Fintype ιMat]
    (Dmat : ιPair → Matrix (Fin Nx) (Fin Nx) ℝ) (Mmat : ιPair → Matrix (Fin G) (Fin G) ℝ)
    (ρMat : ιMat → Matrix (Fin Nx) (Fin Nx) ℝ)
    (sigmaMat sigmaFMat : ιMat → Matrix (Fin G) (Fin G) ℝ)
    (X : Matrix (Fin Nx) (Fin r) ℝ) (Lcur Lnext : Matrix (Fin G) (Fin r) ℝ) :
    IsLStepSol Dmat Mmat ρMat sigmaMat sigmaFMat X Lcur Lnext ↔
      lossSysOp (fun p ↦ (Mmat p)ᵀ) (fun p ↦ (projOp X (Dmat p))ᵀ)
        (fun ℓ ↦ (sigmaMat ℓ)ᵀ) (fun ℓ ↦ (projOp X (ρMat ℓ))ᵀ) Lnext =
        fissionSysOp (fun ℓ ↦ (sigmaFMat ℓ)ᵀ) (fun ℓ ↦ (projOp X (ρMat ℓ))ᵀ) Lcur := Iff.rfl

private lemma transpose_multitermSylvesterMap {ι m n : Type*} [Fintype ι] [Fintype m] [Fintype n]
    (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ) (Z : Matrix m n ℝ) :
    (Matrix.multitermSylvesterMap A B Z)ᵀ =
      Matrix.multitermSylvesterMap (fun i ↦ (B i)ᵀ) (fun i ↦ (A i)ᵀ) Zᵀ := by
  rw [Matrix.multitermSylvesterMap_apply, Matrix.multitermSylvesterMap_apply, Matrix.transpose_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mul_assoc]

/-- Equivalence between `IsLStepSol` and the two-sided projected system. -/
theorem isLStepSol_iff_twoSidedProjOp [Fintype ιPair] [Fintype ιMat]
    (Dmat : ιPair → Matrix (Fin Nx) (Fin Nx) ℝ) (Mmat : ιPair → Matrix (Fin G) (Fin G) ℝ)
    (ρMat : ιMat → Matrix (Fin Nx) (Fin Nx) ℝ)
    (sigmaMat sigmaFMat : ιMat → Matrix (Fin G) (Fin G) ℝ)
    (X : Matrix (Fin Nx) (Fin r) ℝ) (Lcur Lnext : Matrix (Fin G) (Fin r) ℝ) :
    IsLStepSol Dmat Mmat ρMat sigmaMat sigmaFMat X Lcur Lnext ↔
      Matrix.twoSidedProjOp (lossSysOp Dmat Mmat ρMat sigmaMat) X 1 Lnextᵀ =
        Xᵀ * fissionSysOp ρMat sigmaFMat (X * Lcurᵀ) * (1 : Matrix (Fin G) (Fin G) ℝ) := by
  rw [isLStepSol_iff, twoSidedProjOp_lossSysOp,
    show X * Lcurᵀ = X * Lcurᵀ * (1 : Matrix (Fin G) (Fin G) ℝ)ᵀ by
      rw [Matrix.transpose_one, Matrix.mul_one],
    twoSidedProjOp_fissionSysOp]
  simp only [projOp_one]
  rw [← Matrix.transpose_inj, lossSysOp_apply, lossSysOp_apply, fissionSysOp_apply,
    fissionSysOp_apply, Matrix.transpose_add, Matrix.transpose_neg,
    transpose_multitermSylvesterMap, transpose_multitermSylvesterMap,
    transpose_multitermSylvesterMap]
  simp only [Matrix.transpose_transpose]

/-- Residual-orthogonality equivalence for the L-step equation. -/
theorem isLStepSol_iff_residual_orthog [Fintype ιPair] [Fintype ιMat]
    (Dmat : ιPair → Matrix (Fin Nx) (Fin Nx) ℝ) (Mmat : ιPair → Matrix (Fin G) (Fin G) ℝ)
    (ρMat : ιMat → Matrix (Fin Nx) (Fin Nx) ℝ)
    (sigmaMat sigmaFMat : ιMat → Matrix (Fin G) (Fin G) ℝ)
    (X : Matrix (Fin Nx) (Fin r) ℝ) (Lcur Lnext : Matrix (Fin G) (Fin r) ℝ) :
    IsLStepSol Dmat Mmat ρMat sigmaMat sigmaFMat X Lcur Lnext ↔
      Xᵀ * (fissionSysOp ρMat sigmaFMat (X * Lcurᵀ) -
        lossSysOp Dmat Mmat ρMat sigmaMat (X * Lnextᵀ)) = 0 := by
  rw [isLStepSol_iff_twoSidedProjOp, Matrix.twoSidedProjOp_apply]
  simp only [Matrix.transpose_one, Matrix.mul_one]
  rw [Matrix.mul_sub, sub_eq_zero, eq_comm]

/-- **Erratum 3c disproof (`template.tex`, line 371)**: on `Fin 2` (`r = Nx = G = 2`) with
`D = 0`, `\rho = I`, `X = S = W = I`, `\Sigma = [[1, 2], [0, 1]]`, and `\widetilde{\Sigma}_f = I`,
`Lpaper = [[1, -2], [0, 1]]` uniquely solves `lStepUntransposedEq` and fails the true system and
`IsLStepSol`, whereas `Lpaperᵀ` uniquely solves `IsLStepSol` and recovers the true solution. -/
theorem erratum3c_untransposed_lStep_false :
    let Dmat : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 0
    let Mmat : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 0
    let ρMat : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let sigmaMat : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ :=
      fun _ ↦ Matrix.of fun i j ↦ if i = 0 then (if j = 0 then (1 : ℝ) else 2)
        else (if j = 0 then 0 else 1)
    let sigmaFMat : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let X : Matrix (Fin 2) (Fin 2) ℝ := 1
    let S : Matrix (Fin 2) (Fin 2) ℝ := 1
    let W : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Lcur : Matrix (Fin 2) (Fin 2) ℝ := basisL W S
    let Lpaper : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 then (if j = 0 then (1 : ℝ) else -2)
        else (if j = 0 then 0 else 1)
    X.IsOrthonormalCols ∧ W.IsOrthonormalCols ∧
      (∃! Lnext, lStepUntransposedEq Dmat Mmat ρMat sigmaMat sigmaFMat X Lcur Lnext) ∧
      lStepUntransposedEq Dmat Mmat ρMat sigmaMat sigmaFMat X Lcur Lpaper ∧
      lossSysOp Dmat Mmat ρMat sigmaMat (X * Lpaperᵀ) ≠
        fissionSysOp ρMat sigmaFMat (lowRankEval X S W) ∧
      ¬ IsLStepSol Dmat Mmat ρMat sigmaMat sigmaFMat X Lcur Lpaper ∧
      (∃! Lnext, IsLStepSol Dmat Mmat ρMat sigmaMat sigmaFMat X Lcur Lnext) ∧
      IsLStepSol Dmat Mmat ρMat sigmaMat sigmaFMat X Lcur Lpaperᵀ ∧
      lossSysOp Dmat Mmat ρMat sigmaMat (X * (Lpaperᵀ)ᵀ) =
        fissionSysOp ρMat sigmaFMat (lowRankEval X S W) := by
  intro Dmat Mmat ρMat sigmaMat sigmaFMat X S W Lcur Lpaper
  have hX : X.IsOrthonormalCols := Matrix.isOrthonormalCols_one
  have hW : W.IsOrthonormalCols := Matrix.isOrthonormalCols_one
  have hLcur : Lcur = 1 := by
    simp only [Lcur, basisL_apply, W, S, Matrix.transpose_one, Matrix.mul_one]
  have hΦ₀ : lowRankEval X S W = 1 := by
    simp only [lowRankEval_apply, X, S, W, Matrix.transpose_one, Matrix.mul_one]
  have hmul_paper : Lpaper * sigmaMat 0 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp only [Lpaper, sigmaMat, Matrix.mul_apply,
      Matrix.of_apply, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero,
      Matrix.one_apply_eq] <;> norm_num
  have hpaper_mul : sigmaMat 0 * Lpaper = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp only [Lpaper, sigmaMat, Matrix.mul_apply,
      Matrix.of_apply, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero,
      Matrix.one_apply_eq] <;> norm_num
  have hpaper : lStepUntransposedEq Dmat Mmat ρMat sigmaMat sigmaFMat X Lcur Lpaper := by
    rw [lStepUntransposedEq_iff, lossSysOp_apply, fissionSysOp_apply,
      Matrix.multitermSylvesterMap_apply, Matrix.multitermSylvesterMap_apply,
      Matrix.multitermSylvesterMap_apply, hLcur]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Dmat, Mmat, ρMat,
      sigmaFMat, X, projOp_one, Matrix.zero_mul, Matrix.mul_zero, neg_zero, zero_add,
      Matrix.one_mul, Matrix.mul_one, hmul_paper]
  have hpaper_uniq :
      ∃! Lnext, lStepUntransposedEq Dmat Mmat ρMat sigmaMat sigmaFMat X Lcur Lnext := by
    refine ⟨Lpaper, hpaper, fun Lnext hL ↦ ?_⟩; dsimp only at hL
    rw [lStepUntransposedEq_iff, lossSysOp_apply, fissionSysOp_apply,
      Matrix.multitermSylvesterMap_apply, Matrix.multitermSylvesterMap_apply,
      Matrix.multitermSylvesterMap_apply, hLcur] at hL
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Dmat, Mmat, ρMat,
      sigmaFMat, X, projOp_one, Matrix.zero_mul, Matrix.mul_zero, neg_zero, zero_add,
      Matrix.one_mul, Matrix.mul_one] at hL
    calc Lnext = Lnext * (sigmaMat 0 * Lpaper) := by rw [hpaper_mul, Matrix.mul_one]
      _ = (Lnext * sigmaMat 0) * Lpaper := (Matrix.mul_assoc _ _ _).symm
      _ = Lpaper := by rw [hL, Matrix.one_mul]
  have hfull_ne : lossSysOp Dmat Mmat ρMat sigmaMat (X * Lpaperᵀ) ≠
      fissionSysOp ρMat sigmaFMat (lowRankEval X S W) := by
    intro heq
    rw [hΦ₀, lossSysOp_apply, fissionSysOp_apply, Matrix.multitermSylvesterMap_apply,
      Matrix.multitermSylvesterMap_apply, Matrix.multitermSylvesterMap_apply] at heq
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Dmat, Mmat, ρMat,
      sigmaFMat, X, Matrix.zero_mul, Matrix.mul_zero, neg_zero, zero_add, Matrix.one_mul,
      Matrix.mul_one] at heq
    have h11 := congr_fun₂ heq 1 1
    simp only [Lpaper, sigmaMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero] at h11
    norm_num at h11
  have hnot_l : ¬ IsLStepSol Dmat Mmat ρMat sigmaMat sigmaFMat X Lcur Lpaper := fun hl ↦ by
    rw [isLStepSol_iff_twoSidedProjOp, Matrix.twoSidedProjOp_apply, Matrix.transpose_one,
      Matrix.one_mul, Matrix.mul_one] at hl
    have hne := hfull_ne
    simp only [X, hLcur, hΦ₀, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one] at hne hl
    exact hne hl
  have htrue : IsLStepSol Dmat Mmat ρMat sigmaMat sigmaFMat X Lcur Lpaperᵀ := by
    rw [isLStepSol_iff_twoSidedProjOp, Matrix.twoSidedProjOp_apply, Matrix.transpose_one,
      Matrix.transpose_transpose, Matrix.one_mul, Matrix.mul_one, hLcur, lossSysOp_apply,
      fissionSysOp_apply, Matrix.multitermSylvesterMap_apply, Matrix.multitermSylvesterMap_apply,
      Matrix.multitermSylvesterMap_apply]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Dmat, Mmat, ρMat,
      sigmaFMat, X, Matrix.zero_mul, Matrix.mul_zero, neg_zero, zero_add, Matrix.one_mul,
      Matrix.mul_one, hmul_paper, Matrix.transpose_one]
  have htrue_full : lossSysOp Dmat Mmat ρMat sigmaMat (X * (Lpaperᵀ)ᵀ) =
      fissionSysOp ρMat sigmaFMat (lowRankEval X S W) := by
    have ht := (isLStepSol_iff_twoSidedProjOp Dmat Mmat ρMat sigmaMat sigmaFMat X Lcur Lpaperᵀ).mp
      htrue
    simpa only [Matrix.twoSidedProjOp_apply, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one,
      X, hLcur, hΦ₀] using ht
  have htrue_uniq : ∃! Lnext, IsLStepSol Dmat Mmat ρMat sigmaMat sigmaFMat X Lcur Lnext := by
    refine ⟨Lpaperᵀ, htrue, fun Lnext hL ↦ ?_⟩; dsimp only at hL
    rw [isLStepSol_iff_twoSidedProjOp, Matrix.twoSidedProjOp_apply, Matrix.transpose_one,
      Matrix.one_mul, Matrix.mul_one, hLcur, lossSysOp_apply, fissionSysOp_apply,
      Matrix.multitermSylvesterMap_apply, Matrix.multitermSylvesterMap_apply,
      Matrix.multitermSylvesterMap_apply] at hL
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Dmat, Mmat, ρMat,
      sigmaFMat, X, Matrix.zero_mul, Matrix.mul_zero, neg_zero, zero_add, Matrix.one_mul,
      Matrix.mul_one, Matrix.transpose_one] at hL
    have hlt : Lnextᵀ = Lpaper := calc
      Lnextᵀ = Lnextᵀ * (sigmaMat 0 * Lpaper) := by rw [hpaper_mul, Matrix.mul_one]
      _ = (Lnextᵀ * sigmaMat 0) * Lpaper := (Matrix.mul_assoc _ _ _).symm
      _ = Lpaper := by rw [hL, Matrix.one_mul]
    rw [← Matrix.transpose_transpose Lnext, hlt]
  exact ⟨hX, hW, hpaper_uniq, hpaper, hfull_ne, hnot_l, htrue_uniq, htrue, htrue_full⟩

/-- **Four-way Galerkin TFAE for the L-step**. -/
theorem isLStepSol_tfae [Fintype ιPair] [Fintype ιMat]
    (Dmat : ιPair → Matrix (Fin Nx) (Fin Nx) ℝ) (Mmat : ιPair → Matrix (Fin G) (Fin G) ℝ)
    (ρMat : ιMat → Matrix (Fin Nx) (Fin Nx) ℝ)
    (sigmaMat sigmaFMat : ιMat → Matrix (Fin G) (Fin G) ℝ)
    (hSymm : ∀ U V : Matrix (Fin Nx) (Fin G) ℝ,
      ⟪lossSysOp Dmat Mmat ρMat sigmaMat U, V⟫_ℝ = ⟪U, lossSysOp Dmat Mmat ρMat sigmaMat V⟫_ℝ)
    (hNonneg : ∀ U : Matrix (Fin Nx) (Fin G) ℝ, 0 ≤ ⟪U, lossSysOp Dmat Mmat ρMat sigmaMat U⟫_ℝ)
    {X : Matrix (Fin Nx) (Fin r) ℝ} {Lcur Lnext : Matrix (Fin G) (Fin r) ℝ}
    {Φ_star : Matrix (Fin Nx) (Fin G) ℝ}
    (hSol : lossSysOp Dmat Mmat ρMat sigmaMat Φ_star = fissionSysOp ρMat sigmaFMat (X * Lcurᵀ)) :
    List.TFAE
      [IsLStepSol Dmat Mmat ρMat sigmaMat sigmaFMat X Lcur Lnext,
       Matrix.twoSidedProjOp (lossSysOp Dmat Mmat ρMat sigmaMat) X 1 Lnextᵀ =
         Xᵀ * fissionSysOp ρMat sigmaFMat (X * Lcurᵀ) * (1 : Matrix (Fin G) (Fin G) ℝ),
       Xᵀ * (fissionSysOp ρMat sigmaFMat (X * Lcurᵀ) -
         lossSysOp Dmat Mmat ρMat sigmaMat (X * Lnextᵀ)) = 0,
       ∀ Z : Matrix (Fin G) (Fin r) ℝ,
         Matrix.symmQuadFunctional (lossSysOp Dmat Mmat ρMat sigmaMat)
           (fissionSysOp ρMat sigmaFMat (X * Lcurᵀ)) (X * Lnextᵀ) ≤
           Matrix.symmQuadFunctional (lossSysOp Dmat Mmat ρMat sigmaMat)
             (fissionSysOp ρMat sigmaFMat (X * Lcurᵀ)) (X * Zᵀ),
       ∀ Z : Matrix (Fin G) (Fin r) ℝ,
         Matrix.opEnergyNorm (lossSysOp Dmat Mmat ρMat sigmaMat) (Φ_star - X * Lnextᵀ) ≤
           Matrix.opEnergyNorm (lossSysOp Dmat Mmat ρMat sigmaMat) (Φ_star - X * Zᵀ)] := by
  have htfae := Matrix.twoSidedGalerkin_tfae hSymm hNonneg hSol
    X (1 : Matrix (Fin G) (Fin G) ℝ) Lnextᵀ (X := 0)
  simp only [zero_add, Matrix.transpose_one, Matrix.mul_one] at htfae
  let L := lossSysOp Dmat Mmat ρMat sigmaMat
  let C := fissionSysOp ρMat sigmaFMat (X * Lcurᵀ)
  have h4 : (∀ Z : Matrix (Fin r) (Fin G) ℝ,
      Matrix.symmQuadFunctional L C (X * Lnextᵀ) ≤ Matrix.symmQuadFunctional L C (X * Z)) ↔
      (∀ Z : Matrix (Fin G) (Fin r) ℝ,
        Matrix.symmQuadFunctional L C (X * Lnextᵀ) ≤ Matrix.symmQuadFunctional L C (X * Zᵀ)) :=
    ⟨fun h Z ↦ h Zᵀ, fun h Z ↦ by simpa only [Matrix.transpose_transpose] using h Zᵀ⟩
  have h5 : (∀ Z : Matrix (Fin r) (Fin G) ℝ,
      Matrix.opEnergyNorm L (Φ_star - X * Lnextᵀ) ≤ Matrix.opEnergyNorm L (Φ_star - X * Z)) ↔
      (∀ Z : Matrix (Fin G) (Fin r) ℝ,
        Matrix.opEnergyNorm L (Φ_star - X * Lnextᵀ) ≤ Matrix.opEnergyNorm L (Φ_star - X * Zᵀ)) :=
    ⟨fun h Z ↦ h Zᵀ, fun h Z ↦ by simpa only [Matrix.transpose_transpose] using h Zᵀ⟩
  tfae_have 1 ↔ 2 := isLStepSol_iff_twoSidedProjOp Dmat Mmat ρMat sigmaMat sigmaFMat X Lcur Lnext
  tfae_have 1 ↔ 3 := isLStepSol_iff_residual_orthog Dmat Mmat ρMat sigmaMat sigmaFMat X Lcur Lnext
  tfae_have 4 ↔ 3 := h4.symm.trans (htfae.out 1 2)
  tfae_have 3 ↔ 5 := (htfae.out 2 3).trans h5
  tfae_finish

/-- **L-step Pythagorean decomposition** in operator energy quadratic form. -/
theorem lStep_pythagorean [Fintype ιPair] [Fintype ιMat]
    (Dmat : ιPair → Matrix (Fin Nx) (Fin Nx) ℝ) (Mmat : ιPair → Matrix (Fin G) (Fin G) ℝ)
    (ρMat : ιMat → Matrix (Fin Nx) (Fin Nx) ℝ)
    (sigmaMat sigmaFMat : ιMat → Matrix (Fin G) (Fin G) ℝ)
    (hSymm : ∀ U V : Matrix (Fin Nx) (Fin G) ℝ,
      ⟪lossSysOp Dmat Mmat ρMat sigmaMat U, V⟫_ℝ = ⟪U, lossSysOp Dmat Mmat ρMat sigmaMat V⟫_ℝ)
    {X : Matrix (Fin Nx) (Fin r) ℝ} {Lcur Lnext : Matrix (Fin G) (Fin r) ℝ}
    {Φ_star : Matrix (Fin Nx) (Fin G) ℝ}
    (hSol : lossSysOp Dmat Mmat ρMat sigmaMat Φ_star = fissionSysOp ρMat sigmaFMat (X * Lcurᵀ))
    (hL : IsLStepSol Dmat Mmat ρMat sigmaMat sigmaFMat X Lcur Lnext)
    (Z : Matrix (Fin G) (Fin r) ℝ) :
    Matrix.opEnergyQuad (lossSysOp Dmat Mmat ρMat sigmaMat) (Φ_star - X * Zᵀ) =
      Matrix.opEnergyQuad (lossSysOp Dmat Mmat ρMat sigmaMat) (Φ_star - X * Lnextᵀ) +
        Matrix.opEnergyQuad (lossSysOp Dmat Mmat ρMat sigmaMat) (X * (Lnext - Z)ᵀ) := by
  have horth :=
    (isLStepSol_iff_residual_orthog Dmat Mmat ρMat sigmaMat sigmaFMat X Lcur Lnext).mp hL
  have hpy := Matrix.twoSidedGalerkin_pythagorean hSymm hSol X (1 : Matrix (Fin G) (Fin G) ℝ)
    (X := 0) (α₀ := Lnextᵀ)
    (by simpa only [zero_add, Matrix.transpose_one, Matrix.mul_one] using horth) Zᵀ
  simpa only [zero_add, Matrix.transpose_one, Matrix.mul_one, ← Matrix.transpose_sub] using hpy

/-- **Unique solvability of the L-step**: under strict Frobenius positivity of `lossSysOp` and
orthonormal columns of `X`, `IsLStepSol` has a unique solution `Lnext`. -/
theorem existsUnique_lStepSol [Fintype ιPair] [Fintype ιMat]
    (Dmat : ιPair → Matrix (Fin Nx) (Fin Nx) ℝ) (Mmat : ιPair → Matrix (Fin G) (Fin G) ℝ)
    (ρMat : ιMat → Matrix (Fin Nx) (Fin Nx) ℝ)
    (sigmaMat sigmaFMat : ιMat → Matrix (Fin G) (Fin G) ℝ)
    (hPos : ∀ U : Matrix (Fin Nx) (Fin G) ℝ, U ≠ 0 → 0 < ⟪U, lossSysOp Dmat Mmat ρMat sigmaMat U⟫_ℝ)
    {X : Matrix (Fin Nx) (Fin r) ℝ} (hX : X.IsOrthonormalCols)
    (Lcur : Matrix (Fin G) (Fin r) ℝ) :
    ∃! Lnext : Matrix (Fin G) (Fin r) ℝ,
      IsLStepSol Dmat Mmat ρMat sigmaMat sigmaFMat X Lcur Lnext := by
  obtain ⟨α₀, hα₀, hα₀_uniq⟩ := Matrix.existsUnique_twoSidedGalerkin_coeff hPos
    (fissionSysOp ρMat sigmaFMat (X * Lcurᵀ)) 0
    hX.mulVec_injective Matrix.isOrthonormalCols_one.mulVec_injective
  refine ⟨α₀ᵀ, ?_, fun Lnext hL ↦ ?_⟩
  · dsimp only; rw [isLStepSol_iff_residual_orthog, Matrix.transpose_transpose]
    simpa only [zero_add, Matrix.transpose_one, Matrix.mul_one] using hα₀
  · dsimp only at hL; rw [isLStepSol_iff_residual_orthog] at hL
    have heq := hα₀_uniq Lnextᵀ (by
      simpa only [zero_add, Matrix.transpose_one, Matrix.mul_one] using hL)
    rw [← Matrix.transpose_transpose Lnext, heq]
end LStep

/-! ### 5. S-step, QR extraction, and full-rank exact recovery -/

section SStepAndQR
variable {ιPair ιMat : Type*} {Nx G r : ℕ}

/-- Spatial basis overlap matrix `M_x = Xnextᵀ * Xcur`. -/
def overlapLeft (Xnext Xcur : Matrix (Fin Nx) (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  Xnextᵀ * Xcur

/-- Definitional expansion of `Papers.arxiv_2409_14938.overlapLeft`. -/
theorem overlapLeft_def (Xnext Xcur : Matrix (Fin Nx) (Fin r) ℝ) :
    overlapLeft Xnext Xcur = Xnextᵀ * Xcur := rfl
@[simp, grind =]
theorem overlapLeft_apply (Xnext Xcur : Matrix (Fin Nx) (Fin r) ℝ) :
    overlapLeft Xnext Xcur = Xnextᵀ * Xcur := rfl

/-- Energy-group basis overlap matrix `N_w = Wnextᵀ * Wcur`. -/
def overlapRight (Wnext Wcur : Matrix (Fin G) (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  Wnextᵀ * Wcur

/-- Definitional expansion of `Papers.arxiv_2409_14938.overlapRight`. -/
theorem overlapRight_def (Wnext Wcur : Matrix (Fin G) (Fin r) ℝ) :
    overlapRight Wnext Wcur = Wnextᵀ * Wcur := rfl
@[simp, grind =]
theorem overlapRight_apply (Wnext Wcur : Matrix (Fin G) (Fin r) ℝ) :
    overlapRight Wnext Wcur = Wnextᵀ * Wcur := rfl

/-- Projected S-step seed core `S = M_x * Scur * N_wᵀ = (Xnextᵀ * Xcur) * Scur * (Wnextᵀ * Wcur)ᵀ`.
-/
def sProj (Xnext : Matrix (Fin Nx) (Fin r) ℝ) (Wnext : Matrix (Fin G) (Fin r) ℝ)
    (Xcur : Matrix (Fin Nx) (Fin r) ℝ) (Wcur : Matrix (Fin G) (Fin r) ℝ)
    (Scur : Matrix (Fin r) (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  overlapLeft Xnext Xcur * Scur * (overlapRight Wnext Wcur)ᵀ

/-- Definitional expansion of `Papers.arxiv_2409_14938.sProj`. -/
theorem sProj_def (Xnext : Matrix (Fin Nx) (Fin r) ℝ) (Wnext : Matrix (Fin G) (Fin r) ℝ)
    (Xcur : Matrix (Fin Nx) (Fin r) ℝ) (Wcur : Matrix (Fin G) (Fin r) ℝ)
    (Scur : Matrix (Fin r) (Fin r) ℝ) :
    sProj Xnext Wnext Xcur Wcur Scur = overlapLeft Xnext Xcur * Scur * (overlapRight Wnext Wcur)ᵀ :=
  rfl
@[simp, grind =]
theorem sProj_apply (Xnext : Matrix (Fin Nx) (Fin r) ℝ) (Wnext : Matrix (Fin G) (Fin r) ℝ)
    (Xcur : Matrix (Fin Nx) (Fin r) ℝ) (Wcur : Matrix (Fin G) (Fin r) ℝ)
    (Scur : Matrix (Fin r) (Fin r) ℝ) :
    sProj Xnext Wnext Xcur Wcur Scur = (Xnextᵀ * Xcur) * Scur * (Wnextᵀ * Wcur)ᵀ := rfl

/-- **Exact projection identity for `sProj`**: `lowRankEval Xnext (sProj ...) Wnext =
(Xnext * Xnextᵀ) * lowRankEval Xcur Scur Wcur * (Wnext * Wnextᵀ)`. -/
theorem lowRankEval_sProj (Xnext : Matrix (Fin Nx) (Fin r) ℝ) (Wnext : Matrix (Fin G) (Fin r) ℝ)
    (Xcur : Matrix (Fin Nx) (Fin r) ℝ) (Wcur : Matrix (Fin G) (Fin r) ℝ)
    (Scur : Matrix (Fin r) (Fin r) ℝ) :
    lowRankEval Xnext (sProj Xnext Wnext Xcur Wcur Scur) Wnext =
      (Xnext * Xnextᵀ) * lowRankEval Xcur Scur Wcur * (Wnext * Wnextᵀ) := by
  simp only [lowRankEval_apply, sProj_apply, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_assoc]

/-- **S-step equation** (`template.tex`, lines 380–382):
`-\sum \widehat{D}_{n+1} \widetilde{S}^{n+1} \widehat{M}_{n+1} +`
`\sum \widehat{\rho}_{n+1} \widetilde{S}^{n+1} \widehat{\Sigma}_{n+1} =`
`\sum \widehat{\rho}_{n+1} S \widehat{\Sigma}_{f,n+1}`. -/
def IsSStepSol [Fintype ιPair] [Fintype ιMat] (Dmat : ιPair → Matrix (Fin Nx) (Fin Nx) ℝ)
    (Mmat : ιPair → Matrix (Fin G) (Fin G) ℝ) (ρMat : ιMat → Matrix (Fin Nx) (Fin Nx) ℝ)
    (sigmaMat sigmaFMat : ιMat → Matrix (Fin G) (Fin G) ℝ)
    (Xnext Xcur : Matrix (Fin Nx) (Fin r) ℝ) (Wnext Wcur : Matrix (Fin G) (Fin r) ℝ)
    (Scur Snext : Matrix (Fin r) (Fin r) ℝ) : Prop :=
  lossSysOp (fun p ↦ projOp Xnext (Dmat p)) (fun p ↦ projOp Wnext (Mmat p))
    (fun ℓ ↦ projOp Xnext (ρMat ℓ)) (fun ℓ ↦ projOp Wnext (sigmaMat ℓ)) Snext =
    fissionSysOp (fun ℓ ↦ projOp Xnext (ρMat ℓ)) (fun ℓ ↦ projOp Wnext (sigmaFMat ℓ))
      (sProj Xnext Wnext Xcur Wcur Scur)

/-- Definitional expansion of `Papers.arxiv_2409_14938.IsSStepSol`. -/
theorem isSStepSol_def [Fintype ιPair] [Fintype ιMat]
    (Dmat : ιPair → Matrix (Fin Nx) (Fin Nx) ℝ) (Mmat : ιPair → Matrix (Fin G) (Fin G) ℝ)
    (ρMat : ιMat → Matrix (Fin Nx) (Fin Nx) ℝ)
    (sigmaMat sigmaFMat : ιMat → Matrix (Fin G) (Fin G) ℝ)
    (Xnext Xcur : Matrix (Fin Nx) (Fin r) ℝ) (Wnext Wcur : Matrix (Fin G) (Fin r) ℝ)
    (Scur Snext : Matrix (Fin r) (Fin r) ℝ) :
    IsSStepSol Dmat Mmat ρMat sigmaMat sigmaFMat Xnext Xcur Wnext Wcur Scur Snext ↔
      lossSysOp (fun p ↦ projOp Xnext (Dmat p)) (fun p ↦ projOp Wnext (Mmat p))
        (fun ℓ ↦ projOp Xnext (ρMat ℓ)) (fun ℓ ↦ projOp Wnext (sigmaMat ℓ)) Snext =
        fissionSysOp (fun ℓ ↦ projOp Xnext (ρMat ℓ)) (fun ℓ ↦ projOp Wnext (sigmaFMat ℓ))
          (sProj Xnext Wnext Xcur Wcur Scur) := Iff.rfl
@[simp, grind =]
theorem isSStepSol_iff [Fintype ιPair] [Fintype ιMat]
    (Dmat : ιPair → Matrix (Fin Nx) (Fin Nx) ℝ) (Mmat : ιPair → Matrix (Fin G) (Fin G) ℝ)
    (ρMat : ιMat → Matrix (Fin Nx) (Fin Nx) ℝ)
    (sigmaMat sigmaFMat : ιMat → Matrix (Fin G) (Fin G) ℝ)
    (Xnext Xcur : Matrix (Fin Nx) (Fin r) ℝ) (Wnext Wcur : Matrix (Fin G) (Fin r) ℝ)
    (Scur Snext : Matrix (Fin r) (Fin r) ℝ) :
    IsSStepSol Dmat Mmat ρMat sigmaMat sigmaFMat Xnext Xcur Wnext Wcur Scur Snext ↔
      lossSysOp (fun p ↦ projOp Xnext (Dmat p)) (fun p ↦ projOp Wnext (Mmat p))
        (fun ℓ ↦ projOp Xnext (ρMat ℓ)) (fun ℓ ↦ projOp Wnext (sigmaMat ℓ)) Snext =
        fissionSysOp (fun ℓ ↦ projOp Xnext (ρMat ℓ)) (fun ℓ ↦ projOp Wnext (sigmaFMat ℓ))
          (sProj Xnext Wnext Xcur Wcur Scur) := Iff.rfl

/-- Equivalence between `IsSStepSol` and the two-sided projected system. -/
theorem isSStepSol_iff_twoSidedProjOp [Fintype ιPair] [Fintype ιMat]
    (Dmat : ιPair → Matrix (Fin Nx) (Fin Nx) ℝ) (Mmat : ιPair → Matrix (Fin G) (Fin G) ℝ)
    (ρMat : ιMat → Matrix (Fin Nx) (Fin Nx) ℝ)
    (sigmaMat sigmaFMat : ιMat → Matrix (Fin G) (Fin G) ℝ)
    (Xnext Xcur : Matrix (Fin Nx) (Fin r) ℝ) (Wnext Wcur : Matrix (Fin G) (Fin r) ℝ)
    (Scur Snext : Matrix (Fin r) (Fin r) ℝ) :
    IsSStepSol Dmat Mmat ρMat sigmaMat sigmaFMat Xnext Xcur Wnext Wcur Scur Snext ↔
      Matrix.twoSidedProjOp (lossSysOp Dmat Mmat ρMat sigmaMat) Xnext Wnext Snext =
        Xnextᵀ * fissionSysOp ρMat sigmaFMat
          ((Xnext * Xnextᵀ) * lowRankEval Xcur Scur Wcur * (Wnext * Wnextᵀ)) * Wnext := by
  rw [isSStepSol_iff, twoSidedProjOp_lossSysOp, ← twoSidedProjOp_fissionSysOp,
    ← lowRankEval_apply Xnext (sProj Xnext Wnext Xcur Wcur Scur) Wnext, lowRankEval_sProj]

/-- Residual-orthogonality equivalence for the S-step equation. -/
theorem isSStepSol_iff_residual_orthog [Fintype ιPair] [Fintype ιMat]
    (Dmat : ιPair → Matrix (Fin Nx) (Fin Nx) ℝ) (Mmat : ιPair → Matrix (Fin G) (Fin G) ℝ)
    (ρMat : ιMat → Matrix (Fin Nx) (Fin Nx) ℝ)
    (sigmaMat sigmaFMat : ιMat → Matrix (Fin G) (Fin G) ℝ)
    (Xnext Xcur : Matrix (Fin Nx) (Fin r) ℝ) (Wnext Wcur : Matrix (Fin G) (Fin r) ℝ)
    (Scur Snext : Matrix (Fin r) (Fin r) ℝ) :
    IsSStepSol Dmat Mmat ρMat sigmaMat sigmaFMat Xnext Xcur Wnext Wcur Scur Snext ↔
      Xnextᵀ * (fissionSysOp ρMat sigmaFMat
          ((Xnext * Xnextᵀ) * lowRankEval Xcur Scur Wcur * (Wnext * Wnextᵀ)) -
        lossSysOp Dmat Mmat ρMat sigmaMat (lowRankEval Xnext Snext Wnext)) * Wnext = 0 := by
  rw [isSStepSol_iff_twoSidedProjOp, Matrix.twoSidedProjOp_apply,
    lowRankEval_apply Xnext Snext Wnext, Matrix.mul_sub, Matrix.sub_mul, sub_eq_zero, eq_comm]

/-- **Four-way Galerkin TFAE for the S-step**. -/
theorem isSStepSol_tfae [Fintype ιPair] [Fintype ιMat]
    (Dmat : ιPair → Matrix (Fin Nx) (Fin Nx) ℝ) (Mmat : ιPair → Matrix (Fin G) (Fin G) ℝ)
    (ρMat : ιMat → Matrix (Fin Nx) (Fin Nx) ℝ)
    (sigmaMat sigmaFMat : ιMat → Matrix (Fin G) (Fin G) ℝ)
    (hSymm : ∀ U V : Matrix (Fin Nx) (Fin G) ℝ,
      ⟪lossSysOp Dmat Mmat ρMat sigmaMat U, V⟫_ℝ = ⟪U, lossSysOp Dmat Mmat ρMat sigmaMat V⟫_ℝ)
    (hNonneg : ∀ U : Matrix (Fin Nx) (Fin G) ℝ, 0 ≤ ⟪U, lossSysOp Dmat Mmat ρMat sigmaMat U⟫_ℝ)
    {Xnext Xcur : Matrix (Fin Nx) (Fin r) ℝ} {Wnext Wcur : Matrix (Fin G) (Fin r) ℝ}
    {Scur Snext : Matrix (Fin r) (Fin r) ℝ} {Φ_star : Matrix (Fin Nx) (Fin G) ℝ}
    (hSol : lossSysOp Dmat Mmat ρMat sigmaMat Φ_star = fissionSysOp ρMat sigmaFMat
      ((Xnext * Xnextᵀ) * lowRankEval Xcur Scur Wcur * (Wnext * Wnextᵀ))) :
    List.TFAE
      [IsSStepSol Dmat Mmat ρMat sigmaMat sigmaFMat Xnext Xcur Wnext Wcur Scur Snext,
       Matrix.twoSidedProjOp (lossSysOp Dmat Mmat ρMat sigmaMat) Xnext Wnext Snext =
         Xnextᵀ * fissionSysOp ρMat sigmaFMat
           ((Xnext * Xnextᵀ) * lowRankEval Xcur Scur Wcur * (Wnext * Wnextᵀ)) * Wnext,
       Xnextᵀ * (fissionSysOp ρMat sigmaFMat
           ((Xnext * Xnextᵀ) * lowRankEval Xcur Scur Wcur * (Wnext * Wnextᵀ)) -
         lossSysOp Dmat Mmat ρMat sigmaMat (lowRankEval Xnext Snext Wnext)) * Wnext = 0,
       ∀ Z : Matrix (Fin r) (Fin r) ℝ,
         Matrix.symmQuadFunctional (lossSysOp Dmat Mmat ρMat sigmaMat)
           (fissionSysOp ρMat sigmaFMat
             ((Xnext * Xnextᵀ) * lowRankEval Xcur Scur Wcur * (Wnext * Wnextᵀ)))
           (lowRankEval Xnext Snext Wnext) ≤
           Matrix.symmQuadFunctional (lossSysOp Dmat Mmat ρMat sigmaMat)
             (fissionSysOp ρMat sigmaFMat
               ((Xnext * Xnextᵀ) * lowRankEval Xcur Scur Wcur * (Wnext * Wnextᵀ)))
             (lowRankEval Xnext Z Wnext),
       ∀ Z : Matrix (Fin r) (Fin r) ℝ,
         Matrix.opEnergyNorm (lossSysOp Dmat Mmat ρMat sigmaMat)
           (Φ_star - lowRankEval Xnext Snext Wnext) ≤
           Matrix.opEnergyNorm (lossSysOp Dmat Mmat ρMat sigmaMat)
             (Φ_star - lowRankEval Xnext Z Wnext)] := by
  have htfae := Matrix.twoSidedGalerkin_tfae hSymm hNonneg hSol Xnext Wnext Snext (X := 0)
  simp only [zero_add, ← lowRankEval_apply] at htfae
  tfae_have 1 ↔ 2 := isSStepSol_iff_twoSidedProjOp Dmat Mmat ρMat sigmaMat sigmaFMat
    Xnext Xcur Wnext Wcur Scur Snext
  tfae_have 1 ↔ 3 := isSStepSol_iff_residual_orthog Dmat Mmat ρMat sigmaMat sigmaFMat
    Xnext Xcur Wnext Wcur Scur Snext
  tfae_have 4 ↔ 3 := htfae.out 1 2
  tfae_have 3 ↔ 5 := htfae.out 2 3
  tfae_finish

/-- **S-step Pythagorean decomposition** in operator energy quadratic form. -/
theorem sStep_pythagorean [Fintype ιPair] [Fintype ιMat]
    (Dmat : ιPair → Matrix (Fin Nx) (Fin Nx) ℝ) (Mmat : ιPair → Matrix (Fin G) (Fin G) ℝ)
    (ρMat : ιMat → Matrix (Fin Nx) (Fin Nx) ℝ)
    (sigmaMat sigmaFMat : ιMat → Matrix (Fin G) (Fin G) ℝ)
    (hSymm : ∀ U V : Matrix (Fin Nx) (Fin G) ℝ,
      ⟪lossSysOp Dmat Mmat ρMat sigmaMat U, V⟫_ℝ = ⟪U, lossSysOp Dmat Mmat ρMat sigmaMat V⟫_ℝ)
    {Xnext Xcur : Matrix (Fin Nx) (Fin r) ℝ} {Wnext Wcur : Matrix (Fin G) (Fin r) ℝ}
    {Scur Snext : Matrix (Fin r) (Fin r) ℝ} {Φ_star : Matrix (Fin Nx) (Fin G) ℝ}
    (hSol : lossSysOp Dmat Mmat ρMat sigmaMat Φ_star = fissionSysOp ρMat sigmaFMat
      ((Xnext * Xnextᵀ) * lowRankEval Xcur Scur Wcur * (Wnext * Wnextᵀ)))
    (hS : IsSStepSol Dmat Mmat ρMat sigmaMat sigmaFMat Xnext Xcur Wnext Wcur Scur Snext)
    (Z : Matrix (Fin r) (Fin r) ℝ) :
    Matrix.opEnergyQuad (lossSysOp Dmat Mmat ρMat sigmaMat) (Φ_star - lowRankEval Xnext Z Wnext) =
      Matrix.opEnergyQuad (lossSysOp Dmat Mmat ρMat sigmaMat)
          (Φ_star - lowRankEval Xnext Snext Wnext) +
        Matrix.opEnergyQuad (lossSysOp Dmat Mmat ρMat sigmaMat)
          (lowRankEval Xnext (Snext - Z) Wnext) := by
  have horth := (isSStepSol_iff_residual_orthog Dmat Mmat ρMat sigmaMat sigmaFMat
    Xnext Xcur Wnext Wcur Scur Snext).mp hS
  have hpy := Matrix.twoSidedGalerkin_pythagorean hSymm hSol Xnext Wnext (X := 0) (α₀ := Snext)
    (by simpa only [zero_add, lowRankEval_apply] using horth) Z
  simpa only [zero_add, lowRankEval_apply] using hpy

/-- **Unique solvability of the S-step**: under strict Frobenius positivity of `lossSysOp` and
orthonormal columns of `Xnext`, `Wnext`, `IsSStepSol` has a unique solution `Snext`. -/
theorem existsUnique_sStepSol [Fintype ιPair] [Fintype ιMat]
    (Dmat : ιPair → Matrix (Fin Nx) (Fin Nx) ℝ) (Mmat : ιPair → Matrix (Fin G) (Fin G) ℝ)
    (ρMat : ιMat → Matrix (Fin Nx) (Fin Nx) ℝ)
    (sigmaMat sigmaFMat : ιMat → Matrix (Fin G) (Fin G) ℝ)
    (hPos : ∀ U : Matrix (Fin Nx) (Fin G) ℝ, U ≠ 0 → 0 < ⟪U, lossSysOp Dmat Mmat ρMat sigmaMat U⟫_ℝ)
    {Xnext : Matrix (Fin Nx) (Fin r) ℝ} (hXnext : Xnext.IsOrthonormalCols)
    (Xcur : Matrix (Fin Nx) (Fin r) ℝ)
    {Wnext : Matrix (Fin G) (Fin r) ℝ} (hWnext : Wnext.IsOrthonormalCols)
    (Wcur : Matrix (Fin G) (Fin r) ℝ) (Scur : Matrix (Fin r) (Fin r) ℝ) :
    ∃! Snext : Matrix (Fin r) (Fin r) ℝ,
      IsSStepSol Dmat Mmat ρMat sigmaMat sigmaFMat Xnext Xcur Wnext Wcur Scur Snext := by
  have hcond : ∀ Snext : Matrix (Fin r) (Fin r) ℝ,
      IsSStepSol Dmat Mmat ρMat sigmaMat sigmaFMat Xnext Xcur Wnext Wcur Scur Snext ↔
        Xnextᵀ * (fissionSysOp ρMat sigmaFMat
            ((Xnext * Xnextᵀ) * lowRankEval Xcur Scur Wcur * (Wnext * Wnextᵀ)) -
          lossSysOp Dmat Mmat ρMat sigmaMat (0 + Xnext * Snext * Wnextᵀ)) * Wnext = 0 := by
    intro Snext; rw [zero_add, ← lowRankEval_apply]
    exact isSStepSol_iff_residual_orthog Dmat Mmat ρMat sigmaMat sigmaFMat
      Xnext Xcur Wnext Wcur Scur Snext
  obtain ⟨S₀, hS₀, hS₀_uniq⟩ := Matrix.existsUnique_twoSidedGalerkin_coeff hPos
    (fissionSysOp ρMat sigmaFMat
      ((Xnext * Xnextᵀ) * lowRankEval Xcur Scur Wcur * (Wnext * Wnextᵀ)))
    0 hXnext.mulVec_injective hWnext.mulVec_injective
  exact ⟨S₀, (hcond S₀).mpr hS₀, fun Snext hS ↦ hS₀_uniq Snext ((hcond Snext).mp hS)⟩

/-- If the S-step right-hand side is nonzero, then any S-step solution `Snext` is nonzero. -/
theorem sStepSol_ne_zero_of_rhs_ne_zero [Fintype ιPair] [Fintype ιMat]
    (Dmat : ιPair → Matrix (Fin Nx) (Fin Nx) ℝ) (Mmat : ιPair → Matrix (Fin G) (Fin G) ℝ)
    (ρMat : ιMat → Matrix (Fin Nx) (Fin Nx) ℝ)
    (sigmaMat sigmaFMat : ιMat → Matrix (Fin G) (Fin G) ℝ)
    {Xnext Xcur : Matrix (Fin Nx) (Fin r) ℝ} {Wnext Wcur : Matrix (Fin G) (Fin r) ℝ}
    {Scur Snext : Matrix (Fin r) (Fin r) ℝ}
    (hS : IsSStepSol Dmat Mmat ρMat sigmaMat sigmaFMat Xnext Xcur Wnext Wcur Scur Snext)
    (hrhs : fissionSysOp (fun ℓ ↦ projOp Xnext (ρMat ℓ)) (fun ℓ ↦ projOp Wnext (sigmaFMat ℓ))
      (sProj Xnext Wnext Xcur Wcur Scur) ≠ 0) : Snext ≠ 0 := by
  intro h0; rw [isSStepSol_iff, h0, map_zero] at hS; exact hrhs hS.symm

/-- Orthonormal thin-QR factor `Q₁` extracted from `Matrix.exists_thin_qr_factorization`. -/
noncomputable def thinQRQ {m r : ℕ} (hr : r ≤ m) (A : Matrix (Fin m) (Fin r) ℝ) :
    Matrix (Fin m) (Fin r) ℝ := Classical.choose (Matrix.exists_thin_qr_factorization hr A)

/-- Upper-triangular thin-QR factor `R₁` extracted from `Matrix.exists_thin_qr_factorization`. -/
noncomputable def thinQRR {m r : ℕ} (hr : r ≤ m) (A : Matrix (Fin m) (Fin r) ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  Classical.choose (Classical.choose_spec (Matrix.exists_thin_qr_factorization hr A))

/-- Definitional expansion of `Papers.arxiv_2409_14938.thinQRQ`. -/
theorem thinQRQ_def {m r : ℕ} (hr : r ≤ m) (A : Matrix (Fin m) (Fin r) ℝ) :
    thinQRQ hr A = Classical.choose (Matrix.exists_thin_qr_factorization hr A) := rfl

/-- Definitional expansion of `Papers.arxiv_2409_14938.thinQRR`. -/
theorem thinQRR_def {m r : ℕ} (hr : r ≤ m) (A : Matrix (Fin m) (Fin r) ℝ) :
    thinQRR hr A =
      Classical.choose (Classical.choose_spec (Matrix.exists_thin_qr_factorization hr A)) := rfl

/-- Specification of the thin QR factors `thinQRQ hr A` and `thinQRR hr A`. -/
theorem thinQR_spec {m r : ℕ} (hr : r ≤ m) (A : Matrix (Fin m) (Fin r) ℝ) :
    (thinQRQ hr A).IsOrthonormalCols ∧ (thinQRR hr A).IsUpperTriangular ∧
      (∀ j : Fin r, 0 ≤ thinQRR hr A j j) ∧ A = thinQRQ hr A * thinQRR hr A ∧
      (A.rank = r → ∀ j : Fin r, 0 < thinQRR hr A j j) := by
  have hspec := Classical.choose_spec
    (Classical.choose_spec (Matrix.exists_thin_qr_factorization hr A))
  exact ⟨(isOrthonormalCols_iff_isUnitaryCols (thinQRQ hr A)).mpr hspec.1,
    hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2⟩

/-- Thin-QR extraction step producing orthonormal basis pair `(Xnext, Wnext)` from `(Knext, Lnext)`
when `r ≤ Nx` and `r ≤ G`. -/
noncomputable def dlrpStepQRFactor (hrNx : r ≤ Nx) (hrG : r ≤ G)
    (Knext : Matrix (Fin Nx) (Fin r) ℝ) (Lnext : Matrix (Fin G) (Fin r) ℝ) :
    Matrix (Fin Nx) (Fin r) ℝ × Matrix (Fin G) (Fin r) ℝ :=
  (thinQRQ hrNx Knext, thinQRQ hrG Lnext)

/-- Definitional expansion of `Papers.arxiv_2409_14938.dlrpStepQRFactor`. -/
theorem dlrpStepQRFactor_def (hrNx : r ≤ Nx) (hrG : r ≤ G)
    (Knext : Matrix (Fin Nx) (Fin r) ℝ) (Lnext : Matrix (Fin G) (Fin r) ℝ) :
    dlrpStepQRFactor hrNx hrG Knext Lnext = (thinQRQ hrNx Knext, thinQRQ hrG Lnext) := rfl
@[simp, grind =]
theorem dlrpStepQRFactor_fst (hrNx : r ≤ Nx) (hrG : r ≤ G)
    (Knext : Matrix (Fin Nx) (Fin r) ℝ) (Lnext : Matrix (Fin G) (Fin r) ℝ) :
    (dlrpStepQRFactor hrNx hrG Knext Lnext).1 = thinQRQ hrNx Knext := rfl
@[simp, grind =]
theorem dlrpStepQRFactor_snd (hrNx : r ≤ Nx) (hrG : r ≤ G)
    (Knext : Matrix (Fin Nx) (Fin r) ℝ) (Lnext : Matrix (Fin G) (Fin r) ℝ) :
    (dlrpStepQRFactor hrNx hrG Knext Lnext).2 = thinQRQ hrG Lnext := rfl

/-- Specification of `dlrpStepQRFactor`: both extracted bases have orthonormal columns and factor
`Knext` and `Lnext` via upper-triangular matrices with nonnegative diagonals. -/
theorem dlrpStepQRFactor_spec (hrNx : r ≤ Nx) (hrG : r ≤ G)
    (Knext : Matrix (Fin Nx) (Fin r) ℝ) (Lnext : Matrix (Fin G) (Fin r) ℝ) :
    let Xnext := (dlrpStepQRFactor hrNx hrG Knext Lnext).1
    let Wnext := (dlrpStepQRFactor hrNx hrG Knext Lnext).2
    Xnext.IsOrthonormalCols ∧ Wnext.IsOrthonormalCols ∧
      (∃ R : Matrix (Fin r) (Fin r) ℝ, R.IsUpperTriangular ∧
        (∀ j : Fin r, 0 ≤ R j j) ∧ Knext = Xnext * R) ∧
      (∃ Rtilde : Matrix (Fin r) (Fin r) ℝ, Rtilde.IsUpperTriangular ∧
        (∀ j : Fin r, 0 ≤ Rtilde j j) ∧ Lnext = Wnext * Rtilde) := by
  have hK := thinQR_spec hrNx Knext; have hL := thinQR_spec hrG Lnext
  exact ⟨hK.1, hL.1, ⟨thinQRR hrNx Knext, hK.2.1, hK.2.2.1, hK.2.2.2.1⟩,
    ⟨thinQRR hrG Lnext, hL.2.1, hL.2.2.1, hL.2.2.2.1⟩⟩

/-- **Full-rank exact recovery for the K-step**: when `r = G` and `W` has orthonormal columns,
`Knext * Wᵀ` solves the exact full-rank system. -/
theorem kStep_fullRank_recovery [Fintype ιPair] [Fintype ιMat] (hrG : r = G)
    (Dmat : ιPair → Matrix (Fin Nx) (Fin Nx) ℝ) (Mmat : ιPair → Matrix (Fin G) (Fin G) ℝ)
    (ρMat : ιMat → Matrix (Fin Nx) (Fin Nx) ℝ)
    (sigmaMat sigmaFMat : ιMat → Matrix (Fin G) (Fin G) ℝ)
    {W : Matrix (Fin G) (Fin r) ℝ} (hW : W.IsOrthonormalCols)
    {Kcur Knext : Matrix (Fin Nx) (Fin r) ℝ}
    (hK : IsKStepSol Dmat Mmat ρMat sigmaMat sigmaFMat W Kcur Knext) :
    lossSysOp Dmat Mmat ρMat sigmaMat (Knext * Wᵀ) = fissionSysOp ρMat sigmaFMat (Kcur * Wᵀ) := by
  subst hrG
  have hWWt : W * Wᵀ = 1 := mul_eq_one_comm.mp (Matrix.isOrthonormalCols_iff.mp hW)
  have hproj := (isKStepSol_iff_twoSidedProjOp Dmat Mmat ρMat sigmaMat sigmaFMat W Kcur Knext).mp hK
  simp only [Matrix.twoSidedProjOp_apply, Matrix.transpose_one, Matrix.one_mul] at hproj
  simpa only [Matrix.mul_assoc, hWWt, Matrix.mul_one] using congrArg (· * Wᵀ) hproj

/-- **Full-rank exact recovery for the L-step**: when `r = Nx` and `X` has orthonormal columns,
`X * Lnextᵀ` solves the exact full-rank system. -/
theorem lStep_fullRank_recovery [Fintype ιPair] [Fintype ιMat] (hrNx : r = Nx)
    (Dmat : ιPair → Matrix (Fin Nx) (Fin Nx) ℝ) (Mmat : ιPair → Matrix (Fin G) (Fin G) ℝ)
    (ρMat : ιMat → Matrix (Fin Nx) (Fin Nx) ℝ)
    (sigmaMat sigmaFMat : ιMat → Matrix (Fin G) (Fin G) ℝ)
    {X : Matrix (Fin Nx) (Fin r) ℝ} (hX : X.IsOrthonormalCols)
    {Lcur Lnext : Matrix (Fin G) (Fin r) ℝ}
    (hL : IsLStepSol Dmat Mmat ρMat sigmaMat sigmaFMat X Lcur Lnext) :
    lossSysOp Dmat Mmat ρMat sigmaMat (X * Lnextᵀ) = fissionSysOp ρMat sigmaFMat (X * Lcurᵀ) := by
  subst hrNx
  have hXXt : X * Xᵀ = 1 := mul_eq_one_comm.mp (Matrix.isOrthonormalCols_iff.mp hX)
  have hproj := (isLStepSol_iff_twoSidedProjOp Dmat Mmat ρMat sigmaMat sigmaFMat X Lcur Lnext).mp hL
  simp only [Matrix.twoSidedProjOp_apply, Matrix.transpose_one, Matrix.mul_one] at hproj
  simpa only [← Matrix.mul_assoc, hXXt, Matrix.one_mul] using congrArg (X * ·) hproj

/-- **Full-rank exact recovery for the S-step**: when `r = Nx` and `r = G` and `Xnext`, `Wnext`
have orthonormal columns, `lowRankEval Xnext Snext Wnext` solves the exact full-rank system. -/
theorem sStep_fullRank_recovery [Fintype ιPair] [Fintype ιMat] (hrNx : r = Nx) (hrG : r = G)
    (Dmat : ιPair → Matrix (Fin Nx) (Fin Nx) ℝ) (Mmat : ιPair → Matrix (Fin G) (Fin G) ℝ)
    (ρMat : ιMat → Matrix (Fin Nx) (Fin Nx) ℝ)
    (sigmaMat sigmaFMat : ιMat → Matrix (Fin G) (Fin G) ℝ)
    {Xnext : Matrix (Fin Nx) (Fin r) ℝ} (hXnext : Xnext.IsOrthonormalCols)
    {Xcur : Matrix (Fin Nx) (Fin r) ℝ}
    {Wnext : Matrix (Fin G) (Fin r) ℝ} (hWnext : Wnext.IsOrthonormalCols)
    {Wcur : Matrix (Fin G) (Fin r) ℝ} {Scur Snext : Matrix (Fin r) (Fin r) ℝ}
    (hS : IsSStepSol Dmat Mmat ρMat sigmaMat sigmaFMat Xnext Xcur Wnext Wcur Scur Snext) :
    lossSysOp Dmat Mmat ρMat sigmaMat (lowRankEval Xnext Snext Wnext) =
      fissionSysOp ρMat sigmaFMat (lowRankEval Xcur Scur Wcur) := by
  subst hrNx hrG
  have hXXt : Xnext * Xnextᵀ = 1 := mul_eq_one_comm.mp (Matrix.isOrthonormalCols_iff.mp hXnext)
  have hWWt : Wnext * Wnextᵀ = 1 := mul_eq_one_comm.mp (Matrix.isOrthonormalCols_iff.mp hWnext)
  have hproj := (isSStepSol_iff_twoSidedProjOp Dmat Mmat ρMat sigmaMat sigmaFMat
    Xnext Xcur Wnext Wcur Scur Snext).mp hS
  rw [Matrix.twoSidedProjOp_apply, hXXt, hWWt, Matrix.one_mul, Matrix.mul_one] at hproj
  have hmul := congrArg (fun M ↦ Xnext * M * Wnextᵀ) hproj
  simp only [Matrix.mul_assoc, hWWt, Matrix.mul_one] at hmul
  simp only [← Matrix.mul_assoc, hXXt, Matrix.one_mul] at hmul
  simpa only [lowRankEval_apply] using hmul

/-- **Combined full-rank exact recovery theorem** (`r = Nx = G`): when `r = Nx` and `r = G` and
`X, W, Xnext, Wnext` are orthonormal, the K-step, L-step, and S-step recover the exact full-rank
system solution. -/
theorem dlrpStep_fullRank_exact_recovery [Fintype ιPair] [Fintype ιMat]
    (hrNx : r = Nx) (hrG : r = G) (Dmat : ιPair → Matrix (Fin Nx) (Fin Nx) ℝ)
    (Mmat : ιPair → Matrix (Fin G) (Fin G) ℝ) (ρMat : ιMat → Matrix (Fin Nx) (Fin Nx) ℝ)
    (sigmaMat sigmaFMat : ιMat → Matrix (Fin G) (Fin G) ℝ)
    {X Xnext : Matrix (Fin Nx) (Fin r) ℝ}
    (hX : X.IsOrthonormalCols) (hXnext : Xnext.IsOrthonormalCols)
    {W Wnext : Matrix (Fin G) (Fin r) ℝ}
    (hW : W.IsOrthonormalCols) (hWnext : Wnext.IsOrthonormalCols)
    {Scur Snext : Matrix (Fin r) (Fin r) ℝ}
    {Knext : Matrix (Fin Nx) (Fin r) ℝ} {Lnext : Matrix (Fin G) (Fin r) ℝ}
    (hK : IsKStepSol Dmat Mmat ρMat sigmaMat sigmaFMat W (basisK X Scur) Knext)
    (hL : IsLStepSol Dmat Mmat ρMat sigmaMat sigmaFMat X (basisL W Scur) Lnext)
    (hS : IsSStepSol Dmat Mmat ρMat sigmaMat sigmaFMat Xnext X Wnext W Scur Snext) :
    lossSysOp Dmat Mmat ρMat sigmaMat (Knext * Wᵀ) =
        fissionSysOp ρMat sigmaFMat (lowRankEval X Scur W) ∧
      lossSysOp Dmat Mmat ρMat sigmaMat (X * Lnextᵀ) =
        fissionSysOp ρMat sigmaFMat (lowRankEval X Scur W) ∧
      lossSysOp Dmat Mmat ρMat sigmaMat (lowRankEval Xnext Snext Wnext) =
        fissionSysOp ρMat sigmaFMat (lowRankEval X Scur W) :=
  ⟨by simpa only [basisK_mul_transpose] using
      kStep_fullRank_recovery hrG Dmat Mmat ρMat sigmaMat sigmaFMat hW hK,
    by simpa only [mul_basisL_transpose] using
      lStep_fullRank_recovery hrNx Dmat Mmat ρMat sigmaMat sigmaFMat hX hL,
    sStep_fullRank_recovery hrNx hrG Dmat Mmat ρMat sigmaMat sigmaFMat hXnext hWnext hS⟩
end SStepAndQR

/-! ### 6. Remark 2 Kronecker dimension counts and Fin 2 × Fin 2 DLRP witness -/

section RemarkTwoAndWitness

/-- **Remark 2 weak dimension bounds** (`template.tex`, lines 477–480): whenever `r ≤ Nx` and
`r ≤ G`, the K-step, L-step, and S-step dimensions are at most `Nx * G`. -/
theorem dlrp_dim_le {Nx G r : ℕ} (hrNx : r ≤ Nx) (hrG : r ≤ G) :
    Nx * r ≤ Nx * G ∧ G * r ≤ Nx * G ∧ r * r ≤ Nx * G :=
  ⟨Nat.mul_le_mul_left Nx hrG, (Nat.mul_le_mul_left G hrNx).trans_eq (Nat.mul_comm G Nx),
    Nat.mul_le_mul hrNx hrG⟩

/-- **Remark 2 strict dimension bounds** (`template.tex`, lines 477–480): when `r < Nx` and
`r < G`, the K-step, L-step, and S-step dimensions are strictly less than `Nx * G`. -/
theorem dlrp_dim_lt {Nx G r : ℕ} (hrNx : r < Nx) (hrG : r < G) :
    Nx * r < Nx * G ∧ G * r < Nx * G ∧ r * r < Nx * G := by
  have hNx : 0 < Nx := Nat.lt_of_le_of_lt (Nat.zero_le r) hrNx
  have hG : 0 < G := Nat.lt_of_le_of_lt (Nat.zero_le r) hrG
  refine ⟨Nat.mul_lt_mul_of_pos_left hrG hNx, ?_, ?_⟩
  · simpa only [Nat.mul_comm G Nx] using Nat.mul_lt_mul_of_pos_left hrNx hG
  · exact (Nat.mul_le_mul_right r hrNx.le).trans_lt (Nat.mul_lt_mul_of_pos_left hrG hNx)

/-- **Remark 2 vector-space and Kronecker matrix dimension counts**: computes `Module.finrank ℝ` of
the K, L, S, and full-rank matrix spaces and the Kronecker matrix index cardinalities. -/
theorem dlrp_finrank_and_card_dims (Nx G r : ℕ) :
    Module.finrank ℝ (Matrix (Fin Nx) (Fin r) ℝ) = Nx * r ∧
      Module.finrank ℝ (Matrix (Fin G) (Fin r) ℝ) = G * r ∧
      Module.finrank ℝ (Matrix (Fin r) (Fin r) ℝ) = r * r ∧
      Module.finrank ℝ (Matrix (Fin Nx) (Fin G) ℝ) = Nx * G ∧
      Fintype.card (Fin r × Fin Nx) = Nx * r ∧ Fintype.card (Fin r × Fin G) = G * r ∧
      Fintype.card (Fin r × Fin r) = r * r ∧ Fintype.card (Fin G × Fin Nx) = Nx * G := by
  simp only [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one,
    Fintype.card_prod]
  exact ⟨trivial, trivial, trivial, trivial, Nat.mul_comm r Nx, Nat.mul_comm r G, trivial,
    Nat.mul_comm G Nx⟩

private lemma fin2_witness_spd :
    let Dmat : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ :=
      fun _ ↦ Matrix.of fun i j ↦ if i = j then (if i = 0 then (-1 : ℝ) else -2) else 0
    let Mmat : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ :=
      fun _ ↦ Matrix.of fun i j ↦ if i = j then (if i = 0 then (1 : ℝ) else 2) else 0
    let ρMat : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ :=
      fun _ ↦ Matrix.of fun i j ↦ if i = j then (2 : ℝ) else 1
    let sigmaMat : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ :=
      fun _ ↦ Matrix.of fun i j ↦ if i = 0 then (if j = 0 then (2 : ℝ) else 1)
        else (if j = 0 then 0 else 3)
    ∀ U : Matrix (Fin 2) (Fin 2) ℝ, U ≠ 0 → 0 < ⟪U, lossSysOp Dmat Mmat ρMat sigmaMat U⟫_ℝ := by
  intro Dmat Mmat ρMat sigmaMat U hUne
  have hinner : ⟪U, lossSysOp Dmat Mmat ρMat sigmaMat U⟫_ℝ =
      (U 0 0 ^ 2 + 2 * U 0 1 ^ 2 + 2 * U 1 0 ^ 2 + 4 * U 1 1 ^ 2) +
        ((U 0 0 ^ 2 + (U 0 0 + U 0 1 / 2) ^ 2 + 11 / 4 * U 0 1 ^ 2) +
         (U 1 0 ^ 2 + (U 1 0 + U 1 1 / 2) ^ 2 + 11 / 4 * U 1 1 ^ 2) +
         ((U 0 0 + U 1 0) ^ 2 + ((U 0 0 + U 1 0) + (U 0 1 + U 1 1) / 2) ^ 2 +
          11 / 4 * (U 0 1 + U 1 1) ^ 2)) := by
    rw [lossSysOp_apply, Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.multitermSylvesterMap_apply,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Fin.sum_univ_two,
      Matrix.mul_apply, Matrix.of_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero,
      Dmat, Mmat, ρMat, sigmaMat]
    ring
  have hne : U 0 0 ≠ 0 ∨ U 0 1 ≠ 0 ∨ U 1 0 ≠ 0 ∨ U 1 1 ≠ 0 := by
    by_contra hall; push Not at hall; rcases hall with ⟨h00, h01, h10, h11⟩
    exact hUne (Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> assumption)
  have hfirst : 0 < U 0 0 ^ 2 + 2 * U 0 1 ^ 2 + 2 * U 1 0 ^ 2 + 4 * U 1 1 ^ 2 := by
    rcases hne with c | c | c | c
    · have h00 : 0 < U 0 0 ^ 2 := sq_pos_iff.mpr c; positivity
    · have h01 : 0 < U 0 1 ^ 2 := sq_pos_iff.mpr c; positivity
    · have h10 : 0 < U 1 0 ^ 2 := sq_pos_iff.mpr c; positivity
    · have h11 : 0 < U 1 1 ^ 2 := sq_pos_iff.mpr c; positivity
  rw [hinner]
  exact add_pos_of_pos_of_nonneg hfirst (by positivity)

/-- **Concrete `Fin 2 × Fin 2` non-symmetric, non-commutative rank-1 DLRP step witness**:
exhibits explicit `2 × 2` operators with non-symmetric `\Sigma`, non-commuting `(D, \rho)` and
`(M, \Sigma)`, non-diagonal orthonormal bases `X₀, W₀`, Frobenius SPD `lossSysOp`, unique nonzero
solutions `K₁, L₁, S₁` to the K-step, L-step, and S-step, QR extraction `(X₁, W₁)`, and unit
Frobenius norm `‖lowRankEval X₁ (normalizeCore S₁) W₁‖ = 1`. -/
theorem exists_fin_two_nonSymm_dlrp_step_witness :
    let Dmat : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ :=
      fun _ ↦ Matrix.of fun i j ↦ if i = j then (if i = 0 then (-1 : ℝ) else -2) else 0
    let Mmat : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ :=
      fun _ ↦ Matrix.of fun i j ↦ if i = j then (if i = 0 then (1 : ℝ) else 2) else 0
    let ρMat : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ :=
      fun _ ↦ Matrix.of fun i j ↦ if i = j then (2 : ℝ) else 1
    let sigmaMat : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ :=
      fun _ ↦ Matrix.of fun i j ↦ if i = 0 then (if j = 0 then (2 : ℝ) else 1)
        else (if j = 0 then 0 else 3)
    let sigmaFMat : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ :=
      fun _ ↦ Matrix.of fun i j ↦ if i = 0 then (if j = 0 then (2 : ℝ) else 1)
        else (if j = 0 then 0 else 1)
    let X₀ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then (3 : ℝ) / 5 else 4 / 5
    let W₀ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then (4 : ℝ) / 5 else 3 / 5
    let S₀ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let K₁ : Matrix (Fin 2) (Fin 1) ℝ :=
      Matrix.of fun i _ ↦ if i = 0 then (69907 : ℝ) / 159595 else (64978 : ℝ) / 159595
    let L₁ : Matrix (Fin 2) (Fin 1) ℝ :=
      Matrix.of fun i _ ↦ if i = 0 then (592 : ℝ) / 945 else (27047 : ℝ) / 143640
    let X₁ := (dlrpStepQRFactor (by decide : 1 ≤ 2) (by decide : 1 ≤ 2) K₁ L₁).1
    let W₁ := (dlrpStepQRFactor (by decide : 1 ≤ 2) (by decide : 1 ≤ 2) K₁ L₁).2
    ¬ (sigmaMat 0).IsSymm ∧ Dmat 0 * ρMat 0 ≠ ρMat 0 * Dmat 0 ∧
      Mmat 0 * sigmaMat 0 ≠ sigmaMat 0 * Mmat 0 ∧
      X₀.IsOrthonormalCols ∧ W₀.IsOrthonormalCols ∧ ‖lowRankEval X₀ S₀ W₀‖ = 1 ∧
      (∀ U : Matrix (Fin 2) (Fin 2) ℝ, U ≠ 0 → 0 < ⟪U, lossSysOp Dmat Mmat ρMat sigmaMat U⟫_ℝ) ∧
      (∃! Knext, IsKStepSol Dmat Mmat ρMat sigmaMat sigmaFMat W₀ (basisK X₀ S₀) Knext) ∧
      IsKStepSol Dmat Mmat ρMat sigmaMat sigmaFMat W₀ (basisK X₀ S₀) K₁ ∧ K₁ ≠ 0 ∧
      (∃! Lnext, IsLStepSol Dmat Mmat ρMat sigmaMat sigmaFMat X₀ (basisL W₀ S₀) Lnext) ∧
      IsLStepSol Dmat Mmat ρMat sigmaMat sigmaFMat X₀ (basisL W₀ S₀) L₁ ∧ L₁ ≠ 0 ∧
      X₁.IsOrthonormalCols ∧ W₁.IsOrthonormalCols ∧
      (∃ S₁ : Matrix (Fin 1) (Fin 1) ℝ,
        (∃! Snext, IsSStepSol Dmat Mmat ρMat sigmaMat sigmaFMat X₁ X₀ W₁ W₀ S₀ Snext) ∧
        IsSStepSol Dmat Mmat ρMat sigmaMat sigmaFMat X₁ X₀ W₁ W₀ S₀ S₁ ∧
        S₁ ≠ 0 ∧ 0 < ‖S₁‖ ∧ ‖normalizeCore S₁‖ = 1 ∧
        ‖lowRankEval X₁ (normalizeCore S₁) W₁‖ = 1) := by
  intro Dmat Mmat ρMat sigmaMat sigmaFMat X₀ W₀ S₀ K₁ L₁ X₁ W₁
  have hnotSymm : ¬ (sigmaMat 0).IsSymm := fun hs ↦ by
    have h01 := congr_fun₂ hs.eq 0 1
    simp only [sigmaMat, Matrix.transpose_apply, Matrix.of_apply, Fin.isValue, one_ne_zero,
      ↓reduceIte, zero_ne_one] at h01
  have hcomm1 : Dmat 0 * ρMat 0 ≠ ρMat 0 * Dmat 0 := fun hc ↦ by
    have h01 := congr_fun₂ hc 0 1
    simp only [Dmat, ρMat, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two, Fin.isValue,
      ↓reduceIte, one_ne_zero, zero_ne_one, mul_zero, zero_add] at h01; norm_num at h01
  have hcomm2 : Mmat 0 * sigmaMat 0 ≠ sigmaMat 0 * Mmat 0 := fun hc ↦ by
    have h01 := congr_fun₂ hc 0 1
    simp only [Mmat, sigmaMat, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two, Fin.isValue,
      ↓reduceIte, one_ne_zero, zero_ne_one, mul_zero, zero_add] at h01; norm_num at h01
  have hX₀ : X₀.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]; ext i j; fin_cases i; fin_cases j
    simp only [X₀, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_two,
      Fin.isValue, ↓reduceIte, one_ne_zero, Matrix.one_apply_eq]; norm_num
  have hW₀ : W₀.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]; ext i j; fin_cases i; fin_cases j
    simp only [W₀, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_two,
      Fin.isValue, ↓reduceIte, one_ne_zero, Matrix.one_apply_eq]; norm_num
  have hnorm0 : ‖lowRankEval X₀ S₀ W₀‖ = 1 := by
    rw [frobeniusNorm_lowRankEval_eq hX₀ hW₀ S₀]
    have hsq : ‖S₀‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
      simp only [S₀, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        Matrix.one_apply_eq, mul_one]
    exact (sq_eq_sq₀ (norm_nonneg S₀) zero_le_one).mp (by simpa only [one_pow] using hsq)
  have hPos : ∀ U : Matrix (Fin 2) (Fin 2) ℝ, U ≠ 0 →
      0 < ⟪U, lossSysOp Dmat Mmat ρMat sigmaMat U⟫_ℝ := fin2_witness_spd
  have hM0 : projOp W₀ (Mmat 0) = Matrix.of fun _ _ ↦ (34 : ℝ) / 25 := by
    ext i j; fin_cases i; fin_cases j; simp only [projOp_apply, W₀, Mmat, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_two, Fin.isValue, ↓reduceIte,
      one_ne_zero, zero_ne_one]; norm_num
  have hS0 : projOp W₀ (sigmaMat 0) = Matrix.of fun _ _ ↦ (71 : ℝ) / 25 := by
    ext i j; fin_cases i; fin_cases j; simp only [projOp_apply, W₀, sigmaMat, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_two, Fin.isValue, ↓reduceIte,
      one_ne_zero]; norm_num
  have hSf0 : projOp W₀ (sigmaFMat 0) = Matrix.of fun _ _ ↦ (53 : ℝ) / 25 := by
    ext i j; fin_cases i; fin_cases j; simp only [projOp_apply, W₀, sigmaFMat, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_two, Fin.isValue, ↓reduceIte,
      one_ne_zero]; norm_num
  have hD0 : projOp X₀ (Dmat 0) = Matrix.of fun _ _ ↦ (-41 : ℝ) / 25 := by
    ext i j; fin_cases i; fin_cases j; simp only [projOp_apply, X₀, Dmat, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_two, Fin.isValue, ↓reduceIte,
      one_ne_zero, zero_ne_one]; norm_num
  have hR0 : projOp X₀ (ρMat 0) = Matrix.of fun _ _ ↦ (74 : ℝ) / 25 := by
    ext i j; fin_cases i; fin_cases j; simp only [projOp_apply, X₀, ρMat, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_two, Fin.isValue, ↓reduceIte,
      one_ne_zero, zero_ne_one]; norm_num
  have hK₁ : IsKStepSol Dmat Mmat ρMat sigmaMat sigmaFMat W₀ (basisK X₀ S₀) K₁ := by
    rw [isKStepSol_iff, lossSysOp_apply, fissionSysOp_apply, Matrix.multitermSylvesterMap_apply,
      Matrix.multitermSylvesterMap_apply, Matrix.multitermSylvesterMap_apply]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hM0, hS0, hSf0,
      basisK_apply, S₀, Matrix.mul_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp only [Matrix.add_apply, Matrix.neg_apply,
      Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Fin.isValue, ↓reduceIte, one_ne_zero, Dmat, ρMat, X₀, K₁] <;> norm_num
  have hK₁_ne : K₁ ≠ 0 := fun h ↦ by
    have h00 := congr_fun₂ h 0 0
    simp only [K₁, Matrix.of_apply, Fin.isValue, ↓reduceIte, Matrix.zero_apply] at h00
    norm_num at h00
  have hL₁ : IsLStepSol Dmat Mmat ρMat sigmaMat sigmaFMat X₀ (basisL W₀ S₀) L₁ := by
    rw [isLStepSol_iff, lossSysOp_apply, fissionSysOp_apply, Matrix.multitermSylvesterMap_apply,
      Matrix.multitermSylvesterMap_apply, Matrix.multitermSylvesterMap_apply]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hD0, hR0,
      basisL_apply, S₀, Matrix.transpose_one, Matrix.mul_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp only [Matrix.add_apply, Matrix.neg_apply,
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_two,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Fin.isValue, ↓reduceIte,
      one_ne_zero, Mmat, sigmaMat, sigmaFMat, W₀, L₁] <;> norm_num
  have hL₁_ne : L₁ ≠ 0 := fun h ↦ by
    have h00 := congr_fun₂ h 0 0
    simp only [L₁, Matrix.of_apply, Fin.isValue, ↓reduceIte, Matrix.zero_apply] at h00
    norm_num at h00
  obtain ⟨hX₁, hW₁, _⟩ := dlrpStepQRFactor_spec (by decide : 1 ≤ 2) (by decide : 1 ≤ 2) K₁ L₁
  obtain ⟨S₁, hS₁_sol, hS₁_uniq⟩ := existsUnique_sStepSol Dmat Mmat ρMat sigmaMat sigmaFMat hPos
    hX₁ X₀ hW₁ W₀ S₀
  have hX_ov : (overlapLeft X₁ X₀) 0 0 ≠ 0 := by
    have hK_ov : (K₁ᵀ * X₀) 0 0 ≠ 0 := by
      simp only [K₁, X₀, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero]; norm_num
    have hKeq : K₁ = X₁ * thinQRR (by decide : 1 ≤ 2) K₁ :=
      (thinQR_spec (by decide : 1 ≤ 2) K₁).2.2.2.1
    have hfact : K₁ᵀ * X₀ = (thinQRR (by decide : 1 ≤ 2) K₁)ᵀ * (X₁ᵀ * X₀) := by
      conv_lhs => rw [hKeq, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [hfact, Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Matrix.transpose_apply] at hK_ov
    exact right_ne_zero_of_mul hK_ov
  have hW_ov : (overlapRight W₁ W₀) 0 0 ≠ 0 := by
    have hL_ov : (L₁ᵀ * W₀) 0 0 ≠ 0 := by
      simp only [L₁, W₀, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero]; norm_num
    have hLeq : L₁ = W₁ * thinQRR (by decide : 1 ≤ 2) L₁ :=
      (thinQR_spec (by decide : 1 ≤ 2) L₁).2.2.2.1
    have hfact : L₁ᵀ * W₀ = (thinQRR (by decide : 1 ≤ 2) L₁)ᵀ * (W₁ᵀ * W₀) := by
      conv_lhs => rw [hLeq, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [hfact, Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Matrix.transpose_apply] at hL_ov
    exact right_ne_zero_of_mul hL_ov
  have hsProj_ne : sProj X₁ W₁ X₀ W₀ S₀ 0 0 ≠ 0 := by
    rw [sProj_def, Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    simp only [S₀, Matrix.one_apply_eq, mul_one, Matrix.transpose_apply]
    exact mul_ne_zero hX_ov hW_ov
  have hρ_proj_pos : 0 < projOp X₁ (ρMat 0) 0 0 := by
    have hunit : X₁ 0 0 ^ 2 + X₁ 1 0 ^ 2 = 1 := by
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
        Matrix.one_apply_eq, sq] using congr_fun₂ (Matrix.isOrthonormalCols_iff.mp hX₁) 0 0
    have hval : projOp X₁ (ρMat 0) 0 0 = X₁ 0 0 ^ 2 + X₁ 1 0 ^ 2 + (X₁ 0 0 + X₁ 1 0) ^ 2 := by
      simp only [projOp_apply, ρMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        Fin.sum_univ_two, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]; ring
    rw [hval, hunit]; positivity
  have hSf_proj_pos : 0 < projOp W₁ (sigmaFMat 0) 0 0 := by
    have hunit : W₁ 0 0 ^ 2 + W₁ 1 0 ^ 2 = 1 := by
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
        Matrix.one_apply_eq, sq] using congr_fun₂ (Matrix.isOrthonormalCols_iff.mp hW₁) 0 0
    have hval : projOp W₁ (sigmaFMat 0) 0 0 =
        W₁ 0 0 ^ 2 + (W₁ 0 0 + W₁ 1 0 / 2) ^ 2 + 3 / 4 * W₁ 1 0 ^ 2 := by
      simp only [projOp_apply, sigmaFMat, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.of_apply, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero]; ring
    rw [hval]
    have hne : W₁ 0 0 ≠ 0 ∨ W₁ 1 0 ≠ 0 := by
      by_contra hboth; push Not at hboth; simp only [hboth.1, hboth.2] at hunit; norm_num at hunit
    rcases hne with c | c
    · have : 0 < W₁ 0 0 ^ 2 := sq_pos_iff.mpr c; positivity
    · have : 0 < W₁ 1 0 ^ 2 := sq_pos_iff.mpr c; positivity
  have hrhs_ne : fissionSysOp (fun ℓ ↦ projOp X₁ (ρMat ℓ)) (fun ℓ ↦ projOp W₁ (sigmaFMat ℓ))
      (sProj X₁ W₁ X₀ W₀ S₀) ≠ 0 := fun h0 ↦ by
    have h00 := congr_fun₂ h0 0 0
    simp only [fissionSysOp_apply, Matrix.multitermSylvesterMap_apply, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, Matrix.mul_apply, Matrix.zero_apply] at h00
    exact mul_ne_zero (mul_ne_zero hρ_proj_pos.ne' hsProj_ne) hSf_proj_pos.ne' h00
  have hS₁_ne : S₁ ≠ 0 := sStepSol_ne_zero_of_rhs_ne_zero Dmat Mmat ρMat sigmaMat sigmaFMat
    hS₁_sol hrhs_ne
  refine ⟨hnotSymm, hcomm1, hcomm2, hX₀, hW₀, hnorm0, hPos,
    existsUnique_kStepSol Dmat Mmat ρMat sigmaMat sigmaFMat hPos hW₀ (basisK X₀ S₀), hK₁, hK₁_ne,
    existsUnique_lStepSol Dmat Mmat ρMat sigmaMat sigmaFMat hPos hX₀ (basisL W₀ S₀), hL₁, hL₁_ne,
    hX₁, hW₁, S₁, ⟨S₁, hS₁_sol, hS₁_uniq⟩, hS₁_sol, hS₁_ne, norm_pos_iff.mpr hS₁_ne,
    norm_normalizeCore_eq_one hS₁_ne, frobeniusNorm_lowRankEval_normalizeCore hX₁ hW₁ hS₁_ne⟩
end RemarkTwoAndWitness
end Papers.arxiv_2409_14938
