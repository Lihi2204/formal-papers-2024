module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Broms, Alex H. Barnett, Anna-Karin
   Tornberg, "A Method of Fundamental Solutions for Large-Scale 3D Elastance and Mobility
   Problems", arXiv:2409.04215, https://arxiv.org/abs/2409.04215. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.TruncatedSVD
public import Papers.arxiv_2409_04215.RigidBodyProjectors

import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# One-Body Preconditioning, Truncated SVD Reuse, and Fast Matvec Identities

This module formalizes, under standard Lean axioms, the one-body right-preconditioning
framework, strict relative-threshold truncated SVD pseudoinverses, spatial rescaling and
proper-rotation pseudoinverse reuse laws, tall-matrix rank deficiency obstructions, and fast
matrix-vector multiplication (`matvec`) equivalences for the Method of Fundamental Solutions (MFS)
Dirichlet, elastance, and mobility formulations of Broms, Barnett, and Tornberg
(`arXiv:2409.04215`).

## Main declarations

* `Papers.arxiv_2409_04215.topSingularVal`, `Papers.arxiv_2409_04215.strictTruncSvdPinv`,
  `Papers.arxiv_2409_04215.relTruncSvdPinv`: largest singular value / Euclidean spectral operator
  norm, strict-threshold truncated SVD pseudoinverse, and relative-threshold pseudoinverse with
  orthonormal SVD evaluation (`strictTruncSvdPinv_eq_of_svd`, `relTruncSvdPinv_mulVec_eq_of_svd`)
  and exact `Matrix.pinv` agreement in the untruncated boundary regime.
* `Papers.arxiv_2409_04215.relTruncSvdPinv_inv_smul`,
  `Papers.arxiv_2409_04215.relTruncSvdPinv_orthogonal_conj`,
  `Papers.arxiv_2409_04215.relTruncSvdPinv_rotated_mulVec_eq_of_svd`,
  `Papers.arxiv_2409_04215.recompletedMobilityBlock_rotated`,
  `Papers.arxiv_2409_04215.relTruncSvdPinv_recompletedMobilityBlock_rotated`: spatial rescaling
  homogeneity, two-sided orthogonal conjugation, `SO(3)` base-SVD pseudoinverse reuse, and
  rotated recompleted one-body block conjugation.
* `Papers.arxiv_2409_04215.rank_mul_le_card_mid`,
  `Papers.arxiv_2409_04215.not_isUnit_mul_of_card_lt`,
  `Papers.arxiv_2409_04215.det_mul_eq_zero_of_card_lt`: strict rank deficiency and singularity
  of rectangular products `S * P` whenever `Fintype.card J < Fintype.card I` (`N < M`).
* `Papers.arxiv_2409_04215.dirichletPrecondBlocks`,
  `Papers.arxiv_2409_04215.dirichletPrecondMatrix`,
  `Papers.arxiv_2409_04215.dirichletPrecondMatvec`,
  `Papers.arxiv_2409_04215.dirichletPrecondMatvec_eq_mulVec`,
  `Papers.arxiv_2409_04215.dirichletPrecond_sol_iff`: right-preconditioned square Dirichlet
  system, three-step `matvec` equivalence, and exact solution correspondence.
* `Papers.arxiv_2409_04215.recompletedDiagBlock`,
  `Papers.arxiv_2409_04215.recompletedPrecondBlocks`,
  `Papers.arxiv_2409_04215.recompletedPrecondMatrix`,
  `Papers.arxiv_2409_04215.recompletedPrecondMatvec`,
  `Papers.arxiv_2409_04215.recompletedPrecondMatvec_eq_mulVec`,
  `Papers.arxiv_2409_04215.recompletedPrecond_sol_iff`: unified recompleted elastance/mobility
  preconditioned square system, four-stage `matvec` equivalence, and solution correspondence.

## Source correspondence

* Section 2.3, eq. (29) (`\label{pseudo}`, `mfs_mobility.tex`, lines 633–647): `topSingularVal`,
  `strictTruncSvdPinv`, `relTruncSvdPinv`, `strictTruncSvdPinv_eq_of_svd`,
  `topSingularVal_eq_of_svd`, `relTruncSvdPinv_mulVec_eq_of_svd`.
* Section 2.3, lines 661–666 (`mfs_mobility.tex`): `rank_mul_le_card_mid`,
  `not_isUnit_mul_of_card_lt`, `det_mul_eq_zero_of_card_lt`,
  `not_isUnit_mul_of_fin_lt`, `not_isUnit_mul_of_fin_prod_three_lt`.
* Section 2.3, eqs. (30)–(31) and Algorithm 1 (`\label{reconbal}`, `mfs_mobility.tex`, lines
  655–780): `dirichletPrecondBlocks`,
  `dirichletPrecondMatrix`, `dirichletPrecondMatvec`, `dirichletPrecondMatvec_eq_mulVec`,
  `dirichletPrecond_sol_iff`.
* Section 2.3, Remark 4, eqs. (32)–(33) (`\label{congruent}`, `mfs_mobility.tex`,
  lines 797–807): `relTruncSvdPinv_inv_smul`, `topSingularVal_orthogonal_conj`,
  `strictTruncSvdPinv_orthogonal_conj`, `relTruncSvdPinv_orthogonal_conj`,
  `relTruncSvdPinv_rotated_mulVec_eq_of_svd`.
* Section 3.3, eqs. (54)–(55) (`\label{2esysprec}`, `mfs_mobility.tex`, lines 1110–1161) and
  Section 4.1.1 (`mfs_mobility.tex`, lines 1301–1312): `recompletedDiagBlock`,
  `recompletedMobilityBlock_rotated`, `relTruncSvdPinv_recompletedMobilityBlock_rotated`,
  `recompletedPrecondBlocks`, `recompletedPrecondMatrix`, `recompletedPrecondMatvec`,
  `recompletedPrecondMatvec_eq_mulVec`, `recompletedPrecond_sol_iff`.
* Section 4, line 1168 (`mfs_mobility.tex`): `strictTruncSvdPinv_eq_pinv_of_forall_lt`,
  `strictTruncSvdPinv_eq_pinv_of_nonpos`, `strictTruncSvdPinv_zero_tol`,
  `relTruncSvdPinv_eq_pinv_of_forall_lt`, `relTruncSvdPinv_eq_pinv_of_nonpos`,
  `relTruncSvdPinv_zero_eps`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2409_04215

/-! ### Top singular value and strict / relative truncated SVD pseudoinverses -/

/-- The largest singular value (Euclidean spectral operator norm) `σ₁(B) = ‖B‖₂` of a real
matrix `B : Matrix m n ℝ`. -/
def topSingularVal {m n : Type*} [Fintype m] [Fintype n] (B : Matrix m n ℝ) : ℝ :=
  ‖(((WithLp.linearEquiv 2 ℝ (m → ℝ)).symm.toLinearMap ∘ₗ B.mulVecLin ∘ₗ
    (WithLp.linearEquiv 2 ℝ (n → ℝ)).toLinearMap)).toContinuousLinearMap‖

/-- Unfolding formula for `topSingularVal` via `Matrix.toEuclideanLin`. -/
theorem topSingularVal_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (B : Matrix m n ℝ) :
    topSingularVal B = ‖(B.toEuclideanLin).toContinuousLinearMap‖ := rfl

/-- `topSingularVal B` agrees with Mathlib's scoped `ℓ²` operator norm `‖B‖`. -/
theorem topSingularVal_eq_l2_opNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (B : Matrix m n ℝ) :
    open scoped Matrix.Norms.L2Operator in topSingularVal B = ‖B‖ := by
  open scoped Matrix.Norms.L2Operator in
  rw [topSingularVal_def, Matrix.l2_opNorm_def]
  rfl

/-- `topSingularVal B` equals `(B.toEuclideanLin).singularValues 0`. -/
theorem topSingularVal_eq_singularValues_zero {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (B : Matrix m n ℝ) :
    topSingularVal B = (B.toEuclideanLin).singularValues 0 := by
  rw [topSingularVal_def, LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero]

/-- `topSingularVal B` is always nonnegative. -/
theorem topSingularVal_nonneg {m n : Type*} [Fintype m] [Fintype n] (B : Matrix m n ℝ) :
    0 ≤ topSingularVal B :=
  norm_nonneg _

/-- The top singular value of the zero matrix is `0`. -/
@[simp]
theorem topSingularVal_zero {m n : Type*} [Fintype m] [Fintype n] :
    topSingularVal (0 : Matrix m n ℝ) = 0 := by
  classical
  rw [topSingularVal_def, map_zero, map_zero, norm_zero]

/-- `topSingularVal B = 0` if and only if `B = 0`. -/
theorem topSingularVal_eq_zero_iff {m n : Type*} [Fintype m] [Fintype n] (B : Matrix m n ℝ) :
    topSingularVal B = 0 ↔ B = 0 := by
  classical
  open scoped Matrix.Norms.L2Operator in
  rw [topSingularVal_eq_l2_opNorm, norm_eq_zero]

/-- Scaling `B` by `c : ℝ` scales `topSingularVal B` by `|c|`. -/
theorem topSingularVal_smul {m n : Type*} [Fintype m] [Fintype n] (c : ℝ)
    (B : Matrix m n ℝ) :
    topSingularVal (c • B) = |c| * topSingularVal B := by
  classical
  open scoped Matrix.Norms.L2Operator in
  rw [topSingularVal_eq_l2_opNorm, topSingularVal_eq_l2_opNorm, norm_smul, Real.norm_eq_abs]

/-- Rescaling `B` by `κ⁻¹` for `0 < κ` multiplies `topSingularVal B` by `κ⁻¹`. -/
theorem topSingularVal_inv_smul {m n : Type*} [Fintype m] [Fintype n] {κ : ℝ} (hκ : 0 < κ)
    (B : Matrix m n ℝ) :
    topSingularVal (κ⁻¹ • B) = κ⁻¹ * topSingularVal B := by
  rw [topSingularVal_smul, abs_of_pos (inv_pos.mpr hκ)]

private lemma norm_toLp_of_isometry_mulVec {m : Type*} {r : ℕ} [Fintype m]
    {U : Matrix m (Fin r) ℝ} (hU : Uᵀ * U = 1) (y : Fin r → ℝ) :
    ‖WithLp.toLp 2 (U *ᵥ y)‖ = ‖WithLp.toLp 2 y‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp only [sq]
  change (U *ᵥ y) ⬝ᵥ (U *ᵥ y) = y ⬝ᵥ y
  calc
    (U *ᵥ y) ⬝ᵥ (U *ᵥ y) = (Uᵀ *ᵥ (U *ᵥ y)) ⬝ᵥ y := by
      have hT : ∀ z : m → ℝ, Uᵀ *ᵥ z = z ᵥ* U := fun z ↦ funext fun _ ↦ dotProduct_comm _ _
      rw [dotProduct_comm (U *ᵥ y), Matrix.dotProduct_mulVec, ← hT]
    _ = y ⬝ᵥ ((Uᵀ * U) *ᵥ y) := by
      rw [dotProduct_comm _ y, Matrix.mulVec_mulVec]
    _ = y ⬝ᵥ y := by rw [hU, Matrix.one_mulVec]

private lemma norm_transpose_mulVec_le {n : Type*} {r : ℕ} [Fintype n]
    {V : Matrix n (Fin r) ℝ} (hV : Vᵀ * V = 1) (x : n → ℝ) :
    ‖WithLp.toLp 2 (Vᵀ *ᵥ x)‖ ≤ ‖WithLp.toLp 2 x‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  let y : Fin r → ℝ := Vᵀ *ᵥ x
  let d : n → ℝ := x - V *ᵥ y
  have horth : (V *ᵥ y) ⬝ᵥ d = 0 := by
    have hT : ∀ z : n → ℝ, Vᵀ *ᵥ z = z ᵥ* V := fun z ↦ funext fun _ ↦ dotProduct_comm _ _
    calc
      (V *ᵥ y) ⬝ᵥ d = y ⬝ᵥ (Vᵀ *ᵥ d) := by
        rw [dotProduct_comm (V *ᵥ y) d, Matrix.dotProduct_mulVec, dotProduct_comm (d ᵥ* V) y, ← hT]
      _ = y ⬝ᵥ (Vᵀ *ᵥ x - (Vᵀ * V) *ᵥ y) := by
        rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec]
      _ = 0 := by rw [hV, Matrix.one_mulVec, sub_self, dotProduct_zero]
  have hpyth : x ⬝ᵥ x = (V *ᵥ y) ⬝ᵥ (V *ᵥ y) + d ⬝ᵥ d := by
    have hx : x = V *ᵥ y + d := (add_sub_cancel (V *ᵥ y) x).symm
    conv_lhs => rw [hx]
    rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm d (V *ᵥ y), horth]
    ring
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp only [sq]
  change y ⬝ᵥ y ≤ x ⬝ᵥ x
  rw [hpyth]
  have hVy : (V *ᵥ y) ⬝ᵥ (V *ᵥ y) = y ⬝ᵥ y := by
    have hnorm := norm_toLp_of_isometry_mulVec hV y
    have hsq := congr_arg (· ^ 2) hnorm
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq] at hsq
    simpa [dotProduct, sq] using hsq
  rw [hVy]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (d i))

/-- For any compact orthonormal SVD `B = U * diagonal σ * Vᵀ` with `0 < r` and nonincreasing
singular values `Antitone σ`, `topSingularVal B` equals the leading singular value `σ ⟨0, hr⟩`. -/
theorem topSingularVal_eq_of_svd {m n : Type*} {r : ℕ} [Fintype m] [Fintype n]
    {B : Matrix m n ℝ} {U : Matrix m (Fin r) ℝ} {V : Matrix n (Fin r) ℝ} {σ : Fin r → ℝ}
    (hr : 0 < r) (hB : B = U * Matrix.diagonal σ * Vᵀ) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hσ : ∀ j, 0 ≤ σ j) (hanti : Antitone σ) :
    topSingularVal B = σ ⟨0, hr⟩ := by
  classical
  rw [topSingularVal_def]
  let T := (B.toEuclideanLin).toContinuousLinearMap
  have hT_apply : ∀ x : EuclideanSpace ℝ n,
      T x = WithLp.toLp 2 (U *ᵥ (Matrix.diagonal σ *ᵥ (Vᵀ *ᵥ x.ofLp))) := by
    intro x
    apply WithLp.ofLp_injective 2
    change B *ᵥ x.ofLp = U *ᵥ (Matrix.diagonal σ *ᵥ (Vᵀ *ᵥ x.ofLp))
    rw [hB, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  refine le_antisymm ?_ ?_
  · have : NeZero r := ⟨hr.ne'⟩
    refine T.opNorm_le_bound (hσ ⟨0, hr⟩) fun x ↦ ?_
    rw [hT_apply x, norm_toLp_of_isometry_mulVec hU]
    have hdiag : ‖WithLp.toLp 2 (Matrix.diagonal σ *ᵥ (Vᵀ *ᵥ x.ofLp))‖ ≤
        σ ⟨0, hr⟩ * ‖WithLp.toLp 2 (Vᵀ *ᵥ x.ofLp)‖ := by
      refine (sq_le_sq₀ (norm_nonneg _)
        (mul_nonneg (hσ ⟨0, hr⟩) (norm_nonneg _))).mp ?_
      rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
        Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      simp only [Matrix.mulVec_diagonal]
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (hσ j) (hanti (Fin.zero_le j)) 2) (sq_nonneg _)
    exact hdiag.trans (mul_le_mul_of_nonneg_left
      (norm_transpose_mulVec_le hV x.ofLp) (hσ ⟨0, hr⟩))
  · let e₀ : Fin r → ℝ := Pi.single ⟨0, hr⟩ 1
    let x : EuclideanSpace ℝ n := WithLp.toLp 2 (V *ᵥ e₀)
    have hx_norm : ‖x‖ = 1 := by
      have h1 : ‖WithLp.toLp 2 (V *ᵥ e₀)‖ = ‖WithLp.toLp 2 e₀‖ :=
        norm_toLp_of_isometry_mulVec hV e₀
      have h2 : ‖WithLp.toLp 2 e₀‖ = 1 := by
        simp [e₀, PiLp.norm_single]
      exact h1.trans h2
    have hTx : T x = σ ⟨0, hr⟩ • WithLp.toLp 2 (U *ᵥ e₀) := by
      apply WithLp.ofLp_injective 2
      rw [hT_apply x]
      have hVV : Vᵀ *ᵥ (V *ᵥ e₀) = e₀ := by
        rw [Matrix.mulVec_mulVec, hV, Matrix.one_mulVec]
      have hde : Matrix.diagonal σ *ᵥ e₀ = σ ⟨0, hr⟩ • e₀ := by
        ext j
        simp only [e₀, Matrix.mulVec_diagonal, Pi.single_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hj : j = ⟨0, hr⟩ <;> simp [hj]
      change U *ᵥ (Matrix.diagonal σ *ᵥ (Vᵀ *ᵥ (V *ᵥ e₀))) = σ ⟨0, hr⟩ • (U *ᵥ e₀)
      rw [hVV, hde, Matrix.mulVec_smul]
    have hu_norm : ‖WithLp.toLp 2 (U *ᵥ e₀)‖ = 1 := by
      rw [norm_toLp_of_isometry_mulVec hU]
      simp [e₀, PiLp.norm_single]
    have hle := T.le_opNorm x
    rw [hx_norm, mul_one, hTx, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hσ ⟨0, hr⟩),
      hu_norm, mul_one] at hle
    exact hle

/-- Strict-threshold truncated SVD pseudoinverse `strictTruncSvdPinv B tol`, inverting exactly the
positive singular values `σ > tol` via the Hermitian functional calculus of `Bᵀ * B`. -/
def strictTruncSvdPinv {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (B : Matrix m n ℝ) (tol : ℝ) : Matrix n m ℝ :=
  cfc (fun s ↦ if 0 < s ∧ (max tol 0) ^ 2 < s then s⁻¹ else 0) (Bᵀ * B) * Bᵀ

/-- Unfolding formula for `strictTruncSvdPinv`. -/
theorem strictTruncSvdPinv_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (B : Matrix m n ℝ) (tol : ℝ) :
    strictTruncSvdPinv B tol =
      cfc (fun s ↦ if 0 < s ∧ (max tol 0) ^ 2 < s then s⁻¹ else 0) (Bᵀ * B) * Bᵀ := rfl

/-- The strict-threshold truncated SVD pseudoinverse of the zero matrix is `0`. -/
@[simp]
theorem strictTruncSvdPinv_zero {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (tol : ℝ) :
    strictTruncSvdPinv (0 : Matrix m n ℝ) tol = 0 := by
  simp [strictTruncSvdPinv]

private lemma strict_cond_sq_iff {tol σ : ℝ} (hσ : 0 ≤ σ) :
    (0 < σ ^ 2 ∧ (max tol 0) ^ 2 < σ ^ 2) ↔ (0 < σ ∧ tol < σ) := by
  constructor
  · rintro ⟨h1, h2⟩
    have hpos : 0 < σ := lt_of_le_of_ne hσ fun h0 ↦ by simp [← h0] at h1
    have hmax : max tol 0 < σ := (sq_lt_sq₀ (le_max_right tol 0) hσ).mp h2
    exact ⟨hpos, lt_of_le_of_lt (le_max_left tol 0) hmax⟩
  · rintro ⟨hpos, hlt⟩
    refine ⟨sq_pos_of_pos hpos, (sq_lt_sq₀ (le_max_right tol 0) hσ).mpr (max_lt hlt hpos)⟩

/-- Relative-threshold truncated SVD pseudoinverse `relTruncSvdPinv B ε`, retaining singular values
strictly exceeding `topSingularVal B * ε`. -/
def relTruncSvdPinv {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (B : Matrix m n ℝ) (ε : ℝ) : Matrix n m ℝ :=
  strictTruncSvdPinv B (topSingularVal B * ε)

/-- Unfolding formula for `relTruncSvdPinv`. -/
theorem relTruncSvdPinv_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (B : Matrix m n ℝ) (ε : ℝ) :
    relTruncSvdPinv B ε = strictTruncSvdPinv B (topSingularVal B * ε) := rfl

/-- The relative-threshold truncated SVD pseudoinverse of the zero matrix is `0`. -/
@[simp]
theorem relTruncSvdPinv_zero {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (ε : ℝ) :
    relTruncSvdPinv (0 : Matrix m n ℝ) ε = 0 := by
  simp [relTruncSvdPinv]

private lemma spectrum_above_finset_empty_iff {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (B : Matrix m n ℝ) (tol : ℝ) :
    let S := ((Bᵀ * B).finite_real_spectrum.toFinset).filter
      (fun μ ↦ 0 < μ ∧ (max tol 0) ^ 2 < μ)
    S = ∅ → strictTruncSvdPinv B tol = 0 := by
  intro S hS
  have hcfc : cfc (fun s ↦ if 0 < s ∧ (max tol 0) ^ 2 < s then s⁻¹ else 0) (Bᵀ * B) = 0 := by
    rw [← cfc_zero ℝ (Bᵀ * B)]
    refine cfc_congr fun μ hμ ↦ ?_
    have hnot : ¬ (0 < μ ∧ (max tol 0) ^ 2 < μ) := by
      intro hcond
      have hmem : μ ∈ S := Finset.mem_filter.mpr
        ⟨(Bᵀ * B).finite_real_spectrum.mem_toFinset.mpr hμ, hcond⟩
      simp [hS] at hmem
    simp [hnot]
  rw [strictTruncSvdPinv_def, hcfc, Matrix.zero_mul]

private lemma strictTruncSvdPinv_eq_truncSvdPinv_of_nonempty {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq n] (B : Matrix m n ℝ) (tol : ℝ)
    (hne : (((Bᵀ * B).finite_real_spectrum.toFinset).filter
      (fun μ ↦ 0 < μ ∧ (max tol 0) ^ 2 < μ)).Nonempty) :
    ∃ tol' : ℝ, max tol 0 < tol' ∧
      strictTruncSvdPinv B tol = B.truncSvdPinv tol' ∧
      ∀ s ∈ B.posSingularValueSet, (tol < s ↔ tol' ≤ s) := by
  let S := ((Bᵀ * B).finite_real_spectrum.toFinset).filter
    (fun μ ↦ 0 < μ ∧ (max tol 0) ^ 2 < μ)
  let m₀ := S.min' hne
  have hm₀ : m₀ ∈ S := S.min'_mem hne
  have hm₀_cond : 0 < m₀ ∧ (max tol 0) ^ 2 < m₀ := (Finset.mem_filter.mp hm₀).2
  let tol' := Real.sqrt m₀
  have htol'_pos : 0 < tol' := Real.sqrt_pos.mpr hm₀_cond.1
  have hmax_lt : max tol 0 < tol' := by
    rw [← sq_lt_sq₀ (le_max_right tol 0) htol'_pos.le, Real.sq_sqrt hm₀_cond.1.le]
    exact hm₀_cond.2
  have htol'_sq : (max tol' 0) ^ 2 = m₀ := by
    rw [max_eq_left htol'_pos.le, Real.sq_sqrt hm₀_cond.1.le]
  refine ⟨tol', hmax_lt, ?_, ?_⟩
  · have hconj : Bᴴ = Bᵀ := Matrix.conjTranspose_eq_transpose_of_trivial B
    rw [strictTruncSvdPinv_def, Matrix.truncSvdPinv_def, hconj]
    congr 1
    refine cfc_congr fun μ hμ ↦ ?_
    have hiff : (0 < μ ∧ (max tol 0) ^ 2 < μ) ↔ (0 < μ ∧ (max tol' 0) ^ 2 ≤ μ) := by
      constructor
      · intro hc
        refine ⟨hc.1, ?_⟩
        rw [htol'_sq]
        exact S.min'_le μ (Finset.mem_filter.mpr
          ⟨(Bᵀ * B).finite_real_spectrum.mem_toFinset.mpr hμ, hc⟩)
      · intro hc
        refine ⟨hc.1, ?_⟩
        rw [htol'_sq] at hc
        exact lt_of_lt_of_le hm₀_cond.2 hc.2
    simp only [hiff]
  · intro s hs
    have hs_pos : 0 < s := hs.1
    have hspec : s ^ 2 ∈ spectrum ℝ (Bᵀ * B) := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.mem_posSingularValueSet_iff_sq_mem_spectrum B hs_pos).mp hs
    constructor
    · intro hlt
      have hcond : 0 < s ^ 2 ∧ (max tol 0) ^ 2 < s ^ 2 := by
        rw [strict_cond_sq_iff hs_pos.le]
        exact ⟨hs_pos, hlt⟩
      have hm_le : m₀ ≤ s ^ 2 := S.min'_le (s ^ 2) (Finset.mem_filter.mpr
        ⟨(Bᵀ * B).finite_real_spectrum.mem_toFinset.mpr hspec, hcond⟩)
      exact (Real.sqrt_le_iff.mpr ⟨hs_pos.le, hm_le⟩)
    · intro hle
      exact lt_of_le_of_lt (le_max_left tol 0) (lt_of_lt_of_le hmax_lt hle)

/-- **Decomposition-independent SVD formula for `strictTruncSvdPinv`.** Given any compact
orthonormal SVD `B = U * Matrix.diagonal σ * Vᵀ` (`Uᵀ * U = 1`, `Vᵀ * V = 1`, `∀ j, 0 ≤ σ j`),
`strictTruncSvdPinv B tol` inverts precisely the singular values with `0 < σ j ∧ tol < σ j`. -/
theorem strictTruncSvdPinv_eq_of_svd {m n : Type*} {r : ℕ} [Fintype m] [Fintype n]
    [DecidableEq n] {B : Matrix m n ℝ} {U : Matrix m (Fin r) ℝ} {V : Matrix n (Fin r) ℝ}
    {σ : Fin r → ℝ} (hB : B = U * Matrix.diagonal σ * Vᵀ) (hU : Uᵀ * U = 1)
    (hV : Vᵀ * V = 1) (hσ : ∀ j, 0 ≤ σ j) (tol : ℝ) :
    strictTruncSvdPinv B tol =
      V * Matrix.diagonal (fun j ↦ if 0 < σ j ∧ tol < σ j then (σ j)⁻¹ else 0) * Uᵀ := by
  have hU' : Uᴴ * U = 1 := by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hU
  have hV' : Vᴴ * V = 1 := by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hV
  have hB' : B = U * Matrix.diagonal (fun k ↦ (σ k : ℝ)) * Vᴴ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hB
  have hpos := Matrix.posSingularValueSet_eq_of_svd hB' hU' hV' hσ
  let S := ((Bᵀ * B).finite_real_spectrum.toFinset).filter
    (fun μ ↦ 0 < μ ∧ (max tol 0) ^ 2 < μ)
  by_cases hne : S.Nonempty
  · obtain ⟨tol', _, hpinv, hiff⟩ :=
      strictTruncSvdPinv_eq_truncSvdPinv_of_nonempty B tol hne
    rw [hpinv, Matrix.truncSvdPinv_eq_of_svd hB' hU' hV' hσ tol']
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial]
    congr 1; congr 1; congr 1
    funext j
    by_cases hj : 0 < σ j
    · have hs : σ j ∈ B.posSingularValueSet := by rw [hpos]; exact ⟨hj, j, rfl⟩
      simp only [hj, true_and, hiff (σ j) hs]
      rfl
    · simp [hj]
  · have hS : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    rw [spectrum_above_finset_empty_iff B tol hS]
    have hzero : Matrix.diagonal
        (fun j ↦ if 0 < σ j ∧ tol < σ j then (σ j)⁻¹ else 0) = 0 := by
      rw [← Matrix.diagonal_zero]
      congr 1; funext j
      refine ite_eq_right_iff.mpr fun ⟨hj, hlt⟩ ↦ False.elim ?_
      have hs : σ j ∈ B.posSingularValueSet := by rw [hpos]; exact ⟨hj, j, rfl⟩
      have hspec : (σ j) ^ 2 ∈ spectrum ℝ (Bᵀ * B) := by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
          (Matrix.mem_posSingularValueSet_iff_sq_mem_spectrum B hj).mp hs
      have hcond : 0 < (σ j) ^ 2 ∧ (max tol 0) ^ 2 < (σ j) ^ 2 := by
        rw [strict_cond_sq_iff hj.le]; exact ⟨hj, hlt⟩
      have hmem : (σ j) ^ 2 ∈ S := Finset.mem_filter.mpr
        ⟨(Bᵀ * B).finite_real_spectrum.mem_toFinset.mpr hspec, hcond⟩
      simp [hS] at hmem
    rw [hzero, Matrix.mul_zero, Matrix.zero_mul]

/-- **Decomposition-independent SVD formula for `relTruncSvdPinv`.** Given any compact
orthonormal SVD `B = U * Matrix.diagonal σ * Vᵀ` with `0 < r`, `∀ j, 0 ≤ σ j`, `Antitone σ`,
and `0 ≤ ε`, `relTruncSvdPinv B ε` inverts precisely the singular values strictly exceeding
`σ ⟨0, hr⟩ * ε`. -/
theorem relTruncSvdPinv_eq_of_svd {m n : Type*} {r : ℕ} [Fintype m] [Fintype n] [DecidableEq n]
    {B : Matrix m n ℝ} {U : Matrix m (Fin r) ℝ} {V : Matrix n (Fin r) ℝ} {σ : Fin r → ℝ}
    (hr : 0 < r) (hB : B = U * Matrix.diagonal σ * Vᵀ) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hσ : ∀ j, 0 ≤ σ j) (hanti : Antitone σ) {ε : ℝ} (hε : 0 ≤ ε) :
    relTruncSvdPinv B ε =
      V * Matrix.diagonal (fun j ↦ if σ ⟨0, hr⟩ * ε < σ j then (σ j)⁻¹ else 0) * Uᵀ := by
  rw [relTruncSvdPinv_def, topSingularVal_eq_of_svd hr hB hU hV hσ hanti,
    strictTruncSvdPinv_eq_of_svd hB hU hV hσ (σ ⟨0, hr⟩ * ε)]
  congr 1; congr 1; congr 1
  funext j
  have hnonneg : 0 ≤ σ ⟨0, hr⟩ * ε := mul_nonneg (hσ ⟨0, hr⟩) hε
  have hcond : (0 < σ j ∧ σ ⟨0, hr⟩ * ε < σ j) ↔ σ ⟨0, hr⟩ * ε < σ j :=
    ⟨And.right, fun h ↦ ⟨lt_of_le_of_lt hnonneg h, h⟩⟩
  simp only [hcond]

/-- Two-step backward-stable SVD evaluation of `relTruncSvdPinv B ε *ᵥ η` for any compact
orthonormal SVD `B = U * Matrix.diagonal σ * Vᵀ` with `0 < r`, `Antitone σ`, and `0 ≤ ε`. -/
theorem relTruncSvdPinv_mulVec_eq_of_svd {m n : Type*} {r : ℕ} [Fintype m] [Fintype n]
    [DecidableEq n] {B : Matrix m n ℝ} {U : Matrix m (Fin r) ℝ} {V : Matrix n (Fin r) ℝ}
    {σ : Fin r → ℝ} (hr : 0 < r) (hB : B = U * Matrix.diagonal σ * Vᵀ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hσ : ∀ j, 0 ≤ σ j) (hanti : Antitone σ)
    {ε : ℝ} (hε : 0 ≤ ε) (η : m → ℝ) :
    relTruncSvdPinv B ε *ᵥ η =
      V *ᵥ (Matrix.diagonal (fun j ↦ if σ ⟨0, hr⟩ * ε < σ j then (σ j)⁻¹ else 0) *ᵥ
        (Uᵀ *ᵥ η)) := by
  rw [relTruncSvdPinv_eq_of_svd hr hB hU hV hσ hanti hε, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec]

/-- **Untruncated boundary regime for `strictTruncSvdPinv`.** If every `s ∈ B.posSingularValueSet`
satisfies `tol < s`, then `strictTruncSvdPinv B tol = B.pinv`. -/
theorem strictTruncSvdPinv_eq_pinv_of_forall_lt {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {B : Matrix m n ℝ} {tol : ℝ}
    (h : ∀ s ∈ B.posSingularValueSet, tol < s) :
    strictTruncSvdPinv B tol = B.pinv := by
  let S := ((Bᵀ * B).finite_real_spectrum.toFinset).filter
    (fun μ ↦ 0 < μ ∧ (max tol 0) ^ 2 < μ)
  by_cases hne : S.Nonempty
  · obtain ⟨tol', _, hpinv, hiff⟩ :=
      strictTruncSvdPinv_eq_truncSvdPinv_of_nonempty B tol hne
    rw [hpinv]
    exact Matrix.truncSvdPinv_eq_pinv_of_forall_ge fun s hs ↦ (hiff s hs).mp (h s hs)
  · have hS : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hpos_empty : B.posSingularValueSet = ∅ := by
      ext s
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hs
      have hspec : s ^ 2 ∈ spectrum ℝ (Bᵀ * B) := by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
          (Matrix.mem_posSingularValueSet_iff_sq_mem_spectrum B hs.1).mp hs
      have hcond : 0 < s ^ 2 ∧ (max tol 0) ^ 2 < s ^ 2 := by
        rw [strict_cond_sq_iff hs.1.le]; exact ⟨hs.1, h s hs⟩
      have hmem : s ^ 2 ∈ S := Finset.mem_filter.mpr
        ⟨(Bᵀ * B).finite_real_spectrum.mem_toFinset.mpr hspec, hcond⟩
      simp [hS] at hmem
    have hsv0 : (B.toEuclideanLin).singularValues = 0 := by
      ext i
      rw [Finsupp.zero_apply]
      by_contra hne0
      have hpos : 0 < (B.toEuclideanLin).singularValues i :=
        lt_of_le_of_ne ((B.toEuclideanLin).singularValues_nonneg i) (Ne.symm hne0)
      have hmem : (B.toEuclideanLin).singularValues i ∈ B.posSingularValueSet :=
        ⟨hpos, i, rfl⟩
      simp [hpos_empty] at hmem
    have hB0 : B = 0 := Matrix.toEuclideanLin.injective
      (((B.toEuclideanLin).singularValues_eq_zero_iff).mp hsv0 |>.trans (map_zero _).symm)
    subst hB0
    simp

/-- For every nonpositive tolerance `tol ≤ 0`, `strictTruncSvdPinv B tol = B.pinv`. -/
theorem strictTruncSvdPinv_eq_pinv_of_nonpos {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (B : Matrix m n ℝ) {tol : ℝ} (htol : tol ≤ 0) :
    strictTruncSvdPinv B tol = B.pinv :=
  strictTruncSvdPinv_eq_pinv_of_forall_lt fun _ hs ↦ lt_of_le_of_lt htol hs.1

/-- At zero tolerance `tol = 0`, `strictTruncSvdPinv B 0 = B.pinv`. -/
@[simp]
theorem strictTruncSvdPinv_zero_tol {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (B : Matrix m n ℝ) :
    strictTruncSvdPinv B 0 = B.pinv :=
  strictTruncSvdPinv_eq_pinv_of_nonpos B le_rfl

/-- Complete-truncation boundary regime for `strictTruncSvdPinv`: if every positive singular value
of `B` is at most `tol`, then `strictTruncSvdPinv B tol = 0`. -/
theorem strictTruncSvdPinv_eq_zero_of_forall_ge {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {B : Matrix m n ℝ} {tol : ℝ}
    (h : ∀ s ∈ B.posSingularValueSet, s ≤ tol) :
    strictTruncSvdPinv B tol = 0 := by
  let S := ((Bᵀ * B).finite_real_spectrum.toFinset).filter
    (fun μ ↦ 0 < μ ∧ (max tol 0) ^ 2 < μ)
  have hS : S = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro μ hμ
    have hmem := (Finset.mem_filter.mp hμ).1
    have hcond := (Finset.mem_filter.mp hμ).2
    have hspec : μ ∈ spectrum ℝ (Bᴴ * B) := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Bᵀ * B).finite_real_spectrum.mem_toFinset.mp hmem
    have hs : Real.sqrt μ ∈ B.posSingularValueSet :=
      (Matrix.mem_posSingularValueSet_iff_sq_mem_spectrum B (Real.sqrt_pos.mpr hcond.1)).mpr
        ((Real.sq_sqrt hcond.1.le).symm ▸ hspec)
    have hle := h _ hs
    have hlt : max tol 0 < Real.sqrt μ := by
      rw [← sq_lt_sq₀ (le_max_right tol 0) (Real.sqrt_nonneg μ), Real.sq_sqrt hcond.1.le]
      exact hcond.2
    linarith [le_max_left tol 0]
  exact spectrum_above_finset_empty_iff B tol hS

/-- **Untruncated boundary regime for `relTruncSvdPinv`.** If every `s ∈ B.posSingularValueSet`
satisfies `topSingularVal B * ε < s`, then `relTruncSvdPinv B ε = B.pinv`. -/
theorem relTruncSvdPinv_eq_pinv_of_forall_lt {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {B : Matrix m n ℝ} {ε : ℝ}
    (h : ∀ s ∈ B.posSingularValueSet, topSingularVal B * ε < s) :
    relTruncSvdPinv B ε = B.pinv :=
  strictTruncSvdPinv_eq_pinv_of_forall_lt h

/-- For every nonpositive relative threshold `ε ≤ 0` (including `ε = 0`),
`relTruncSvdPinv B ε = B.pinv`. -/
theorem relTruncSvdPinv_eq_pinv_of_nonpos {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (B : Matrix m n ℝ) {ε : ℝ} (hε : ε ≤ 0) :
    relTruncSvdPinv B ε = B.pinv :=
  strictTruncSvdPinv_eq_pinv_of_nonpos B
    (mul_nonpos_of_nonneg_of_nonpos (topSingularVal_nonneg B) hε)

/-- At zero relative threshold `ε = 0`, `relTruncSvdPinv B 0 = B.pinv`. -/
@[simp]
theorem relTruncSvdPinv_zero_eps {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (B : Matrix m n ℝ) :
    relTruncSvdPinv B 0 = B.pinv :=
  relTruncSvdPinv_eq_pinv_of_nonpos B le_rfl

/-! ### Spatial rescaling homogeneity and `SO(3)` pseudoinverse reuse -/

/-- Positive scalar homogeneity of `strictTruncSvdPinv`: for `0 < c`,
`strictTruncSvdPinv (c • B) (c * tol) = c⁻¹ • strictTruncSvdPinv B tol`. -/
theorem strictTruncSvdPinv_smul_pos {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {c : ℝ} (hc : 0 < c) (B : Matrix m n ℝ) (tol : ℝ) :
    strictTruncSvdPinv (c • B) (c * tol) = c⁻¹ • strictTruncSvdPinv B tol := by
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
  have hgram : (c • B)ᵀ * (c • B) = (c ^ 2) • (Bᵀ * B) := by
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq]
  have hHerm : (Bᵀ * B).IsHermitian := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_conjTranspose_mul_self B
  have hcont_comp : ContinuousOn
      (fun s ↦ if 0 < s ∧ (max (c * tol) 0) ^ 2 < s then s⁻¹ else 0)
      ((c ^ 2 * ·) '' spectrum ℝ (Bᵀ * B)) :=
    ((Bᵀ * B).finite_real_spectrum.image _).continuousOn _
  have hcont_base : ContinuousOn
      (fun s ↦ if 0 < s ∧ (max tol 0) ^ 2 < s then s⁻¹ else 0)
      (spectrum ℝ (Bᵀ * B)) :=
    (Bᵀ * B).finite_real_spectrum.continuousOn _
  have hcfc : cfc (fun s ↦ if 0 < s ∧ (max (c * tol) 0) ^ 2 < s then s⁻¹ else 0)
        ((c ^ 2) • (Bᵀ * B)) =
      (c ^ 2)⁻¹ • cfc (fun s ↦ if 0 < s ∧ (max tol 0) ^ 2 < s then s⁻¹ else 0) (Bᵀ * B) := by
    rw [← cfc_comp_const_mul (c ^ 2) _ (Bᵀ * B) hcont_comp hHerm.isSelfAdjoint,
      ← cfc_const_mul (c ^ 2)⁻¹ _ (Bᵀ * B) hcont_base]
    refine cfc_congr fun s _ ↦ ?_
    have hpos_iff : 0 < c ^ 2 * s ↔ 0 < s := mul_pos_iff_of_pos_left hc2
    have hmax_eq : max (c * tol) 0 = c * max tol 0 := by
      rw [mul_max_of_nonneg _ _ hc.le, mul_zero]
    have hlt_iff : (max (c * tol) 0) ^ 2 < c ^ 2 * s ↔ (max tol 0) ^ 2 < s := by
      rw [hmax_eq, mul_pow, mul_lt_mul_iff_right₀ hc2]
    have hiff : (0 < c ^ 2 * s ∧ (max (c * tol) 0) ^ 2 < c ^ 2 * s) ↔
        (0 < s ∧ (max tol 0) ^ 2 < s) :=
      ⟨fun h ↦ ⟨hpos_iff.mp h.1, hlt_iff.mp h.2⟩, fun h ↦ ⟨hpos_iff.mpr h.1, hlt_iff.mpr h.2⟩⟩
    simp only [hiff]
    split_ifs <;> simp [mul_comm]
  rw [strictTruncSvdPinv_def, hgram, hcfc, Matrix.transpose_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, ← strictTruncSvdPinv_def]
  congr 1
  field_simp [hc.ne']

/-- **Spatial rescaling homogeneity** for `topSingularVal` and `relTruncSvdPinv`: for `0 < κ`,
rescaling a block by `κ⁻¹` scales its top singular value by `κ⁻¹` and its relative truncated SVD
pseudoinverse by `κ`. -/
theorem relTruncSvdPinv_inv_smul {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {κ : ℝ} (hκ : 0 < κ) (B : Matrix m n ℝ) (ε : ℝ) :
    topSingularVal (κ⁻¹ • B) = κ⁻¹ * topSingularVal B ∧
      relTruncSvdPinv (κ⁻¹ • B) ε = κ • relTruncSvdPinv B ε := by
  refine ⟨topSingularVal_inv_smul hκ B, ?_⟩
  rw [relTruncSvdPinv_def, topSingularVal_inv_smul hκ B, mul_assoc,
    strictTruncSvdPinv_smul_pos (inv_pos.mpr hκ), inv_inv, relTruncSvdPinv_def]

/-- Standalone equation for `relTruncSvdPinv (κ⁻¹ • B) ε = κ • relTruncSvdPinv B ε` when
`0 < κ`. -/
theorem relTruncSvdPinv_inv_smul_eq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {κ : ℝ} (hκ : 0 < κ) (B : Matrix m n ℝ) (ε : ℝ) :
    relTruncSvdPinv (κ⁻¹ • B) ε = κ • relTruncSvdPinv B ε :=
  (relTruncSvdPinv_inv_smul hκ B ε).2

/-- Two-sided orthogonal multiplication preserves `topSingularVal`. -/
theorem topSingularVal_orthogonal_conj {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    {Q_M : Matrix m m ℝ} {Q_N : Matrix n n ℝ}
    (hQM : Q_M ∈ Matrix.orthogonalGroup m ℝ) (hQN : Q_N ∈ Matrix.orthogonalGroup n ℝ)
    (B : Matrix m n ℝ) :
    topSingularVal (Q_M * B * Q_Nᵀ) = topSingularVal B := by
  have hQNt : Q_Nᵀ ∈ Matrix.unitaryGroup n ℝ :=
    Matrix.transpose_mem_unitaryGroup_iff.mpr hQN
  have hQM' : Q_M ∈ Matrix.unitaryGroup m ℝ := hQM
  rw [topSingularVal_eq_singularValues_zero, topSingularVal_eq_singularValues_zero,
    Matrix.singularValues_toEuclideanLin_mul_unitary _ ⟨Q_Nᵀ, hQNt⟩,
    Matrix.singularValues_toEuclideanLin_unitary_mul _ ⟨Q_M, hQM'⟩]

/-- Two-sided orthogonal transformation law for `strictTruncSvdPinv`: for `Q_M ∈ O(m)` and
`Q_N ∈ O(n)`, `strictTruncSvdPinv (Q_M * B * Q_Nᵀ) tol = Q_N * strictTruncSvdPinv B tol * Q_Mᵀ`. -/
theorem strictTruncSvdPinv_orthogonal_conj {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    {Q_M : Matrix m m ℝ} {Q_N : Matrix n n ℝ}
    (hQM : Q_M ∈ Matrix.orthogonalGroup m ℝ) (hQN : Q_N ∈ Matrix.orthogonalGroup n ℝ)
    (B : Matrix m n ℝ) (tol : ℝ) :
    strictTruncSvdPinv (Q_M * B * Q_Nᵀ) tol = Q_N * strictTruncSvdPinv B tol * Q_Mᵀ := by
  have hMtM : Q_Mᵀ * Q_M = 1 := (Matrix.mem_orthogonalGroup_iff' m ℝ).mp hQM
  have hNNt : Q_N * Q_Nᵀ = 1 := (Matrix.mem_orthogonalGroup_iff n ℝ).mp hQN
  have hNtN : Q_Nᵀ * Q_N = 1 := (Matrix.mem_orthogonalGroup_iff' n ℝ).mp hQN
  have hgram : (Q_M * B * Q_Nᵀ)ᵀ * (Q_M * B * Q_Nᵀ) = Q_N * (Bᵀ * B) * Q_Nᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
    calc
      Q_N * (Bᵀ * Q_Mᵀ) * (Q_M * B * Q_Nᵀ)
          = Q_N * Bᵀ * (Q_Mᵀ * Q_M) * B * Q_Nᵀ := by simp only [Matrix.mul_assoc]
      _ = Q_N * (Bᵀ * B) * Q_Nᵀ := by rw [hMtM, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hH_B : (Bᵀ * B).IsHermitian := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_conjTranspose_mul_self B
  have hH_conj : (Q_N * (Bᵀ * B) * Q_Nᵀ).IsHermitian := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_mul_mul_conjTranspose Q_N hH_B
  have hinter : (Q_N * (Bᵀ * B) * Q_Nᵀ) * Q_N = Q_N * (Bᵀ * B) := by
    calc
      Q_N * (Bᵀ * B) * Q_Nᵀ * Q_N = Q_N * (Bᵀ * B) * (Q_Nᵀ * Q_N) := by
        simp only [Matrix.mul_assoc]
      _ = Q_N * (Bᵀ * B) := by rw [hNtN, Matrix.mul_one]
  let f : ℝ → ℝ := fun s ↦ if 0 < s ∧ (max tol 0) ^ 2 < s then s⁻¹ else 0
  have hcfc : cfc f (Q_N * (Bᵀ * B) * Q_Nᵀ) = Q_N * cfc f (Bᵀ * B) * Q_Nᵀ := by
    calc
      cfc f (Q_N * (Bᵀ * B) * Q_Nᵀ)
          = cfc f (Q_N * (Bᵀ * B) * Q_Nᵀ) * (Q_N * Q_Nᵀ) := by rw [hNNt, Matrix.mul_one]
      _ = (cfc f (Q_N * (Bᵀ * B) * Q_Nᵀ) * Q_N) * Q_Nᵀ := by rw [← Matrix.mul_assoc]
      _ = Q_N * cfc f (Bᵀ * B) * Q_Nᵀ := by
          rw [Matrix.IsHermitian.cfc_mul_eq_mul_cfc hH_conj hH_B hinter f]
  rw [strictTruncSvdPinv_def, hgram]
  change cfc f (Q_N * (Bᵀ * B) * Q_Nᵀ) * (Q_M * B * Q_Nᵀ)ᵀ =
    Q_N * (cfc f (Bᵀ * B) * Bᵀ) * Q_Mᵀ
  rw [hcfc, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
  calc
    (Q_N * cfc f (Bᵀ * B) * Q_Nᵀ) * (Q_N * (Bᵀ * Q_Mᵀ))
        = Q_N * cfc f (Bᵀ * B) * (Q_Nᵀ * Q_N) * Bᵀ * Q_Mᵀ := by simp only [Matrix.mul_assoc]
    _ = Q_N * (cfc f (Bᵀ * B) * Bᵀ) * Q_Mᵀ := by
        rw [hNtN, Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-- Two-sided orthogonal transformation law for `relTruncSvdPinv`: for `Q_M ∈ O(m)` and
`Q_N ∈ O(n)`, `relTruncSvdPinv (Q_M * B * Q_Nᵀ) ε = Q_N * relTruncSvdPinv B ε * Q_Mᵀ`. -/
theorem relTruncSvdPinv_orthogonal_conj {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    {Q_M : Matrix m m ℝ} {Q_N : Matrix n n ℝ}
    (hQM : Q_M ∈ Matrix.orthogonalGroup m ℝ) (hQN : Q_N ∈ Matrix.orthogonalGroup n ℝ)
    (B : Matrix m n ℝ) (ε : ℝ) :
    relTruncSvdPinv (Q_M * B * Q_Nᵀ) ε = Q_N * relTruncSvdPinv B ε * Q_Mᵀ := by
  rw [relTruncSvdPinv_def, topSingularVal_orthogonal_conj hQM hQN B,
    strictTruncSvdPinv_orthogonal_conj hQM hQN B _, relTruncSvdPinv_def]

/-- Rotated base-SVD pseudoinverse evaluation: for `R ∈ SO(3)`, base SVD
`B = U₀ * Matrix.diagonal σ₀ * V₀ᵀ` (`0 < r`, `Antitone σ₀`, `0 ≤ ε`), and rotated block
`blockRotMatrix M R * B * (blockRotMatrix N R)ᵀ`, applying `relTruncSvdPinv` to `γ` evaluates by
rotating `γ` back, applying the base SVD pseudoinverse, and rotating forward. -/
theorem relTruncSvdPinv_rotated_mulVec_eq_of_svd {M N r : ℕ}
    {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    {B : Matrix (Fin M × Fin 3) (Fin N × Fin 3) ℝ}
    {U₀ : Matrix (Fin M × Fin 3) (Fin r) ℝ} {V₀ : Matrix (Fin N × Fin 3) (Fin r) ℝ}
    {σ₀ : Fin r → ℝ} (hr : 0 < r) (hB : B = U₀ * Matrix.diagonal σ₀ * V₀ᵀ)
    (hU₀ : U₀ᵀ * U₀ = 1) (hV₀ : V₀ᵀ * V₀ = 1) (hσ₀ : ∀ j, 0 ≤ σ₀ j)
    (hanti : Antitone σ₀) {ε : ℝ} (hε : 0 ≤ ε) (γ : Fin M × Fin 3 → ℝ) :
    relTruncSvdPinv (blockRotMatrix M R * B * (blockRotMatrix N R)ᵀ) ε *ᵥ γ =
      blockRotMatrix N R *ᵥ (V₀ *ᵥ
        (Matrix.diagonal (fun j ↦ if σ₀ ⟨0, hr⟩ * ε < σ₀ j then (σ₀ j)⁻¹ else 0) *ᵥ
          (U₀ᵀ *ᵥ ((blockRotMatrix M R)ᵀ *ᵥ γ)))) := by
  have hRO : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
    (Matrix.mem_specialOrthogonalGroup_iff.mp hR).1
  have hQM : blockRotMatrix M R ∈ Matrix.orthogonalGroup (Fin M × Fin 3) ℝ :=
    blockRotMatrix_mem_orthogonalGroup hRO
  have hQN : blockRotMatrix N R ∈ Matrix.orthogonalGroup (Fin N × Fin 3) ℝ :=
    blockRotMatrix_mem_orthogonalGroup hRO
  rw [relTruncSvdPinv_orthogonal_conj hQM hQN B ε]
  conv_lhs =>
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      relTruncSvdPinv_mulVec_eq_of_svd hr hB hU₀ hV₀ hσ₀ hanti hε]

/-- Under a proper rotation `R ∈ SO(3)` and translation `c`, if the Stokes self-interaction block
satisfies `S_kk = blockRotMatrix M R * S_00 * (blockRotMatrix N R)ᵀ`, then the recompleted
mobility diagonal block `S_kk * (1 - mobilityProj Y c) + mobilityRect X Y c` conjugates by
`blockRotMatrix M R` and `(blockRotMatrix N R)ᵀ`. -/
theorem recompletedMobilityBlock_rotated {M N : ℕ}
    {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (S_00 S_kk : Matrix (Fin M × Fin 3) (Fin N × Fin 3) ℝ)
    (hS : S_kk = blockRotMatrix M R * S_00 * (blockRotMatrix N R)ᵀ)
    (X0 X : Fin M → EuclideanSpace ℝ (Fin 3))
    (Y0 Y : Fin N → EuclideanSpace ℝ (Fin 3)) (c : EuclideanSpace ℝ (Fin 3))
    (hX : ∀ i : Fin M, X i = c + WithLp.toLp 2 (R *ᵥ (X0 i).ofLp))
    (hY : ∀ j : Fin N, Y j = c + WithLp.toLp 2 (R *ᵥ (Y0 j).ofLp)) :
    S_kk * (1 - mobilityProj Y c) + mobilityRect X Y c =
      blockRotMatrix M R * (S_00 * (1 - mobilityProj Y0 0) + mobilityRect X0 Y0 0) *
        (blockRotMatrix N R)ᵀ := by
  have hRO : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
    (Matrix.mem_specialOrthogonalGroup_iff.mp hR).1
  have hNNt : blockRotMatrix N R * (blockRotMatrix N R)ᵀ = 1 :=
    blockRotMatrix_mul_transpose hRO
  have hNtN : (blockRotMatrix N R)ᵀ * blockRotMatrix N R = 1 :=
    transpose_mul_blockRotMatrix hRO
  have hproj : 1 - mobilityProj Y c =
      blockRotMatrix N R * (1 - mobilityProj Y0 0) * (blockRotMatrix N R)ᵀ := by
    rw [mobilityProj_rotated hR Y0 Y c hY, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hNNt]
  rw [hS, hproj, mobilityRect_rotated hR X0 X Y0 Y c hX hY]
  calc
    blockRotMatrix M R * S_00 * (blockRotMatrix N R)ᵀ *
          (blockRotMatrix N R * (1 - mobilityProj Y0 0) * (blockRotMatrix N R)ᵀ) +
        blockRotMatrix M R * mobilityRect X0 Y0 0 * (blockRotMatrix N R)ᵀ
        = blockRotMatrix M R * (S_00 * ((blockRotMatrix N R)ᵀ * blockRotMatrix N R) *
            (1 - mobilityProj Y0 0)) * (blockRotMatrix N R)ᵀ +
          blockRotMatrix M R * mobilityRect X0 Y0 0 * (blockRotMatrix N R)ᵀ := by
          simp only [Matrix.mul_assoc]
    _ = blockRotMatrix M R * (S_00 * (1 - mobilityProj Y0 0)) * (blockRotMatrix N R)ᵀ +
          blockRotMatrix M R * mobilityRect X0 Y0 0 * (blockRotMatrix N R)ᵀ := by
          rw [hNtN, Matrix.mul_one]
    _ = blockRotMatrix M R * (S_00 * (1 - mobilityProj Y0 0) + mobilityRect X0 Y0 0) *
          (blockRotMatrix N R)ᵀ := by
          rw [Matrix.mul_add, Matrix.add_mul]

/-- Rotated pseudoinverse reuse for recompleted one-body mobility blocks: under the hypotheses of
`recompletedMobilityBlock_rotated`, `relTruncSvdPinv` of `S_L^(k)` transforms from the reference
orientation `S_L0 := S_00 * (1 - mobilityProj Y0 0) + mobilityRect X0 Y0 0` via
`blockRotMatrix N R * relTruncSvdPinv S_L0 ε * (blockRotMatrix M R)ᵀ`. -/
theorem relTruncSvdPinv_recompletedMobilityBlock_rotated {M N : ℕ}
    {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (S_00 S_kk : Matrix (Fin M × Fin 3) (Fin N × Fin 3) ℝ)
    (hS : S_kk = blockRotMatrix M R * S_00 * (blockRotMatrix N R)ᵀ)
    (X0 X : Fin M → EuclideanSpace ℝ (Fin 3))
    (Y0 Y : Fin N → EuclideanSpace ℝ (Fin 3)) (c : EuclideanSpace ℝ (Fin 3))
    (hX : ∀ i : Fin M, X i = c + WithLp.toLp 2 (R *ᵥ (X0 i).ofLp))
    (hY : ∀ j : Fin N, Y j = c + WithLp.toLp 2 (R *ᵥ (Y0 j).ofLp))
    (ε : ℝ) :
    relTruncSvdPinv (S_kk * (1 - mobilityProj Y c) + mobilityRect X Y c) ε =
      blockRotMatrix N R *
        relTruncSvdPinv (S_00 * (1 - mobilityProj Y0 0) + mobilityRect X0 Y0 0) ε *
        (blockRotMatrix M R)ᵀ := by
  have hRO : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
    (Matrix.mem_specialOrthogonalGroup_iff.mp hR).1
  rw [recompletedMobilityBlock_rotated hR S_00 S_kk hS X0 X Y0 Y c hX hY,
    relTruncSvdPinv_orthogonal_conj (blockRotMatrix_mem_orthogonalGroup hRO)
      (blockRotMatrix_mem_orthogonalGroup hRO)]

/-! ### Strict rank deficiency of tall rectangular `S * S^+` -/

/-- The matrix rank of any rectangular product `S * P` with `S : Matrix I J ℝ` and
`P : Matrix J K ℝ` is bounded above by the inner dimension `Fintype.card J`. -/
theorem rank_mul_le_card_mid {I J K : Type*} [Fintype J] [Fintype K]
    (S : Matrix I J ℝ) (P : Matrix J K ℝ) :
    (S * P).rank ≤ Fintype.card J :=
  (Matrix.rank_mul_le_left S P).trans S.rank_le_card_width

/-- Whenever `Fintype.card J < Fintype.card I`, no product `S * P : Matrix I I ℝ` factoring
through `J` can be invertible (`¬ IsUnit (S * P)`). -/
theorem not_isUnit_mul_of_card_lt {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (h : Fintype.card J < Fintype.card I) (S : Matrix I J ℝ) (P : Matrix J I ℝ) :
    ¬ IsUnit (S * P) := by
  intro hu
  have hr_eq : (S * P).rank = Fintype.card I := Matrix.rank_of_isUnit (S * P) hu
  have hr_le : (S * P).rank ≤ Fintype.card J := rank_mul_le_card_mid S P
  omega

/-- Whenever `Fintype.card J < Fintype.card I`, every product `S * P : Matrix I I ℝ` factoring
through `J` has determinant zero. -/
theorem det_mul_eq_zero_of_card_lt {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (h : Fintype.card J < Fintype.card I) (S : Matrix I J ℝ) (P : Matrix J I ℝ) :
    (S * P).det = 0 := by
  by_contra hdet
  exact not_isUnit_mul_of_card_lt h S P ((Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hdet))

/-- When `Fintype.card J < Fintype.card I`, `S * relTruncSvdPinv S ε` is not invertible. -/
theorem not_isUnit_mul_relTruncSvdPinv_of_card_lt {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (h : Fintype.card J < Fintype.card I)
    (S : Matrix I J ℝ) (ε : ℝ) :
    ¬ IsUnit (S * relTruncSvdPinv S ε) :=
  not_isUnit_mul_of_card_lt h S (relTruncSvdPinv S ε)

/-- When `Fintype.card J < Fintype.card I`, `(S * relTruncSvdPinv S ε).det = 0`. -/
theorem det_mul_relTruncSvdPinv_eq_zero_of_card_lt {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (h : Fintype.card J < Fintype.card I)
    (S : Matrix I J ℝ) (ε : ℝ) :
    (S * relTruncSvdPinv S ε).det = 0 :=
  det_mul_eq_zero_of_card_lt h S (relTruncSvdPinv S ε)

/-- When `Fintype.card J < Fintype.card I`, `S * S.pinv` is not invertible. -/
theorem not_isUnit_mul_pinv_of_card_lt {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] (h : Fintype.card J < Fintype.card I) (S : Matrix I J ℝ) :
    ¬ IsUnit (S * S.pinv) :=
  not_isUnit_mul_of_card_lt h S S.pinv

/-- When `Fintype.card J < Fintype.card I`, `(S * S.pinv).det = 0`. -/
theorem det_mul_pinv_eq_zero_of_card_lt {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] (h : Fintype.card J < Fintype.card I) (S : Matrix I J ℝ) :
    (S * S.pinv).det = 0 :=
  det_mul_eq_zero_of_card_lt h S S.pinv

/-- Tall scalar MFS specialization: when `N < M`, `S * P : Matrix (Fin M) (Fin M) ℝ` is
never invertible (and in particular `S * relTruncSvdPinv S ε` and `S * S.pinv` are singular). -/
theorem not_isUnit_mul_of_fin_lt {M N : ℕ} (hNM : N < M)
    (S : Matrix (Fin M) (Fin N) ℝ) (P : Matrix (Fin N) (Fin M) ℝ) :
    ¬ IsUnit (S * P) :=
  not_isUnit_mul_of_card_lt (by simpa using hNM) S P

/-- Tall scalar MFS determinant specialization: when `N < M`, `(S * P).det = 0`. -/
theorem det_mul_of_fin_lt {M N : ℕ} (hNM : N < M)
    (S : Matrix (Fin M) (Fin N) ℝ) (P : Matrix (Fin N) (Fin M) ℝ) :
    (S * P).det = 0 :=
  det_mul_eq_zero_of_card_lt (by simpa using hNM) S P

/-- Tall 3D vector MFS specialization: when `N < M` (hence `3 * N < 3 * M`),
`S * P : Matrix (Fin M × Fin 3) (Fin M × Fin 3) ℝ` is never invertible. -/
theorem not_isUnit_mul_of_fin_prod_three_lt {M N : ℕ} (hNM : N < M)
    (S : Matrix (Fin M × Fin 3) (Fin N × Fin 3) ℝ)
    (P : Matrix (Fin N × Fin 3) (Fin M × Fin 3) ℝ) :
    ¬ IsUnit (S * P) :=
  not_isUnit_mul_of_card_lt (by simp [Fintype.card_prod]; omega) S P

/-- Tall 3D vector MFS determinant specialization: when `N < M`, `(S * P).det = 0`. -/
theorem det_mul_of_fin_prod_three_lt {M N : ℕ} (hNM : N < M)
    (S : Matrix (Fin M × Fin 3) (Fin N × Fin 3) ℝ)
    (P : Matrix (Fin N × Fin 3) (Fin M × Fin 3) ℝ) :
    (S * P).det = 0 :=
  det_mul_eq_zero_of_card_lt (by simp [Fintype.card_prod]; omega) S P

/-! ### Right-preconditioned Dirichlet system and fast `matvec` equivalence -/

/-- Block entries of the one-body right-preconditioned Dirichlet square system: diagonal blocks
`k = k'` equal `1`, while off-diagonal blocks `k ≠ k'` equal `S k k' * Pinv k'`. -/
def dirichletPrecondBlocks {P : ℕ} {I J : Type*} [Fintype J] [DecidableEq I]
    (S : Fin P → Fin P → Matrix I J ℝ) (Pinv : Fin P → Matrix J I ℝ)
    (k k' : Fin P) : Matrix I I ℝ :=
  if k = k' then 1 else S k k' * Pinv k'

/-- Unfolding formula for `dirichletPrecondBlocks`. -/
theorem dirichletPrecondBlocks_def {P : ℕ} {I J : Type*} [Fintype J] [DecidableEq I]
    (S : Fin P → Fin P → Matrix I J ℝ) (Pinv : Fin P → Matrix J I ℝ)
    (k k' : Fin P) :
    dirichletPrecondBlocks S Pinv k k' = if k = k' then 1 else S k k' * Pinv k' := rfl

/-- Diagonal blocks of `dirichletPrecondBlocks` equal the identity `1`. -/
@[simp]
theorem dirichletPrecondBlocks_self {P : ℕ} {I J : Type*} [Fintype J] [DecidableEq I]
    (S : Fin P → Fin P → Matrix I J ℝ) (Pinv : Fin P → Matrix J I ℝ) (k : Fin P) :
    dirichletPrecondBlocks S Pinv k k = 1 := by
  simp [dirichletPrecondBlocks]

/-- Off-diagonal blocks of `dirichletPrecondBlocks` (`k ≠ k'`) equal `S k k' * Pinv k'`. -/
theorem dirichletPrecondBlocks_of_ne {P : ℕ} {I J : Type*} [Fintype J] [DecidableEq I]
    (S : Fin P → Fin P → Matrix I J ℝ) (Pinv : Fin P → Matrix J I ℝ)
    {k k' : Fin P} (h : k ≠ k') :
    dirichletPrecondBlocks S Pinv k k' = S k k' * Pinv k' := by
  simp [dirichletPrecondBlocks, h]

/-- Global `PM × PM` (or `3PM × 3PM`) square matrix of the one-body right-preconditioned Dirichlet
system. -/
def dirichletPrecondMatrix {P : ℕ} {I J : Type*} [Fintype J] [DecidableEq I]
    (S : Fin P → Fin P → Matrix I J ℝ) (Pinv : Fin P → Matrix J I ℝ) :
    Matrix (Fin P × I) (Fin P × I) ℝ :=
  fromBlockMatrix (dirichletPrecondBlocks S Pinv)

/-- Unfolding formula for `dirichletPrecondMatrix`. -/
theorem dirichletPrecondMatrix_def {P : ℕ} {I J : Type*} [Fintype J] [DecidableEq I]
    (S : Fin P → Fin P → Matrix I J ℝ) (Pinv : Fin P → Matrix J I ℝ) :
    dirichletPrecondMatrix S Pinv = fromBlockMatrix (dirichletPrecondBlocks S Pinv) := rfl

/-- Evaluates the `k`-th body slice of `dirichletPrecondMatrix S Pinv *ᵥ γ`. -/
theorem blockSlice_dirichletPrecondMatrix_mulVec {P : ℕ} {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] (S : Fin P → Fin P → Matrix I J ℝ) (Pinv : Fin P → Matrix J I ℝ)
    (γ : Fin P × I → ℝ) (k : Fin P) :
    blockSlice (dirichletPrecondMatrix S Pinv *ᵥ γ) k =
      blockSlice γ k +
        ∑ k' ∈ Finset.univ.erase k, S k k' *ᵥ (Pinv k' *ᵥ blockSlice γ k') := by
  rw [dirichletPrecondMatrix_def, blockSlice_fromBlockMatrix_mulVec,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  rw [dirichletPrecondBlocks_self, Matrix.one_mulVec]
  congr 1
  refine Finset.sum_congr rfl fun k' hk' ↦ ?_
  rw [dirichletPrecondBlocks_of_ne S Pinv (Finset.ne_of_mem_erase hk').symm, Matrix.mulVec_mulVec]

/-- Three-step fast matrix-vector product `MATVEC` for the one-body right-preconditioned Dirichlet
system: apply local pseudoinverses `Pinv k`, evaluate `fromBlockMatrix S`, subtract local
self-contributions `S k k *ᵥ α_hat k`, and add back `γ k`. -/
def dirichletPrecondMatvec {P : ℕ} {I J : Type*} [Fintype I] [Fintype J]
    (S : Fin P → Fin P → Matrix I J ℝ) (Pinv : Fin P → Matrix J I ℝ)
    (γ : Fin P × I → ℝ) : Fin P × I → ℝ :=
  let α_hat : Fin P × J → ℝ := ofBlockSlices fun k ↦ Pinv k *ᵥ blockSlice γ k
  let u_raw : Fin P × I → ℝ := fromBlockMatrix S *ᵥ α_hat
  ofBlockSlices fun k ↦ blockSlice u_raw k - S k k *ᵥ blockSlice α_hat k + blockSlice γ k

/-- Unfolding formula for `dirichletPrecondMatvec`. -/
theorem dirichletPrecondMatvec_def {P : ℕ} {I J : Type*} [Fintype I] [Fintype J]
    (S : Fin P → Fin P → Matrix I J ℝ) (Pinv : Fin P → Matrix J I ℝ)
    (γ : Fin P × I → ℝ) :
    dirichletPrecondMatvec S Pinv γ =
      let α_hat : Fin P × J → ℝ := ofBlockSlices fun k ↦ Pinv k *ᵥ blockSlice γ k
      let u_raw : Fin P × I → ℝ := fromBlockMatrix S *ᵥ α_hat
      ofBlockSlices fun k ↦ blockSlice u_raw k - S k k *ᵥ blockSlice α_hat k + blockSlice γ k :=
  rfl

/-- **Exact `matvec` equivalence** for the one-body right-preconditioned Dirichlet system: the
three-step operator `dirichletPrecondMatvec S Pinv γ` equals `dirichletPrecondMatrix S Pinv *ᵥ γ`
for every stacked vector `γ`. -/
theorem dirichletPrecondMatvec_eq_mulVec {P : ℕ} {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] (S : Fin P → Fin P → Matrix I J ℝ) (Pinv : Fin P → Matrix J I ℝ)
    (γ : Fin P × I → ℝ) :
    dirichletPrecondMatvec S Pinv γ = dirichletPrecondMatrix S Pinv *ᵥ γ := by
  refine blockVec_ext fun k ↦ ?_
  rw [dirichletPrecondMatvec_def, blockSlice_ofBlockSlices, blockSlice_fromBlockMatrix_mulVec,
    blockSlice_dirichletPrecondMatrix_mulVec]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  simp only [blockSlice_ofBlockSlices]
  have hsum :
      (S k k *ᵥ (Pinv k *ᵥ blockSlice γ k) +
          ∑ k' ∈ Finset.univ.erase k, S k k' *ᵥ (Pinv k' *ᵥ blockSlice γ k')) -
        S k k *ᵥ (Pinv k *ᵥ blockSlice γ k) + blockSlice γ k =
      blockSlice γ k + ∑ k' ∈ Finset.univ.erase k, S k k' *ᵥ (Pinv k' *ᵥ blockSlice γ k') := by
    abel
  exact hsum

/-- Exact blockwise residual identity comparing the preconditioned operator `dirichletPrecondMatrix`
applied to `γ` against the bare operator `fromBlockMatrix S` applied to the reconstructed
strengths `α := ofBlockSlices fun k ↦ Pinv k *ᵥ blockSlice γ k`. -/
theorem blockSlice_dirichletPrecondMatrix_mulVec_sub {P : ℕ} {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] (S : Fin P → Fin P → Matrix I J ℝ) (Pinv : Fin P → Matrix J I ℝ)
    (γ : Fin P × I → ℝ) (k : Fin P) :
    blockSlice (dirichletPrecondMatrix S Pinv *ᵥ γ) k -
        blockSlice (fromBlockMatrix S *ᵥ ofBlockSlices fun m ↦ Pinv m *ᵥ blockSlice γ m) k =
      blockSlice γ k - S k k *ᵥ (Pinv k *ᵥ blockSlice γ k) := by
  rw [blockSlice_dirichletPrecondMatrix_mulVec, blockSlice_fromBlockMatrix_mulVec,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  simp only [blockSlice_ofBlockSlices]
  abel

/-- Forward solution correspondence for the right-preconditioned Dirichlet system: whenever
`S k k *ᵥ (Pinv k *ᵥ blockSlice γ k) = blockSlice γ k` for every body `k`, solving
`dirichletPrecondMatrix S Pinv *ᵥ γ = η` yields a solution
`α := ofBlockSlices fun k ↦ Pinv k *ᵥ blockSlice γ k` of `fromBlockMatrix S *ᵥ α = η`. -/
theorem dirichletPrecond_sol_forward {P : ℕ} {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] (S : Fin P → Fin P → Matrix I J ℝ) (Pinv : Fin P → Matrix J I ℝ)
    {γ η : Fin P × I → ℝ}
    (hγ : ∀ k : Fin P, S k k *ᵥ (Pinv k *ᵥ blockSlice γ k) = blockSlice γ k)
    (hsol : dirichletPrecondMatrix S Pinv *ᵥ γ = η) :
    fromBlockMatrix S *ᵥ (ofBlockSlices fun k ↦ Pinv k *ᵥ blockSlice γ k) = η := by
  rw [← hsol]
  refine blockVec_ext fun k ↦ ?_
  have hsub := blockSlice_dirichletPrecondMatrix_mulVec_sub S Pinv γ k
  rw [hγ k, sub_self, sub_eq_zero] at hsub
  exact hsub.symm

/-- Converse solution correspondence for the right-preconditioned Dirichlet system: if
`fromBlockMatrix S *ᵥ α = η` and `Pinv k *ᵥ (S k k *ᵥ blockSlice α k) = blockSlice α k` for every
body `k`, then `γ := ofBlockSlices fun k ↦ S k k *ᵥ blockSlice α k` satisfies both
`dirichletPrecondMatrix S Pinv *ᵥ γ = η` and
`ofBlockSlices (fun k ↦ Pinv k *ᵥ blockSlice γ k) = α`. -/
theorem dirichletPrecond_sol_converse {P : ℕ} {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] (S : Fin P → Fin P → Matrix I J ℝ) (Pinv : Fin P → Matrix J I ℝ)
    {α : Fin P × J → ℝ} {η : Fin P × I → ℝ}
    (hα : ∀ k : Fin P, Pinv k *ᵥ (S k k *ᵥ blockSlice α k) = blockSlice α k)
    (hsol : fromBlockMatrix S *ᵥ α = η) :
    let γ : Fin P × I → ℝ := ofBlockSlices fun k ↦ S k k *ᵥ blockSlice α k
    dirichletPrecondMatrix S Pinv *ᵥ γ = η ∧
      ofBlockSlices (fun k ↦ Pinv k *ᵥ blockSlice γ k) = α := by
  intro γ
  have hrec : ofBlockSlices (fun k ↦ Pinv k *ᵥ blockSlice γ k) = α := by
    refine blockVec_ext fun k ↦ ?_
    rw [blockSlice_ofBlockSlices, blockSlice_ofBlockSlices]
    exact hα k
  refine ⟨?_, hrec⟩
  rw [← hsol]
  refine blockVec_ext fun k ↦ ?_
  have hsub := blockSlice_dirichletPrecondMatrix_mulVec_sub S Pinv γ k
  have hγ : S k k *ᵥ (Pinv k *ᵥ blockSlice γ k) = blockSlice γ k := by
    rw [blockSlice_ofBlockSlices, hα k]
  rw [hγ, sub_self, sub_eq_zero, hrec] at hsub
  exact hsub

/-- **Exact solution correspondence** for the right-preconditioned Dirichlet system: when every
one-body preconditioner satisfies `Pinv k * S k k = 1` (for example, `Pinv k = (S k k).pinv` when
`(S k k).mulVec` is injective), the bare system `fromBlockMatrix S *ᵥ α = η` is solvable if and
only if the preconditioned system `dirichletPrecondMatrix S Pinv *ᵥ γ = η` admits a solution `γ`
consistent with `S k k *ᵥ (Pinv k *ᵥ blockSlice γ k) = blockSlice γ k`. -/
theorem dirichletPrecond_sol_iff {P : ℕ} {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (S : Fin P → Fin P → Matrix I J ℝ) (Pinv : Fin P → Matrix J I ℝ)
    (hleft : ∀ k : Fin P, Pinv k * S k k = 1) (η : Fin P × I → ℝ) :
    (∃ α : Fin P × J → ℝ, fromBlockMatrix S *ᵥ α = η) ↔
      ∃ γ : Fin P × I → ℝ,
        (∀ k : Fin P, S k k *ᵥ (Pinv k *ᵥ blockSlice γ k) = blockSlice γ k) ∧
          dirichletPrecondMatrix S Pinv *ᵥ γ = η := by
  constructor
  · rintro ⟨α, hα⟩
    have hinv : ∀ k : Fin P, Pinv k *ᵥ (S k k *ᵥ blockSlice α k) = blockSlice α k := fun k ↦ by
      rw [Matrix.mulVec_mulVec, hleft k, Matrix.one_mulVec]
    obtain ⟨hsol, _⟩ := dirichletPrecond_sol_converse S Pinv hinv hα
    refine ⟨ofBlockSlices fun k ↦ S k k *ᵥ blockSlice α k, fun k ↦ ?_, hsol⟩
    rw [blockSlice_ofBlockSlices, hinv k]
  · rintro ⟨γ, hγ, hsol⟩
    exact ⟨ofBlockSlices fun k ↦ Pinv k *ᵥ blockSlice γ k,
      dirichletPrecond_sol_forward S Pinv hγ hsol⟩

/-- Exact Moore–Penrose specialization of `dirichletPrecond_sol_iff`: when each self-interaction
block `S k k` has injective `mulVec` and `Pinv k = (S k k).pinv`, solvability of
`fromBlockMatrix S *ᵥ α = η` is equivalent to solvability of
`dirichletPrecondMatrix S Pinv *ᵥ γ = η` with each `blockSlice γ k ∈ Set.range (S k k).mulVec`. -/
theorem dirichletPrecond_sol_pinv_iff {P : ℕ} {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] (S : Fin P → Fin P → Matrix I J ℝ)
    (hinj : ∀ k : Fin P, Function.Injective (S k k).mulVec) (η : Fin P × I → ℝ) :
    (∃ α : Fin P × J → ℝ, fromBlockMatrix S *ᵥ α = η) ↔
      ∃ γ : Fin P × I → ℝ,
        (∀ k : Fin P, blockSlice γ k ∈ Set.range (S k k).mulVec) ∧
          dirichletPrecondMatrix S (fun k ↦ (S k k).pinv) *ᵥ γ = η := by
  classical
  have hleft : ∀ k : Fin P, (S k k).pinv * S k k = 1 := fun k ↦ by
    have hunit : IsUnit ((S k k)ᵀ * S k k).det := (Matrix.isUnit_iff_isUnit_det _).mp <| by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective (S k k)).mpr (hinj k)
    rw [Matrix.pinv_eq_of_mulVec_injective (hinj k), Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hunit]
  rw [dirichletPrecond_sol_iff S (fun k ↦ (S k k).pinv) hleft η]
  refine exists_congr fun γ ↦ and_congr_left fun _ ↦ forall_congr' fun k ↦ ?_
  constructor
  · intro hpinv
    exact ⟨(S k k).pinv *ᵥ blockSlice γ k, hpinv⟩
  · rintro ⟨x, hx⟩
    rw [← hx, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_pinv_mul_self]

/-! ### Recompleted elastance/mobility preconditioned system and four-stage `matvec` -/

/-- Recompleted one-body diagonal block `S_L^(k) := S_kk * (1 - L_k) + Lr_k`, unifying the
elastance and mobility diagonal blocks. -/
def recompletedDiagBlock {I J : Type*} [Fintype J] [DecidableEq J]
    (S_kk : Matrix I J ℝ) (L_k : Matrix J J ℝ) (Lr_k : Matrix I J ℝ) : Matrix I J ℝ :=
  S_kk * (1 - L_k) + Lr_k

/-- Unfolding formula for `recompletedDiagBlock`. -/
theorem recompletedDiagBlock_def {I J : Type*} [Fintype J] [DecidableEq J]
    (S_kk : Matrix I J ℝ) (L_k : Matrix J J ℝ) (Lr_k : Matrix I J ℝ) :
    recompletedDiagBlock S_kk L_k Lr_k = S_kk * (1 - L_k) + Lr_k := rfl

/-- Matrix-vector action of `recompletedDiagBlock S_kk L_k Lr_k` on a strength vector `α`. -/
theorem recompletedDiagBlock_mulVec {I J : Type*} [Fintype J] [DecidableEq J]
    (S_kk : Matrix I J ℝ) (L_k : Matrix J J ℝ) (Lr_k : Matrix I J ℝ) (α : J → ℝ) :
    recompletedDiagBlock S_kk L_k Lr_k *ᵥ α =
      S_kk *ᵥ ((1 - L_k) *ᵥ α) + Lr_k *ᵥ α := by
  rw [recompletedDiagBlock_def, Matrix.add_mulVec, Matrix.mulVec_mulVec]

/-- Block entries of the one-body right-preconditioned recompleted elastance/mobility system:
diagonal blocks `k = k'` equal `1`, while off-diagonal blocks `k ≠ k'` equal
`S k k' * (1 - L k') * PinvL k'`. -/
def recompletedPrecondBlocks {P : ℕ} {I J : Type*} [Fintype J] [DecidableEq I] [DecidableEq J]
    (S : Fin P → Fin P → Matrix I J ℝ) (L : Fin P → Matrix J J ℝ)
    (PinvL : Fin P → Matrix J I ℝ) (k k' : Fin P) : Matrix I I ℝ :=
  if k = k' then 1 else S k k' * (1 - L k') * PinvL k'

/-- Unfolding formula for `recompletedPrecondBlocks`. -/
theorem recompletedPrecondBlocks_def {P : ℕ} {I J : Type*} [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (S : Fin P → Fin P → Matrix I J ℝ) (L : Fin P → Matrix J J ℝ)
    (PinvL : Fin P → Matrix J I ℝ) (k k' : Fin P) :
    recompletedPrecondBlocks S L PinvL k k' =
      if k = k' then 1 else S k k' * (1 - L k') * PinvL k' := rfl

/-- Diagonal blocks of `recompletedPrecondBlocks` equal `1`. -/
@[simp]
theorem recompletedPrecondBlocks_self {P : ℕ} {I J : Type*} [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (S : Fin P → Fin P → Matrix I J ℝ) (L : Fin P → Matrix J J ℝ)
    (PinvL : Fin P → Matrix J I ℝ) (k : Fin P) :
    recompletedPrecondBlocks S L PinvL k k = 1 := by
  simp [recompletedPrecondBlocks]

/-- Off-diagonal blocks of `recompletedPrecondBlocks` (`k ≠ k'`) equal
`S k k' * (1 - L k') * PinvL k'`. -/
theorem recompletedPrecondBlocks_of_ne {P : ℕ} {I J : Type*} [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (S : Fin P → Fin P → Matrix I J ℝ) (L : Fin P → Matrix J J ℝ)
    (PinvL : Fin P → Matrix J I ℝ) {k k' : Fin P} (h : k ≠ k') :
    recompletedPrecondBlocks S L PinvL k k' = S k k' * (1 - L k') * PinvL k' := by
  simp [recompletedPrecondBlocks, h]

/-- Global square matrix of the one-body right-preconditioned recompleted elastance/mobility
system. -/
def recompletedPrecondMatrix {P : ℕ} {I J : Type*} [Fintype J] [DecidableEq I] [DecidableEq J]
    (S : Fin P → Fin P → Matrix I J ℝ) (L : Fin P → Matrix J J ℝ)
    (PinvL : Fin P → Matrix J I ℝ) : Matrix (Fin P × I) (Fin P × I) ℝ :=
  fromBlockMatrix (recompletedPrecondBlocks S L PinvL)

/-- Unfolding formula for `recompletedPrecondMatrix`. -/
theorem recompletedPrecondMatrix_def {P : ℕ} {I J : Type*} [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (S : Fin P → Fin P → Matrix I J ℝ) (L : Fin P → Matrix J J ℝ)
    (PinvL : Fin P → Matrix J I ℝ) :
    recompletedPrecondMatrix S L PinvL =
      fromBlockMatrix (recompletedPrecondBlocks S L PinvL) := rfl

/-- Evaluates the `k`-th body slice of `recompletedPrecondMatrix S L PinvL *ᵥ γ`. -/
theorem blockSlice_recompletedPrecondMatrix_mulVec {P : ℕ} {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (S : Fin P → Fin P → Matrix I J ℝ) (L : Fin P → Matrix J J ℝ)
    (PinvL : Fin P → Matrix J I ℝ) (γ : Fin P × I → ℝ) (k : Fin P) :
    blockSlice (recompletedPrecondMatrix S L PinvL *ᵥ γ) k =
      blockSlice γ k +
        ∑ k' ∈ Finset.univ.erase k,
          (S k k' * (1 - L k')) *ᵥ (PinvL k' *ᵥ blockSlice γ k') := by
  rw [recompletedPrecondMatrix_def, blockSlice_fromBlockMatrix_mulVec,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  rw [recompletedPrecondBlocks_self, Matrix.one_mulVec]
  congr 1
  refine Finset.sum_congr rfl fun k' hk' ↦ ?_
  rw [recompletedPrecondBlocks_of_ne S L PinvL (Finset.ne_of_mem_erase hk').symm,
    Matrix.mulVec_mulVec]

/-- Four-stage fast matrix-vector product for the right-preconditioned recompleted elastance and
mobility systems: apply `PinvL k` to each slice `γ k`, project by `1 - L k`, evaluate
`fromBlockMatrix S`, and subtract self-interactions `S k k *ᵥ blockSlice α_proj k` plus `γ k`. -/
def recompletedPrecondMatvec {P : ℕ} {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (S : Fin P → Fin P → Matrix I J ℝ) (L : Fin P → Matrix J J ℝ)
    (PinvL : Fin P → Matrix J I ℝ) (γ : Fin P × I → ℝ) : Fin P × I → ℝ :=
  let α_hat : Fin P → J → ℝ := fun k ↦ PinvL k *ᵥ blockSlice γ k
  let α_proj : Fin P × J → ℝ := ofBlockSlices fun k ↦ (1 - L k) *ᵥ α_hat k
  let u_raw : Fin P × I → ℝ := fromBlockMatrix S *ᵥ α_proj
  ofBlockSlices fun k ↦ blockSlice u_raw k - S k k *ᵥ blockSlice α_proj k + blockSlice γ k

/-- Unfolding formula for `recompletedPrecondMatvec`. -/
theorem recompletedPrecondMatvec_def {P : ℕ} {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq J]
    (S : Fin P → Fin P → Matrix I J ℝ) (L : Fin P → Matrix J J ℝ)
    (PinvL : Fin P → Matrix J I ℝ) (γ : Fin P × I → ℝ) :
    recompletedPrecondMatvec S L PinvL γ =
      let α_hat : Fin P → J → ℝ := fun k ↦ PinvL k *ᵥ blockSlice γ k
      let α_proj : Fin P × J → ℝ := ofBlockSlices fun k ↦ (1 - L k) *ᵥ α_hat k
      let u_raw : Fin P × I → ℝ := fromBlockMatrix S *ᵥ α_proj
      ofBlockSlices fun k ↦
        blockSlice u_raw k - S k k *ᵥ blockSlice α_proj k + blockSlice γ k := rfl

/-- **Exact four-stage `matvec` equivalence** for the preconditioned recompleted elastance and
mobility systems: `recompletedPrecondMatvec S L PinvL γ = recompletedPrecondMatrix S L PinvL *ᵥ γ`
for every stacked vector `γ`. -/
theorem recompletedPrecondMatvec_eq_mulVec {P : ℕ} {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (S : Fin P → Fin P → Matrix I J ℝ) (L : Fin P → Matrix J J ℝ)
    (PinvL : Fin P → Matrix J I ℝ) (γ : Fin P × I → ℝ) :
    recompletedPrecondMatvec S L PinvL γ = recompletedPrecondMatrix S L PinvL *ᵥ γ := by
  refine blockVec_ext fun k ↦ ?_
  rw [recompletedPrecondMatvec_def, blockSlice_ofBlockSlices, blockSlice_fromBlockMatrix_mulVec,
    blockSlice_recompletedPrecondMatrix_mulVec]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  simp only [blockSlice_ofBlockSlices]
  have hterm : ∀ k' ∈ Finset.univ.erase k,
      (S k k' * (1 - L k')) *ᵥ (PinvL k' *ᵥ blockSlice γ k') =
        S k k' *ᵥ ((1 - L k') *ᵥ (PinvL k' *ᵥ blockSlice γ k')) := fun k' _ ↦
    (Matrix.mulVec_mulVec _ _ _).symm
  rw [Finset.sum_congr rfl hterm]
  abel

/-- Forward solution correspondence for the preconditioned recompleted elastance/mobility system:
if `recompletedPrecondMatrix S L PinvL *ᵥ γ = -u0` and each slice satisfies
`recompletedDiagBlock (S k k) (L k) (Lr k) *ᵥ (PinvL k *ᵥ blockSlice γ k) = blockSlice γ k`, then
`α := ofBlockSlices fun k ↦ PinvL k *ᵥ blockSlice γ k` solves the unpreconditioned recompleted
block system. -/
theorem recompletedPrecond_sol_forward {P : ℕ} {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (S : Fin P → Fin P → Matrix I J ℝ) (L : Fin P → Matrix J J ℝ)
    (Lr : Fin P → Matrix I J ℝ) (PinvL : Fin P → Matrix J I ℝ)
    {γ u0 : Fin P × I → ℝ}
    (hγ : ∀ k : Fin P,
      recompletedDiagBlock (S k k) (L k) (Lr k) *ᵥ (PinvL k *ᵥ blockSlice γ k) =
        blockSlice γ k)
    (hsol : recompletedPrecondMatrix S L PinvL *ᵥ γ = -u0) :
    let α : Fin P × J → ℝ := ofBlockSlices fun k ↦ PinvL k *ᵥ blockSlice γ k
    ∀ k : Fin P,
      recompletedDiagBlock (S k k) (L k) (Lr k) *ᵥ blockSlice α k +
        ∑ k' ∈ Finset.univ.erase k, (S k k' * (1 - L k')) *ᵥ blockSlice α k' =
      -blockSlice u0 k := by
  intro α k
  have hk := congr_arg (fun v ↦ blockSlice v k) hsol
  rw [blockSlice_recompletedPrecondMatrix_mulVec, blockSlice_neg] at hk
  simpa only [α, blockSlice_ofBlockSlices, hγ k] using hk

/-- Converse solution correspondence for the preconditioned recompleted elastance/mobility system:
if `α` solves the unpreconditioned recompleted block system and
`PinvL k *ᵥ (recompletedDiagBlock (S k k) (L k) (Lr k) *ᵥ blockSlice α k) = blockSlice α k` for
every body `k`, then `γ := ofBlockSlices fun k ↦ recompletedDiagBlock (S k k) (L k) (Lr k) *ᵥ
blockSlice α k` solves `recompletedPrecondMatrix S L PinvL *ᵥ γ = -u0` and recovers `α`. -/
theorem recompletedPrecond_sol_converse {P : ℕ} {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (S : Fin P → Fin P → Matrix I J ℝ) (L : Fin P → Matrix J J ℝ)
    (Lr : Fin P → Matrix I J ℝ) (PinvL : Fin P → Matrix J I ℝ)
    {α : Fin P × J → ℝ} {u0 : Fin P × I → ℝ}
    (hα : ∀ k : Fin P,
      PinvL k *ᵥ (recompletedDiagBlock (S k k) (L k) (Lr k) *ᵥ blockSlice α k) =
        blockSlice α k)
    (hsol : ∀ k : Fin P,
      recompletedDiagBlock (S k k) (L k) (Lr k) *ᵥ blockSlice α k +
        ∑ k' ∈ Finset.univ.erase k, (S k k' * (1 - L k')) *ᵥ blockSlice α k' =
      -blockSlice u0 k) :
    let γ : Fin P × I → ℝ :=
      ofBlockSlices fun k ↦ recompletedDiagBlock (S k k) (L k) (Lr k) *ᵥ blockSlice α k
    recompletedPrecondMatrix S L PinvL *ᵥ γ = -u0 ∧
      ofBlockSlices (fun k ↦ PinvL k *ᵥ blockSlice γ k) = α := by
  intro γ
  have hrec : ofBlockSlices (fun k ↦ PinvL k *ᵥ blockSlice γ k) = α := by
    refine blockVec_ext fun k ↦ ?_
    rw [blockSlice_ofBlockSlices, blockSlice_ofBlockSlices]
    exact hα k
  refine ⟨blockVec_ext fun k ↦ ?_, hrec⟩
  rw [blockSlice_recompletedPrecondMatrix_mulVec, blockSlice_neg]
  have hdiag : blockSlice γ k =
      recompletedDiagBlock (S k k) (L k) (Lr k) *ᵥ blockSlice α k := by
    rw [blockSlice_ofBlockSlices]
  have hoff : ∀ k' ∈ Finset.univ.erase k,
      PinvL k' *ᵥ blockSlice γ k' = blockSlice α k' := fun k' _ ↦ by
    rw [blockSlice_ofBlockSlices, hα k']
  rw [hdiag, Finset.sum_congr rfl fun k' hk' ↦ by rw [hoff k' hk']]
  exact hsol k

/-- **Exact solution correspondence** for the preconditioned recompleted elastance/mobility system:
whenever every one-body preconditioner satisfies
`PinvL k * recompletedDiagBlock (S k k) (L k) (Lr k) = 1`, the unpreconditioned recompleted
block system with right-hand side `-u0` has a solution `α` if and only if
`recompletedPrecondMatrix S L PinvL *ᵥ γ = -u0` has a solution `γ` whose slices satisfy
`recompletedDiagBlock (S k k) (L k) (Lr k) *ᵥ (PinvL k *ᵥ blockSlice γ k) = blockSlice γ k`. -/
theorem recompletedPrecond_sol_iff {P : ℕ} {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (S : Fin P → Fin P → Matrix I J ℝ) (L : Fin P → Matrix J J ℝ)
    (Lr : Fin P → Matrix I J ℝ) (PinvL : Fin P → Matrix J I ℝ)
    (hleft : ∀ k : Fin P, PinvL k * recompletedDiagBlock (S k k) (L k) (Lr k) = 1)
    (u0 : Fin P × I → ℝ) :
    (∃ α : Fin P × J → ℝ, ∀ k : Fin P,
      recompletedDiagBlock (S k k) (L k) (Lr k) *ᵥ blockSlice α k +
        ∑ k' ∈ Finset.univ.erase k, (S k k' * (1 - L k')) *ᵥ blockSlice α k' =
      -blockSlice u0 k) ↔
      ∃ γ : Fin P × I → ℝ,
        (∀ k : Fin P,
          recompletedDiagBlock (S k k) (L k) (Lr k) *ᵥ (PinvL k *ᵥ blockSlice γ k) =
            blockSlice γ k) ∧
          recompletedPrecondMatrix S L PinvL *ᵥ γ = -u0 := by
  constructor
  · rintro ⟨α, hα⟩
    have hinv : ∀ k : Fin P,
        PinvL k *ᵥ (recompletedDiagBlock (S k k) (L k) (Lr k) *ᵥ blockSlice α k) =
          blockSlice α k := fun k ↦ by
      rw [Matrix.mulVec_mulVec, hleft k, Matrix.one_mulVec]
    obtain ⟨hsol, _⟩ := recompletedPrecond_sol_converse S L Lr PinvL hinv hα
    refine ⟨ofBlockSlices fun k ↦
      recompletedDiagBlock (S k k) (L k) (Lr k) *ᵥ blockSlice α k, fun k ↦ ?_, hsol⟩
    rw [blockSlice_ofBlockSlices, hinv k]
  · rintro ⟨γ, hγ, hsol⟩
    exact ⟨ofBlockSlices fun k ↦ PinvL k *ᵥ blockSlice γ k,
      recompletedPrecond_sol_forward S L Lr PinvL hγ hsol⟩

/-- Exact Moore–Penrose specialization of `recompletedPrecond_sol_iff`: when each recompleted
diagonal block `S_L k := recompletedDiagBlock (S k k) (L k) (Lr k)` has injective `mulVec` and
`PinvL k = (S_L k).pinv`, solvability of the unpreconditioned recompleted system is equivalent to
solvability of `recompletedPrecondMatrix S L PinvL *ᵥ γ = -u0` with each slice `blockSlice γ k`
lying in `Set.range (S_L k).mulVec`. -/
theorem recompletedPrecond_sol_pinv_iff {P : ℕ} {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (S : Fin P → Fin P → Matrix I J ℝ) (L : Fin P → Matrix J J ℝ)
    (Lr : Fin P → Matrix I J ℝ)
    (hinj : ∀ k : Fin P,
      Function.Injective (recompletedDiagBlock (S k k) (L k) (Lr k)).mulVec)
    (u0 : Fin P × I → ℝ) :
    (∃ α : Fin P × J → ℝ, ∀ k : Fin P,
      recompletedDiagBlock (S k k) (L k) (Lr k) *ᵥ blockSlice α k +
        ∑ k' ∈ Finset.univ.erase k, (S k k' * (1 - L k')) *ᵥ blockSlice α k' =
      -blockSlice u0 k) ↔
      ∃ γ : Fin P × I → ℝ,
        (∀ k : Fin P,
          blockSlice γ k ∈ Set.range (recompletedDiagBlock (S k k) (L k) (Lr k)).mulVec) ∧
          recompletedPrecondMatrix S L
            (fun k ↦ (recompletedDiagBlock (S k k) (L k) (Lr k)).pinv) *ᵥ γ = -u0 := by
  let S_L : Fin P → Matrix I J ℝ := fun k ↦ recompletedDiagBlock (S k k) (L k) (Lr k)
  have hleft : ∀ k : Fin P, (S_L k).pinv * S_L k = 1 := fun k ↦ by
    have hunit : IsUnit ((S_L k)ᵀ * S_L k).det := (Matrix.isUnit_iff_isUnit_det _).mp <| by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective (S_L k)).mpr (hinj k)
    rw [Matrix.pinv_eq_of_mulVec_injective (hinj k), Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hunit]
  rw [recompletedPrecond_sol_iff S L Lr (fun k ↦ (S_L k).pinv) hleft u0]
  refine exists_congr fun γ ↦ and_congr_left fun _ ↦ forall_congr' fun k ↦ ?_
  constructor
  · intro hpinv
    exact ⟨(S_L k).pinv *ᵥ blockSlice γ k, hpinv⟩
  · rintro ⟨x, hx⟩
    rw [← hx, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    exact congrArg (· *ᵥ x) (Matrix.mul_pinv_mul_self (S_L k))

/-! ### Benchmark evaluations and geometric preconditioning sanity witnesses -/

/-- Explicit `Fin 2` evaluation of `topSingularVal` and `relTruncSvdPinv` on `diagonal ![2, 1]`:
the top singular value is `2`, a relative threshold `ε = 1 / 4` retains both singular values, and
a relative threshold `ε = 3 / 4` truncates the smaller singular value `1`. -/
theorem relTruncSvdPinv_diag_two_one_fin_two_witness :
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(2 : ℝ), 1]
    topSingularVal B = 2 ∧
      relTruncSvdPinv B (1 / 4) = Matrix.diagonal ![(2 : ℝ)⁻¹, 1] ∧
      relTruncSvdPinv B (3 / 4) = Matrix.diagonal ![(2 : ℝ)⁻¹, 0] := by
  intro B
  have hB : B = (1 : Matrix (Fin 2) (Fin 2) ℝ) * Matrix.diagonal ![(2 : ℝ), 1] *
      (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ := by
    simp [B]
  have hσ : ∀ j : Fin 2, 0 ≤ (![(2 : ℝ), 1] j) := fun j ↦ by fin_cases j <;> norm_num
  have hanti : Antitone (![(2 : ℝ), 1]) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  refine ⟨topSingularVal_eq_of_svd (Nat.zero_lt_two) hB (by simp) (by simp) hσ hanti, ?_, ?_⟩
  · rw [relTruncSvdPinv_eq_of_svd (Nat.zero_lt_two) hB (by simp) (by simp) hσ hanti (by norm_num)]
    simp only [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
    congr 1; funext i; fin_cases i <;> norm_num
  · rw [relTruncSvdPinv_eq_of_svd (Nat.zero_lt_two) hB (by simp) (by simp) hσ hanti (by norm_num)]
    simp only [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
    congr 1; funext i; fin_cases i <;> norm_num

/-- Explicit tall-matrix singularity witness for `N = 2 < M = 3`: for any `3 × 2` matrix `S`
(e.g. a one-body MFS block with `M > N`), `S * relTruncSvdPinv S ε` has determinant zero and is
not invertible. -/
theorem not_isUnit_mul_relTruncSvdPinv_three_two (S : Matrix (Fin 3) (Fin 2) ℝ) (ε : ℝ) :
    ¬ IsUnit (S * relTruncSvdPinv S ε) ∧ (S * relTruncSvdPinv S ε).det = 0 :=
  ⟨not_isUnit_mul_of_fin_lt (by norm_num) S (relTruncSvdPinv S ε),
    det_mul_of_fin_lt (by norm_num) S (relTruncSvdPinv S ε)⟩

/-- Explicit geometric `SO(3)` reuse witness connecting `demoProxyXY` and `demoProxyXZ`:
the recompleted one-body mobility block on `demoProxyXZ r c` conjugates cleanly by
`blockRotMatrix 3 rotX90`, so its `relTruncSvdPinv` reuses the base `demoProxyXY r` factor. -/
theorem relTruncSvdPinv_recompletedMobilityBlock_demoProxyXZ {r : ℝ}
    (S_00 S_kk : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ)
    (hS : S_kk = blockRotMatrix 3 rotX90 * S_00 * (blockRotMatrix 3 rotX90)ᵀ)
    (c : EuclideanSpace ℝ (Fin 3)) (ε : ℝ) :
    relTruncSvdPinv (S_kk * (1 - mobilityProj (demoProxyXZ r c) c) +
        mobilityRect (demoProxyXZ r c) (demoProxyXZ r c) c) ε =
      blockRotMatrix 3 rotX90 *
        relTruncSvdPinv (S_00 * (1 - mobilityProj (demoProxyXY r) 0) +
          mobilityRect (demoProxyXY r) (demoProxyXY r) 0) ε *
        (blockRotMatrix 3 rotX90)ᵀ :=
  relTruncSvdPinv_recompletedMobilityBlock_rotated rotX90_mem_specialOrthogonalGroup S_00 S_kk hS
    (demoProxyXY r) (demoProxyXZ r c) (demoProxyXY r) (demoProxyXZ r c) c
    (demoProxyXZ_eq_rotated r c) (demoProxyXZ_eq_rotated r c) ε

end Papers.arxiv_2409_04215
