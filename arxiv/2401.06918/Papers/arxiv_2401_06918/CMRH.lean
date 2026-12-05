module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ariana N. Brown, Malena Sabaté Landman, James G. Nagy, "H-CMRH: An Inner Product Free Hybrid Krylov
Method for Large-Scale Inverse Problems", arXiv:2401.06918v2, https://arxiv.org/abs/2401.06918v2.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2401_06918/README.md. -/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Hessenberg
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.GMRES

/-!
# Hessenberg Process, CMRH, and Comparison with GMRES

Formalizes Section 2 of *H-CMRH: An Inner Product Free Hybrid Krylov Method for Large-Scale Inverse
Problems* (`arXiv:2401.06918`):

1. **Hessenberg process and CMRH iterates**: Krylov LU-to-Hessenberg shift identities, unpivoted
   and pivoted step extensions, and the CMRH iterate `Matrix.cmrhIterate` minimizing the oblique
   pseudoinverse residual `‖L_{k+1}† (b - A x)‖₂` over `x₀ + K_k`.
2. **Arnoldi–Hessenberg similarity**: construction of an Arnoldi decomposition from a thin QR
   factorization `L_{k+1} = Q_{k+1} R_{k+1}`, the Krylov LU/QR upper-triangular transition
   `R_k = R̃_k U_k⁻¹`, and the similarity identities
   `H_{k+1,k} = R_{k+1}⁻¹ H^A_{k+1,k} R_k` and `H^A_{k+1,k} = R_{k+1} H_{k+1,k} R_k⁻¹`.
3. **CMRH–GMRES residual sandwich**: `‖r_k^G‖ ≤ ‖r_k^C‖ ≤ κ(R_{k+1}) ‖r_k^G‖`, formulated both for
   the Arnoldi least-squares iterate and for `Matrix.gmresIterate` when `A` is nonsingular.

## Main declarations

- `Papers.arxiv_2401_06918.cmrhProjectedSol`, `Papers.arxiv_2401_06918.cmrhIterate`,
  `Papers.arxiv_2401_06918.isLeastSquaresSol_cmrhProjectedSol`,
  `Papers.arxiv_2401_06918.forall_norm_pinv_linearResidual_cmrhIterate_le`.
- `Papers.arxiv_2401_06918.hessenberg_eq_mul_shiftRowZero_mul_inv_of_isHessenbergDecomp`,
  `Papers.arxiv_2401_06918.hessenberg_eq_inv_mul_arnoldi_mul_of_qr`,
  `Papers.arxiv_2401_06918.hessenberg_eq_inv_mul_arnoldi_mul_of_krylov_lu_qr`,
  `Papers.arxiv_2401_06918.exists_rectArnoldi_of_isHessenbergDecomp`.
- `Papers.arxiv_2401_06918.norm_linearResidual_cmrh_gmres_sandwich`,
  `Papers.arxiv_2401_06918.norm_linearResidual_cmrh_gmresIterate_sandwich`.

## Source correspondence

Corresponds to `main.tex`, Section 2:
- Equations (4)–(8):
  `Papers.arxiv_2401_06918.hessenberg_eq_mul_shiftRowZero_mul_inv_of_isHessenbergDecomp` (via
  `Matrix.krylovMatrix`, `Matrix.krylovMatrix_mul_shiftRowZero`,
  `Matrix.eq_mul_shiftRowZero_mul_inv_of_krylovMatrix`).
- Algorithms 1 & 2:
  `Matrix.IsHessenbergDecomp.exists_step_unpivoted`,
  `Matrix.IsHessenbergDecomp.exists_step_pivoted`,
  `Matrix.IsHessenbergDecomp.exists_pivot_of_hessenbergStepResidual_ne_zero`.
- Equation (9): `Papers.arxiv_2401_06918.cmrhProjectedSol`, `Papers.arxiv_2401_06918.cmrhIterate`,
  `Papers.arxiv_2401_06918.isLeastSquaresSol_cmrhProjectedSol`,
  `Papers.arxiv_2401_06918.forall_norm_pinv_linearResidual_cmrhIterate_le`.
- Equations (10)–(16) and Proposition 2.1:
  `Papers.arxiv_2401_06918.hessenberg_eq_inv_mul_arnoldi_mul_of_qr`,
  `Papers.arxiv_2401_06918.hessenberg_eq_inv_mul_arnoldi_mul_of_krylov_lu_qr`,
  `Papers.arxiv_2401_06918.exists_rectArnoldi_of_isHessenbergDecomp`.
- Theorem 2.2 and equation (17): `Papers.arxiv_2401_06918.norm_linearResidual_cmrh_gmres_sandwich`,
  `Papers.arxiv_2401_06918.norm_linearResidual_cmrh_gmresIterate_sandwich`.
-/

@[expose] public section

namespace Papers.arxiv_2401_06918

open Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace

/-! ### 1. CMRH Projected Solution and Iterate -/

section CMRHIterate

variable {n k : ℕ}

/-- The projected CMRH least-squares coefficient vector
`y_C = H⁺ (β e₀) : EuclideanSpace ℝ (Fin k)`. -/
noncomputable def cmrhProjectedSol (H : Matrix (Fin (k + 1)) (Fin k) ℝ) (β : ℝ) :
    EuclideanSpace ℝ (Fin k) :=
  H.pinv.toEuclideanLin (β • EuclideanSpace.single 0 1)

/-- Definitional expansion of `Matrix.cmrhProjectedSol`. -/
theorem cmrhProjectedSol_def (H : Matrix (Fin (k + 1)) (Fin k) ℝ) (β : ℝ) :
    cmrhProjectedSol H β = H.pinv.toEuclideanLin (β • EuclideanSpace.single 0 1) := rfl

/-- The `k`-th CMRH iterate `x_k^C = x₀ + L_k y_C : EuclideanSpace ℝ (Fin n)`. -/
noncomputable def cmrhIterate (L : Matrix (Fin n) (Fin (k + 1)) ℝ)
    (H : Matrix (Fin (k + 1)) (Fin k) ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (β : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  x₀ + L.firstCols.toEuclideanLin (cmrhProjectedSol H β)

/-- Definitional expansion of `Matrix.cmrhIterate`. -/
theorem cmrhIterate_def (L : Matrix (Fin n) (Fin (k + 1)) ℝ)
    (H : Matrix (Fin (k + 1)) (Fin k) ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (β : ℝ) :
    cmrhIterate L H x₀ β = x₀ + L.firstCols.toEuclideanLin (cmrhProjectedSol H β) := rfl

/-- The CMRH projected vector `cmrhProjectedSol H β` solves the compressed least-squares problem
`min_y ‖β e₀ - H y‖₂`. -/
theorem isLeastSquaresSol_cmrhProjectedSol (H : Matrix (Fin (k + 1)) (Fin k) ℝ) (β : ℝ) :
    H.IsLeastSquaresSol (β • EuclideanSpace.single 0 1) (cmrhProjectedSol H β) :=
  isLeastSquaresSol_pinv H (β • EuclideanSpace.single 0 1)

/-- The CMRH displacement `cmrhIterate L H x₀ β - x₀` lies in `range L_k`. -/
theorem cmrhIterate_sub_mem_range_firstCols (L : Matrix (Fin n) (Fin (k + 1)) ℝ)
    (H : Matrix (Fin (k + 1)) (Fin k) ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (β : ℝ) :
    cmrhIterate L H x₀ β - x₀ ∈ LinearMap.range L.firstCols.toEuclideanLin :=
  ⟨cmrhProjectedSol H β, by rw [cmrhIterate_def, add_sub_cancel_left]⟩

/-- When the Hessenberg process does not break down (`β ≠ 0` and all subdiagonal entries `H_{j+1,j}`
are nonzero), `cmrhIterate L H x₀ β - x₀` lies in the Krylov subspace `K_k(A, b - A x₀)`. -/
theorem cmrhIterate_sub_mem_krylovSubspace {A : Matrix (Fin n) (Fin n) ℝ}
    {b x₀ : EuclideanSpace ℝ (Fin n)} {β : ℝ} {σ : Equiv.Perm (Fin n)}
    {L : Matrix (Fin n) (Fin (k + 1)) ℝ} {H : Matrix (Fin (k + 1)) (Fin k) ℝ}
    (hHD : A.IsHessenbergDecomp (b - A.toEuclideanLin x₀).ofLp β σ L H)
    (hβ : β ≠ 0) (hsub : ∀ j : Fin k, H j.succ j ≠ 0) :
    cmrhIterate L H x₀ β - x₀ ∈
      Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) k := by
  rw [← hHD.range_firstCols_toEuclideanLin_eq_krylovSubspace hβ hsub]
  exact cmrhIterate_sub_mem_range_firstCols L H x₀ β

/-- **CMRH oblique residual minimization**: under `k + 1 ≤ n`, `cmrhIterate L H x₀ β` minimizes
`‖L_{k+1}† (b - A x)‖₂` over all `x ∈ x₀ + range L_k`. -/
theorem forall_norm_pinv_linearResidual_cmrhIterate_le {A : Matrix (Fin n) (Fin n) ℝ}
    {b x₀ : EuclideanSpace ℝ (Fin n)} {β : ℝ} {σ : Equiv.Perm (Fin n)}
    {L : Matrix (Fin n) (Fin (k + 1)) ℝ} {H : Matrix (Fin (k + 1)) (Fin k) ℝ}
    (hHD : A.IsHessenbergDecomp (b - A.toEuclideanLin x₀).ofLp β σ L H) (hkn : k + 1 ≤ n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x - x₀ ∈ LinearMap.range L.firstCols.toEuclideanLin) :
    ‖L.pinv.toEuclideanLin (b - A.toEuclideanLin (cmrhIterate L H x₀ β))‖ ≤
      ‖L.pinv.toEuclideanLin (b - A.toEuclideanLin x)‖ := by
  rcases hx with ⟨y, hy⟩
  have hx_eq : x = x₀ + L.firstCols.toEuclideanLin y := by
    rw [hy, add_sub_cancel]
  rw [cmrhIterate_def, hx_eq]
  exact (hHD.forall_norm_pinv_linearResidual_le_iff_isLeastSquaresSol hkn rfl
    (cmrhProjectedSol H β)).mpr (isLeastSquaresSol_cmrhProjectedSol H β) y

end CMRHIterate

/-! ### 2. Krylov LU-to-Hessenberg Shift and Arnoldi–Hessenberg Similarity -/

section KrylovAndSimilarity

variable {n k : ℕ}

/-- **Krylov LU-to-Hessenberg shift formula**: for any breakdown-free `k`-step pivoted Hessenberg
decomposition (`β ≠ 0`, `∀ j, H_{j+1,j} ≠ 0`, `k + 1 ≤ n`), there exist invertible upper-triangular
matrices `U_k` and `U_{k+1}` such that `V_k = L_k U_k`, `V_{k+1} = L_{k+1} U_{k+1}`,
`V_{k+1} Z_k = A L_k U_k`, and `H = U_{k+1} Z_k U_k⁻¹`. -/
theorem hessenberg_eq_mul_shiftRowZero_mul_inv_of_isHessenbergDecomp
    {A : Matrix (Fin n) (Fin n) ℝ} {r₀ : Fin n → ℝ} {β : ℝ} {σ : Equiv.Perm (Fin n)}
    {L : Matrix (Fin n) (Fin (k + 1)) ℝ} {H : Matrix (Fin (k + 1)) (Fin k) ℝ}
    (hHD : A.IsHessenbergDecomp r₀ β σ L H) (hkn : k + 1 ≤ n)
    (hβ : β ≠ 0) (hsub : ∀ j : Fin k, H j.succ j ≠ 0) :
    ∃ (U_k : Matrix (Fin k) (Fin k) ℝ) (U_succ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ),
      U_k.IsUpperTriangular ∧ IsUnit U_k ∧
      U_succ.IsUpperTriangular ∧ IsUnit U_succ ∧
      krylovMatrix A r₀ k = L.firstCols * U_k ∧
      krylovMatrix A r₀ (k + 1) = L * U_succ ∧
      krylovMatrix A r₀ (k + 1) * shiftRowZero = A * (L.firstCols * U_k) ∧
      H = U_succ * shiftRowZero * U_k⁻¹ := by
  obtain ⟨U_k, hUk_tri, hUk_unit, hKk⟩ := hHD.exists_krylovMatrix_eq_firstCols_mul hβ hsub
  obtain ⟨U_succ, hUs_tri, hUs_unit, hKs⟩ := hHD.exists_krylovMatrix_succ_eq_mul hβ hsub
  refine ⟨U_k, U_succ, hUk_tri, hUk_unit, hUs_tri, hUs_unit, hKk, hKs, ?_, ?_⟩
  · rw [krylovMatrix_mul_shiftRowZero, hKk]
  · exact eq_mul_shiftRowZero_mul_inv_of_krylovMatrix hKk hKs hHD.mul_firstCols_eq
      (hHD.mulVec_injective hkn) hUk_unit

/-- **Arnoldi–Hessenberg similarity**: if `A.IsHessenbergDecomp r₀ β σ L H`,
`A.IsRectArnoldi Q H_A`, `L = Q * R_{k+1}`, and `L_k = Q_k * R_k` with invertible `R_{k+1}` and
`R_k`, then `H = R_{k+1}⁻¹ * H_A * R_k` and `H_A = R_{k+1} * H * R_k⁻¹`. -/
theorem hessenberg_eq_inv_mul_arnoldi_mul_of_qr
    {A : Matrix (Fin n) (Fin n) ℝ} {r₀ : Fin n → ℝ} {β : ℝ} {σ : Equiv.Perm (Fin n)}
    {L Q : Matrix (Fin n) (Fin (k + 1)) ℝ} {H H_A : Matrix (Fin (k + 1)) (Fin k) ℝ}
    {R_succ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ} {R_k : Matrix (Fin k) (Fin k) ℝ}
    (hHD : A.IsHessenbergDecomp r₀ β σ L H) (hArn : A.IsRectArnoldi Q H_A)
    (hL_qr : L = Q * R_succ) (hLk_qr : L.firstCols = Q.firstCols * R_k)
    (hRs_unit : IsUnit R_succ) (hRk_unit : IsUnit R_k) :
    H = R_succ⁻¹ * H_A * R_k ∧ H_A = R_succ * H * R_k⁻¹ := by
  have hQ_unit : Qᴴ * Q = 1 := isUnitaryCols_iff.mp (isRectArnoldi_iff.mp hArn).1
  have hAQ : A * Q.firstCols = Q * H_A := (isRectArnoldi_iff.mp hArn).2.2
  have hrel : Q * (R_succ * H) = Q * (H_A * R_k) := by
    calc Q * (R_succ * H) = (Q * R_succ) * H := (Matrix.mul_assoc Q R_succ H).symm
      _ = L * H := by rw [← hL_qr]
      _ = A * L.firstCols := hHD.mul_firstCols_eq.symm
      _ = A * (Q.firstCols * R_k) := by rw [hLk_qr]
      _ = (A * Q.firstCols) * R_k := (Matrix.mul_assoc A Q.firstCols R_k).symm
      _ = (Q * H_A) * R_k := by rw [hAQ]
      _ = Q * (H_A * R_k) := Matrix.mul_assoc Q H_A R_k
  have hRH : R_succ * H = H_A * R_k := by
    have hmul := congrArg (Qᴴ * ·) hrel
    simpa only [← Matrix.mul_assoc, hQ_unit, Matrix.one_mul] using hmul
  have hdet_s : IsUnit R_succ.det := (isUnit_iff_isUnit_det R_succ).mp hRs_unit
  have hdet_k : IsUnit R_k.det := (isUnit_iff_isUnit_det R_k).mp hRk_unit
  refine ⟨?_, ?_⟩
  · calc H = (R_succ⁻¹ * R_succ) * H := by rw [R_succ.nonsing_inv_mul hdet_s, Matrix.one_mul]
      _ = R_succ⁻¹ * (R_succ * H) := Matrix.mul_assoc R_succ⁻¹ R_succ H
      _ = R_succ⁻¹ * (H_A * R_k) := by rw [hRH]
      _ = R_succ⁻¹ * H_A * R_k := (Matrix.mul_assoc R_succ⁻¹ H_A R_k).symm
  · calc H_A = H_A * (R_k * R_k⁻¹) := by rw [R_k.mul_nonsing_inv hdet_k, Matrix.mul_one]
      _ = (H_A * R_k) * R_k⁻¹ := (Matrix.mul_assoc H_A R_k R_k⁻¹).symm
      _ = (R_succ * H) * R_k⁻¹ := by rw [← hRH]

private lemma isUnit_mul_inv_of_isUnit {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℝ}
    (hA : IsUnit A) (hB : IsUnit B) : IsUnit (A * B⁻¹) := by
  have hdetB : IsUnit B.det := (isUnit_iff_isUnit_det B).mp hB
  have hBinv : IsUnit B⁻¹ :=
    (isUnit_iff_isUnit_det B⁻¹).mpr (by rw [det_nonsing_inv]; exact hdetB.ringInverse)
  exact hA.mul hBinv

/-- **Arnoldi–Hessenberg similarity via Krylov LU and QR factorizations**: when the Krylov matrices
admit LU factorizations `V_k = L_k U_k`, `V_{k+1} = L_{k+1} U_{k+1}` and QR factorizations
`V_k = Q_k R̃_k`, `V_{k+1} = Q_{k+1} R̃_{k+1}` with invertible factors, setting
`R_k = R̃_k U_k⁻¹` and `R_{k+1} = R̃_{k+1} U_{k+1}⁻¹` yields `L_k = Q_k R_k`,
`L_{k+1} = Q_{k+1} R_{k+1}`, `H = R_{k+1}⁻¹ H^A R_k`, `H^A = R_{k+1} H R_k⁻¹`, and
`L_{k+1}.pinvCondNumber = R_{k+1}.l2CondNumber`. -/
theorem hessenberg_eq_inv_mul_arnoldi_mul_of_krylov_lu_qr
    {A : Matrix (Fin n) (Fin n) ℝ} {r₀ : Fin n → ℝ} {β : ℝ} {σ : Equiv.Perm (Fin n)}
    {L Q : Matrix (Fin n) (Fin (k + 1)) ℝ} {H H_A : Matrix (Fin (k + 1)) (Fin k) ℝ}
    {U_k Rtilde_k : Matrix (Fin k) (Fin k) ℝ}
    {U_succ Rtilde_succ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ}
    (hHD : A.IsHessenbergDecomp r₀ β σ L H) (hArn : A.IsRectArnoldi Q H_A)
    (hKk_lu : krylovMatrix A r₀ k = L.firstCols * U_k)
    (hKs_lu : krylovMatrix A r₀ (k + 1) = L * U_succ)
    (hKk_qr : krylovMatrix A r₀ k = Q.firstCols * Rtilde_k)
    (hKs_qr : krylovMatrix A r₀ (k + 1) = Q * Rtilde_succ)
    (hUk_unit : IsUnit U_k) (hUs_unit : IsUnit U_succ)
    (hRk_unit : IsUnit Rtilde_k) (hRs_unit : IsUnit Rtilde_succ) :
    let R_k := Rtilde_k * U_k⁻¹
    let R_succ := Rtilde_succ * U_succ⁻¹
    IsUnit R_k ∧ IsUnit R_succ ∧
      L.firstCols = Q.firstCols * R_k ∧ L = Q * R_succ ∧
      H = R_succ⁻¹ * H_A * R_k ∧ H_A = R_succ * H * R_k⁻¹ ∧
      L.pinvCondNumber = R_succ.l2CondNumber := by
  intro R_k R_succ
  have hUk_det : IsUnit U_k.det := (isUnit_iff_isUnit_det U_k).mp hUk_unit
  have hUs_det : IsUnit U_succ.det := (isUnit_iff_isUnit_det U_succ).mp hUs_unit
  have hRk_u : IsUnit R_k := isUnit_mul_inv_of_isUnit hRk_unit hUk_unit
  have hRs_u : IsUnit R_succ := isUnit_mul_inv_of_isUnit hRs_unit hUs_unit
  have hLk_qr : L.firstCols = Q.firstCols * R_k := by
    calc L.firstCols = (L.firstCols * U_k) * U_k⁻¹ := by
          rw [Matrix.mul_assoc, U_k.mul_nonsing_inv hUk_det, Matrix.mul_one]
      _ = (Q.firstCols * Rtilde_k) * U_k⁻¹ := by rw [← hKk_lu, hKk_qr]
      _ = Q.firstCols * R_k := Matrix.mul_assoc Q.firstCols Rtilde_k U_k⁻¹
  have hL_qr : L = Q * R_succ := by
    calc L = (L * U_succ) * U_succ⁻¹ := by
          rw [Matrix.mul_assoc, U_succ.mul_nonsing_inv hUs_det, Matrix.mul_one]
      _ = (Q * Rtilde_succ) * U_succ⁻¹ := by rw [← hKs_lu, hKs_qr]
      _ = Q * R_succ := Matrix.mul_assoc Q Rtilde_succ U_succ⁻¹
  obtain ⟨hH, hHA⟩ := hessenberg_eq_inv_mul_arnoldi_mul_of_qr hHD hArn hL_qr hLk_qr hRs_u hRk_u
  refine ⟨hRk_u, hRs_u, hLk_qr, hL_qr, hH, hHA, ?_⟩
  rw [hL_qr, (isRectArnoldi_iff.mp hArn).1.pinvCondNumber_mul_of_isUnit hRs_u]

private lemma firstCols_mul_of_isUpperTriangular {m k : ℕ}
    (Q : Matrix (Fin m) (Fin (k + 1)) ℝ) {R : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ}
    (hR : R.IsUpperTriangular) :
    (Q * R).firstCols = Q.firstCols * (R.submatrix Fin.castSucc Fin.castSucc) := by
  ext i j
  rw [firstCols_apply, Matrix.mul_apply, Fin.sum_univ_castSucc]
  have hzero : R (Fin.last k) j.castSucc = 0 := hR j.castSucc_lt_last
  rw [hzero, mul_zero, add_zero, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [firstCols_apply, submatrix_apply]

private lemma isUnit_submatrix_castSucc_of_isUpperTriangular {k : ℕ}
    {R : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ} (hR : R.IsUpperTriangular)
    (hR_pos : ∀ j : Fin (k + 1), 0 < R j j) :
    IsUnit (R.submatrix Fin.castSucc Fin.castSucc) := by
  have htri : (R.submatrix Fin.castSucc Fin.castSucc).IsUpperTriangular :=
    fun i j hij ↦ hR (Fin.castSucc_lt_castSucc_iff.mpr hij)
  rw [isUnit_iff_isUnit_det, det_of_isUpperTriangular htri]
  exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun j _ ↦ (hR_pos j.castSucc).ne')

/-- **Existence of thin-QR Arnoldi companion**: given any `k`-step Hessenberg decomposition
`A.IsHessenbergDecomp r₀ β σ L H` with `k + 1 ≤ n`, thin QR of `L = Q_{k+1} R_{k+1}` produces an
orthonormal-column basis `Q_{k+1}`, an invertible upper-triangular `R_{k+1}`, and an Arnoldi
matrix `H^A = R_{k+1} H R_k⁻¹` satisfying `A.IsRectArnoldi Q_{k+1} H^A` and
`r₀ = (β * R_{k+1} 0 0) • Q_{k+1}(:, 0)`. -/
theorem exists_rectArnoldi_of_isHessenbergDecomp {A : Matrix (Fin n) (Fin n) ℝ} {r₀ : Fin n → ℝ}
    {β : ℝ} {σ : Equiv.Perm (Fin n)} {L : Matrix (Fin n) (Fin (k + 1)) ℝ}
    {H : Matrix (Fin (k + 1)) (Fin k) ℝ}
    (hHD : A.IsHessenbergDecomp r₀ β σ L H) (hkn : k + 1 ≤ n) :
    ∃ (Q : Matrix (Fin n) (Fin (k + 1)) ℝ) (R_succ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
        (H_A : Matrix (Fin (k + 1)) (Fin k) ℝ),
      Q.IsUnitaryCols ∧ R_succ.IsUpperTriangular ∧ (∀ j, 0 < R_succ j j) ∧
      IsUnit R_succ ∧ L = Q * R_succ ∧
      let R_k := R_succ.submatrix Fin.castSucc Fin.castSucc
      IsUnit R_k ∧ L.firstCols = Q.firstCols * R_k ∧
      A.IsRectArnoldi Q H_A ∧ H = R_succ⁻¹ * H_A * R_k ∧ H_A = R_succ * H * R_k⁻¹ ∧
      r₀ = (β * R_succ 0 0) • (fun i ↦ Q i 0) ∧
      L.pinvCondNumber = R_succ.l2CondNumber := by
  have hinj : Function.Injective L.mulVec := hHD.mulVec_injective hkn
  have hrank : L.rank = k + 1 := by
    have hlin : Function.Injective L.mulVecLin := hinj
    rw [rank, (LinearEquiv.ofInjective L.mulVecLin hlin).symm.finrank_eq, Module.finrank_fin_fun]
  obtain ⟨Q, R_succ, hQ, hR_tri, -, hL_qr, hR_pos⟩ := exists_thin_qr_factorization hkn L
  have hR_pos' : ∀ j : Fin (k + 1), 0 < R_succ j j := hR_pos hrank
  have hRs_unit : IsUnit R_succ := by
    rw [isUnit_iff_isUnit_det, det_of_isUpperTriangular hR_tri]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun j _ ↦ (hR_pos' j).ne')
  let R_k : Matrix (Fin k) (Fin k) ℝ := R_succ.submatrix Fin.castSucc Fin.castSucc
  have hRk_tri : R_k.IsUpperTriangular :=
    fun i j hij ↦ hR_tri (Fin.castSucc_lt_castSucc_iff.mpr hij)
  have hRk_unit : IsUnit R_k := isUnit_submatrix_castSucc_of_isUpperTriangular hR_tri hR_pos'
  have hLk_qr : L.firstCols = Q.firstCols * R_k := by
    rw [hL_qr, firstCols_mul_of_isUpperTriangular Q hR_tri]
  have hRk_det : IsUnit R_k.det := (isUnit_iff_isUnit_det R_k).mp hRk_unit
  have hRs_det : IsUnit R_succ.det := (isUnit_iff_isUnit_det R_succ).mp hRs_unit
  have hRk_inv_tri : R_k⁻¹.IsUpperTriangular := by
    let _ : Invertible R_k := invertibleOfIsUnitDet R_k hRk_det
    exact blockTriangular_inv_of_blockTriangular hRk_tri
  let H_A : Matrix (Fin (k + 1)) (Fin k) ℝ := R_succ * H * R_k⁻¹
  have hHA_hess : H_A.IsRectUpperHessenberg :=
    (hR_tri.mul_isRectUpperHessenberg hHD.isRectUpperHessenberg).mul_isUpperTriangular hRk_inv_tri
  have hAQ : A * Q.firstCols = Q * H_A := by
    calc A * Q.firstCols = A * (Q.firstCols * (R_k * R_k⁻¹)) := by
          rw [R_k.mul_nonsing_inv hRk_det, Matrix.mul_one]
      _ = A * ((Q.firstCols * R_k) * R_k⁻¹) := by rw [Matrix.mul_assoc Q.firstCols R_k R_k⁻¹]
      _ = (A * L.firstCols) * R_k⁻¹ := by rw [← hLk_qr, Matrix.mul_assoc]
      _ = (L * H) * R_k⁻¹ := by rw [hHD.mul_firstCols_eq]
      _ = Q * (R_succ * H * R_k⁻¹) := by rw [hL_qr]; simp only [Matrix.mul_assoc]
  have hArn : A.IsRectArnoldi Q H_A := isRectArnoldi_iff.mpr ⟨hQ, hHA_hess, hAQ⟩
  have hH_eq : H = R_succ⁻¹ * H_A * R_k := by
    calc H = (R_succ⁻¹ * R_succ) * H * (R_k⁻¹ * R_k) := by
          rw [R_succ.nonsing_inv_mul hRs_det, R_k.nonsing_inv_mul hRk_det, Matrix.one_mul,
            Matrix.mul_one]
      _ = R_succ⁻¹ * H_A * R_k := by dsimp only [H_A]; simp only [Matrix.mul_assoc]
  have hr₀_eq : r₀ = (β * R_succ 0 0) • (fun i ↦ Q i 0) := by
    rw [hHD.r₀_eq, hL_qr]; ext i
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mul_apply]
    rw [Finset.sum_eq_single (0 : Fin (k + 1))]
    · ring
    · intro r _ hr0
      have h0r : (0 : Fin (k + 1)) < r := Fin.pos_of_ne_zero hr0
      rw [hR_tri h0r, mul_zero]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  have hpinv : L.pinvCondNumber = R_succ.l2CondNumber := by
    rw [hL_qr, hQ.pinvCondNumber_mul_of_isUnit hRs_unit]
  refine ⟨Q, R_succ, H_A, hQ, hR_tri, hR_pos', hRs_unit, hL_qr, hRk_unit, hLk_qr, hArn, hH_eq,
    rfl, hr₀_eq, hpinv⟩

end KrylovAndSimilarity

/-! ### 3. CMRH–GMRES Residual Norm Sandwich -/

section ResidualSandwich

variable {n k : ℕ}

/-- **CMRH–GMRES residual comparison sandwich**: given `k`-step Hessenberg and Arnoldi
decompositions linked by `L_{k+1} = Q_{k+1} R_{k+1}` and `L_k = Q_k R_k` with invertible
`R_{k+1}, R_k`, let `x_k^G` be the Arnoldi GMRES iterate and `x_k^C` be the CMRH iterate. Then
`‖r_k^G‖ ≤ ‖r_k^C‖ ≤ κ(R_{k+1}) ‖r_k^G‖`. -/
theorem norm_linearResidual_cmrh_gmres_sandwich
    {A : Matrix (Fin n) (Fin n) ℝ} {b x₀ : EuclideanSpace ℝ (Fin n)} {β β_A : ℝ}
    {σ : Equiv.Perm (Fin n)} {L Q : Matrix (Fin n) (Fin (k + 1)) ℝ}
    {H H_A : Matrix (Fin (k + 1)) (Fin k) ℝ}
    {R_succ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ} {R_k : Matrix (Fin k) (Fin k) ℝ}
    (hHD : A.IsHessenbergDecomp (b - A.toEuclideanLin x₀).ofLp β σ L H) (hkn : k + 1 ≤ n)
    (hArn : A.IsRectArnoldi Q H_A)
    (hL_qr : L = Q * R_succ) (hLk_qr : L.firstCols = Q.firstCols * R_k)
    (hRs_unit : IsUnit R_succ) (hRk_unit : IsUnit R_k)
    (hres₀_A : b - A.toEuclideanLin x₀ = β_A • Q.toEuclideanLin (EuclideanSpace.single 0 1)) :
    let x_G := x₀ + Q.firstCols.toEuclideanLin (cmrhProjectedSol H_A β_A)
    let x_C := cmrhIterate L H x₀ β
    ‖b - A.toEuclideanLin x_G‖ ≤ ‖b - A.toEuclideanLin x_C‖ ∧
      ‖b - A.toEuclideanLin x_C‖ ≤ R_succ.l2CondNumber * ‖b - A.toEuclideanLin x_G‖ := by
  intro x_G x_C
  have hdet_k : IsUnit R_k.det := (isUnit_iff_isUnit_det R_k).mp hRk_unit
  have hy_G_opt : ∀ z : EuclideanSpace ℝ (Fin k),
      ‖b - A.toEuclideanLin x_G‖ ≤
        ‖b - A.toEuclideanLin (x₀ + Q.firstCols.toEuclideanLin z)‖ := by
    have hopt := (hArn.forall_norm_linearResidual_le_iff_isLeastSquaresSol hres₀_A
      (cmrhProjectedSol H_A β_A)).mpr (isLeastSquaresSol_cmrhProjectedSol H_A β_A)
    simpa only [linearResidual_def] using hopt
  let y_G_in_L : EuclideanSpace ℝ (Fin k) := R_k⁻¹.toEuclideanLin (cmrhProjectedSol H_A β_A)
  have hx_G_eq : x_G = x₀ + L.firstCols.toEuclideanLin y_G_in_L := by
    dsimp only [x_G, y_G_in_L]
    congr 1
    calc Q.firstCols.toEuclideanLin (cmrhProjectedSol H_A β_A)
        = (Q.firstCols * (R_k * R_k⁻¹)).toEuclideanLin (cmrhProjectedSol H_A β_A) := by
            rw [R_k.mul_nonsing_inv hdet_k, Matrix.mul_one]
      _ = (L.firstCols * R_k⁻¹).toEuclideanLin (cmrhProjectedSol H_A β_A) := by
            rw [← Matrix.mul_assoc, ← hLk_qr]
      _ = L.firstCols.toEuclideanLin (R_k⁻¹.toEuclideanLin (cmrhProjectedSol H_A β_A)) := by
            simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
  have hyQR : ∀ y : EuclideanSpace ℝ (Fin k),
      ‖b - A.toEuclideanLin (x₀ + L.firstCols.toEuclideanLin y_G_in_L)‖ ≤
        ‖b - A.toEuclideanLin (x₀ + L.firstCols.toEuclideanLin y)‖ := fun y ↦ by
    rw [← hx_G_eq]
    have hLy :
        L.firstCols.toEuclideanLin y = Q.firstCols.toEuclideanLin (R_k.toEuclideanLin y) := by
      rw [hLk_qr]; simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
    rw [hLy]
    exact hy_G_opt (R_k.toEuclideanLin y)
  have hsand := hHD.norm_linearResidual_sandwich_pinvCondNumber hkn rfl hyQR
    (isLeastSquaresSol_cmrhProjectedSol H β)
  have hpinv : L.pinvCondNumber = R_succ.l2CondNumber := by
    rw [hL_qr, (isRectArnoldi_iff.mp hArn).1.pinvCondNumber_mul_of_isUnit hRs_unit]
  rw [← hx_G_eq, ← cmrhIterate_def, hpinv] at hsand
  exact hsand

/-- **CMRH–`gmresIterate` residual comparison sandwich**: for nonsingular `A` and breakdown-free
pivoted Hessenberg decomposition `L = Q R_{k+1}` (`Q.IsUnitaryCols`, `IsUnit R_{k+1}`), the
residual norms of `A.gmresIterate b x₀ k` and `cmrhIterate L H x₀ β` satisfy
`‖r_k^G‖ ≤ ‖r_k^C‖ ≤ κ(R_{k+1}) ‖r_k^G‖`. -/
theorem norm_linearResidual_cmrh_gmresIterate_sandwich
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A)
    {b x₀ : EuclideanSpace ℝ (Fin n)} {β : ℝ} {σ : Equiv.Perm (Fin n)}
    {L Q : Matrix (Fin n) (Fin (k + 1)) ℝ} {H : Matrix (Fin (k + 1)) (Fin k) ℝ}
    {R_succ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ}
    (hHD : A.IsHessenbergDecomp (b - A.toEuclideanLin x₀).ofLp β σ L H) (hkn : k + 1 ≤ n)
    (hβ : β ≠ 0) (hsub : ∀ j : Fin k, H j.succ j ≠ 0)
    (hQ : Q.IsUnitaryCols) (hL_qr : L = Q * R_succ) (hRs_unit : IsUnit R_succ) :
    let x_G := A.gmresIterate b x₀ k
    let x_C := cmrhIterate L H x₀ β
    ‖b - A.toEuclideanLin x_G‖ ≤ ‖b - A.toEuclideanLin x_C‖ ∧
      ‖b - A.toEuclideanLin x_C‖ ≤ R_succ.l2CondNumber * ‖b - A.toEuclideanLin x_G‖ := by
  intro x_G x_C
  have hleast := isLeast_norm_sub_gmresIterate hA b x₀ k
  have hG_mem : x_G - x₀ ∈ LinearMap.range L.firstCols.toEuclideanLin := by
    rw [hHD.range_firstCols_toEuclideanLin_eq_krylovSubspace hβ hsub]
    exact gmresIterate_sub_mem_krylovSubspace hA b x₀ k
  rcases hG_mem with ⟨y_G, hy_G⟩
  have hxG_eq : x_G = x₀ + L.firstCols.toEuclideanLin y_G := by rw [hy_G, add_sub_cancel]
  have hyQR : ∀ y : EuclideanSpace ℝ (Fin k),
      ‖b - A.toEuclideanLin (x₀ + L.firstCols.toEuclideanLin y_G)‖ ≤
        ‖b - A.toEuclideanLin (x₀ + L.firstCols.toEuclideanLin y)‖ := fun y ↦ by
    rw [← hxG_eq]
    refine hleast.2 ⟨x₀ + L.firstCols.toEuclideanLin y, ?_, rfl⟩
    rw [add_sub_cancel_left, ← hHD.range_firstCols_toEuclideanLin_eq_krylovSubspace hβ hsub]
    exact ⟨y, rfl⟩
  have hsand := hHD.norm_linearResidual_sandwich_pinvCondNumber hkn rfl hyQR
    (isLeastSquaresSol_cmrhProjectedSol H β)
  have hpinv : L.pinvCondNumber = R_succ.l2CondNumber := by
    rw [hL_qr, hQ.pinvCondNumber_mul_of_isUnit hRs_unit]
  rw [← hxG_eq, ← cmrhIterate_def, hpinv] at hsand
  exact hsand

end ResidualSandwich

end Papers.arxiv_2401_06918
