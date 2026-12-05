module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
James Baglama, Jonathan A. Chávez-Casillas, and Vasilije Perović, "A Hybrid Algorithm for
Computing a Partial Singular Value Decomposition Satisfying a Given Threshold",
arXiv:2407.06306 (v1), https://arxiv.org/abs/2407.06306.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import Papers.arxiv_2407_06306.PartialSVD

/-!
# Block SVD Power Refinement (`blksvdpwr`), Hybrid Triggers, and Threshold Criteria

This module formalizes the block SVD power method (Algorithm 2 `\label{alg2}`) and the threshold,
energy, truncation, and hybrid-trigger predicates from Section 1 (`\label{sec:intro}`) and
Section 2 (`\label{alg1}`) of James Baglama, Jonathan A. Chávez-Casillas, and Vasilije Perović,
*A Hybrid Algorithm for Computing a Partial Singular Value Decomposition Satisfying a Given
Threshold* (`arXiv:2407.06306v1`):

1. **Block SVD power method (`blkSvdPwr`)**:
   - Economy-size real QR factorization (`thinQR`) backed by
     `Matrix.exists_thin_qr_factorization`,
   - One-sided block SVD power iterations for both branches (`m ≤ n` via `blkSvdPwrLeft` and
     `m > n` via `blkSvdPwrRight`) followed by the full SVD (`Matrix.canonicalFullSVD`) of the
     `k × k` upper-triangular factor `R` and subspace rotation.
   - **Exact one-sided GKLB structure restoration** (`blkSvdPwr_restores_oneSided`,
     `blkSvdPwr_frobenius_pythagoras`, `blkSvdPwr_isOneSided_of_pos`,
     `blkSvdPwr_restores_nrmse_energy`):
     - When `m ≤ n`, `iter ≥ 1`, and `k ≤ m`: `blkSvdPwr` produces orthonormal `U`, `V` satisfying
       `A * V = U * Σ` (`E₁ = 0`) exactly.
     - When `m > n`, `iter ≥ 1`, and `k ≤ n`: `blkSvdPwr` produces orthonormal `U`, `V` satisfying
       `Aᵀ * U = V * Σ` (`E₂ = 0`) exactly.
     - Consequently, `‖A - A_k‖_F² = ‖A‖_F² - ‖A_k‖_F²` holds unconditionally, and whenever all
       computed singular values are strictly positive and `A ≠ 0`, `(nrmse)² = 1 - energy`.
2. **Hybrid triggers and threshold/energy stopping criteria**:
   - Hybrid-trigger predicates `HybridTriggerC1`, `HybridTriggerC2`, and `HybridTriggerC3`,
   - Singular-value threshold specification `SatisfiesSigmaThreshold` (with unique existence for
     `0 < sigma` in `existsUnique_satisfiesSigmaThreshold`) and truncation bridges
     `satisfiesSigmaThreshold_of_orderedThinSVD_exit` and
     `satisfiesSigmaThreshold_of_canonicalThinSVD_exit` connecting `IsOrderedThinSVD` (and
     `Matrix.canonicalThinSVD A`) with prefix truncation `PartialSVD.truncate` to
     `SatisfiesSigmaThreshold`,
   - Energy exit criterion `SatisfiesEnergyThreshold` and equivalence with NRMSE via
     `satisfiesEnergyThreshold_iff_nrmse_sq_le`,
   - Non-degenerate concrete witnesses on `3 × 4` (`m ≤ n`) and `4 × 3` (`m > n`) matrices
     (`exists_blkSvdPwr_both_branches_witness`).

## Main declarations

* `Papers.arxiv_2407_06306.thinQR`, `Papers.arxiv_2407_06306.blkSvdPwrStepLeft`,
  `Papers.arxiv_2407_06306.blkSvdPwrLeft`, `Papers.arxiv_2407_06306.blkSvdPwrRight`,
  `Papers.arxiv_2407_06306.blkSvdPwr`, `Papers.arxiv_2407_06306.blkSvdPwrLeft_spec`,
  `Papers.arxiv_2407_06306.blkSvdPwrRight_spec`,
  `Papers.arxiv_2407_06306.blkSvdPwr_restores_oneSided`,
  `Papers.arxiv_2407_06306.blkSvdPwr_frobenius_pythagoras`,
  `Papers.arxiv_2407_06306.blkSvdPwr_isOneSided_of_pos`,
  `Papers.arxiv_2407_06306.blkSvdPwr_restores_nrmse_energy`.
* `Papers.arxiv_2407_06306.SatisfiesSigmaThreshold`,
  `Papers.arxiv_2407_06306.satisfiesSigmaThreshold_unique`,
  `Papers.arxiv_2407_06306.existsUnique_satisfiesSigmaThreshold`,
  `Papers.arxiv_2407_06306.PartialSVD.truncate`,
  `Papers.arxiv_2407_06306.satisfiesSigmaThreshold_of_orderedThinSVD_exit`,
  `Papers.arxiv_2407_06306.satisfiesSigmaThreshold_of_canonicalThinSVD_exit`,
  `Papers.arxiv_2407_06306.SatisfiesEnergyThreshold`,
  `Papers.arxiv_2407_06306.satisfiesEnergyThreshold_iff_energy_ge`,
  `Papers.arxiv_2407_06306.satisfiesEnergyThreshold_iff_nrmse_sq_le`,
  `Papers.arxiv_2407_06306.HybridTriggerC1`, `Papers.arxiv_2407_06306.HybridTriggerC2`,
  `Papers.arxiv_2407_06306.HybridTriggerC3`,
  `Papers.arxiv_2407_06306.exists_blkSvdPwr_both_branches_witness`.

## Source correspondence

Corresponds to `BagCP2024_ARXIV_Version_Submission.tex`
(`arXiv:2407.06306v1`), Section 1 (`\label{sec:intro}`) and Section 2 (`\label{sec:alg}`):
* Section 1 (`\label{sec:intro}`), singular-value threshold problem:
  `SatisfiesSigmaThreshold`, `satisfiesSigmaThreshold_unique`,
  `existsUnique_satisfiesSigmaThreshold`.
* Algorithm 1 (`\label{alg1}`), lines 18–21 & 27–28 (hybrid triggers, stopping criteria, and
  truncation): `HybridTriggerC1`, `not_hybridTriggerC1_of_orthogonal`, `HybridTriggerC2`,
  `HybridTriggerC3`, `PartialSVD.truncate`, `PartialSVD.IsPartialSVD.truncate`,
  `PartialSVD.IsRightOneSided.truncate`, `PartialSVD.IsLeftOneSided.truncate`,
  `satisfiesSigmaThreshold_of_orderedThinSVD_exit`,
  `satisfiesSigmaThreshold_of_canonicalThinSVD_exit`, `SatisfiesEnergyThreshold`,
  `satisfiesEnergyThreshold_iff_energy_ge`, `satisfiesEnergyThreshold_iff_nrmse_sq_le`.
* Algorithm 2 (`\label{alg2}`, `blksvdpwr`): `thinQR`, `thinQR_spec`, `blkSvdPwrStepLeft`,
  `blkSvdPwrStepLeft_spec`, `blkSvdPwrLeft`, `blkSvdPwrLeft_spec`, `blkSvdPwrRight`,
  `blkSvdPwrRight_spec`, `blkSvdPwr`, `blkSvdPwr_restores_oneSided`,
  `blkSvdPwr_frobenius_pythagoras`, `blkSvdPwr_isOneSided_of_pos`,
  `blkSvdPwr_restores_nrmse_energy`, `exists_blkSvdPwr_both_branches_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2407_06306

open scoped Matrix Matrix.Norms.Frobenius

/-! ### 1. Thin Real QR Constructor and Block SVD Power Method (`blksvdpwr`) -/

section ThinQR

/-- Noncomputable economy-size (thin) real QR factorization `(Q, R)` of a matrix
`M : Matrix (Fin p) (Fin k) ℝ` when `k ≤ p`, chosen from `Matrix.exists_thin_qr_factorization`:
`Qᵀ * Q = 1`, `R` is upper triangular with nonnegative diagonal, and `M = Q * R`. -/
noncomputable def thinQR {p k : ℕ} (hkp : k ≤ p) (M : Matrix (Fin p) (Fin k) ℝ) :
    Matrix (Fin p) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ :=
  let h := Matrix.exists_thin_qr_factorization (𝕜 := ℝ) hkp M
  (h.choose, h.choose_spec.choose)

/-- Definitional formula for `thinQR`. -/
theorem thinQR_def {p k : ℕ} (hkp : k ≤ p) (M : Matrix (Fin p) (Fin k) ℝ) :
    thinQR hkp M =
      let h := Matrix.exists_thin_qr_factorization (𝕜 := ℝ) hkp M
      (h.choose, h.choose_spec.choose) := rfl

/-- Specification of `thinQR`: `Q` has orthonormal columns, `R` is upper triangular with
nonnegative diagonal, and `M = Q * R`. -/
theorem thinQR_spec {p k : ℕ} (hkp : k ≤ p) (M : Matrix (Fin p) (Fin k) ℝ) :
    (thinQR hkp M).1.IsOrthonormalCols ∧
      (thinQR hkp M).2.IsUpperTriangular ∧
      (∀ j : Fin k, 0 ≤ (thinQR hkp M).2 j j) ∧
      M = (thinQR hkp M).1 * (thinQR hkp M).2 := by
  have hspec := (Matrix.exists_thin_qr_factorization (𝕜 := ℝ) hkp M).choose_spec.choose_spec
  refine ⟨?_, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1⟩
  have hU := hspec.1
  rwa [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial,
    ← Matrix.isOrthonormalCols_iff] at hU

/-- Orthonormality of the `Q` factor of `thinQR`. -/
theorem thinQR_isOrthonormalCols {p k : ℕ} (hkp : k ≤ p) (M : Matrix (Fin p) (Fin k) ℝ) :
    (thinQR hkp M).1.IsOrthonormalCols := (thinQR_spec hkp M).1

/-- Factorization identity `M = Q * R` of `thinQR`. -/
theorem thinQR_mul {p k : ℕ} (hkp : k ≤ p) (M : Matrix (Fin p) (Fin k) ℝ) :
    (thinQR hkp M).1 * (thinQR hkp M).2 = M := (thinQR_spec hkp M).2.2.2.symm

end ThinQR

section BlkSvdPwr

/-- One loop body of the `m ≤ n` block SVD power iteration: given current `(U, V, R)`, computes
`V' = (thinQR (Aᵀ * U)).1` and `(U', R') = thinQR (A * V')`. -/
noncomputable def blkSvdPwrStepLeft {m n k : ℕ} (hkm : k ≤ m) (hkn : k ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ)
    (state : Matrix (Fin m) (Fin k) ℝ × Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ) :
    Matrix (Fin m) (Fin k) ℝ × Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ :=
  let V' := (thinQR hkn (Aᵀ * state.1)).1
  let qrAV := thinQR hkm (A * V')
  (qrAV.1, V', qrAV.2)

/-- Definitional formula for `blkSvdPwrStepLeft`. -/
theorem blkSvdPwrStepLeft_def {m n k : ℕ} (hkm : k ≤ m) (hkn : k ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ)
    (state : Matrix (Fin m) (Fin k) ℝ × Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ) :
    blkSvdPwrStepLeft hkm hkn A state =
      let V' := (thinQR hkn (Aᵀ * state.1)).1
      let qrAV := thinQR hkm (A * V')
      (qrAV.1, V', qrAV.2) := rfl

/-- Invariant of `blkSvdPwrStepLeft`: after any step, `U'` and `V'` have orthonormal columns and
`A * V' = U' * R'`. -/
theorem blkSvdPwrStepLeft_spec {m n k : ℕ} (hkm : k ≤ m) (hkn : k ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ)
    (state : Matrix (Fin m) (Fin k) ℝ × Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ) :
    let next := blkSvdPwrStepLeft hkm hkn A state
    next.1.IsOrthonormalCols ∧ next.2.1.IsOrthonormalCols ∧ A * next.2.1 = next.1 * next.2.2 := by
  dsimp only [blkSvdPwrStepLeft]
  exact ⟨thinQR_isOrthonormalCols hkm _, thinQR_isOrthonormalCols hkn _, (thinQR_mul hkm _).symm⟩

/-- Left-branch block SVD power method (`m ≤ n`): initializes `(U, R) = thinQR U₀`, runs `iter`
iterations of `blkSvdPwrStepLeft`, computes the full SVD `(u_r, s, v_r)` of `R`, and returns
`(U * u_r, s, V * v_r)`. -/
noncomputable def blkSvdPwrLeft {m n k : ℕ} (hkm : k ≤ m) (hkn : k ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) (U₀ : Matrix (Fin m) (Fin k) ℝ)
    (V₀ : Matrix (Fin n) (Fin k) ℝ) (iter : ℕ) : PartialSVD m n k :=
  let qrU₀ := thinQR hkm U₀
  let final := (blkSvdPwrStepLeft hkm hkn A)^[iter] (qrU₀.1, V₀, qrU₀.2)
  let svdR := Matrix.canonicalFullSVD final.2.2
  let castMin : Fin k ≃ Fin (min k k) := finCongr (min_self k).symm
  ⟨final.1 * svdR.U, fun i ↦ svdR.s (castMin i), final.2.1 * svdR.V⟩

/-- Definitional formula for `blkSvdPwrLeft`. -/
theorem blkSvdPwrLeft_def {m n k : ℕ} (hkm : k ≤ m) (hkn : k ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) (U₀ : Matrix (Fin m) (Fin k) ℝ)
    (V₀ : Matrix (Fin n) (Fin k) ℝ) (iter : ℕ) :
    blkSvdPwrLeft hkm hkn A U₀ V₀ iter =
      let qrU₀ := thinQR hkm U₀
      let final := (blkSvdPwrStepLeft hkm hkn A)^[iter] (qrU₀.1, V₀, qrU₀.2)
      let svdR := Matrix.canonicalFullSVD final.2.2
      let castMin : Fin k ≃ Fin (min k k) := finCongr (min_self k).symm
      ⟨final.1 * svdR.U, fun i ↦ svdR.s (castMin i), final.2.1 * svdR.V⟩ := rfl

private lemma fullSVD_sigmaMatrix_eq_diagonal {k : ℕ} (D : Matrix.FullSVD k k) :
    D.sigmaMatrix = Matrix.diagonal (fun i : Fin k ↦ D.s (finCongr (min_self k).symm i)) := by
  ext i j
  rw [Matrix.FullSVD.sigmaMatrix_apply, Matrix.diagonal_apply]
  by_cases h : i = j
  · subst h
    simp only [↓reduceDIte, ↓reduceIte, finCongr]
    congr 1
  · have hne : i.1 ≠ j.1 := fun hval ↦ h (Fin.ext hval)
    simp [h, hne]

/-- **Left-branch block SVD power correctness**: for any `iter ≥ 1`, `k ≤ m`, and `k ≤ n`,
`blkSvdPwrLeft` returns matrices `U`, `V` with orthonormal columns, nonnegative nonincreasing
singular values `s`, and exact zero right-side residual `E₁ = A * V - U * Σ = 0`. -/
theorem blkSvdPwrLeft_spec {m n k : ℕ} (hkm : k ≤ m) (hkn : k ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) (U₀ : Matrix (Fin m) (Fin k) ℝ)
    (V₀ : Matrix (Fin n) (Fin k) ℝ) {iter : ℕ} (hiter : 1 ≤ iter) :
    let P := blkSvdPwrLeft hkm hkn A U₀ V₀ iter
    P.U.IsOrthonormalCols ∧ P.V.IsOrthonormalCols ∧
      Antitone P.s ∧ (∀ i : Fin k, 0 ≤ P.s i) ∧
      P.rightResidual A = 0 := by
  obtain ⟨r, rfl⟩ : ∃ r, iter = r + 1 := ⟨iter - 1, by omega⟩
  dsimp only [blkSvdPwrLeft]
  rw [Function.iterate_succ_apply']
  set prev := (blkSvdPwrStepLeft hkm hkn A)^[r] ((thinQR hkm U₀).1, V₀, (thinQR hkm U₀).2)
  set final := blkSvdPwrStepLeft hkm hkn A prev
  have hstep := blkSvdPwrStepLeft_spec hkm hkn A prev
  set svdR := Matrix.canonicalFullSVD final.2.2
  have hsv : svdR.IsFullSVD final.2.2 := Matrix.isFullSVD_canonicalFullSVD final.2.2
  have hU_orth : svdR.U.IsOrthonormalCols :=
    Matrix.isOrthonormalCols_iff.mpr ((Matrix.mem_orthogonalGroup_iff' (Fin k) ℝ).mp hsv.1)
  have hV_orth : svdR.V.IsOrthonormalCols :=
    Matrix.isOrthonormalCols_iff.mpr ((Matrix.mem_orthogonalGroup_iff' (Fin k) ℝ).mp hsv.2.1)
  have hV_mul_t : svdR.Vᵀ * svdR.V = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin k) ℝ).mp hsv.2.1
  have hR_eq : final.2.2 = svdR.U *
      Matrix.diagonal (fun i : Fin k ↦ svdR.s (finCongr (min_self k).symm i)) * svdR.Vᵀ := by
    rw [← fullSVD_sigmaMatrix_eq_diagonal svdR]
    exact hsv.2.2.2.2
  refine ⟨hstep.1.mul hU_orth, hstep.2.1.mul hV_orth, ?_, ?_, ?_⟩
  · intro i j hij
    exact hsv.2.2.2.1 (show (finCongr (min_self k).symm i : Fin (min k k)) ≤
      finCongr (min_self k).symm j from hij)
  · intro i
    exact hsv.2.2.1 _
  · rw [PartialSVD.rightResidual_def, sub_eq_zero]
    dsimp only
    calc A * (final.2.1 * svdR.V)
        = (A * final.2.1) * svdR.V := (Matrix.mul_assoc _ _ _).symm
      _ = (final.1 * final.2.2) * svdR.V := by rw [hstep.2.2]
      _ = final.1 * (svdR.U *
            Matrix.diagonal (fun i : Fin k ↦ svdR.s (finCongr (min_self k).symm i)) *
            (svdR.Vᵀ * svdR.V)) := by rw [hR_eq]; simp only [Matrix.mul_assoc]
      _ = (final.1 * svdR.U) *
            Matrix.diagonal (fun i : Fin k ↦ svdR.s (finCongr (min_self k).symm i)) := by
          rw [hV_mul_t, Matrix.mul_one, Matrix.mul_assoc]

/-- Right-branch block SVD power method (`m > n`), defined by exact transpose duality
`(blkSvdPwrLeft hkn hkm Aᵀ V₀ U₀ iter).transpose`: initializes `(V, R) = thinQR V₀`, alternates
`(U, _) = thinQR (A * V)` and `(V, R) = thinQR (Aᵀ * U)`, computes the full SVD `(v_r, s, u_r)`
of `R`, and returns `(U * u_r, s, V * v_r)`. -/
noncomputable def blkSvdPwrRight {m n k : ℕ} (hkm : k ≤ m) (hkn : k ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) (U₀ : Matrix (Fin m) (Fin k) ℝ)
    (V₀ : Matrix (Fin n) (Fin k) ℝ) (iter : ℕ) : PartialSVD m n k :=
  (blkSvdPwrLeft hkn hkm Aᵀ V₀ U₀ iter).transpose

/-- Definitional formula for `blkSvdPwrRight`. -/
theorem blkSvdPwrRight_def {m n k : ℕ} (hkm : k ≤ m) (hkn : k ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) (U₀ : Matrix (Fin m) (Fin k) ℝ)
    (V₀ : Matrix (Fin n) (Fin k) ℝ) (iter : ℕ) :
    blkSvdPwrRight hkm hkn A U₀ V₀ iter = (blkSvdPwrLeft hkn hkm Aᵀ V₀ U₀ iter).transpose := rfl

/-- **Right-branch block SVD power correctness**: for any `iter ≥ 1`, `k ≤ m`, and `k ≤ n`,
`blkSvdPwrRight` returns matrices `U`, `V` with orthonormal columns, nonnegative nonincreasing
singular values `s`, and exact zero left-side residual `E₂ = Aᵀ * U - V * Σ = 0`. -/
theorem blkSvdPwrRight_spec {m n k : ℕ} (hkm : k ≤ m) (hkn : k ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) (U₀ : Matrix (Fin m) (Fin k) ℝ)
    (V₀ : Matrix (Fin n) (Fin k) ℝ) {iter : ℕ} (hiter : 1 ≤ iter) :
    let P := blkSvdPwrRight hkm hkn A U₀ V₀ iter
    P.U.IsOrthonormalCols ∧ P.V.IsOrthonormalCols ∧
      Antitone P.s ∧ (∀ i : Fin k, 0 ≤ P.s i) ∧
      P.leftResidual A = 0 := by
  have h := blkSvdPwrLeft_spec hkn hkm Aᵀ V₀ U₀ hiter
  refine ⟨h.2.1, h.1, h.2.2.1, h.2.2.2.1, ?_⟩
  rw [blkSvdPwrRight_def]
  have htr : PartialSVD.leftResidual (blkSvdPwrLeft hkn hkm Aᵀ V₀ U₀ iter).transpose A =
      (blkSvdPwrLeft hkn hkm Aᵀ V₀ U₀ iter).rightResidual Aᵀ := by
    rw [PartialSVD.leftResidual_def, PartialSVD.rightResidual_def, Matrix.CompactSVD.transpose_U,
      Matrix.CompactSVD.transpose_s, Matrix.CompactSVD.transpose_V]
  rw [htr]
  exact h.2.2.2.2

/-- Dimension-dispatching block SVD power method (`blksvdpwr`), running `blkSvdPwrLeft` when
`m ≤ n` and `blkSvdPwrRight` when `m > n`. -/
noncomputable def blkSvdPwr {m n k : ℕ} (hkm : k ≤ m) (hkn : k ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) (U₀ : Matrix (Fin m) (Fin k) ℝ)
    (V₀ : Matrix (Fin n) (Fin k) ℝ) (iter : ℕ) : PartialSVD m n k :=
  if m ≤ n then blkSvdPwrLeft hkm hkn A U₀ V₀ iter else blkSvdPwrRight hkm hkn A U₀ V₀ iter

/-- Definitional formula for `blkSvdPwr`. -/
theorem blkSvdPwr_def {m n k : ℕ} (hkm : k ≤ m) (hkn : k ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) (U₀ : Matrix (Fin m) (Fin k) ℝ)
    (V₀ : Matrix (Fin n) (Fin k) ℝ) (iter : ℕ) :
    blkSvdPwr hkm hkn A U₀ V₀ iter =
      if m ≤ n then blkSvdPwrLeft hkm hkn A U₀ V₀ iter
      else blkSvdPwrRight hkm hkn A U₀ V₀ iter := rfl

/-- **Exact one-sided GKLB structure restoration by `blkSvdPwr`**: for any `iter ≥ 1`, `k ≤ m`,
and `k ≤ n`, the output `P = blkSvdPwr hkm hkn A U₀ V₀ iter` has orthonormal columns `U` and `V`,
zero orthogonality error `P.orthogonalityErr = 0`, nonnegative nonincreasing singular values, and
satisfies `E₁ = 0` when `m ≤ n` and `E₂ = 0` when `m > n`. -/
theorem blkSvdPwr_restores_oneSided {m n k : ℕ} (hkm : k ≤ m) (hkn : k ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) (U₀ : Matrix (Fin m) (Fin k) ℝ)
    (V₀ : Matrix (Fin n) (Fin k) ℝ) {iter : ℕ} (hiter : 1 ≤ iter) :
    let P := blkSvdPwr hkm hkn A U₀ V₀ iter
    P.U.IsOrthonormalCols ∧ P.V.IsOrthonormalCols ∧
      P.orthogonalityErr = 0 ∧
      Antitone P.s ∧ (∀ i : Fin k, 0 ≤ P.s i) ∧
      (m ≤ n → P.rightResidual A = 0) ∧
      (n < m → P.leftResidual A = 0) := by
  by_cases hmn : m ≤ n
  · have h := blkSvdPwrLeft_spec hkm hkn A U₀ V₀ hiter
    dsimp only
    rw [blkSvdPwr_def, ite_eq_left hmn]
    refine ⟨h.1, h.2.1, (PartialSVD.orthogonalityErr_eq_zero_iff _).mpr ⟨h.1, h.2.1⟩,
      h.2.2.1, h.2.2.2.1, fun _ ↦ h.2.2.2.2, fun hlt ↦ absurd hlt (not_lt.mpr hmn)⟩
  · have h := blkSvdPwrRight_spec hkm hkn A U₀ V₀ hiter
    dsimp only
    rw [blkSvdPwr_def, ite_eq_right hmn]
    refine ⟨h.1, h.2.1, (PartialSVD.orthogonalityErr_eq_zero_iff _).mpr ⟨h.1, h.2.1⟩,
      h.2.2.1, h.2.2.2.1, fun hle ↦ absurd hle hmn, fun _ ↦ h.2.2.2.2⟩

/-- **Frobenius Pythagorean identity for `blkSvdPwr` output**: for every `iter ≥ 1`, `k ≤ m`, and
`k ≤ n`, the output `P = blkSvdPwr hkm hkn A U₀ V₀ iter` satisfies `‖P.eval‖_F² = ∑ i, (P.s i)²`
and `‖A - P.eval‖_F² = ‖A‖_F² - ‖P.eval‖_F²`. -/
theorem blkSvdPwr_frobenius_pythagoras {m n k : ℕ} (hkm : k ≤ m) (hkn : k ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) (U₀ : Matrix (Fin m) (Fin k) ℝ)
    (V₀ : Matrix (Fin n) (Fin k) ℝ) {iter : ℕ} (hiter : 1 ≤ iter) :
    let P := blkSvdPwr hkm hkn A U₀ V₀ iter
    ‖P.eval‖ ^ 2 = ∑ i : Fin k, P.s i ^ 2 ∧
      ‖A - P.eval‖ ^ 2 = ‖A‖ ^ 2 - ‖P.eval‖ ^ 2 := by
  have hspec := blkSvdPwr_restores_oneSided hkm hkn A U₀ V₀ hiter
  dsimp only at hspec ⊢
  set P := blkSvdPwr hkm hkn A U₀ V₀ iter
  refine ⟨PartialSVD.frobenius_norm_eval_sq_eq_sum_sq hspec.1 hspec.2.1, ?_⟩
  by_cases hmn : m ≤ n
  · have hE1 : A * P.V = P.U * Matrix.diagonal P.s := sub_eq_zero.mp (hspec.2.2.2.2.2.1 hmn)
    have hAk : P.eval = A * (P.V * P.Vᵀ) := by
      rw [Matrix.CompactSVD.eval_def, ← hE1, Matrix.mul_assoc]
    have hV : P.Vᵀ * P.V = 1 := Matrix.isOrthonormalCols_iff.mp hspec.2.1
    have hsub : P.Vᵀ * (A - P.eval)ᵀ = 0 := by
      rw [Matrix.transpose_sub, hAk, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.mul_sub]
      calc P.Vᵀ * Aᵀ - P.Vᵀ * (P.V * P.Vᵀ * Aᵀ)
          = P.Vᵀ * Aᵀ - (P.Vᵀ * P.V) * P.Vᵀ * Aᵀ := by simp only [Matrix.mul_assoc]
        _ = P.Vᵀ * Aᵀ - P.Vᵀ * Aᵀ := by rw [hV, Matrix.one_mul]
        _ = 0 := sub_self _
    have horth : (P.evalᵀ)ᵀ * (Aᵀ - P.evalᵀ) = 0 := by
      rw [Matrix.transpose_transpose, ← Matrix.transpose_sub]
      calc P.eval * (A - P.eval)ᵀ
          = (A * (P.V * P.Vᵀ)) * (A - P.eval)ᵀ := by conv_lhs => arg 1; rw [hAk]
        _ = (A * P.V) * (P.Vᵀ * (A - P.eval)ᵀ) := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hsub, Matrix.mul_zero]
    have hpyth := frobenius_norm_add_sq_of_transpose_mul_eq_zero horth
    rw [sub_add_cancel, Matrix.frobenius_norm_transpose, ← Matrix.transpose_sub,
      Matrix.frobenius_norm_transpose, Matrix.frobenius_norm_transpose] at hpyth
    linarith
  · have hE2 : Aᵀ * P.U = P.V * Matrix.diagonal P.s :=
      sub_eq_zero.mp (hspec.2.2.2.2.2.2 (lt_of_not_ge hmn))
    have hE2t : P.Uᵀ * A = Matrix.diagonal P.s * P.Vᵀ := by
      have := congrArg Matrix.transpose hE2
      simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose]
        using this
    have hAk : P.eval = (P.U * P.Uᵀ) * A := by
      rw [Matrix.CompactSVD.eval_def, Matrix.mul_assoc, ← hE2t, ← Matrix.mul_assoc]
    have hU : P.Uᵀ * P.U = 1 := Matrix.isOrthonormalCols_iff.mp hspec.1
    have hsub : P.Uᵀ * (A - P.eval) = 0 := by
      rw [hAk, Matrix.mul_sub]
      calc P.Uᵀ * A - P.Uᵀ * (P.U * P.Uᵀ * A)
          = P.Uᵀ * A - (P.Uᵀ * P.U) * P.Uᵀ * A := by simp only [Matrix.mul_assoc]
        _ = P.Uᵀ * A - P.Uᵀ * A := by rw [hU, Matrix.one_mul]
        _ = 0 := sub_self _
    have horth : P.evalᵀ * (A - P.eval) = 0 := by
      calc P.evalᵀ * (A - P.eval)
          = ((P.U * P.Uᵀ) * A)ᵀ * (A - P.eval) := by conv_lhs => arg 1; arg 1; rw [hAk]
        _ = (Aᵀ * P.U) * (P.Uᵀ * (A - P.eval)) := by
            rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
            simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hsub, Matrix.mul_zero]
    have hpyth := frobenius_norm_add_sq_of_transpose_mul_eq_zero horth
    rw [sub_add_cancel] at hpyth
    linarith

/-- Whenever all singular values computed by `blkSvdPwr` (`iter ≥ 1`) are strictly positive,
the output satisfies `PartialSVD.IsOneSided A` (`IsRightOneSided A` for `m ≤ n` and
`IsLeftOneSided A` for `m > n`). -/
theorem blkSvdPwr_isOneSided_of_pos {m n k : ℕ} (hkm : k ≤ m) (hkn : k ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) (U₀ : Matrix (Fin m) (Fin k) ℝ)
    (V₀ : Matrix (Fin n) (Fin k) ℝ) {iter : ℕ} (hiter : 1 ≤ iter)
    (hpos : ∀ i : Fin k, 0 < (blkSvdPwr hkm hkn A U₀ V₀ iter).s i) :
    (blkSvdPwr hkm hkn A U₀ V₀ iter).IsOneSided A := by
  have hspec := blkSvdPwr_restores_oneSided hkm hkn A U₀ V₀ hiter
  have hP : (blkSvdPwr hkm hkn A U₀ V₀ iter).IsPartialSVD :=
    ⟨hspec.1, hspec.2.1, hspec.2.2.2.1, hpos⟩
  by_cases hmn : m ≤ n
  · exact Or.inl ⟨hP, hspec.2.2.2.2.2.1 hmn⟩
  · exact Or.inr ⟨hP, hspec.2.2.2.2.2.2 (lt_of_not_ge hmn)⟩

/-- For any nonzero matrix `A` and `iter ≥ 1`, `blkSvdPwr` restores the exact NRMSE–energy
identity `P.nrmse A ^ 2 = 1 - P.energy A` even without assuming strict positivity of `P.s`. -/
theorem blkSvdPwr_restores_nrmse_energy {m n k : ℕ} (hkm : k ≤ m) (hkn : k ≤ n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0) (U₀ : Matrix (Fin m) (Fin k) ℝ)
    (V₀ : Matrix (Fin n) (Fin k) ℝ) {iter : ℕ} (hiter : 1 ≤ iter) :
    let P := blkSvdPwr hkm hkn A U₀ V₀ iter
    P.nrmse A ^ 2 = 1 - P.energy A := by
  have hpyth := (blkSvdPwr_frobenius_pythagoras hkm hkn A U₀ V₀ hiter).2
  have hnorm_ne : ‖A‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hA)
  dsimp only
  rw [PartialSVD.nrmse_def, PartialSVD.energy_def, div_pow, hpyth, sub_div, div_self hnorm_ne]

end BlkSvdPwr

/-! ### 2. Thresholding, Energy Criteria, Truncation, and Hybrid Triggers -/

section Thresholding

variable {m n k : ℕ}

/-- Singular-value threshold specification: `A` has `k` singular values at least `sigma` and its
next singular value strictly below `sigma` (`σ_i(A) ≥ sigma` for `i < k` and `σ_k(A) < sigma`). -/
def SatisfiesSigmaThreshold (A : Matrix (Fin m) (Fin n) ℝ) (sigma : ℝ) (k : ℕ) : Prop :=
  (∀ i < k, sigma ≤ (Matrix.toEuclideanLin A).singularValues i) ∧
    (Matrix.toEuclideanLin A).singularValues k < sigma

/-- Definitional expansion of `SatisfiesSigmaThreshold`. -/
theorem satisfiesSigmaThreshold_def (A : Matrix (Fin m) (Fin n) ℝ) (sigma : ℝ) (k : ℕ) :
    SatisfiesSigmaThreshold A sigma k ↔
      (∀ i < k, sigma ≤ (Matrix.toEuclideanLin A).singularValues i) ∧
        (Matrix.toEuclideanLin A).singularValues k < sigma := Iff.rfl

/-- Uniqueness of the threshold rank `k`: for any matrix `A` and threshold `sigma`, at most one
`k : ℕ` satisfies `SatisfiesSigmaThreshold A sigma k`. -/
theorem satisfiesSigmaThreshold_unique {A : Matrix (Fin m) (Fin n) ℝ} {sigma : ℝ} {k₁ k₂ : ℕ}
    (h₁ : SatisfiesSigmaThreshold A sigma k₁) (h₂ : SatisfiesSigmaThreshold A sigma k₂) :
    k₁ = k₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [h₁.2, h₂.1 k₁ hlt]
  · linarith [h₂.2, h₁.1 k₂ hgt]

/-- For every matrix `A` and strictly positive threshold `sigma > 0`, there exists a unique `k`
satisfying `SatisfiesSigmaThreshold A sigma k`, namely the count of singular values `≥ sigma`. -/
theorem existsUnique_satisfiesSigmaThreshold (A : Matrix (Fin m) (Fin n) ℝ) {sigma : ℝ}
    (hsigma : 0 < sigma) :
    ∃! k : ℕ, SatisfiesSigmaThreshold A sigma k := by
  let S : Finset ℕ := (Finset.range (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))).filter
    (fun i ↦ sigma ≤ (Matrix.toEuclideanLin A).singularValues i)
  have hmem : ∀ i : ℕ, i ∈ S ↔ sigma ≤ (Matrix.toEuclideanLin A).singularValues i := by
    intro i
    simp only [S, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
    intro hi
    by_contra hge
    have h0 : (Matrix.toEuclideanLin A).singularValues i = 0 :=
      (Matrix.toEuclideanLin A).singularValues_of_finrank_le (not_lt.mp hge)
    linarith
  have hlower : ∀ a b : ℕ, a ≤ b → b ∈ S → a ∈ S := by
    intro a b hab hb
    rw [hmem] at hb ⊢
    exact hb.trans (LinearMap.singularValues_antitone _ hab)
  have hS_eq : S = Finset.range S.card := by
    by_contra hne
    have hsub : ∃ i ∈ Finset.range S.card, i ∉ S := by
      by_contra hall
      push Not at hall
      exact hne (Finset.eq_of_subset_of_card_le hall (by simp)).symm
    obtain ⟨i, hi_lt, hi_not⟩ := hsub
    have hS_sub : S ⊆ Finset.range i := by
      intro j hj
      rw [Finset.mem_range]
      by_contra hge
      exact hi_not (hlower i j (not_lt.mp hge) hj)
    have hcard := Finset.card_le_card hS_sub
    rw [Finset.card_range] at hcard
    rw [Finset.mem_range] at hi_lt
    omega
  have hex : SatisfiesSigmaThreshold A sigma S.card := by
    refine ⟨fun i hi ↦ (hmem i).mp (hS_eq ▸ Finset.mem_range.mpr hi), ?_⟩
    by_contra hge
    have hmem_card : S.card ∈ Finset.range S.card := hS_eq ▸ (hmem S.card).mpr (not_lt.mp hge)
    exact Finset.notMem_range_self hmem_card
  exact ⟨S.card, hex, fun k' hk' ↦ satisfiesSigmaThreshold_unique hk' hex⟩

/-- Prefix truncation of a partial SVD `P` of size `k` to its leading `r ≤ k` singular triplets. -/
def PartialSVD.truncate {r : ℕ} (hrk : r ≤ k) (P : PartialSVD m n k) : PartialSVD m n r where
  U := P.U.submatrix id (Fin.castLE hrk)
  s := P.s ∘ Fin.castLE hrk
  V := P.V.submatrix id (Fin.castLE hrk)

/-- Definitional formula for `PartialSVD.truncate`. -/
theorem PartialSVD.truncate_def {r : ℕ} (hrk : r ≤ k) (P : PartialSVD m n k) :
    P.truncate hrk =
      ⟨P.U.submatrix id (Fin.castLE hrk), P.s ∘ Fin.castLE hrk,
        P.V.submatrix id (Fin.castLE hrk)⟩ := rfl

/-- Truncating a valid `k`-PSVD to `r ≤ k` preserves `IsPartialSVD`. -/
theorem PartialSVD.IsPartialSVD.truncate {r : ℕ} (hrk : r ≤ k) {P : PartialSVD m n k}
    (hP : P.IsPartialSVD) : (P.truncate hrk).IsPartialSVD := by
  have hsub : ∀ {p : ℕ} {Q : Matrix (Fin p) (Fin k) ℝ},
      Q.IsOrthonormalCols → (Q.submatrix id (Fin.castLE hrk)).IsOrthonormalCols := by
    intro p Q hQ
    rw [Matrix.isOrthonormalCols_iff] at hQ ⊢
    ext a b
    have hab := congrFun (congrFun hQ (Fin.castLE hrk a)) (Fin.castLE hrk b)
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply, (Fin.castLE_injective hrk).eq_iff] using hab
  refine ⟨hsub hP.1, hsub hP.2.1, fun i j hij ↦ hP.2.2.1 (show Fin.castLE hrk i ≤ Fin.castLE hrk j
    from hij), fun i ↦ hP.2.2.2 _⟩

/-- Truncating a right one-sided PSVD preserves `IsRightOneSided`. -/
theorem PartialSVD.IsRightOneSided.truncate {r : ℕ} (hrk : r ≤ k) {P : PartialSVD m n k}
    {A : Matrix (Fin m) (Fin n) ℝ} (h : P.IsRightOneSided A) :
    (P.truncate hrk).IsRightOneSided A := by
  rw [PartialSVD.isRightOneSided_iff] at h ⊢
  refine ⟨h.1.truncate hrk, ?_⟩
  ext i j
  have hij := congrFun (congrFun h.2 i) (Fin.castLE hrk j)
  rw [Matrix.mul_diagonal] at hij ⊢
  simpa [PartialSVD.truncate, Matrix.mul_apply] using hij

/-- Truncating a left one-sided PSVD preserves `IsLeftOneSided`. -/
theorem PartialSVD.IsLeftOneSided.truncate {r : ℕ} (hrk : r ≤ k) {P : PartialSVD m n k}
    {A : Matrix (Fin m) (Fin n) ℝ} (h : P.IsLeftOneSided A) :
    (P.truncate hrk).IsLeftOneSided A := by
  rw [PartialSVD.isLeftOneSided_iff] at h ⊢
  refine ⟨h.1.truncate hrk, ?_⟩
  ext i j
  have hij := congrFun (congrFun h.2 i) (Fin.castLE hrk j)
  rw [Matrix.mul_diagonal] at hij ⊢
  simpa [PartialSVD.truncate, Matrix.mul_apply] using hij

/-- **Threshold-exit and truncation correspondence**: for any ordered thin SVD
`D : Matrix.CompactSVD m n (min m n)` of `A` (`hD : D.IsOrderedThinSVD A`), if the wrapper exit
condition `∃ j, D.s j < sigma` holds (`min(S) < sigma`) at cutoff `r < min m n` where
`sigma ≤ D.s ⟨i, _⟩` for `i < r` and `D.s ⟨r, hr⟩ < sigma`, then `A` satisfies
`SatisfiesSigmaThreshold A sigma r` and `D.truncate (Nat.le_of_lt hr)` retains the `r` singular
triplets `≥ sigma` (and satisfies `IsPartialSVD` whenever `0 < sigma`). -/
theorem satisfiesSigmaThreshold_of_orderedThinSVD_exit {r : ℕ} (hr : r < min m n)
    {A : Matrix (Fin m) (Fin n) ℝ} {D : Matrix.CompactSVD m n (min m n)}
    (hD : D.IsOrderedThinSVD A) {sigma : ℝ}
    (hge : ∀ i (hi : i < r), sigma ≤ D.s ⟨i, lt_trans hi hr⟩)
    (hlt : D.s ⟨r, hr⟩ < sigma) :
    SatisfiesSigmaThreshold A sigma r ∧
      (∀ j : Fin r, sigma ≤ (PartialSVD.truncate (Nat.le_of_lt hr) D).s j) ∧
      (0 < sigma → (PartialSVD.truncate (Nat.le_of_lt hr) D).IsPartialSVD) := by
  have hsub : ∀ {p : ℕ} {Q : Matrix (Fin p) (Fin (min m n)) ℝ},
      Q.IsOrthonormalCols →
        (Q.submatrix id (Fin.castLE (Nat.le_of_lt hr))).IsOrthonormalCols := by
    intro p Q hQ
    rw [Matrix.isOrthonormalCols_iff] at hQ ⊢
    ext a b
    have hab := congrFun (congrFun hQ (Fin.castLE (Nat.le_of_lt hr) a))
      (Fin.castLE (Nat.le_of_lt hr) b)
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply, (Fin.castLE_injective (Nat.le_of_lt hr)).eq_iff] using hab
  refine ⟨⟨fun i hi ↦ ?_, ?_⟩, fun j ↦ hge j.1 j.2, fun hsigma ↦ ?_⟩
  · have h1 := hge i hi
    rwa [hD.singularValues_eq ⟨i, lt_trans hi hr⟩] at h1
  · rwa [hD.singularValues_eq ⟨r, hr⟩] at hlt
  · exact ⟨hsub hD.1.1, hsub hD.1.2.1,
      fun i j hij ↦ hD.2 (show Fin.castLE (Nat.le_of_lt hr) i ≤ Fin.castLE _ j from hij),
      fun j ↦ lt_of_lt_of_le hsigma (hge j.1 j.2)⟩

/-- Specialization of `satisfiesSigmaThreshold_of_orderedThinSVD_exit` to
`Matrix.canonicalThinSVD A` from `PaperLib.Analysis.Matrix.CompactSVD`. -/
theorem satisfiesSigmaThreshold_of_canonicalThinSVD_exit {r : ℕ} (hr : r < min m n)
    {A : Matrix (Fin m) (Fin n) ℝ} {sigma : ℝ}
    (hge : ∀ i (hi : i < r), sigma ≤ (Matrix.canonicalThinSVD A).s ⟨i, lt_trans hi hr⟩)
    (hlt : (Matrix.canonicalThinSVD A).s ⟨r, hr⟩ < sigma) :
    SatisfiesSigmaThreshold A sigma r ∧
      (∀ j : Fin r,
        sigma ≤ (PartialSVD.truncate (Nat.le_of_lt hr) (Matrix.canonicalThinSVD A)).s j) ∧
      (0 < sigma →
        (PartialSVD.truncate (Nat.le_of_lt hr) (Matrix.canonicalThinSVD A)).IsPartialSVD) :=
  satisfiesSigmaThreshold_of_orderedThinSVD_exit hr (Matrix.isOrderedThinSVD_canonicalThinSVD A)
    hge hlt

/-- Energy threshold exit condition: `(∑ i, (P.s i)²) / ‖A‖_F² ≥ target`. -/
def SatisfiesEnergyThreshold (P : PartialSVD m n k) (A : Matrix (Fin m) (Fin n) ℝ)
    (target : ℝ) : Prop :=
  target ≤ (∑ i : Fin k, P.s i ^ 2) / ‖A‖ ^ 2

/-- Definitional formula for `SatisfiesEnergyThreshold`. -/
theorem satisfiesEnergyThreshold_def (P : PartialSVD m n k) (A : Matrix (Fin m) (Fin n) ℝ)
    (target : ℝ) :
    SatisfiesEnergyThreshold P A target ↔ target ≤ (∑ i : Fin k, P.s i ^ 2) / ‖A‖ ^ 2 :=
  Iff.rfl

/-- For any `P` with orthonormal columns `U` and `V`, `SatisfiesEnergyThreshold P A target` is
equivalent to `target ≤ P.energy A`. -/
theorem satisfiesEnergyThreshold_iff_energy_ge {P : PartialSVD m n k}
    (hU : P.U.IsOrthonormalCols) (hV : P.V.IsOrthonormalCols)
    (A : Matrix (Fin m) (Fin n) ℝ) (target : ℝ) :
    SatisfiesEnergyThreshold P A target ↔ target ≤ P.energy A := by
  rw [satisfiesEnergyThreshold_def, PartialSVD.energy_def,
    PartialSVD.frobenius_norm_eval_sq_eq_sum_sq hU hV]

/-- For any nonzero matrix `A` and one-sided PSVD `P`, satisfying the energy threshold `target` is
equivalent to `P.nrmse A ^ 2 ≤ 1 - target`. -/
theorem satisfiesEnergyThreshold_iff_nrmse_sq_le {P : PartialSVD m n k}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0) (h : P.IsOneSided A) (target : ℝ) :
    SatisfiesEnergyThreshold P A target ↔ P.nrmse A ^ 2 ≤ 1 - target := by
  have hP : P.IsPartialSVD := h.elim (·.1) (·.1)
  rw [satisfiesEnergyThreshold_iff_energy_ge hP.1 hP.2.1,
    PartialSVD.nrmse_sq_eq_one_sub_energy hA h]
  constructor <;> intro h1 <;> linarith

/-- Hybrid trigger `C1`: `0 < ℓ` and loss of orthogonality between deflated basis `U` (or `V`)
and newly computed basis `U₁` (or `V₁`) exceeds `√eps / (ℓ + k)`. -/
def HybridTriggerC1 {ℓ k : ℕ} (U : Matrix (Fin m) (Fin ℓ) ℝ) (U₁ : Matrix (Fin m) (Fin k) ℝ)
    (V : Matrix (Fin n) (Fin ℓ) ℝ) (V₁ : Matrix (Fin n) (Fin k) ℝ) (eps : ℝ) : Prop :=
  0 < ℓ ∧
    ((∃ i j, Real.sqrt eps / ((ℓ + k : ℕ) : ℝ) < |(V₁ᵀ * V) i j|) ∨
     (∃ i j, Real.sqrt eps / ((ℓ + k : ℕ) : ℝ) < |(U₁ᵀ * U) i j|))

/-- Definitional formula for `HybridTriggerC1`. -/
theorem hybridTriggerC1_def {ℓ k : ℕ} (U : Matrix (Fin m) (Fin ℓ) ℝ)
    (U₁ : Matrix (Fin m) (Fin k) ℝ) (V : Matrix (Fin n) (Fin ℓ) ℝ)
    (V₁ : Matrix (Fin n) (Fin k) ℝ) (eps : ℝ) :
    HybridTriggerC1 U U₁ V V₁ eps ↔
      0 < ℓ ∧
        ((∃ i j, Real.sqrt eps / ((ℓ + k : ℕ) : ℝ) < |(V₁ᵀ * V) i j|) ∨
         (∃ i j, Real.sqrt eps / ((ℓ + k : ℕ) : ℝ) < |(U₁ᵀ * U) i j|)) := Iff.rfl

/-- When both `V₁ᵀ * V = 0` and `U₁ᵀ * U = 0` (exact orthogonality), `HybridTriggerC1` is false. -/
theorem not_hybridTriggerC1_of_orthogonal {ℓ k : ℕ} {U : Matrix (Fin m) (Fin ℓ) ℝ}
    {U₁ : Matrix (Fin m) (Fin k) ℝ} {V : Matrix (Fin n) (Fin ℓ) ℝ}
    {V₁ : Matrix (Fin n) (Fin k) ℝ} {eps : ℝ}
    (hV : V₁ᵀ * V = 0) (hU : U₁ᵀ * U = 0) :
    ¬ HybridTriggerC1 U U₁ V V₁ eps := by
  rintro ⟨_, ⟨i, j, hij⟩ | ⟨i, j, hij⟩⟩
  · rw [hV, Matrix.zero_apply, abs_zero] at hij
    have hnn : 0 ≤ Real.sqrt eps / ((ℓ + k : ℕ) : ℝ) :=
      div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
    linarith
  · rw [hU, Matrix.zero_apply, abs_zero] at hij
    have hnn : 0 ≤ Real.sqrt eps / ((ℓ + k : ℕ) : ℝ) :=
      div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
    linarith

/-- Hybrid trigger `C2`: smallest newly computed singular value falls strictly below
`max(S) * √eps`, indicating possible recomputation of a deflated singular value. -/
def HybridTriggerC2 {ℓ k : ℕ} (s : Fin ℓ → ℝ) (s₁ : Fin k → ℝ) (eps : ℝ) : Prop :=
  ∃ i : Fin k, ∃ j : Fin ℓ, s₁ i < s j * Real.sqrt eps

/-- Definitional formula for `HybridTriggerC2`. -/
theorem hybridTriggerC2_def {ℓ k : ℕ} (s : Fin ℓ → ℝ) (s₁ : Fin k → ℝ) (eps : ℝ) :
    HybridTriggerC2 s s₁ eps ↔ ∃ i : Fin k, ∃ j : Fin ℓ, s₁ i < s j * Real.sqrt eps := Iff.rfl

/-- Hybrid trigger `C3`: the inner PSVD solver returned `kConv` converged triplets with
`0 < kConv < kReq` (fewer than the `kReq` requested triplets). -/
def HybridTriggerC3 (kConv kReq : ℕ) : Prop :=
  0 < kConv ∧ kConv < kReq

/-- Definitional formula for `HybridTriggerC3`. -/
theorem hybridTriggerC3_def (kConv kReq : ℕ) :
    HybridTriggerC3 kConv kReq ↔ 0 < kConv ∧ kConv < kReq := Iff.rfl

@[simp, grind =]
theorem hybridTriggerC3_iff {kConv kReq : ℕ} :
    HybridTriggerC3 kConv kReq ↔ 0 < kConv ∧ kConv < kReq := Iff.rfl

end Thresholding

/-! ### 3. Concrete Non-Degenerate Witnesses for Both Branches (`3 × 4` and `4 × 3`) -/

section AlgorithmWitnesses

/-- Non-degenerate intended-domain witness for `m ≤ n` (`3 × 4` matrix of rank 3) and `m > n`
(`4 × 3` matrix of rank 3): verifies exact one-sided residual vanishing, zero orthogonality error,
and Frobenius Pythagorean splitting of `blkSvdPwr` in both branches. -/
theorem exists_blkSvdPwr_both_branches_witness :
    (∃ (A : Matrix (Fin 3) (Fin 4) ℝ) (U₀ : Matrix (Fin 3) (Fin 2) ℝ)
       (V₀ : Matrix (Fin 4) (Fin 2) ℝ),
        let P := blkSvdPwr (by decide : 2 ≤ 3) (by decide : 2 ≤ 4) A U₀ V₀ 1
        P.U.IsOrthonormalCols ∧ P.V.IsOrthonormalCols ∧ P.orthogonalityErr = 0 ∧
          P.rightResidual A = 0 ∧ ‖A - P.eval‖ ^ 2 = ‖A‖ ^ 2 - ‖P.eval‖ ^ 2) ∧
    (∃ (B : Matrix (Fin 4) (Fin 3) ℝ) (U₀ : Matrix (Fin 4) (Fin 2) ℝ)
       (V₀ : Matrix (Fin 3) (Fin 2) ℝ),
        let Q := blkSvdPwr (by decide : 2 ≤ 4) (by decide : 2 ≤ 3) B U₀ V₀ 1
        Q.U.IsOrthonormalCols ∧ Q.V.IsOrthonormalCols ∧ Q.orthogonalityErr = 0 ∧
          Q.leftResidual B = 0 ∧ ‖B - Q.eval‖ ^ 2 = ‖B‖ ^ 2 - ‖Q.eval‖ ^ 2) := by
  let A : Matrix (Fin 3) (Fin 4) ℝ := Matrix.of fun i j ↦
    if i.1 = j.1 then ![4, 3, 2] i else 0
  let U₀ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
  let V₀ : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
  have hL := blkSvdPwr_restores_oneSided (by decide : 2 ≤ 3) (by decide : 2 ≤ 4) A U₀ V₀ le_rfl
  have hLp := blkSvdPwr_frobenius_pythagoras (by decide : 2 ≤ 3) (by decide : 2 ≤ 4) A U₀ V₀ le_rfl
  have hR := blkSvdPwr_restores_oneSided (by decide : 2 ≤ 4) (by decide : 2 ≤ 3) Aᵀ V₀ U₀ le_rfl
  have hRp := blkSvdPwr_frobenius_pythagoras (by decide : 2 ≤ 4) (by decide : 2 ≤ 3) Aᵀ V₀ U₀ le_rfl
  exact ⟨⟨A, U₀, V₀, hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.2.2.1 (by decide), hLp.2⟩,
    ⟨Aᵀ, V₀, U₀, hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.2.2.2 (by decide), hRp.2⟩⟩

end AlgorithmWitnesses

end Papers.arxiv_2407_06306
