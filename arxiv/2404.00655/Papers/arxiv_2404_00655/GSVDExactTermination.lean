module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haibo Li, "Characterizing GSVD by singular
   value expansion of linear operators and its computation", arXiv:2404.00655 (v1),
   https://arxiv.org/abs/2404.00655. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00655.GSVDApprox
public import Papers.arxiv_2404_00655.GolubKahanTermination

import Papers.arxiv_2404_00655.GSVDCharacterization
import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.GolubKahan
import Mathlib.Analysis.Matrix.PosDef

/-!
# Exact Finite Termination of `gGKB_GSVD`

This module formalizes Theorem 5.3 (`\label{thm:gsvd_exact}`) of `arXiv:2404.00655v1` under
standard Lean axioms:

1. `ggkbGSVD_exact_at_termination`: at any termination step $k$ ($\alpha_{j+1}\beta_{j+1} \neq 0$
   for $j < k$ and $\alpha_{k+1}\beta_{k+1} = 0$), every Ritz value satisfies $0 < \theta_i \le 1$
   with `StrictAnti θ`, every tuple $(\theta_i, \bar{s}_i, \bar{p}_{A,i}, \bar{x}_i)$ satisfies the
   exact GSVD equations and unit normalizations, $i \mapsto \theta_i^2$ bijects onto the active
   positive eigenvalues of $A M^\dag A^\top$ with nonzero projection of $b$, and
   `ggkbGSVDApproxList` returns all $k$ exact GSVD components for any `0 < tol`.
2. `ggkbGSVD_exact_at_ggkbTermIdx`: specialization to $k = \mathrm{ggkbTermIdx}\ A\ M\ 1\ b$,
   identifying $k = \mathrm{numNonzeroGSVDProj}\ D\ b$ and the bijection onto
   `activeGSVDEigenvalues D b`.

## Source correspondence

Corresponds to `manuscript.tex` (`arXiv:2404.00655v1`),
Section 5.2, Theorem 5.3 (`\label{thm:gsvd_exact}`).
-/

public section

namespace Papers.arxiv_2404_00655

open scoped Matrix

private lemma col_transpose_mulVec {m k : ℕ} {Q : Matrix (Fin m) (Fin k) ℝ}
    (hQ : Qᵀ * Q = 1) (i : Fin k) : Qᵀ *ᵥ (fun r ↦ Q r i) = Pi.single i 1 := by
  ext a; simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply, Pi.single_apply,
    eq_comm] using congrFun (congrFun hQ a) i

private lemma col_dotProduct {m k : ℕ} {Q : Matrix (Fin m) (Fin k) ℝ}
    (hQ : Qᵀ * Q = 1) (i j : Fin k) :
    (fun r ↦ Q r i) ⬝ᵥ (fun r ↦ Q r j) = if i = j then 1 else 0 := by
  simpa [Matrix.mul_apply, dotProduct, Matrix.one_apply] using congrFun (congrFun hQ i) j

private lemma bidiag_svd_cols {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {M : Matrix (Fin n) (Fin n) ℝ} {b : Fin m → ℝ}
    {Y_k : Matrix (Fin (k + 1)) (Fin k) ℝ} {H_k : Matrix (Fin k) (Fin k) ℝ} {θ : Fin k → ℝ}
    (hB : ggkbBidiag A M 1 b k = Y_k * Matrix.diagonal θ * H_kᵀ)
    (hY : Y_kᵀ * Y_k = 1) (hH : H_kᵀ * H_k = 1) (i : Fin k) :
    ggkbBidiag A M 1 b k *ᵥ (fun r ↦ H_k r i) = θ i • (fun r ↦ Y_k r i) ∧
      (ggkbBidiag A M 1 b k)ᵀ *ᵥ (fun r ↦ Y_k r i) = θ i • (fun r ↦ H_k r i) := by
  refine ⟨?_, ?_⟩
  · rw [hB, ← Matrix.mulVec_mulVec, col_transpose_mulVec hH i, ← Matrix.mulVec_mulVec]
    ext r; simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply, Pi.single_apply, mul_comm]
  · have hBt : (ggkbBidiag A M 1 b k)ᵀ = H_k * Matrix.diagonal θ * Y_kᵀ := by
      rw [hB, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.diagonal_transpose, Matrix.mul_assoc]
    rw [hBt, ← Matrix.mulVec_mulVec, col_transpose_mulVec hY i, ← Matrix.mulVec_mulVec]
    ext r; simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply, Pi.single_apply, mul_comm]

private lemma ggkbUMat_mulVec_single {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (i : Fin k) :
    ggkbUMat A M 1 b k *ᵥ Pi.single i 1 = ggkbU A M 1 b i.1 := by
  ext row; rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single i]
  · simp [ggkbUMat_apply]
  · intro s _ hs; simp [Pi.single_eq_of_ne hs]
  · intro h; exact absurd (Finset.mem_univ i) h

private lemma ggkbBidiag_apply_ne {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (i : Fin (k + 1)) (j : Fin k)
    (h1 : i.1 ≠ j.1) (h2 : i.1 ≠ j.1 + 1) : ggkbBidiag A M 1 b k i j = 0 := by
  rw [ggkbBidiag_def, Matrix.lsqrBidiagMatrix_def, Matrix.of_apply]
  split_ifs; exacts [Matrix.lowerBidiag_apply_ne _ _ ⟨h1, h2⟩, absurd (by omega) h2, rfl]

private lemma ggkbBidiag_apply_succ {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (j : Fin k) :
    ggkbBidiag A M 1 b k j.succ j = ggkbBeta A M 1 b (j.1 + 1) := by
  rw [ggkbBidiag_def, Matrix.lsqrBidiagMatrix_def, Matrix.of_apply]
  split_ifs with hr hlast
  · exact Matrix.lowerBidiag_apply_of_eq_add_one _ _ rfl
  · exact congrArg (ggkbBeta A M 1 b) hlast.symm
  · exfalso; simp only [Fin.val_succ] at hr; omega

private lemma mInner_symm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm)
    (v w : Fin n → ℝ) : mInner M v w = mInner M w v := by
  calc mInner M v w = dotProduct w (Mᵀ *ᵥ v) := (Matrix.dotProduct_transpose_mulVec M w v).symm
    _ = mInner M w v := by rw [hM.eq]; rfl

private lemma mInner_sub_left {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (u v w : Fin n → ℝ) :
    mInner M (u - v) w = mInner M u w - mInner M v w := by simp [mInner_def, sub_dotProduct]

private lemma mInner_add_right {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (u v w : Fin n → ℝ) :
    mInner M u (v + w) = mInner M u v + mInner M u w := by
  simp [mInner_def, Matrix.mulVec_add, dotProduct_add]

private lemma mul_mul_pinv_eq {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) :
    M * (M * M.pinv) = M := by
  have hP : (M * M.pinv)ᵀ = M * M.pinv := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using (Matrix.isHermitian_mul_pinv M).eq
  have hMpT : M.pinvᵀ = M.pinv := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.pinv_conjTranspose M).symm.trans (congrArg Matrix.pinv hM.eq)
  have hcomm : M.pinv * M = M * M.pinv := by rw [← hP, Matrix.transpose_mul, hM.eq, hMpT]
  rw [← hcomm, ← Matrix.mul_assoc, Matrix.mul_pinv_mul_self]

private lemma dotProduct_A_mulVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) {v : Fin n → ℝ}
    (hv : v ∈ LinearMap.range M.mulVecLin) (u : Fin m → ℝ) :
    dotProduct (A *ᵥ v) u = mInner M v (M.pinv *ᵥ (Aᵀ *ᵥ u)) := by
  rcases hv with ⟨z, rfl⟩
  have hM_mul : ∀ w : Fin n → ℝ, dotProduct (M *ᵥ z) w = dotProduct z (M *ᵥ w) := fun w ↦ by
    rw [dotProduct_comm, ← Matrix.dotProduct_transpose_mulVec M w z, hM.eq, dotProduct_comm]
  calc dotProduct (A *ᵥ (M *ᵥ z)) u = dotProduct (M *ᵥ z) (Aᵀ *ᵥ u) := by
        rw [dotProduct_comm, ← Matrix.dotProduct_transpose_mulVec A (M *ᵥ z) u, dotProduct_comm]
    _ = dotProduct z ((M * (M * M.pinv)) *ᵥ (Aᵀ *ᵥ u)) := by rw [hM_mul, mul_mul_pinv_eq hM]
    _ = mInner M (M *ᵥ z) (M.pinv *ᵥ (Aᵀ *ᵥ u)) := by
        rw [← Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hM_mul]; rfl

private lemma mInner_self_eq_mNorm_sq {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ}
    (hG : G.PosSemidef) (w : Fin d → ℝ) : mInner G w w = mNorm G w ^ 2 := by
  rw [mNorm_def, Real.sq_sqrt
    (by simpa [mInner_def, star_trivial] using hG.dotProduct_mulVec_nonneg w)]

private lemma eq_zero_of_mNorm_eq_zero_of_mem_range_local {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) {v : Fin n → ℝ} (hv : v ∈ LinearMap.range M.mulVecLin)
    (hnorm : mNorm M v = 0) : v = 0 := by
  rcases hv with ⟨z, rfl⟩
  have hnn : 0 ≤ dotProduct (M *ᵥ z) (M *ᵥ (M *ᵥ z)) := by
    simpa [star_trivial] using hM.dotProduct_mulVec_nonneg (M.mulVecLin z)
  have hsq : star (M *ᵥ z) ⬝ᵥ M *ᵥ (M *ᵥ z) = 0 := by
    change mNorm M (M *ᵥ z) = 0 at hnorm
    rw [mNorm_def, mInner_def, Real.sqrt_eq_zero hnn] at hnorm; simpa [star_trivial] using hnorm
  have hMz : M *ᵥ (M *ᵥ z) = 0 := (Matrix.PosSemidef.dotProduct_mulVec_zero_iff hM).mp hsq
  change M *ᵥ z = 0
  exact dotProduct_self_eq_zero.mp (by
    rw [← Matrix.dotProduct_transpose_mulVec M z (M *ᵥ z), hM.isHermitian.isSymm.eq, hMz,
      dotProduct_zero])

private lemma ggkb_orthog_ind {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef) (b : Fin m → ℝ) : ∀ N : ℕ,
    ((∀ j ≤ N, ggkbBeta A M 1 b j ≠ 0) → (∀ j < N, ggkbAlpha A M 1 b j ≠ 0) →
      ∀ i ≤ N, ∀ j ≤ i, ggkbU A M 1 b i ⬝ᵥ ggkbU A M 1 b j = if i = j then 1 else 0) ∧
    ((∀ j ≤ N, ggkbBeta A M 1 b j ≠ 0 ∧ ggkbAlpha A M 1 b j ≠ 0) →
      ∀ i ≤ N, ∀ j ≤ i,
        mInner M (ggkbV A M 1 b i) (ggkbV A M 1 b j) = if i = j then 1 else 0) := by
  have hMs := hM.isHermitian.isSymm
  have hU_self : ∀ i, ggkbBeta A M 1 b i ≠ 0 →
      ggkbU A M 1 b i ⬝ᵥ ggkbU A M 1 b i = 1 := fun i hβ ↦ by
    have hdot_sq : ∀ w : Fin m → ℝ, w ⬝ᵥ w = mNorm 1 w ^ 2 := fun w ↦ by
      simpa [mInner_def, Matrix.one_mulVec] using
        mInner_self_eq_mNorm_sq Matrix.PosSemidef.one w
    cases i with
    | zero =>
      rw [ggkbBeta_zero] at hβ; rw [ggkbU_zero]; split_ifs
      · contradiction
      · rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, hdot_sq]; field_simp [hβ]
    | succ r =>
      rw [ggkbU_succ]; dsimp only; split_ifs
      · contradiction
      · rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, hdot_sq, ← ggkbBeta_succ]
        field_simp [hβ]
  have hV_self : ∀ i, ggkbAlpha A M 1 b i ≠ 0 →
      mInner M (ggkbV A M 1 b i) (ggkbV A M 1 b i) = 1 := fun i hα ↦ by
    cases i with
    | zero =>
      rw [ggkbAlpha_zero] at hα; rw [ggkbV_zero]; dsimp only; split_ifs
      · contradiction
      · rw [mInner_smul_left, mInner_smul_right, mInner_self_eq_mNorm_sq hM]
        simp only [Matrix.one_mulVec] at hα ⊢; field_simp [hα]
    | succ r =>
      rw [ggkbV_succ]; dsimp only; split_ifs
      · contradiction
      · rw [mInner_smul_left, mInner_smul_right, mInner_self_eq_mNorm_sq hM,
          ← ggkbAlpha_succ]; field_simp [hα]
  obtain ⟨_, hstep⟩ := ggkb_step_relations hM Matrix.PosDef.one b
  have hstep' : ∀ i : ℕ, A *ᵥ ggkbV A M 1 b i = ggkbAlpha A M 1 b i • ggkbU A M 1 b i +
        ggkbBeta A M 1 b (i + 1) • ggkbU A M 1 b (i + 1) ∧
      M.pinv *ᵥ (Aᵀ *ᵥ ggkbU A M 1 b i) =
        (if i = 0 then 0 else ggkbBeta A M 1 b i • ggkbV A M 1 b (i - 1)) +
          ggkbAlpha A M 1 b i • ggkbV A M 1 b i := fun i ↦ by
    have hs := hstep i; rwa [Matrix.one_mulVec] at hs
  intro N; induction N with
  | zero =>
    refine ⟨fun hβ _ i hi j hj ↦ ?_, fun hβα i hi j hj ↦ ?_⟩
    · obtain rfl : i = 0 := by omega
      obtain rfl : j = 0 := by omega
      simpa using hU_self 0 (hβ 0 le_rfl)
    · obtain rfl : i = 0 := by omega
      obtain rfl : j = 0 := by omega
      simpa using hV_self 0 (hβα 0 le_rfl).2
  | succ N ih =>
    have hU_succ : (∀ j ≤ N + 1, ggkbBeta A M 1 b j ≠ 0) →
        (∀ j < N + 1, ggkbAlpha A M 1 b j ≠ 0) →
        ∀ i ≤ N + 1, ∀ j ≤ i, ggkbU A M 1 b i ⬝ᵥ ggkbU A M 1 b j = if i = j then 1 else 0 := by
      intro hβ hα i hi j hj; by_cases hiN : i ≤ N
      · exact ih.1 (fun t ht ↦ hβ t (by omega)) (fun t ht ↦ hα t (by omega)) i hiN j hj
      · obtain rfl : i = N + 1 := by omega
        by_cases hjN : j = N + 1
        · subst hjN; simpa using hU_self _ (hβ _ le_rfl)
        · have hu_eq : ggkbU A M 1 b (N + 1) = (ggkbBeta A M 1 b (N + 1))⁻¹ •
              (A *ᵥ ggkbV A M 1 b N - ggkbAlpha A M 1 b N • ggkbU A M 1 b N) := by
            rw [← eq_sub_of_add_eq' (hstep' N).1.symm, inv_smul_smul₀ (hβ _ le_rfl)]
          have hV_ih := ih.2 (fun t ht ↦ ⟨hβ t (by omega), hα t (by omega)⟩)
          have hU_ih := ih.1 (fun t ht ↦ hβ t (by omega)) (fun t ht ↦ hα t (by omega))
          rw [hu_eq, smul_dotProduct, sub_dotProduct, smul_dotProduct,
            dotProduct_A_mulVec A hMs (ggkb_mem_range hM 1 b N).1, (hstep' j).2,
            mInner_add_right]
          conv_rhs => rw [ite_eq_right_iff.mpr fun (h : N + 1 = j) ↦ absurd h (by omega)]
          split_ifs with hj0
          · subst hj0; rw [mInner_zero_right, zero_add, mInner_smul_right,
              hV_ih N le_rfl 0 (Nat.zero_le N), hU_ih N le_rfl 0 (Nat.zero_le N)]
            split_ifs with hN0 <;> [subst hN0; skip] <;> simp
          · rw [mInner_smul_right, mInner_smul_right, hV_ih N le_rfl (j - 1) (by omega)]
            by_cases hNj : j = N
            · subst hNj; rw [hV_ih j le_rfl j le_rfl, hU_ih j le_rfl j le_rfl]
              simp [show j ≠ j - 1 by omega]
            · rw [hV_ih N le_rfl j (by omega), hU_ih N le_rfl j (by omega)]
              simp [show N ≠ j - 1 by omega, Ne.symm hNj]
    refine ⟨hU_succ, fun hβα i hi j hj ↦ ?_⟩; by_cases hiN : i ≤ N
    · exact ih.2 (fun t ht ↦ hβα t (by omega)) i hiN j hj
    · obtain rfl : i = N + 1 := by omega
      by_cases hjN : j = N + 1
      · subst hjN; simpa using hV_self _ (hβα _ le_rfl).2
      · have hj_le : j ≤ N := by omega
        have hv_eq : ggkbV A M 1 b (N + 1) = (ggkbAlpha A M 1 b (N + 1))⁻¹ •
            (M.pinv *ᵥ (Aᵀ *ᵥ ggkbU A M 1 b (N + 1)) -
              ggkbBeta A M 1 b (N + 1) • ggkbV A M 1 b N) := by
          have hs2 := (hstep' (N + 1)).2
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hs2
          rw [← eq_sub_of_add_eq' hs2.symm, inv_smul_smul₀ (hβα _ le_rfl).2]
        have hU_full := hU_succ (fun t ht ↦ (hβα t ht).1) (fun t ht ↦ (hβα t (by omega)).2)
        have hV_ih := ih.2 (fun t ht ↦ hβα t (by omega))
        rw [hv_eq, mInner_smul_left, mInner_sub_left, mInner_symm hMs,
          ← dotProduct_A_mulVec A hMs (ggkb_mem_range hM 1 b j).1,
          dotProduct_comm _ (ggkbU A M 1 b (N + 1)), (hstep' j).1, dotProduct_add,
          dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, mInner_smul_left]
        conv_rhs => rw [ite_eq_right_iff.mpr fun (h : N + 1 = j) ↦ absurd h (by omega)]
        have hU_j := hU_full (N + 1) le_rfl j (by omega)
        have hU_j1 := hU_full (N + 1) le_rfl (j + 1) (by omega)
        simp only [show N + 1 ≠ j by omega, ↓reduceIte] at hU_j; rw [hU_j, mul_zero, zero_add]
        by_cases hjN0 : j = N
        · subst hjN0; have hV1 := hV_ih j le_rfl j le_rfl
          simp only [↓reduceIte] at hU_j1 hV1; rw [hU_j1, hV1, mul_one, sub_self, mul_zero]
        · simp only [show N + 1 ≠ j + 1 by omega, ↓reduceIte] at hU_j1
          have hV1 := hV_ih N le_rfl j hj_le; simp only [show N ≠ j by omega, ↓reduceIte] at hV1
          rw [hU_j1, hV1, mul_zero, mul_zero, sub_zero, mul_zero]

private lemma ggkbUMat_transpose_mul_self_of_beta {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef) (b : Fin m → ℝ)
    (hβ : ∀ j < k, ggkbBeta A M 1 b j ≠ 0) (hα : ∀ j, j + 1 < k → ggkbAlpha A M 1 b j ≠ 0) :
    (ggkbUMat A M 1 b k)ᵀ * ggkbUMat A M 1 b k = 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · ext i; exact i.elim0
  · have horth := (ggkb_orthog_ind hM b (k - 1)).1
      (fun j hj ↦ hβ j (by omega)) (fun j hj ↦ hα j (by omega))
    ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
    change (ggkbU A M 1 b i.1) ⬝ᵥ (ggkbU A M 1 b j.1) = if i = j then 1 else 0
    rcases le_or_gt j.1 i.1 with hij | hij
    · rw [horth i.1 (by omega) j.1 hij]; simp [Fin.ext_iff]
    · rw [dotProduct_comm, horth j.1 (by omega) i.1 hij.le]; simp [Fin.ext_iff, eq_comm]

private lemma bidiag_eigen_eq_zero_of_first_zero {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {M : Matrix (Fin n) (Fin n) ℝ} (b : Fin m → ℝ)
    (hk_nb : ∀ j < k, ggkbAlpha A M 1 b j ≠ 0 ∧ ggkbBeta A M 1 b j ≠ 0)
    {μ : ℝ} {c : Fin k → ℝ} {d : Fin (k + 1) → ℝ}
    (hBc : ggkbBidiag A M 1 b k *ᵥ c = μ • d)
    (hBtd : (ggkbBidiag A M 1 b k)ᵀ *ᵥ d = μ • c) (hd0 : d 0 = 0) : c = 0 := by
  have hdiag : ∀ j : Fin k, ggkbBidiag A M 1 b k j.castSucc j = ggkbAlpha A M 1 b j.1 := fun j ↦
    by rw [ggkbBidiag_def, Matrix.lsqrBidiagMatrix_apply_castSucc, Matrix.lowerBidiag_apply_self]
  have hstep_cd : ∀ r : ℕ, ∀ hr : r < k, d ⟨r, Nat.lt_succ_of_lt hr⟩ = 0 ∧ c ⟨r, hr⟩ = 0 := by
    intro r; induction r with
    | zero =>
      intro hr; refine ⟨hd0, ?_⟩
      have h0 := congrFun hBc ⟨0, Nat.lt_succ_of_lt hr⟩
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h0
      rw [Finset.sum_eq_single ⟨0, hr⟩ (fun s _ hs ↦ by
        rw [ggkbBidiag_apply_ne _ _ _ ⟨0, Nat.lt_succ_of_lt hr⟩ s
          (fun h ↦ hs (Fin.ext h.symm)) (by simp), zero_mul])
        (fun h ↦ absurd (Finset.mem_univ _) h)] at h0
      rw [show (⟨0, Nat.lt_succ_of_lt hr⟩ : Fin (k + 1)) = (⟨0, hr⟩ : Fin k).castSucc from rfl,
        hdiag ⟨0, hr⟩, show (⟨0, hr⟩ : Fin k).castSucc = 0 from rfl, hd0, mul_zero] at h0
      exact mul_eq_zero.mp h0 |>.resolve_left (hk_nb 0 hr).1
    | succ r ih =>
      intro hr; obtain ⟨hdr, hcr⟩ := ih (Nat.lt_of_succ_lt hr)
      let rf : Fin k := ⟨r, Nat.lt_of_succ_lt hr⟩
      have hdt := congrFun hBtd rf
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hdt
      have hne : rf.succ ≠ rf.castSucc := fun h ↦ by have := congrArg Fin.val h; simp at this
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ rf.castSucc), Finset.sum_eq_single rf.succ
        (fun s hs hns ↦ by
          rw [Matrix.transpose_apply, ggkbBidiag_apply_ne _ _ _ s rf
            (fun h ↦ (Finset.mem_erase.mp hs).1 (Fin.ext h)) (fun h ↦ hns (Fin.ext h)), zero_mul])
        (fun h ↦ absurd (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ rf.succ⟩) h),
        Matrix.transpose_apply, Matrix.transpose_apply, ggkbBidiag_apply_succ,
        show d rf.castSucc = 0 from hdr, mul_zero, zero_add, hcr, mul_zero] at hdt
      have hdr1 : d ⟨r + 1, Nat.lt_succ_of_lt hr⟩ = 0 :=
        mul_eq_zero.mp hdt |>.resolve_left (hk_nb (r + 1) hr).2
      refine ⟨hdr1, ?_⟩; let r1f : Fin k := ⟨r + 1, hr⟩
      have hbr := congrFun hBc r1f.castSucc
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hbr
      have hne2 : r1f ≠ rf := fun h ↦ by have := congrArg Fin.val h; simp [rf, r1f] at this
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ rf), Finset.sum_eq_single r1f
        (fun s hs hns ↦ by
          rw [ggkbBidiag_apply_ne _ _ _ r1f.castSucc s (fun h ↦ hns (Fin.ext h.symm))
            (fun h ↦ (Finset.mem_erase.mp hs).1 (Fin.ext (by dsimp [rf, r1f] at h ⊢; omega))),
            zero_mul])
        (fun h ↦ absurd (Finset.mem_erase.mpr ⟨hne2, Finset.mem_univ r1f⟩) h),
        hcr, mul_zero, zero_add, hdiag r1f, show d r1f.castSucc = 0 from hdr1, mul_zero] at hbr
      exact mul_eq_zero.mp hbr |>.resolve_left (hk_nb (r + 1) hr).1
  ext r; exact (hstep_cd r.1 r.2).2

/-- **Theorem 5.3 (`\label{thm:gsvd_exact}`)**: at any `gGKB` termination step $k$
(`∀ j < k, α_j ≠ 0 ∧ β_j ≠ 0` and `α_k * β_k = 0`), all $k$ Ritz values satisfy
$0 < \theta_i \le 1$ and are strictly decreasing (`StrictAnti θ`), every approximate GSVD tuple
$(\theta_i, \bar{s}_i, \bar{p}_{A,i}, \bar{x}_i)$ satisfies the exact GSVD equations and unit
normalizations, $i \mapsto \theta_i^2$ bijects onto the active positive eigenvalues of
$A M^\dag A^\top$ with nonzero projection of $b$, and for any `0 < tol`,
`ggkbGSVDApproxList` returns all $k$ exact GSVD components. -/
theorem ggkbGSVD_exact_at_termination {m n p k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin p) (Fin n) ℝ) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M = Aᵀ * A + Lᵀ * L) (b : Fin m → ℝ)
    (hk_nb : ∀ j < k, ggkbAlpha A M 1 b j ≠ 0 ∧ ggkbBeta A M 1 b j ≠ 0)
    (hk_term : ggkbAlpha A M 1 b k * ggkbBeta A M 1 b k = 0)
    {Y_k : Matrix (Fin (k + 1)) (Fin k) ℝ} {H_k : Matrix (Fin k) (Fin k) ℝ}
    {θ : Fin k → ℝ} (hB : ggkbBidiag A M 1 b k = Y_k * Matrix.diagonal θ * H_kᵀ)
    (hY : Y_kᵀ * Y_k = 1) (hH : H_kᵀ * H_k = 1)
    (hθ_nn : ∀ i : Fin k, 0 ≤ θ i) (hθ_anti : Antitone θ) (tol : ℝ) (htol : 0 < tol) :
    let actSet : Set ℝ :=
      {μ : ℝ | 0 < μ ∧ ∃ u : Fin m → ℝ, (A * M.pinv * Aᵀ) *ᵥ u = μ • u ∧ u ⬝ᵥ b ≠ 0}
    (∀ i : Fin k, 0 < θ i ∧ θ i ≤ 1 ∧
      A *ᵥ approxGSVDX A M b H_k i = θ i • approxGSVDPA A M b Y_k i ∧
      approxGSVDS θ i ^ 2 • ((Aᵀ * A) *ᵥ approxGSVDX A M b H_k i) =
        θ i ^ 2 • ((Lᵀ * L) *ᵥ approxGSVDX A M b H_k i) ∧
      ‖WithLp.toLp 2 (approxGSVDPA A M b Y_k i)‖ = 1 ∧
      mNorm M (approxGSVDX A M b H_k i) = 1 ∧
      (A * M.pinv * Aᵀ) *ᵥ approxGSVDPA A M b Y_k i = (θ i ^ 2) • approxGSVDPA A M b Y_k i ∧
      approxGSVDPA A M b Y_k i ⬝ᵥ b ≠ 0) ∧
    (∀ i j : Fin k,
      approxGSVDPA A M b Y_k i ⬝ᵥ approxGSVDPA A M b Y_k j = if i = j then 1 else 0) ∧
    (∀ i j : Fin k,
      mInner M (approxGSVDX A M b H_k i) (approxGSVDX A M b H_k j) = if i = j then 1 else 0) ∧
    StrictAnti θ ∧
    Set.BijOn (fun i : Fin k ↦ θ i ^ 2) Set.univ actSet ∧
    actSet.Finite ∧ actSet.ncard = k ∧
    (ggkbGSVDApproxList A M b Y_k H_k θ tol).length = k ∧
    (∀ t ∈ ggkbGSVDApproxList A M b Y_k H_k θ tol,
      0 < t.1 ∧ t.1 ≤ 1 ∧
      A *ᵥ t.2.2.2 = t.1 • t.2.2.1 ∧
      t.2.1 ^ 2 • ((Aᵀ * A) *ᵥ t.2.2.2) = t.1 ^ 2 • ((Lᵀ * L) *ᵥ t.2.2.2) ∧
      ‖WithLp.toLp 2 t.2.2.1‖ = 1 ∧ mNorm M t.2.2.2 = 1 ∧
      (A * M.pinv * Aᵀ) *ᵥ t.2.2.1 = (t.1 ^ 2) • t.2.2.1 ∧ t.2.2.1 ⬝ᵥ b ≠ 0) := by
  intro actSet
  have hM_psd : M.PosSemidef := hM ▸ (gram_stack_posSemidef_and_rank A L).2.1
  have hB_cols := fun i ↦ bidiag_svd_cols hB hY hH i
  have hBh : ∀ i : Fin k, ggkbBidiag A M 1 b k *ᵥ (fun r ↦ H_k r i) = θ i • (fun r ↦ Y_k r i) :=
    fun i ↦ (hB_cols i).1
  have hBty : ∀ i : Fin k,
      (ggkbBidiag A M 1 b k)ᵀ *ᵥ (fun r ↦ Y_k r i) = θ i • (fun r ↦ H_k r i) :=
    fun i ↦ (hB_cols i).2
  have hθ_pos : ∀ i : Fin k, 0 < θ i := fun i ↦ by
    refine lt_of_le_of_ne (hθ_nn i) (Ne.symm fun h0 ↦ ?_)
    let L_k := Matrix.lowerBidiag (fun j : Fin k ↦ ggkbAlpha A M 1 b j.1)
      (fun j : Fin (k - 1) ↦ ggkbBeta A M 1 b (j.1 + 1))
    have hL_mul : L_k *ᵥ (fun r ↦ H_k r i) = 0 := by
      ext r; simpa [L_k, ggkbBidiag_def, Matrix.mulVec, dotProduct] using
        congrFun (show ggkbBidiag A M 1 b k *ᵥ (fun r ↦ H_k r i) = 0 by rw [hBh i, h0, zero_smul])
          r.castSucc
    have hL_unit : IsUnit L_k :=
      Matrix.isUnit_lowerBidiag_iff.mpr (fun j ↦ isUnit_iff_ne_zero.mpr (hk_nb j.1 j.2).1)
    rcases hL_unit with ⟨u, hu⟩
    have hh0 : (fun r ↦ H_k r i) = 0 := by
      have h1 := congrArg ((↑u⁻¹ : Matrix (Fin k) (Fin k) ℝ) *ᵥ ·) hL_mul
      rwa [Matrix.mulVec_mulVec, ← hu, Units.inv_mul, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    have hdot := col_dotProduct hH i i; simp only [hh0, dotProduct_zero, ↓reduceIte] at hdot
    exact zero_ne_one hdot
  have hY_last : ggkbBeta A M 1 b k = 0 → ∀ i : Fin k, Y_k (Fin.last k) i = 0 := fun hβ i ↦ by
    have hrow := congrFun (hBh i) (Fin.last k)
    simp only [Matrix.mulVec, dotProduct, ggkbBidiag_def, Matrix.lsqrBidiagMatrix_apply_last,
      hβ, ite_self, zero_mul, Finset.sum_const_zero, Pi.smul_apply, smul_eq_mul] at hrow
    exact mul_eq_zero.mp hrow.symm |>.resolve_left (hθ_pos i).ne'
  have hp_cast_eq : ggkbBeta A M 1 b k = 0 → ∀ i : Fin k,
      approxGSVDPA A M b Y_k i = ggkbUMat A M 1 b k *ᵥ (fun r : Fin k ↦ Y_k r.castSucc i) :=
    fun hβk s ↦ by
      ext r; rw [approxGSVDPA_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
      simp [hY_last hβk s, ggkbUMat_apply]
  have hUk_gram : ggkbBeta A M 1 b k = 0 → (ggkbUMat A M 1 b k)ᵀ * ggkbUMat A M 1 b k = 1 :=
    fun _ ↦ ggkbUMat_transpose_mul_self_of_beta hM_psd b (fun t ht ↦ (hk_nb t ht).2)
      (fun t ht ↦ (hk_nb t (by omega)).1)
  have hUk1_gram : ggkbBeta A M 1 b k ≠ 0 →
      (ggkbUMat A M 1 b (k + 1))ᵀ * ggkbUMat A M 1 b (k + 1) = 1 := fun hβk ↦
    ggkbUMat_transpose_mul_self_of_beta hM_psd b (k := k + 1)
      (fun t ht ↦ if h : t < k then (hk_nb t h).2 else (show t = k by omega) ▸ hβk)
      (fun t ht ↦ (hk_nb t (by omega)).1)
  have hp_orth : ∀ i j : Fin k,
      approxGSVDPA A M b Y_k i ⬝ᵥ approxGSVDPA A M b Y_k j = if i = j then 1 else 0 := by
    intro i j; by_cases hβk : ggkbBeta A M 1 b k = 0
    · rw [hp_cast_eq hβk i, hp_cast_eq hβk j, dotProduct_comm, ← Matrix.dotProduct_transpose_mulVec,
        Matrix.mulVec_mulVec, hUk_gram hβk, Matrix.one_mulVec]
      have hy_full := col_dotProduct hY i j
      rw [dotProduct, Fin.sum_univ_castSucc, hY_last hβk i, hY_last hβk j, mul_zero, add_zero]
        at hy_full
      simpa [dotProduct, dotProduct_comm] using hy_full
    · rw [approxGSVDPA_def, approxGSVDPA_def, dotProduct_comm, ← Matrix.dotProduct_transpose_mulVec,
        Matrix.mulVec_mulVec, hUk1_gram hβk, Matrix.one_mulVec, col_dotProduct hY i j]
  have hx_orth : ∀ i j : Fin k,
      mInner M (approxGSVDX A M b H_k i) (approxGSVDX A M b H_k j) = if i = j then 1 else 0 := by
    intro i j
    have hVk := (ggkb_orthonormal_and_krylov hM_psd Matrix.PosDef.one b hk_nb).1
    rw [approxGSVDX_def, approxGSVDX_def, mInner_def, dotProduct_comm,
      ← Matrix.dotProduct_transpose_mulVec (ggkbVMat A M 1 b k), Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, hVk, Matrix.one_mulVec, col_dotProduct hH i j]
  have hθ_le : ∀ i : Fin k, θ i ≤ 1 := fun i ↦ by
    have hAx := sub_eq_zero.mp (sve_approx_residuals hM_psd b hB hY hH i).1
    have hsq1 : (A *ᵥ approxGSVDX A M b H_k i) ⬝ᵥ (A *ᵥ approxGSVDX A M b H_k i) = θ i ^ 2 := by
      have hp1 : approxGSVDPA A M b Y_k i ⬝ᵥ approxGSVDPA A M b Y_k i = 1 := by
        simpa using hp_orth i i
      rw [hAx, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, hp1]; ring
    have hL_psd : (Lᵀ * L).PosSemidef := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_conjTranspose_mul_self L
    have hL_nn : 0 ≤ approxGSVDX A M b H_k i ⬝ᵥ ((Lᵀ * L) *ᵥ approxGSVDX A M b H_k i) := by
      simpa [star_trivial] using hL_psd.dotProduct_mulVec_nonneg (approxGSVDX A M b H_k i)
    have hM_one : approxGSVDX A M b H_k i ⬝ᵥ (M *ᵥ approxGSVDX A M b H_k i) = 1 := by
      simpa [mInner_def] using hx_orth i i
    have hdotA : (A *ᵥ approxGSVDX A M b H_k i) ⬝ᵥ (A *ᵥ approxGSVDX A M b H_k i) =
        approxGSVDX A M b H_k i ⬝ᵥ ((Aᵀ * A) *ᵥ approxGSVDX A M b H_k i) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec, dotProduct_comm]
    have hsplit : approxGSVDX A M b H_k i ⬝ᵥ (M *ᵥ approxGSVDX A M b H_k i) =
        approxGSVDX A M b H_k i ⬝ᵥ ((Aᵀ * A) *ᵥ approxGSVDX A M b H_k i) +
          approxGSVDX A M b H_k i ⬝ᵥ ((Lᵀ * L) *ᵥ approxGSVDX A M b H_k i) := by
      rw [hM, Matrix.add_mulVec, dotProduct_add]
    nlinarith [hθ_pos i]
  have hY0_ne : ∀ i : Fin k, Y_k ⟨0, Nat.zero_lt_succ k⟩ i ≠ 0 := fun i h0 ↦ by
    have hh := bidiag_eigen_eq_zero_of_first_zero b hk_nb (hBh i) (hBty i) h0
    have hdot : (fun r ↦ H_k r i) ⬝ᵥ (fun r ↦ H_k r i) = 1 := by
      simpa using col_dotProduct hH i i
    rw [hh, dotProduct_zero] at hdot; exact zero_ne_one hdot
  have hθ_strict : StrictAnti θ := by
    refine hθ_anti.strictAnti_of_injective fun i j hij ↦ ?_; by_contra hne
    let c : Fin k → ℝ := Y_k ⟨0, Nat.zero_lt_succ k⟩ j • (fun r ↦ H_k r i) -
      Y_k ⟨0, Nat.zero_lt_succ k⟩ i • (fun r ↦ H_k r j)
    let d : Fin (k + 1) → ℝ := Y_k ⟨0, Nat.zero_lt_succ k⟩ j • (fun r ↦ Y_k r i) -
      Y_k ⟨0, Nat.zero_lt_succ k⟩ i • (fun r ↦ Y_k r j)
    have hc0 : c = 0 :=
      bidiag_eigen_eq_zero_of_first_zero (μ := θ j) (c := c) (d := d) b hk_nb
        (by ext r; dsimp only [c, d]; rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul,
          hBh i, hBh j, hij]; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring)
        (by ext r; dsimp only [c, d]; rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul,
          hBty i, hBty j, hij]; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring)
        (by dsimp [d]; ring)
    have hdot : c ⬝ᵥ (fun r ↦ H_k r i) = 0 := by rw [hc0, zero_dotProduct]
    have hHii : (fun r ↦ H_k r i) ⬝ᵥ (fun r ↦ H_k r i) = 1 := by
      simpa using col_dotProduct hH i i
    have hHji : (fun r ↦ H_k r j) ⬝ᵥ (fun r ↦ H_k r i) = 0 := by
      rw [col_dotProduct hH j i]; exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne
    simp only [c, sub_dotProduct, smul_dotProduct, smul_eq_mul, hHii, hHji, mul_one, mul_zero,
      sub_zero] at hdot; exact hY0_ne j hdot
  have hcomp_exact : ∀ i : Fin k, 0 < θ i ∧ θ i ≤ 1 ∧
      A *ᵥ approxGSVDX A M b H_k i = θ i • approxGSVDPA A M b Y_k i ∧
      approxGSVDS θ i ^ 2 • ((Aᵀ * A) *ᵥ approxGSVDX A M b H_k i) =
        θ i ^ 2 • ((Lᵀ * L) *ᵥ approxGSVDX A M b H_k i) ∧
      ‖WithLp.toLp 2 (approxGSVDPA A M b Y_k i)‖ = 1 ∧ mNorm M (approxGSVDX A M b H_k i) = 1 ∧
      (A * M.pinv * Aᵀ) *ᵥ approxGSVDPA A M b Y_k i = (θ i ^ 2) • approxGSVDPA A M b Y_k i ∧
      approxGSVDPA A M b Y_k i ⬝ᵥ b ≠ 0 := fun i ↦ by
    obtain ⟨hSVE1, hSVE2⟩ := sve_approx_residuals hM_psd b hB hY hH i
    have hAx := sub_eq_zero.mp hSVE1
    have hres := gsvd_approx_residual L hM b hB hY hH (fun j ↦ ⟨hθ_pos j, hθ_le j⟩) i
    rw [hk_term, zero_mul, zero_smul, sub_eq_zero] at hres
    have hαY : ggkbAlpha A M 1 b k * Y_k (Fin.last k) i = 0 := by
      rcases mul_eq_zero.mp hk_term with hα0 | hβ0
      exacts [by rw [hα0, zero_mul], by rw [hY_last hβ0 i, mul_zero]]
    rw [hαY, zero_smul, sub_eq_zero, inducedOpAdjointVec_def, Matrix.one_mulVec] at hSVE2
    have heig : (A * M.pinv * Aᵀ) *ᵥ approxGSVDPA A M b Y_k i =
        (θ i ^ 2) • approxGSVDPA A M b Y_k i := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hSVE2, Matrix.mulVec_smul, hAx,
        smul_smul, ← sq]
    have hnormP : ‖WithLp.toLp 2 (approxGSVDPA A M b Y_k i)‖ = 1 := by
      have hsq : ‖WithLp.toLp 2 (approxGSVDPA A M b Y_k i)‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]; simpa [dotProduct, sq] using hp_orth i i
      nlinarith [norm_nonneg (WithLp.toLp 2 (approxGSVDPA A M b Y_k i))]
    have hnormX : mNorm M (approxGSVDX A M b H_k i) = 1 := by
      rw [mNorm_def, show mInner M (approxGSVDX A M b H_k i) (approxGSVDX A M b H_k i) = 1 by
        simpa using hx_orth i i, Real.sqrt_one]
    have hdot_b : approxGSVDPA A M b Y_k i ⬝ᵥ b ≠ 0 := by
      have hb_eq := (ggkb_step_relations (A := A) hM_psd Matrix.PosDef.one b).1
      have hβ0 : ggkbBeta A M 1 b 0 ≠ 0 := (hk_nb 0 (Nat.lt_of_le_of_lt (Nat.zero_le i.1) i.2)).2
      have hU_dot0 : ∀ {s : ℕ} (hs : 0 < s) (hUs : (ggkbUMat A M 1 b s)ᵀ * ggkbUMat A M 1 b s = 1)
          (v : Fin s → ℝ), (ggkbUMat A M 1 b s *ᵥ v) ⬝ᵥ ggkbU A M 1 b 0 = v ⟨0, hs⟩ := by
        intro s hs hUs v
        have hsing : ggkbUMat A M 1 b s *ᵥ Pi.single ⟨0, hs⟩ 1 = ggkbU A M 1 b 0 :=
          ggkbUMat_mulVec_single A M b ⟨0, hs⟩
        rw [← hsing, dotProduct_comm, ← Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec,
          hUs, Matrix.one_mulVec, dotProduct, Finset.sum_eq_single ⟨0, hs⟩
            (fun t _ ht ↦ by simp [Pi.single_eq_of_ne ht]) (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp
      have hpu0 : approxGSVDPA A M b Y_k i ⬝ᵥ ggkbU A M 1 b 0 = Y_k ⟨0, Nat.zero_lt_succ k⟩ i := by
        by_cases hβk : ggkbBeta A M 1 b k = 0
        · rw [hp_cast_eq hβk i, hU_dot0 (Nat.lt_of_le_of_lt (Nat.zero_le i.1) i.2) (hUk_gram hβk)]
          rfl
        · rw [approxGSVDPA_def, hU_dot0 (Nat.zero_lt_succ k) (hUk1_gram hβk)]
      rw [show approxGSVDPA A M b Y_k i ⬝ᵥ b =
          approxGSVDPA A M b Y_k i ⬝ᵥ (ggkbBeta A M 1 b 0 • ggkbU A M 1 b 0) by rw [hb_eq],
        dotProduct_smul, smul_eq_mul, hpu0]
      exact mul_ne_zero hβ0 (hY0_ne i)
    exact ⟨hθ_pos i, hθ_le i, hAx, hres, hnormP, hnormX, heig, hdot_b⟩
  have hS_symm : (A * M.pinv * Aᵀ)ᵀ = A * M.pinv * Aᵀ := by
    have hMp : M.pinvᵀ = M.pinv := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.pinv_conjTranspose M).symm.trans (congrArg Matrix.pinv hM_psd.isHermitian.isSymm.eq)
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hMp,
      Matrix.mul_assoc]
  have hbij : Set.BijOn (fun i : Fin k ↦ θ i ^ 2) Set.univ actSet := by
    refine ⟨fun i _ ↦ ⟨sq_pos_of_pos (hθ_pos i), approxGSVDPA A M b Y_k i,
        (hcomp_exact i).2.2.2.2.2.2.1, (hcomp_exact i).2.2.2.2.2.2.2⟩,
      fun i _ j _ hij ↦ hθ_strict.injective (by nlinarith [hθ_pos i, hθ_pos j]), fun μ hμ ↦ ?_⟩
    rcases hμ with ⟨hμ_pos, u, hu_eig, hu_b⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · exfalso; have hSb : (A * M.pinv * Aᵀ) *ᵥ b = 0 := by
        have hb0 := (ggkb_step_relations (A := A) hM_psd Matrix.PosDef.one b).1
        rcases mul_eq_zero.mp hk_term with hα0 | hβ0
        · rcases eq_or_ne (ggkbBeta A M 1 b 0) 0 with hβ0 | _
          · rw [hβ0, zero_smul] at hb0; rw [← hb0, Matrix.mulVec_zero]
          · rw [ggkbAlpha_zero] at hα0
            have hmem : M.pinv *ᵥ (Aᵀ *ᵥ ((1 : Matrix (Fin m) (Fin m) ℝ) *ᵥ
                ggkbU A M 1 b 0)) ∈ LinearMap.range M.mulVecLin := by
              have hfact : M.pinv = M * (M.pinvᴴ * M.pinv) := calc
                M.pinv = M.pinv * M * M.pinv := (Matrix.pinv_mul_self_mul_pinv M).symm
                _ = (M.pinv * M)ᴴ * M.pinv := by rw [(Matrix.isHermitian_pinv_mul M).eq]
                _ = M * (M.pinvᴴ * M.pinv) := by
                  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_eq_transpose_of_trivial,
                    hM_psd.isHermitian.isSymm.eq, Matrix.mul_assoc]
              exact ⟨(M.pinvᴴ * M.pinv) *ᵥ _, by
                change M *ᵥ ((M.pinvᴴ * M.pinv) *ᵥ _) = _; rw [Matrix.mulVec_mulVec, ← hfact]⟩
            have h1 := congrArg (ggkbBeta A M 1 b 0 • ·)
              (eq_zero_of_mNorm_eq_zero_of_mem_range_local hM_psd hmem hα0)
            rw [Matrix.one_mulVec, ← Matrix.mulVec_smul, ← Matrix.mulVec_smul, hb0, smul_zero] at h1
            rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h1,
              Matrix.mulVec_zero]
        · rw [hβ0, zero_smul] at hb0; rw [← hb0, Matrix.mulVec_zero]
      have h0 : μ * (u ⬝ᵥ b) = 0 := by
        rw [← smul_eq_mul, ← smul_dotProduct, ← hu_eig, dotProduct_comm,
          ← Matrix.dotProduct_transpose_mulVec, hS_symm, hSb, dotProduct_zero]
      exact (mul_ne_zero hμ_pos.ne' hu_b) h0
    · obtain ⟨_, hAV, hMAtU⟩ := ggkb_matrix_relations (A := A) hM_psd Matrix.PosDef.one b k
      rw [Matrix.mul_one] at hMAtU
      have he0_last : (0 : Fin (k + 1)) ≠ Fin.last k := Fin.ne_of_val_ne (by simp; omega)
      have hMAtu0 : M.pinv *ᵥ (Aᵀ *ᵥ ggkbU A M 1 b 0) =
          ggkbVMat A M 1 b k *ᵥ ((ggkbBidiag A M 1 b k)ᵀ *ᵥ Pi.single 0 1) := by
        have h1 := congrArg (· *ᵥ (Pi.single 0 1 : Fin (k + 1) → ℝ)) hMAtU
        have hzero : (ggkbAlpha A M 1 b k • Matrix.vecMulVec (ggkbV A M 1 b k)
            (Pi.single (Fin.last k) 1)) *ᵥ Pi.single 0 1 = 0 := by
          rw [Matrix.smul_mulVec]; ext r
          simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply,
            Pi.zero_apply]
          rw [Finset.sum_eq_zero fun s _ ↦ by
            by_cases hs : s = 0 <;> simp [hs, Pi.single_eq_of_ne, he0_last], mul_zero]
        rwa [Matrix.add_mulVec, hzero, add_zero, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          ggkbUMat_mulVec_single, ← Matrix.mulVec_mulVec] at h1
      have hSb : (A * M.pinv * Aᵀ) *ᵥ b = ∑ i : Fin k,
          (ggkbBeta A M 1 b 0 * θ i ^ 2 * Y_k 0 i) • approxGSVDPA A M b Y_k i := by
        have hb_eq := (ggkb_step_relations (A := A) hM_psd Matrix.PosDef.one b).1
        have hLHS : (A * M.pinv * Aᵀ) *ᵥ b = ggkbBeta A M 1 b 0 • (ggkbUMat A M 1 b (k + 1) *ᵥ
              ((ggkbBidiag A M 1 b k * (ggkbBidiag A M 1 b k)ᵀ) *ᵥ Pi.single 0 1)) := by
          conv_lhs => rw [← hb_eq]
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.mulVec_smul,
            ← Matrix.mulVec_mulVec (ggkbU A M 1 b 0) M.pinv Aᵀ, hMAtu0, Matrix.mulVec_smul,
            Matrix.mulVec_mulVec, hAV,
            ← Matrix.mulVec_mulVec _ (ggkbUMat A M 1 b (k + 1)) (ggkbBidiag A M 1 b k),
            Matrix.mulVec_mulVec _ (ggkbBidiag A M 1 b k) (ggkbBidiag A M 1 b k)ᵀ]
        have hBBt : ggkbBidiag A M 1 b k * (ggkbBidiag A M 1 b k)ᵀ =
            Y_k * Matrix.diagonal (fun i ↦ θ i ^ 2) * Y_kᵀ := by
          rw [hB, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
            Matrix.diagonal_transpose]; simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc H_kᵀ H_k, hH, Matrix.one_mul,
            ← Matrix.mul_assoc (Matrix.diagonal θ), Matrix.diagonal_mul_diagonal]
          simp only [sq]
        have hYt0 : Y_kᵀ *ᵥ (Pi.single 0 1 : Fin (k + 1) → ℝ) = fun i ↦ Y_k 0 i := by
          ext i; rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single 0
            (fun s _ hs ↦ by simp [Pi.single_eq_of_ne hs])
            (fun h ↦ absurd (Finset.mem_univ (0 : Fin (k + 1))) h)]; simp
        rw [hLHS, hBBt, ← Matrix.mulVec_mulVec _ (Y_k * _) Y_kᵀ, ← Matrix.mulVec_mulVec _ Y_k,
          hYt0, show (Matrix.diagonal fun i ↦ θ i ^ 2) *ᵥ (fun i ↦ Y_k 0 i) =
            fun i ↦ θ i ^ 2 * Y_k 0 i from funext fun i ↦ Matrix.mulVec_diagonal _ _ i]
        ext row
        simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Matrix.mulVec, dotProduct,
          approxGSVDPA_apply, ggkbUMat_apply, Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc]
        rw [Finset.sum_comm]
      have hsum_ne : ∑ i : Fin k, (ggkbBeta A M 1 b 0 * θ i ^ 2 * Y_k 0 i) *
          (u ⬝ᵥ approxGSVDPA A M b Y_k i) ≠ 0 := by
        have heq : μ * (u ⬝ᵥ b) = ∑ i : Fin k, (ggkbBeta A M 1 b 0 * θ i ^ 2 * Y_k 0 i) *
            (u ⬝ᵥ approxGSVDPA A M b Y_k i) := by
          rw [← smul_eq_mul, ← smul_dotProduct, ← hu_eig, dotProduct_comm,
            ← Matrix.dotProduct_transpose_mulVec, hS_symm, hSb, dotProduct_sum]
          simp [dotProduct_smul, smul_eq_mul]
        rw [← heq]; exact mul_ne_zero hμ_pos.ne' hu_b
      obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
      have hup : u ⬝ᵥ approxGSVDPA A M b Y_k i ≠ 0 := fun h0 ↦ hi (by rw [h0, mul_zero])
      have hmul_eq : μ * (u ⬝ᵥ approxGSVDPA A M b Y_k i) =
          θ i ^ 2 * (u ⬝ᵥ approxGSVDPA A M b Y_k i) := by
        rw [← smul_eq_mul, ← smul_dotProduct, ← hu_eig, dotProduct_comm,
          ← Matrix.dotProduct_transpose_mulVec, hS_symm, (hcomp_exact i).2.2.2.2.2.2.1,
          dotProduct_smul, smul_eq_mul]
      exact ⟨i, trivial, (mul_right_cancel₀ hup hmul_eq).symm⟩
  have hncard : actSet.ncard = k := by
    have hc := Set.ncard_congr (fun i _ ↦ θ i ^ 2) hbij.1
      (fun _ _ _ _ h ↦ hbij.injOn trivial trivial h) (fun b hb ↦ by
        obtain ⟨a, ha, rfl⟩ := hbij.surjOn hb; exact ⟨a, ha, rfl⟩)
    rw [Set.ncard_univ, Nat.card_fin] at hc; exact hc.symm
  have hlist_eq : ggkbGSVDApproxList A M b Y_k H_k θ tol = (List.finRange k).map fun i ↦
      (θ i, approxGSVDS θ i, approxGSVDPA A M b Y_k i, approxGSVDX A M b H_k i) := by
    rw [ggkbGSVDApproxList_def]; simp only [hk_term, zero_mul, htol, ↓reduceIte]
    induction (List.finRange k) with
    | nil => rfl | cons i l ih => rw [List.filterMap_cons, List.map_cons, ih]
  refine ⟨hcomp_exact, hp_orth, hx_orth, hθ_strict, hbij,
    by rw [← hbij.image_eq]; exact Set.toFinite _, hncard,
    by rw [hlist_eq, List.length_map, List.length_finRange], fun t ht ↦ ?_⟩
  rw [hlist_eq, List.mem_map] at ht; rcases ht with ⟨i, _, rfl⟩; exact hcomp_exact i

private lemma activeGSVDEigenvalues_eq_actSet {m n p : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {L : Matrix (Fin p) (Fin n) ℝ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M = Aᵀ * A + Lᵀ * L) (D : PaperGSVD A L) (b : Fin m → ℝ) :
    let actSet : Set ℝ :=
      {μ : ℝ | 0 < μ ∧ ∃ u : Fin m → ℝ, (A * M.pinv * Aᵀ) *ᵥ u = μ • u ∧ u ⬝ᵥ b ≠ 0}
    actSet ⊆ (activeGSVDEigenvalues D b : Set ℝ) := by
  intro actSet μ ⟨hμ_pos, u, hu_eig, hu_b⟩
  obtain ⟨_, hM_psd, hM_rank, _⟩ := gram_stack_posSemidef_and_rank A L
  rw [← hM] at hM_psd hM_rank
  have hMr : M.rank = D.rank := by rw [hM_rank, D.rank_eq, PaperGSVD.rank_def]
  obtain ⟨Xbar, hXbar_unit, _, _, hA_eq, _, hXbar₁_orth⟩ := D.exists_proj_X
  rw [← hM] at hXbar₁_orth
  let Xbar₁ : Matrix (Fin n) (Fin D.rank) ℝ := Xbar.submatrix id (Fin.castLE D.le_n)
  have hMpinv : M.pinv = Xbar₁ * Xbar₁ᵀ :=
    pinv_eq_mul_transpose_of_isMOrthonormalCols hM_psd hMr hXbar₁_orth
  have hXbar_det : IsUnit Xbar.det := (Matrix.isUnit_iff_isUnit_det Xbar).mp hXbar_unit
  have hAXbar : A * Xbar = D.P_A * factorCA D.le_n D.q₁ D.q₂ D.cMid := by
    conv_lhs => arg 1; rw [hA_eq]
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hXbar_det, Matrix.mul_one]
  have hAXbar₁ : A * Xbar₁ = D.P_A * sigmaA m D.rank D.q₁ D.q₂ D.cMid := by
    ext i j; have h := congrFun (congrFun hAXbar i) (Fin.castLE D.le_n j)
    have hj_eq : (Fin.castLE D.le_n j).1 = j.1 := rfl
    have hj : j.1 < D.q₁ + D.q₂ + D.q₃ := by rw [← PaperGSVD.rank_def]; exact j.2
    simp only [Matrix.mul_apply, factorCA_apply, sigmaA_apply, Xbar₁, Matrix.submatrix_apply,
      id_eq, hj_eq] at h ⊢
    simp only [hj, ↓reduceDIte] at h; exact h
  let d : Fin m → ℝ := fun i ↦
    if hi : i.1 < D.q₁ + D.q₂ then
      (gsvdCos (D.q₁ + D.q₂ + D.q₃) D.q₁ D.q₂ D.cMid
        ⟨i.1, Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)⟩) ^ 2
    else 0
  have hSigSig : sigmaA m D.rank D.q₁ D.q₂ D.cMid * (sigmaA m D.rank D.q₁ D.q₂ D.cMid)ᵀ =
      Matrix.diagonal d := by
    ext a c; rw [Matrix.mul_apply, Matrix.diagonal_apply]; by_cases hac : a = c
    · subst hac; simp only [↓reduceIte, Matrix.transpose_apply, sigmaA_apply, d]
      by_cases ha : a.1 < D.q₁ + D.q₂
      · have har : a.1 < D.rank := by rw [PaperGSVD.rank_def]; omega
        rw [Finset.sum_eq_single ⟨a.1, har⟩ (fun s _ hs ↦ by
          have : a.1 ≠ s.1 := fun h ↦ hs (Fin.ext h.symm)
          simp [this]) (fun h ↦ absurd (Finset.mem_univ _) h)]
        rw [dite_eq_left ha, gsvdCos_def]; by_cases ha1 : a.1 < D.q₁
        · simp [ha1]
        · have hle : D.q₁ ≤ a.1 := Nat.le_of_not_lt ha1
          simp [ha1, ha, hle, sq]
      · simp only [ha, ↓reduceDIte]
        exact Finset.sum_eq_zero fun s _ ↦ by
          by_cases h1 : a.1 = s.1 ∧ a.1 < D.q₁
          · omega
          · have h2 : ¬(D.q₁ ≤ a.1 ∧ a.1 = s.1 ∧ a.1 < D.q₁ + D.q₂) := fun h ↦ ha h.2.2
            simp [h1]
    · simp only [hac, ↓reduceIte, Matrix.transpose_apply, sigmaA_apply]
      exact Finset.sum_eq_zero fun s _ ↦ by
        by_cases h1 : a.1 = s.1 ∧ a.1 < D.q₁
        · have h2 : ¬(c.1 = s.1 ∧ c.1 < D.q₁) := fun h ↦ hac (Fin.ext (by omega))
          have h3 : ¬(D.q₁ ≤ c.1 ∧ c.1 = s.1 ∧ c.1 < D.q₁ + D.q₂) := fun h ↦ by omega
          simp [h1, h2, h3]
        · by_cases h2 : D.q₁ ≤ a.1 ∧ a.1 = s.1 ∧ a.1 < D.q₁ + D.q₂
          · have h3 : ¬(c.1 = s.1 ∧ c.1 < D.q₁) := fun h ↦ by omega
            have h4 : ¬(D.q₁ ≤ c.1 ∧ c.1 = s.1 ∧ c.1 < D.q₁ + D.q₂) :=
              fun h ↦ hac (Fin.ext (by omega))
            simp [h2, h3, h4]
          · simp [h1, h2]
  have hS_eq : A * M.pinv * Aᵀ = D.P_A * Matrix.diagonal d * D.P_Aᵀ := by
    calc A * M.pinv * Aᵀ = (A * Xbar₁) * (A * Xbar₁)ᵀ := by
          rw [hMpinv, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = D.P_A * (sigmaA m D.rank D.q₁ D.q₂ D.cMid *
            (sigmaA m D.rank D.q₁ D.q₂ D.cMid)ᵀ) * D.P_Aᵀ := by
          rw [hAXbar₁, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = D.P_A * Matrix.diagonal d * D.P_Aᵀ := by rw [hSigSig]
  have hPA : D.P_Aᵀ * D.P_A = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp D.P_A_mem_orth
  let y := D.P_Aᵀ *ᵥ u
  have hdy : Matrix.diagonal d *ᵥ y = μ • y := by
    have h1 := congrArg (D.P_Aᵀ *ᵥ ·) hu_eig
    have hassoc : D.P_Aᵀ * (D.P_A * Matrix.diagonal d * D.P_Aᵀ) =
        (D.P_Aᵀ * D.P_A) * (Matrix.diagonal d * D.P_Aᵀ) := by simp only [Matrix.mul_assoc]
    rw [hS_eq, Matrix.mulVec_mulVec, hassoc, hPA, Matrix.one_mul, ← Matrix.mulVec_mulVec,
      Matrix.mulVec_smul] at h1
    exact h1
  have hsum_ne : ∑ j : Fin m, y j * ((fun r ↦ D.P_A r j) ⬝ᵥ b) ≠ 0 := by
    have hPA_r : D.P_A * D.P_Aᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).mp D.P_A_mem_orth
    have hub : u ⬝ᵥ b = ∑ j : Fin m, y j * ((fun r ↦ D.P_A r j) ⬝ᵥ b) := by
      calc u ⬝ᵥ b = (D.P_A *ᵥ y) ⬝ᵥ b := by rw [Matrix.mulVec_mulVec, hPA_r, Matrix.one_mulVec]
        _ = y ⬝ᵥ (D.P_Aᵀ *ᵥ b) := by rw [dotProduct_comm, ← Matrix.dotProduct_transpose_mulVec,
            dotProduct_comm]
        _ = ∑ j : Fin m, y j * ((fun r ↦ D.P_A r j) ⬝ᵥ b) := by
            simp [dotProduct, Matrix.mulVec]
    rwa [← hub]
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
  have hyj : y j ≠ 0 := fun h0 ↦ hj (by rw [h0, zero_mul])
  have hpb : (fun r ↦ D.P_A r j) ⬝ᵥ b ≠ 0 := fun h0 ↦ hj (by rw [h0, mul_zero])
  have hdj : d j = μ := mul_right_cancel₀ hyj (by
    simpa [Matrix.mulVec_diagonal] using congrFun hdy j)
  have hj12 : j.1 < D.q₁ + D.q₂ := by
    by_contra hnot; simp [d, hnot] at hdj; linarith [hμ_pos]
  rw [Finset.mem_coe, activeGSVDEigenvalues_def, Finset.mem_image]
  exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj12, hpb⟩, by
    simpa [d, hj12] using hdj⟩

/-- **Theorem 5.3 at exact termination (`\label{thm:gsvd_exact}`)**: specializes
`ggkbGSVD_exact_at_termination` to $k = \mathrm{ggkbTermIdx}\ A\ M\ 1\ b$, establishing that
$k = \mathrm{numNonzeroGSVDProj}\ D\ b$ and that $i \mapsto \theta_i^2$ bijects onto the active
GSVD spectral set `activeGSVDEigenvalues D b`. -/
theorem ggkbGSVD_exact_at_ggkbTermIdx {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin p) (Fin n) ℝ) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M = Aᵀ * A + Lᵀ * L) (D : PaperGSVD A L) (b : Fin m → ℝ)
    {Y_k : Matrix (Fin (ggkbTermIdx A M 1 b + 1)) (Fin (ggkbTermIdx A M 1 b)) ℝ}
    {H_k : Matrix (Fin (ggkbTermIdx A M 1 b)) (Fin (ggkbTermIdx A M 1 b)) ℝ}
    {θ : Fin (ggkbTermIdx A M 1 b) → ℝ}
    (hB : ggkbBidiag A M 1 b (ggkbTermIdx A M 1 b) = Y_k * Matrix.diagonal θ * H_kᵀ)
    (hY : Y_kᵀ * Y_k = 1) (hH : H_kᵀ * H_k = 1)
    (hθ_nn : ∀ i : Fin (ggkbTermIdx A M 1 b), 0 ≤ θ i) (hθ_anti : Antitone θ)
    (tol : ℝ) (htol : 0 < tol) :
    let k := ggkbTermIdx A M 1 b
    k = numNonzeroGSVDProj D b ∧
    (∀ i : Fin k, 0 < θ i ∧ θ i ≤ 1 ∧
      A *ᵥ approxGSVDX A M b H_k i = θ i • approxGSVDPA A M b Y_k i ∧
      approxGSVDS θ i ^ 2 • ((Aᵀ * A) *ᵥ approxGSVDX A M b H_k i) =
        θ i ^ 2 • ((Lᵀ * L) *ᵥ approxGSVDX A M b H_k i) ∧
      ‖WithLp.toLp 2 (approxGSVDPA A M b Y_k i)‖ = 1 ∧
      mNorm M (approxGSVDX A M b H_k i) = 1 ∧
      (A * M.pinv * Aᵀ) *ᵥ approxGSVDPA A M b Y_k i = (θ i ^ 2) • approxGSVDPA A M b Y_k i ∧
      approxGSVDPA A M b Y_k i ⬝ᵥ b ≠ 0) ∧
    (∀ i j : Fin k,
      approxGSVDPA A M b Y_k i ⬝ᵥ approxGSVDPA A M b Y_k j = if i = j then 1 else 0) ∧
    (∀ i j : Fin k,
      mInner M (approxGSVDX A M b H_k i) (approxGSVDX A M b H_k j) = if i = j then 1 else 0) ∧
    StrictAnti θ ∧
    Set.BijOn (fun i : Fin k ↦ θ i ^ 2) Set.univ (activeGSVDEigenvalues D b : Set ℝ) ∧
    (ggkbGSVDApproxList A M b Y_k H_k θ tol).length = k ∧
    (∀ t ∈ ggkbGSVDApproxList A M b Y_k H_k θ tol,
      0 < t.1 ∧ t.1 ≤ 1 ∧
      A *ᵥ t.2.2.2 = t.1 • t.2.2.1 ∧
      t.2.1 ^ 2 • ((Aᵀ * A) *ᵥ t.2.2.2) = t.1 ^ 2 • ((Lᵀ * L) *ᵥ t.2.2.2) ∧
      ‖WithLp.toLp 2 t.2.2.1‖ = 1 ∧ mNorm M t.2.2.2 = 1 ∧
      (A * M.pinv * Aᵀ) *ᵥ t.2.2.1 = (t.1 ^ 2) • t.2.2.1 ∧ t.2.2.1 ⬝ᵥ b ≠ 0) := by
  intro k
  have hM_psd : M.PosSemidef := hM ▸ (gram_stack_posSemidef_and_rank A L).2.1
  have hk_nb : ∀ j < k, ggkbAlpha A M 1 b j ≠ 0 ∧ ggkbBeta A M 1 b j ≠ 0 :=
    fun j hj ↦ ggkb_ne_zero_of_lt_ggkbTermIdx hM_psd Matrix.PosDef.one b hj
  have hk_term : ggkbAlpha A M 1 b k * ggkbBeta A M 1 b k = 0 :=
    ggkbTermIdx_spec hM_psd Matrix.PosDef.one b
  obtain ⟨hcomp, hp, hx, hstrict, hbij, _, _, hlen, hmem⟩ :=
    ggkbGSVD_exact_at_termination A L hM b hk_nb hk_term hB hY hH hθ_nn hθ_anti tol htol
  have hk_eq : k = numNonzeroGSVDProj D b := ggkbTermIdx_eq_numNonzeroProj hM D b
  have hsub := activeGSVDEigenvalues_eq_actSet hM D b
  have himg_eq : Finset.image (fun i : Fin k ↦ θ i ^ 2) Finset.univ =
      activeGSVDEigenvalues D b := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx_mem; rw [Finset.mem_image] at hx_mem; rcases hx_mem with ⟨i, _, rfl⟩
      exact Finset.mem_coe.mp (hsub (hbij.1 trivial))
    · have hinj : ∀ a ∈ (Finset.univ : Finset (Fin k)),
          ∀ b ∈ (Finset.univ : Finset (Fin k)), θ a ^ 2 = θ b ^ 2 → a = b :=
        fun a _ b _ h ↦ hbij.injOn trivial trivial h
      rw [Finset.card_image_of_injOn hinj, Finset.card_fin, ← numNonzeroGSVDProj_def, ← hk_eq]
  have hbij_active :
      Set.BijOn (fun i : Fin k ↦ θ i ^ 2) Set.univ (activeGSVDEigenvalues D b : Set ℝ) := by
    refine ⟨fun i _ ↦ hsub (hbij.1 trivial), hbij.injOn, fun μ hμ ↦ ?_⟩
    rw [Finset.mem_coe, ← himg_eq, Finset.mem_image] at hμ
    rcases hμ with ⟨i, _, rfl⟩; exact ⟨i, trivial, rfl⟩
  exact ⟨hk_eq, hcomp, hp, hx, hstrict, hbij_active, hlen, hmem⟩

end Papers.arxiv_2404_00655
