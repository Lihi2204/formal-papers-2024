module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Foivos Alimisis, Bart Vandereycken, "A
   geodesic convexity-like structure for the polar decomposition of a square matrix",
   arXiv:2412.13990, https://arxiv.org/abs/2412.13990. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_13990.CanonicalForm
public import Papers.arxiv_2412_13990.OrthogonalDistanceBounds
public import Papers.arxiv_2412_13990.OrthogonalGeometry
public import Papers.arxiv_2412_13990.OrthogonalLogarithm
public import Papers.arxiv_2412_13990.ProcrustesLandscape

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Geodesic Weak-Quasi-Convexity and Quadratic Growth of Orthogonal Procrustes

This module formalizes Propositions 3, 4, and 5 of Section 4 of Alimisis and Vandereycken
(`arXiv:2412.13990`), establishing geodesic weak-quasi-convexity, quadratic
growth, and weak-quasi-strong-convexity for
the orthogonal Procrustes objective $f(X) = -\mathrm{Tr}(CX)$.

## Main declarations

* `Papers.arxiv_2412_13990.procrustes_geodesic_wqc`: Proposition 3.
* `Papers.arxiv_2412_13990.procrustes_quadratic_growth`: Proposition 4.
* `Papers.arxiv_2412_13990.procrustes_wqsc`: Proposition 5.

## Source correspondence

* `main.tex` Section 4.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2412_13990

/-! ### Geodesic Weak-Quasi-Convexity, Quadratic Growth, and WQSC -/

section ConvexityProperties

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma two_mul_sin_sub_sin_sq_nonneg {r : ℝ} (hr0 : -Real.pi < r) (hr1 : r < Real.pi) :
    0 ≤ 2 * r * Real.sin r - Real.sin r ^ 2 := by
  by_cases hr : 0 ≤ r
  · have hsin_nonneg : 0 ≤ Real.sin r := Real.sin_nonneg_of_nonneg_of_le_pi hr hr1.le
    have hsin_le : Real.sin r ≤ r := Real.sin_le hr
    have hfac : 0 ≤ 2 * r - Real.sin r := by linarith
    have heq : 2 * r * Real.sin r - Real.sin r ^ 2 = Real.sin r * (2 * r - Real.sin r) := by ring
    rw [heq]
    exact mul_nonneg hsin_nonneg hfac
  · push Not at hr
    have hnr_pos : 0 < -r := neg_pos.mpr hr
    have hnr_le : -r ≤ Real.pi := by linarith
    have hsin_nonpos : Real.sin r ≤ 0 := by
      have := Real.sin_nonneg_of_nonneg_of_le_pi hnr_pos.le hnr_le
      rw [Real.sin_neg] at this
      linarith
    have hsin_ge : r ≤ Real.sin r := by
      have := Real.sin_le hnr_pos.le
      rw [Real.sin_neg] at this
      linarith
    have hfac : 2 * r - Real.sin r ≤ 0 := by linarith
    have heq : 2 * r * Real.sin r - Real.sin r ^ 2 = (-Real.sin r) * (-(2 * r - Real.sin r)) := by
      ring
    rw [heq]
    exact mul_nonneg (neg_nonneg.mpr hsin_nonpos) (neg_nonneg.mpr hfac)

private lemma two_mul_div_pi_sq_mul_sq_le_one_sub_cos {r : ℝ} (hr0 : -Real.pi ≤ r)
    (hr1 : r ≤ Real.pi) :
    (2 / Real.pi ^ 2) * r ^ 2 ≤ 1 - Real.cos r := by
  have habs_le : |r| ≤ Real.pi := abs_le.mpr ⟨hr0, hr1⟩
  have hhalf_nonneg : 0 ≤ |r| / 2 := by positivity
  have hhalf_le : |r| / 2 ≤ Real.pi / 2 := by linarith
  have hsin_half : (2 / Real.pi) * (|r| / 2) ≤ Real.sin (|r| / 2) :=
    Real.mul_le_sin hhalf_nonneg hhalf_le
  have hcos_eq : 1 - Real.cos r = 2 * Real.sin (|r| / 2) ^ 2 := by
    rw [← Real.cos_abs r]
    have h2 : Real.cos |r| = Real.cos (2 * (|r| / 2)) := by ring_nf
    rw [h2, Real.cos_two_mul, ← Real.sin_sq_add_cos_sq (|r| / 2)]
    ring
  rw [hcos_eq]
  have hsq : ((2 / Real.pi) * (|r| / 2)) ^ 2 ≤ Real.sin (|r| / 2) ^ 2 := by
    gcongr
  have hid : 2 * ((2 / Real.pi) * (|r| / 2)) ^ 2 = (2 / Real.pi ^ 2) * r ^ 2 := by
    rw [mul_pow, div_pow, div_pow, sq_abs]
    field_simp [Real.pi_pos.ne']
  linarith

private lemma minimizer_left_mul_eq (C : Matrix n n ℝ)
    {U V X_star : Matrix.orthogonalGroup n ℝ} {σ : n → ℝ} (hσ : ∀ i, 0 ≤ σ i)
    (hsvd : C = (U : Matrix n n ℝ) * Matrix.diagonal σ * (V : Matrix n n ℝ)ᵀ)
    (hmin : procrustesObj C X_star = procrustesMinVal C) :
    C * (X_star : Matrix n n ℝ) =
      (U : Matrix n n ℝ) * Matrix.diagonal σ * (U : Matrix n n ℝ)ᵀ := by
  have hXT_CT := minimizer_transpose_mul_transpose_eq hσ hsvd hmin
  rw [← Matrix.transpose_transpose (C * (X_star : Matrix n n ℝ)), Matrix.transpose_mul, hXT_CT,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.diagonal_transpose, Matrix.mul_assoc]

private lemma left_eq_minimizer_mul_blockDiagT {X_star X : Matrix.orthogonalGroup n ℝ}
    (D : OrthBlockData n) (P : Matrix.orthogonalGroup n ℝ)
    (hdecomp : ((X⁻¹ * X_star : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ) =
      (P : Matrix n n ℝ) * D.blockDiag * (P : Matrix n n ℝ)ᵀ) :
    (X : Matrix n n ℝ) =
      (X_star : Matrix n n ℝ) * ((P : Matrix n n ℝ) * D.blockDiagᵀ * (P : Matrix n n ℝ)ᵀ) := by
  have h1 : (X : Matrix n n ℝ)ᵀ * (X_star : Matrix n n ℝ) =
      (P : Matrix n n ℝ) * D.blockDiag * (P : Matrix n n ℝ)ᵀ := hdecomp
  have h2 := congrArg Matrix.transpose h1
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc] at h2
  calc
    (X : Matrix n n ℝ)
      = (X_star : Matrix n n ℝ) * ((X_star : Matrix n n ℝ)ᵀ * (X : Matrix n n ℝ)) := by
        rw [← Matrix.mul_assoc, orth_mul_transpose_self X_star, Matrix.one_mul]
    _ = (X_star : Matrix n n ℝ) *
          ((P : Matrix n n ℝ) * (D.blockDiagᵀ * (P : Matrix n n ℝ)ᵀ)) := by rw [h2]
    _ = (X_star : Matrix n n ℝ) *
          ((P : Matrix n n ℝ) * D.blockDiagᵀ * (P : Matrix n n ℝ)ᵀ) := by
        simp only [Matrix.mul_assoc]

private lemma trace_prod_sub_minVal_eq (C : Matrix n n ℝ)
    {U V X_star : Matrix.orthogonalGroup n ℝ} {σ : n → ℝ} (hσ : ∀ i, 0 ≤ σ i)
    (hsvd : C = (U : Matrix n n ℝ) * Matrix.diagonal σ * (V : Matrix n n ℝ)ᵀ)
    (hmin : procrustesObj C X_star = procrustesMinVal C)
    (X : Matrix.orthogonalGroup n ℝ) (D : OrthBlockData n) (P : Matrix.orthogonalGroup n ℝ)
    (hdecomp : ((X⁻¹ * X_star : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ) =
      (P : Matrix n n ℝ) * D.blockDiag * (P : Matrix n n ℝ)ᵀ) :
    procrustesObj C X - procrustesMinVal C =
      Matrix.trace ((1 - D.blockDiagᵀ) *
        ((P : Matrix n n ℝ)ᵀ * ((U : Matrix n n ℝ) * Matrix.diagonal σ * (U : Matrix n n ℝ)ᵀ) *
          (P : Matrix n n ℝ))) := by
  have hCX_star := minimizer_left_mul_eq C hσ hsvd hmin
  have hX_eq := left_eq_minimizer_mul_blockDiagT D P hdecomp
  let S := (U : Matrix n n ℝ) * Matrix.diagonal σ * (U : Matrix n n ℝ)ᵀ
  let A := (P : Matrix n n ℝ)ᵀ * S * (P : Matrix n n ℝ)
  have hf_star : procrustesMinVal C = -Matrix.trace A := by
    rw [← hmin, procrustesObj_def, hCX_star]
    dsimp only [A, S]
    rw [Matrix.trace_mul_comm ((P : Matrix n n ℝ)ᵀ * _) (P : Matrix n n ℝ), ← Matrix.mul_assoc,
      orth_mul_transpose_self P, Matrix.one_mul]
  have hf_X : procrustesObj C X = -Matrix.trace (D.blockDiagᵀ * A) := by
    rw [procrustesObj_def, hX_eq, ← Matrix.mul_assoc C (X_star : Matrix n n ℝ), hCX_star]
    dsimp only [A, S]
    rw [Matrix.trace_mul_comm ((U : Matrix n n ℝ) * Matrix.diagonal σ * (U : Matrix n n ℝ)ᵀ),
      Matrix.mul_assoc (P : Matrix n n ℝ), Matrix.mul_assoc (P : Matrix n n ℝ),
      Matrix.trace_mul_comm (P : Matrix n n ℝ)]
    simp only [Matrix.mul_assoc]
  rw [hf_X, hf_star, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub]
  ring

/-- Proposition 3 (`\label{prop:wqc}`, Geodesic weak-quasi-convexity): if `X_*` is a global
minimizer of `procrustesObj C` and `X^T X_* = P D P^T` has no eigenvalues equal to `-1`
(`D.n_pi = 0`), then
$$\langle \mathrm{grad}\,f(X), -\log_X(X_*) \rangle \geq
  \frac{1}{2}(1 + \cos(|r|_{\max}))(f(X) - f_*).$$
-/
theorem procrustes_geodesic_wqc (C : Matrix n n ℝ)
    {X_star X : Matrix.orthogonalGroup n ℝ}
    (hmin : procrustesObj C X_star = procrustesMinVal C)
    (D : OrthBlockData n) (P : Matrix.orthogonalGroup n ℝ)
    (hdecomp : ((X⁻¹ * X_star : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ) =
      (P : Matrix n n ℝ) * D.blockDiag * (P : Matrix n n ℝ)ᵀ)
    (hpi : D.n_pi = 0) :
    (1 / 2 : ℝ) * (1 + Real.cos D.maxAngle) * (procrustesObj C X - procrustesMinVal C) ≤
      Matrix.trace ((-orthLog X X_star)ᵀ * procrustesGrad C X) := by
  obtain ⟨U, V, σ, hσ, hsvd⟩ := exists_matrix_svd C
  have hXT_CT := minimizer_transpose_mul_transpose_eq hσ hsvd hmin
  have hCX_star := minimizer_left_mul_eq C hσ hsvd hmin
  have hX_eq := left_eq_minimizer_mul_blockDiagT D P hdecomp
  let S := (U : Matrix n n ℝ) * Matrix.diagonal σ * (U : Matrix n n ℝ)ᵀ
  let A := (P : Matrix n n ℝ)ᵀ * S * (P : Matrix n n ℝ)
  let L := D.logBlockDiag
  have hXT_CT_X : (X : Matrix n n ℝ)ᵀ * Cᵀ = (P : Matrix n n ℝ) * D.blockDiag * A *
      (P : Matrix n n ℝ)ᵀ := by
    calc
      (X : Matrix n n ℝ)ᵀ * Cᵀ
        = ((P : Matrix n n ℝ) * D.blockDiag * (P : Matrix n n ℝ)ᵀ * (X_star : Matrix n n ℝ)ᵀ) *
            Cᵀ := by
          rw [hX_eq, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
            Matrix.transpose_transpose, Matrix.transpose_transpose]
          simp only [Matrix.mul_assoc]
      _ = (P : Matrix n n ℝ) * D.blockDiag * (P : Matrix n n ℝ)ᵀ * S := by
          simp only [Matrix.mul_assoc, hXT_CT, S]
      _ = (P : Matrix n n ℝ) * D.blockDiag * A * (P : Matrix n n ℝ)ᵀ := by
          dsimp only [A]
          simp only [Matrix.mul_assoc, orth_mul_transpose_self P, Matrix.mul_one]
  have hCX : C * (X : Matrix n n ℝ) = (P : Matrix n n ℝ) * A * D.blockDiagᵀ *
      (P : Matrix n n ℝ)ᵀ := by
    rw [hX_eq, ← Matrix.mul_assoc C (X_star : Matrix n n ℝ), hCX_star]
    dsimp only [A, S]
    simp only [← Matrix.mul_assoc, orth_mul_transpose_self P, Matrix.one_mul]
  have hlog : orthLog X X_star =
      (X : Matrix n n ℝ) * ((P : Matrix n n ℝ) * L * (P : Matrix n n ℝ)ᵀ) :=
    orthLog_eq_of_decomp X X_star D P hdecomp hpi
  have hL_skew : Lᵀ = -L := D.transpose_logBlockDiag
  have hinner_eq : 2 * Matrix.trace ((-orthLog X X_star)ᵀ * procrustesGrad C X) =
      Matrix.trace ((D.blockDiagᵀ * L - L * D.blockDiag) * A) := by
    rw [hlog, procrustesGrad_def, Matrix.transpose_neg, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hL_skew]
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    rw [Matrix.mul_assoc _ (X : Matrix n n ℝ)ᵀ, ← Matrix.mul_assoc (X : Matrix n n ℝ)ᵀ,
      orth_transpose_mul_self X, Matrix.one_mul]
    have hsk : skewPart ((X : Matrix n n ℝ)ᵀ * Cᵀ) =
        (1 / 2 : ℝ) • ((X : Matrix n n ℝ)ᵀ * Cᵀ - C * (X : Matrix n n ℝ)) := by
      rw [skewPart_def, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.transpose_transpose]
    rw [hsk, Matrix.mul_smul, Matrix.trace_neg, Matrix.trace_smul, smul_eq_mul]
    have htr1 : Matrix.trace ((P : Matrix n n ℝ) * (L * (P : Matrix n n ℝ)ᵀ) *
        ((X : Matrix n n ℝ)ᵀ * Cᵀ)) = Matrix.trace (L * D.blockDiag * A) := by
      rw [hXT_CT_X, Matrix.mul_assoc (P : Matrix n n ℝ), Matrix.trace_mul_comm (P : Matrix n n ℝ)]
      simp only [← Matrix.mul_assoc]
      rw [Matrix.mul_assoc _ (P : Matrix n n ℝ)ᵀ (P : Matrix n n ℝ), orth_transpose_mul_self P,
        Matrix.mul_one, Matrix.mul_assoc _ (P : Matrix n n ℝ)ᵀ (P : Matrix n n ℝ),
        orth_transpose_mul_self P, Matrix.mul_one]
    have htr2 : Matrix.trace ((P : Matrix n n ℝ) * (L * (P : Matrix n n ℝ)ᵀ) *
        (C * (X : Matrix n n ℝ))) = Matrix.trace (D.blockDiagᵀ * L * A) := by
      rw [hCX, Matrix.mul_assoc (P : Matrix n n ℝ), Matrix.trace_mul_comm (P : Matrix n n ℝ)]
      simp only [← Matrix.mul_assoc]
      rw [Matrix.mul_assoc _ (P : Matrix n n ℝ)ᵀ (P : Matrix n n ℝ), orth_transpose_mul_self P,
        Matrix.mul_one, Matrix.mul_assoc _ (P : Matrix n n ℝ)ᵀ (P : Matrix n n ℝ),
        orth_transpose_mul_self P, Matrix.mul_one, Matrix.trace_mul_comm (L * A) D.blockDiagᵀ,
        Matrix.mul_assoc D.blockDiagᵀ L A]
    rw [Matrix.mul_sub, Matrix.trace_sub, htr1, htr2, Matrix.sub_mul, Matrix.trace_sub]
    ring
  let c := 1 + Real.cos D.maxAngle
  have hdiff_eq := trace_prod_sub_minVal_eq C hσ hsvd hmin X D P hdecomp
  have hgoal_equiv :
      0 ≤ Matrix.trace (((D.blockDiagᵀ * L - L * D.blockDiag) + c • (D.blockDiagᵀ - 1)) * A) := by
    let M_raw : Matrix (BlockIdx D.n₀ D.n_pi D.m) (BlockIdx D.n₀ D.n_pi D.m) ℝ :=
      Matrix.fromBlocks
        (Matrix.fromBlocks (0 : Matrix (Fin D.n₀) (Fin D.n₀) ℝ) 0 0
          (0 : Matrix (Fin D.n_pi) (Fin D.n_pi) ℝ))
        0 0
        (Matrix.blockDiagonal' fun k : Fin D.m ↦
          let r := D.angles k
          let α := 2 * r * Real.sin r + c * (Real.cos r - 1)
          let β := c * Real.sin r
          !![α, β; -β, α])
    have hM_eq : (D.blockDiagᵀ * L - L * D.blockDiag) + c • (D.blockDiagᵀ - 1) =
        Matrix.reindex D.equiv D.equiv M_raw := by
      dsimp only [L]
      rw [D.blockDiag_def, D.logBlockDiag_def]
      ext i j
      have h1 : ∀ a b : BlockIdx D.n₀ D.n_pi D.m,
          (((Matrix.reindex D.equiv D.equiv D.rawBlockDiag)ᵀ *
              Matrix.reindex D.equiv D.equiv D.rawLogBlockDiag -
            Matrix.reindex D.equiv D.equiv D.rawLogBlockDiag *
              Matrix.reindex D.equiv D.equiv D.rawBlockDiag) +
            c • ((Matrix.reindex D.equiv D.equiv D.rawBlockDiag)ᵀ - 1)) (D.equiv a) (D.equiv b) =
          M_raw a b := by
        intro a b
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
          Matrix.transpose_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
          Equiv.symm_apply_apply, Matrix.mul_apply, smul_eq_mul]
        rw [← D.equiv.sum_comp, ← D.equiv.sum_comp]
        simp only [Equiv.symm_apply_apply]
        rcases a with (i₀ | ipi) | ⟨k₁, j₁⟩ <;> rcases b with (j₀ | jpi) | ⟨k₂, j₂⟩ <;>
          simp only [M_raw, OrthBlockData.rawBlockDiag_def, OrthBlockData.rawLogBlockDiag_def,
            Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
            Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.one_apply,
            Matrix.blockDiagonal'_apply, Fintype.sum_sum_type, Fintype.sum_sigma]
        · by_cases h : i₀ = j₀
          · simp [h]
          · simp [h, Ne.symm h]
        · exact False.elim (Nat.not_lt_zero jpi.1 (hpi ▸ jpi.2))
        · simp
        · exact False.elim (Nat.not_lt_zero ipi.1 (hpi ▸ ipi.2))
        · exact False.elim (Nat.not_lt_zero ipi.1 (hpi ▸ ipi.2))
        · exact False.elim (Nat.not_lt_zero ipi.1 (hpi ▸ ipi.2))
        · simp
        · exact False.elim (Nat.not_lt_zero jpi.1 (hpi ▸ jpi.2))
        · by_cases hk : k₁ = k₂
          · subst hk
            rw [Finset.sum_eq_single k₁, Finset.sum_eq_single k₁, Fin.sum_univ_two,
              Fin.sum_univ_two]
            · fin_cases j₁ <;> fin_cases j₂ <;>
                simp [rot2Block_apply, skew2Block_apply] <;> ring
            · intro k' _ hk'; simp [Ne.symm hk']
            · intro hmem; exact absurd (Finset.mem_univ k₁) hmem
            · intro k' _ hk'; simp [hk']
            · intro hmem; exact absurd (Finset.mem_univ k₁) hmem
          · simp [hk, Ne.symm hk]
      simpa only [Equiv.apply_symm_apply, OrthBlockData.rawBlockDiag_def,
        OrthBlockData.rawLogBlockDiag_def, Matrix.reindex_apply, Matrix.submatrix_apply] using
        h1 (D.equiv.symm i) (D.equiv.symm j)
    rw [hM_eq]
    let A' : Matrix (BlockIdx D.n₀ D.n_pi D.m) (BlockIdx D.n₀ D.n_pi D.m) ℝ :=
      Matrix.reindex D.equiv.symm D.equiv.symm A
    have htr_reidx : Matrix.trace (Matrix.reindex D.equiv D.equiv M_raw * A) =
        Matrix.trace (M_raw * A') := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.reindex_apply,
        Matrix.submatrix_apply]
      rw [← D.equiv.sum_comp]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← D.equiv.sum_comp]
      simp [A']
    have hA'_diag_nonneg : ∀ a, 0 ≤ A' a a := by
      intro a
      dsimp only [A', A, S, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
      let W := (P : Matrix n n ℝ)ᵀ * (U : Matrix n n ℝ)
      have hW_eq : (P : Matrix n n ℝ)ᵀ *
          ((U : Matrix n n ℝ) * Matrix.diagonal σ * (U : Matrix n n ℝ)ᵀ) *
          (P : Matrix n n ℝ) = W * Matrix.diagonal σ * Wᵀ := by
        simp only [W, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      rw [hW_eq]
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply]
      refine Finset.sum_nonneg fun x _ ↦ ?_
      rw [Finset.sum_eq_single x]
      · simp only [↓reduceIte]
        nlinarith [hσ x, sq_nonneg (W (D.equiv a) x)]
      · intro y _ hy; simp [hy]
      · intro hmem; exact absurd (Finset.mem_univ x) hmem
    have hA'_symm : ∀ a b, A' a b = A' b a := by
      intro a b
      dsimp only [A', A, S, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
      have hS_symm : Sᵀ = S := by
        simp only [S, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
          Matrix.mul_assoc]
      have hA_symm : Aᵀ = A := by
        simp only [A, Matrix.transpose_mul, Matrix.transpose_transpose, hS_symm, Matrix.mul_assoc]
      exact congrFun (congrFun hA_symm (D.equiv b)) (D.equiv a)
    rw [htr_reidx]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_sum_type,
      Fintype.sum_sigma]
    have h0_sum : (∑ i₀ : Fin D.n₀,
        (((∑ j₀ : Fin D.n₀, M_raw (Sum.inl (Sum.inl i₀)) (Sum.inl (Sum.inl j₀)) *
            A' (Sum.inl (Sum.inl j₀)) (Sum.inl (Sum.inl i₀))) +
          ∑ jpi : Fin D.n_pi, M_raw (Sum.inl (Sum.inl i₀)) (Sum.inl (Sum.inr jpi)) *
            A' (Sum.inl (Sum.inr jpi)) (Sum.inl (Sum.inl i₀))) +
        ∑ k : Fin D.m, ∑ j2 : Fin 2, M_raw (Sum.inl (Sum.inl i₀)) (Sum.inr ⟨k, j2⟩) *
          A' (Sum.inr ⟨k, j2⟩) (Sum.inl (Sum.inl i₀)))) = 0 := by
      refine Finset.sum_eq_zero fun i₀ _ ↦ ?_
      simp [M_raw]
    have hpi_sum : (∑ ipi : Fin D.n_pi,
        (((∑ j₀ : Fin D.n₀, M_raw (Sum.inl (Sum.inr ipi)) (Sum.inl (Sum.inl j₀)) *
            A' (Sum.inl (Sum.inl j₀)) (Sum.inl (Sum.inr ipi))) +
          ∑ jpi : Fin D.n_pi, M_raw (Sum.inl (Sum.inr ipi)) (Sum.inl (Sum.inr jpi)) *
            A' (Sum.inl (Sum.inr jpi)) (Sum.inl (Sum.inr ipi))) +
        ∑ k : Fin D.m, ∑ j2 : Fin 2, M_raw (Sum.inl (Sum.inr ipi)) (Sum.inr ⟨k, j2⟩) *
          A' (Sum.inr ⟨k, j2⟩) (Sum.inl (Sum.inr ipi)))) = 0 := by
      refine Finset.sum_eq_zero fun ipi _ ↦ ?_
      exact False.elim (Nat.not_lt_zero ipi.1 (hpi ▸ ipi.2))
    rw [h0_sum, hpi_sum, zero_add, zero_add]
    refine Finset.sum_nonneg fun k _ ↦ ?_
    rw [Fin.sum_univ_two]
    have hpair :
        (((∑ j₀ : Fin D.n₀, M_raw (Sum.inr ⟨k, 0⟩) (Sum.inl (Sum.inl j₀)) *
            A' (Sum.inl (Sum.inl j₀)) (Sum.inr ⟨k, 0⟩)) +
          ∑ jpi : Fin D.n_pi, M_raw (Sum.inr ⟨k, 0⟩) (Sum.inl (Sum.inr jpi)) *
            A' (Sum.inl (Sum.inr jpi)) (Sum.inr ⟨k, 0⟩)) +
        ∑ k' : Fin D.m, ∑ j2' : Fin 2, M_raw (Sum.inr ⟨k, 0⟩) (Sum.inr ⟨k', j2'⟩) *
          A' (Sum.inr ⟨k', j2'⟩) (Sum.inr ⟨k, 0⟩)) +
        (((∑ j₀ : Fin D.n₀, M_raw (Sum.inr ⟨k, 1⟩) (Sum.inl (Sum.inl j₀)) *
            A' (Sum.inl (Sum.inl j₀)) (Sum.inr ⟨k, 1⟩)) +
          ∑ jpi : Fin D.n_pi, M_raw (Sum.inr ⟨k, 1⟩) (Sum.inl (Sum.inr jpi)) *
            A' (Sum.inl (Sum.inr jpi)) (Sum.inr ⟨k, 1⟩)) +
        ∑ k' : Fin D.m, ∑ j2' : Fin 2, M_raw (Sum.inr ⟨k, 1⟩) (Sum.inr ⟨k', j2'⟩) *
          A' (Sum.inr ⟨k', j2'⟩) (Sum.inr ⟨k, 1⟩)) =
        (2 * D.angles k * Real.sin (D.angles k) + c * (Real.cos (D.angles k) - 1)) *
          (A' (Sum.inr ⟨k, 0⟩) (Sum.inr ⟨k, 0⟩) + A' (Sum.inr ⟨k, 1⟩) (Sum.inr ⟨k, 1⟩)) := by
      simp only [M_raw, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
        zero_mul, Finset.sum_const_zero, add_zero, zero_add]
      rw [Finset.sum_eq_single k, Finset.sum_eq_single k]
      · simp [Matrix.blockDiagonal'_apply, Fin.sum_univ_two,
          hA'_symm (Sum.inr ⟨k, 1⟩) (Sum.inr ⟨k, 0⟩)]
        ring
      · intro k' _ hk'; simp [Matrix.blockDiagonal'_apply, Ne.symm hk']
      · intro hmem; exact absurd (Finset.mem_univ k) hmem
      · intro k' _ hk'; simp [Matrix.blockDiagonal'_apply, Ne.symm hk']
      · intro hmem; exact absurd (Finset.mem_univ k) hmem
    rw [hpair]
    have hα_nonneg :
        0 ≤ 2 * D.angles k * Real.sin (D.angles k) + c * (Real.cos (D.angles k) - 1) := by
      have hk_le_max : D.angles k ≤ D.maxAngle := by
        have h1 : Real.toNNReal |D.signedAngles (Sum.inr ⟨k, 0⟩)| ≤
            Finset.univ.sup fun i ↦ Real.toNNReal |D.signedAngles i| :=
          Finset.le_sup (f := fun i ↦ Real.toNNReal |D.signedAngles i|) (Finset.mem_univ _)
        have h2 : (Real.toNNReal |D.signedAngles (Sum.inr ⟨k, 0⟩)| : ℝ) ≤ D.maxAngle := h1
        have hs0 : D.signedAngles (Sum.inr ⟨k, 0⟩) = D.angles k := rfl
        rw [hs0, Real.coe_toNNReal _ (abs_nonneg _), abs_of_pos (D.angles_pos k)] at h2
        exact h2
      have hmax_le_pi : D.maxAngle ≤ Real.pi :=
        (D.maxAngle_lt_pi_of_n_pi_eq_zero hpi).le
      have hcos_le : Real.cos D.maxAngle ≤ Real.cos (D.angles k) :=
        Real.cos_le_cos_of_nonneg_of_le_pi (D.angles_pos k).le hmax_le_pi hk_le_max
      have hcos_sub_nonpos : Real.cos (D.angles k) - 1 ≤ 0 := by
        linarith [Real.cos_le_one (D.angles k)]
      have hc_le : c ≤ 1 + Real.cos (D.angles k) := by
        dsimp only [c]
        linarith
      have hmul_le : (1 + Real.cos (D.angles k)) * (Real.cos (D.angles k) - 1) ≤
          c * (Real.cos (D.angles k) - 1) :=
        mul_le_mul_of_nonpos_right hc_le hcos_sub_nonpos
      have hsq_id : (1 + Real.cos (D.angles k)) * (Real.cos (D.angles k) - 1) =
          -(Real.sin (D.angles k) ^ 2) := by
        have := Real.sin_sq_add_cos_sq (D.angles k)
        linarith
      have htrig := two_mul_sin_sub_sin_sq_nonneg
        (by linarith [D.angles_pos k, Real.pi_pos]) (D.angles_lt_pi k)
      linarith
    exact mul_nonneg hα_nonneg (add_nonneg (hA'_diag_nonneg _) (hA'_diag_nonneg _))
  have h2_equiv := mul_nonneg zero_le_two hgoal_equiv
  have hneg : Matrix.trace ((D.blockDiagᵀ - 1) * A) =
      -(procrustesObj C X - procrustesMinVal C) := by
    rw [hdiff_eq, ← Matrix.trace_neg, ← Matrix.neg_mul, neg_sub]
  rw [Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    mul_add, ← hinner_eq, hneg] at h2_equiv
  linarith

/-- Proposition 4 (`\label{prop:quad_growth}`, Quadratic growth): if `X_*` is a global minimizer
of `procrustesObj C` and `X` lies in the same connected component of $\mathbb{O}(n)$
(`Even D.n_pi`), then
$$f(X) - f_* \geq \frac{2 \sigma_{\min}(C)}{\pi^2} \mathrm{dist}^2(X, X_*).$$
-/
theorem procrustes_quadratic_growth (C : Matrix n n ℝ)
    {X_star X : Matrix.orthogonalGroup n ℝ}
    (hmin : procrustesObj C X_star = procrustesMinVal C)
    (D : OrthBlockData n) (P : Matrix.orthogonalGroup n ℝ)
    (hdecomp : ((X⁻¹ * X_star : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ) =
      (P : Matrix n n ℝ) * D.blockDiag * (P : Matrix n n ℝ)ᵀ)
    (heven : Even D.n_pi) :
    (2 * sigmaMin C / Real.pi ^ 2) * orthDist X X_star ^ 2 ≤
      procrustesObj C X - procrustesMinVal C := by
  obtain ⟨U, V, σ, hσ, hsvd⟩ := exists_matrix_svd C
  have hdiff := trace_prod_sub_minVal_eq C hσ hsvd hmin X D P hdecomp
  rw [orthDist_eq_norm_signedAngles X X_star D P hdecomp heven,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), hdiff]
  let S := (U : Matrix n n ℝ) * Matrix.diagonal σ * (U : Matrix n n ℝ)ᵀ
  let A := (P : Matrix n n ℝ)ᵀ * S * (P : Matrix n n ℝ)
  let A' : Matrix (BlockIdx D.n₀ D.n_pi D.m) (BlockIdx D.n₀ D.n_pi D.m) ℝ :=
    Matrix.reindex D.equiv.symm D.equiv.symm A
  let B_raw : Matrix (BlockIdx D.n₀ D.n_pi D.m) (BlockIdx D.n₀ D.n_pi D.m) ℝ :=
    Matrix.fromBlocks
      (Matrix.fromBlocks (0 : Matrix (Fin D.n₀) (Fin D.n₀) ℝ) 0 0
        ((2 : ℝ) • (1 : Matrix (Fin D.n_pi) (Fin D.n_pi) ℝ)))
      0 0
      (Matrix.blockDiagonal' fun k : Fin D.m ↦
        let r := D.angles k
        !![1 - Real.cos r, -Real.sin r; Real.sin r, 1 - Real.cos r])
  have hB_eq : 1 - D.blockDiagᵀ = Matrix.reindex D.equiv D.equiv B_raw := by
    rw [D.blockDiag_def]
    ext i j
    have h1 : ∀ a b : BlockIdx D.n₀ D.n_pi D.m,
        (1 - (Matrix.reindex D.equiv D.equiv D.rawBlockDiag)ᵀ) (D.equiv a) (D.equiv b) =
          B_raw a b := by
      intro a b
      simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.transpose_apply,
        Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
      rcases a with (i₀ | ipi) | ⟨k₁, j₁⟩ <;> rcases b with (j₀ | jpi) | ⟨k₂, j₂⟩ <;>
        simp only [B_raw, OrthBlockData.rawBlockDiag_def, Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          Matrix.zero_apply, Matrix.one_apply, Matrix.smul_apply,
          Matrix.blockDiagonal'_apply, smul_eq_mul]
      · by_cases h : i₀ = j₀
        · subst h; simp
        · simp [h, Ne.symm h]
      · simp
      · simp
      · simp
      · by_cases h : ipi = jpi
        · subst h; simp; norm_num
        · simp [h, Ne.symm h]
      · simp
      · simp
      · simp
      · by_cases hk : k₁ = k₂
        · subst hk
          fin_cases j₁ <;> fin_cases j₂ <;> simp [rot2Block_apply]
        · simp [hk, Ne.symm hk]
    simpa only [Equiv.apply_symm_apply, OrthBlockData.rawBlockDiag_def,
      Matrix.reindex_apply, Matrix.submatrix_apply] using
      h1 (D.equiv.symm i) (D.equiv.symm j)
  have htr_reidx : Matrix.trace ((1 - D.blockDiagᵀ) * A) = Matrix.trace (B_raw * A') := by
    rw [hB_eq]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply]
    rw [← D.equiv.sum_comp]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← D.equiv.sum_comp]
    simp [A']
  have hA'_symm : ∀ a b, A' a b = A' b a := by
    intro a b
    dsimp only [A', A, S, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
    have hS_symm : Sᵀ = S := by
      simp only [S, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
        Matrix.mul_assoc]
    have hA_symm : Aᵀ = A := by
      simp only [A, Matrix.transpose_mul, Matrix.transpose_transpose, hS_symm, Matrix.mul_assoc]
    exact congrFun (congrFun hA_symm (D.equiv b)) (D.equiv a)
  have hA'_diag_ge : ∀ a, sigmaMin C ≤ A' a a := by
    intro a
    dsimp only [A', A, S, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
    let W := (P : Matrix n n ℝ)ᵀ * (U : Matrix n n ℝ)
    have hW_eq : (P : Matrix n n ℝ)ᵀ *
        ((U : Matrix n n ℝ) * Matrix.diagonal σ * (U : Matrix n n ℝ)ᵀ) *
        (P : Matrix n n ℝ) = W * Matrix.diagonal σ * Wᵀ := by
      simp only [W, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    have hdiag : (W * Matrix.diagonal σ * Wᵀ) (D.equiv a) (D.equiv a) =
        ∑ r : n, σ r * (W (D.equiv a) r) ^ 2 := by
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_eq_single x]
      · simp only [↓reduceIte]
        ring
      · intro y _ hy; simp [hy]
      · intro hmem; exact absurd (Finset.mem_univ x) hmem
    have hW_orth : W ∈ Matrix.orthogonalGroup n ℝ :=
      Submonoid.mul_mem _ (P⁻¹).2 U.2
    have hrow_sum : ∑ r : n, (W (D.equiv a) r) ^ 2 = 1 := by
      have hm := congrFun (congrFun
        ((Matrix.mem_orthogonalGroup_iff (n := n) (R := ℝ)).mp hW_orth) (D.equiv a))
        (D.equiv a)
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at hm
      simpa [sq] using hm
    rw [hW_eq, hdiag]
    calc
      sigmaMin C = sigmaMin C * ∑ r : n, (W (D.equiv a) r) ^ 2 := by
        rw [hrow_sum, mul_one]
      _ = ∑ r : n, sigmaMin C * (W (D.equiv a) r) ^ 2 := by
        rw [Finset.mul_sum]
      _ ≤ ∑ r : n, σ r * (W (D.equiv a) r) ^ 2 := by
        refine Finset.sum_le_sum fun r _ ↦ ?_
        gcongr
        exact sigmaMin_le_svd hσ hsvd r
  have htr_cos : Matrix.trace (B_raw * A') =
      ∑ a : BlockIdx D.n₀ D.n_pi D.m, (1 - Real.cos (D.signedAngles a)) * A' a a := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_sum_type,
      Fintype.sum_sigma]
    have h0_eq : (∑ i₀ : Fin D.n₀,
        (((∑ j₀ : Fin D.n₀, B_raw (Sum.inl (Sum.inl i₀)) (Sum.inl (Sum.inl j₀)) *
            A' (Sum.inl (Sum.inl j₀)) (Sum.inl (Sum.inl i₀))) +
          ∑ jpi : Fin D.n_pi, B_raw (Sum.inl (Sum.inl i₀)) (Sum.inl (Sum.inr jpi)) *
            A' (Sum.inl (Sum.inr jpi)) (Sum.inl (Sum.inl i₀))) +
        ∑ k : Fin D.m, ∑ j2 : Fin 2, B_raw (Sum.inl (Sum.inl i₀)) (Sum.inr ⟨k, j2⟩) *
          A' (Sum.inr ⟨k, j2⟩) (Sum.inl (Sum.inl i₀)))) =
        ∑ i₀ : Fin D.n₀, (1 - Real.cos (D.signedAngles (Sum.inl (Sum.inl i₀)))) *
          A' (Sum.inl (Sum.inl i₀)) (Sum.inl (Sum.inl i₀)) := by
      refine Finset.sum_congr rfl fun i₀ _ ↦ ?_
      have hs0 : D.signedAngles (Sum.inl (Sum.inl i₀)) = 0 := rfl
      simp [B_raw, hs0]
    have hpi_eq : (∑ ipi : Fin D.n_pi,
        (((∑ j₀ : Fin D.n₀, B_raw (Sum.inl (Sum.inr ipi)) (Sum.inl (Sum.inl j₀)) *
            A' (Sum.inl (Sum.inl j₀)) (Sum.inl (Sum.inr ipi))) +
          ∑ jpi : Fin D.n_pi, B_raw (Sum.inl (Sum.inr ipi)) (Sum.inl (Sum.inr jpi)) *
            A' (Sum.inl (Sum.inr jpi)) (Sum.inl (Sum.inr ipi))) +
        ∑ k : Fin D.m, ∑ j2 : Fin 2, B_raw (Sum.inl (Sum.inr ipi)) (Sum.inr ⟨k, j2⟩) *
          A' (Sum.inr ⟨k, j2⟩) (Sum.inl (Sum.inr ipi)))) =
        ∑ ipi : Fin D.n_pi, (1 - Real.cos (D.signedAngles (Sum.inl (Sum.inr ipi)))) *
          A' (Sum.inl (Sum.inr ipi)) (Sum.inl (Sum.inr ipi)) := by
      refine Finset.sum_congr rfl fun ipi _ ↦ ?_
      have hspi : D.signedAngles (Sum.inl (Sum.inr ipi)) = Real.pi := rfl
      simp only [B_raw, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, zero_mul, Finset.sum_const_zero,
        add_zero, zero_add, hspi, Real.cos_pi]
      rw [Finset.sum_eq_single ipi]
      · simp only [Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul]
        ring
      · intro jpi _ hjpi
        simp [Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, Ne.symm hjpi]
      · intro hmem; exact absurd (Finset.mem_univ ipi) hmem
    have hm_eq : (∑ k : Fin D.m, ∑ j2 : Fin 2,
        (((∑ j₀ : Fin D.n₀, B_raw (Sum.inr ⟨k, j2⟩) (Sum.inl (Sum.inl j₀)) *
            A' (Sum.inl (Sum.inl j₀)) (Sum.inr ⟨k, j2⟩)) +
          ∑ jpi : Fin D.n_pi, B_raw (Sum.inr ⟨k, j2⟩) (Sum.inl (Sum.inr jpi)) *
            A' (Sum.inl (Sum.inr jpi)) (Sum.inr ⟨k, j2⟩)) +
        ∑ k' : Fin D.m, ∑ j2' : Fin 2, B_raw (Sum.inr ⟨k, j2⟩) (Sum.inr ⟨k', j2'⟩) *
          A' (Sum.inr ⟨k', j2'⟩) (Sum.inr ⟨k, j2⟩))) =
        ∑ k : Fin D.m, ∑ j2 : Fin 2, (1 - Real.cos (D.signedAngles (Sum.inr ⟨k, j2⟩))) *
          A' (Sum.inr ⟨k, j2⟩) (Sum.inr ⟨k, j2⟩) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [B_raw, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
        zero_mul, Finset.sum_const_zero, add_zero, zero_add]
      rw [Finset.sum_eq_single k, Finset.sum_eq_single k]
      · simp [Matrix.blockDiagonal'_apply, OrthBlockData.signedAngles_inr_zero,
          OrthBlockData.signedAngles_inr_one, Real.cos_neg, Fin.sum_univ_two,
          hA'_symm (Sum.inr ⟨k, 1⟩) (Sum.inr ⟨k, 0⟩)]
      · intro k' _ hk'; simp [Matrix.blockDiagonal'_apply, Ne.symm hk']
      · intro hmem; exact absurd (Finset.mem_univ k) hmem
      · intro k' _ hk'; simp [Matrix.blockDiagonal'_apply, Ne.symm hk']
      · intro hmem; exact absurd (Finset.mem_univ k) hmem
    rw [h0_eq, hpi_eq, hm_eq]
  rw [htr_reidx, htr_cos]
  calc
    (2 * sigmaMin C / Real.pi ^ 2) * ∑ i : BlockIdx D.n₀ D.n_pi D.m, (D.signedAngles i) ^ 2
      = sigmaMin C * ∑ i : BlockIdx D.n₀ D.n_pi D.m,
          ((2 / Real.pi ^ 2) * (D.signedAngles i) ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ sigmaMin C * ∑ i : BlockIdx D.n₀ D.n_pi D.m, (1 - Real.cos (D.signedAngles i)) := by
        gcongr with i _
        · exact sigmaMin_nonneg C
        · have hbnd : -Real.pi ≤ D.signedAngles i ∧ D.signedAngles i ≤ Real.pi := by
            rcases i with (i₀ | ipi) | ⟨k, j2⟩
            · have hs0 : D.signedAngles (Sum.inl (Sum.inl i₀)) = 0 := rfl
              rw [hs0]
              exact ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩
            · have hspi : D.signedAngles (Sum.inl (Sum.inr ipi)) = Real.pi := rfl
              rw [hspi]
              exact ⟨by linarith [Real.pi_pos], le_rfl⟩
            · fin_cases j2
              · dsimp
                exact ⟨by linarith [D.angles_pos k, Real.pi_pos], (D.angles_lt_pi k).le⟩
              · dsimp
                exact ⟨by linarith [D.angles_lt_pi k], by linarith [D.angles_pos k, Real.pi_pos]⟩
          exact two_mul_div_pi_sq_mul_sq_le_one_sub_cos hbnd.1 hbnd.2
    _ = ∑ i : BlockIdx D.n₀ D.n_pi D.m,
          (1 - Real.cos (D.signedAngles i)) * sigmaMin C := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ ∑ i : BlockIdx D.n₀ D.n_pi D.m, (1 - Real.cos (D.signedAngles i)) * A' i i := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have h1cos : 0 ≤ 1 - Real.cos (D.signedAngles i) :=
          sub_nonneg.mpr (Real.cos_le_one _)
        exact mul_le_mul_of_nonneg_left (hA'_diag_ge i) h1cos

/-- Proposition 5 (`\label{prop:wqsc}`, Weak-quasi-strong-convexity): under the hypotheses of
Propositions 3 and 4 (`X_*` a global minimizer and `D.n_pi = 0`), with
$a(X) := \frac{1 + \cos(|r|_{\max})}{4}$ and $\mu := \frac{4 \sigma_{\min}(C)}{\pi^2}$,
$$f(X) - f_* \leq \frac{1}{a(X)} \langle \mathrm{grad}\,f(X), -\log_X(X_*) \rangle -
  \frac{\mu}{2} \mathrm{dist}^2(X, X_*).$$
-/
theorem procrustes_wqsc (C : Matrix n n ℝ)
    {X_star X : Matrix.orthogonalGroup n ℝ}
    (hmin : procrustesObj C X_star = procrustesMinVal C)
    (D : OrthBlockData n) (P : Matrix.orthogonalGroup n ℝ)
    (hdecomp : ((X⁻¹ * X_star : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ) =
      (P : Matrix n n ℝ) * D.blockDiag * (P : Matrix n n ℝ)ᵀ)
    (hpi : D.n_pi = 0) :
    let a := (1 + Real.cos D.maxAngle) / 4
    let μ := 4 * sigmaMin C / Real.pi ^ 2
    procrustesObj C X - procrustesMinVal C ≤
      (1 / a) * Matrix.trace ((-orthLog X X_star)ᵀ * procrustesGrad C X) -
        (μ / 2) * orthDist X X_star ^ 2 := by
  dsimp only
  have heven : Even D.n_pi := by simp [hpi]
  have hwqc := procrustes_geodesic_wqc C hmin D P hdecomp hpi
  have hqg := procrustes_quadratic_growth C hmin D P hdecomp heven
  have hmax_lt_pi : D.maxAngle < Real.pi := D.maxAngle_lt_pi_of_n_pi_eq_zero hpi
  have hcos_gt : -1 < Real.cos D.maxAngle := by
    rw [← Real.cos_pi]
    refine Real.cos_lt_cos_of_nonneg_of_le_pi ?_ le_rfl hmax_lt_pi
    exact NNReal.coe_nonneg _
  have ha_pos : 0 < (1 + Real.cos D.maxAngle) / 4 := by linarith
  have hne : 1 + Real.cos D.maxAngle ≠ 0 := by linarith
  have h1 : (1 / ((1 + Real.cos D.maxAngle) / 4)) *
      Matrix.trace ((-orthLog X X_star)ᵀ * procrustesGrad C X) ≥
      2 * (procrustesObj C X - procrustesMinVal C) := by
    have hmul : 4 * ((1 / 2 : ℝ) * (1 + Real.cos D.maxAngle) *
        (procrustesObj C X - procrustesMinVal C)) ≤
        4 * Matrix.trace ((-orthLog X X_star)ᵀ * procrustesGrad C X) := by linarith
    have hdiv := div_le_div_of_nonneg_right hmul
      (by linarith : (0 : ℝ) < 1 + Real.cos D.maxAngle).le
    have hLHS : 4 * ((1 / 2 : ℝ) * (1 + Real.cos D.maxAngle) *
        (procrustesObj C X - procrustesMinVal C)) / (1 + Real.cos D.maxAngle) =
        2 * (procrustesObj C X - procrustesMinVal C) := by
      field_simp [hne]
      ring
    have hRHS : 4 * Matrix.trace ((-orthLog X X_star)ᵀ * procrustesGrad C X) /
        (1 + Real.cos D.maxAngle) =
        (1 / ((1 + Real.cos D.maxAngle) / 4)) *
          Matrix.trace ((-orthLog X X_star)ᵀ * procrustesGrad C X) := by
      field_simp [hne]
    linarith
  have h2 : (4 * sigmaMin C / Real.pi ^ 2 / 2) * orthDist X X_star ^ 2 ≤
      procrustesObj C X - procrustesMinVal C := by
    have heq : (4 * sigmaMin C / Real.pi ^ 2 / 2) * orthDist X X_star ^ 2 =
        (2 * sigmaMin C / Real.pi ^ 2) * orthDist X X_star ^ 2 := by ring
    linarith
  linarith

end ConvexityProperties

end Papers.arxiv_2412_13990
