module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianming Wang, Ke Wei, "Leave-One-Out
   Analysis for Nonconvex Robust Matrix Completion with General Thresholding Functions",
   arXiv:2407.19446 (v1), https://arxiv.org/abs/2407.19446v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.JordanWielandtProcrustes
public import Papers.arxiv_2407_19446.Helpers

import PaperLib.Analysis.Matrix.MatrixSign.EckartYoung

/-!
# Entrywise $\ell_\infty$ SVD Perturbation Lemma (`arXiv:2407.19446v1`)

Orthogonal Procrustes SVD polar factor utilities and the entrywise $\ell_\infty$ rank-$r$ SVD
perturbation bound (`\label{lem:L_infinity}`, Section 3 and Appendix A.2).

## Main declarations

* `svdPolar`, `exists_svd_svdPolar`, `frobNorm_sub_mul_svdPolar_le`: orthogonal Procrustes SVD
  polar factor and Frobenius minimality.
* `linf_perturbation_bound`: Lemma 1 (`\label{lem:L_infinity}`, Appendix A.2).

## Source correspondence

Compiled source `main.tex` (`arXiv:2407.19446v1`):
* Section 3 and Appendix A.2.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_19446

open Matrix
open scoped InnerProductSpace Matrix.Norms.Frobenius

/-! ### 1. Orthogonal Procrustes SVD Polar Factor -/

section SvdPolar

/-- Orthogonal polar factor $G = A B^{\mathsf{T}} \in \mathcal{O}(r)$ extracted from a real SVD
$X = A \widetilde{\Sigma} B^{\mathsf{T}}$ of $X \in \mathbb{R}^{r \times r}$. -/
noncomputable def svdPolar {r : ℕ} (X : Matrix (Fin r) (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  let h := Matrix.exists_real_svd X
  h.choose * (h.choose_spec.choose)ᵀ

theorem svdPolar_def {r : ℕ} (X : Matrix (Fin r) (Fin r) ℝ) :
    svdPolar X = (Matrix.exists_real_svd X).choose *
      ((Matrix.exists_real_svd X).choose_spec.choose)ᵀ := by rfl

/-- Real SVD decomposition witness for `svdPolar X`. -/
theorem exists_svd_svdPolar {r : ℕ} (X : Matrix (Fin r) (Fin r) ℝ) :
    ∃ (A B : Matrix (Fin r) (Fin r) ℝ) (σ : Fin r → ℝ),
      Aᵀ * A = 1 ∧ Bᵀ * B = 1 ∧ (∀ k, 0 ≤ σ k) ∧
        X = A * Matrix.diagonal σ * Bᵀ ∧ svdPolar X = A * Bᵀ := by
  let h := Matrix.exists_real_svd X
  let A := h.choose
  let B := h.choose_spec.choose
  let σ := h.choose_spec.choose_spec.choose
  obtain ⟨hA, hB, hσ, hX⟩ := h.choose_spec.choose_spec.choose_spec
  exact ⟨A, B, σ, hA, hB, hσ, hX, rfl⟩

/-- `svdPolar X` has orthonormal columns: $(G)^{\mathsf{T}} G = I_r$. -/
theorem svdPolar_transpose_mul_self {r : ℕ} (X : Matrix (Fin r) (Fin r) ℝ) :
    (svdPolar X)ᵀ * svdPolar X = 1 := by
  obtain ⟨A, B, _, hA, hB, _, _, hG⟩ := exists_svd_svdPolar X
  rw [hG, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
    ← Matrix.mul_assoc Aᵀ A Bᵀ, hA, Matrix.one_mul, mul_eq_one_comm.mp hB]

/-- `svdPolar X` has orthonormal rows: $G (G)^{\mathsf{T}} = I_r$. -/
theorem svdPolar_mul_transpose_self {r : ℕ} (X : Matrix (Fin r) (Fin r) ℝ) :
    svdPolar X * (svdPolar X)ᵀ = 1 :=
  mul_eq_one_comm.mp (svdPolar_transpose_mul_self X)

theorem spectralNorm_svdPolar_le_one {r : ℕ} (X : Matrix (Fin r) (Fin r) ℝ) :
    Matrix.spectralNorm (svdPolar X) ≤ 1 :=
  spectralNorm_le_one_of_orthonormalCols (svdPolar_transpose_mul_self X)

/-- Any SVD polar factor $A B^{\mathsf{T}}$ of $c (F_2^{\mathsf{T}} F_1)$ ($c > 0$) minimizes
$\lVert F_1 - F_2 Q\rVert_{\mathrm{F}}$ over all orthogonal $Q \in \mathcal{O}(r)$. -/
theorem frobNorm_sub_mul_svd_polar_le {d : Type*} [Fintype d] {r : ℕ}
    (F₁ F₂ : Matrix d (Fin r) ℝ) {c : ℝ} (hc : 0 < c)
    {A B Q : Matrix (Fin r) (Fin r) ℝ} {σ : Fin r → ℝ}
    (hA : Aᵀ * A = 1) (hB : Bᵀ * B = 1) (hσ : ∀ k, 0 ≤ σ k)
    (hSVD : c • (F₂ᵀ * F₁) = A * Matrix.diagonal σ * Bᵀ) (hQ : Qᵀ * Q = 1) :
    frobNorm (F₁ - F₂ * (A * Bᵀ)) ≤ frobNorm (F₁ - F₂ * Q) := by
  have hG_orth : (A * Bᵀ)ᵀ * (A * Bᵀ) = 1 := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc Aᵀ A Bᵀ, hA, Matrix.one_mul, mul_eq_one_comm.mp hB]
  have hmem_c : B * Aᵀ ∈ Matrix.traceMaximizerSet (c • (F₂ᵀ * F₁)) :=
    Matrix.mul_transpose_mem_traceMaximizerSet_of_svd hA hB hσ hSVD
  rw [Matrix.traceMaximizerSet_smul_of_pos hc] at hmem_c
  have hmem : A * Bᵀ ∈ Matrix.traceMaximizerSet (F₁ᵀ * F₂) := by
    rw [Matrix.mem_traceMaximizerSet_transpose_iff]
    simpa [Matrix.transpose_mul] using hmem_c
  refine (sq_le_sq₀ (frobNorm_nonneg _) (frobNorm_nonneg _)).mp ?_
  rw [frobNorm_def, frobNorm_def,
    (Matrix.frobenius_sub_mul_sq_eq_iff_mem_traceMaximizerSet F₁ F₂ hG_orth).mpr hmem]
  exact Matrix.frobenius_sub_mul_sq_ge F₁ F₂ hQ

/-- `svdPolar (c • (F₂ᵀ * F₁))` minimizes $\lVert F_1 - F_2 Q\rVert_{\mathrm{F}}$ over orthogonal
$Q$ whenever $c > 0$. -/
theorem frobNorm_sub_mul_svdPolar_le {d : Type*} [Fintype d] {r : ℕ}
    (F₁ F₂ : Matrix d (Fin r) ℝ) {c : ℝ} (hc : 0 < c)
    {Q : Matrix (Fin r) (Fin r) ℝ} (hQ : Qᵀ * Q = 1) :
    frobNorm (F₁ - F₂ * svdPolar (c • (F₂ᵀ * F₁))) ≤ frobNorm (F₁ - F₂ * Q) := by
  obtain ⟨A, B, σ, hA, hB, hσ, hSVD, hG⟩ := exists_svd_svdPolar (c • (F₂ᵀ * F₁))
  rw [hG]
  exact frobNorm_sub_mul_svd_polar_le F₁ F₂ hc hA hB hσ hSVD hQ

end SvdPolar

/-! ### 2. Entrywise $\ell_\infty$ Perturbation Bound -/

section LInfPerturbation

private lemma singularValue_Lstar_eq {n r : ℕ} (P : RMCProblem n r) (k : Fin r) :
    Matrix.singularValue P.Lstar k = P.σstar k := by
  have hU : P.Ustar.IsOrthonormalCols := Matrix.isOrthonormalCols_iff.mpr P.hU_orth
  have hV : P.Vstar.IsOrthonormalCols := Matrix.isOrthonormalCols_iff.mpr P.hV_orth
  rw [P.hL_eq, Matrix.mul_assoc, hU.singularValue_mul_left, hV.singularValue_mul_transpose_right,
    Matrix.singularValue_def, Matrix.toEuclideanLin_eq_toLin_orthonormal]
  simpa only [Equiv.refl_apply, Real.norm_eq_abs, abs_of_pos (P.hσ_pos _)] using
    Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun (Fin r) ℝ) P.σstar (Equiv.refl _)
      (by simpa only [Equiv.refl_apply, Real.norm_eq_abs, abs_of_pos (P.hσ_pos _)] using
        P.hσ_anti) k

private lemma singularValue_svd_eq_of_antitone {n r : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    {U V : Matrix (Fin n) (Fin r) ℝ} {σ : Fin r → ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hσ_nn : ∀ k, 0 ≤ σ k) (hσ_anti : Antitone σ)
    (hL : L = U * Matrix.diagonal σ * Vᵀ) (k : Fin r) :
    Matrix.singularValue L k = σ k := by
  have hU' : U.IsOrthonormalCols := Matrix.isOrthonormalCols_iff.mpr hU
  have hV' : V.IsOrthonormalCols := Matrix.isOrthonormalCols_iff.mpr hV
  rw [hL, Matrix.mul_assoc, hU'.singularValue_mul_left, hV'.singularValue_mul_transpose_right,
    Matrix.singularValue_def, Matrix.toEuclideanLin_eq_toLin_orthonormal]
  simpa only [Equiv.refl_apply, Real.norm_eq_abs, abs_of_nonneg (hσ_nn _)] using
    Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun (Fin r) ℝ) σ (Equiv.refl _)
      (by simpa only [Equiv.refl_apply, Real.norm_eq_abs, abs_of_nonneg (hσ_nn _)] using hσ_anti) k

private lemma compactSVD_truncatedSVD_bridge {n r : ℕ} (P : RMCProblem n r)
    {E : Matrix (Fin n) (Fin n) ℝ} (hE : Matrix.spectralNorm E ≤ P.σr / 2)
    {U V : Matrix (Fin n) (Fin r) ℝ} {σ : Fin r → ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hσ_nn : ∀ k, 0 ≤ σ k) (hσ_anti : Antitone σ)
    (hL : (P.Lstar + E).truncatedSVD r = U * Matrix.diagonal σ * Vᵀ) :
    (∀ k : Fin r, σ k = Matrix.singularValue (P.Lstar + E) k) ∧
      (∀ k : Fin r, 0 < σ k) ∧
      (P.Lstar + E) * V = U * Matrix.diagonal σ ∧
      (P.Lstar + E)ᵀ * U = V * Matrix.diagonal σ ∧
      (∀ z ∈ (LinearMap.range ((1 / Real.sqrt 2) • Matrix.fromRows U V).toEuclideanLin)ᗮ,
        ⟪z, (Matrix.blockDilation (P.Lstar + E)).toEuclideanLin z⟫_ℝ ≤
          Matrix.singularValue (P.Lstar + E) r * ‖z‖ ^ 2) := by
  let M := P.Lstar + E
  have hM_pos : ∀ k : Fin r, 0 < Matrix.singularValue M k := fun k ↦ by
    have hw := (abs_sub_le_iff.mp (Matrix.abs_singularValue_sub_le M P.Lstar k)).2
    rw [singularValue_Lstar_eq P k, show M - P.Lstar = E by dsimp [M]; abel] at hw
    linarith [P.σr_pos, P.σr_le_σstar k]
  have hσ_eq : ∀ k : Fin r, σ k = Matrix.singularValue M k := fun k ↦ by
    rw [← singularValue_svd_eq_of_antitone hU hV hσ_nn hσ_anti hL k,
      Matrix.singularValue_def, PaperLib.Matrix.singularValues_truncatedSVD,
      ite_eq_left_iff.mpr (fun hk ↦ absurd k.2 hk), ← Matrix.singularValue_def]
  have hσ_pos : ∀ k : Fin r, 0 < σ k := fun k ↦ (hσ_eq k).symm ▸ hM_pos k
  have hr_n : r ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; exact P.hr_lt.le
  let U₀ := Matrix.topLeftSingularCols M r
  let V₀ := Matrix.topRightSingularCols M r
  let σ₀ := Matrix.topSingularValues M r
  have hU₀ : U₀.IsOrthonormalCols := Matrix.topLeftSingularCols_isOrthonormalCols hM_pos
  have hV₀ : V₀.IsOrthonormalCols := Matrix.topRightSingularCols_isOrthonormalCols M hr_n
  have hSVD₀ : U₀ * Matrix.diagonal σ₀ * V₀ᵀ = M.truncatedSVD r :=
    Matrix.topLeftSingularCols_mul_diagonal_mul_transpose_topRightSingularCols M hr_n
  have hMV₀ : M * V₀ = U₀ * Matrix.diagonal σ₀ := Matrix.mul_topRightSingularCols M hr_n
  have hMtU₀ : Mᵀ * U₀ = V₀ * Matrix.diagonal σ₀ := Matrix.transpose_mul_topLeftSingularCols M hr_n
  have hDinv : Matrix.diagonal σ * Matrix.diagonal (fun k ↦ (σ k)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext a b; by_cases hab : a = b
    · subst hab; simp [(hσ_pos a).ne']
    · simp [Matrix.diagonal, hab]
  have hV_rel : V = V₀ * (Matrix.diagonal σ₀ * (U₀ᵀ * U) * Matrix.diagonal (fun k ↦ (σ k)⁻¹)) := by
    have hLtU : (M.truncatedSVD r)ᵀ * U = V * Matrix.diagonal σ := by
      rw [hL, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.diagonal_transpose, Matrix.mul_assoc, Matrix.mul_assoc, hU, Matrix.mul_one]
    have hLtU₀ : (M.truncatedSVD r)ᵀ * U = V₀ * (Matrix.diagonal σ₀ * (U₀ᵀ * U)) := by
      rw [← hSVD₀, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.diagonal_transpose]
      simp only [Matrix.mul_assoc]
    calc V = V * (Matrix.diagonal σ * Matrix.diagonal (fun k ↦ (σ k)⁻¹)) := by
            rw [hDinv, Matrix.mul_one]
      _ = ((M.truncatedSVD r)ᵀ * U) * Matrix.diagonal (fun k ↦ (σ k)⁻¹) := by
            rw [← Matrix.mul_assoc, hLtU]
      _ = V₀ * (Matrix.diagonal σ₀ * (U₀ᵀ * U) * Matrix.diagonal (fun k ↦ (σ k)⁻¹)) := by
            rw [hLtU₀]; simp only [Matrix.mul_assoc]
  have hU_rel : U = U₀ * (Matrix.diagonal σ₀ * (V₀ᵀ * V) * Matrix.diagonal (fun k ↦ (σ k)⁻¹)) := by
    have hLV : M.truncatedSVD r * V = U * Matrix.diagonal σ := by
      rw [hL, Matrix.mul_assoc, hV, Matrix.mul_one]
    have hLV₀ : M.truncatedSVD r * V = U₀ * (Matrix.diagonal σ₀ * (V₀ᵀ * V)) := by
      rw [← hSVD₀]; simp only [Matrix.mul_assoc]
    calc U = U * (Matrix.diagonal σ * Matrix.diagonal (fun k ↦ (σ k)⁻¹)) := by
            rw [hDinv, Matrix.mul_one]
      _ = (M.truncatedSVD r * V) * Matrix.diagonal (fun k ↦ (σ k)⁻¹) := by
            rw [← Matrix.mul_assoc, hLV]
      _ = U₀ * (Matrix.diagonal σ₀ * (V₀ᵀ * V) * Matrix.diagonal (fun k ↦ (σ k)⁻¹)) := by
            rw [hLV₀]; simp only [Matrix.mul_assoc]
  have hMV : M * V = U * Matrix.diagonal σ := by
    calc M * V = (M * V₀) *
            (Matrix.diagonal σ₀ * (U₀ᵀ * U) * Matrix.diagonal (fun k ↦ (σ k)⁻¹)) := by
            rw [hV_rel, ← Matrix.mul_assoc]
      _ = (U₀ * Matrix.diagonal σ₀ * V₀ᵀ) * V₀ *
            (Matrix.diagonal σ₀ * (U₀ᵀ * U) * Matrix.diagonal (fun k ↦ (σ k)⁻¹)) := by
            rw [hMV₀, Matrix.mul_assoc (U₀ * Matrix.diagonal σ₀),
              Matrix.isOrthonormalCols_iff.mp hV₀, Matrix.mul_one]
      _ = M.truncatedSVD r * V := by
            rw [hSVD₀, Matrix.mul_assoc (M.truncatedSVD r), ← hV_rel]
      _ = U * Matrix.diagonal σ := by rw [hL, Matrix.mul_assoc, hV, Matrix.mul_one]
  have hMtU : Mᵀ * U = V * Matrix.diagonal σ := by
    calc Mᵀ * U = (Mᵀ * U₀) *
            (Matrix.diagonal σ₀ * (V₀ᵀ * V) * Matrix.diagonal (fun k ↦ (σ k)⁻¹)) := by
            rw [hU_rel, ← Matrix.mul_assoc]
      _ = (M.truncatedSVD r)ᵀ * U₀ *
            (Matrix.diagonal σ₀ * (V₀ᵀ * V) * Matrix.diagonal (fun k ↦ (σ k)⁻¹)) := by
            rw [hMtU₀, ← hSVD₀, Matrix.transpose_mul, Matrix.transpose_mul,
              Matrix.transpose_transpose, Matrix.diagonal_transpose]
            simp only [Matrix.mul_assoc, Matrix.isOrthonormalCols_iff.mp hU₀, Matrix.mul_one]
      _ = (M.truncatedSVD r)ᵀ * U := by
            rw [Matrix.mul_assoc ((M.truncatedSVD r)ᵀ), ← hU_rel]
      _ = V * Matrix.diagonal σ := by
            rw [hL, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
              Matrix.diagonal_transpose, Matrix.mul_assoc, Matrix.mul_assoc, hU, Matrix.mul_one]
  let F_half := (1 / Real.sqrt 2) • Matrix.fromRows U V
  let F₀_half := (1 / Real.sqrt 2) • Matrix.fromRows U₀ V₀
  have hU' : U.IsOrthonormalCols := Matrix.isOrthonormalCols_iff.mpr hU
  have hV' : V.IsOrthonormalCols := Matrix.isOrthonormalCols_iff.mpr hV
  have hF_orth : F_half.IsOrthonormalCols := Matrix.halfScaleFromRows_isOrthonormalCols hU' hV'
  have hF₀_orth : F₀_half.IsOrthonormalCols := Matrix.halfScaleFromRows_isOrthonormalCols hU₀ hV₀
  have hBL_F : Matrix.blockDilation (M.truncatedSVD r) * F_half = F_half * Matrix.diagonal σ :=
    Matrix.blockDilation_truncatedSVD_mul_halfScaleFromRows M hU' hV' hL.symm
  have hBL_F₀ : Matrix.blockDilation (M.truncatedSVD r) * F₀_half = F₀_half * Matrix.diagonal σ₀ :=
    Matrix.blockDilation_truncatedSVD_mul_halfScaleFromRows M hU₀ hV₀ hSVD₀
  have hrange_sub : LinearMap.range F_half.toEuclideanLin ≤
      LinearMap.range F₀_half.toEuclideanLin := by
    rintro _ ⟨w, rfl⟩
    have hw_basis (k : Fin r) :
        F_half.toEuclideanLin (EuclideanSpace.single k 1) ∈
          LinearMap.range F₀_half.toEuclideanLin := by
      let x := F_half.toEuclideanLin (EuclideanSpace.single k 1)
      let y := ((1 - F₀_half * F₀_halfᵀ).toEuclideanLin) x
      have hy_proj : y = (LinearMap.range F₀_half.toEuclideanLin)ᗮ.starProjection x := by
        rw [← hF₀_orth.toEuclideanLin_one_sub_mul_transpose_eq_starProjection]; rfl
      have hy_orth : y ∈ (LinearMap.range F₀_half.toEuclideanLin)ᗮ :=
        hy_proj ▸ Submodule.starProjection_apply_mem _ x
      have hcomm : (1 - F₀_half * F₀_halfᵀ) * Matrix.blockDilation (M.truncatedSVD r) =
          Matrix.blockDilation (M.truncatedSVD r) * (1 - F₀_half * F₀_halfᵀ) := by
        have hsym : (Matrix.blockDilation (M.truncatedSVD r))ᵀ =
            Matrix.blockDilation (M.truncatedSVD r) := by
          simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
            Matrix.isHermitian_blockDilation (M.truncatedSVD r)
        have hF₀T : F₀_halfᵀ * Matrix.blockDilation (M.truncatedSVD r) =
            Matrix.diagonal σ₀ * F₀_halfᵀ := by
          simpa only [Matrix.transpose_mul, hsym, Matrix.diagonal_transpose] using
            congrArg Matrix.transpose hBL_F₀
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
          Matrix.mul_assoc F₀_half F₀_halfᵀ, hF₀T, ← Matrix.mul_assoc F₀_half,
          ← hBL_F₀, Matrix.mul_assoc]
      have hx_eig : (Matrix.blockDilation (M.truncatedSVD r)).toEuclideanLin x = σ k • x := by
        have hm : ∀ (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
            (B : Matrix (Fin n ⊕ Fin n) (Fin r) ℝ) (v : EuclideanSpace ℝ (Fin r)),
            A.toEuclideanLin (B.toEuclideanLin v) = (A * B).toEuclideanLin v := fun A B v ↦ by
          ext idx; exact congrFun (Matrix.mulVec_mulVec v.ofLp A B) idx
        rw [hm, hBL_F]
        ext idx
        change ((F_half * Matrix.diagonal σ) *ᵥ (EuclideanSpace.single k 1).ofLp) idx =
          σ k * (F_half *ᵥ (EuclideanSpace.single k 1).ofLp) idx
        rw [← Matrix.mulVec_mulVec]
        have hds : Matrix.diagonal σ *ᵥ (EuclideanSpace.single k 1).ofLp =
            σ k • (EuclideanSpace.single k 1).ofLp := by
          ext j; by_cases hjk : j = k <;> simp [Matrix.mulVec_diagonal, hjk]
        rw [hds, Matrix.mulVec_smul]; rfl
      have hy_eig : (Matrix.blockDilation (M.truncatedSVD r)).toEuclideanLin y = σ k • y := by
        have hm : ∀ (A B : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
            (v : EuclideanSpace ℝ (Fin n ⊕ Fin n)),
            A.toEuclideanLin (B.toEuclideanLin v) = (A * B).toEuclideanLin v := fun A B v ↦ by
          ext idx; exact congrFun (Matrix.mulVec_mulVec v.ofLp A B) idx
        dsimp only [y]
        rw [hm, ← hcomm, ← hm, hx_eig, map_smul]
      have hle0 := Matrix.inner_blockDilation_truncatedSVD_le_zero_of_mem_orthogonal hM_pos hy_orth
      rw [hy_eig, inner_smul_right, real_inner_self_eq_norm_sq] at hle0
      have hy0 : y = 0 := by
        have hnorm0 : ‖y‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hle0 (hσ_pos k)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnorm0 (sq_nonneg _)))
      refine ⟨F₀_halfᵀ.toEuclideanLin x, ?_⟩
      have hy_expand : y = x - F₀_half.toEuclideanLin (F₀_halfᵀ.toEuclideanLin x) := by
        ext idx
        change ((1 - F₀_half * F₀_halfᵀ) *ᵥ x.ofLp) idx =
          x.ofLp idx - (F₀_half *ᵥ (F₀_halfᵀ *ᵥ x.ofLp)) idx
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]; rfl
      rw [hy_expand, sub_eq_zero] at hy0
      exact hy0.symm
    have hw_sum : w = ∑ k : Fin r, w.ofLp k • EuclideanSpace.single k (1 : ℝ) := by
      ext k; simp [Pi.single_apply]
    rw [hw_sum, map_sum]
    refine Submodule.sum_mem (LinearMap.range F₀_half.toEuclideanLin) fun k _ ↦ ?_
    have hsmul : F_half.toEuclideanLin (w.ofLp k • EuclideanSpace.single k (1 : ℝ)) =
        w.ofLp k • F_half.toEuclideanLin (EuclideanSpace.single k (1 : ℝ)) :=
      LinearMap.map_smul F_half.toEuclideanLin (w.ofLp k) _
    rw [hsmul]
    exact Submodule.smul_mem (LinearMap.range F₀_half.toEuclideanLin) (w.ofLp k) (hw_basis k)
  have hrange_eq : LinearMap.range F_half.toEuclideanLin =
      LinearMap.range F₀_half.toEuclideanLin := by
    refine Submodule.eq_of_le_of_finrank_eq hrange_sub ?_
    have hinj : Function.Injective F_half.toEuclideanLin := fun u v huv ↦ by
      have h1 : F_halfᵀ.toEuclideanLin (F_half.toEuclideanLin u) =
          F_halfᵀ.toEuclideanLin (F_half.toEuclideanLin v) := congrArg _ huv
      have hl : ∀ z, F_halfᵀ.toEuclideanLin (F_half.toEuclideanLin z) = z := fun z ↦ by
        ext k
        change (F_halfᵀ *ᵥ (F_half *ᵥ z.ofLp)) k = z.ofLp k
        rw [Matrix.mulVec_mulVec, Matrix.isOrthonormalCols_iff.mp hF_orth, Matrix.one_mulVec]
      rwa [hl, hl] at h1
    have hinj₀ : Function.Injective F₀_half.toEuclideanLin := fun u v huv ↦ by
      have h1 : F₀_halfᵀ.toEuclideanLin (F₀_half.toEuclideanLin u) =
          F₀_halfᵀ.toEuclideanLin (F₀_half.toEuclideanLin v) := congrArg _ huv
      have hl : ∀ z, F₀_halfᵀ.toEuclideanLin (F₀_half.toEuclideanLin z) = z := fun z ↦ by
        ext k
        change (F₀_halfᵀ *ᵥ (F₀_half *ᵥ z.ofLp)) k = z.ofLp k
        rw [Matrix.mulVec_mulVec, Matrix.isOrthonormalCols_iff.mp hF₀_orth, Matrix.one_mulVec]
      rwa [hl, hl] at h1
    rw [LinearMap.finrank_range_of_inj hinj, LinearMap.finrank_range_of_inj hinj₀]
  refine ⟨hσ_eq, hσ_pos, hMV, hMtU, fun z hz ↦ ?_⟩
  rw [hrange_eq] at hz
  exact Matrix.inner_blockDilation_le_singularValue_of_mem_orthogonal hM_pos hz

/-- Entrywise $\ell_\infty$ perturbation bound for rank-$r$ SVD:
for $L = \mathcal{P}_r(L^\star + E)$ with compact SVD $L = U \Sigma V^{\mathsf{T}}$ and Procrustes
rotation $G = A B^{\mathsf{T}}$ from
$(F^\star)^{\mathsf{T}} F = A \widetilde{\Sigma} B^{\mathsf{T}}$, if
$\lVert E\rVert_2 \le \frac{1}{2}\sigma_r^\star$, then
$\lVert L - L^\star\rVert_\infty \le \lVert \Delta\rVert_{2,\infty}(\lVert F\rVert_{2,\infty} +
\lVert F^\star\rVert_{2,\infty})\lVert \Sigma\rVert_2 +
(3 + 4\kappa)\lVert F^\star\rVert_{2,\infty}^2 \lVert E\rVert_2$. -/
theorem linf_perturbation_bound {n r : ℕ} (P : RMCProblem n r)
    (E : Matrix (Fin n) (Fin n) ℝ)
    {U V : Matrix (Fin n) (Fin r) ℝ} {σ : Fin r → ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hσ_nn : ∀ k, 0 ≤ σ k) (hσ_anti : Antitone σ)
    (hL : (P.Lstar + E).truncatedSVD r = U * Matrix.diagonal σ * Vᵀ)
    {A B : Matrix (Fin r) (Fin r) ℝ} {σtilde : Fin r → ℝ}
    (hA : Aᵀ * A = 1) (hB : Bᵀ * B = 1) (hσtilde_nn : ∀ k, 0 ≤ σtilde k)
    (hSVD_H : (Matrix.fromRows P.Ustar P.Vstar)ᵀ * Matrix.fromRows U V =
      A * Matrix.diagonal σtilde * Bᵀ)
    (hE : Matrix.spectralNorm E ≤ P.σr / 2) :
    let Fstar := Matrix.fromRows P.Ustar P.Vstar
    let F := Matrix.fromRows U V
    let G := A * Bᵀ
    let Δ := F - Fstar * G
    maxAbsNorm ((P.Lstar + E).truncatedSVD r - P.Lstar) ≤
      Δ.maxRowEuclideanNorm * (F.maxRowEuclideanNorm + Fstar.maxRowEuclideanNorm) *
          Matrix.spectralNorm (Matrix.diagonal σ) +
        (3 + 4 * P.κ) * Fstar.maxRowEuclideanNorm ^ 2 * Matrix.spectralNorm E := by
  intro Fstar F G Δ
  obtain ⟨hσ_eq, _, hMV, hMtU, hM_orth⟩ :=
    compactSVD_truncatedSVD_bridge P hE hU hV hσ_nn hσ_anti hL
  have hG_orth : Gᵀ * G = 1 := by
    dsimp only [G]
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc Aᵀ A Bᵀ, hA, Matrix.one_mul, mul_eq_one_comm.mp hB]
  have hG_orth' : G * Gᵀ = 1 := mul_eq_one_comm.mp hG_orth
  have hG_norm : Matrix.spectralNorm G ≤ 1 := spectralNorm_le_one_of_orthonormalCols hG_orth
  have hGt_norm : Matrix.spectralNorm Gᵀ ≤ 1 := by
    rw [Matrix.spectralNorm_transpose]; exact hG_norm
  let ΔU : Matrix (Fin n) (Fin r) ℝ := U - P.Ustar * G
  let ΔV : Matrix (Fin n) (Fin r) ℝ := V - P.Vstar * G
  have hΔ_eq : Δ = Matrix.fromRows ΔU ΔV := by
    dsimp only [Δ, F, Fstar, ΔU, ΔV]
    rw [Matrix.fromRows_mul]
    ext (i | i) k <;> simp
  have hΔU_le : ΔU.maxRowEuclideanNorm ≤ Δ.maxRowEuclideanNorm := by
    rw [hΔ_eq, maxRowEuclideanNorm_fromRows]; exact le_max_left _ _
  have hΔV_le : ΔV.maxRowEuclideanNorm ≤ Δ.maxRowEuclideanNorm := by
    rw [hΔ_eq, maxRowEuclideanNorm_fromRows]; exact le_max_right _ _
  have hU_le : U.maxRowEuclideanNorm ≤ F.maxRowEuclideanNorm := by
    dsimp only [F]; rw [maxRowEuclideanNorm_fromRows]; exact le_max_left _ _
  have hV_le : V.maxRowEuclideanNorm ≤ F.maxRowEuclideanNorm := by
    dsimp only [F]; rw [maxRowEuclideanNorm_fromRows]; exact le_max_right _ _
  have hUs_le : P.Ustar.maxRowEuclideanNorm ≤ Fstar.maxRowEuclideanNorm := by
    dsimp only [Fstar]; rw [maxRowEuclideanNorm_fromRows]; exact le_max_left _ _
  have hVs_le : P.Vstar.maxRowEuclideanNorm ≤ Fstar.maxRowEuclideanNorm := by
    dsimp only [Fstar]; rw [maxRowEuclideanNorm_fromRows]; exact le_max_right _ _
  have hUsG_le : (P.Ustar * G).maxRowEuclideanNorm ≤ Fstar.maxRowEuclideanNorm :=
    (maxRowEuclideanNorm_mul_le P.Ustar G).trans
      ((mul_le_of_le_one_right P.Ustar.maxRowEuclideanNorm_nonneg hG_norm).trans hUs_le)
  have hVsG_le : (P.Vstar * G).maxRowEuclideanNorm ≤ Fstar.maxRowEuclideanNorm :=
    (maxRowEuclideanNorm_mul_le P.Vstar G).trans
      ((mul_le_of_le_one_right P.Vstar.maxRowEuclideanNorm_nonneg hG_norm).trans hVs_le)
  let R₁ := ΔU * Matrix.diagonal σ * Vᵀ
  let R₂ := (P.Ustar * G) * Matrix.diagonal σ * ΔVᵀ
  let R₃ := (P.Ustar * G) * (Matrix.diagonal σ - Matrix.diagonal P.σstar) * (P.Vstar * G)ᵀ
  let R₄ := P.Ustar * (G * Matrix.diagonal P.σstar * Gᵀ - Matrix.diagonal P.σstar) * P.Vstarᵀ
  have hdecomp : (P.Lstar + E).truncatedSVD r - P.Lstar = R₁ + R₂ + R₃ + R₄ := by
    rw [hL, P.hL_eq]
    dsimp only [R₁, R₂, R₃, R₄, ΔU, ΔV]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.transpose_sub, Matrix.transpose_mul,
      Matrix.mul_assoc]
    abel
  have hR₁ : maxAbsNorm R₁ ≤
      Δ.maxRowEuclideanNorm * F.maxRowEuclideanNorm * Matrix.spectralNorm (Matrix.diagonal σ) := by
    refine (maxAbsNorm_mul_transpose_le (ΔU * Matrix.diagonal σ) V).trans ?_
    calc (ΔU * Matrix.diagonal σ).maxRowEuclideanNorm * V.maxRowEuclideanNorm
        ≤ (ΔU.maxRowEuclideanNorm * Matrix.spectralNorm (Matrix.diagonal σ)) *
            V.maxRowEuclideanNorm :=
          mul_le_mul_of_nonneg_right (maxRowEuclideanNorm_mul_le _ _) V.maxRowEuclideanNorm_nonneg
      _ ≤ (Δ.maxRowEuclideanNorm * Matrix.spectralNorm (Matrix.diagonal σ)) *
            F.maxRowEuclideanNorm :=
          mul_le_mul (mul_le_mul_of_nonneg_right hΔU_le (Matrix.spectralNorm_nonneg _)) hV_le
            V.maxRowEuclideanNorm_nonneg
            (mul_nonneg Δ.maxRowEuclideanNorm_nonneg (Matrix.spectralNorm_nonneg _))
      _ = Δ.maxRowEuclideanNorm * F.maxRowEuclideanNorm *
            Matrix.spectralNorm (Matrix.diagonal σ) := by ring
  have hR₂ : maxAbsNorm R₂ ≤
      Δ.maxRowEuclideanNorm * Fstar.maxRowEuclideanNorm *
        Matrix.spectralNorm (Matrix.diagonal σ) := by
    refine (maxAbsNorm_mul_transpose_le ((P.Ustar * G) * Matrix.diagonal σ) ΔV).trans ?_
    calc ((P.Ustar * G) * Matrix.diagonal σ).maxRowEuclideanNorm * ΔV.maxRowEuclideanNorm
        ≤ ((P.Ustar * G).maxRowEuclideanNorm * Matrix.spectralNorm (Matrix.diagonal σ)) *
            ΔV.maxRowEuclideanNorm :=
          mul_le_mul_of_nonneg_right (maxRowEuclideanNorm_mul_le _ _) ΔV.maxRowEuclideanNorm_nonneg
      _ ≤ (Fstar.maxRowEuclideanNorm * Matrix.spectralNorm (Matrix.diagonal σ)) *
            Δ.maxRowEuclideanNorm :=
          mul_le_mul (mul_le_mul_of_nonneg_right hUsG_le (Matrix.spectralNorm_nonneg _)) hΔV_le
            ΔV.maxRowEuclideanNorm_nonneg
            (mul_nonneg Fstar.maxRowEuclideanNorm_nonneg (Matrix.spectralNorm_nonneg _))
      _ = Δ.maxRowEuclideanNorm * Fstar.maxRowEuclideanNorm *
            Matrix.spectralNorm (Matrix.diagonal σ) := by ring
  have hσ_diff : Matrix.spectralNorm (Matrix.diagonal σ - Matrix.diagonal P.σstar) ≤
      Matrix.spectralNorm E := by
    have hdiag_eq : Matrix.diagonal σ - Matrix.diagonal P.σstar =
        Matrix.diagonal fun k ↦ σ k - P.σstar k := by
      ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
    rw [hdiag_eq, Matrix.spectralNorm_le_iff (Matrix.spectralNorm_nonneg E)]
    intro x
    refine (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (Matrix.spectralNorm_nonneg E) (norm_nonneg _))).mp ?_
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hk_abs : |σ k - P.σstar k| ≤ Matrix.spectralNorm E := by
      rw [hσ_eq k, ← singularValue_Lstar_eq P k]
      simpa [add_sub_cancel_left] using Matrix.abs_singularValue_sub_le (P.Lstar + E) P.Lstar k
    have hcoord :
        ((Matrix.diagonal fun j ↦ σ j - P.σstar j).toEuclideanLin x).ofLp k =
          (σ k - P.σstar k) * x.ofLp k := by
      change ((Matrix.diagonal fun j ↦ σ j - P.σstar j) *ᵥ x.ofLp) k = _
      rw [Matrix.mulVec_diagonal]
    rw [hcoord, Real.norm_eq_abs, sq_abs, mul_pow, Real.norm_eq_abs, sq_abs, ← sq_abs (σ k - _)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hk_abs 2) (sq_nonneg _)
  have hR₃ : maxAbsNorm R₃ ≤ Fstar.maxRowEuclideanNorm ^ 2 * Matrix.spectralNorm E := by
    refine (maxAbsNorm_mul_transpose_le _ (P.Vstar * G)).trans ?_
    calc ((P.Ustar * G) * (Matrix.diagonal σ - Matrix.diagonal P.σstar)).maxRowEuclideanNorm *
            (P.Vstar * G).maxRowEuclideanNorm
        ≤ ((P.Ustar * G).maxRowEuclideanNorm *
            Matrix.spectralNorm (Matrix.diagonal σ - Matrix.diagonal P.σstar)) *
            (P.Vstar * G).maxRowEuclideanNorm :=
          mul_le_mul_of_nonneg_right (maxRowEuclideanNorm_mul_le _ _)
            (P.Vstar * G).maxRowEuclideanNorm_nonneg
      _ ≤ (Fstar.maxRowEuclideanNorm * Matrix.spectralNorm E) * Fstar.maxRowEuclideanNorm :=
          mul_le_mul (mul_le_mul hUsG_le hσ_diff (Matrix.spectralNorm_nonneg _)
            Fstar.maxRowEuclideanNorm_nonneg) hVsG_le (P.Vstar * G).maxRowEuclideanNorm_nonneg
            (mul_nonneg Fstar.maxRowEuclideanNorm_nonneg (Matrix.spectralNorm_nonneg E))
      _ = Fstar.maxRowEuclideanNorm ^ 2 * Matrix.spectralNorm E := by ring
  have hSVD_half : (1 / 2 : ℝ) • (Fstarᵀ * F) =
      A * Matrix.diagonal (fun k ↦ (1 / 2 : ℝ) * σtilde k) * Bᵀ := by
    have hdiag_half : Matrix.diagonal (fun k ↦ (1 / 2 : ℝ) * σtilde k) =
        (1 / 2 : ℝ) • Matrix.diagonal σtilde := by
      ext a b; by_cases h : a = b <;> simp [Matrix.diagonal, h]
    rw [hSVD_H, hdiag_half, Matrix.mul_smul, Matrix.smul_mul]
  have hcomm := (Matrix.jordanWielandt_diagonal_commutator_le (L := P.Lstar + E) rfl
    (Matrix.isOrthonormalCols_iff.mpr P.hU_orth) (Matrix.isOrthonormalCols_iff.mpr P.hV_orth)
    P.hL_eq P.hσ_anti P.σr_le_σstar P.σr_pos.le P.σ1_pos.le P.σstar_le_σ1
    (Matrix.isOrthonormalCols_iff.mpr hU) (Matrix.isOrthonormalCols_iff.mpr hV) hMV hMtU hM_orth
    hσ_eq (lt_of_le_of_lt hE (half_lt_self P.σr_pos)) hA hB
    (fun k ↦ mul_nonneg (by positivity) (hσtilde_nn k)) hSVD_half).1
  have hκ_pos := P.κ_pos
  have hσ1_pos := P.σ1_pos
  have hcomm_bound : Matrix.spectralNorm (G * Matrix.diagonal P.σstar * Gᵀ -
      Matrix.diagonal P.σstar) ≤ (2 + 4 * P.κ) * Matrix.spectralNorm E := by
    have heq_norm : G * Matrix.diagonal P.σstar * Gᵀ - Matrix.diagonal P.σstar =
        -((Matrix.diagonal P.σstar * G - G * Matrix.diagonal P.σstar) * Gᵀ) := by
      rw [← Matrix.neg_mul, neg_sub, Matrix.sub_mul,
        Matrix.mul_assoc (Matrix.diagonal P.σstar) G Gᵀ, hG_orth', Matrix.mul_one]
    rw [heq_norm, Matrix.spectralNorm_neg]
    have h1 := (Matrix.spectralNorm_mul_le
      (Matrix.diagonal P.σstar * G - G * Matrix.diagonal P.σstar) Gᵀ).trans
      (mul_le_of_le_one_right (Matrix.spectralNorm_nonneg _) hGt_norm)
    refine h1.trans (hcomm.trans ?_)
    have hden : P.σr / 2 ≤ P.σr - Matrix.spectralNorm E := by linarith
    have hdiv : 2 * P.σ1 / (P.σr - Matrix.spectralNorm E) ≤ 4 * P.κ := by
      calc 2 * P.σ1 / (P.σr - Matrix.spectralNorm E)
          ≤ 2 * P.σ1 / (P.σr / 2) :=
            div_le_div_of_nonneg_left (by positivity) (half_pos P.σr_pos) hden
        _ = 4 * P.κ := by rw [P.κ_def]; ring
    exact mul_le_mul_of_nonneg_right (by linarith) (Matrix.spectralNorm_nonneg E)
  have hR₄ : maxAbsNorm R₄ ≤
      (2 + 4 * P.κ) * Fstar.maxRowEuclideanNorm ^ 2 * Matrix.spectralNorm E := by
    refine (maxAbsNorm_mul_transpose_le _ P.Vstar).trans ?_
    calc (P.Ustar * (G * Matrix.diagonal P.σstar * Gᵀ -
            Matrix.diagonal P.σstar)).maxRowEuclideanNorm * P.Vstar.maxRowEuclideanNorm
        ≤ (P.Ustar.maxRowEuclideanNorm *
            Matrix.spectralNorm (G * Matrix.diagonal P.σstar * Gᵀ - Matrix.diagonal P.σstar)) *
            P.Vstar.maxRowEuclideanNorm :=
          mul_le_mul_of_nonneg_right (maxRowEuclideanNorm_mul_le _ _)
            P.Vstar.maxRowEuclideanNorm_nonneg
      _ ≤ (Fstar.maxRowEuclideanNorm * ((2 + 4 * P.κ) * Matrix.spectralNorm E)) *
            Fstar.maxRowEuclideanNorm :=
          mul_le_mul (mul_le_mul hUs_le hcomm_bound (Matrix.spectralNorm_nonneg _)
            Fstar.maxRowEuclideanNorm_nonneg) hVs_le P.Vstar.maxRowEuclideanNorm_nonneg
            (mul_nonneg Fstar.maxRowEuclideanNorm_nonneg
              (mul_nonneg (by positivity) (Matrix.spectralNorm_nonneg E)))
      _ = (2 + 4 * P.κ) * Fstar.maxRowEuclideanNorm ^ 2 * Matrix.spectralNorm E := by ring
  rw [hdecomp]
  have htri : maxAbsNorm (R₁ + R₂ + R₃ + R₄) ≤
      maxAbsNorm R₁ + maxAbsNorm R₂ + maxAbsNorm R₃ + maxAbsNorm R₄ :=
    (maxAbsNorm_add_le _ _).trans (add_le_add ((maxAbsNorm_add_le _ _).trans
      (add_le_add (maxAbsNorm_add_le _ _) le_rfl)) le_rfl)
  linarith

end LInfPerturbation

end Papers.arxiv_2407_19446
