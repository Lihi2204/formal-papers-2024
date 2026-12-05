module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrés Miniguano-Trujillo, John W.
   Pearson, Benjamin D. Goddard, "Efficient nonlocal linear image denoising: Bilevel
   optimization with Nonequispaced Fast Fourier Transform and matrix-free preconditioning",
   arXiv:2407.06834 (v2), https://arxiv.org/abs/2407.06834v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06834.DiagonalPreconditioning

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Dense Projected Preconditioners for Nonlocal Graph Laplacians

Formalization of Section 4.3.2 of Miniguano-Trujillo,
Pearson, and Goddard, *"Efficient nonlocal linear image denoising: Bilevel optimization with
Nonequispaced Fast Fourier Transform and matrix-free preconditioning"* (`arXiv:2407.06834v2`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2407_06834.projSubblock₂` ($\pi_2$),
  `Papers.arxiv_2407_06834.deflatedSystemMat` ($T = A - \frac{\lambda}{n}\mathbf{1}_{n,n}$),
  `Papers.arxiv_2407_06834.deflatedSystemMat_posSemidef`
- `Papers.arxiv_2407_06834.onesUnitaryMatrixU_mul_nonlocalSystem_mul_U`,
  `Papers.arxiv_2407_06834.projSubblock₂_conj_dense_eq`
- `Papers.arxiv_2407_06834.densePrecond_spectral_control`,
  `Papers.arxiv_2407_06834.densePrecond_spectral_control_Q`,
  `Papers.arxiv_2407_06834.densePrecond_spectral_control_U`
- `Papers.arxiv_2407_06834.densePrecond_spectrum_splits_and_isLeast`,
  `Papers.arxiv_2407_06834.densePrecond_spectrum_splits_and_isLeast_Q`,
  `Papers.arxiv_2407_06834.densePrecond_spectrum_splits_and_isLeast_U`,
  `Papers.arxiv_2407_06834.densePrecond_charpoly_U_eq_Q`

## Source correspondence

- `\label{sec:Dense_Preconditioners}`,
  `\label{eq:Lower_bound_Alg_Conect}` (`ex_article.tex:1550–1752`): `projSubblock₂`,
  `deflatedSystemMat`, `onesUnitaryMatrixU_mul_nonlocalSystem_mul_U`,
  `projSubblock₂_conj_dense_eq`, `densePrecond_spectral_control`,
  `densePrecond_spectral_control_Q`, `densePrecond_spectral_control_U`,
  `densePrecond_spectrum_splits_and_isLeast`, `densePrecond_spectrum_splits_and_isLeast_Q`,
  `densePrecond_spectrum_splits_and_isLeast_U`, `densePrecond_charpoly_U_eq_Q`.

## Formalization Notes

None for the sections formalized in this module.
-/

public section

namespace Papers.arxiv_2407_06834

open scoped Matrix Finset

section DensePreconditioners

variable {m : ℕ}

/-- Projection $\pi_2 : \mathcal{M}_{m+1}(\mathbb{R}) \to \mathcal{M}_m(\mathbb{R})$ onto the
bottom-right $m \times m$ submatrix. -/
def projSubblock₂ {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  M.submatrix Fin.succ Fin.succ

@[simp, grind =]
theorem projSubblock₂_apply (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (i j : Fin m) :
    projSubblock₂ M i j = M i.succ j.succ := by
  rfl

/-- Deflated operator $T = A - \frac{\lambda}{n} \mathbf{1}_{n,n}$. -/
noncomputable def deflatedSystemMat (G : GraphLaplacianKernel m) (lam μ : ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  nonlocalSystemMatrix lam μ G.mat - (lam / (m + 1 : ℝ)) • onesMatrix m

theorem deflatedSystemMat_def (G : GraphLaplacianKernel m) (lam μ : ℝ) :
    deflatedSystemMat G lam μ =
      nonlocalSystemMatrix lam μ G.mat - (lam / (m + 1 : ℝ)) • onesMatrix m := by
  rfl

theorem deflatedSystemMat_isHermitian (G : GraphLaplacianKernel m) (lam μ : ℝ) :
    (deflatedSystemMat G lam μ).IsHermitian := by
  exact (isHermitian_nonlocalSystemMatrix G lam μ).sub
    (by ext i j; simp [onesMatrix_apply])

@[simp, grind =]
theorem deflatedSystemMat_mulVec_ones (G : GraphLaplacianKernel m) (lam μ : ℝ) :
    deflatedSystemMat G lam μ *ᵥ onesVec m = 0 := by
  rw [deflatedSystemMat_def, Matrix.sub_mulVec, Matrix.smul_mulVec,
    nonlocalSystemMatrix_mulVec_ones G]
  ext i
  have h1 : (onesMatrix m *ᵥ onesVec m) i = (m + 1 : ℝ) := by
    simp [Matrix.mulVec, dotProduct]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, onesVec_apply, h1, Pi.zero_apply]
  have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem deflatedSystemMat_mulVec_of_orth (G : GraphLaplacianKernel m) (lam μ : ℝ)
    {v : Fin (m + 1) → ℝ} (hv : onesVec m ⬝ᵥ v = 0) :
    deflatedSystemMat G lam μ *ᵥ v = nonlocalSystemMatrix lam μ G.mat *ᵥ v := by
  rw [deflatedSystemMat_def, Matrix.sub_mulVec, Matrix.smul_mulVec]
  have h0 : onesMatrix m *ᵥ v = 0 := by
    ext i
    simpa [Matrix.mulVec, dotProduct] using hv
  rw [h0, smul_zero, sub_zero]

theorem deflatedSystemMat_posSemidef (G : GraphLaplacianKernel m) {lam μ : ℝ}
    (hlam : 0 < lam) (hμ : 0 ≤ μ) :
    (deflatedSystemMat G lam μ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨deflatedSystemMat_isHermitian G lam μ, fun x ↦ ?_⟩
  rw [star_trivial]
  let c : ℝ := (onesVec m ⬝ᵥ x) / (m + 1 : ℝ)
  let y : Fin (m + 1) → ℝ := x - c • onesVec m
  have h11 : onesVec m ⬝ᵥ onesVec m = (m + 1 : ℝ) := by simp [dotProduct]
  have horth : onesVec m ⬝ᵥ y = 0 := by
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, h11]
    dsimp [c]; field_simp; ring
  have hxy : x = c • onesVec m + y := by simp [y]
  have hTy : deflatedSystemMat G lam μ *ᵥ y = nonlocalSystemMatrix lam μ G.mat *ᵥ y :=
    deflatedSystemMat_mulVec_of_orth G lam μ horth
  have hsym : (nonlocalSystemMatrix lam μ G.mat)ᵀ = nonlocalSystemMatrix lam μ G.mat := by
    simpa [Matrix.IsHermitian] using isHermitian_nonlocalSystemMatrix G lam μ
  have h1Ay : onesVec m ⬝ᵥ (nonlocalSystemMatrix lam μ G.mat *ᵥ y) = 0 := by
    calc onesVec m ⬝ᵥ (nonlocalSystemMatrix lam μ G.mat *ᵥ y)
          = (onesVec m ᵥ* nonlocalSystemMatrix lam μ G.mat) ⬝ᵥ y :=
            Matrix.dotProduct_mulVec (onesVec m) (nonlocalSystemMatrix lam μ G.mat) y
      _ = (nonlocalSystemMatrix lam μ G.mat *ᵥ onesVec m) ⬝ᵥ y := by
            nth_rw 1 [← hsym]
            rw [Matrix.vecMul_transpose]
      _ = lam * (onesVec m ⬝ᵥ y) := by
            rw [nonlocalSystemMatrix_mulVec_ones, smul_dotProduct, smul_eq_mul]
      _ = 0 := by rw [horth, mul_zero]
  rw [hxy, Matrix.mulVec_add, Matrix.mulVec_smul, deflatedSystemMat_mulVec_ones, smul_zero,
    zero_add, hTy, add_dotProduct, smul_dotProduct, smul_eq_mul, h1Ay, mul_zero, zero_add]
  simpa using (nonlocalSystemMatrix_posDef G hlam hμ).posSemidef.dotProduct_mulVec_nonneg y

theorem deflatedSystemMat_mulVec_eq_zero_iff (G : GraphLaplacianKernel m) {lam μ : ℝ}
    (hlam : 0 < lam) (hμ : 0 ≤ μ) (x : Fin (m + 1) → ℝ) :
    deflatedSystemMat G lam μ *ᵥ x = 0 ↔ ∃ c : ℝ, x = c • onesVec m := by
  constructor
  · intro hTx
    let c : ℝ := (onesVec m ⬝ᵥ x) / (m + 1 : ℝ)
    let y : Fin (m + 1) → ℝ := x - c • onesVec m
    have h11 : onesVec m ⬝ᵥ onesVec m = (m + 1 : ℝ) := by simp [dotProduct]
    have horth : onesVec m ⬝ᵥ y = 0 := by
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, h11]
      dsimp [c]; field_simp; ring
    have hxy : x = c • onesVec m + y := by simp [y]
    have hAy : nonlocalSystemMatrix lam μ G.mat *ᵥ y = 0 := by
      rw [← deflatedSystemMat_mulVec_of_orth G lam μ horth]
      have h1 : deflatedSystemMat G lam μ *ᵥ y =
          deflatedSystemMat G lam μ *ᵥ x - c • (deflatedSystemMat G lam μ *ᵥ onesVec m) := by
        dsimp only [y]
        rw [Matrix.mulVec_sub, Matrix.mulVec_smul]
      rw [h1, hTx, deflatedSystemMat_mulVec_ones, smul_zero, sub_zero]
    have hy0 : y = 0 := by
      by_contra hne
      have hpos := (nonlocalSystemMatrix_posDef G hlam hμ).dotProduct_mulVec_pos hne
      rw [hAy, dotProduct_zero] at hpos
      exact lt_irrefl 0 hpos
    exact ⟨c, by rw [hxy, hy0, add_zero]⟩
  · rintro ⟨c, rfl⟩
    rw [Matrix.mulVec_smul, deflatedSystemMat_mulVec_ones, smul_zero]

/-- Change-of-basis block diagonalization for the unitary matrix `U = onesUnitaryMatrixU m`:
$U^\top A U = \mathrm{blockDiagScalar}(\lambda, \pi_2(U^\top A U))$. -/
theorem onesUnitaryMatrixU_mul_nonlocalSystem_mul_U (G : GraphLaplacianKernel m)
    (lam μ : ℝ) :
    (onesUnitaryMatrixU m)ᵀ * nonlocalSystemMatrix lam μ G.mat * onesUnitaryMatrixU m =
      blockDiagScalar lam (projSubblock₂
        ((onesUnitaryMatrixU m)ᵀ * nonlocalSystemMatrix lam μ G.mat * onesUnitaryMatrixU m)) := by
  have hcol0 : ∀ i : Fin (m + 1),
      onesUnitaryMatrixU m i 0 = (Real.sqrt (m + 1 : ℝ))⁻¹ * onesVec m i := by
    intro i
    rw [onesUnitaryMatrixU_eq_explicit, Matrix.mul_diagonal, Matrix.of_apply]
    simp [Fin.cases_zero, mul_comm]
  have hcol_orth : ∀ j' : Fin m, onesVec m ⬝ᵥ (fun i ↦ onesUnitaryMatrixU m i j'.succ) = 0 := by
    intro j'
    have hUTU := congr_fun (congr_fun (transpose_mul_onesUnitaryMatrixU m) 0) j'.succ
    rw [Matrix.mul_apply, Matrix.one_apply_ne (Fin.succ_ne_zero j').symm] at hUTU
    simp only [Matrix.transpose_apply, hcol0, dotProduct] at hUTU ⊢
    have hsq_ne : (Real.sqrt (m + 1 : ℝ))⁻¹ ≠ 0 :=
      inv_ne_zero (Real.sqrt_ne_zero'.mpr (by positivity))
    have hsum :
        (Real.sqrt (m + 1 : ℝ))⁻¹ * ∑ i : Fin (m + 1),
            onesVec m i * onesUnitaryMatrixU m i j'.succ = 0 := by
      rw [Finset.mul_sum]
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hUTU
      ring
    exact (mul_eq_zero.mp hsum).resolve_left hsq_ne
  ext a b
  refine Fin.cases ?_ (fun i ↦ ?_) a <;> refine Fin.cases ?_ (fun j ↦ ?_) b
  · rw [blockDiagScalar_zero_zero, Matrix.mul_apply]
    have h1 : ∀ r, ((onesUnitaryMatrixU m)ᵀ * nonlocalSystemMatrix lam μ G.mat) 0 r =
        lam * (Real.sqrt (m + 1 : ℝ))⁻¹ := by
      intro r
      rw [Matrix.mul_apply]
      have hsym : ∀ i j, nonlocalSystemMatrix lam μ G.mat i j =
          nonlocalSystemMatrix lam μ G.mat j i := fun i j ↦ by
        simpa using (isHermitian_nonlocalSystemMatrix G lam μ).apply j i
      have hmul :
          ∑ k : Fin (m + 1), (onesUnitaryMatrixU m)ᵀ 0 k * nonlocalSystemMatrix lam μ G.mat k r =
            (Real.sqrt (m + 1 : ℝ))⁻¹ *
              (nonlocalSystemMatrix lam μ G.mat *ᵥ onesVec m) r := by
        simp only [Matrix.transpose_apply, hcol0, Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by
          rw [hsym k r]
          ring
      rw [hmul, nonlocalSystemMatrix_mulVec_ones, Pi.smul_apply, smul_eq_mul, onesVec_apply,
        mul_one, mul_comm]
    change ∑ r : Fin (m + 1),
        ((onesUnitaryMatrixU m)ᵀ * nonlocalSystemMatrix lam μ G.mat) 0 r *
          onesUnitaryMatrixU m r 0 = lam
    simp_rw [h1, hcol0, onesVec_apply, mul_one]
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hne : Real.sqrt (m + 1 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
    field_simp
    rw [Real.sq_sqrt (by positivity)]
    push_cast
    ring
  · rw [blockDiagScalar_zero_succ]
    have h1 : ∀ r, ((onesUnitaryMatrixU m)ᵀ * nonlocalSystemMatrix lam μ G.mat) 0 r =
        lam * (Real.sqrt (m + 1 : ℝ))⁻¹ := by
      intro r
      rw [Matrix.mul_apply]
      have hsym : ∀ i j, nonlocalSystemMatrix lam μ G.mat i j =
          nonlocalSystemMatrix lam μ G.mat j i := fun i j ↦ by
        simpa using (isHermitian_nonlocalSystemMatrix G lam μ).apply j i
      have hmul :
          ∑ k : Fin (m + 1), (onesUnitaryMatrixU m)ᵀ 0 k * nonlocalSystemMatrix lam μ G.mat k r =
            (Real.sqrt (m + 1 : ℝ))⁻¹ *
              (nonlocalSystemMatrix lam μ G.mat *ᵥ onesVec m) r := by
        simp only [Matrix.transpose_apply, hcol0, Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by
          rw [hsym k r]
          ring
      rw [hmul, nonlocalSystemMatrix_mulVec_ones, Pi.smul_apply, smul_eq_mul, onesVec_apply,
        mul_one, mul_comm]
    rw [Matrix.mul_apply]
    simp_rw [h1]
    rw [← Finset.mul_sum]
    have h0 := hcol_orth j
    simp only [dotProduct, onesVec_apply, one_mul] at h0
    rw [h0, mul_zero]
  · rw [blockDiagScalar_succ_zero, Matrix.mul_assoc, Matrix.mul_apply]
    have hcol : ∀ k, (nonlocalSystemMatrix lam μ G.mat * onesUnitaryMatrixU m) k 0 =
        lam * (Real.sqrt (m + 1 : ℝ))⁻¹ := by
      intro k
      rw [Matrix.mul_apply]
      have hmul : ∑ r : Fin (m + 1), nonlocalSystemMatrix lam μ G.mat k r *
          onesUnitaryMatrixU m r 0 =
          (Real.sqrt (m + 1 : ℝ))⁻¹ *
            (nonlocalSystemMatrix lam μ G.mat *ᵥ onesVec m) k := by
        simp only [hcol0, Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ by ring
      rw [hmul, nonlocalSystemMatrix_mulVec_ones, Pi.smul_apply, smul_eq_mul, onesVec_apply,
        mul_one, mul_comm]
    simp_rw [hcol, ← Finset.sum_mul]
    have h0 := hcol_orth i
    simp only [dotProduct, onesVec_apply, one_mul] at h0
    change (∑ x : Fin (m + 1), onesUnitaryMatrixU m x i.succ) * _ = 0
    rw [h0, zero_mul]
  · simp [blockDiagScalar_succ_succ]

/-- Subblock multiplicativity identity:
$\pi_2(D_X^{-1} \widetilde{A}_X) = \pi_2(D_X^{-1}) \pi_2(\widetilde{A}_X)$ whenever
$\widetilde{A}_X$ has the block-diagonal form `blockDiagScalar lam B`. -/
theorem projSubblock₂_conj_dense_eq {m : ℕ}
    (Dinv Ahat : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    {lam : ℝ} {B : Matrix (Fin m) (Fin m) ℝ}
    (hAhat : Ahat = blockDiagScalar lam B) :
    projSubblock₂ (Dinv * Ahat) = projSubblock₂ Dinv * projSubblock₂ Ahat := by
  ext i j
  rw [projSubblock₂_apply, Matrix.mul_apply, Matrix.mul_apply, hAhat, Fin.sum_univ_succ]
  simp only [blockDiagScalar_zero_succ, mul_zero, zero_add]
  refine Finset.sum_congr rfl fun k _ ↦ by
    simp [projSubblock₂_apply, blockDiagScalar_succ_succ]

private lemma blockDiagScalar_of_col_row_ones {m : ℕ}
    {A X Xinv : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {lam : ℝ}
    (hXinv_mul : Xinv * X = 1)
    (hX_col0 : ∃ c₀ : ℝ, c₀ ≠ 0 ∧ ∀ i, X i 0 = c₀)
    (hXinv_row0 : ∃ r₀ : ℝ, r₀ ≠ 0 ∧ ∀ j, Xinv 0 j = r₀)
    (hA_ones : A *ᵥ onesVec m = lam • onesVec m)
    (hA_herm : A.IsHermitian) :
    Xinv * A * X = blockDiagScalar lam (projSubblock₂ (Xinv * A * X)) := by
  obtain ⟨c₀, hc₀_ne, hc₀⟩ := hX_col0
  obtain ⟨r₀, hr₀_ne, hr₀⟩ := hXinv_row0
  have h1X : (fun _ : Fin (m + 1) ↦ (1 : ℝ)) ᵥ* X =
      fun j ↦ if j = 0 then (m + 1 : ℝ) * c₀ else 0 := by
    ext j
    have h0j : (Xinv * X) 0 j = (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) 0 j :=
      congr_fun (congr_fun hXinv_mul 0) j
    rw [Matrix.mul_apply] at h0j
    simp_rw [hr₀] at h0j
    rw [← Finset.mul_sum] at h0j
    change ∑ i : Fin (m + 1), 1 * X i j = _
    simp only [one_mul]
    by_cases hj : j = 0
    · subst hj
      simp [hc₀, Finset.sum_const]
    · simp only [hj, ↓reduceIte]
      rw [Matrix.one_apply_ne (Ne.symm hj)] at h0j
      exact (mul_eq_zero.mp h0j).resolve_left hr₀_ne
  have hAX_col0 : ∀ i, (A * X) i 0 = lam * c₀ := by
    intro i
    rw [Matrix.mul_apply]
    have h1 := congr_fun hA_ones i
    simp only [Matrix.mulVec, dotProduct, onesVec_apply, mul_one, Pi.smul_apply, smul_eq_mul] at h1
    simp_rw [hc₀]
    rw [← Finset.sum_mul, h1, mul_comm]
  have hXinvA_row0 : ∀ j, (Xinv * A) 0 j = lam * r₀ := by
    intro j
    rw [Matrix.mul_apply]
    have h1 := congr_fun hA_ones j
    simp only [Matrix.mulVec, dotProduct, onesVec_apply, mul_one, Pi.smul_apply, smul_eq_mul] at h1
    simp_rw [hr₀]
    rw [← Finset.mul_sum]
    have hcol : ∑ k : Fin (m + 1), A k j = lam := by
      rw [← h1]
      refine Finset.sum_congr rfl fun k _ ↦ by simpa using (hA_herm.apply k j).symm
    rw [hcol, mul_comm]
  ext a b
  refine Fin.cases ?_ (fun i ↦ ?_) a <;> refine Fin.cases ?_ (fun j ↦ ?_) b
  · rw [blockDiagScalar_zero_zero, Matrix.mul_apply]
    have h00 : (Xinv * X) 0 0 = 1 := by simpa using congr_fun (congr_fun hXinv_mul 0) 0
    rw [Matrix.mul_apply] at h00
    simp_rw [hr₀, hc₀, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one] at h00
    simp_rw [hXinvA_row0, hc₀]
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    calc (m + 1 : ℝ) * (lam * r₀ * c₀) = lam * ((m + 1 : ℝ) * (r₀ * c₀)) := by ring
      _ = lam * 1 := by rw [h00]
      _ = lam := mul_one _
  · rw [blockDiagScalar_zero_succ, Matrix.mul_apply]
    simp_rw [hXinvA_row0, ← Finset.mul_sum]
    have h0j : (fun _ : Fin (m + 1) ↦ (1 : ℝ)) ᵥ* X =
        fun k ↦ if k = 0 then (m + 1 : ℝ) * c₀ else 0 := h1X
    have hj0 := congr_fun h0j j.succ
    simp only [Matrix.vecMul, dotProduct, one_mul, Fin.succ_ne_zero, ↓reduceIte] at hj0
    rw [hj0, mul_zero]
  · rw [blockDiagScalar_succ_zero, Matrix.mul_assoc, Matrix.mul_apply]
    simp_rw [hAX_col0, ← Finset.sum_mul]
    have hi0 : (Xinv * X) i.succ 0 = 0 := by
      simpa [Matrix.one_apply_ne (Fin.succ_ne_zero i)] using
        congr_fun (congr_fun hXinv_mul i.succ) 0
    rw [Matrix.mul_apply] at hi0
    simp_rw [hc₀, ← Finset.sum_mul] at hi0
    have hsum0 : ∑ k : Fin (m + 1), Xinv i.succ k = 0 := (mul_eq_zero.mp hi0).resolve_right hc₀_ne
    rw [hsum0, zero_mul]
  · simp [blockDiagScalar_succ_succ, projSubblock₂_apply]

private lemma Xinv_onesMat_X_eq {m : ℕ}
    {X Xinv : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hXinv_mul : Xinv * X = 1)
    (hX_col0 : ∃ c₀ : ℝ, c₀ ≠ 0 ∧ ∀ i, X i 0 = c₀)
    (hXinv_row0 : ∃ r₀ : ℝ, r₀ ≠ 0 ∧ ∀ j, Xinv 0 j = r₀) :
    Xinv * onesMatrix m * X =
      blockDiagScalar (m + 1 : ℝ) (0 : Matrix (Fin m) (Fin m) ℝ) := by
  obtain ⟨c₀, hc₀_ne, hc₀⟩ := hX_col0
  obtain ⟨r₀, hr₀_ne, hr₀⟩ := hXinv_row0
  have hrc : (m + 1 : ℝ) * (r₀ * c₀) = 1 := by
    have h00 : (Xinv * X) 0 0 = 1 := by simpa using congr_fun (congr_fun hXinv_mul 0) 0
    rw [Matrix.mul_apply] at h00
    simpa [hr₀, hc₀, Finset.sum_const, nsmul_eq_mul] using h00
  have hX_col_sum : ∀ j : Fin m, ∑ i : Fin (m + 1), X i j.succ = 0 := by
    intro j
    have h0j : (Xinv * X) 0 j.succ = 0 := by
      simpa [Matrix.one_apply_ne (Fin.succ_ne_zero j).symm] using
        congr_fun (congr_fun hXinv_mul 0) j.succ
    rw [Matrix.mul_apply] at h0j
    simp_rw [hr₀, ← Finset.mul_sum] at h0j
    exact (mul_eq_zero.mp h0j).resolve_left hr₀_ne
  have hXinv_row_sum : ∀ i : Fin m, ∑ k : Fin (m + 1), Xinv i.succ k = 0 := by
    intro i
    have hi0 : (Xinv * X) i.succ 0 = 0 := by
      simpa [Matrix.one_apply_ne (Fin.succ_ne_zero i)] using
        congr_fun (congr_fun hXinv_mul i.succ) 0
    rw [Matrix.mul_apply] at hi0
    simp_rw [hc₀, ← Finset.sum_mul] at hi0
    exact (mul_eq_zero.mp hi0).resolve_right hc₀_ne
  ext a b
  refine Fin.cases ?_ (fun i ↦ ?_) a <;> refine Fin.cases ?_ (fun j ↦ ?_) b
  · rw [blockDiagScalar_zero_zero, Matrix.mul_apply]
    have h1 : ∀ k, (Xinv * onesMatrix m) 0 k = (m + 1 : ℝ) * r₀ := fun k ↦ by
      rw [Matrix.mul_apply]
      simp [hr₀, onesMatrix_apply, Finset.sum_const]
    simp_rw [h1, hc₀, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    calc (m + 1 : ℝ) * ((m + 1 : ℝ) * r₀ * c₀)
          = (m + 1 : ℝ) * ((m + 1 : ℝ) * (r₀ * c₀)) := by ring
      _ = (m + 1 : ℝ) * 1 := by rw [hrc]
      _ = (m + 1 : ℝ) := mul_one _
  · rw [blockDiagScalar_zero_succ, Matrix.mul_apply]
    have h1 : ∀ k, (Xinv * onesMatrix m) 0 k = (m + 1 : ℝ) * r₀ := fun k ↦ by
      rw [Matrix.mul_apply]
      simp [hr₀, onesMatrix_apply, Finset.sum_const]
    simp_rw [h1, ← Finset.mul_sum, hX_col_sum j, mul_zero]
  · rw [blockDiagScalar_succ_zero, Matrix.mul_apply]
    have h1 : ∀ k, (Xinv * onesMatrix m) i.succ k = 0 := fun k ↦ by
      rw [Matrix.mul_apply]
      simp [onesMatrix_apply, hXinv_row_sum i]
    simp [h1]
  · rw [blockDiagScalar_succ_succ, Matrix.zero_apply, Matrix.mul_apply]
    have h1 : ∀ k, (Xinv * onesMatrix m) i.succ k = 0 := fun k ↦ by
      rw [Matrix.mul_apply]
      simp [onesMatrix_apply, hXinv_row_sum i]
    simp [h1]

private lemma projSubblock₂_Xinv_invDiag_X_isUnit {m : ℕ}
    {d : Fin (m + 1) → ℝ} (hd : ∀ i, 0 < d i)
    {X Xinv : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hX_inv : X * Xinv = 1) (hXinv_mul : Xinv * X = 1)
    (hX_col0 : ∃ c₀ : ℝ, c₀ ≠ 0 ∧ ∀ i, X i 0 = c₀)
    (hXinv_row0 : ∃ r₀ : ℝ, r₀ ≠ 0 ∧ ∀ j, Xinv 0 j = r₀) :
    IsUnit (projSubblock₂ (Xinv * (Matrix.diagonal d)⁻¹ * X)) := by
  obtain ⟨c₀, hc₀_ne, hc₀⟩ := hX_col0
  obtain ⟨r₀, hr₀_ne, hr₀⟩ := hXinv_row0
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet0
  obtain ⟨y, hy_ne, hy0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  let x : Fin (m + 1) → ℝ := Fin.cases 0 y
  have h1 : ∀ i : Fin m, ((Xinv * (Matrix.diagonal d)⁻¹ * X) *ᵥ x) i.succ = 0 := fun i ↦ by
    have hi := congr_fun hy0 i
    simp only [projSubblock₂, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
      Pi.zero_apply] at hi
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    simp only [x, Fin.cases_zero, mul_zero, zero_add, Fin.cases_succ]
    exact hi
  let a : ℝ := ((Xinv * (Matrix.diagonal d)⁻¹ * X) *ᵥ x) 0
  have hax : (Xinv * (Matrix.diagonal d)⁻¹ * X) *ᵥ x = Fin.cases a (fun _ : Fin m ↦ 0) := by
    ext i
    refine Fin.cases rfl (fun i' ↦ h1 i') i
  have hPinvX : ((Matrix.diagonal d)⁻¹ * X) *ᵥ x = (a * c₀) • onesVec m := by
    have hmul := congrArg (X *ᵥ ·) hax
    have hlhs : X *ᵥ ((Xinv * (Matrix.diagonal d)⁻¹ * X) *ᵥ x) =
        ((Matrix.diagonal d)⁻¹ * X) *ᵥ x := by
      rw [Matrix.mulVec_mulVec]
      have hassoc : X * (Xinv * (Matrix.diagonal d)⁻¹ * X) = (Matrix.diagonal d)⁻¹ * X := by
        calc X * (Xinv * (Matrix.diagonal d)⁻¹ * X)
            = (X * Xinv) * ((Matrix.diagonal d)⁻¹ * X) := by simp only [Matrix.mul_assoc]
          _ = (Matrix.diagonal d)⁻¹ * X := by rw [hX_inv, Matrix.one_mul]
      rw [hassoc]
    rw [hlhs] at hmul
    rw [hmul]
    ext i
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hc₀, mul_comm]
  have hXx : X *ᵥ x = (a * c₀) • (Matrix.diagonal d *ᵥ onesVec m) := by
    have hmul := congrArg (Matrix.diagonal d *ᵥ ·) hPinvX
    have hPd : Matrix.diagonal d * (Matrix.diagonal d)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
        (Matrix.PosDef.diagonal hd).isUnit)
    have hmul2 : Matrix.diagonal d *ᵥ (((Matrix.diagonal d)⁻¹ * X) *ᵥ x) = X *ᵥ x := by
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc (Matrix.diagonal d), hPd, Matrix.one_mul]
    rw [hmul2, Matrix.mulVec_smul] at hmul
    exact hmul
  have hx0 : (Xinv *ᵥ (X *ᵥ x)) 0 = 0 := by
    rw [Matrix.mulVec_mulVec, hXinv_mul, Matrix.one_mulVec]
    rfl
  rw [hXx, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] at hx0
  have hpos : (Xinv *ᵥ (Matrix.diagonal d *ᵥ onesVec m)) 0 ≠ 0 := by
    rw [Matrix.mulVec, dotProduct]
    simp only [hr₀, Matrix.mulVec_diagonal, onesVec_apply, mul_one, ← Finset.mul_sum]
    exact mul_ne_zero hr₀_ne (Finset.sum_pos (fun k _ ↦ hd k) Finset.univ_nonempty).ne'
  have hac : a * c₀ = 0 := (mul_eq_zero.mp hx0).resolve_right hpos
  rw [hac, zero_smul] at hXx
  have hx_zero : x = 0 := by
    have hmul := congrArg (Xinv *ᵥ ·) hXx
    rw [Matrix.mulVec_mulVec, hXinv_mul, Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
    exact hmul
  apply hy_ne
  ext i
  exact congr_fun hx_zero i.succ

/-- Conjugation of `A` and `T = A - (λ / n) 1_{n,n}` under a change of basis with
`X[:,0] = c₀ 1_n` and `X⁻¹[0,:] = r₀ 1_nᵀ` splits off `λ` and `0` in the top-left corner. -/
private lemma Xinv_deflatedSystemMat_X_eq (G : GraphLaplacianKernel m) (lam μ : ℝ)
    {X Xinv : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hXinv_mul : Xinv * X = 1)
    (hX_col0 : ∃ c₀ : ℝ, c₀ ≠ 0 ∧ ∀ i, X i 0 = c₀)
    (hXinv_row0 : ∃ r₀ : ℝ, r₀ ≠ 0 ∧ ∀ j, Xinv 0 j = r₀) :
    let Ahat := Xinv * nonlocalSystemMatrix lam μ G.mat * X
    Ahat = blockDiagScalar lam (projSubblock₂ Ahat) ∧
      Xinv * deflatedSystemMat G lam μ * X = blockDiagScalar 0 (projSubblock₂ Ahat) := by
  intro Ahat
  have hAhat : Ahat = blockDiagScalar lam (projSubblock₂ Ahat) :=
    blockDiagScalar_of_col_row_ones hXinv_mul hX_col0 hXinv_row0
      (nonlocalSystemMatrix_mulVec_ones G lam μ) (isHermitian_nonlocalSystemMatrix G lam μ)
  refine ⟨hAhat, ?_⟩
  rw [show deflatedSystemMat G lam μ =
      nonlocalSystemMatrix lam μ G.mat - (lam / (m + 1 : ℝ)) • onesMatrix m from rfl,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Xinv_onesMat_X_eq hXinv_mul hX_col0 hXinv_row0]
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
  · have h00 : Ahat 0 0 = lam := by rw [hAhat, blockDiagScalar_zero_zero]
    have hlam_eq : (lam / (m + 1 : ℝ)) * (m + 1 : ℝ) = lam := by
      have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
      field_simp
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, blockDiagScalar_zero_zero]
    change Ahat 0 0 - (lam / (m + 1 : ℝ)) * (m + 1 : ℝ) = 0
    rw [h00, hlam_eq, sub_self]
  · have h0j : Ahat 0 j'.succ = 0 := by rw [hAhat, blockDiagScalar_zero_succ]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, blockDiagScalar_zero_succ,
      mul_zero, sub_zero]
    exact h0j
  · have hi0 : Ahat i'.succ 0 = 0 := by rw [hAhat, blockDiagScalar_succ_zero]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, blockDiagScalar_succ_zero,
      mul_zero, sub_zero]
    exact hi0
  · simp [blockDiagScalar_succ_succ, projSubblock₂_apply, Ahat]

/-- Basis-extension hypotheses for `onesBasisMatrixQ m` and `onesBasisMatrixQInv m`. -/
theorem onesBasisMatrixQ_basis_hyps (m : ℕ) :
    onesBasisMatrixQ m * onesBasisMatrixQInv m = 1 ∧
      onesBasisMatrixQInv m * onesBasisMatrixQ m = 1 ∧
      (∃ c₀ : ℝ, c₀ ≠ 0 ∧ ∀ i, onesBasisMatrixQ m i 0 = c₀) ∧
      (∃ r₀ : ℝ, r₀ ≠ 0 ∧ ∀ j, onesBasisMatrixQInv m 0 j = r₀) :=
  ⟨onesBasisMatrixQ_mul_inv m, onesBasisMatrixQInv_mul m,
    ⟨1, one_ne_zero, fun i ↦ by simp [onesBasisMatrixQ_def, hermitianBasisMatrix_col_zero]⟩,
    ⟨(m + 1 : ℝ)⁻¹, by positivity, fun j ↦ by
      rw [onesBasisMatrixQInv_eq_formula]
      simp [onesMatrix_apply, Matrix.diagonal_apply, Fin.ext_iff]⟩⟩

/-- Basis-extension hypotheses for `onesUnitaryMatrixU m` and `(onesUnitaryMatrixU m)ᵀ`. -/
theorem onesUnitaryMatrixU_basis_hyps (m : ℕ) :
    onesUnitaryMatrixU m * (onesUnitaryMatrixU m)ᵀ = 1 ∧
      (onesUnitaryMatrixU m)ᵀ * onesUnitaryMatrixU m = 1 ∧
      (∃ c₀ : ℝ, c₀ ≠ 0 ∧ ∀ i, onesUnitaryMatrixU m i 0 = c₀) ∧
      (∃ r₀ : ℝ, r₀ ≠ 0 ∧ ∀ j, (onesUnitaryMatrixU m)ᵀ 0 j = r₀) :=
  ⟨onesUnitaryMatrixU_mul_transpose m, transpose_mul_onesUnitaryMatrixU m,
    ⟨(Real.sqrt (m + 1 : ℝ))⁻¹, inv_ne_zero (Real.sqrt_ne_zero'.mpr (by positivity)), fun i ↦ by
      rw [onesUnitaryMatrixU_eq_explicit, Matrix.mul_diagonal]
      simp [Fin.cases_zero]⟩,
    ⟨(Real.sqrt (m + 1 : ℝ))⁻¹, inv_ne_zero (Real.sqrt_ne_zero'.mpr (by positivity)), fun j ↦ by
      rw [Matrix.transpose_apply, onesUnitaryMatrixU_eq_explicit, Matrix.mul_diagonal]
      simp [Fin.cases_zero]⟩⟩

/-- Spectral control for dense projected preconditioners: let $P = \mathrm{diagonal}(d)$ satisfy
$\mathsf{P}_a \preccurlyeq P$, and let $X$ be an invertible change-of-basis matrix whose first
column and first inverse row are nonzero multiples of $\mathbf{1}_n$. Set $D_X = X^{-1} P X$ and
$\widetilde{A}_X = X^{-1} A X$. Then $\pi_2(D_X^{-1} \widetilde{A}_X)$ has strictly positive
eigenvalues, and every real eigenvalue $\beta$ of $\pi_2(D_X^{-1} \widetilde{A}_X)$ satisfies
$$a(P^{-1} A) - \frac{\lambda}{\lambda + \mu \min \eta} \le \beta \le
\rho(P^{-1} A) \le \min\left\{2, \frac{n}{n-1}\frac{\rho(L)}{a(L)}\right\}.$$ -/
theorem densePrecond_spectral_control [NeZero m] (G : GraphLaplacianKernel m)
    {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 ≤ μ)
    (d : Fin (m + 1) → ℝ)
    (hd_ge : ∀ i, jacobiPrecondDiag G lam μ i ≤ d i)
    (X Xinv : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hX_inv : X * Xinv = 1) (hXinv_mul : Xinv * X = 1)
    (hX_col0 : ∃ c₀ : ℝ, c₀ ≠ 0 ∧ ∀ i, X i 0 = c₀)
    (hXinv_row0 : ∃ r₀ : ℝ, r₀ ≠ 0 ∧ ∀ j, Xinv 0 j = r₀)
    {β : ℝ} (hβ : Module.End.HasEigenvalue
      (Matrix.toLin' (projSubblock₂ (Xinv * (Matrix.diagonal d)⁻¹ * X *
        (Xinv * nonlocalSystemMatrix lam μ G.mat * X)))) β) :
    0 < β ∧
      algebraicConnectivity (diagPrecondSim_isHermitian d
          (isHermitian_nonlocalSystemMatrix G lam μ)) -
        lam / (lam + μ * vecMin G.etaVec) ≤ β ∧
      β ≤ spectralRadiusHerm (diagPrecondSim_isHermitian d
          (isHermitian_nonlocalSystemMatrix G lam μ)) ∧
      β ≤ min 2 (((m + 1 : ℝ) / (m : ℝ)) *
        (spectralRadiusHerm (isHermitian_laplacianMatrix G) /
          algebraicConnectivity (isHermitian_laplacianMatrix G))) := by
  have hd_pos : ∀ i, 0 < d i := fun i ↦ lt_of_lt_of_le (jacobiPrecondDiag_pos G hlam hμ i) (hd_ge i)
  have hPd : Matrix.diagonal d * (Matrix.diagonal d)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.PosDef.diagonal hd_pos).isUnit)
  let A := nonlocalSystemMatrix lam μ G.mat
  let T := deflatedSystemMat G lam μ
  let Ahat := Xinv * A * X
  let Dinv := Xinv * (Matrix.diagonal d)⁻¹ * X
  obtain ⟨hAhat, hShat⟩ := Xinv_deflatedSystemMat_X_eq G lam μ hXinv_mul hX_col0 hXinv_row0
  have hproj_eq : projSubblock₂ (Dinv * Ahat) = projSubblock₂ Dinv * projSubblock₂ Ahat :=
    projSubblock₂_conj_dense_eq Dinv Ahat hAhat
  have hDinv_unit : IsUnit (projSubblock₂ Dinv) :=
    projSubblock₂_Xinv_invDiag_X_isUnit hd_pos hX_inv hXinv_mul hX_col0 hXinv_row0
  have hAhat_unit : IsUnit (projSubblock₂ Ahat) := by
    have hA_unit : IsUnit A := (nonlocalSystemMatrix_posDef G hlam hμ).isUnit
    have hX_unit : IsUnit X := ⟨⟨X, Xinv, hX_inv, hXinv_mul⟩, rfl⟩
    have hXinv_unit : IsUnit Xinv := ⟨⟨Xinv, X, hXinv_mul, hX_inv⟩, rfl⟩
    have hAhat_u : IsUnit Ahat := (hXinv_unit.mul hA_unit).mul hX_unit
    have hdet_ne : Ahat.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det _).mp hAhat_u |>.ne_zero
    have hdet_eq : Ahat.det = lam * (projSubblock₂ Ahat).det := by
      conv_lhs => rw [show Ahat = blockDiagScalar lam (projSubblock₂ Ahat) from hAhat]
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
      have hsub0 : (blockDiagScalar lam (projSubblock₂ Ahat)).submatrix
          Fin.succ (Fin.succAbove 0) = projSubblock₂ Ahat := by
        ext i j; simp [blockDiagScalar_succ_succ]
      have hrest : ∑ x : Fin m, (-1 : ℝ) ^ (x.succ : ℕ) *
          (blockDiagScalar lam (projSubblock₂ Ahat)) 0 x.succ *
          ((blockDiagScalar lam (projSubblock₂ Ahat)).submatrix
            Fin.succ x.succ.succAbove).det = 0 := by
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        simp [blockDiagScalar_zero_succ]
      rw [hrest, add_zero, hsub0]
      simp [blockDiagScalar_zero_zero]
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro h0
    rw [h0, mul_zero] at hdet_eq
    exact hdet_ne hdet_eq
  have hprod_unit : IsUnit (projSubblock₂ (Dinv * Ahat)) := by
    rw [hproj_eq]
    exact hDinv_unit.mul hAhat_unit
  rw [Module.End.hasEigenvalue_iff] at hβ
  obtain ⟨y, hy_mem, hy_ne⟩ := (Submodule.ne_bot_iff _).mp hβ
  rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hy_mem
  have hβ_ne : β ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hy_mem
    have hdet0 : (projSubblock₂ (Dinv * Ahat)).det = 0 :=
      Matrix.exists_mulVec_eq_zero_iff.mp ⟨y, hy_ne, hy_mem⟩
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hprod_unit).ne_zero hdet0
  let M_big := Dinv * (Xinv * T * X)
  let r : Fin m → ℝ := fun j ↦ M_big 0 j.succ
  let x : Fin (m + 1) → ℝ := Fin.cases ((r ⬝ᵥ y) / β) y
  have hx_ne : x ≠ 0 := by
    intro h0
    apply hy_ne
    ext i
    exact congr_fun h0 i.succ
  have hMbig_x : M_big *ᵥ x = β • x := by
    have hcol0 : ∀ i, M_big i 0 = 0 := fun i ↦ by
      dsimp only [M_big]
      rw [hShat, Matrix.mul_apply, Fin.sum_univ_succ]
      simp [blockDiagScalar_zero_zero, blockDiagScalar_succ_zero]
    have hbot : ∀ i j : Fin m, M_big i.succ j.succ = projSubblock₂ (Dinv * Ahat) i j := fun i j ↦ by
      dsimp only [M_big]
      rw [hproj_eq, hShat, Matrix.mul_apply, Fin.sum_univ_succ]
      simp only [blockDiagScalar_zero_succ, mul_zero, zero_add]
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ ↦ by
        simp [projSubblock₂_apply, blockDiagScalar_succ_succ, Ahat, A]
    ext a
    refine Fin.cases ?_ (fun i ↦ ?_) a
    · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hcol0 0, zero_mul, zero_add]
      simp only [x, Fin.cases_succ, Fin.cases_zero, Pi.smul_apply, smul_eq_mul]
      have hr : ∑ j : Fin m, M_big 0 j.succ * y j = r ⬝ᵥ y := rfl
      rw [hr]
      exact (mul_div_cancel₀ _ hβ_ne).symm
    · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hcol0 i.succ, zero_mul, zero_add]
      have hyi := congr_fun hy_mem i
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hyi
      simp_rw [hbot i]
      simpa [x] using hyi
  let MT := diagPrecondSim d T
  have hMT : MT.IsHermitian := diagPrecondSim_isHermitian d (deflatedSystemMat_isHermitian G lam μ)
  let z : Fin (m + 1) → ℝ := fun i ↦ Real.sqrt (d i) * (X *ᵥ x) i
  have hz_ne : z ≠ 0 := by
    intro h0
    apply hx_ne
    have hXx0 : X *ᵥ x = 0 := by
      ext i
      have hzi := congr_fun h0 i
      exact (mul_eq_zero.mp hzi).resolve_left (Real.sqrt_ne_zero'.mpr (hd_pos i))
    have hmul := congrArg (Xinv *ᵥ ·) hXx0
    rw [Matrix.mulVec_mulVec, hXinv_mul, Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
    exact hmul
  have hMT_apply : ∀ u : Fin (m + 1) → ℝ, ∀ i,
      (MT *ᵥ u) i = (Real.sqrt (d i))⁻¹ * (T *ᵥ fun j ↦ (Real.sqrt (d j))⁻¹ * u j) i := by
    intro u i
    dsimp only [MT]
    rw [diagPrecondSim_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.mulVec_diagonal]
    have hDu : (Matrix.diagonal fun j ↦ (Real.sqrt (d j))⁻¹) *ᵥ u =
        fun j ↦ (Real.sqrt (d j))⁻¹ * u j := by
      ext j; simp [Matrix.mulVec_diagonal]
    rw [hDu]
  have hMT_z : MT *ᵥ z = β • z := by
    have hPTXx : (Matrix.diagonal d)⁻¹ *ᵥ (T *ᵥ (X *ᵥ x)) = X *ᵥ (β • x) := by
      have hmul := congrArg (X *ᵥ ·) hMbig_x
      have h1 : X *ᵥ (M_big *ᵥ x) = (Matrix.diagonal d)⁻¹ *ᵥ (T *ᵥ (X *ᵥ x)) := by
        have hMbig_eq : M_big = Xinv * (Matrix.diagonal d)⁻¹ * T * X := by
          calc M_big
              = (Xinv * (Matrix.diagonal d)⁻¹) * (X * Xinv) * (T * X) := by
                simp only [M_big, Dinv, Matrix.mul_assoc]
            _ = Xinv * (Matrix.diagonal d)⁻¹ * T * X := by
                rw [hX_inv, Matrix.mul_one]
                simp only [Matrix.mul_assoc]
        calc X *ᵥ (M_big *ᵥ x)
            = ((X * Xinv) * ((Matrix.diagonal d)⁻¹ * (T * X))) *ᵥ x := by
              rw [hMbig_eq, Matrix.mulVec_mulVec]
              simp only [Matrix.mul_assoc]
          _ = (Matrix.diagonal d)⁻¹ *ᵥ (T *ᵥ (X *ᵥ x)) := by
              rw [hX_inv, Matrix.one_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      rw [h1] at hmul
      exact hmul
    ext i
    have hdiag_i : ∀ k, (Matrix.diagonal d)⁻¹ k k = (d k)⁻¹ := fun k ↦ by
      have h00 := congr_fun (congr_fun hPd k) k
      rw [Matrix.diagonal_mul, Matrix.one_apply_eq] at h00
      exact eq_inv_of_mul_eq_one_right h00
    have hdiag_ne : ∀ j k, j ≠ k → (Matrix.diagonal d)⁻¹ j k = 0 := fun j k hjk ↦ by
      have h00 := congr_fun (congr_fun hPd j) k
      rw [Matrix.diagonal_mul, Matrix.one_apply_ne hjk] at h00
      exact (mul_eq_zero.mp h00).resolve_left (hd_pos j).ne'
    have hPinv_mul :
        ∀ u : Fin (m + 1) → ℝ, ∀ k, ((Matrix.diagonal d)⁻¹ *ᵥ u) k = (d k)⁻¹ * u k := by
      intro u k
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single k]
      · rw [hdiag_i k]
      · intro r _ hrk; rw [hdiag_ne k r hrk.symm, zero_mul]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    have hMTz_i : (MT *ᵥ z) i = (Real.sqrt (d i))⁻¹ * (T *ᵥ (X *ᵥ x)) i := by
      rw [hMT_apply]
      have hvec : (fun j ↦ (Real.sqrt (d j))⁻¹ * z j) = X *ᵥ x := by
        ext j
        have hne : Real.sqrt (d j) ≠ 0 := Real.sqrt_ne_zero'.mpr (hd_pos j)
        dsimp only [z]
        exact inv_mul_cancel_left₀ hne _
      rw [hvec]
    have hPT_i := congr_fun hPTXx i
    rw [hPinv_mul, Matrix.mulVec_smul] at hPT_i
    have hdi_ne : d i ≠ 0 := (hd_pos i).ne'
    have hne : Real.sqrt (d i) ≠ 0 := Real.sqrt_ne_zero'.mpr (hd_pos i)
    rw [hMTz_i]
    calc (Real.sqrt (d i))⁻¹ * (T *ᵥ (X *ᵥ x)) i
          = Real.sqrt (d i) * ((d i)⁻¹ * (T *ᵥ (X *ᵥ x)) i) := by
            field_simp
            rw [Real.sq_sqrt (hd_pos i).le]
            ring
      _ = Real.sqrt (d i) * (β * (X *ᵥ x) i) := by rw [hPT_i]; rfl
      _ = β * z i := by simp only [z]; ring
  have hzz_pos : 0 < z ⬝ᵥ z := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hz_ne
    have hsum : 0 < ∑ k : Fin (m + 1), z k ^ 2 :=
      Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
    simpa [dotProduct, sq] using hsum
  have hMT_psd : MT.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hMT, fun u ↦ ?_⟩
    rw [star_trivial, diagPrecondSim_quad]
    simpa using (deflatedSystemMat_posSemidef G hlam hμ).dotProduct_mulVec_nonneg _
  have hβ_pos : 0 < β := by
    have hnn : 0 ≤ z ⬝ᵥ (MT *ᵥ z) := by simpa using hMT_psd.dotProduct_mulVec_nonneg z
    rw [hMT_z, dotProduct_smul, smul_eq_mul] at hnn
    have hle : 0 ≤ β := nonneg_of_mul_nonneg_left hnn hzz_pos
    exact lt_of_le_of_ne hle hβ_ne.symm
  let v₁ : Fin (m + 1) → ℝ := fun i ↦ Real.sqrt (d i)
  have hv₁_ker : MT *ᵥ v₁ = 0 := by
    ext i
    rw [hMT_apply]
    have hfun : (fun j ↦ (Real.sqrt (d j))⁻¹ * v₁ j) = onesVec m := by
      ext j
      have hne : Real.sqrt (d j) ≠ 0 := Real.sqrt_ne_zero'.mpr (hd_pos j)
      dsimp only [v₁]
      rw [onesVec_apply]
      exact inv_mul_cancel₀ hne
    rw [hfun, deflatedSystemMat_mulVec_ones, Pi.zero_apply, mul_zero]
  have hMT_ker_iff : ∀ u : Fin (m + 1) → ℝ, MT *ᵥ u = 0 ↔ ∃ c : ℝ, u = c • v₁ := by
    intro u
    constructor
    · intro hMu
      let u' : Fin (m + 1) → ℝ := fun j ↦ (Real.sqrt (d j))⁻¹ * u j
      have hTu' : T *ᵥ u' = 0 := by
        ext i
        have hi := congr_fun hMu i
        rw [hMT_apply, Pi.zero_apply] at hi
        have hne : (Real.sqrt (d i))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr (hd_pos i))
        exact (mul_eq_zero.mp hi).resolve_left hne
      obtain ⟨c, hc⟩ := (deflatedSystemMat_mulVec_eq_zero_iff G hlam hμ u').mp hTu'
      refine ⟨c, ?_⟩
      ext i
      have hci := congr_fun hc i
      have hne : Real.sqrt (d i) ≠ 0 := Real.sqrt_ne_zero'.mpr (hd_pos i)
      dsimp only [u'] at hci
      simp only [Pi.smul_apply, smul_eq_mul, onesVec_apply, mul_one] at hci
      change u i = c * v₁ i
      calc u i = Real.sqrt (d i) * ((Real.sqrt (d i))⁻¹ * u i) := by field_simp
        _ = Real.sqrt (d i) * c := by rw [hci]
        _ = c * v₁ i := by simp [v₁, mul_comm]
    · rintro ⟨c, rfl⟩
      rw [Matrix.mulVec_smul, hv₁_ker, smul_zero]
  have hv₁_orth_z : v₁ ⬝ᵥ z = 0 := by
    have hMT_sym : MTᵀ = MT := by simpa [Matrix.IsHermitian] using hMT
    have hsym : β * (v₁ ⬝ᵥ z) = 0 := by
      calc β * (v₁ ⬝ᵥ z) = v₁ ⬝ᵥ (β • z) := by rw [dotProduct_smul, smul_eq_mul]
        _ = v₁ ⬝ᵥ (MT *ᵥ z) := by rw [hMT_z]
        _ = (v₁ ᵥ* MT) ⬝ᵥ z := Matrix.dotProduct_mulVec v₁ MT z
        _ = (MT *ᵥ v₁) ⬝ᵥ z := by
              nth_rw 1 [← hMT_sym]
              rw [Matrix.vecMul_transpose]
        _ = 0 := by rw [hv₁_ker, zero_dotProduct]
    exact (mul_eq_zero.mp hsym).resolve_left hβ_ne
  have haMT_le_β : algebraicConnectivity hMT ≤ β := by
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (m + 1))))
    let idxLast : Fin (Fintype.card (Fin (m + 1))) :=
      finCongr (Fintype.card_fin (m + 1)).symm (Fin.last m)
    let iLast := e idxLast
    have hMT_eigLast : hMT.eigenvalues iLast = 0 := by
      rw [hMT.eigenvalues_apply_equivOfCardEq]
      dsimp only [idxLast]
      rw [← minEig_def]
      have hge0 : 0 ≤ minEig hMT := by
        rw [minEig_def]
        exact hMT_psd.eigenvalues₀_nonneg _
      have hle0 : minEig hMT ≤ 0 := by
        have hq := (minEig_mul_le_dotProduct_mulVec_le_maxEig hMT v₁).1
        rw [hv₁_ker, dotProduct_zero] at hq
        have hv1pos : 0 < v₁ ⬝ᵥ v₁ := by
          have hsum : 0 < ∑ k : Fin (m + 1), v₁ k ^ 2 :=
            Finset.sum_pos (fun k _ ↦ sq_pos_of_pos (Real.sqrt_pos.mpr (hd_pos k)))
              Finset.univ_nonempty
          simpa [dotProduct, sq] using hsum
        exact nonpos_of_mul_nonpos_left hq hv1pos
      exact le_antisymm hle0 hge0
    have hvLast_mul : MT *ᵥ WithLp.ofLp (hMT.eigenvectorBasis iLast) = 0 := by
      have hlin := hMT.mulVec_eigenvectorBasis iLast
      rw [hMT_eigLast, zero_smul] at hlin
      exact hlin
    obtain ⟨c₀, hc₀⟩ := (hMT_ker_iff _).mp hvLast_mul
    let zE : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 z
    let b := hMT.eigenvectorBasis
    have hcoeff_last : b.repr zE iLast = 0 := by
      have hinner : @inner ℝ _ _ (b iLast) zE = 0 := by
        rw [PiLp.inner_apply]
        have h1 : ∀ k, (b iLast).ofLp k = c₀ * v₁ k := fun k ↦ congr_fun hc₀ k
        calc ∑ k : Fin (m + 1), inner ℝ ((b iLast).ofLp k) (zE.ofLp k)
              = ∑ k : Fin (m + 1), (c₀ * v₁ k) * z k := by
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                simp [h1 k, inner, mul_comm, zE]
          _ = c₀ * (v₁ ⬝ᵥ z) := by
                rw [dotProduct, Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ ↦ by ring
          _ = 0 := by rw [hv₁_orth_z, mul_zero]
      simpa [b.repr_apply_apply] using hinner
    have hnorm : z ⬝ᵥ z = ∑ j : Fin (m + 1), (b.repr zE j) ^ 2 := by
      have h1 : z ⬝ᵥ z = ‖zE‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]; simp [zE, dotProduct, sq]
      have h2 : ‖zE‖ ^ 2 = ‖b.repr zE‖ ^ 2 := by rw [b.repr.norm_map zE]
      rw [h1, h2, PiLp.norm_sq_eq_of_L2]
      simp only [Real.norm_eq_abs, sq_abs]
    have hspec : z ⬝ᵥ (MT *ᵥ z) = ∑ j : Fin (m + 1), hMT.eigenvalues j * (b.repr zE j) ^ 2 := by
      have hlin : z ⬝ᵥ (MT *ᵥ z) = @inner ℝ _ _ zE (Matrix.toEuclideanLin MT zE) := by
        rw [PiLp.inner_apply, dotProduct]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change z i * (MT *ᵥ z) i = inner ℝ (zE i) ((WithLp.toLp 2 (MT *ᵥ z)) i)
        simp [zE, inner, mul_comm]
      have hsum : zE = ∑ j : Fin (m + 1), (b.repr zE j) • b j := (b.sum_repr zE).symm
      have hmap : Matrix.toEuclideanLin MT zE =
          ∑ j : Fin (m + 1), (b.repr zE j * hMT.eigenvalues j) • b j := by
        nth_rw 1 [hsum]
        simp only [map_sum, map_smul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have heig : (Matrix.toEuclideanLin MT) (b j) = hMT.eigenvalues j • b j :=
          congrArg (WithLp.toLp 2) (hMT.mulVec_eigenvectorBasis j)
        rw [heig, smul_smul, mul_comm]
      rw [hlin, hmap]
      nth_rw 1 [hsum]
      simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, b.inner_eq_ite]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single j]
      · simp [sq]; ring
      · intro k _ hkj; simp [hkj]
      · intro hk; exact absurd (Finset.mem_univ j) hk
    have hray_ge : algebraicConnectivity hMT * (z ⬝ᵥ z) ≤ z ⬝ᵥ (MT *ᵥ z) := by
      rw [hnorm, hspec, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      by_cases hj : j = iLast
      · subst hj; simp [hcoeff_last]
      · have hsymm_ne : e.symm j ≠ idxLast := fun h ↦ hj (by
          calc j = e (e.symm j) := (Equiv.apply_symm_apply e j).symm
            _ = e idxLast := congrArg e h)
        have hm_pos : 0 < m := NeZero.pos m
        have hlt_m : (e.symm j).1 < m := by
          have hle_m : (e.symm j).1 ≤ m :=
            Nat.le_of_lt_succ (by simpa [Fintype.card_fin] using (e.symm j).2)
          refine lt_of_le_of_ne hle_m fun heq ↦ hsymm_ne (Fin.ext ?_)
          simp [idxLast, heq]
        have heig_ge : algebraicConnectivity hMT ≤ hMT.eigenvalues j := by
          have hrew : hMT.eigenvalues j = hMT.eigenvalues₀ (e.symm j) := by
            rw [← hMT.eigenvalues_apply_equivOfCardEq, Equiv.apply_symm_apply]
          rw [hrew, algebraicConnectivity_def]
          refine hMT.eigenvalues₀_antitone ?_
          change (e.symm j).1 ≤ m - 1
          omega
        exact mul_le_mul_of_nonneg_right heig_ge (sq_nonneg _)
    rw [hMT_z, dotProduct_smul, smul_eq_mul] at hray_ge
    exact le_of_mul_le_mul_right hray_ge hzz_pos
  have hβ_le_MT : β ≤ maxEig hMT := by
    have hq := (minEig_mul_le_dotProduct_mulVec_le_maxEig hMT z).2
    rw [hMT_z, dotProduct_smul, smul_eq_mul] at hq
    exact le_of_mul_le_mul_right hq hzz_pos
  let Ma := diagPrecondSim d A
  have hMa : Ma.IsHermitian :=
    diagPrecondSim_isHermitian d (isHermitian_nonlocalSystemMatrix G lam μ)
  let R := diagPrecondSim d (-(lam / (m + 1 : ℝ)) • onesMatrix m)
  have hR : R.IsHermitian := diagPrecondSim_isHermitian d
    (by ext i j; simp [onesMatrix_apply])
  have hMT_eq : MT = Ma + R := by
    dsimp only [MT, Ma, R, T]
    rw [diagPrecondSim_def, diagPrecondSim_def, diagPrecondSim_def, deflatedSystemMat_def,
      sub_eq_add_neg, ← neg_smul, Matrix.mul_add, Matrix.add_mul]
  have hR_nonpos : ∀ u : Fin (m + 1) → ℝ, u ⬝ᵥ (R *ᵥ u) ≤ 0 := by
    intro u
    rw [diagPrecondSim_quad]
    have h1 : (fun i ↦ (Real.sqrt (d i))⁻¹ * u i) ⬝ᵥ
        ((-(lam / (m + 1 : ℝ)) • onesMatrix m) *ᵥ fun i ↦ (Real.sqrt (d i))⁻¹ * u i) =
        -(lam / (m + 1 : ℝ)) * (∑ i : Fin (m + 1), (Real.sqrt (d i))⁻¹ * u i) ^ 2 := by
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      congr 1
      simp only [Matrix.mulVec, dotProduct, onesMatrix_apply, one_mul]
      rw [← Finset.sum_mul, ← sq]
    rw [h1]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _)
  have hMa_psd : Ma.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hMa, fun u ↦ ?_⟩
    rw [star_trivial, diagPrecondSim_quad]
    simpa using (nonlocalSystemMatrix_posDef G hlam hμ).posSemidef.dotProduct_mulVec_nonneg _
  have hMT_le_Ma : maxEig hMT ≤ spectralRadiusHerm hMa := by
    rw [spectralRadiusHerm_eq_maxEig_of_posSemidef hMa_psd]
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (m + 1))))
    let v0 := hMT.eigenvectorBasis (e 0)
    have hv0_norm : (WithLp.ofLp v0) ⬝ᵥ (WithLp.ofLp v0) = 1 := by
      have hn : ‖v0‖ = 1 := hMT.eigenvectorBasis.orthonormal.1 (e 0)
      have h2 : (WithLp.ofLp v0) ⬝ᵥ (WithLp.ofLp v0) = ‖v0‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]; simp [dotProduct, sq]
      rw [h2, hn, one_pow]
    have hMT_v0 : MT *ᵥ WithLp.ofLp v0 = maxEig hMT • WithLp.ofLp v0 := by
      have h1 := hMT.mulVec_eigenvectorBasis (e 0)
      rw [hMT.eigenvalues_apply_equivOfCardEq, ← maxEig_def] at h1
      exact h1
    have hq_MT : WithLp.ofLp v0 ⬝ᵥ (MT *ᵥ WithLp.ofLp v0) = maxEig hMT := by
      rw [hMT_v0, dotProduct_smul, hv0_norm, smul_eq_mul, mul_one]
    have hq_Ma : WithLp.ofLp v0 ⬝ᵥ (Ma *ᵥ WithLp.ofLp v0) ≤ maxEig hMa := by
      have h1 := (minEig_mul_le_dotProduct_mulVec_le_maxEig hMa (WithLp.ofLp v0)).2
      rwa [hv0_norm, mul_one] at h1
    have hq_split : WithLp.ofLp v0 ⬝ᵥ (MT *ᵥ WithLp.ofLp v0) =
        WithLp.ofLp v0 ⬝ᵥ (Ma *ᵥ WithLp.ofLp v0) +
          WithLp.ofLp v0 ⬝ᵥ (R *ᵥ WithLp.ofLp v0) := by
      rw [hMT_eq, Matrix.add_mulVec, dotProduct_add]
    linarith [hR_nonpos (WithLp.ofLp v0)]
  have hMa_le_min2 : spectralRadiusHerm hMa ≤ min 2 (((m + 1 : ℝ) / (m : ℝ)) *
      (spectralRadiusHerm (isHermitian_laplacianMatrix G) /
        algebraicConnectivity (isHermitian_laplacianMatrix G))) := by
    rw [spectralRadiusHerm_eq_maxEig_of_posSemidef hMa_psd, maxEig_def]
    refine (diagPrecondSim_eig_sandwich (lo := 0) hd_pos
      (isHermitian_nonlocalSystemMatrix G lam μ) (fun x hx ↦ ?_) 0).2
    have hPa_pos : 0 < x ⬝ᵥ (jacobiPrecond G lam μ *ᵥ x) := by
      simpa using (jacobiPrecond_posDef G hlam hμ).dotProduct_mulVec_pos hx
    have hPa_le_P : x ⬝ᵥ (jacobiPrecond G lam μ *ᵥ x) ≤ x ⬝ᵥ (Matrix.diagonal d *ᵥ x) := by
      simp only [dotProduct, jacobiPrecond_def, Matrix.mulVec_diagonal]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hxi2 : 0 ≤ x i * x i := mul_self_nonneg (x i)
      calc x i * (jacobiPrecondDiag G lam μ i * x i)
            = jacobiPrecondDiag G lam μ i * (x i * x i) := by ring
        _ ≤ d i * (x i * x i) := mul_le_mul_of_nonneg_right (hd_ge i) hxi2
        _ = x i * (d i * x i) := by ring
    have hAx_nn : 0 ≤ x ⬝ᵥ (A *ᵥ x) := by
      simpa using (nonlocalSystemMatrix_posDef G hlam hμ).posSemidef.dotProduct_mulVec_nonneg x
    have h0_le : 0 ≤ genRayleigh A (Matrix.diagonal d) x := by
      rw [genRayleigh_def]
      exact div_nonneg hAx_nn (hPa_pos.trans_le hPa_le_P).le
    have hray := (rayleigh_jacobiPrecond_bounds G hlam hμ hx).2
    have hle_Pa :
        genRayleigh A (Matrix.diagonal d) x ≤ genRayleigh A (jacobiPrecond G lam μ) x := by
      rw [genRayleigh_def, genRayleigh_def]
      exact div_le_div_of_nonneg_left hAx_nn hPa_pos hPa_le_P
    exact ⟨h0_le, hle_Pa.trans hray⟩
  have hweyl :
      algebraicConnectivity hMa + minEig hR ≤ algebraicConnectivity hMT := by
    have hm_pos := NeZero.pos m
    let idxAlg : Fin (Fintype.card (Fin (m + 1))) :=
      finCongr (Fintype.card_fin (m + 1)).symm ⟨m - 1, by omega⟩
    let idxLast : Fin (Fintype.card (Fin (m + 1))) :=
      finCongr (Fintype.card_fin (m + 1)).symm (Fin.last m)
    have hcond : (idxAlg : ℕ) + Fintype.card (Fin (m + 1)) ≤ idxAlg + idxLast + 1 := by
      simp only [idxAlg, idxLast, Fintype.card_fin, finCongr_apply, Fin.val_cast, Fin.val_last]
      omega
    have hw := hMa.le_eigenvalues₀_add hR hcond
    have hcongr_gen : ∀ (hMT' : MT.IsHermitian),
        (hMa.add hR).eigenvalues₀ idxAlg = hMT'.eigenvalues₀ idxAlg := by
      rw [hMT_eq]
      intro _
      rfl
    have hcongr := hcongr_gen hMT
    rw [algebraicConnectivity_def, algebraicConnectivity_def, minEig_def]
    dsimp only [idxAlg, idxLast] at hw hcongr
    linarith
  have hR_min : -(lam / (lam + μ * vecMin G.etaVec)) ≤ minEig hR := by
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (m + 1))))
    let idxLast : Fin (Fintype.card (Fin (m + 1))) :=
      finCongr (Fintype.card_fin (m + 1)).symm (Fin.last m)
    let vL := hR.eigenvectorBasis (e idxLast)
    have hvL_norm : (WithLp.ofLp vL) ⬝ᵥ (WithLp.ofLp vL) = 1 := by
      have hn : ‖vL‖ = 1 := hR.eigenvectorBasis.orthonormal.1 (e idxLast)
      have h2 : (WithLp.ofLp vL) ⬝ᵥ (WithLp.ofLp vL) = ‖vL‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]; simp [dotProduct, sq]
      rw [h2, hn, one_pow]
    have hR_vL : R *ᵥ WithLp.ofLp vL = minEig hR • WithLp.ofLp vL := by
      have h1 := hR.mulVec_eigenvectorBasis (e idxLast)
      rw [hR.eigenvalues_apply_equivOfCardEq] at h1
      dsimp only [idxLast] at h1
      rw [← minEig_def] at h1
      exact h1
    have hq_R : WithLp.ofLp vL ⬝ᵥ (R *ᵥ WithLp.ofLp vL) = minEig hR := by
      rw [hR_vL, dotProduct_smul, hvL_norm, smul_eq_mul, mul_one]
    rw [← hq_R, diagPrecondSim_quad]
    have h1 : (fun i ↦ (Real.sqrt (d i))⁻¹ * (WithLp.ofLp vL) i) ⬝ᵥ
        ((-(lam / (m + 1 : ℝ)) • onesMatrix m) *ᵥ
          fun i ↦ (Real.sqrt (d i))⁻¹ * (WithLp.ofLp vL) i) =
        -(lam / (m + 1 : ℝ)) *
          (∑ i : Fin (m + 1), (Real.sqrt (d i))⁻¹ * (WithLp.ofLp vL) i) ^ 2 := by
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      congr 1
      simp only [Matrix.mulVec, dotProduct, onesMatrix_apply, one_mul]
      rw [← Finset.sum_mul, ← sq]
    rw [h1]
    have hcs :
        (∑ i : Fin (m + 1), (Real.sqrt (d i))⁻¹ * (WithLp.ofLp vL) i) ^ 2 ≤
          (∑ i : Fin (m + 1), (d i)⁻¹) * (WithLp.ofLp vL ⬝ᵥ WithLp.ofLp vL) := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (m + 1)))
        (fun i ↦ (Real.sqrt (d i))⁻¹) (fun i ↦ (WithLp.ofLp vL) i)
      have hsq_d :
          ∑ i : Fin (m + 1), ((Real.sqrt (d i))⁻¹) ^ 2 = ∑ i : Fin (m + 1), (d i)⁻¹ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inv_pow, Real.sq_sqrt (hd_pos i).le]
      have hv_sq :
          ∑ i : Fin (m + 1), ((WithLp.ofLp vL) i) ^ 2 = WithLp.ofLp vL ⬝ᵥ WithLp.ofLp vL := by
        simp [dotProduct, sq]
      rw [hsq_d, hv_sq] at h
      exact h
    rw [hvL_norm, mul_one] at hcs
    have hη_min_pos : 0 < vecMin G.etaVec := by
      obtain ⟨i₀, hi₀⟩ := exists_eq_vecMin G.etaVec
      rw [← hi₀]; exact G.etaVec_pos i₀
    have hden_pos : 0 < lam + μ * vecMin G.etaVec :=
      add_pos_of_pos_of_nonneg hlam (mul_nonneg hμ hη_min_pos.le)
    have hsum_inv_le :
        ∑ i : Fin (m + 1), (d i)⁻¹ ≤ (m + 1 : ℝ) * (lam + μ * vecMin G.etaVec)⁻¹ := by
      calc ∑ i : Fin (m + 1), (d i)⁻¹
            ≤ ∑ _i : Fin (m + 1), (lam + μ * vecMin G.etaVec)⁻¹ := by
              refine Finset.sum_le_sum fun i _ ↦ inv_anti₀ hden_pos ?_
              have hle := hd_ge i
              rw [jacobiPrecondDiag_apply] at hle
              linarith [mul_le_mul_of_nonneg_left (vecMin_le G.etaVec i) hμ]
        _ = (m + 1 : ℝ) * (lam + μ * vecMin G.etaVec)⁻¹ := by
              simp [Finset.sum_const]
    have hsq_le : (∑ i : Fin (m + 1), (Real.sqrt (d i))⁻¹ * (WithLp.ofLp vL) i) ^ 2 ≤
        (m + 1 : ℝ) * (lam + μ * vecMin G.etaVec)⁻¹ := hcs.trans hsum_inv_le
    have hmul := mul_le_mul_of_nonneg_left hsq_le (by positivity : 0 ≤ lam / (m + 1 : ℝ))
    have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
    calc -(lam / (lam + μ * vecMin G.etaVec))
          = -((lam / (m + 1 : ℝ)) * ((m + 1 : ℝ) * (lam + μ * vecMin G.etaVec)⁻¹)) := by
            field_simp
      _ ≤ -((lam / (m + 1 : ℝ)) *
            (∑ i : Fin (m + 1), (Real.sqrt (d i))⁻¹ * (WithLp.ofLp vL) i) ^ 2) :=
            neg_le_neg hmul
      _ = -(lam / (m + 1 : ℝ)) *
            (∑ i : Fin (m + 1), (Real.sqrt (d i))⁻¹ * (WithLp.ofLp vL) i) ^ 2 := by
            ring
  refine ⟨hβ_pos, ?_, hβ_le_MT.trans hMT_le_Ma, hβ_le_MT.trans (hMT_le_Ma.trans hMa_le_min2)⟩
  linarith

/-- Dense projected preconditioner spectral bounds for `X = onesBasisMatrixQ m`. -/
theorem densePrecond_spectral_control_Q [NeZero m] (G : GraphLaplacianKernel m)
    {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 ≤ μ)
    (d : Fin (m + 1) → ℝ)
    (hd_ge : ∀ i, jacobiPrecondDiag G lam μ i ≤ d i)
    {β : ℝ} (hβ : Module.End.HasEigenvalue
      (Matrix.toLin' (projSubblock₂ (onesBasisMatrixQInv m * (Matrix.diagonal d)⁻¹ *
        onesBasisMatrixQ m *
        (onesBasisMatrixQInv m * nonlocalSystemMatrix lam μ G.mat * onesBasisMatrixQ m)))) β) :
    0 < β ∧
      algebraicConnectivity (diagPrecondSim_isHermitian d
          (isHermitian_nonlocalSystemMatrix G lam μ)) -
        lam / (lam + μ * vecMin G.etaVec) ≤ β ∧
      β ≤ spectralRadiusHerm (diagPrecondSim_isHermitian d
          (isHermitian_nonlocalSystemMatrix G lam μ)) ∧
      β ≤ min 2 (((m + 1 : ℝ) / (m : ℝ)) *
        (spectralRadiusHerm (isHermitian_laplacianMatrix G) /
          algebraicConnectivity (isHermitian_laplacianMatrix G))) := by
  obtain ⟨h1, h2, h3, h4⟩ := onesBasisMatrixQ_basis_hyps m
  exact densePrecond_spectral_control G hlam hμ d hd_ge
    (onesBasisMatrixQ m) (onesBasisMatrixQInv m) h1 h2 h3 h4 hβ

/-- Dense projected preconditioner spectral bounds for `X = onesUnitaryMatrixU m`. -/
theorem densePrecond_spectral_control_U [NeZero m] (G : GraphLaplacianKernel m)
    {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 ≤ μ)
    (d : Fin (m + 1) → ℝ)
    (hd_ge : ∀ i, jacobiPrecondDiag G lam μ i ≤ d i)
    {β : ℝ} (hβ : Module.End.HasEigenvalue
      (Matrix.toLin' (projSubblock₂ ((onesUnitaryMatrixU m)ᵀ * (Matrix.diagonal d)⁻¹ *
        onesUnitaryMatrixU m *
        ((onesUnitaryMatrixU m)ᵀ * nonlocalSystemMatrix lam μ G.mat *
          onesUnitaryMatrixU m)))) β) :
    0 < β ∧
      algebraicConnectivity (diagPrecondSim_isHermitian d
          (isHermitian_nonlocalSystemMatrix G lam μ)) -
        lam / (lam + μ * vecMin G.etaVec) ≤ β ∧
      β ≤ spectralRadiusHerm (diagPrecondSim_isHermitian d
          (isHermitian_nonlocalSystemMatrix G lam μ)) ∧
      β ≤ min 2 (((m + 1 : ℝ) / (m : ℝ)) *
        (spectralRadiusHerm (isHermitian_laplacianMatrix G) /
          algebraicConnectivity (isHermitian_laplacianMatrix G))) := by
  obtain ⟨h1, h2, h3, h4⟩ := onesUnitaryMatrixU_basis_hyps m
  exact densePrecond_spectral_control G hlam hμ d hd_ge
    (onesUnitaryMatrixU m) (onesUnitaryMatrixU m)ᵀ h1 h2 h3 h4 hβ

private lemma charpoly_diagPrecondSim_deflated_eq (G : GraphLaplacianKernel m)
    (lam μ : ℝ) (d : Fin (m + 1) → ℝ) (hd_pos : ∀ i, 0 < d i)
    (X Xinv : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hX_inv : X * Xinv = 1) (hXinv_mul : Xinv * X = 1)
    (hX_col0 : ∃ c₀ : ℝ, c₀ ≠ 0 ∧ ∀ i, X i 0 = c₀)
    (hXinv_row0 : ∃ r₀ : ℝ, r₀ ≠ 0 ∧ ∀ j, Xinv 0 j = r₀) :
    (diagPrecondSim d (deflatedSystemMat G lam μ)).charpoly =
      Polynomial.X * (projSubblock₂ (Xinv * (Matrix.diagonal d)⁻¹ * X *
        (Xinv * nonlocalSystemMatrix lam μ G.mat * X))).charpoly := by
  let A := nonlocalSystemMatrix lam μ G.mat
  let T := deflatedSystemMat G lam μ
  let Ahat := Xinv * A * X
  let Dinv := Xinv * (Matrix.diagonal d)⁻¹ * X
  let B₂ := projSubblock₂ (Dinv * Ahat)
  obtain ⟨hAhat, hShat⟩ := Xinv_deflatedSystemMat_X_eq G lam μ hXinv_mul hX_col0 hXinv_row0
  have hproj_eq : projSubblock₂ (Dinv * Ahat) = projSubblock₂ Dinv * projSubblock₂ Ahat :=
    projSubblock₂_conj_dense_eq Dinv Ahat hAhat
  let M_big := Dinv * (Xinv * T * X)
  have hX_unit : IsUnit X := IsUnit.of_mul_eq_one Xinv hX_inv
  have hX_inv_eq : X⁻¹ = Xinv := Matrix.inv_eq_left_inv hXinv_mul
  have hsim_Mbig : similarityTransform X ((Matrix.diagonal d)⁻¹ * T) = M_big := by
    rw [similarityTransform_def, hX_inv_eq]
    calc Xinv * ((Matrix.diagonal d)⁻¹ * T) * X
        = (Xinv * (Matrix.diagonal d)⁻¹) * (X * Xinv) * (T * X) := by
          rw [hX_inv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = M_big := by simp only [M_big, Dinv, Matrix.mul_assoc]
  have hMbig_00 : M_big 0 0 = 0 := by
    dsimp only [M_big]; rw [hShat, Matrix.mul_apply, Fin.sum_univ_succ]
    simp [blockDiagScalar_zero_zero, blockDiagScalar_succ_zero]
  have hMbig_col0 : ∀ i : Fin m, M_big i.succ 0 = 0 := fun i ↦ by
    dsimp only [M_big]; rw [hShat, Matrix.mul_apply, Fin.sum_univ_succ]
    simp [blockDiagScalar_zero_zero, blockDiagScalar_succ_zero]
  have hMbig_bot : lowerRightBlock M_big = B₂ := by
    ext i j
    rw [lowerRightBlock_apply]
    dsimp only [M_big, B₂]
    rw [hproj_eq, hShat, Matrix.mul_apply, Fin.sum_univ_succ]
    simp only [blockDiagScalar_zero_succ, mul_zero, zero_add]
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ by
      simp [projSubblock₂_apply, blockDiagScalar_succ_succ, Ahat, A]
  rw [← (spectrum_inv_diagonal_mul hd_pos (deflatedSystemMat_isHermitian G lam μ)).1,
    ← charpoly_similarityTransform hX_unit, hsim_Mbig,
    charpoly_eq_mul_charpoly_lowerRightBlock M_big hMbig_col0, hMbig_00, hMbig_bot]
  simp [B₂, Dinv, Ahat, A]

/-- Complete real splitting, complex-spectrum reality, strictly positive least eigenvalue, and
spectrum interval inclusion for the dense projected preconditioned subblock
$\pi_2(D_X^{-1} \widetilde{A}_X)$: its characteristic polynomial splits over $\mathbb{R}$, its
smallest eigenvalue equals $a(P^{-1} T) > 0$, and its entire spectrum lies in
$$\left[a(P^{-1} A) - \frac{\lambda}{\lambda + \mu \min \eta},\;
\min\left\{\rho(P^{-1} A),\, 2,\, \frac{n}{n-1}\frac{\rho(L)}{a(L)}\right\}\right].$$ -/
theorem densePrecond_spectrum_splits_and_isLeast [NeZero m] (G : GraphLaplacianKernel m)
    {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 ≤ μ)
    (d : Fin (m + 1) → ℝ)
    (hd_ge : ∀ i, jacobiPrecondDiag G lam μ i ≤ d i)
    (X Xinv : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hX_inv : X * Xinv = 1) (hXinv_mul : Xinv * X = 1)
    (hX_col0 : ∃ c₀ : ℝ, c₀ ≠ 0 ∧ ∀ i, X i 0 = c₀)
    (hXinv_row0 : ∃ r₀ : ℝ, r₀ ≠ 0 ∧ ∀ j, Xinv 0 j = r₀) :
    let B₂ := projSubblock₂ (Xinv * (Matrix.diagonal d)⁻¹ * X *
      (Xinv * nonlocalSystemMatrix lam μ G.mat * X))
    let hMT := diagPrecondSim_isHermitian d (deflatedSystemMat_isHermitian G lam μ)
    B₂.charpoly.Splits ∧
      spectrum ℂ (B₂.map (algebraMap ℝ ℂ)) = algebraMap ℝ ℂ '' spectrum ℝ B₂ ∧
      0 < algebraicConnectivity hMT ∧
      IsLeast (spectrum ℝ B₂) (algebraicConnectivity hMT) ∧
      spectrum ℝ B₂ ⊆
        Set.Icc
          (algebraicConnectivity
              (diagPrecondSim_isHermitian d (isHermitian_nonlocalSystemMatrix G lam μ)) -
            lam / (lam + μ * vecMin G.etaVec))
          (min
            (spectralRadiusHerm
              (diagPrecondSim_isHermitian d (isHermitian_nonlocalSystemMatrix G lam μ)))
            (min 2 (((m + 1 : ℝ) / (m : ℝ)) *
              (spectralRadiusHerm (isHermitian_laplacianMatrix G) /
                algebraicConnectivity (isHermitian_laplacianMatrix G))))) := by
  classical
  intro B₂ hMT
  have hd_pos : ∀ i, 0 < d i := fun i ↦ lt_of_lt_of_le (jacobiPrecondDiag_pos G hlam hμ i) (hd_ge i)
  let T := deflatedSystemMat G lam μ
  let MT := diagPrecondSim d T
  have hchar : MT.charpoly = Polynomial.X * B₂.charpoly :=
    charpoly_diagPrecondSim_deflated_eq G lam μ d hd_pos X Xinv hX_inv hXinv_mul hX_col0 hXinv_row0
  have hchar0 : MT.charpoly = (Polynomial.X - Polynomial.C 0) * B₂.charpoly := by
    simpa using hchar
  have hsp := splits_and_spectrum_of_isHermitian_charpoly_factor hMT hchar0
  have hctrl : ∀ β ∈ spectrum ℝ B₂,
      0 < β ∧
        algebraicConnectivity
            (diagPrecondSim_isHermitian d (isHermitian_nonlocalSystemMatrix G lam μ)) -
          lam / (lam + μ * vecMin G.etaVec) ≤ β ∧
        β ≤ spectralRadiusHerm
            (diagPrecondSim_isHermitian d (isHermitian_nonlocalSystemMatrix G lam μ)) ∧
        β ≤ min 2 (((m + 1 : ℝ) / (m : ℝ)) *
          (spectralRadiusHerm (isHermitian_laplacianMatrix G) /
            algebraicConnectivity (isHermitian_laplacianMatrix G))) := fun β hβ ↦
    densePrecond_spectral_control G hlam hμ d hd_ge X Xinv hX_inv hXinv_mul hX_col0 hXinv_row0
      ((hasEigenvalue_toLin'_iff_mem_spectrum B₂ β).mpr hβ)
  have h0_not_mem : (0 : ℝ) ∉ spectrum ℝ B₂ := fun h0 ↦ (hctrl 0 h0).1.false
  have hrm0 : Polynomial.rootMultiplicity 0 MT.charpoly = 1 := by
    have hprod_ne : (Polynomial.X - Polynomial.C 0) * B₂.charpoly ≠ 0 :=
      hchar0 ▸ MT.charpoly_monic.ne_zero
    have hnot_root : ¬ B₂.charpoly.IsRoot 0 := by
      rwa [Matrix.mem_spectrum_iff_isRoot_charpoly] at h0_not_mem
    rw [hchar0, Polynomial.rootMultiplicity_mul hprod_ne, Polynomial.rootMultiplicity_X_sub_C_self,
      Polynomial.rootMultiplicity_eq_zero hnot_root, add_zero]
  have hMT_psd : MT.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hMT, fun u ↦ ?_⟩
    rw [star_trivial, diagPrecondSim_quad]
    simpa using (deflatedSystemMat_posSemidef G hlam hμ).dotProduct_mulVec_nonneg _
  have hmin0 : minEig hMT = 0 := by
    have hge0 : 0 ≤ minEig hMT := by
      rw [minEig_def]
      exact hMT_psd.eigenvalues₀_nonneg _
    have h0_mem : (0 : ℝ) ∈ spectrum ℝ MT := by
      rw [hsp.2.2]
      exact Set.mem_insert 0 _
    rw [hMT.spectrum_real_eq_range_eigenvalues] at h0_mem
    obtain ⟨j, hj⟩ := h0_mem
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (m + 1))))
    have hj0 : hMT.eigenvalues₀ (e.symm j) = 0 := by
      have h1 := hMT.eigenvalues_apply_equivOfCardEq (e.symm j)
      rw [Equiv.apply_symm_apply] at h1
      linarith
    have hle0 : minEig hMT ≤ 0 := hj0 ▸ minEig_le_eigenvalues₀ hMT (e.symm j)
    exact le_antisymm hle0 hge0
  have halg_pos : 0 < algebraicConnectivity hMT := by
    have hnn : 0 ≤ algebraicConnectivity hMT :=
      hmin0 ▸ minEig_le_algebraicConnectivity hMT
    refine lt_of_le_of_ne hnn fun h0_eq ↦ ?_
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (m + 1))))
    let idxLast : Fin (Fintype.card (Fin (m + 1))) :=
      finCongr (Fintype.card_fin (m + 1)).symm (Fin.last m)
    let idxAlg : Fin (Fintype.card (Fin (m + 1))) :=
      finCongr (Fintype.card_fin (m + 1)).symm ⟨m - 1, by have := NeZero.pos m; omega⟩
    have hj_ne : e idxAlg ≠ e idxLast := by
      intro h
      have := congrArg Fin.val (e.injective h)
      simp only [idxAlg, idxLast, finCongr_apply, Fin.val_cast, Fin.val_last] at this
      have := NeZero.pos m
      omega
    have hcard1 : (Finset.univ.filter (fun j ↦ hMT.eigenvalues j = 0)).card = 1 := by
      have hcnt := hrm0
      rw [← Polynomial.count_roots, hMT.roots_charpoly_eq_eigenvalues] at hcnt
      simpa only [RCLike.ofReal_real_eq_id, Function.id_comp, Multiset.count_map,
        ← Finset.filter_val, Finset.card_val, eq_comm] using hcnt
    have hmem_last : e idxLast ∈ Finset.univ.filter (fun j ↦ hMT.eigenvalues j = 0) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hMT.eigenvalues_apply_equivOfCardEq]
      dsimp only [idxLast]
      rwa [← minEig_def]
    have hmem_alg : e idxAlg ∈ Finset.univ.filter (fun j ↦ hMT.eigenvalues j = 0) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hMT.eigenvalues_apply_equivOfCardEq, ← algebraicConnectivity_def]
      exact h0_eq.symm
    have hcard2 : 1 < (Finset.univ.filter (fun j ↦ hMT.eigenvalues j = 0)).card :=
      Finset.one_lt_card.mpr ⟨e idxAlg, hmem_alg, e idxLast, hmem_last, hj_ne⟩
    omega
  have hleast := isLeast_eigenvalue_of_isHermitian_charpoly_zero_factor hMT hmin0 halg_pos hchar
  have hset_eq :
      {μEig : ℝ | Module.End.HasEigenvalue (Matrix.toLin' B₂) μEig} = spectrum ℝ B₂ := by
    ext μEig
    exact hasEigenvalue_toLin'_iff_mem_spectrum B₂ μEig
  refine ⟨hleast.1, hleast.2.1, halg_pos, hset_eq ▸ hleast.2.2.2, fun β hβ ↦ ?_⟩
  have hb := hctrl β hβ
  exact ⟨hb.2.1, le_min hb.2.2.1 hb.2.2.2⟩

/-- Characteristic-polynomial and spectrum invariance between the dense projected preconditioners
constructed under `X = onesUnitaryMatrixU m` and `X = onesBasisMatrixQ m`. -/
theorem densePrecond_charpoly_U_eq_Q (G : GraphLaplacianKernel m)
    (lam μ : ℝ) (d : Fin (m + 1) → ℝ) (hd_pos : ∀ i, 0 < d i) :
    let B₂U := projSubblock₂ ((onesUnitaryMatrixU m)ᵀ * (Matrix.diagonal d)⁻¹ *
      onesUnitaryMatrixU m *
      ((onesUnitaryMatrixU m)ᵀ * nonlocalSystemMatrix lam μ G.mat * onesUnitaryMatrixU m))
    let B₂Q := projSubblock₂ (onesBasisMatrixQInv m * (Matrix.diagonal d)⁻¹ *
      onesBasisMatrixQ m *
      (onesBasisMatrixQInv m * nonlocalSystemMatrix lam μ G.mat * onesBasisMatrixQ m))
    B₂U.charpoly = B₂Q.charpoly ∧
      spectrum ℝ B₂U = spectrum ℝ B₂Q ∧
      spectrum ℂ (B₂U.map (algebraMap ℝ ℂ)) = spectrum ℂ (B₂Q.map (algebraMap ℝ ℂ)) := by
  intro B₂U B₂Q
  obtain ⟨hU1, hU2, hU3, hU4⟩ := onesUnitaryMatrixU_basis_hyps m
  obtain ⟨hQ1, hQ2, hQ3, hQ4⟩ := onesBasisMatrixQ_basis_hyps m
  have hcharU := charpoly_diagPrecondSim_deflated_eq G lam μ d hd_pos _ _ hU1 hU2 hU3 hU4
  have hcharQ := charpoly_diagPrecondSim_deflated_eq G lam μ d hd_pos _ _ hQ1 hQ2 hQ3 hQ4
  have hchar : B₂U.charpoly = B₂Q.charpoly :=
    mul_left_cancel₀ Polynomial.X_ne_zero (hcharU.symm.trans hcharQ)
  refine ⟨hchar, ?_, ?_⟩
  · ext r; simp only [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, hchar]
  · ext z
    simp only [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, Matrix.charpoly_map,
      hchar]

/-- Real splitting, strictly positive least eigenvalue, and spectrum interval bounds for the dense
projected preconditioner $\pi_2(D_Q^{-1}\widetilde{A}_Q)$ under `X = onesBasisMatrixQ m`. -/
theorem densePrecond_spectrum_splits_and_isLeast_Q [NeZero m] (G : GraphLaplacianKernel m)
    {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 ≤ μ)
    (d : Fin (m + 1) → ℝ)
    (hd_ge : ∀ i, jacobiPrecondDiag G lam μ i ≤ d i) :
    let B₂Q := projSubblock₂ (onesBasisMatrixQInv m * (Matrix.diagonal d)⁻¹ *
      onesBasisMatrixQ m *
      (onesBasisMatrixQInv m * nonlocalSystemMatrix lam μ G.mat * onesBasisMatrixQ m))
    let hMT := diagPrecondSim_isHermitian d (deflatedSystemMat_isHermitian G lam μ)
    let hMA := diagPrecondSim_isHermitian d (isHermitian_nonlocalSystemMatrix G lam μ)
    let hL := isHermitian_laplacianMatrix G
    B₂Q.charpoly.Splits ∧
      spectrum ℂ (B₂Q.map (algebraMap ℝ ℂ)) = algebraMap ℝ ℂ '' spectrum ℝ B₂Q ∧
      0 < algebraicConnectivity hMT ∧ IsLeast (spectrum ℝ B₂Q) (algebraicConnectivity hMT) ∧
      spectrum ℝ B₂Q ⊆ Set.Icc
        (algebraicConnectivity hMA - lam / (lam + μ * vecMin G.etaVec))
        (min (spectralRadiusHerm hMA) (min 2 (((m + 1 : ℝ) / (m : ℝ)) *
          (spectralRadiusHerm hL / algebraicConnectivity hL)))) := by
  obtain ⟨h1, h2, h3, h4⟩ := onesBasisMatrixQ_basis_hyps m
  exact densePrecond_spectrum_splits_and_isLeast G hlam hμ d hd_ge
    (onesBasisMatrixQ m) (onesBasisMatrixQInv m) h1 h2 h3 h4

/-- Real splitting, strictly positive least eigenvalue, and spectrum interval bounds for the dense
projected preconditioner $\pi_2(D_U^{-1}\widetilde{A}_U)$ under `X = onesUnitaryMatrixU m`. -/
theorem densePrecond_spectrum_splits_and_isLeast_U [NeZero m] (G : GraphLaplacianKernel m)
    {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 ≤ μ)
    (d : Fin (m + 1) → ℝ)
    (hd_ge : ∀ i, jacobiPrecondDiag G lam μ i ≤ d i) :
    let B₂U := projSubblock₂ ((onesUnitaryMatrixU m)ᵀ * (Matrix.diagonal d)⁻¹ *
      onesUnitaryMatrixU m *
      ((onesUnitaryMatrixU m)ᵀ * nonlocalSystemMatrix lam μ G.mat * onesUnitaryMatrixU m))
    let hMT := diagPrecondSim_isHermitian d (deflatedSystemMat_isHermitian G lam μ)
    let hMA := diagPrecondSim_isHermitian d (isHermitian_nonlocalSystemMatrix G lam μ)
    let hL := isHermitian_laplacianMatrix G
    B₂U.charpoly.Splits ∧
      spectrum ℂ (B₂U.map (algebraMap ℝ ℂ)) = algebraMap ℝ ℂ '' spectrum ℝ B₂U ∧
      0 < algebraicConnectivity hMT ∧ IsLeast (spectrum ℝ B₂U) (algebraicConnectivity hMT) ∧
      spectrum ℝ B₂U ⊆ Set.Icc
        (algebraicConnectivity hMA - lam / (lam + μ * vecMin G.etaVec))
        (min (spectralRadiusHerm hMA) (min 2 (((m + 1 : ℝ) / (m : ℝ)) *
          (spectralRadiusHerm hL / algebraicConnectivity hL)))) := by
  obtain ⟨h1, h2, h3, h4⟩ := onesUnitaryMatrixU_basis_hyps m
  exact densePrecond_spectrum_splits_and_isLeast G hlam hμ d hd_ge
    (onesUnitaryMatrixU m) (onesUnitaryMatrixU m)ᵀ h1 h2 h3 h4

end DensePreconditioners

end Papers.arxiv_2407_06834

end
