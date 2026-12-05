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

public import Papers.arxiv_2407_06834.AlgebraicConnectivity

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Leveraged Deflation Operators and Spectrum Compression

Formalization of the leveraged operator analysis in Section 4.2 (`\label{eq:LeverageBack}`,
`ex_article.tex:1286–1314`) of Miniguano-Trujillo, Pearson, and Goddard (`arXiv:2407.06834v2`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2407_06834.isHermitian_scaledLaplacian`
* `Papers.arxiv_2407_06834.isHermitian_leverageOp_mul_U_conj`
* `Papers.arxiv_2407_06834.spectrum_leverageOp_mul_conj`
* `Papers.arxiv_2407_06834.spectrum_leverageBack_subset_Icc`
* `Papers.arxiv_2407_06834.leverageBack_posDef`
* `Papers.arxiv_2407_06834.leverageBack_not_diagDom_witness`

## Formalization Notes

See `README.md#formalization-notes` (§4) regarding `ex_article.tex:1313`: the leveraged
operator `(1/n)(λ ℓ₁ - λ) 1_{n,n} + A` is positive definite (`leverageBack_posDef`) with spectrum
compressed into `[a(A), ρ(A)]` (`spectrum_leverageBack_subset_Icc`), though it need not remain
strictly diagonally dominant (`leverageBack_not_diagDom_witness`).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2407_06834

section LeverageSpectrum

/-- Symmetry (`IsHermitian`) of the scaled graph Laplacian `B = μ L`. -/
theorem isHermitian_scaledLaplacian {m : ℕ} (G : GraphLaplacianKernel m) (μ : ℝ) :
    (scaledLaplacian μ G.mat).IsHermitian := by
  rw [scaledLaplacian_def]
  exact (isHermitian_laplacianMatrix G).smul (isSelfAdjoint_iff.mpr rfl)

private lemma unitary_conj_nonlocalSystem_eq_blockDiag {m : ℕ} (G : GraphLaplacianKernel m)
    (lam μ : ℝ) :
    (onesUnitaryMatrixU m)ᵀ * nonlocalSystemMatrix lam μ G.mat * onesUnitaryMatrixU m =
      blockDiagScalar lam
        (lowerRightBlock
          ((onesUnitaryMatrixU m)ᵀ * nonlocalSystemMatrix lam μ G.mat * onesUnitaryMatrixU m)) := by
  have hU_mem := onesUnitaryMatrixU_mem_unitaryGroup m
  obtain ⟨hU_unit, hU_inv⟩ := inv_eq_conjTranspose_of_mem_unitaryGroup hU_mem
  have hU_inv' : (onesUnitaryMatrixU m)⁻¹ = (onesUnitaryMatrixU m)ᵀ := by
    rw [hU_inv, Matrix.conjTranspose_eq_transpose_of_trivial]
  let v₀ : Fin (m + 1) → ℝ := (Real.sqrt (m + 1 : ℝ))⁻¹ • onesVec m
  have hu₀ : ∀ i, onesUnitaryMatrixU m i 0 = v₀ i := fun i ↦ by
    rw [onesUnitaryMatrixU_eq_explicit, Matrix.mul_diagonal]
    simp [v₀, Fin.cases_zero, onesVec_apply, mul_comm]
  have horth : ∀ j : Fin m, star v₀ ⬝ᵥ (fun i ↦ onesUnitaryMatrixU m i j.succ) = 0 :=
    unitary_col_zero_orth_succ hU_mem hu₀
  have hAv₀ : nonlocalSystemMatrix lam μ G.mat *ᵥ v₀ = lam • v₀ := by
    dsimp only [v₀]
    rw [Matrix.mulVec_smul, nonlocalSystemMatrix_mulVec_ones, smul_comm]
  have hsim := similarityTransform_eq_blockDiagScalar_of_isHermitian
    (isHermitian_nonlocalSystemMatrix G lam μ) hu₀ horth hU_unit hAv₀
  simpa [similarityTransform_def, hU_inv'] using hsim

/-- Premultiplying `A_U = Uᵀ A U` by the leverage operator `P_{ℓ(λ)} = diag(ℓ₁, ℓ₂ 1_{n-1})`
produces a symmetric (`IsHermitian`) matrix. -/
theorem isHermitian_leverageOp_mul_U_conj {m : ℕ} (G : GraphLaplacianKernel m)
    (lam μ l₁ l₂ : ℝ) :
    (leverageOp m l₁ l₂ *
      ((onesUnitaryMatrixU m)ᵀ * nonlocalSystemMatrix lam μ G.mat *
        onesUnitaryMatrixU m)).IsHermitian := by
  let A_U := (onesUnitaryMatrixU m)ᵀ * nonlocalSystemMatrix lam μ G.mat * onesUnitaryMatrixU m
  have hU_mem := onesUnitaryMatrixU_mem_unitaryGroup m
  obtain ⟨_, hU_inv⟩ := inv_eq_conjTranspose_of_mem_unitaryGroup hU_mem
  have hU_inv' : (onesUnitaryMatrixU m)⁻¹ = (onesUnitaryMatrixU m)ᵀ := by
    rw [hU_inv, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hA_U_sim : A_U = similarityTransform (onesUnitaryMatrixU m)
      (nonlocalSystemMatrix lam μ G.mat) := by
    simp [A_U, similarityTransform_def, hU_inv']
  have hB₂_herm : (lowerRightBlock A_U).IsHermitian := by
    rw [hA_U_sim]
    exact isHermitian_lowerRightBlock_similarityTransform_unitary hU_mem
      (isHermitian_nonlocalSystemMatrix G lam μ)
  have hprod :
      leverageOp m l₁ l₂ * A_U = blockDiagScalar (l₁ * lam) (l₂ • lowerRightBlock A_U) := by
    change leverageOp m l₁ l₂ *
        ((onesUnitaryMatrixU m)ᵀ * nonlocalSystemMatrix lam μ G.mat * onesUnitaryMatrixU m) = _
    nth_rw 1 [unitary_conj_nonlocalSystem_eq_blockDiag G lam μ]
    ext i j
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
      simp [leverageOp_def, Matrix.diagonal_mul, A_U]
  rw [hprod, isHermitian_blockDiagScalar_iff]
  refine ⟨by simp, ?_⟩
  ext i j
  simpa [Matrix.conjTranspose_apply] using congrArg (l₂ * ·) (congr_fun (congr_fun hB₂_herm.eq i) j)

private lemma spectrum_smul_matrix_of_nonempty {m : ℕ} [NeZero m]
    {M : Matrix (Fin m) (Fin m) ℝ} (hS : (spectrum ℝ M).Nonempty) (c : ℝ) :
    spectrum ℝ (c • M) = (c * ·) '' spectrum ℝ M := by
  by_cases hc : c = 0
  · subst hc
    rw [zero_smul]
    obtain ⟨x₀, hx₀⟩ := hS
    ext r
    have hL : r ∈ spectrum ℝ (0 : Matrix (Fin m) (Fin m) ℝ) ↔ r = 0 := by
      rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_zero, Polynomial.IsRoot.def,
        Fintype.card_fin, Polynomial.eval_pow, Polynomial.eval_X, pow_eq_zero_iff (NeZero.ne m)]
    rw [hL, Set.mem_image]
    exact ⟨fun hr ↦ ⟨x₀, hx₀, by simp [hr]⟩, fun ⟨x, _, hx⟩ ↦ by simpa using hx.symm⟩
  · ext r
    simp only [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Set.mem_image]
    constructor
    · intro hr
      refine ⟨c⁻¹ * r, ?_, by field_simp⟩
      intro hu
      apply hr
      have heq : r • (1 : Matrix (Fin m) (Fin m) ℝ) - c • M = c • ((c⁻¹ * r) • 1 - M) := by
        ext i j; simp [Matrix.sub_apply, Matrix.smul_apply]; field_simp
      rw [heq, Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, Fintype.card_fin]
      exact ((isUnit_iff_ne_zero.mpr hc).pow m).mul ((Matrix.isUnit_iff_isUnit_det _).mp hu)
    · rintro ⟨s, hs, rfl⟩
      intro hu
      apply hs
      have heq : (c * s) • (1 : Matrix (Fin m) (Fin m) ℝ) - c • M = c • (s • 1 - M) := by
        ext i j; simp [Matrix.sub_apply, Matrix.smul_apply]; ring
      rw [heq] at hu
      have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hu
      rw [Matrix.det_smul, Fintype.card_fin] at hdet
      exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_of_mul_isUnit_right hdet)

/-- Spectrum formula for the leveraged deflated operators:
`Σ(P_{ℓ(λ)} A_U) = Σ(P_{ℓ(λ)} A_Q) = ℓ₂ ((Σ(B) + λ) \ {λ}) ∪ {ℓ₁ λ}` for `0 < μ`. -/
theorem spectrum_leverageOp_mul_conj {m : ℕ} [NeZero m] (G : GraphLaplacianKernel m)
    {lam μ : ℝ} (hμ : 0 < μ) (l₁ l₂ : ℝ) :
    let A_U := (onesUnitaryMatrixU m)ᵀ * nonlocalSystemMatrix lam μ G.mat * onesUnitaryMatrixU m
    let A_Q := onesBasisMatrixQInv m * nonlocalSystemMatrix lam μ G.mat * onesBasisMatrixQ m
    spectrum ℝ (leverageOp m l₁ l₂ * A_U) = spectrum ℝ (leverageOp m l₁ l₂ * A_Q) ∧
      spectrum ℝ (leverageOp m l₁ l₂ * A_Q) =
        ((l₂ * ·) '' (((· + lam) '' spectrum ℝ (scaledLaplacian μ G.mat)) \ {lam})) ∪
          {l₁ * lam} := by
  intro A_U A_Q
  let A := nonlocalSystemMatrix lam μ G.mat
  have hA := isHermitian_nonlocalSystemMatrix G lam μ
  have hminA : minEig hA = lam := by
    rw [minEig_def, eigenvalues₀_nonlocalSystemMatrix G hμ.le, ← minEig_def,
      laplacianMatrix_minEig_eq_zero G, mul_zero, add_zero]
  have halg_gt : minEig hA < algebraicConnectivity hA := by
    rw [hminA, algebraicConnectivity_nonlocalSystem_eq G hμ.le]
    linarith [mul_pos hμ (algebraicConnectivity_laplacian_pos G)]
  have hrmA : Polynomial.rootMultiplicity lam A.charpoly = 1 :=
    hminA ▸ rootMultiplicity_minEig_eq_one_of_lt_algebraicConnectivity hA halg_gt
  have hU_mem := onesUnitaryMatrixU_mem_unitaryGroup m
  obtain ⟨hU_unit, hU_inv⟩ := inv_eq_conjTranspose_of_mem_unitaryGroup hU_mem
  have hU_inv' : (onesUnitaryMatrixU m)⁻¹ = (onesUnitaryMatrixU m)ᵀ := by
    rw [hU_inv, Matrix.conjTranspose_eq_transpose_of_trivial]
  let vU : Fin (m + 1) → ℝ := (Real.sqrt (m + 1 : ℝ))⁻¹ • onesVec m
  have hu₀ : ∀ i, onesUnitaryMatrixU m i 0 = vU i := fun i ↦ by
    rw [onesUnitaryMatrixU_eq_explicit, Matrix.mul_diagonal]
    simp [vU, Fin.cases_zero, onesVec_apply, mul_comm]
  have hAvU : A *ᵥ vU = lam • vU := by
    dsimp only [vU, A]
    rw [Matrix.mulVec_smul, nonlocalSystemMatrix_mulVec_ones, smul_comm]
  have hspec_B₂U : spectrum ℝ (lowerRightBlock A_U) = spectrum ℝ A \ {lam} := by
    have hsimU : A_U = similarityTransform (onesUnitaryMatrixU m) A := by
      simp [A_U, A, similarityTransform_def, hU_inv']
    rw [hsimU]
    exact spectrum_real_deflated_eq_diff_of_rootMultiplicity_eq_one hu₀ hU_unit hAvU hrmA
  have hQ_unit : IsUnit (onesBasisMatrixQ m) :=
    IsUnit.of_mul_eq_one (onesBasisMatrixQInv m) (onesBasisMatrixQ_mul_inv m)
  have hQ_inv : (onesBasisMatrixQ m)⁻¹ = onesBasisMatrixQInv m :=
    Matrix.inv_eq_left_inv (onesBasisMatrixQInv_mul m)
  have hq₀ : ∀ i, onesBasisMatrixQ m i 0 = onesVec m i := fun i ↦ by
    simp [onesBasisMatrixQ_def]
  have hspec_B₂Q : spectrum ℝ (lowerRightBlock A_Q) = spectrum ℝ A \ {lam} := by
    have hsimQ : A_Q = similarityTransform (onesBasisMatrixQ m) A := by
      simp [A_Q, A, similarityTransform_def, hQ_inv]
    rw [hsimQ]
    exact spectrum_real_deflated_eq_diff_of_rootMultiplicity_eq_one hq₀ hQ_unit
      (nonlocalSystemMatrix_mulVec_ones G lam μ) hrmA
  have hspec_A : spectrum ℝ A = (· + lam) '' spectrum ℝ (scaledLaplacian μ G.mat) := by
    ext r
    simp only [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Set.mem_image]
    constructor
    · intro hr
      refine ⟨r - lam, ?_, sub_add_cancel r lam⟩
      intro hu
      apply hr
      have heq : r • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) - A =
          (r - lam) • 1 - scaledLaplacian μ G.mat := by
        ext i j; simp [A, nonlocalSystemMatrix_def, Matrix.sub_apply, Matrix.add_apply, sub_smul]
        ring
      rwa [heq]
    · rintro ⟨s, hs, rfl⟩
      intro hu
      apply hs
      have heq : (s + lam) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) - A =
          s • 1 - scaledLaplacian μ G.mat := by
        ext i j; simp [A, nonlocalSystemMatrix_def, Matrix.sub_apply, Matrix.add_apply, add_smul]
        ring
      rwa [heq] at hu
  have hPU : leverageOp m l₁ l₂ * A_U = blockDiagScalar (l₁ * lam) (l₂ • lowerRightBlock A_U) := by
    change leverageOp m l₁ l₂ *
        ((onesUnitaryMatrixU m)ᵀ * nonlocalSystemMatrix lam μ G.mat * onesUnitaryMatrixU m) = _
    nth_rw 1 [unitary_conj_nonlocalSystem_eq_blockDiag G lam μ]
    ext i j
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
      simp [leverageOp_def, Matrix.diagonal_mul, A_U]
  have hPQ : leverageOp m l₁ l₂ * A_Q = blockDiagScalar (l₁ * lam) (l₂ • lowerRightBlock A_Q) := by
    have hAQ_blk : A_Q = blockDiagScalar lam (lowerRightBlock A_Q) := by
      have h1 := onesBasisMatrixQInv_mul_nonlocalSystem_mul_Q G lam μ
      change A_Q = _ at h1
      rw [h1]
      simp
    nth_rw 1 [hAQ_blk]
    ext i j
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
      simp [leverageOp_def, Matrix.diagonal_mul]
  have hblk_spec : ∀ (c : ℝ) (M : Matrix (Fin m) (Fin m) ℝ),
      spectrum ℝ (blockDiagScalar c M) = spectrum ℝ M ∪ {c} := fun c M ↦ by
    ext r
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, charpoly_blockDiagScalar, Polynomial.IsRoot.def,
      Polynomial.eval_mul, mul_eq_zero, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      sub_eq_zero, Set.mem_union, Set.mem_singleton_iff, Matrix.mem_spectrum_iff_isRoot_charpoly,
      Polynomial.IsRoot.def, or_comm]
  have hne_diff : (spectrum ℝ A \ {lam}).Nonempty := by
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (m + 1))))
    let idxAlg : Fin (Fintype.card (Fin (m + 1))) :=
      finCongr (Fintype.card_fin (m + 1)).symm ⟨m - 1, by have := NeZero.pos m; omega⟩
    refine ⟨algebraicConnectivity hA, ⟨?_, (hminA ▸ halg_gt).ne'⟩⟩
    rw [hA.spectrum_real_eq_range_eigenvalues]
    refine ⟨e idxAlg, ?_⟩
    rw [hA.eigenvalues_apply_equivOfCardEq, algebraicConnectivity_def]
  have hneU : (spectrum ℝ (lowerRightBlock A_U)).Nonempty := hspec_B₂U ▸ hne_diff
  have hneQ : (spectrum ℝ (lowerRightBlock A_Q)).Nonempty := hspec_B₂Q ▸ hne_diff
  have hUQ_eq : spectrum ℝ (leverageOp m l₁ l₂ * A_U) = spectrum ℝ (leverageOp m l₁ l₂ * A_Q) := by
    rw [hPU, hPQ, hblk_spec, hblk_spec, spectrum_smul_matrix_of_nonempty hneU,
      spectrum_smul_matrix_of_nonempty hneQ, hspec_B₂U, hspec_B₂Q]
  refine ⟨hUQ_eq, ?_⟩
  rw [hPQ, hblk_spec, spectrum_smul_matrix_of_nonempty hneQ, hspec_B₂Q, hspec_A]

/-- For `ℓ₁ = λ⁻¹ (δ ρ(B) + (1 - δ) a(B) + λ)` (`δ ∈ [0, 1]`) and `ℓ₂ = 1`, the spectrum of the
leveraged operator `(1/n)(λ ℓ₁ - λ) 1_{n,n} + A` is contained in `[a(A), ρ(A)]`. -/
theorem spectrum_leverageBack_subset_Icc {m : ℕ} [NeZero m] (G : GraphLaplacianKernel m)
    {lam μ δ : ℝ} (hlam : 0 < lam) (hμ : 0 < μ) (hδ : δ ∈ Set.Icc 0 1) :
    let l₁ := lam⁻¹ * (δ * spectralRadiusHerm (isHermitian_scaledLaplacian G μ) +
      (1 - δ) * algebraicConnectivity (isHermitian_scaledLaplacian G μ) + lam)
    spectrum ℝ ((((lam * l₁ - lam) / (m + 1 : ℝ)) • onesMatrix m) +
        nonlocalSystemMatrix lam μ G.mat) ⊆
      Set.Icc (algebraicConnectivity (isHermitian_nonlocalSystemMatrix G lam μ))
        (spectralRadiusHerm (isHermitian_nonlocalSystemMatrix G lam μ)) := by
  intro l₁
  rw [← leverage_conj_eq G lam μ l₁]
  let A := nonlocalSystemMatrix lam μ G.mat
  let A_Q := onesBasisMatrixQInv m * A * onesBasisMatrixQ m
  have hQInv_unit : IsUnit (onesBasisMatrixQInv m) :=
    IsUnit.of_mul_eq_one (onesBasisMatrixQ m) (onesBasisMatrixQInv_mul m)
  have hQInv_inv : (onesBasisMatrixQInv m)⁻¹ = onesBasisMatrixQ m :=
    Matrix.inv_eq_left_inv (onesBasisMatrixQ_mul_inv m)
  have hsim : onesBasisMatrixQ m * (leverageOp m l₁ 1 * A_Q) * onesBasisMatrixQInv m =
      similarityTransform (onesBasisMatrixQInv m) (leverageOp m l₁ 1 * A_Q) := by
    simp [similarityTransform_def, hQInv_inv]
  rw [hsim, spectrum_similarityTransform hQInv_unit,
    (spectrum_leverageOp_mul_conj G hμ l₁ 1).2]
  have hA := isHermitian_nonlocalSystemMatrix G lam μ
  have hB := isHermitian_scaledLaplacian G μ
  have hL := isHermitian_laplacianMatrix G
  have hA_psd : A.PosSemidef := (nonlocalSystemMatrix_posDef G hlam hμ.le).posSemidef
  have hB_psd : (scaledLaplacian μ G.mat).PosSemidef := by
    rw [scaledLaplacian_def]
    exact (laplacianMatrix_posSemidef G).smul hμ.le
  have hρA : spectralRadiusHerm hA = lam + μ * maxEig hL := by
    rw [spectralRadiusHerm_eq_maxEig_of_posSemidef hA_psd, maxEig_def,
      eigenvalues₀_nonlocalSystemMatrix G hμ.le, ← maxEig_def]
  have hρB : spectralRadiusHerm hB = μ * maxEig hL := by
    have h0 := eigenvalues₀_nonlocalSystemMatrix G (lam := 0) hμ.le 0
    have hB_eq : scaledLaplacian μ G.mat = nonlocalSystemMatrix 0 μ G.mat := by
      ext i j; simp [nonlocalSystemMatrix_def]
    have hcongr : ∀ (hB' : (scaledLaplacian μ G.mat).IsHermitian),
        hB'.eigenvalues₀ 0 = (isHermitian_nonlocalSystemMatrix G 0 μ).eigenvalues₀ 0 := by
      rw [hB_eq]; intro _; rfl
    rw [spectralRadiusHerm_eq_maxEig_of_posSemidef hB_psd, maxEig_def, hcongr hB, h0, zero_add,
      ← maxEig_def]
  have haB : algebraicConnectivity hB = μ * algebraicConnectivity hL := by
    have h0 := algebraicConnectivity_nonlocalSystem_eq G (lam := 0) hμ.le
    have hB_eq : scaledLaplacian μ G.mat = nonlocalSystemMatrix 0 μ G.mat := by
      ext i j; simp [nonlocalSystemMatrix_def]
    have hcongr : ∀ (hB' : (scaledLaplacian μ G.mat).IsHermitian),
        algebraicConnectivity hB' =
          algebraicConnectivity (isHermitian_nonlocalSystemMatrix G 0 μ) := by
      rw [hB_eq]; intro _; rfl
    rw [hcongr hB, h0, zero_add]
  have haA : algebraicConnectivity hA = lam + μ * algebraicConnectivity hL :=
    algebraicConnectivity_nonlocalSystem_eq G hμ.le
  have ha_le_ρ : algebraicConnectivity hA ≤ spectralRadiusHerm hA := by
    rw [haA, hρA]
    have hle : algebraicConnectivity hL ≤ maxEig hL := by
      rw [algebraicConnectivity_def, maxEig_def]
      exact hL.eigenvalues₀_antitone (Nat.zero_le _)
    linarith [mul_le_mul_of_nonneg_left hle hμ.le]
  rintro r (hr | hr)
  · simp only [Set.mem_image, one_mul, exists_eq_right, Set.mem_sdiff,
      Set.mem_singleton_iff] at hr
    obtain ⟨⟨s, hsB, rfl⟩, hne_lam⟩ := hr
    have hrA : s + lam ∈ spectrum ℝ A := by
      simp only [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hsB ⊢
      intro hu; apply hsB
      have heq : (s + lam) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) - A =
          s • 1 - scaledLaplacian μ G.mat := by
        ext i j; simp [A, nonlocalSystemMatrix_def, Matrix.sub_apply, Matrix.add_apply, add_smul]
        ring
      rwa [heq] at hu
    rw [hA.spectrum_real_eq_range_eigenvalues] at hrA
    obtain ⟨j, hj⟩ := hrA
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (m + 1))))
    let idxLast : Fin (Fintype.card (Fin (m + 1))) :=
      finCongr (Fintype.card_fin (m + 1)).symm (Fin.last m)
    let idxAlg : Fin (Fintype.card (Fin (m + 1))) :=
      finCongr (Fintype.card_fin (m + 1)).symm ⟨m - 1, by have := NeZero.pos m; omega⟩
    have hj0 : hA.eigenvalues₀ (e.symm j) = s + lam := by
      have h1 := hA.eigenvalues_apply_equivOfCardEq (e.symm j)
      rw [Equiv.apply_symm_apply] at h1
      linarith
    have hidx_ne : e.symm j ≠ idxLast := by
      intro h
      apply hne_lam
      have h1 : hA.eigenvalues₀ idxLast = lam := by
        dsimp only [idxLast]
        rw [eigenvalues₀_nonlocalSystemMatrix G hμ.le, ← minEig_def,
          laplacianMatrix_minEig_eq_zero G, mul_zero, add_zero]
      rw [h, h1] at hj0
      exact hj0.symm
    have hk_le : (e.symm j : ℕ) ≤ idxAlg := by
      have hlt := (e.symm j).isLt
      have hne : (e.symm j : ℕ) ≠ m := fun h ↦ hidx_ne (Fin.ext (by
        simpa [idxLast] using h))
      exact Nat.le_pred_of_lt (lt_of_le_of_ne (Nat.lt_succ_iff.mp
        (by simpa [Fintype.card_fin] using hlt)) hne)
    refine ⟨?_, ?_⟩
    · rw [← hj0, algebraicConnectivity_def]
      exact hA.eigenvalues₀_antitone hk_le
    · rw [← hj0, spectralRadiusHerm_eq_maxEig_of_posSemidef hA_psd, maxEig_def]
      exact hA.eigenvalues₀_antitone (Nat.zero_le _)
  · rw [Set.mem_singleton_iff] at hr
    subst hr
    have hl₁_lam : l₁ * lam = δ * spectralRadiusHerm hA + (1 - δ) * algebraicConnectivity hA := by
      dsimp only [l₁]
      rw [hρB, haB, hρA, haA]
      field_simp [hlam.ne']
      ring
    rw [hl₁_lam]
    refine ⟨?_, ?_⟩
    · nlinarith [hδ.1, hδ.2, ha_le_ρ]
    · nlinarith [hδ.1, hδ.2, ha_le_ρ]

/-- Positive definiteness of the leveraged operator `(1/n)(λ ℓ₁ - λ) 1_{n,n} + A`. -/
theorem leverageBack_posDef {m : ℕ} [NeZero m] (G : GraphLaplacianKernel m)
    {lam μ δ : ℝ} (hlam : 0 < lam) (hμ : 0 < μ) (hδ : δ ∈ Set.Icc 0 1) :
    let l₁ := lam⁻¹ * (δ * spectralRadiusHerm (isHermitian_scaledLaplacian G μ) +
      (1 - δ) * algebraicConnectivity (isHermitian_scaledLaplacian G μ) + lam)
    ((((lam * l₁ - lam) / (m + 1 : ℝ)) • onesMatrix m) +
      nonlocalSystemMatrix lam μ G.mat).PosDef := by
  intro l₁
  let D := (((lam * l₁ - lam) / (m + 1 : ℝ)) • onesMatrix m) + nonlocalSystemMatrix lam μ G.mat
  have hD : D.IsHermitian :=
    (by ext i j; simp [onesMatrix_apply] :
      (((lam * l₁ - lam) / (m + 1 : ℝ)) • onesMatrix m).IsHermitian).add
      (isHermitian_nonlocalSystemMatrix G lam μ)
  rw [hD.posDef_iff_eigenvalues_pos]
  intro i
  have hmem := (spectrum_leverageBack_subset_Icc G hlam hμ hδ
    (hD.eigenvalues_mem_spectrum_real i)).1
  have ha_ge : lam ≤ algebraicConnectivity (isHermitian_nonlocalSystemMatrix G lam μ) :=
    calc lam = minEig (isHermitian_nonlocalSystemMatrix G lam μ) :=
          (minEig_nonlocalSystemMatrix G hμ.le).symm
      _ ≤ algebraicConnectivity (isHermitian_nonlocalSystemMatrix G lam μ) :=
          minEig_le_algebraicConnectivity _
  exact lt_of_lt_of_le hlam (ha_ge.trans hmem)

/-- Concrete `K_{1,4}` (`n = 5`) counterexample to the remark in `ex_article.tex:1313` claiming
that `(1/n)(λ ℓ₁ - λ) 1_{n,n} + A` remains strictly diagonally dominant: for `lam = 1/2`, `μ = 1`,
`δ = 1`, row `1` has `|D 1 1| < ∑ j ≠ 1, |D 1 j|`. -/
theorem leverageBack_not_diagDom_witness :
    ∃ G : GraphLaplacianKernel 4,
      let lam : ℝ := 1 / 2
      let μ : ℝ := 1
      let δ : ℝ := 1
      let l₁ := lam⁻¹ * (δ * spectralRadiusHerm (isHermitian_scaledLaplacian G μ) +
        (1 - δ) * algebraicConnectivity (isHermitian_scaledLaplacian G μ) + lam)
      let D := (((lam * l₁ - lam) / (4 + 1 : ℝ)) • onesMatrix 4) +
        nonlocalSystemMatrix lam μ G.mat
      |D 1 1| < ∑ j ∈ Finset.univ.erase (1 : Fin 5), |D 1 j| := by
  let Γ : Matrix (Fin 5) (Fin 5) ℝ :=
    Matrix.of fun i j ↦ if (i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0) then 1 else 0
  have hSymm : Γ.IsSymm := by
    ext i j
    simp only [Matrix.transpose_apply, Γ, Matrix.of_apply]
    by_cases h1 : i = 0 <;> by_cases h2 : j = 0 <;> simp [h1, h2]
  let G : GraphLaplacianKernel 4 :=
    { mat := Γ
      symm := hSymm
      entry_nonneg := fun i j ↦ by by_cases h : (i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0) <;> simp [Γ, h]
      entry_le_one := fun i j ↦ by by_cases h : (i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0) <;> simp [Γ, h]
      diag_zero := fun i ↦ by simp [Γ]
      row_nonempty := fun i ↦ by
        fin_cases i
        · exact ⟨1, by decide, by simp [Γ]⟩
        · exact ⟨0, by decide, by simp [Γ]⟩
        · exact ⟨0, by decide, by simp [Γ]⟩
        · exact ⟨0, by decide, by simp [Γ]⟩
        · exact ⟨0, by decide, by simp [Γ]⟩
      connected := by
        rw [SimpleGraph.connected_iff]
        have h0 : ∀ i : Fin 5, (supportSimpleGraph Γ hSymm).Reachable i 0 := fun i ↦ by
          by_cases hi : i = 0
          · subst hi; exact SimpleGraph.Reachable.refl 0
          · exact SimpleGraph.Adj.reachable ((supportSimpleGraph_adj Γ hSymm i 0).mpr
              ⟨hi, by simp [Γ, hi]⟩)
        exact ⟨fun i j ↦ (h0 i).trans (h0 j).symm, ⟨0⟩⟩ }
  refine ⟨G, ?_⟩
  dsimp only
  let x : Fin 5 → ℝ := ![4, -1, -1, -1, -1]
  have heta : ∀ i : Fin 5, etaVec G.mat i = if i = 0 then 4 else 1 := fun i ↦ by
    rw [etaVec_apply, Fin.sum_univ_five]
    fin_cases i <;> norm_num [G, Γ]
  have hLx : laplacianMatrix G.mat *ᵥ x = (5 : ℝ) • x := by
    ext i
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_five]
    fin_cases i <;> simp [laplacianMatrix_apply, -etaVec_apply, heta, G, Γ, x] <;> norm_num
  have hx_dot : x ⬝ᵥ x = 20 := by simp [dotProduct, Fin.sum_univ_five, x]; norm_num
  have h5_le : (5 : ℝ) ≤ spectralRadiusHerm (isHermitian_laplacianMatrix G) := by
    rw [spectralRadiusHerm_eq_maxEig_of_posSemidef (laplacianMatrix_posSemidef G)]
    have hq := (minEig_mul_le_dotProduct_mulVec_le_maxEig (isHermitian_laplacianMatrix G) x).2
    rw [hLx, dotProduct_smul, smul_eq_mul, hx_dot] at hq
    linarith
  have hB_eq : spectralRadiusHerm (isHermitian_scaledLaplacian G 1) =
      spectralRadiusHerm (isHermitian_laplacianMatrix G) := by
    have hs : scaledLaplacian 1 G.mat = laplacianMatrix G.mat := by ext i j; simp
    have hcongr : ∀ {M₁ M₂ : Matrix (Fin 5) (Fin 5) ℝ} (_ : M₁ = M₂)
        (h₁ : M₁.IsHermitian) (h₂ : M₂.IsHermitian),
        spectralRadiusHerm h₁ = spectralRadiusHerm h₂ := by
      rintro M₁ _ rfl _ _; rfl
    exact hcongr hs _ _
  set c : ℝ :=
    ((1 / 2 : ℝ) * ((1 / 2 : ℝ)⁻¹ * (1 * spectralRadiusHerm (isHermitian_scaledLaplacian G 1) +
      (1 - 1) * algebraicConnectivity (isHermitian_scaledLaplacian G 1) + 1 / 2)) - 1 / 2) /
      (4 + 1 : ℝ)
  have hc_eq : c = spectralRadiusHerm (isHermitian_laplacianMatrix G) / 5 := by
    dsimp only [c]; rw [hB_eq]; ring
  have hc_ge : 1 ≤ c := by rw [hc_eq]; linarith
  let D : Matrix (Fin 5) (Fin 5) ℝ := c • onesMatrix 4 + nonlocalSystemMatrix (1 / 2) 1 G.mat
  have hD : ∀ j : Fin 5, D 1 j = if j = 1 then c + 3 / 2 else if j = 0 then c - 1 else c :=
    fun j ↦ by
      fin_cases j <;>
        simp [D, onesMatrix_apply, nonlocalSystemMatrix_def, scaledLaplacian_apply,
          laplacianMatrix_apply, -etaVec_apply, heta, G, Γ] <;> ring
  change |D 1 1| < ∑ j ∈ Finset.univ.erase (1 : Fin 5), |D 1 j|
  have hD1 : |D 1 1| = c + 3 / 2 := by
    rw [hD 1]
    simp only [↓reduceIte]
    exact abs_of_nonneg (by linarith)
  have hsum : ∑ j ∈ Finset.univ.erase (1 : Fin 5), |D 1 j| = 4 * c - 1 := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ (1 : Fin 5)), Fin.sum_univ_five]
    have h0 : |D 1 0| = c - 1 := by
      rw [hD 0]
      simp only [show (0 : Fin 5) ≠ 1 by decide, ↓reduceIte]
      exact abs_of_nonneg (by linarith)
    have h2 : |D 1 2| = c := by
      rw [hD 2]
      simp only [show (2 : Fin 5) ≠ 1 by decide, show (2 : Fin 5) ≠ 0 by decide, ↓reduceIte]
      exact abs_of_nonneg (by linarith)
    have h3 : |D 1 3| = c := by
      rw [hD 3]
      simp only [show (3 : Fin 5) ≠ 1 by decide, show (3 : Fin 5) ≠ 0 by decide, ↓reduceIte]
      exact abs_of_nonneg (by linarith)
    have h4 : |D 1 4| = c := by
      rw [hD 4]
      simp only [show (4 : Fin 5) ≠ 1 by decide, show (4 : Fin 5) ≠ 0 by decide, ↓reduceIte]
      exact abs_of_nonneg (by linarith)
    rw [h0, hD1, h2, h3, h4]
    ring
  rw [hD1, hsum]
  linarith

end LeverageSpectrum

end Papers.arxiv_2407_06834

end
