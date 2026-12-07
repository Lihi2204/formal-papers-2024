module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad A. Alhejji, "Refining Ky Fan's
   majorization relation with linear programming", arXiv:2410.18254 (v3),
   https://arxiv.org/abs/2410.18254v3, DOI: https://doi.org/10.1007/s00023-025-01592-w. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_18254.LinearProgram
public import Papers.arxiv_2410_18254.TensorGeometry

/-!
# Bondar Tensor Majorization, Quantum Entropy, and Coherent Information

Block-diagonal majorization, Bondar's tensor majorization lemma, top-eigenvector orthogonal
decomposition, Schur-concavity and tensor additivity of base-2 von Neumann entropy, and coherent
information superadditivity, supporting Mohammad A. Alhejji, "Refining Ky Fan's majorization
relation with linear programming", `arXiv:2410.18254v3` (2025), formalized under standard Lean
axioms.

## Main declarations

- `majorizedBy_block_prod`, `isMatrixMajorizedBy_kronecker_right`,
  `isMatrixMajorizedBy_kronecker_left`: block-diagonal doubly stochastic majorization and Bondar's
  tensor majorization lemma.
- `spectralFlagOfTopEigenvector`, `exists_unitary_alignmentMap_and_pureStateDensity`,
  `remState`, `posSemidef_remState`, `isMatrixMajorizedBy_remState_add_pureStateDensity`:
  top-eigenvector spectral flag, simultaneous unitary diagonalization with
  `Matrix.pureStateDensity vM`, orthogonal remainder state `\tilde{M}`, and block-orthogonal
  majorization.
- `vonNeumannEntropyTwo_le_of_isMatrixMajorizedBy`, `vonNeumannEntropyTwo_unitary_conj`,
  `concaveOn_vonNeumannEntropyTwo`, `vonNeumannEntropyTwo_kronecker`: Schur-concavity, unitary
  invariance, concavity, and tensor additivity of `Matrix.vonNeumannEntropyTwo`.
- `isDensityMatrix_eval`, `isDensityMatrix_comp`, `tensorTwo_eval_kronecker`,
  `tensorTwo_comp_kronecker`, `coherentInfo_tensorTwo_ge`: Stinespring channel state preservation,
  tensor multiplicativity, and superadditivity of coherent information.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2410.18254v3`):
- `eq: coherent info` (L63-74), `eq: align entropy` (L80-85).
- `subsec: spin align with 2 letters` (L753-800): Bondar tensor majorization (L785; Bondar,
  Linear Algebra Appl. 360 (2003), Thm. 2.2) and orthogonal split `\tilde{M} := M - \lambda_1(M) v_M
  v_M^*` (L780-799).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_18254

open scoped ComplexOrder InnerProductSpace Kronecker Matrix

/-! ### 1. Block Majorization, Bondar's Lemma, and Top-Eigenvector Orthogonal Split -/

section BondarAndOrthogonalSplit

/-- Block-diagonal majorization: if `x j` is majorized by `y j` on `Fin m` for every `j : Fin n`,
then the flattened block vector `(i, j) ↦ x j i` is majorized by `(i, j) ↦ y j i` on
`Fin (m * n)`. -/
theorem majorizedBy_block_prod {m n : ℕ} {x y : Fin n → Fin m → ℝ}
    (hxy : ∀ j : Fin n, TauCeti.MajorizedBy (x j) (y j)) :
    TauCeti.MajorizedBy ((fun p : Fin m × Fin n ↦ x p.2 p.1) ∘ finProdFinEquiv.symm)
      ((fun p : Fin m × Fin n ↦ y p.2 p.1) ∘ finProdFinEquiv.symm) := by
  choose D hD_mem hD_eq using fun j ↦ TauCeti.majorizedBy_iff_exists_doublyStochastic.mp (hxy j)
  let B : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ :=
    Matrix.of fun p q ↦ if p.2 = q.2 then D p.2 p.1 q.1 else 0
  have hB_mem : B ∈ doublyStochastic ℝ (Fin m × Fin n) := by
    rw [mem_doublyStochastic]
    refine ⟨fun p q ↦ ?_, ?_, ?_⟩
    · simp only [B, Matrix.of_apply]
      split_ifs
      · exact (mem_doublyStochastic.mp (hD_mem p.2)).1 p.1 q.1
      · exact le_rfl
    · ext ⟨i₁, j₁⟩
      have hrow := congrFun (mem_doublyStochastic.mp (hD_mem j₁)).2.1 i₁
      simp only [B, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.one_apply, mul_one,
        Fintype.sum_prod_type] at hrow ⊢
      rw [Finset.sum_comm, Finset.sum_eq_single j₁ (fun j₂ _ hj₂ ↦ by simp [hj₂.symm]) (by simp)]
      simpa using hrow
    · ext ⟨i₂, j₂⟩
      have hcol := congrFun (mem_doublyStochastic.mp (hD_mem j₂)).2.2 i₂
      simp only [B, Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.one_apply, one_mul,
        Fintype.sum_prod_type] at hcol ⊢
      rw [Finset.sum_comm, Finset.sum_eq_single j₂ (fun j₁ _ hj₁ ↦ by simp [hj₁]) (by simp)]
      simpa using hcol
  refine TauCeti.majorizedBy_iff_exists_doublyStochastic.mpr
    ⟨B.reindex finProdFinEquiv finProdFinEquiv, reindex_mem_doublyStochastic hB_mem, ?_⟩
  ext k
  rcases hk : finProdFinEquiv.symm k with ⟨i₁, j₁⟩
  simp only [Function.comp_apply, hk, Matrix.mulVec, dotProduct, Matrix.reindex_apply,
    Matrix.submatrix_apply, ← finProdFinEquiv.sum_comp, Equiv.symm_apply_apply, B, Matrix.of_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_comm, Finset.sum_eq_single j₁ (fun j₂ _ hj₂ ↦ by simp [hj₂.symm]) (by simp)]
  simpa [Matrix.mulVec, dotProduct] using congrFun (hD_eq j₁) i₁

/-- Sorted eigenvalues of a reindexed Kronecker product equal the decreasing rearrangement of
pairwise eigenvalue products. -/
theorem sortedEigenvalues_reindex_kronecker_eq_decSort {d₁ d₂ : ℕ}
    {A : Matrix (Fin d₁) (Fin d₁) ℂ} {C : Matrix (Fin d₂) (Fin d₂) ℂ}
    (hA : A.IsHermitian) (hC : C.IsHermitian) :
    sortedEigenvalues (isHermitian_reindex_kronecker hA hC) =
      TauCeti.decSort ((fun p : Fin d₁ × Fin d₂ ↦
        sortedEigenvalues hA p.1 * sortedEigenvalues hC p.2) ∘ finProdFinEquiv.symm) := by
  let VA := SpectralFlag.canonical hA
  let VC := SpectralFlag.canonical hC
  refine sortedEigenvalues_eq_decSort_of_orthonormal_eigenvectors
    (isHermitian_reindex_kronecker hA hC)
    ((orthonormal_vecKron VA.orthonormal VC.orthonormal).comp
      finProdFinEquiv.symm finProdFinEquiv.symm.injective) fun k ↦ ?_
  simpa [Function.comp_apply, Complex.ofReal_mul] using
    mulVec_reindex_kronecker_vecKron_of_eigenvector
      (VA.mulVec_eq (finProdFinEquiv.symm k).1) (VC.mulVec_eq (finProdFinEquiv.symm k).2)

/-- `TauCeti.MajorizedBy` is invariant under decreasing rearrangement `TauCeti.decSort`. -/
theorem majorizedBy_decSort_iff {n : ℕ} (u v : Fin n → ℝ) :
    TauCeti.MajorizedBy (TauCeti.decSort u) (TauCeti.decSort v) ↔ TauCeti.MajorizedBy u v := by
  obtain ⟨σu, hσu⟩ := TauCeti.exists_perm_decSort u
  obtain ⟨σv, hσv⟩ := TauCeti.exists_perm_decSort v
  rw [hσu, hσv]
  exact ⟨fun h ↦ by
      simpa [Function.comp_def] using (h.comp_perm_left σu.symm).comp_perm_right σv.symm,
    fun h ↦ (h.comp_perm_left σu).comp_perm_right σv⟩

/-- Bondar's tensor majorization on the right: if `A ⪯ B` and `C` is Hermitian, then
`A ⊗ₖ C ⪯ B ⊗ₖ C`. -/
theorem isMatrixMajorizedBy_kronecker_right {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {A B : Matrix m m ℂ} {C : Matrix n n ℂ}
    (hAB : IsMatrixMajorizedBy A B) (hC : C.IsHermitian) :
    IsMatrixMajorizedBy (A ⊗ₖ C) (B ⊗ₖ C) := by
  let em := Fintype.equivFin m
  let en := Fintype.equivFin n
  let e := (em.prodCongr en).trans finProdFinEquiv
  have hAB' : IsMatrixMajorizedBy (A.reindex em em) (B.reindex em em) :=
    (isMatrixMajorizedBy_reindex_iff em A B).mpr hAB
  rw [isMatrixMajorizedBy_def] at hAB'
  obtain ⟨hA', hB', hmaj₀⟩ := hAB'
  have hmaj : TauCeti.MajorizedBy (sortedEigenvalues hA') (sortedEigenvalues hB') :=
    (isMatrixMajorizedBy_iff_of_isHermitian hA' hB').mp
      ((isMatrixMajorizedBy_iff_eigenvalues₀ hA' hB').mpr hmaj₀)
  have hC' : (C.reindex en en).IsHermitian := hC.reindex en
  have hre : ∀ X : Matrix m m ℂ, (X ⊗ₖ C).reindex e e =
      ((X.reindex em em) ⊗ₖ (C.reindex en en)).reindex finProdFinEquiv finProdFinEquiv :=
    fun _ ↦ by ext; rfl
  rw [← isMatrixMajorizedBy_reindex_iff e, hre A, hre B,
    isMatrixMajorizedBy_iff_of_isHermitian (isHermitian_reindex_kronecker hA' hC')
      (isHermitian_reindex_kronecker hB' hC'),
    sortedEigenvalues_reindex_kronecker_eq_decSort hA' hC',
    sortedEigenvalues_reindex_kronecker_eq_decSort hB' hC', majorizedBy_decSort_iff]
  refine majorizedBy_block_prod
    (x := fun j i ↦ sortedEigenvalues hA' i * sortedEigenvalues hC' j)
    (y := fun j i ↦ sortedEigenvalues hB' i * sortedEigenvalues hC' j) fun j ↦ ?_
  convert hmaj.smul (sortedEigenvalues hC' j) using 1 <;> (ext i; exact mul_comm _ _)

/-- Bondar's tensor majorization on the left: if `A ⪯ B` and `C` is Hermitian, then
`C ⊗ₖ A ⪯ C ⊗ₖ B`. -/
theorem isMatrixMajorizedBy_kronecker_left {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {A B : Matrix m m ℂ} {C : Matrix n n ℂ}
    (hAB : IsMatrixMajorizedBy A B) (hC : C.IsHermitian) :
    IsMatrixMajorizedBy (C ⊗ₖ A) (C ⊗ₖ B) := by
  have hswap : ∀ X : Matrix m m ℂ,
      (X ⊗ₖ C).reindex (Equiv.prodComm m n) (Equiv.prodComm m n) = C ⊗ₖ X :=
    fun X ↦ by simp [Matrix.reindex_apply, Equiv.prodComm_symm]
  rw [← hswap A, ← hswap B, isMatrixMajorizedBy_reindex_iff]
  exact isMatrixMajorizedBy_kronecker_right hAB hC

/-- Matrix-vector product `Matrix.pureStateDensity v *ᵥ x = ⟪v, x⟫_ℂ • v`. -/
theorem mulVec_pureStateDensity {n : Type*} [Fintype n] (v x : EuclideanSpace ℂ n) :
    Matrix.pureStateDensity v *ᵥ x.ofLp = (⟪v, x⟫_ℂ • v).ofLp := by
  ext i
  simp only [Matrix.pureStateDensity_apply, Matrix.mulVec, dotProduct, WithLp.ofLp_smul,
    Pi.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply', Finset.sum_mul,
    RCLike.star_def]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma rayleigh_le_sortedEigenvalues_zero {d : ℕ} [NeZero d]
    {X : Matrix (Fin d) (Fin d) ℂ} (hX : X.IsHermitian) {x : EuclideanSpace ℂ (Fin d)}
    (hx : ‖x‖ = 1) :
    RCLike.re ⟪x, X.toEuclideanLin x⟫_ℂ ≤ sortedEigenvalues hX 0 := by
  have hf : Orthonormal ℂ (fun _ : Fin 1 ↦ x) :=
    ⟨fun _ ↦ hx, fun i j h ↦ absurd (Subsingleton.elim i j) h⟩
  have hle :=
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hX).sum_re_inner_apply_self_le_sum_eigenvalues
      (finrank_euclideanSpace (𝕜 := ℂ) (ι := Fin d)) hf
  have h1 : (Finset.univ.filter fun j : Fin (Fintype.card (Fin d)) ↦
      (j : ℕ) < Fintype.card (Fin 1)) = {0} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.card_unique, Nat.lt_one_iff,
      Finset.mem_singleton, Fin.ext_iff, Fin.val_zero]
  rw [Fin.sum_univ_one, h1, Finset.sum_singleton, ← inner_conj_symm, RCLike.conj_re] at hle
  exact hle.trans_eq (by simp [sortedEigenvalues_apply, Matrix.IsHermitian.eigenvalues₀])

/-- Existence of a common orthonormal eigenbasis for `M` and `Matrix.pureStateDensity vM`
starting at `vM` with ordered eigenvalues of `M`. -/
theorem exists_spectralFlag_vec_zero_eq {d : ℕ} [NeZero d]
    {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.IsHermitian)
    {vM : EuclideanSpace ℂ (Fin d)} (hvM : ‖vM‖ = 1)
    (heig : M *ᵥ vM.ofLp = (sortedEigenvalues hM 0 : ℂ) • vM.ofLp) :
    ∃ v : Fin d → EuclideanSpace ℂ (Fin d),
      v 0 = vM ∧ Orthonormal ℂ v ∧
        (∀ i : Fin d, M *ᵥ (v i).ofLp = (sortedEigenvalues hM i : ℂ) • (v i).ofLp) ∧
        (∀ i : Fin d, Matrix.pureStateDensity vM *ᵥ (v i).ofLp =
          ((if i = 0 then (1 : ℝ) else 0 : ℝ) : ℂ) • (v i).ofLp) := by
  let hB := hM.add (Matrix.pureStateDensity_isHermitian vM)
  let W := SpectralFlag.canonical hB
  have hBvM : (M + Matrix.pureStateDensity vM).toEuclideanLin vM =
      ((sortedEigenvalues hM 0 + 1 : ℝ) : ℂ) • vM := WithLp.ofLp_injective 2 <| by
    simp [Matrix.toLpLin_apply, heig, mulVec_pureStateDensity vM vM,
      inner_self_eq_norm_sq_to_K, hvM, add_smul]
  have htop_ge : sortedEigenvalues hM 0 + 1 ≤ sortedEigenvalues hB 0 := by
    have h := rayleigh_le_sortedEigenvalues_zero hB hvM
    rw [hBvM, inner_smul_right, inner_self_eq_norm_sq_to_K, hvM] at h
    simpa using h
  let α : ℂ := ⟪vM, W.vec 0⟫_ℂ
  have hα2 : RCLike.re (α * ⟪W.vec 0, vM⟫_ℂ) = ‖α‖ ^ 2 := by
    rw [show ⟪W.vec 0, vM⟫_ℂ = star α by rw [← inner_conj_symm]; rfl,
      show α * star α = ((‖α‖ ^ 2 : ℝ) : ℂ) by
        rw [mul_comm, RCLike.star_def, RCLike.conj_mul]; norm_cast]
    exact Complex.ofReal_re _
  have hW0_eq : RCLike.re
      ⟪W.vec 0, (M + Matrix.pureStateDensity vM).toEuclideanLin (W.vec 0)⟫_ℂ =
      sortedEigenvalues hB 0 := by
    rw [show (M + Matrix.pureStateDensity vM).toEuclideanLin (W.vec 0) =
        (sortedEigenvalues hB 0 : ℂ) • W.vec 0
      from WithLp.ofLp_injective 2 (W.mulVec_eq 0), inner_smul_right, inner_self_eq_norm_sq_to_K,
      W.orthonormal.1 0]
    simp
  have hW0_split : RCLike.re
      ⟪W.vec 0, (M + Matrix.pureStateDensity vM).toEuclideanLin (W.vec 0)⟫_ℂ =
      RCLike.re ⟪W.vec 0, M.toEuclideanLin (W.vec 0)⟫_ℂ + ‖α‖ ^ 2 := by
    rw [show (M + Matrix.pureStateDensity vM).toEuclideanLin (W.vec 0) =
        M.toEuclideanLin (W.vec 0) + α • vM from WithLp.ofLp_injective 2
          (by simp [Matrix.toLpLin_apply, mulVec_pureStateDensity vM, α]),
      inner_add_right, map_add, inner_smul_right, hα2]
  have hα_le : ‖α‖ ^ 2 ≤ 1 := by
    have hcs := norm_inner_le_norm (𝕜 := ℂ) vM (W.vec 0)
    rw [hvM, W.orthonormal.1 0, mul_one] at hcs
    nlinarith [norm_nonneg α]
  have hα_sq : ‖α‖ ^ 2 = 1 :=
    by linarith [rayleigh_le_sortedEigenvalues_zero hM (W.orthonormal.1 0)]
  have hW0_col : W.vec 0 = α • vM := by
    have h0 : ‖W.vec 0 - α • vM‖ ^ 2 = 0 := by
      rw [norm_sub_sq (𝕜 := ℂ), W.orthonormal.1 0, norm_smul, hvM, mul_one, inner_smul_right, hα2]
      linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
  have hα_ne : α ≠ 0 := fun h0 ↦ by simp [h0] at hα_sq
  let v : Fin d → EuclideanSpace ℂ (Fin d) := fun i ↦ if i = 0 then vM else W.vec i
  have horth_vM : ∀ {j : Fin d}, j ≠ 0 → ⟪vM, W.vec j⟫_ℂ = 0 := fun {j} hj ↦ by
    have horth : ⟪W.vec 0, W.vec j⟫_ℂ = 0 := W.orthonormal.2 (Ne.symm hj)
    rw [hW0_col, inner_smul_left] at horth
    exact (mul_eq_zero.mp horth).resolve_left (star_ne_zero.mpr hα_ne)
  have hv_orth : Orthonormal ℂ v := by
    refine ⟨fun i ↦ by by_cases hi : i = 0 <;> simp [v, hi, hvM, W.orthonormal.1],
      fun {i j} hij ↦ ?_⟩
    by_cases hi : i = 0
    · subst hi; simp [v, hij.symm, horth_vM hij.symm]
    · by_cases hj : j = 0
      · subst hj; simp [v, hi, inner_eq_zero_symm.mp (horth_vM hi)]
      · simp [v, hi, hj, W.orthonormal.2 hij]
  have hv_P : ∀ i : Fin d, Matrix.pureStateDensity vM *ᵥ (v i).ofLp =
      ((if i = 0 then (1 : ℝ) else 0 : ℝ) : ℂ) • (v i).ofLp := fun i ↦ by
    rw [mulVec_pureStateDensity]
    by_cases hi : i = 0
    · subst hi; simp [v, inner_self_eq_norm_sq_to_K, hvM]
    · simp [v, hi, horth_vM hi]
  let μ : Fin d → ℝ := fun i ↦ if i = 0 then sortedEigenvalues hM 0 else sortedEigenvalues hB i
  have hv_M : ∀ i : Fin d, M *ᵥ (v i).ofLp = (μ i : ℂ) • (v i).ofLp := fun i ↦ by
    by_cases hi : i = 0
    · subst hi; simpa [v, μ] using heig
    · have hBi := W.mulVec_eq i
      rw [← show v i = W.vec i by simp [v, hi], Matrix.add_mulVec, hv_P i] at hBi
      simpa [μ, hi] using hBi
  have hμ_anti : Antitone μ := fun i j hij ↦ by
    by_cases hi : i = 0
    · subst hi
      by_cases hj : j = 0
      · subst hj; exact le_rfl
      · simp only [μ, ↓reduceIte, hj]
        have hMj : M.toEuclideanLin (v j) = (sortedEigenvalues hB j : ℂ) • v j :=
          WithLp.ofLp_injective 2 (by simpa [μ, hj] using hv_M j)
        have h := rayleigh_le_sortedEigenvalues_zero hM (hv_orth.1 j)
        rw [hMj, inner_smul_right, inner_self_eq_norm_sq_to_K, hv_orth.1 j] at h
        simpa using h
    · have hj : j ≠ 0 := fun h ↦ by subst h; exact hi (le_antisymm hij (Fin.zero_le i))
      simpa [μ, hi, hj] using sortedEigenvalues_antitone hB hij
  have hμ_eq := sortedEigenvalues_eq_of_orthonormal_eigenvectors hM hv_orth hμ_anti hv_M
  exact ⟨v, by simp [v], hv_orth, fun i ↦ by rw [hμ_eq]; exact hv_M i, hv_P⟩

/-- Ordered spectral flag of a Hermitian matrix `M` whose `0`-th basis vector is a prescribed unit
top eigenvector `vM`. -/
def spectralFlagOfTopEigenvector {d : ℕ} [NeZero d] {M : Matrix (Fin d) (Fin d) ℂ}
    (hM : M.IsHermitian) {vM : EuclideanSpace ℂ (Fin d)} (hvM : ‖vM‖ = 1)
    (heig : M *ᵥ vM.ofLp = (sortedEigenvalues hM 0 : ℂ) • vM.ofLp) :
    SpectralFlag hM where
  vec := (exists_spectralFlag_vec_zero_eq hM hvM heig).choose
  orthonormal := (exists_spectralFlag_vec_zero_eq hM hvM heig).choose_spec.2.1
  mulVec_eq := (exists_spectralFlag_vec_zero_eq hM hvM heig).choose_spec.2.2.1

@[simp]
theorem spectralFlagOfTopEigenvector_vec_zero {d : ℕ} [NeZero d] {M : Matrix (Fin d) (Fin d) ℂ}
    (hM : M.IsHermitian) {vM : EuclideanSpace ℂ (Fin d)} (hvM : ‖vM‖ = 1)
    (heig : M *ᵥ vM.ofLp = (sortedEigenvalues hM 0 : ℂ) • vM.ofLp) :
    (spectralFlagOfTopEigenvector hM hvM heig).vec 0 = vM :=
  (exists_spectralFlag_vec_zero_eq hM hvM heig).choose_spec.1

/-- Simultaneous unitary diagonalization sending `M` to `alignmentMap M` and
`Matrix.pureStateDensity vM` to `Matrix.diagonal (Pi.single 0 1)` for any unit top eigenvector
`vM` of `M`. -/
theorem exists_unitary_alignmentMap_and_pureStateDensity {d : ℕ} [NeZero d]
    {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.IsHermitian)
    {vM : EuclideanSpace ℂ (Fin d)} (hvM : ‖vM‖ = 1)
    (heig : M *ᵥ vM.ofLp = (sortedEigenvalues hM 0 : ℂ) • vM.ofLp) :
    ∃ U ∈ Matrix.unitaryGroup (Fin d) ℂ,
      U * M * Uᴴ = alignmentMap M ∧
        U * Matrix.pureStateDensity vM * Uᴴ = Matrix.diagonal (Pi.single 0 1) := by
  obtain ⟨v, _, hv_orth, hv_M, hv_P⟩ := exists_spectralFlag_vec_zero_eq hM hvM heig
  let U : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i j ↦ star ((v i).ofLp j)
  have hinner : ∀ i k : Fin d, ⟪v i, v k⟫_ℂ = if i = k then 1 else 0 := fun i k ↦ by
    split_ifs with hik
    · subst hik; rw [inner_self_eq_norm_sq_to_K, hv_orth.1 i]; simp
    · exact hv_orth.2 hik
  have hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i k
    simpa [U, Matrix.mul_apply, Matrix.one_apply, PiLp.inner_apply, RCLike.inner_apply',
      RCLike.star_def, mul_comm] using hinner i k
  have hdiag : ∀ {X : Matrix (Fin d) (Fin d) ℂ} {μ : Fin d → ℝ},
      (∀ k : Fin d, X *ᵥ (v k).ofLp = (μ k : ℂ) • (v k).ofLp) →
        U * X * Uᴴ = Matrix.diagonal fun i ↦ (μ i : ℂ) := fun {X μ} hXeig ↦ by
    ext i k
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    have hcol : ∀ j : Fin d, (X * Uᴴ) j k = (μ k : ℂ) * (v k).ofLp j :=
      fun j ↦ by simpa [U, Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun (hXeig k) j
    simp_rw [hcol, U, Matrix.of_apply]
    have hip : ∑ j : Fin d, star ((v i).ofLp j) * ((μ k : ℂ) * (v k).ofLp j) =
        (μ k : ℂ) * ⟪v i, v k⟫_ℂ := by
      rw [PiLp.inner_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp only [RCLike.inner_apply', RCLike.star_def]; ring
    rw [hip, hinner i k]
    by_cases hik : i = k <;> simp [hik]
  refine ⟨U, hU, ?_, ?_⟩
  · rw [alignmentMap_of_isHermitian hM]; exact hdiag hv_M
  · rw [hdiag hv_P]; congr 1; ext i; by_cases hi : i = 0 <;> simp [hi]

/-- Remainder state `\tilde{M} := M - \lambda_1(M) v_M v_M^*` obtained by subtracting the top
eigenprojection (`main.tex:780`). -/
def remState {d : ℕ} [NeZero d] (M : Matrix (Fin d) (Fin d) ℂ) (hM : M.PosSemidef)
    (vM : EuclideanSpace ℂ (Fin d)) : Matrix (Fin d) (Fin d) ℂ :=
  M - (sortedEigenvalues hM.isHermitian 0 : ℂ) • Matrix.pureStateDensity vM

/-- Definitional unfolding of `remState`. -/
theorem remState_def {d : ℕ} [NeZero d] (M : Matrix (Fin d) (Fin d) ℂ) (hM : M.PosSemidef)
    (vM : EuclideanSpace ℂ (Fin d)) :
    remState M hM vM =
      M - (sortedEigenvalues hM.isHermitian 0 : ℂ) • Matrix.pureStateDensity vM := by
  rfl

/-- Additive decomposition `M = \tilde{M} + \lambda_1(M) v_M v_M^*`. -/
theorem eq_remState_add_smul_pureStateDensity {d : ℕ} [NeZero d]
    (M : Matrix (Fin d) (Fin d) ℂ) (hM : M.PosSemidef) (vM : EuclideanSpace ℂ (Fin d)) :
    M = remState M hM vM +
      (sortedEigenvalues hM.isHermitian 0 : ℂ) • Matrix.pureStateDensity vM := by
  simp [remState_def]

/-- `remState M hM vM` is Hermitian. -/
theorem isHermitian_remState {d : ℕ} [NeZero d] (M : Matrix (Fin d) (Fin d) ℂ)
    (hM : M.PosSemidef) (vM : EuclideanSpace ℂ (Fin d)) :
    (remState M hM vM).IsHermitian := by
  change (remState M hM vM)ᴴ = remState M hM vM
  rw [remState_def, Matrix.conjTranspose_sub, hM.isHermitian.eq, Matrix.conjTranspose_smul,
    Complex.star_def, Complex.conj_ofReal, (Matrix.pureStateDensity_isHermitian vM).eq]

private lemma conj_remState_eq_diagonal {d : ℕ} [NeZero d] {M U : Matrix (Fin d) (Fin d) ℂ}
    (hM : M.PosSemidef) {vM : EuclideanSpace ℂ (Fin d)}
    (hUM : U * M * Uᴴ = alignmentMap M)
    (hUP : U * Matrix.pureStateDensity vM * Uᴴ = Matrix.diagonal (Pi.single 0 1)) :
    U * remState M hM vM * Uᴴ =
      Matrix.diagonal fun j : Fin d ↦
        if j = 0 then (0 : ℂ) else (sortedEigenvalues hM.isHermitian j : ℂ) := by
  calc U * remState M hM vM * Uᴴ
      = U * M * Uᴴ -
        (sortedEigenvalues hM.isHermitian 0 : ℂ) • (U * Matrix.pureStateDensity vM * Uᴴ) := by
        simp [remState_def, Matrix.mul_sub, Matrix.sub_mul]
    _ = alignmentMap M -
          (sortedEigenvalues hM.isHermitian 0 : ℂ) • Matrix.diagonal (Pi.single 0 1) := by
        rw [hUM, hUP]
    _ = _ := by
        rw [alignmentMap_of_isHermitian hM.isHermitian]
        ext i j
        by_cases hij : i = j
        · subst hij; by_cases hi : i = 0 <;> simp [hi]
        · simp [hij]

/-- When `vM` is a unit top eigenvector of a positive semidefinite matrix `M`, the remainder state
`remState M hM vM` is positive semidefinite. -/
theorem posSemidef_remState {d : ℕ} [NeZero d] {M : Matrix (Fin d) (Fin d) ℂ}
    (hM : M.PosSemidef) {vM : EuclideanSpace ℂ (Fin d)} (hvM : ‖vM‖ = 1)
    (heig : M *ᵥ vM.ofLp = (sortedEigenvalues hM.isHermitian 0 : ℂ) • vM.ofLp) :
    (remState M hM vM).PosSemidef := by
  obtain ⟨U, hU, hUM, hUP⟩ :=
    exists_unitary_alignmentMap_and_pureStateDensity hM.isHermitian hvM heig
  rw [← Matrix.posSemidef_conj_iff_of_conjTranspose_mul_self (Matrix.mem_unitaryGroup_iff'.mp hU),
    conj_remState_eq_diagonal hM hUM hUP, Matrix.posSemidef_diagonal_iff]
  intro j
  by_cases hj : j = 0
  · simp [hj]
  · simp only [hj, ↓reduceIte]
    exact RCLike.ofReal_nonneg.mpr (sortedEigenvalues_nonneg_of_posSemidef hM j)

/-- Simultaneous unitary conjugation preserves `IsMatrixMajorizedBy`. -/
theorem isMatrixMajorizedBy_unitary_conj {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) {X Y : Matrix n n ℂ}
    (h : IsMatrixMajorizedBy X Y) :
    IsMatrixMajorizedBy (U * X * Uᴴ) (U * Y * Uᴴ) := by
  let e := Fintype.equivFin n
  have hUe : U.reindex e e ∈ Matrix.unitaryGroup (Fin (Fintype.card n)) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff] at hU ⊢
    ext i j
    simpa [Matrix.mul_apply, Matrix.one_apply, ← e.sum_comp] using
      congrFun (congrFun hU (e.symm i)) (e.symm j)
  have hre : ∀ Z : Matrix n n ℂ, (U * Z * Uᴴ).reindex e e =
      (U.reindex e e) * (Z.reindex e e) * (U.reindex e e)ᴴ := fun Z ↦ by
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply]
    rw [← e.sum_comp]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [← e.sum_comp]; simp
  have he := (isMatrixMajorizedBy_reindex_iff e X Y).mpr h
  rw [isMatrixMajorizedBy_def] at he
  obtain ⟨hXe, hYe, hmaj⟩ := he
  have hUX : ((U.reindex e e) * (X.reindex e e) * (U.reindex e e)ᴴ).IsHermitian :=
    Matrix.isHermitian_mul_mul_conjTranspose _ hXe
  have hUY : ((U.reindex e e) * (Y.reindex e e) * (U.reindex e e)ᴴ).IsHermitian :=
    Matrix.isHermitian_mul_mul_conjTranspose _ hYe
  rw [← isMatrixMajorizedBy_reindex_iff e, hre X, hre Y,
    isMatrixMajorizedBy_iff_of_isHermitian hUX hUY,
    sortedEigenvalues_unitary_conj hXe hUe, sortedEigenvalues_unitary_conj hYe hUe]
  exact (isMatrixMajorizedBy_iff_of_isHermitian hXe hYe).mp
    ((isMatrixMajorizedBy_iff_eigenvalues₀ hXe hYe).mpr hmaj)

/-- Equivalence of `IsMatrixMajorizedBy` under simultaneous unitary conjugation. -/
theorem isMatrixMajorizedBy_conj_iff_of_unitary {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) (X Y : Matrix n n ℂ) :
    IsMatrixMajorizedBy (U * X * Uᴴ) (U * Y * Uᴴ) ↔ IsMatrixMajorizedBy X Y := by
  refine ⟨fun h ↦ ?_, isMatrixMajorizedBy_unitary_conj hU⟩
  have hUH : Uᴴ ∈ Matrix.unitaryGroup n ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp hU
  have hcancel : ∀ Z : Matrix n n ℂ, Uᴴ * (U * Z * Uᴴ) * (Uᴴ)ᴴ = Z := fun Z ↦ by
    have h1 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
    rw [Matrix.conjTranspose_conjTranspose, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, one_mul,
      Matrix.mul_assoc, h1, mul_one]
  have hres := isMatrixMajorizedBy_unitary_conj hUH h
  rwa [hcancel X, hcancel Y] at hres

/-- Block-orthogonal tensor majorization across `remState M hM vM` and
`Matrix.pureStateDensity vM` (`main.tex:780-799`): if `A₁ ⪯ B₁` and `A₂ ⪯ B₂`, then
`A₁ ⊗ₖ \tilde{M} + A₂ ⊗ₖ (v_M v_M^*) ⪯ B₁ ⊗ₖ \tilde{M} + B₂ ⊗ₖ (v_M v_M^*)`. -/
theorem isMatrixMajorizedBy_remState_add_pureStateDensity {d₁ d : ℕ} [NeZero d]
    {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.PosSemidef)
    {vM : EuclideanSpace ℂ (Fin d)} (hvM : ‖vM‖ = 1)
    (heig : M *ᵥ vM.ofLp = (sortedEigenvalues hM.isHermitian 0 : ℂ) • vM.ofLp)
    {A₁ B₁ A₂ B₂ : Matrix (Fin d₁) (Fin d₁) ℂ}
    (h₁ : IsMatrixMajorizedBy A₁ B₁) (h₂ : IsMatrixMajorizedBy A₂ B₂) :
    IsMatrixMajorizedBy
      (A₁ ⊗ₖ remState M hM vM + A₂ ⊗ₖ Matrix.pureStateDensity vM)
      (B₁ ⊗ₖ remState M hM vM + B₂ ⊗ₖ Matrix.pureStateDensity vM) := by
  rw [isMatrixMajorizedBy_def] at h₁ h₂
  obtain ⟨hA₁, hB₁, hmaj₁'⟩ := h₁
  obtain ⟨hA₂, hB₂, hmaj₂'⟩ := h₂
  have hmaj₁ : TauCeti.MajorizedBy (sortedEigenvalues hA₁) (sortedEigenvalues hB₁) :=
    (isMatrixMajorizedBy_iff_of_isHermitian hA₁ hB₁).mp
      ((isMatrixMajorizedBy_iff_eigenvalues₀ hA₁ hB₁).mpr hmaj₁')
  have hmaj₂ : TauCeti.MajorizedBy (sortedEigenvalues hA₂) (sortedEigenvalues hB₂) :=
    (isMatrixMajorizedBy_iff_of_isHermitian hA₂ hB₂).mp
      ((isMatrixMajorizedBy_iff_eigenvalues₀ hA₂ hB₂).mpr hmaj₂')
  obtain ⟨U, hU, hUM, hUP⟩ :=
    exists_unitary_alignmentMap_and_pureStateDensity hM.isHermitian hvM heig
  let W : Matrix (Fin d₁ × Fin d) (Fin d₁ × Fin d) ℂ := (1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₖ U
  have hW : W ∈ Matrix.unitaryGroup (Fin d₁ × Fin d) ℂ := by
    have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, mul_one, hUU, Matrix.one_kronecker_one]
  let dRem : Fin d → ℝ := fun j ↦ if j = 0 then 0 else sortedEigenvalues hM.isHermitian j
  let dProj : Fin d → ℝ := fun j ↦ if j = 0 then 1 else 0
  let DRem : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal fun j ↦ (dRem j : ℂ)
  let DProj : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal fun j ↦ (dProj j : ℂ)
  have hURem : U * remState M hM vM * Uᴴ = DRem := by
    rw [conj_remState_eq_diagonal hM hUM hUP]
    congr 1; ext j; by_cases hj : j = 0 <;> simp [dRem, hj]
  have hUProj : U * Matrix.pureStateDensity vM * Uᴴ = DProj := by
    rw [hUP]; congr 1; ext j; by_cases hj : j = 0 <;> simp [dProj, hj]
  have hconj : ∀ X₁ X₂ : Matrix (Fin d₁) (Fin d₁) ℂ,
      W * (X₁ ⊗ₖ remState M hM vM + X₂ ⊗ₖ Matrix.pureStateDensity vM) * Wᴴ =
        X₁ ⊗ₖ DRem + X₂ ⊗ₖ DProj := by
    intro X₁ X₂
    have hkr : ∀ X : Matrix (Fin d₁) (Fin d₁) ℂ, ∀ Y : Matrix (Fin d) (Fin d) ℂ,
        W * (X ⊗ₖ Y) * Wᴴ = X ⊗ₖ (U * Y * Uᴴ) := fun X Y ↦ by
      simp [W, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
    rw [Matrix.mul_add, Matrix.add_mul, hkr, hkr, hURem, hUProj]
  rw [← isMatrixMajorizedBy_conj_iff_of_unitary hW, hconj A₁ A₂, hconj B₁ B₂,
    ← isMatrixMajorizedBy_reindex_iff finProdFinEquiv]
  have hBlockSpec : ∀ {X₁ X₂ : Matrix (Fin d₁) (Fin d₁) ℂ}
      (hX₁ : X₁.IsHermitian) (hX₂ : X₂.IsHermitian),
      ∃ hXH : ((X₁ ⊗ₖ DRem + X₂ ⊗ₖ DProj).reindex finProdFinEquiv finProdFinEquiv).IsHermitian,
        sortedEigenvalues hXH = TauCeti.decSort
          ((fun p : Fin d₁ × Fin d ↦
            if p.2 = 0 then sortedEigenvalues hX₂ p.1
            else sortedEigenvalues hX₁ p.1 * sortedEigenvalues hM.isHermitian p.2) ∘
              finProdFinEquiv.symm) := by
    intro X₁ X₂ hX₁ hX₂
    have hXH : ((X₁ ⊗ₖ DRem + X₂ ⊗ₖ DProj).reindex finProdFinEquiv finProdFinEquiv).IsHermitian :=
      ((hX₁.kronecker (Matrix.isHermitian_diagonal_ofReal dRem)).add
        (hX₂.kronecker (Matrix.isHermitian_diagonal_ofReal dProj))).reindex finProdFinEquiv
    refine ⟨hXH, ?_⟩
    let VX₁ := SpectralFlag.canonical hX₁
    let VX₂ := SpectralFlag.canonical hX₂
    let eC := EuclideanSpace.basisFun (Fin d) ℂ
    let w : Fin d₁ × Fin d → EuclideanSpace ℂ (Fin (d₁ * d)) := fun p ↦
      if p.2 = 0 then vecKron (VX₂.vec p.1) (eC p.2) else vecKron (VX₁.vec p.1) (eC p.2)
    have hnorm_vk : ∀ {u : EuclideanSpace ℂ (Fin d₁)} {v : EuclideanSpace ℂ (Fin d)},
        ‖u‖ = 1 → ‖v‖ = 1 → ‖vecKron u v‖ = 1 := fun {u v} hu hv ↦ by
      have h := inner_vecKron u u v v
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
        hu, hv] at h
      have hsq : ‖vecKron u v‖ ^ 2 = 1 := by norm_cast at h; simpa using h
      exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (vecKron u v)])
    have hw_orth : Orthonormal ℂ (w ∘ finProdFinEquiv.symm) := by
      refine ⟨fun k ↦ ?_, fun {k l} hkl ↦ ?_⟩
      · rcases hk : finProdFinEquiv.symm k with ⟨i, j⟩
        simp only [Function.comp_apply, hk, w]
        split_ifs
        · exact hnorm_vk (VX₂.orthonormal.1 i) (eC.orthonormal.1 j)
        · exact hnorm_vk (VX₁.orthonormal.1 i) (eC.orthonormal.1 j)
      · have hpq : finProdFinEquiv.symm k ≠ finProdFinEquiv.symm l :=
          fun h ↦ hkl (finProdFinEquiv.symm.injective h)
        rcases p_eq : finProdFinEquiv.symm k with ⟨i₁, j₁⟩
        rcases q_eq : finProdFinEquiv.symm l with ⟨i₂, j₂⟩
        simp only [Function.comp_apply, p_eq, q_eq, w]
        by_cases hj : j₁ = j₂
        · subst hj
          have hi : i₁ ≠ i₂ := fun h ↦ hpq (by rw [p_eq, q_eq, h])
          split_ifs <;> simp [inner_vecKron, VX₂.orthonormal.2 hi, VX₁.orthonormal.2 hi]
        · split_ifs <;> rw [inner_vecKron, eC.orthonormal.2 hj, mul_zero]
    refine sortedEigenvalues_eq_decSort_of_orthonormal_eigenvectors hXH hw_orth fun k ↦ ?_
    rcases p_eq : finProdFinEquiv.symm k with ⟨i, j⟩
    have hre_add : (X₁ ⊗ₖ DRem + X₂ ⊗ₖ DProj).reindex finProdFinEquiv finProdFinEquiv =
        (X₁ ⊗ₖ DRem).reindex finProdFinEquiv finProdFinEquiv +
          (X₂ ⊗ₖ DProj).reindex finProdFinEquiv finProdFinEquiv := by ext; rfl
    have heRem : DRem *ᵥ (eC j).ofLp = (dRem j : ℂ) • (eC j).ofLp := by
      ext a; simp only [DRem, eC, EuclideanSpace.basisFun_apply, Matrix.mulVec_diagonal,
        PiLp.ofLp_single, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      split_ifs with h <;> simp [h]
    have heProj : DProj *ᵥ (eC j).ofLp = (dProj j : ℂ) • (eC j).ofLp := by
      ext a; simp only [DProj, eC, EuclideanSpace.basisFun_apply, Matrix.mulVec_diagonal,
        PiLp.ofLp_single, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      split_ifs with h <;> simp [h]
    simp only [Function.comp_apply, p_eq, w, hre_add, Matrix.add_mulVec]
    by_cases hj : j = 0
    · subst hj; simp only [↓reduceIte]
      have hRem0 : DRem *ᵥ (eC 0).ofLp = 0 := by simpa [dRem] using heRem
      have hvec0 : (X₁ ⊗ₖ DRem).reindex finProdFinEquiv finProdFinEquiv *ᵥ
          (vecKron (VX₂.vec i) (eC 0)).ofLp = 0 := by
        rw [mulVec_reindex_kronecker_vecKron, hRem0, WithLp.toLp_zero, vecKron_zero_right]; rfl
      rw [hvec0, zero_add, mulVec_reindex_kronecker_vecKron_of_eigenvector (VX₂.mulVec_eq i) heProj]
      simp [dProj]
    · simp only [hj, ↓reduceIte]
      have hProj0 : DProj *ᵥ (eC j).ofLp = 0 := by simpa [dProj, hj] using heProj
      have hvec0 : (X₂ ⊗ₖ DProj).reindex finProdFinEquiv finProdFinEquiv *ᵥ
          (vecKron (VX₁.vec i) (eC j)).ofLp = 0 := by
        rw [mulVec_reindex_kronecker_vecKron, hProj0, WithLp.toLp_zero, vecKron_zero_right]; rfl
      rw [hvec0, add_zero, mulVec_reindex_kronecker_vecKron_of_eigenvector (VX₁.mulVec_eq i) heRem]
      simp [dRem, hj, Complex.ofReal_mul]
  obtain ⟨hAH, hAspec⟩ := hBlockSpec hA₁ hA₂
  obtain ⟨hBH, hBspec⟩ := hBlockSpec hB₁ hB₂
  rw [isMatrixMajorizedBy_iff_of_isHermitian hAH hBH, hAspec, hBspec, majorizedBy_decSort_iff]
  refine majorizedBy_block_prod
    (x := fun j i ↦
      if j = 0 then sortedEigenvalues hA₂ i
      else sortedEigenvalues hA₁ i * sortedEigenvalues hM.isHermitian j)
    (y := fun j i ↦
      if j = 0 then sortedEigenvalues hB₂ i
      else sortedEigenvalues hB₁ i * sortedEigenvalues hM.isHermitian j)
    fun j ↦ ?_
  by_cases hj : j = 0
  · subst hj; simp only [↓reduceIte]; exact hmaj₂
  · simp only [hj, ↓reduceIte]
    convert hmaj₁.smul (sortedEigenvalues hM.isHermitian j) using 1 <;>
      (ext i; exact mul_comm _ _)

end BondarAndOrthogonalSplit

/-! ### 2. Quantum Entropy Properties and Coherent Information Superadditivity -/

section QuantumEntropyAndChannels

private lemma vonNeumannEntropy_eq_sum_eigenvalues₀ {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : ρ.IsHermitian) :
    ρ.vonNeumannEntropy = ∑ i : Fin (Fintype.card n), Real.negMulLog (hρ.eigenvalues₀ i) := by
  rw [hρ.vonNeumannEntropy_eq_sum_negMulLog]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  rw [← e.sum_comp]
  exact Finset.sum_congr rfl fun i _ ↦
    congrArg Real.negMulLog (Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hρ i)

/-- Von Neumann entropy expressed as `∑ i, Real.negMulLog (sortedEigenvalues hρ i)`. -/
theorem vonNeumannEntropy_eq_sum_sortedEigenvalues {d : ℕ}
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ.IsHermitian) :
    ρ.vonNeumannEntropy = ∑ i : Fin d, Real.negMulLog (sortedEigenvalues hρ i) := by
  rw [vonNeumannEntropy_eq_sum_eigenvalues₀ hρ]
  let e : Fin d ≃ Fin (Fintype.card (Fin d)) := finCongr (Fintype.card_fin d).symm
  rw [← e.sum_comp]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [sortedEigenvalues_apply]

/-- Schur-concavity of `Matrix.vonNeumannEntropyTwo`: if `ρ` and `σ` are positive semidefinite
and `ρ ⪯ σ`, then `H(σ) ≤ H(ρ)` (`main.tex:82-95`). -/
theorem vonNeumannEntropyTwo_le_of_isMatrixMajorizedBy {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hmaj : IsMatrixMajorizedBy ρ σ) :
    σ.vonNeumannEntropyTwo ≤ ρ.vonNeumannEntropyTwo := by
  rw [Matrix.vonNeumannEntropyTwo_def, Matrix.vonNeumannEntropyTwo_def]
  refine div_le_div_of_nonneg_right ?_ (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  rw [vonNeumannEntropy_eq_sum_eigenvalues₀ hσ.isHermitian,
    vonNeumannEntropy_eq_sum_eigenvalues₀ hρ.isHermitian]
  have hmaj₀ := (isMatrixMajorizedBy_iff_eigenvalues₀ hρ.isHermitian hσ.isHermitian).mp hmaj
  exact hmaj₀.sum_comp_ge_of_concaveOn Real.concaveOn_negMulLog
    fun i ↦ Set.mem_Ici.mpr (hσ.eigenvalues₀_nonneg i)

/-- Invariance of `Matrix.vonNeumannEntropyTwo` under isometric conjugation `W * ρ * Wᴴ`
(`Wᴴ * W = 1`). -/
theorem vonNeumannEntropyTwo_conj_of_conjTranspose_mul_self {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {W : Matrix n m ℂ} (hW : Wᴴ * W = 1) (ρ : Matrix m m ℂ) :
    (W * ρ * Wᴴ).vonNeumannEntropyTwo = ρ.vonNeumannEntropyTwo := by
  rw [Matrix.vonNeumannEntropyTwo_def, Matrix.vonNeumannEntropyTwo_def,
    Matrix.vonNeumannEntropy_conj_of_conjTranspose_mul_self hW]

/-- Unitary invariance of `Matrix.vonNeumannEntropyTwo`: `H(U * ρ * Uᴴ) = H(ρ)` for
`U ∈ unitaryGroup n ℂ`. -/
theorem vonNeumannEntropyTwo_unitary_conj {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) (ρ : Matrix n n ℂ) :
    (U * ρ * Uᴴ).vonNeumannEntropyTwo = ρ.vonNeumannEntropyTwo :=
  vonNeumannEntropyTwo_conj_of_conjTranspose_mul_self (Matrix.mem_unitaryGroup_iff'.mp hU) ρ

/-- Invariance of `Matrix.vonNeumannEntropyTwo` under simultaneous index equivalence
`Matrix.reindex e e`. -/
theorem vonNeumannEntropyTwo_reindex {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (e : m ≃ n) (ρ : Matrix m m ℂ) :
    (ρ.reindex e e).vonNeumannEntropyTwo = ρ.vonNeumannEntropyTwo := by
  rw [Matrix.reindex_apply, Matrix.vonNeumannEntropyTwo_submatrix_equiv]

/-- Concavity of `Matrix.vonNeumannEntropyTwo` on the cone of positive semidefinite matrices. -/
theorem concaveOn_vonNeumannEntropyTwo {n : Type*} [Fintype n] [DecidableEq n] :
    ConcaveOn ℝ {ρ : Matrix n n ℂ | ρ.PosSemidef} Matrix.vonNeumannEntropyTwo := by
  have h := (Matrix.concaveOn_vonNeumannEntropy (n := n) (𝕜 := ℂ)).smul
    (inv_nonneg.mpr (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)))
  convert h using 1
  ext ρ
  rw [Matrix.vonNeumannEntropyTwo_def, div_eq_inv_mul, smul_eq_mul]

/-- Finite convex-combination concavity inequality for `Matrix.vonNeumannEntropyTwo`. -/
theorem sum_mul_vonNeumannEntropyTwo_le {ι n : Type*} [Fintype n] [DecidableEq n]
    (s : Finset ι) {p : ι → ℝ} {ρ : ι → Matrix n n ℂ}
    (hp : ∀ i ∈ s, 0 ≤ p i) (hp₁ : ∑ i ∈ s, p i = 1)
    (hρ : ∀ i ∈ s, (ρ i).PosSemidef) :
    ∑ i ∈ s, p i * (ρ i).vonNeumannEntropyTwo ≤
      (∑ i ∈ s, p i • ρ i).vonNeumannEntropyTwo := by
  have hdiv := div_le_div_of_nonneg_right (Matrix.sum_mul_vonNeumannEntropy_le s hp hp₁ hρ)
    (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  rw [Finset.sum_div, ← Matrix.vonNeumannEntropyTwo_def] at hdiv
  refine le_trans (Finset.sum_le_sum fun i _ ↦ le_of_eq ?_) hdiv
  rw [Matrix.vonNeumannEntropyTwo_def, mul_div_assoc']

/-- Kronecker product of positive semidefinite matrices is positive semidefinite. -/
theorem posSemidef_kronecker {m n : Type*} [Finite m] [Finite n]
    {A : Matrix m m ℂ} {B : Matrix n n ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : (A ⊗ₖ B).PosSemidef := by
  cases nonempty_fintype m
  cases nonempty_fintype n
  classical
  let em := Fintype.equivFin m
  let en := Fintype.equivFin n
  let e := (em.prodCongr en).trans finProdFinEquiv
  have hA' : (A.reindex em em).PosSemidef := by
    simpa [Matrix.reindex_apply] using hA.submatrix em.symm
  have hB' : (B.reindex en en).PosSemidef := by
    simpa [Matrix.reindex_apply] using hB.submatrix en.symm
  have hH := isHermitian_reindex_kronecker hA'.isHermitian hB'.isHermitian
  have hspec := sortedEigenvalues_reindex_kronecker_eq_decSort hA'.isHermitian hB'.isHermitian
  have hpsd_fin : (((A.reindex em em) ⊗ₖ (B.reindex en en)).reindex
      finProdFinEquiv finProdFinEquiv).PosSemidef := by
    rw [hH.posSemidef_iff_eigenvalues_nonneg]
    intro i
    let j := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin
      (Fintype.card m * Fintype.card n))))).symm i
    have hj : hH.eigenvalues i = sortedEigenvalues hH (finCongr (Fintype.card_fin _) j) := by
      rw [sortedEigenvalues_apply, show finCongr (Fintype.card_fin _).symm
        (finCongr (Fintype.card_fin _) j) = j by simp,
        ← Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hH, Equiv.apply_symm_apply]
    rw [Pi.zero_apply, hj, hspec]
    obtain ⟨σ, hσ⟩ := TauCeti.exists_perm_decSort ((fun p : Fin (Fintype.card m) ×
      Fin (Fintype.card n) ↦ sortedEigenvalues hA'.isHermitian p.1 *
        sortedEigenvalues hB'.isHermitian p.2) ∘ finProdFinEquiv.symm)
    rw [hσ]
    exact mul_nonneg (sortedEigenvalues_nonneg_of_posSemidef hA' _)
      (sortedEigenvalues_nonneg_of_posSemidef hB' _)
  have hre : (((A.reindex em em) ⊗ₖ (B.reindex en en)).reindex
      finProdFinEquiv finProdFinEquiv).submatrix e e = A ⊗ₖ B := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; simp [e, Matrix.reindex_apply]
  rw [← hre]
  exact hpsd_fin.submatrix e

/-- Kronecker product of density matrices is a density matrix. -/
theorem isDensityMatrix_kronecker {m n : Type*} [Fintype m] [Fintype n]
    {ρ : Matrix m m ℂ} {σ : Matrix n n ℂ}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) : (ρ ⊗ₖ σ).IsDensityMatrix :=
  Matrix.isDensityMatrix_iff.mpr ⟨posSemidef_kronecker hρ.posSemidef hσ.posSemidef,
    by rw [Matrix.trace_kronecker, hρ.trace, hσ.trace, mul_one]⟩

/-- Additivity of `Matrix.vonNeumannEntropyTwo` under Kronecker products of density matrices
(`main.tex:74`): `H(ρ ⊗ₖ σ) = H(ρ) + H(σ)`. -/
theorem vonNeumannEntropyTwo_kronecker {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {ρ : Matrix m m ℂ} {σ : Matrix n n ℂ}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    (ρ ⊗ₖ σ).vonNeumannEntropyTwo = ρ.vonNeumannEntropyTwo + σ.vonNeumannEntropyTwo := by
  let em := Fintype.equivFin m
  let en := Fintype.equivFin n
  let e := (em.prodCongr en).trans finProdFinEquiv
  have hρ' : (ρ.reindex em em).IsDensityMatrix :=
    (Matrix.isDensityMatrix_submatrix_equiv em.symm).mpr hρ
  have hσ' : (σ.reindex en en).IsDensityMatrix :=
    (Matrix.isDensityMatrix_submatrix_equiv en.symm).mpr hσ
  have hre : (ρ ⊗ₖ σ).reindex e e =
      ((ρ.reindex em em) ⊗ₖ (σ.reindex en en)).reindex finProdFinEquiv finProdFinEquiv := by
    ext; rfl
  rw [← vonNeumannEntropyTwo_reindex e (ρ ⊗ₖ σ), hre,
    ← vonNeumannEntropyTwo_reindex em ρ, ← vonNeumannEntropyTwo_reindex en σ,
    Matrix.vonNeumannEntropyTwo_def, Matrix.vonNeumannEntropyTwo_def,
    Matrix.vonNeumannEntropyTwo_def, ← add_div]
  congr 1
  have hH := isHermitian_reindex_kronecker hρ'.isHermitian hσ'.isHermitian
  rw [vonNeumannEntropy_eq_sum_sortedEigenvalues hH,
    vonNeumannEntropy_eq_sum_sortedEigenvalues hρ'.isHermitian,
    vonNeumannEntropy_eq_sum_sortedEigenvalues hσ'.isHermitian,
    sortedEigenvalues_reindex_kronecker_eq_decSort hρ'.isHermitian hσ'.isHermitian]
  let g : Fin (Fintype.card m * Fintype.card n) → ℝ :=
    (fun p : Fin (Fintype.card m) × Fin (Fintype.card n) ↦
      sortedEigenvalues hρ'.isHermitian p.1 * sortedEigenvalues hσ'.isHermitian p.2) ∘
        finProdFinEquiv.symm
  obtain ⟨π, hπ⟩ := TauCeti.exists_perm_decSort g
  have hperm : (∑ k, Real.negMulLog (TauCeti.decSort g k)) =
      ∑ i : Fin (Fintype.card m), ∑ j : Fin (Fintype.card n),
        Real.negMulLog (sortedEigenvalues hρ'.isHermitian i *
          sortedEigenvalues hσ'.isHermitian j) := by
    rw [hπ]
    simp only [Function.comp_apply]
    rw [Equiv.sum_comp π (fun x ↦ Real.negMulLog (g x)), ← finProdFinEquiv.sum_comp]
    simp [g, Fintype.sum_prod_type]
  rw [hperm]
  simp_rw [Real.negMulLog_mul, Finset.sum_add_distrib]
  have hsumρ : ∑ i : Fin (Fintype.card m), sortedEigenvalues hρ'.isHermitian i = 1 := by
    rw [sum_sortedEigenvalues_eq_re_trace, hρ'.re_trace]
  have hsumσ : ∑ j : Fin (Fintype.card n), sortedEigenvalues hσ'.isHermitian j = 1 := by
    rw [sum_sortedEigenvalues_eq_re_trace, hσ'.re_trace]
  have h1 : (∑ i : Fin (Fintype.card m), ∑ j : Fin (Fintype.card n),
      sortedEigenvalues hσ'.isHermitian j *
        Real.negMulLog (sortedEigenvalues hρ'.isHermitian i)) =
      ∑ i : Fin (Fintype.card m), Real.negMulLog (sortedEigenvalues hρ'.isHermitian i) :=
    Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.sum_mul, hsumσ, one_mul]
  have h2 : (∑ i : Fin (Fintype.card m), ∑ j : Fin (Fintype.card n),
      sortedEigenvalues hρ'.isHermitian i *
        Real.negMulLog (sortedEigenvalues hσ'.isHermitian j)) =
      ∑ j : Fin (Fintype.card n), Real.negMulLog (sortedEigenvalues hσ'.isHermitian j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.sum_mul, hsumρ, one_mul]
  rw [h1, h2]

/-- Direct channel evaluation preserves density matrices. -/
theorem isDensityMatrix_eval {a b e : Type*} [Fintype a] [DecidableEq a] [Fintype b] [Fintype e]
    (N : StinespringChannel a b e) {ρ : Matrix a a ℂ} (hρ : ρ.IsDensityMatrix) :
    (N.eval ρ).IsDensityMatrix := by
  rw [StinespringChannel.eval_def, Matrix.isDensityMatrix_iff]
  have hconj := hρ.conj_of_conjTranspose_mul_self N.isometry
  exact ⟨hconj.posSemidef.partialTraceRight, by rw [Matrix.trace_partialTraceRight, hconj.trace]⟩

/-- Complementary channel evaluation preserves density matrices. -/
theorem isDensityMatrix_comp {a b e : Type*} [Fintype a] [DecidableEq a] [Fintype b] [Fintype e]
    (N : StinespringChannel a b e) {ρ : Matrix a a ℂ} (hρ : ρ.IsDensityMatrix) :
    (N.comp ρ).IsDensityMatrix := by
  rw [StinespringChannel.comp_def, Matrix.isDensityMatrix_iff]
  have hconj := hρ.conj_of_conjTranspose_mul_self N.isometry
  exact ⟨hconj.posSemidef.partialTraceLeft, by rw [Matrix.trace_partialTraceLeft, hconj.trace]⟩

private lemma sum_six_mul {α β : Type*} [Fintype α] [Fintype β]
    (f g : α → β → β → ℂ) :
    (∑ x₁ : α, ∑ x₂ : α, ∑ a₁ : β, ∑ a₂ : β,
      (∑ a₁' : β, ∑ a₂' : β, f x₁ a₁' a₁ * g x₂ a₂' a₂)) =
      (∑ x₁ : α, ∑ a₁ : β, ∑ a₁' : β, f x₁ a₁' a₁) *
        (∑ x₂ : α, ∑ a₂ : β, ∑ a₂' : β, g x₂ a₂' a₂) := by
  symm
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
  trans (∑ a₁ : β, ∑ x₂ : α, ∑ a₁' : β, ∑ a₂ : β, ∑ a₂' : β, f x₁ a₁' a₁ * g x₂ a₂' a₂)
  · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- Tensor multiplicativity of direct Stinespring channel evaluation:
`N.tensorTwo.eval (ρ ⊗ₖ σ) = N.eval ρ ⊗ₖ N.eval σ`. -/
theorem tensorTwo_eval_kronecker {a b e : Type*} [Fintype a] [DecidableEq a]
    [Fintype b] [Fintype e] (N : StinespringChannel a b e)
    (ρ σ : Matrix a a ℂ) :
    N.tensorTwo.eval (ρ ⊗ₖ σ) = N.eval ρ ⊗ₖ N.eval σ := by
  ext ⟨b₁, b₂⟩ ⟨b₁', b₂'⟩
  simp only [StinespringChannel.eval_def, Matrix.partialTraceRight_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, tensorTwo_iso_apply,
    Fintype.sum_prod_type]
  trans (∑ e₁ : e, ∑ e₂ : e, ∑ a₁ : a, ∑ a₂ : a, ∑ a₁' : a, ∑ a₂' : a,
      (N.iso (b₁, e₁) a₁' * ρ a₁' a₁ * star (N.iso (b₁', e₁) a₁)) *
        (N.iso (b₂, e₂) a₂' * σ a₂' a₂ * star (N.iso (b₂', e₂) a₂)))
  · refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
    simp_rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [star_mul]; ring
  · rw [sum_six_mul]
    congr 1 <;>
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul ..).symm

/-- Tensor multiplicativity of complementary Stinespring channel evaluation:
`N.tensorTwo.comp (ρ ⊗ₖ σ) = N.comp ρ ⊗ₖ N.comp σ`. -/
theorem tensorTwo_comp_kronecker {a b e : Type*} [Fintype a] [DecidableEq a]
    [Fintype b] [Fintype e] (N : StinespringChannel a b e)
    (ρ σ : Matrix a a ℂ) :
    N.tensorTwo.comp (ρ ⊗ₖ σ) = N.comp ρ ⊗ₖ N.comp σ := by
  ext ⟨e₁, e₂⟩ ⟨e₁', e₂'⟩
  simp only [StinespringChannel.comp_def, Matrix.partialTraceLeft_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, tensorTwo_iso_apply,
    Fintype.sum_prod_type]
  trans (∑ b₁ : b, ∑ b₂ : b, ∑ a₁ : a, ∑ a₂ : a, ∑ a₁' : a, ∑ a₂' : a,
      (N.iso (b₁, e₁) a₁' * ρ a₁' a₁ * star (N.iso (b₁, e₁') a₁)) *
        (N.iso (b₂, e₂) a₂' * σ a₂' a₂ * star (N.iso (b₂, e₂') a₂)))
  · refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
    simp_rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [star_mul]; ring
  · rw [sum_six_mul]
    congr 1 <;>
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul ..).symm

private lemma bddAbove_coherentInfo_set {a b e : Type*} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e]
    (N : StinespringChannel a b e) :
    BddAbove {r : ℝ | ∃ ρ : Matrix a a ℂ, ρ.IsDensityMatrix ∧
      r = (N.eval ρ).vonNeumannEntropyTwo - (N.comp ρ).vonNeumannEntropyTwo} := by
  refine ⟨Real.log (Fintype.card b) / Real.log 2, ?_⟩
  rintro r ⟨ρ, hρ, rfl⟩
  have heval := (isDensityMatrix_eval N hρ).vonNeumannEntropyTwo_le_log_card
  have hcomp := (isDensityMatrix_comp N hρ).vonNeumannEntropyTwo_nonneg
  linarith

private lemma nonempty_coherentInfo_set {a b e : Type*} [Fintype a] [DecidableEq a] [Nonempty a]
    [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e]
    (N : StinespringChannel a b e) :
    {r : ℝ | ∃ ρ : Matrix a a ℂ, ρ.IsDensityMatrix ∧
      r = (N.eval ρ).vonNeumannEntropyTwo - (N.comp ρ).vonNeumannEntropyTwo}.Nonempty :=
  ⟨_, (Fintype.card a : ℝ)⁻¹ • (1 : Matrix a a ℂ), Matrix.isDensityMatrix_inv_card_smul_one, rfl⟩

/-- Any density matrix `ρ` yields a lower bound `H(N(ρ)) - H(N^c(ρ)) ≤ coherentInfo N`. -/
theorem le_coherentInfo {a b e : Type*} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e]
    (N : StinespringChannel a b e) {ρ : Matrix a a ℂ} (hρ : ρ.IsDensityMatrix) :
    (N.eval ρ).vonNeumannEntropyTwo - (N.comp ρ).vonNeumannEntropyTwo ≤ coherentInfo N := by
  rw [coherentInfo_def]
  exact le_csSup (bddAbove_coherentInfo_set N) ⟨ρ, hρ, rfl⟩

/-- Upper-bound criterion for `coherentInfo N` when the input space is nonempty. -/
theorem coherentInfo_le {a b e : Type*} [Fintype a] [DecidableEq a] [Nonempty a]
    [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e]
    (N : StinespringChannel a b e) {c : ℝ}
    (hc : ∀ ρ : Matrix a a ℂ, ρ.IsDensityMatrix →
      (N.eval ρ).vonNeumannEntropyTwo - (N.comp ρ).vonNeumannEntropyTwo ≤ c) :
    coherentInfo N ≤ c := by
  rw [coherentInfo_def]
  refine csSup_le (nonempty_coherentInfo_set N) ?_
  rintro r ⟨ρ, hρ, rfl⟩
  exact hc ρ hρ

/-- Two-letter superadditivity of coherent information (`main.tex:74`):
`2 * I^{(coh)}(N) ≤ I^{(coh)}(N^{⊗ 2})`. -/
theorem coherentInfo_tensorTwo_ge {a b e : Type*} [Fintype a] [DecidableEq a] [Nonempty a]
    [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e]
    (N : StinespringChannel a b e) :
    2 * coherentInfo N ≤ coherentInfo N.tensorTwo := by
  suffices h : coherentInfo N ≤ coherentInfo N.tensorTwo / 2 by linarith
  refine coherentInfo_le N fun ρ hρ ↦ ?_
  have hle := le_coherentInfo N.tensorTwo (isDensityMatrix_kronecker hρ hρ)
  rw [tensorTwo_eval_kronecker, tensorTwo_comp_kronecker,
    vonNeumannEntropyTwo_kronecker (isDensityMatrix_eval N hρ) (isDensityMatrix_eval N hρ),
    vonNeumannEntropyTwo_kronecker (isDensityMatrix_comp N hρ) (isDensityMatrix_comp N hρ)] at hle
  linarith

end QuantumEntropyAndChannels

end Papers.arxiv_2410_18254
