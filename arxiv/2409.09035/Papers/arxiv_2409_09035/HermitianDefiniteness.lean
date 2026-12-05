module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Oskar Kędzierski, "The Reverse Order Law and the Riccati Equation", arXiv:2409.09035 (v1),
https://arxiv.org/abs/2409.09035. Original paper copyright (c) 2024 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv-2409.09035/README.md. -/

public import Papers.arxiv_2409_09035.Uniqueness

/-!
# Hermitian and Definiteness Characterizations of Riccati Solutions

Formalizes the Hermitian, positive-definite, and negative-definite characterizations in Section 7
(`unique.tex:29`, repaired) of Oskar Kędzierski, *The Reverse Order Law and the Riccati Equation*
(`arXiv:2409.09035v1`, <https://arxiv.org/abs/2409.09035>):

1. **Positive-semidefinite Hermitian/definiteness characterizations**:
   `isHermitian_riccati_of_eq_U`, `posDef_riccati_iff_of_eq_U`, and `negDef_riccati_iff_of_eq_U`
   proving that when `W` is positive semidefinite (`D.V = D.U`) and `Y` is Hermitian, `X` is
   Hermitian iff `M` is Hermitian, and `X` is positive (resp. negative) definite iff
   `M = diagonal (i < W.rank)` (resp. `M = -diagonal (i < W.rank)`) and `Y` is positive (resp.
   negative) definite on `ker W`.
2. **Counterexample to unguarded Hermitian/definiteness remark (`unique.tex:29`)**:
   `uniqueness_hermitian_erratum_counterexample`.

## Source correspondence

- `unique.tex` (`arXiv:2409.09035v1`, Section *Uniqueness of
  Solutions*):
  - Hermitian / positive-definite remark (`unique.tex:29`, repaired):
    `isHermitian_riccati_of_eq_U`, `posDef_riccati_iff_of_eq_U`,
    `negDef_riccati_iff_of_eq_U`, `uniqueness_hermitian_erratum_counterexample`.

## Formalization notes

- Statement discrepancy in `unique.tex:29` (`arXiv:2409.09035v1`): for general Hermitian `W`,
  choosing Hermitian `Y` alone does not make `X` Hermitian when `M` is a non-Hermitian involution
  on a repeated singular-value block; and when `W` has negative eigenvalues, neither does
  `M = diag(I_r, 0)` make `X` positive definite nor is the positive-definite solution unique when
  `+s` and `-s` both occur as eigenvalues of `W` (`uniqueness_hermitian_erratum_counterexample`).
  Under positive-semidefinite `W` (`D.V = D.U`), Hermitian `X` corresponds to Hermitian `M` and
  `X.PosDef` (resp. `(-X).PosDef`) holds iff `M = diag(I_r, 0)` (resp. `-diag(I_r, 0)`) and `Y` is
  positive (resp. negative) definite on `ker W` (`posDef_riccati_iff_of_eq_U`,
  `negDef_riccati_iff_of_eq_U`).
-/

@[expose] public section

open scoped ComplexOrder Matrix
open Matrix

namespace Papers.arxiv_2409_09035

/-! ### 1. Hermitian and Positive/Negative-Definite Characterizations (`unique.tex:29`) -/

section HermitianDefiniteness

variable {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}

private lemma posDef_unitary_conj_iff {U A : Matrix (Fin m) (Fin m) 𝕜}
    (hU : U ∈ unitaryGroup (Fin m) 𝕜) :
    (U * A * Uᴴ).PosDef ↔ A.PosDef := by
  have hunit : IsUnit U :=
    ⟨⟨U, Uᴴ, by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU,
      by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU⟩, rfl⟩
  simpa only [star_eq_conjTranspose] using Matrix.IsUnit.posDef_star_right_conjugate_iff hunit

private lemma comm_diagonal_sigma_of_isRiccatiBlockDiag
    {D : UnitarySVD 𝕜 m m} {W M : Matrix (Fin m) (Fin m) 𝕜}
    (hM : IsRiccatiBlockDiag D W M) (f : ℝ → 𝕜) :
    (diagonal fun k : Fin m ↦ f (D.σ ⟨k.1, by omega⟩)) * M =
      M * diagonal fun k : Fin m ↦ f (D.σ ⟨k.1, by omega⟩) := by
  ext i j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hi : i.1 < W.rank <;> by_cases hj : j.1 < W.rank
  · by_cases hs : D.σ ⟨i.1, by omega⟩ = D.σ ⟨j.1, by omega⟩
    · rw [hs, mul_comm]
    · have h0 := hM.2.1 ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ hs
      have h0' : M i j = 0 := by
        simpa only [show Fin.castLE (min_le_left m m) ⟨i.1, by omega⟩ = i from Fin.ext rfl,
          show Fin.castLE (min_le_left m m) ⟨j.1, by omega⟩ = j from Fin.ext rfl] using h0
      simp [h0']
  · simp [hM.1 i j (Or.inr (not_lt.mp hj))]
  · simp [hM.1 i j (Or.inl (not_lt.mp hi))]
  · simp [hM.1 i j (Or.inl (not_lt.mp hi))]

private lemma pinvSigmaMatrix_eq_diagonal_square (D : UnitarySVD 𝕜 m m) :
    D.pinvSigmaMatrix = diagonal fun k : Fin m ↦ (((D.σ ⟨k.1, by omega⟩)⁻¹ : ℝ) : 𝕜) := by
  ext a b
  rw [UnitarySVD.pinvSigmaMatrix_apply, diagonal_apply]
  by_cases hab : a = b
  · subst hab
    rw [dite_eq_left rfl, ite_eq_left rfl, RCLike.ofReal_inv]
  · have hval : a.1 ≠ b.1 := fun h ↦ hab (Fin.ext h)
    rw [dite_eq_right hval, ite_eq_right hab]

/-- For a positive-semidefinite matrix `W` with unitary SVD `D` satisfying `D.V = D.U`, a Riccati
solution `X = D.U * D.pinvSigmaMatrix * M * D.Uᴴ + (1 - W.pinv * W) * Y * (1 - W * W.pinv)` with
`IsRiccatiBlockDiag D W M` and Hermitian `Y` is Hermitian if and only if `M` is Hermitian. -/
theorem isHermitian_riccati_of_eq_U
    {D : UnitarySVD 𝕜 m m} {W : Matrix (Fin m) (Fin m) 𝕜} (hD : D.IsUnitarySVD W)
    (hVU : D.V = D.U) {M Y : Matrix (Fin m) (Fin m) 𝕜}
    (hM : IsRiccatiBlockDiag D W M) (hY : Y.IsHermitian) :
    (D.V * D.pinvSigmaMatrix * M * D.Uᴴ + (1 - W.pinv * W) * Y * (1 - W * W.pinv)).IsHermitian ↔
      M.IsHermitian := by
  have hPW : W.pinv * W = W * W.pinv := by
    rw [hD.pinv_mul_eq, hD.mul_pinv_eq, hVU, hD.pinvSigmaMatrix_mul_sigmaMatrix_eq,
      hD.sigmaMatrix_mul_pinvSigmaMatrix_eq]
  let P := 1 - W.pinv * W
  have hPH : P.IsHermitian := isHermitian_one_sub_pinv_mul W
  have hPYP_herm : (P * Y * P).IsHermitian := by
    rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, hPH.eq, hY.eq, Matrix.mul_assoc]
  have hZ_eq : (1 - W.pinv * W) * Y * (1 - W * W.pinv) = P * Y * P := by dsimp [P]; rw [hPW]
  rw [hZ_eq, hVU]
  have hS_pinv_herm : D.pinvSigmaMatrix.IsHermitian := by
    rw [pinvSigmaMatrix_eq_diagonal_square]
    exact isHermitian_diagonal_iff.mpr fun k ↦ RCLike.conj_ofReal _
  have hcomm_pinv : ∀ {N : Matrix (Fin m) (Fin m) 𝕜}, IsRiccatiBlockDiag D W N →
      D.pinvSigmaMatrix * N = N * D.pinvSigmaMatrix := fun hN ↦ by
    rw [pinvSigmaMatrix_eq_diagonal_square]
    exact comm_diagonal_sigma_of_isRiccatiBlockDiag hN (fun r ↦ ((r⁻¹ : ℝ) : 𝕜))
  constructor
  · intro hXH
    have hMH_block : IsRiccatiBlockDiag D W Mᴴ := by
      rw [isRiccatiBlockDiag_iff]
      refine ⟨fun i j hij ↦ ?_, fun i j hne ↦ ?_, ?_⟩
      · rw [conjTranspose_apply]
        exact star_eq_zero.mpr (hM.1 j i hij.symm)
      · rw [conjTranspose_apply]
        exact star_eq_zero.mpr (hM.2.1 j i hne.symm)
      · have hct := congrArg Matrix.conjTranspose hM.2.2
        rw [conjTranspose_mul, isHermitian_diagonal_iff.mpr (fun i ↦ by
          by_cases hi : i.1 < W.rank <;> simp [hi])] at hct
        exact hct
    have hXH_eq : (D.U * D.pinvSigmaMatrix * M * D.Uᴴ + P * Y * P)ᴴ =
        D.U * D.pinvSigmaMatrix * Mᴴ * D.Uᴴ + P * Y * P := by
      rw [conjTranspose_add, hPYP_herm.eq]
      congr 1
      calc (D.U * D.pinvSigmaMatrix * M * D.Uᴴ)ᴴ
          = D.U * (Mᴴ * D.pinvSigmaMatrixᴴ) * D.Uᴴ := by
              rw [conjTranspose_mul, Matrix.conjTranspose_conjTranspose, conjTranspose_mul,
                conjTranspose_mul]
              simp only [Matrix.mul_assoc]
        _ = D.U * D.pinvSigmaMatrix * Mᴴ * D.Uᴴ := by
              rw [hS_pinv_herm.eq, ← hcomm_pinv hMH_block]
              simp only [Matrix.mul_assoc]
    have heq : D.V * D.pinvSigmaMatrix * Mᴴ * D.Uᴴ + (1 - W.pinv * W) * Y * (1 - W * W.pinv) =
        D.V * D.pinvSigmaMatrix * M * D.Uᴴ + (1 - W.pinv * W) * Y * (1 - W * W.pinv) := by
      rw [hZ_eq, hVU, ← hXH_eq, hXH.eq]
    exact (riccati_soln_unique hD hMH_block hM heq).1
  · intro hMH
    rw [IsHermitian, conjTranspose_add, hPYP_herm.eq]
    congr 1
    calc (D.U * D.pinvSigmaMatrix * M * D.Uᴴ)ᴴ
        = D.U * (Mᴴ * D.pinvSigmaMatrixᴴ) * D.Uᴴ := by
            rw [conjTranspose_mul, Matrix.conjTranspose_conjTranspose, conjTranspose_mul,
              conjTranspose_mul]
            simp only [Matrix.mul_assoc]
      _ = D.U * D.pinvSigmaMatrix * M * D.Uᴴ := by
            rw [hMH.eq, hS_pinv_herm.eq, ← hcomm_pinv hM]
            simp only [Matrix.mul_assoc]

private lemma riccati_conj_eq_of_eq_U
    {D : UnitarySVD 𝕜 m m} {W : Matrix (Fin m) (Fin m) 𝕜} (hD : D.IsUnitarySVD W)
    (hVU : D.V = D.U) (M Y : Matrix (Fin m) (Fin m) 𝕜) :
    let J : Matrix (Fin m) (Fin m) 𝕜 := diagonal fun i ↦ if i.1 < W.rank then (1 : 𝕜) else 0
    let P₀ : Matrix (Fin m) (Fin m) 𝕜 := 1 - J
    D.V * D.pinvSigmaMatrix * M * D.Uᴴ + (1 - W.pinv * W) * Y * (1 - W * W.pinv) =
      D.U * (D.pinvSigmaMatrix * M + P₀ * (D.Uᴴ * Y * D.U) * P₀) * D.Uᴴ := by
  intro J P₀
  have hP₁ : 1 - W.pinv * W = D.U * P₀ * D.Uᴴ := by
    rw [hD.one_sub_pinv_mul_eq, hVU, hD.pinvSigmaMatrix_mul_sigmaMatrix_eq]
  have hP₂ : 1 - W * W.pinv = D.U * P₀ * D.Uᴴ := by
    rw [hD.one_sub_mul_pinv_eq, hD.sigmaMatrix_mul_pinvSigmaMatrix_eq]
  rw [hVU, hP₁, hP₂]
  have hPYP : (D.U * P₀ * D.Uᴴ) * Y * (D.U * P₀ * D.Uᴴ) =
      D.U * (P₀ * (D.Uᴴ * Y * D.U) * P₀) * D.Uᴴ := by
    simp only [Matrix.mul_assoc]
  rw [hPYP]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]

private lemma ker_iff_conjTranspose_U_lt_rank
    {D : UnitarySVD 𝕜 m m} {W : Matrix (Fin m) (Fin m) 𝕜} (hD : D.IsUnitarySVD W)
    (hVU : D.V = D.U) (v : Fin m → 𝕜) :
    W *ᵥ v = 0 ↔ ∀ i : Fin m, i.1 < W.rank → (D.Uᴴ *ᵥ v) i = 0 := by
  have hWeq : W = D.U * (diagonal fun k : Fin m ↦ (D.σ ⟨k.1, by omega⟩ : 𝕜)) * D.Uᴴ := by
    rw [hD.eq_eval, UnitarySVD.eval_def, hVU]
    congr 2; ext a b; rw [UnitarySVD.sigmaMatrix_apply, diagonal_apply]
    by_cases hab : a = b
    · subst hab; simp
    · rw [dite_eq_right (fun h ↦ hab (Fin.ext h)), ite_eq_right hab]
  constructor
  · intro hv i hi
    have h1 := congrArg (D.Uᴴ *ᵥ ·) hv
    have hmul_eq : D.Uᴴ *ᵥ (W *ᵥ v) =
        (diagonal fun k : Fin m ↦ (D.σ ⟨k.1, by omega⟩ : 𝕜)) *ᵥ (D.Uᴴ *ᵥ v) := by
      rw [hWeq, mulVec_mulVec]
      have hassoc :
          D.Uᴴ * (D.U * (diagonal fun k : Fin m ↦ (D.σ ⟨k.1, by omega⟩ : 𝕜)) * D.Uᴴ) =
            (diagonal fun k : Fin m ↦ (D.σ ⟨k.1, by omega⟩ : 𝕜)) * D.Uᴴ := by
        calc D.Uᴴ * (D.U * (diagonal fun k : Fin m ↦ (D.σ ⟨k.1, by omega⟩ : 𝕜)) * D.Uᴴ)
            = (D.Uᴴ * D.U) * (diagonal fun k : Fin m ↦ (D.σ ⟨k.1, by omega⟩ : 𝕜)) * D.Uᴴ := by
                simp only [Matrix.mul_assoc]
          _ = (diagonal fun k : Fin m ↦ (D.σ ⟨k.1, by omega⟩ : 𝕜)) * D.Uᴴ := by
                rw [hD.conjTranspose_mul_left, Matrix.one_mul]
      rw [hassoc, ← mulVec_mulVec]
    rw [hmul_eq, mulVec_zero] at h1
    have hi_eq := congrFun h1 i
    rw [Matrix.mulVec_diagonal, Pi.zero_apply] at hi_eq
    have hpos : 0 < D.σ ⟨i.1, by omega⟩ := (hD.sigma_pos_iff_lt_rank ⟨i.1, by omega⟩).mpr hi
    have hne : (D.σ ⟨i.1, by omega⟩ : 𝕜) ≠ 0 := by exact_mod_cast ne_of_gt hpos
    exact (mul_eq_zero.mp hi_eq).resolve_left hne
  · intro hv
    have hdiag0 : (diagonal fun k : Fin m ↦ (D.σ ⟨k.1, by omega⟩ : 𝕜)) *ᵥ (D.Uᴴ *ᵥ v) = 0 := by
      ext i; rw [Matrix.mulVec_diagonal, Pi.zero_apply]
      by_cases hi : i.1 < W.rank
      · rw [hv i hi, mul_zero]
      · have h0 : D.σ ⟨i.1, by omega⟩ = 0 := by
          have hnn := hD.2.2.1 ⟨i.1, by omega⟩
          have hnp : ¬ 0 < D.σ ⟨i.1, by omega⟩ :=
            fun hp ↦ hi ((hD.sigma_pos_iff_lt_rank ⟨i.1, by omega⟩).mp hp)
          linarith
        simp [h0]
    rw [hWeq, Matrix.mul_assoc D.U, ← mulVec_mulVec, ← mulVec_mulVec, hdiag0, mulVec_zero]

private lemma posDef_riccati_mp_of_eq_U
    {D : UnitarySVD 𝕜 m m} {W : Matrix (Fin m) (Fin m) 𝕜} (hD : D.IsUnitarySVD W)
    (hVU : D.V = D.U) {M Y : Matrix (Fin m) (Fin m) 𝕜} (hM : IsRiccatiBlockDiag D W M)
    (hX_pos :
      (D.V * D.pinvSigmaMatrix * M * D.Uᴴ + (1 - W.pinv * W) * Y * (1 - W * W.pinv)).PosDef) :
    M = (diagonal fun i : Fin m ↦ if i.1 < W.rank then (1 : 𝕜) else 0) ∧
      (∀ v : Fin m → 𝕜, W *ᵥ v = 0 → v ≠ 0 → 0 < RCLike.re (star v ⬝ᵥ (Y *ᵥ v))) := by
  let J : Matrix (Fin m) (Fin m) 𝕜 := diagonal fun i ↦ if i.1 < W.rank then (1 : 𝕜) else 0
  let P₀ : Matrix (Fin m) (Fin m) 𝕜 := 1 - J
  let Y' : Matrix (Fin m) (Fin m) 𝕜 := D.Uᴴ * Y * D.U
  have hX_conj := riccati_conj_eq_of_eq_U hD hVU M Y
  have hB_pos : (D.pinvSigmaMatrix * M + P₀ * Y' * P₀).PosDef :=
    (posDef_unitary_conj_iff hD.1).mp (hX_conj ▸ hX_pos)
  have hM_eq : M = J := by
    have hJM_zero : ∀ x : Fin m → 𝕜, (J - M) *ᵥ x = 0 := by
      intro x; by_contra hne
      let u : Fin m → 𝕜 := (J - M) *ᵥ x
      have hu_supp : ∀ i : Fin m, ¬ i.1 < W.rank → u i = 0 := by
        intro i hi; dsimp only [u]
        rw [sub_mulVec, Pi.sub_apply, Matrix.mulVec_diagonal, Matrix.mulVec, dotProduct]
        have hJ0 : (if i.1 < W.rank then (1 : 𝕜) else 0) * x i = 0 := by simp [hi]
        have hM0 : ∑ j : Fin m, M i j * x j = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by rw [hM.1 i j (Or.inl (not_lt.mp hi)), zero_mul]
        rw [hJ0, hM0, sub_self]
      have hP₀u : P₀ *ᵥ u = 0 := by
        ext i; dsimp only [P₀, J]
        rw [sub_mulVec, one_mulVec, Pi.sub_apply, Matrix.mulVec_diagonal, Pi.zero_apply]
        by_cases hi : i.1 < W.rank <;> simp [hi, hu_supp]
      have hMu : M *ᵥ u = -u := by
        dsimp only [u]; rw [mulVec_mulVec, Matrix.mul_sub, hM.2.2]
        have hMJ : M * J = M := by
          ext i j; rw [Matrix.mul_diagonal]
          by_cases hj : j.1 < W.rank
          · simp [hj]
          · simp [hj, hM.1 i j (Or.inr (not_lt.mp hj))]
        have hsub : M * J - J = -(J - M) := by rw [hMJ]; abel
        rw [hsub, neg_mulVec]
      have hBu : (D.pinvSigmaMatrix * M + P₀ * Y' * P₀) *ᵥ u = -(D.pinvSigmaMatrix *ᵥ u) := by
        rw [add_mulVec, ← mulVec_mulVec u D.pinvSigmaMatrix M, hMu, mulVec_neg,
          ← mulVec_mulVec u (P₀ * Y') P₀, hP₀u, mulVec_zero, add_zero]
      have hpos_u := hB_pos.re_dotProduct_pos hne
      rw [hBu, dotProduct_neg, map_neg, neg_pos] at hpos_u
      have hnonneg : 0 ≤ RCLike.re (star u ⬝ᵥ (D.pinvSigmaMatrix *ᵥ u)) := by
        rw [pinvSigmaMatrix_eq_diagonal_square, dotProduct]; simp_rw [Matrix.mulVec_diagonal]
        rw [map_sum]; refine Finset.sum_nonneg fun i _ ↦ ?_
        have hσ_nn : 0 ≤ (D.σ ⟨i.1, by omega⟩)⁻¹ := inv_nonneg.mpr (hD.2.2.1 ⟨i.1, by omega⟩)
        have hre_eq : RCLike.re (star (u i) * ((((D.σ ⟨i.1, by omega⟩)⁻¹ : ℝ) : 𝕜) * u i)) =
            (D.σ ⟨i.1, by omega⟩)⁻¹ * ‖u i‖ ^ 2 := by
          have h1 : star (u i) * ((((D.σ ⟨i.1, by omega⟩)⁻¹ : ℝ) : 𝕜) * u i) =
              (((D.σ ⟨i.1, by omega⟩)⁻¹ : ℝ) : 𝕜) * ((starRingEnd 𝕜) (u i) * u i) := by
            rw [starRingEnd_apply]; ring
          rw [h1, RCLike.conj_mul, ← RCLike.ofReal_pow, ← RCLike.ofReal_mul, RCLike.ofReal_re]
        rw [Pi.star_apply, hre_eq]; exact mul_nonneg hσ_nn (sq_nonneg _)
      linarith
    ext i j
    have hcol := congrFun (hJM_zero (Pi.single j 1)) i
    rw [mulVec_single_one, col_apply, Matrix.sub_apply, Pi.zero_apply, sub_eq_zero] at hcol
    exact hcol.symm
  refine ⟨hM_eq, fun v hv hv_ne ↦ ?_⟩
  let w : Fin m → 𝕜 := D.Uᴴ *ᵥ v
  have hw_ne : w ≠ 0 := by
    intro hw; apply hv_ne
    calc v = (D.U * D.Uᴴ) *ᵥ v := by rw [hD.mul_conjTranspose_left, one_mulVec]
      _ = D.U *ᵥ w := (mulVec_mulVec v D.U D.Uᴴ).symm
      _ = 0 := by rw [hw, mulVec_zero]
  have hw0 : ∀ i : Fin m, i.1 < W.rank → w i = 0 := (ker_iff_conjTranspose_U_lt_rank hD hVU v).mp hv
  have hP₀w : P₀ *ᵥ w = w := by
    ext i; dsimp only [P₀, J]
    rw [sub_mulVec, one_mulVec, Pi.sub_apply, Matrix.mulVec_diagonal]
    by_cases hi : i.1 < W.rank <;> simp [hi, hw0]
  have hMw : (D.pinvSigmaMatrix * M) *ᵥ w = 0 := by
    rw [hM_eq, pinvSigmaMatrix_eq_diagonal_square, Matrix.diagonal_mul_diagonal]
    ext i; rw [Matrix.mulVec_diagonal, Pi.zero_apply]
    by_cases hi : i.1 < W.rank <;> simp [hi, hw0]
  have hBw : (D.pinvSigmaMatrix * M + P₀ * Y' * P₀) *ᵥ w = P₀ *ᵥ (Y' *ᵥ w) := by
    rw [add_mulVec, hMw, zero_add, ← mulVec_mulVec w (P₀ * Y') P₀, hP₀w, ← mulVec_mulVec w P₀ Y']
  have hdot_eq : star w ⬝ᵥ (P₀ *ᵥ (Y' *ᵥ w)) = star v ⬝ᵥ (Y *ᵥ v) := by
    have hP₀H : P₀.IsHermitian := by
      dsimp only [P₀, J]
      refine isHermitian_one.sub (isHermitian_diagonal_iff.mpr fun i ↦ ?_)
      by_cases hi : i.1 < W.rank <;> simp [hi]
    have hUw : D.U *ᵥ w = v := by
      dsimp only [w]; rw [mulVec_mulVec, hD.mul_conjTranspose_left, one_mulVec]
    have hstarP : star w ⬝ᵥ (P₀ *ᵥ (Y' *ᵥ w)) = star (P₀ *ᵥ w) ⬝ᵥ (Y' *ᵥ w) := by
      rw [star_mulVec P₀ w, hP₀H.eq, ← dotProduct_mulVec (star w) P₀ (Y' *ᵥ w)]
    have hstarU : star w ⬝ᵥ (D.Uᴴ *ᵥ (Y *ᵥ (D.U *ᵥ w))) =
        star (D.U *ᵥ w) ⬝ᵥ (Y *ᵥ (D.U *ᵥ w)) := by
      rw [star_mulVec D.U w, ← dotProduct_mulVec (star w) D.Uᴴ (Y *ᵥ (D.U *ᵥ w))]
    calc star w ⬝ᵥ (P₀ *ᵥ (Y' *ᵥ w))
        = star (P₀ *ᵥ w) ⬝ᵥ (Y' *ᵥ w) := hstarP
      _ = star w ⬝ᵥ (D.Uᴴ *ᵥ (Y *ᵥ (D.U *ᵥ w))) := by
            rw [hP₀w]; dsimp only [Y']
            rw [← mulVec_mulVec w (D.Uᴴ * Y) D.U, ← mulVec_mulVec (D.U *ᵥ w) D.Uᴴ Y]
      _ = star (D.U *ᵥ w) ⬝ᵥ (Y *ᵥ (D.U *ᵥ w)) := hstarU
      _ = star v ⬝ᵥ (Y *ᵥ v) := by rw [hUw]
  have hp := hB_pos.re_dotProduct_pos hw_ne
  rwa [hBw, hdot_eq] at hp

private lemma posDef_riccati_mpr_of_eq_U
    {D : UnitarySVD 𝕜 m m} {W : Matrix (Fin m) (Fin m) 𝕜} (hD : D.IsUnitarySVD W)
    (hVU : D.V = D.U) {Y : Matrix (Fin m) (Fin m) 𝕜} (hY : Y.IsHermitian)
    (hY_pos : ∀ v : Fin m → 𝕜, W *ᵥ v = 0 → v ≠ 0 → 0 < RCLike.re (star v ⬝ᵥ (Y *ᵥ v))) :
    (D.V * D.pinvSigmaMatrix *
        (diagonal fun i : Fin m ↦ if i.1 < W.rank then (1 : 𝕜) else 0) * D.Uᴴ +
      (1 - W.pinv * W) * Y * (1 - W * W.pinv)).PosDef := by
  let J : Matrix (Fin m) (Fin m) 𝕜 := diagonal fun i ↦ if i.1 < W.rank then (1 : 𝕜) else 0
  let P₀ : Matrix (Fin m) (Fin m) 𝕜 := 1 - J
  let Y' : Matrix (Fin m) (Fin m) 𝕜 := D.Uᴴ * Y * D.U
  rw [riccati_conj_eq_of_eq_U hD hVU J Y, posDef_unitary_conj_iff hD.1]
  have hJH : J.IsHermitian := isHermitian_diagonal_iff.mpr fun i ↦ by
    by_cases hi : i.1 < W.rank <;> simp [hi]
  have hP₀H : P₀.IsHermitian := isHermitian_one.sub hJH
  have hY'H : Y'.IsHermitian := by
    dsimp only [Y']
    rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hY.eq, Matrix.mul_assoc]
  have hBH : (D.pinvSigmaMatrix * J + P₀ * Y' * P₀).IsHermitian := by
    rw [pinvSigmaMatrix_eq_diagonal_square, Matrix.diagonal_mul_diagonal]
    refine (isHermitian_diagonal_iff.mpr fun i ↦ ?_).add ?_
    · by_cases hi : i.1 < W.rank
      · simp only [hi, ↓reduceIte, mul_one]; exact RCLike.conj_ofReal _
      · simp [hi]
    · rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, hP₀H.eq, hY'H.eq]
      dsimp only [Y']; simp only [Matrix.mul_assoc]
  refine posDef_iff_dotProduct_mulVec.mpr ⟨hBH, fun w hw_ne ↦ ?_⟩
  let w₂ : Fin m → 𝕜 := P₀ *ᵥ w
  have hdot_split :
      star w ⬝ᵥ ((D.pinvSigmaMatrix * J + P₀ * Y' * P₀) *ᵥ w) =
        star w ⬝ᵥ ((D.pinvSigmaMatrix * J) *ᵥ w) + star w₂ ⬝ᵥ (Y' *ᵥ w₂) := by
    rw [add_mulVec, dotProduct_add]; congr 1
    calc star w ⬝ᵥ ((P₀ * Y' * P₀) *ᵥ w)
        = star w ⬝ᵥ (P₀ *ᵥ (Y' *ᵥ w₂)) := by
            dsimp only [w₂]
            rw [← mulVec_mulVec w (P₀ * Y') P₀, ← mulVec_mulVec (P₀ *ᵥ w) P₀ Y']
      _ = star (P₀ *ᵥ w) ⬝ᵥ (Y' *ᵥ w₂) := by
            rw [star_mulVec P₀ w, hP₀H.eq, ← dotProduct_mulVec (star w) P₀ (Y' *ᵥ w₂)]
      _ = star w₂ ⬝ᵥ (Y' *ᵥ w₂) := rfl
  have hterm1_re :
      RCLike.re (star w ⬝ᵥ ((D.pinvSigmaMatrix * J) *ᵥ w)) =
        ∑ i : Fin m, if i.1 < W.rank then (D.σ ⟨i.1, by omega⟩)⁻¹ * ‖w i‖ ^ 2 else 0 := by
    rw [pinvSigmaMatrix_eq_diagonal_square, Matrix.diagonal_mul_diagonal, dotProduct]
    simp_rw [Matrix.mulVec_diagonal]; rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i.1 < W.rank
    · simp only [hi, ↓reduceIte, mul_one, Pi.star_apply]
      have h1 : star (w i) * ((((D.σ ⟨i.1, by omega⟩)⁻¹ : ℝ) : 𝕜) * w i) =
          (((D.σ ⟨i.1, by omega⟩)⁻¹ : ℝ) : 𝕜) * ((starRingEnd 𝕜) (w i) * w i) := by
        rw [starRingEnd_apply]; ring
      rw [h1, RCLike.conj_mul, ← RCLike.ofReal_pow, ← RCLike.ofReal_mul, RCLike.ofReal_re]
    · simp [hi]
  have hterm1_nn : 0 ≤ RCLike.re (star w ⬝ᵥ ((D.pinvSigmaMatrix * J) *ᵥ w)) := by
    rw [hterm1_re]; refine Finset.sum_nonneg fun i _ ↦ ?_
    by_cases hi : i.1 < W.rank
    · simp only [hi, ↓reduceIte]
      exact mul_nonneg (inv_nonneg.mpr (hD.2.2.1 ⟨i.1, by omega⟩)) (sq_nonneg _)
    · simp [hi]
  have hre_pos : 0 < RCLike.re (star w ⬝ᵥ ((D.pinvSigmaMatrix * J + P₀ * Y' * P₀) *ᵥ w)) := by
    rw [hdot_split, map_add]
    by_cases hw₂ : w₂ = 0
    · rw [hw₂, star_zero, zero_dotProduct, map_zero, add_zero, hterm1_re]
      obtain ⟨i₀, hi₀_ne⟩ : ∃ i : Fin m, w i ≠ 0 := Function.ne_iff.mp hw_ne
      have hi₀_lt : i₀.1 < W.rank := by
        by_contra hnot
        have hw₂_i₀ := congrFun hw₂ i₀; dsimp only [w₂, P₀, J] at hw₂_i₀
        rw [sub_mulVec, one_mulVec, Pi.sub_apply, Matrix.mulVec_diagonal, Pi.zero_apply] at hw₂_i₀
        simp [hnot, hi₀_ne] at hw₂_i₀
      have hσ_pos : 0 < (D.σ ⟨i₀.1, by omega⟩)⁻¹ :=
        inv_pos.mpr ((hD.sigma_pos_iff_lt_rank ⟨i₀.1, by omega⟩).mpr hi₀_lt)
      have hterm_pos :
          0 < (if i₀.1 < W.rank then (D.σ ⟨i₀.1, by omega⟩)⁻¹ * ‖w i₀‖ ^ 2 else 0) := by
        simp only [hi₀_lt, ↓reduceIte]
        exact mul_pos hσ_pos (sq_pos_of_pos (norm_pos_iff.mpr hi₀_ne))
      exact Finset.sum_pos' (fun i _ ↦ by
        by_cases hi : i.1 < W.rank
        · simp only [hi, ↓reduceIte]
          exact mul_nonneg (inv_nonneg.mpr (hD.2.2.1 ⟨i.1, by omega⟩)) (sq_nonneg _)
        · simp [hi]) ⟨i₀, Finset.mem_univ i₀, hterm_pos⟩
    · let v : Fin m → 𝕜 := D.U *ᵥ w₂
      have hv_ne : v ≠ 0 := by
        intro hv0; apply hw₂
        calc w₂ = (D.Uᴴ * D.U) *ᵥ w₂ := by rw [hD.conjTranspose_mul_left, one_mulVec]
          _ = D.Uᴴ *ᵥ v := (mulVec_mulVec w₂ D.Uᴴ D.U).symm
          _ = 0 := by rw [hv0, mulVec_zero]
      have hv_ker : W *ᵥ v = 0 := by
        rw [ker_iff_conjTranspose_U_lt_rank hD hVU]
        intro i hi
        have hUHV : D.Uᴴ *ᵥ v = w₂ := by
          dsimp only [v]; rw [mulVec_mulVec, hD.conjTranspose_mul_left, one_mulVec]
        rw [hUHV]; dsimp only [w₂, P₀, J]
        rw [sub_mulVec, one_mulVec, Pi.sub_apply, Matrix.mulVec_diagonal]; simp [hi]
      have hdot_v : star w₂ ⬝ᵥ (Y' *ᵥ w₂) = star v ⬝ᵥ (Y *ᵥ v) := by
        dsimp only [Y']
        rw [← mulVec_mulVec w₂ (D.Uᴴ * Y) D.U, ← mulVec_mulVec (D.U *ᵥ w₂) D.Uᴴ Y]
        change star w₂ ⬝ᵥ (D.Uᴴ *ᵥ (Y *ᵥ v)) = star v ⬝ᵥ (Y *ᵥ v)
        have hstarU : star (D.U *ᵥ w₂) ⬝ᵥ (Y *ᵥ v) = star w₂ ⬝ᵥ (D.Uᴴ *ᵥ (Y *ᵥ v)) := by
          rw [star_mulVec D.U w₂, ← dotProduct_mulVec (star w₂) D.Uᴴ (Y *ᵥ v)]
        exact hstarU.symm
      have hterm2_pos : 0 < RCLike.re (star w₂ ⬝ᵥ (Y' *ᵥ w₂)) := by
        rw [hdot_v]; exact hY_pos v hv_ker hv_ne
      linarith
  exact RCLike.pos_iff.mpr ⟨hre_pos, hBH.im_star_dotProduct_mulVec_self w⟩

/-- **Positive-definiteness characterization for positive-semidefinite `W`** (`unique.tex:29`,
repaired): when `W` has a unitary SVD `D` with `D.V = D.U` and `Y` is Hermitian, the Riccati
solution `X = D.V * D.pinvSigmaMatrix * M * D.Uᴴ + (1 - W.pinv * W) * Y * (1 - W * W.pinv)` with
`IsRiccatiBlockDiag D W M` is positive definite if and only if
`M = diagonal fun i ↦ if i.1 < W.rank then 1 else 0` and `Y` is positive definite on `ker W`. -/
theorem posDef_riccati_iff_of_eq_U
    {D : UnitarySVD 𝕜 m m} {W : Matrix (Fin m) (Fin m) 𝕜} (hD : D.IsUnitarySVD W)
    (hVU : D.V = D.U) {M Y : Matrix (Fin m) (Fin m) 𝕜}
    (hM : IsRiccatiBlockDiag D W M) (hY : Y.IsHermitian) :
    (D.V * D.pinvSigmaMatrix * M * D.Uᴴ + (1 - W.pinv * W) * Y * (1 - W * W.pinv)).PosDef ↔
      M = (diagonal fun i : Fin m ↦ if i.1 < W.rank then (1 : 𝕜) else 0) ∧
      (∀ v : Fin m → 𝕜, W *ᵥ v = 0 → v ≠ 0 → 0 < RCLike.re (star v ⬝ᵥ (Y *ᵥ v))) := by
  refine ⟨posDef_riccati_mp_of_eq_U hD hVU hM, ?_⟩
  rintro ⟨rfl, hY_pos⟩
  exact posDef_riccati_mpr_of_eq_U hD hVU hY hY_pos

/-- **Negative-definiteness characterization for positive-semidefinite `W`** (`unique.tex:29`,
repaired): when `W` has a unitary SVD `D` with `D.V = D.U` and `Y` is Hermitian, the Riccati
solution `X = D.V * D.pinvSigmaMatrix * M * D.Uᴴ + (1 - W.pinv * W) * Y * (1 - W * W.pinv)` with
`IsRiccatiBlockDiag D W M` is negative definite (`(-X).PosDef`) if and only if
`M = -(diagonal fun i ↦ if i.1 < W.rank then 1 else 0)` and `Y` is negative definite on `ker W`. -/
theorem negDef_riccati_iff_of_eq_U
    {D : UnitarySVD 𝕜 m m} {W : Matrix (Fin m) (Fin m) 𝕜} (hD : D.IsUnitarySVD W)
    (hVU : D.V = D.U) {M Y : Matrix (Fin m) (Fin m) 𝕜}
    (hM : IsRiccatiBlockDiag D W M) (hY : Y.IsHermitian) :
    (-(D.V * D.pinvSigmaMatrix * M * D.Uᴴ + (1 - W.pinv * W) * Y * (1 - W * W.pinv))).PosDef ↔
      M = -(diagonal fun i : Fin m ↦ if i.1 < W.rank then (1 : 𝕜) else 0) ∧
      (∀ v : Fin m → 𝕜, W *ᵥ v = 0 → v ≠ 0 → RCLike.re (star v ⬝ᵥ (Y *ᵥ v)) < 0) := by
  have hM_neg : IsRiccatiBlockDiag D W (-M) := by
    rw [isRiccatiBlockDiag_iff]
    refine ⟨fun i j hij ↦ by simp [hM.1 i j hij], fun i j hne ↦ by simp [hM.2.1 i j hne], ?_⟩
    rw [neg_mul_neg]
    exact hM.2.2
  have hY_neg : (-Y).IsHermitian := hY.neg
  have hneg_eq :
      -(D.V * D.pinvSigmaMatrix * M * D.Uᴴ + (1 - W.pinv * W) * Y * (1 - W * W.pinv)) =
        D.V * D.pinvSigmaMatrix * (-M) * D.Uᴴ + (1 - W.pinv * W) * (-Y) * (1 - W * W.pinv) := by
    simp only [Matrix.mul_neg, Matrix.neg_mul, neg_add_rev]
    abel
  rw [hneg_eq, posDef_riccati_iff_of_eq_U hD hVU hM_neg hY_neg]
  constructor
  · rintro ⟨hM_eq, hY_pos⟩
    refine ⟨by rw [← neg_neg M, hM_eq], fun v hv hv_ne ↦ ?_⟩
    have hp := hY_pos v hv hv_ne
    rw [neg_mulVec, dotProduct_neg, map_neg, neg_pos] at hp
    exact hp
  · rintro ⟨rfl, hY_neg_def⟩
    refine ⟨neg_neg _, fun v hv hv_ne ↦ ?_⟩
    rw [neg_mulVec, dotProduct_neg, map_neg, neg_pos]
    exact hY_neg_def v hv hv_ne

end HermitianDefiniteness

/-! ### 2. Counterexamples for `unique.tex:29` -/

section Counterexamples

/-- Counterexamples to the Hermitian and positive-definiteness remarks in `unique.tex:29`
(`arXiv:2409.09035v1`):
1. For Hermitian `W₁ = 1 : Matrix (Fin 2) (Fin 2) ℝ` (`D = ⟨1, ![1, 1], 1⟩`) and Hermitian `Y = 0`,
   the non-Hermitian involution `M₁ = !![1, 1; 0, -1]` produces a Riccati solution `X₁ = M₁` that
   is **not** Hermitian.
2. For indefinite Hermitian `W₃ = diagonal ![-2, -1]` with unitary SVD
   `D₃ = ⟨1, ![2, 1], diagonal ![-1, -1]⟩`, choosing `M = 1` and `Y = 0` yields
   `X₃ = W₃⁻¹ = diagonal ![-1/2, -1]`, which solves the Riccati equation yet is **not** positive
   definite. -/
theorem uniqueness_hermitian_erratum_counterexample :
    let W₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Y₀ : Matrix (Fin 2) (Fin 2) ℝ := 0
    let X₁ : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else if i = 0 ∧ j = 1 then 1
        else if i = 1 ∧ j = 1 then -1 else 0
    let W₃ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![-2, -1]
    let D₃ : UnitarySVD ℝ 2 2 := ⟨1, ![2, 1], diagonal ![-1, -1]⟩
    let X₃ : Matrix (Fin 2) (Fin 2) ℝ := D₃.V * D₃.pinvSigmaMatrix * 1 * D₃.Uᴴ
    (W₁.IsHermitian ∧ Y₀.IsHermitian ∧
      X₁ * W₁ * W₁ᴴ * W₁ * X₁ = W₁ᴴ ∧ ¬ X₁.IsHermitian) ∧
    (W₃.IsHermitian ∧ D₃.IsUnitarySVD W₃ ∧ IsRiccatiBlockDiag D₃ W₃ 1 ∧
      X₃ * W₃ * W₃ᴴ * W₃ * X₃ = W₃ᴴ ∧ ¬ X₃.PosDef) := by
  intro W₁ Y₀ X₁ W₃ D₃ X₃
  have hW₁ : W₁.IsHermitian := isHermitian_one
  have hY₀ : Y₀.IsHermitian := isHermitian_zero
  have hX₁_ric : X₁ * W₁ * W₁ᴴ * W₁ * X₁ = W₁ᴴ := by
    dsimp only [W₁]
    simp only [conjTranspose_one, Matrix.mul_one]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [X₁, Matrix.mul_apply, Fin.sum_univ_two]
  have hX₁_nherm : ¬ X₁.IsHermitian := by
    intro hh
    have h01 := congrFun (congrFun hh 0) 1
    norm_num [X₁, conjTranspose_apply] at h01
  have hW₃ : W₃.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [W₃]
  have hD₃ : D₃.IsUnitarySVD W₃ := by
    refine ⟨Submonoid.one_mem _, ?_, ?_, ?_, ?_⟩
    · rw [mem_unitaryGroup_iff']
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [D₃, star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two]
    · intro i; fin_cases i <;> norm_num [D₃]
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [D₃]
    · rw [UnitarySVD.eval_def]
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [W₃, D₃, Matrix.mul_apply, Fin.sum_univ_two]
  have hrank₃ : W₃.rank = 2 := by
    rw [← hD₃.card_pos_eq_rank]
    have hfilt : (Finset.univ.filter fun i : Fin (min 2 2) ↦ 0 < D₃.σ i) = Finset.univ := by
      ext i; fin_cases i <;> simp [D₃]
    rw [hfilt, Finset.card_fin]
    decide
  have hM₃ : IsRiccatiBlockDiag D₃ W₃ 1 := by
    rw [isRiccatiBlockDiag_iff, hrank₃]
    refine ⟨fun i j hij ↦ ?_, fun i j hne ↦ ?_, ?_⟩
    · rcases hij with hi | hj
      · exact absurd i.2 (not_lt.mpr hi)
      · exact absurd j.2 (not_lt.mpr hj)
    · have hij : Fin.castLE (min_le_left 2 2) i ≠ Fin.castLE (min_le_left 2 2) j :=
        fun h ↦ hne (congrArg D₃.σ (Fin.ext (congrArg Fin.val h)))
      exact Matrix.one_apply_ne hij
    · ext i j; fin_cases i <;> fin_cases j <;> simp
  have hX₃_ric : X₃ * W₃ * W₃ᴴ * W₃ * X₃ = W₃ᴴ := by
    refine (riccati_iff_exists_svd_blockDiag hD₃ X₃).mpr ⟨1, 0, hM₃, ?_⟩
    simp [X₃]
  have hX₃_npos : ¬ X₃.PosDef := by
    intro hp
    have hev := hp.re_dotProduct_pos (x := ![1, 0]) (by
      intro h; have h0 := congrFun h 0; norm_num at h0)
    have hval : star (![1, 0] : Fin 2 → ℝ) ⬝ᵥ (X₃ *ᵥ ![1, 0]) = -(1 / 2 : ℝ) := by
      norm_num [X₃, D₃, dotProduct, Matrix.mulVec, Matrix.mul_apply, Fin.sum_univ_two,
        UnitarySVD.pinvSigmaMatrix_apply]
    rw [hval] at hev
    norm_num at hev
  exact ⟨⟨hW₁, hY₀, hX₁_ric, hX₁_nherm⟩, ⟨hW₃, hD₃, hM₃, hX₃_ric, hX₃_npos⟩⟩

end Counterexamples

end Papers.arxiv_2409_09035
