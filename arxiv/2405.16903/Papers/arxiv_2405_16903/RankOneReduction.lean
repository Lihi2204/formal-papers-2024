module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Stotsky, "Kaczmarz Projection
   Algorithms in Moving Window: Performance Improvement via Extended Orthogonality &
   Forgetting", arXiv:2405.16903, https://arxiv.org/abs/2405.16903, DOI:
   https://doi.org/10.1007/s11265-024-01915-w. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16903.HarmonicRegressor
public import Papers.arxiv_2405_16903.MovingWindow

/-!
# Rank-One Reduction, Asymptotic Forgetting Limit, and 4D Harmonic Witness

Formalization of Section 3 (lines 199–225: Equations (4) and (5)), the Section 4 invertibility
assumption on `Q_k^T Γ_{k-1} Q_k` and its singularity at `Q_k = [φ_k  0]` (line 234), and the
end-to-end multi-frequency `Papers.arxiv_2405_16903.harmonicRegressor` synthesis and
4-dimensional non-vacuity witness connecting Sections 1, 2, and 3 of Alexander Stotsky,
*Kaczmarz Projection Algorithms in Moving Window: Performance Improvement via Extended
Orthogonality & Forgetting* (`arXiv:2405.16903v1`, `Kacz_Arxiv.tex`).

## Main declarations

- **Zero-downdating endpoint matrix**: `Papers.arxiv_2405_16903.noDowndateEndpointMatrix`,
  `Papers.arxiv_2405_16903.noDowndateEndpointMatrix_def`,
  `Papers.arxiv_2405_16903.noDowndateEndpointMatrix_apply_zero`,
  `Papers.arxiv_2405_16903.noDowndateEndpointMatrix_apply_one`,
  `Papers.arxiv_2405_16903.mulVec_transpose_noDowndateEndpointMatrix`,
  `Papers.arxiv_2405_16903.mulVec_transpose_noDowndateEndpointMatrix_zero`,
  `Papers.arxiv_2405_16903.mulVec_transpose_noDowndateEndpointMatrix_one`,
  `Papers.arxiv_2405_16903.windowEndpointMatrix_zero_lam`,
  `Papers.arxiv_2405_16903.noDowndateEndpointMatrix_mul_signature_transpose`.
- **Rank-one gain update & Woodbury substitution**: `Papers.arxiv_2405_16903.rankOneGainUpdate`,
  `Papers.arxiv_2405_16903.rankOneGainUpdate_def`,
  `Papers.arxiv_2405_16903.rankOneGainUpdate_apply`,
  `Papers.arxiv_2405_16903.rankOneGainUpdate_zero_left`,
  `Papers.arxiv_2405_16903.rankOneGainUpdate_zero_right`,
  `Papers.arxiv_2405_16903.isSymm_rankOneGainUpdate`,
  `Papers.arxiv_2405_16903.windowCapacitanceMatrix_noDowndate`,
  `Papers.arxiv_2405_16903.rankTwoGainUpdate_noDowndate_eq_rankOneGainUpdate`,
  `Papers.arxiv_2405_16903.isUnit_smul_add_vecMulVec_iff`,
  `Papers.arxiv_2405_16903.inv_smul_add_vecMulVec_eq_rankOneGainUpdate`,
  `Papers.arxiv_2405_16903.posDef_smul_add_vecMulVec`,
  `Papers.arxiv_2405_16903.isUnit_smul_add_vecMulVec_of_posDef`,
  `Papers.arxiv_2405_16903.inv_smul_add_vecMulVec_eq_rankOneGainUpdate_of_posDef`,
  `Papers.arxiv_2405_16903.posDef_rankOneGainUpdate`.
- **Asymptotic forgetting limit (`λ^w → 0`)**:
  `Papers.arxiv_2405_16903.tendsto_downdatedRegressor_zero`,
  `Papers.arxiv_2405_16903.tendsto_noDowndateEndpointMatrix`,
  `Papers.arxiv_2405_16903.tendsto_rankTwoGainUpdate_rankOneGainUpdate`,
  `Papers.arxiv_2405_16903.norm_harmonicRegressor_le_one`,
  `Papers.arxiv_2405_16903.tendsto_harmonicRegressor_rankTwoGainUpdate_rankOneGainUpdate`.
- **Rank-one Kaczmarz update, singular-Gram reductions & orthogonality**:
  `Papers.arxiv_2405_16903.rankOneKaczmarzUpdate`,
  `Papers.arxiv_2405_16903.rankOneKaczmarzUpdate_def`,
  `Papers.arxiv_2405_16903.rankOneKaczmarzUpdate_eq_weightedKaczmarzStep`,
  `Papers.arxiv_2405_16903.rankOneKaczmarzUpdate_one`,
  `Papers.arxiv_2405_16903.not_isUnit_gram_noDowndateEndpointMatrix`,
  `Papers.arxiv_2405_16903.blockKaczmarzStep_transpose_replicateCol`,
  `Papers.arxiv_2405_16903.blockKaczmarzStepPinv_noDowndateEndpointMatrix`,
  `Papers.arxiv_2405_16903.blockKaczmarzStepPinv_windowEndpointMatrix_zero_lam`,
  `Papers.arxiv_2405_16903.dotProduct_rankOneKaczmarzUpdate`,
  `Papers.arxiv_2405_16903.dotProduct_rankOneKaczmarzUpdate_sub_eq_zero`,
  `Papers.arxiv_2405_16903.rankOneKaczmarzUpdate_idem`,
  `Papers.arxiv_2405_16903.weightedNormSq_sub_eq_rankOneKaczmarzUpdate_add`,
  `Papers.arxiv_2405_16903.harmonicRegressor_dotProduct_rankOneKaczmarzUpdate`,
  `Papers.arxiv_2405_16903.harmonicRegressor_dotProduct_rankOneKaczmarzUpdate_sub_eq_zero`.
- **Harmonic-regressor moving-window synthesis & 4D witness**:
  `Papers.arxiv_2405_16903.harmonicRegressor_mulVec_transpose_windowEndpointMatrix`,
  `Papers.arxiv_2405_16903.harmonicRegressor_dotProduct_curr_movingWindow`,
  `Papers.arxiv_2405_16903.harmonicRegressor_dotProduct_prev_movingWindow`,
  `Papers.arxiv_2405_16903.harmonicRegressor_movingWindow_extended_orthogonality`,
  `Papers.arxiv_2405_16903.harmonicRegressor_dotProduct_curr_movingWindow_sub`,
  `Papers.arxiv_2405_16903.harmonicRegressor_dotProduct_prev_movingWindow_sub`,
  `Papers.arxiv_2405_16903.harmonicRegressor_windowInfoNormSq_sub_lt`,
  `Papers.arxiv_2405_16903.harmonicRegressor_movingWindow_fin_four_witness`.

## Source correspondence

- `Kacz_Arxiv.tex` (`arXiv:2405.16903v1`):
  - Section 3 (lines 204–205), zero-downdating endpoint matrix
    `Q_k = [φ_k  0]` as `λ^w → 0`: `Papers.arxiv_2405_16903.noDowndateEndpointMatrix`,
    `Papers.arxiv_2405_16903.windowEndpointMatrix_zero_lam`,
    `Papers.arxiv_2405_16903.noDowndateEndpointMatrix_mul_signature_transpose`,
    `Papers.arxiv_2405_16903.tendsto_downdatedRegressor_zero`,
    `Papers.arxiv_2405_16903.tendsto_noDowndateEndpointMatrix`,
    `Papers.arxiv_2405_16903.tendsto_rankTwoGainUpdate_rankOneGainUpdate`,
    `Papers.arxiv_2405_16903.tendsto_harmonicRegressor_rankTwoGainUpdate_rankOneGainUpdate`.
  - Section 3 (Equation (4), lines 205–209), rank-one gain update by direct substitution of
    `Q_k = [φ_k  0]` into `Papers.arxiv_2405_16903.rankTwoGainUpdate`:
    `Papers.arxiv_2405_16903.rankOneGainUpdate`,
    `Papers.arxiv_2405_16903.windowCapacitanceMatrix_noDowndate`,
    `Papers.arxiv_2405_16903.rankTwoGainUpdate_noDowndate_eq_rankOneGainUpdate`,
    `Papers.arxiv_2405_16903.isUnit_smul_add_vecMulVec_iff`,
    `Papers.arxiv_2405_16903.inv_smul_add_vecMulVec_eq_rankOneGainUpdate`,
    `Papers.arxiv_2405_16903.inv_smul_add_vecMulVec_eq_rankOneGainUpdate_of_posDef`.
  - Section 3 (Equation (5), lines 210–213), rank-one Kaczmarz parameter update and
    orthogonality `φ_k^T (θ_k - θ_*) = 0`: `Papers.arxiv_2405_16903.rankOneKaczmarzUpdate`,
    `Papers.arxiv_2405_16903.rankOneKaczmarzUpdate_eq_weightedKaczmarzStep`,
    `Papers.arxiv_2405_16903.rankOneKaczmarzUpdate_one`,
    `Papers.arxiv_2405_16903.blockKaczmarzStep_transpose_replicateCol`,
    `Papers.arxiv_2405_16903.blockKaczmarzStepPinv_noDowndateEndpointMatrix`,
    `Papers.arxiv_2405_16903.dotProduct_rankOneKaczmarzUpdate`,
    `Papers.arxiv_2405_16903.dotProduct_rankOneKaczmarzUpdate_sub_eq_zero`,
    `Papers.arxiv_2405_16903.harmonicRegressor_dotProduct_rankOneKaczmarzUpdate`,
    `Papers.arxiv_2405_16903.harmonicRegressor_dotProduct_rankOneKaczmarzUpdate_sub_eq_zero`.
  - Section 4 (line 234), invertibility assumption on `Q_k^T Γ_{k-1} Q_k` and its singularity at
    `Q_k = [φ_k  0]`: `Papers.arxiv_2405_16903.not_isUnit_gram_noDowndateEndpointMatrix`.
  - Cross-section harmonic-regressor synthesis (Sections 1–3):
    `Papers.arxiv_2405_16903.harmonicRegressor_mulVec_transpose_windowEndpointMatrix`,
    `Papers.arxiv_2405_16903.harmonicRegressor_dotProduct_curr_movingWindow`,
    `Papers.arxiv_2405_16903.harmonicRegressor_dotProduct_prev_movingWindow`,
    `Papers.arxiv_2405_16903.harmonicRegressor_movingWindow_extended_orthogonality`,
    `Papers.arxiv_2405_16903.harmonicRegressor_windowInfoNormSq_sub_lt`,
    `Papers.arxiv_2405_16903.harmonicRegressor_movingWindow_fin_four_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2405_16903

open Matrix

/-! ### 1. Zero-Downdating Endpoint Matrix -/

section NoDowndateEndpoint

variable {n : Type*}

/-- Two-column endpoint matrix `[φ_k, 0]` obtained by omitting the downdating column. -/
def noDowndateEndpointMatrix (φ_k : n → ℝ) : Matrix n (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if j = 0 then φ_k i else 0

/-- Definitional formula for `Papers.arxiv_2405_16903.noDowndateEndpointMatrix`. -/
theorem noDowndateEndpointMatrix_def (φ_k : n → ℝ) :
    noDowndateEndpointMatrix φ_k = Matrix.of fun i j ↦ if j = 0 then φ_k i else 0 := rfl

/-- First-column entry of `noDowndateEndpointMatrix φ_k`. -/
@[simp, grind =]
theorem noDowndateEndpointMatrix_apply_zero (φ_k : n → ℝ) (i : n) :
    noDowndateEndpointMatrix φ_k i 0 = φ_k i := rfl

/-- Second-column (zero-downdating) entry of `noDowndateEndpointMatrix φ_k`. -/
@[simp, grind =]
theorem noDowndateEndpointMatrix_apply_one (φ_k : n → ℝ) (i : n) :
    noDowndateEndpointMatrix φ_k i 1 = 0 := rfl

/-- Action of `(noDowndateEndpointMatrix φ_k)ᵀ` on a parameter vector `θ`. -/
theorem mulVec_transpose_noDowndateEndpointMatrix [Fintype n] (φ_k θ : n → ℝ) :
    (noDowndateEndpointMatrix φ_k)ᵀ *ᵥ θ = ![φ_k ⬝ᵥ θ, 0] := by
  ext j
  fin_cases j <;> simp [mulVec, dotProduct]

/-- Zero-th entry of `(noDowndateEndpointMatrix φ_k)ᵀ *ᵥ θ`. -/
@[simp, grind =]
theorem mulVec_transpose_noDowndateEndpointMatrix_zero [Fintype n] (φ_k θ : n → ℝ) :
    ((noDowndateEndpointMatrix φ_k)ᵀ *ᵥ θ) 0 = φ_k ⬝ᵥ θ := by
  rw [mulVec_transpose_noDowndateEndpointMatrix]; rfl

/-- First (zero-downdating) entry of `(noDowndateEndpointMatrix φ_k)ᵀ *ᵥ θ`. -/
@[simp, grind =]
theorem mulVec_transpose_noDowndateEndpointMatrix_one [Fintype n] (φ_k θ : n → ℝ) :
    ((noDowndateEndpointMatrix φ_k)ᵀ *ᵥ θ) 1 = 0 := by
  rw [mulVec_transpose_noDowndateEndpointMatrix]; rfl

/-- At forgetting factor `lam = 0` and window size `1 ≤ w`, `windowEndpointMatrix` reduces to
`noDowndateEndpointMatrix`. -/
theorem windowEndpointMatrix_zero_lam {w : ℕ} (hw : 1 ≤ w) (φ : ℕ → n → ℝ) (k : ℕ) :
    windowEndpointMatrix 0 w φ k = noDowndateEndpointMatrix (φ k) := by
  ext i j
  fin_cases j
  · simp
  · have hw0 : w ≠ 0 := by omega
    simp [hw0]

/-- Outer-product expansion of `Q_k * windowSignatureMatrix * Q_kᵀ` at
`Q_k = noDowndateEndpointMatrix φ_k`. -/
theorem noDowndateEndpointMatrix_mul_signature_transpose (φ_k : n → ℝ) :
    noDowndateEndpointMatrix φ_k * windowSignatureMatrix * (noDowndateEndpointMatrix φ_k)ᵀ =
      vecMulVec φ_k φ_k := by
  rw [mul_windowSignatureMatrix_transpose_eq]
  ext i j
  simp [vecMulVec_apply]

end NoDowndateEndpoint

/-! ### 2. Rank-One Gain Update and Rank-Two Substitution -/

section RankOneGain

variable {n : Type*} [Fintype n]

/-- Rank-one gain matrix update
`(1 / lam) • (Γ_prev - (1 / (lam + φ_k ⬝ᵥ (Γ_prev *ᵥ φ_k))) •
(Γ_prev * vecMulVec φ_k φ_k * Γ_prev))`. -/
noncomputable def rankOneGainUpdate (lam : ℝ) (Γ_prev : Matrix n n ℝ) (φ_k : n → ℝ) :
    Matrix n n ℝ :=
  (1 / lam) • (Γ_prev - (1 / (lam + φ_k ⬝ᵥ (Γ_prev *ᵥ φ_k))) •
    (Γ_prev * vecMulVec φ_k φ_k * Γ_prev))

/-- Definitional formula for `Papers.arxiv_2405_16903.rankOneGainUpdate`. -/
theorem rankOneGainUpdate_def (lam : ℝ) (Γ_prev : Matrix n n ℝ) (φ_k : n → ℝ) :
    rankOneGainUpdate lam Γ_prev φ_k =
      (1 / lam) • (Γ_prev - (1 / (lam + φ_k ⬝ᵥ (Γ_prev *ᵥ φ_k))) •
        (Γ_prev * vecMulVec φ_k φ_k * Γ_prev)) := rfl

/-- Entrywise formula for `Papers.arxiv_2405_16903.rankOneGainUpdate`. -/
@[simp, grind =]
theorem rankOneGainUpdate_apply (lam : ℝ) (Γ_prev : Matrix n n ℝ) (φ_k : n → ℝ) (i j : n) :
    rankOneGainUpdate lam Γ_prev φ_k i j =
      lam⁻¹ * (Γ_prev i j - (lam + φ_k ⬝ᵥ (Γ_prev *ᵥ φ_k))⁻¹ *
        (Γ_prev * vecMulVec φ_k φ_k * Γ_prev) i j) := by
  simp [rankOneGainUpdate_def, one_div]

/-- At `lam = 0`, `rankOneGainUpdate` vanishes by division totalization. -/
@[simp, grind =]
theorem rankOneGainUpdate_zero_left (Γ_prev : Matrix n n ℝ) (φ_k : n → ℝ) :
    rankOneGainUpdate 0 Γ_prev φ_k = 0 := by
  simp [rankOneGainUpdate_def]

/-- At zero regressor `φ_k = 0`, `rankOneGainUpdate` simplifies to `lam⁻¹ • Γ_prev`. -/
@[simp, grind =]
theorem rankOneGainUpdate_zero_right (lam : ℝ) (Γ_prev : Matrix n n ℝ) :
    rankOneGainUpdate lam Γ_prev 0 = lam⁻¹ • Γ_prev := by
  simp [rankOneGainUpdate_def, one_div]

/-- When `Γ_prev` is symmetric, `rankOneGainUpdate lam Γ_prev φ_k` is symmetric. -/
theorem isSymm_rankOneGainUpdate {Γ_prev : Matrix n n ℝ} (hΓ : Γ_prev.IsSymm) (lam : ℝ)
    (φ_k : n → ℝ) :
    (rankOneGainUpdate lam Γ_prev φ_k).IsSymm := by
  have houter : (vecMulVec φ_k φ_k)ᵀ = vecMulVec φ_k φ_k := by
    ext i j; simp [vecMulVec_apply, mul_comm]
  rw [IsSymm, rankOneGainUpdate_def, transpose_smul, transpose_sub, transpose_smul,
    transpose_mul, transpose_mul, houter, hΓ.eq, Matrix.mul_assoc]

/-- Evaluation of `windowCapacitanceMatrix` at `Q_k = noDowndateEndpointMatrix φ_k` as a `2 × 2`
diagonal matrix. -/
theorem windowCapacitanceMatrix_noDowndate (lam : ℝ) (Γ_prev : Matrix n n ℝ) (φ_k : n → ℝ) :
    windowCapacitanceMatrix lam Γ_prev (noDowndateEndpointMatrix φ_k) =
      diagonal ![lam + φ_k ⬝ᵥ (Γ_prev *ᵥ φ_k), -lam] := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [dotProduct, mulVec]

private lemma inv_diagonal_fin_two {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (diagonal ![a, b])⁻¹ = diagonal ![a⁻¹, b⁻¹] := by
  refine Matrix.inv_eq_right_inv ?_
  rw [diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ha, hb]

private lemma not_isUnit_diagonal_fin_two_zero_left (b : ℝ) :
    ¬ IsUnit (diagonal ![(0 : ℝ), b]) := by
  intro h
  have hdet := (isUnit_iff_isUnit_det _).mp h
  have hz : (diagonal ![(0 : ℝ), b]).det = 0 := by simp
  exact hdet.ne_zero hz

/-- **Exact substitution theorem**: for `lam ≠ 0`, substituting
`Q_k = noDowndateEndpointMatrix φ_k` into `rankTwoGainUpdate` yields `rankOneGainUpdate`
identically. -/
theorem rankTwoGainUpdate_noDowndate_eq_rankOneGainUpdate {lam : ℝ} (hlam : lam ≠ 0)
    (Γ_prev : Matrix n n ℝ) (φ_k : n → ℝ) :
    rankTwoGainUpdate lam Γ_prev (noDowndateEndpointMatrix φ_k) =
      rankOneGainUpdate lam Γ_prev φ_k := by
  let Q := noDowndateEndpointMatrix φ_k
  let d : ℝ := lam + φ_k ⬝ᵥ (Γ_prev *ᵥ φ_k)
  rw [rankTwoGainUpdate_def, rankOneGainUpdate_def, windowCapacitanceMatrix_noDowndate]
  change (1 / lam) • (Γ_prev - Γ_prev * Q * (diagonal ![d, -lam])⁻¹ * Qᵀ * Γ_prev) =
    (1 / lam) • (Γ_prev - (1 / d) • (Γ_prev * vecMulVec φ_k φ_k * Γ_prev))
  by_cases hd : d = 0
  · have hnot : ¬ IsUnit (diagonal ![d, -lam]).det := by
      rw [hd]
      exact mt (isUnit_iff_isUnit_det _).mpr (not_isUnit_diagonal_fin_two_zero_left (-lam))
    rw [nonsing_inv_apply_not_isUnit _ hnot, hd]
    simp
  · have hinv : (diagonal ![d, -lam])⁻¹ = diagonal ![d⁻¹, (-lam)⁻¹] :=
      inv_diagonal_fin_two hd (neg_ne_zero.mpr hlam)
    have hmid : Q * (diagonal ![d, -lam])⁻¹ * Qᵀ = (1 / d) • vecMulVec φ_k φ_k := by
      rw [hinv]
      ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, diagonal_apply,
        vecMulVec_apply, Fin.sum_univ_two, Q, one_div, smul_eq_mul]
      simp; ring
    have hprod : Γ_prev * Q * (diagonal ![d, -lam])⁻¹ * Qᵀ * Γ_prev =
        (1 / d) • (Γ_prev * vecMulVec φ_k φ_k * Γ_prev) := by
      calc Γ_prev * Q * (diagonal ![d, -lam])⁻¹ * Qᵀ * Γ_prev
          = Γ_prev * (Q * (diagonal ![d, -lam])⁻¹ * Qᵀ) * Γ_prev := by
              simp only [Matrix.mul_assoc]
        _ = (1 / d) • (Γ_prev * vecMulVec φ_k φ_k * Γ_prev) := by
            rw [hmid, Matrix.mul_smul, Matrix.smul_mul]
    rw [hprod]

section RankOneWoodbury

/-- **Sherman–Morrison invertibility equivalence** for `lam • A_prev + vecMulVec φ_k φ_k` when
`lam ≠ 0` and `IsUnit A_prev`. -/
theorem isUnit_smul_add_vecMulVec_iff [DecidableEq n] {lam : ℝ} (hlam : lam ≠ 0)
    {A_prev : Matrix n n ℝ} (hA : IsUnit A_prev) (φ_k : n → ℝ) :
    IsUnit (lam • A_prev + vecMulVec φ_k φ_k) ↔
      lam + φ_k ⬝ᵥ (A_prev⁻¹ *ᵥ φ_k) ≠ 0 := by
  rw [← noDowndateEndpointMatrix_mul_signature_transpose φ_k,
    isUnit_smul_add_windowSignature_iff hlam hA, windowCapacitanceMatrix_noDowndate,
    isUnit_iff_isUnit_det, det_fin_two]
  simp only [diagonal_apply_eq, diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
    diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0), Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_zero, sub_zero, isUnit_iff_ne_zero, mul_ne_zero_iff, neg_ne_zero]
  exact and_iff_left hlam

/-- **Sherman–Morrison gain-update identity** for `(lam • A_prev + vecMulVec φ_k φ_k)⁻¹`. -/
theorem inv_smul_add_vecMulVec_eq_rankOneGainUpdate [DecidableEq n] {lam : ℝ} (hlam : lam ≠ 0)
    {A_prev : Matrix n n ℝ} (hA : IsUnit A_prev) {φ_k : n → ℝ}
    (hdenom : lam + φ_k ⬝ᵥ (A_prev⁻¹ *ᵥ φ_k) ≠ 0) :
    (lam • A_prev + vecMulVec φ_k φ_k)⁻¹ = rankOneGainUpdate lam A_prev⁻¹ φ_k := by
  have hS : IsUnit (windowCapacitanceMatrix lam A_prev⁻¹ (noDowndateEndpointMatrix φ_k)) := by
    rw [windowCapacitanceMatrix_noDowndate, isUnit_iff_isUnit_det, det_fin_two]
    simp only [diagonal_apply_eq, diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
      diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0), mul_zero, sub_zero, isUnit_iff_ne_zero]
    exact mul_ne_zero hdenom (neg_ne_zero.mpr hlam)
  rw [← noDowndateEndpointMatrix_mul_signature_transpose φ_k,
    inv_smul_add_windowSignature_eq_rankTwoGainUpdate hlam hA hS,
    rankTwoGainUpdate_noDowndate_eq_rankOneGainUpdate hlam]

omit [Fintype n] in
/-- When `A_prev` is positive definite and `0 < lam`, `lam • A_prev + vecMulVec φ_k φ_k` is
positive definite. -/
theorem posDef_smul_add_vecMulVec [Finite n] {lam : ℝ} (hlam : 0 < lam)
    {A_prev : Matrix n n ℝ} (hA : A_prev.PosDef) (φ_k : n → ℝ) :
    (lam • A_prev + vecMulVec φ_k φ_k).PosDef := by
  have := Fintype.ofFinite n
  exact (hA.smul hlam).add_posSemidef (by simpa using posSemidef_vecMulVec_self_star φ_k)

/-- When `A_prev` is positive definite and `0 < lam`, `lam • A_prev + vecMulVec φ_k φ_k` is
automatically invertible. -/
theorem isUnit_smul_add_vecMulVec_of_posDef [DecidableEq n] {lam : ℝ} (hlam : 0 < lam)
    {A_prev : Matrix n n ℝ} (hA : A_prev.PosDef) (φ_k : n → ℝ) :
    IsUnit (lam • A_prev + vecMulVec φ_k φ_k) :=
  (posDef_smul_add_vecMulVec hlam hA φ_k).isUnit

/-- **Positive-definite Sherman–Morrison gain-update identity** requiring no extra denominator
nonvanishing assumption. -/
theorem inv_smul_add_vecMulVec_eq_rankOneGainUpdate_of_posDef [DecidableEq n] {lam : ℝ}
    (hlam : 0 < lam) {A_prev : Matrix n n ℝ} (hA : A_prev.PosDef) (φ_k : n → ℝ) :
    (lam • A_prev + vecMulVec φ_k φ_k)⁻¹ = rankOneGainUpdate lam A_prev⁻¹ φ_k := by
  have hnonneg : 0 ≤ φ_k ⬝ᵥ (A_prev⁻¹ *ᵥ φ_k) := by
    simpa using hA.inv.posSemidef.dotProduct_mulVec_nonneg φ_k
  have hdenom : lam + φ_k ⬝ᵥ (A_prev⁻¹ *ᵥ φ_k) ≠ 0 := (add_pos_of_pos_of_nonneg hlam hnonneg).ne'
  exact inv_smul_add_vecMulVec_eq_rankOneGainUpdate hlam.ne' hA.isUnit hdenom

/-- When `Γ_prev` is positive definite and `0 < lam`, `rankOneGainUpdate lam Γ_prev φ_k` is
positive definite. -/
theorem posDef_rankOneGainUpdate {lam : ℝ} (hlam : 0 < lam) {Γ_prev : Matrix n n ℝ}
    (hΓ : Γ_prev.PosDef) (φ_k : n → ℝ) :
    (rankOneGainUpdate lam Γ_prev φ_k).PosDef := by
  classical
  have hdet : IsUnit Γ_prev.det := (isUnit_iff_isUnit_det _).mp hΓ.isUnit
  have hinv_inv : (Γ_prev⁻¹)⁻¹ = Γ_prev := Matrix.inv_eq_right_inv (Matrix.nonsing_inv_mul _ hdet)
  have hupd : rankOneGainUpdate lam Γ_prev φ_k = (lam • Γ_prev⁻¹ + vecMulVec φ_k φ_k)⁻¹ := by
    simpa only [hinv_inv] using
      (inv_smul_add_vecMulVec_eq_rankOneGainUpdate_of_posDef hlam hΓ.inv φ_k).symm
  rw [hupd]
  exact (posDef_smul_add_vecMulVec hlam hΓ.inv φ_k).inv

end RankOneWoodbury

end RankOneGain

/-! ### 3. Asymptotic Forgetting Limit (`λ^w → 0` as `w → ∞`) -/

section ForgettingLimit

variable {n : Type*} [Fintype n]

/-- For `0 ≤ lam < 1` and any uniformly bounded sequence `ψ : ℕ → n → ℝ`, the downdated
regressor `downdatedRegressor lam w (ψ w)` converges to `0` as `w → ∞`. -/
theorem tendsto_downdatedRegressor_zero {lam : ℝ} (hlam₀ : 0 ≤ lam) (hlam₁ : lam < 1)
    {ψ : ℕ → n → ℝ} (hbd : ∃ C, ∀ w, ‖ψ w‖ ≤ C) :
    Filter.Tendsto (fun w ↦ downdatedRegressor lam w (ψ w)) Filter.atTop (nhds 0) := by
  obtain ⟨C, hC⟩ := hbd
  have hpow : Filter.Tendsto (fun w ↦ lam ^ w) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hlam₀ hlam₁
  have hsqrt : Filter.Tendsto (fun w ↦ Real.sqrt (lam ^ w)) Filter.atTop (nhds 0) := by
    simpa only [Real.sqrt_zero] using hpow.sqrt
  rw [tendsto_pi_nhds]
  intro i
  refine squeeze_zero_norm (a := fun w ↦ Real.sqrt (lam ^ w) * C) (fun w ↦ ?_) ?_
  · rw [downdatedRegressor_apply, norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm (ψ w) i).trans (hC w)) (Real.sqrt_nonneg _)
  · simpa only [zero_mul] using hsqrt.mul tendsto_const_nhds

/-- For `0 ≤ lam < 1` and any uniformly bounded sequence `ψ : ℕ → n → ℝ`, the two-column
endpoint matrix `[φ_k, downdatedRegressor lam w (ψ w)]` converges to
`noDowndateEndpointMatrix φ_k` as `w → ∞`. -/
theorem tendsto_noDowndateEndpointMatrix {lam : ℝ} (hlam₀ : 0 ≤ lam) (hlam₁ : lam < 1)
    (φ_k : n → ℝ) {ψ : ℕ → n → ℝ} (hbd : ∃ C, ∀ w, ‖ψ w‖ ≤ C) :
    Filter.Tendsto
      (fun w ↦ Matrix.of fun i (j : Fin 2) ↦
        if j = 0 then φ_k i else downdatedRegressor lam w (ψ w) i)
      Filter.atTop (nhds (noDowndateEndpointMatrix φ_k)) := by
  have hdown := tendsto_downdatedRegressor_zero hlam₀ hlam₁ hbd
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  fin_cases j
  · simp
  · simpa using (tendsto_pi_nhds.mp hdown i)

/-- **Asymptotic rank-two to rank-one gain convergence**: for `0 < lam < 1`, bounded `ψ`, and
`lam + φ_k ⬝ᵥ (Γ_prev *ᵥ φ_k) ≠ 0`, `rankTwoGainUpdate` along `[φ_k, √(lam^w) • ψ w]`
converges in `Matrix n n ℝ` to `rankOneGainUpdate lam Γ_prev φ_k` as `w → ∞`. -/
theorem tendsto_rankTwoGainUpdate_rankOneGainUpdate {lam : ℝ} (hlam₀ : 0 < lam) (hlam₁ : lam < 1)
    (Γ_prev : Matrix n n ℝ) (φ_k : n → ℝ) {ψ : ℕ → n → ℝ} (hbd : ∃ C, ∀ w, ‖ψ w‖ ≤ C)
    (hdenom : lam + φ_k ⬝ᵥ (Γ_prev *ᵥ φ_k) ≠ 0) :
    Filter.Tendsto
      (fun w ↦ rankTwoGainUpdate lam Γ_prev
        (Matrix.of fun i (j : Fin 2) ↦
          if j = 0 then φ_k i else downdatedRegressor lam w (ψ w) i))
      Filter.atTop (nhds (rankOneGainUpdate lam Γ_prev φ_k)) := by
  let Q₀ : Matrix n (Fin 2) ℝ := noDowndateEndpointMatrix φ_k
  let Q : ℕ → Matrix n (Fin 2) ℝ := fun w ↦
    Matrix.of fun i (j : Fin 2) ↦ if j = 0 then φ_k i else downdatedRegressor lam w (ψ w) i
  let S₀ : Matrix (Fin 2) (Fin 2) ℝ := windowCapacitanceMatrix lam Γ_prev Q₀
  let S : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun w ↦ windowCapacitanceMatrix lam Γ_prev (Q w)
  have hQ : Filter.Tendsto Q Filter.atTop (nhds Q₀) :=
    tendsto_noDowndateEndpointMatrix hlam₀.le hlam₁ φ_k hbd
  have hQ_entry (i : n) (j : Fin 2) :
      Filter.Tendsto (fun w ↦ Q w i j) Filter.atTop (nhds (Q₀ i j)) :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hQ i) j
  have hS_entry (a b : Fin 2) :
      Filter.Tendsto (fun w ↦ S w a b) Filter.atTop (nhds (S₀ a b)) := by
    have hlim :
        Filter.Tendsto
          (fun w ↦ lam * windowSignatureMatrix a b +
            ∑ i : n, Q w i a * (∑ j : n, Γ_prev i j * Q w j b))
          Filter.atTop
          (nhds (lam * windowSignatureMatrix a b +
            ∑ i : n, Q₀ i a * (∑ j : n, Γ_prev i j * Q₀ j b))) := by
      refine tendsto_const_nhds.add (tendsto_finsetSum _ fun i _ ↦ ?_)
      exact (hQ_entry i a).mul (tendsto_finsetSum _ fun j _ ↦ tendsto_const_nhds.mul (hQ_entry j b))
    simpa only [S, S₀, windowCapacitanceMatrix_apply, dotProduct, mulVec] using hlim
  have hdet_lim : Filter.Tendsto (fun w ↦ (S w).det) Filter.atTop (nhds S₀.det) := by
    simp only [det_fin_two]
    exact ((hS_entry 0 0).mul (hS_entry 1 1)).sub ((hS_entry 0 1).mul (hS_entry 1 0))
  have hS₀_det : S₀.det ≠ 0 := by
    have hS₀_eq : S₀ = diagonal ![lam + φ_k ⬝ᵥ (Γ_prev *ᵥ φ_k), -lam] :=
      windowCapacitanceMatrix_noDowndate lam Γ_prev φ_k
    rw [hS₀_eq, det_fin_two]
    simp only [diagonal_apply_eq, diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
      diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0), mul_zero, sub_zero]
    exact mul_ne_zero hdenom (neg_ne_zero.mpr hlam₀.ne')
  have hdet_inv : Filter.Tendsto (fun w ↦ ((S w).det)⁻¹) Filter.atTop (nhds (S₀.det)⁻¹) :=
    hdet_lim.inv₀ hS₀_det
  have hdet_ev : ∀ᶠ w in Filter.atTop, (S w).det ≠ 0 := hdet_lim.eventually_ne hS₀_det
  have hS_inv_entry (a b : Fin 2) :
      Filter.Tendsto (fun w ↦ (S w)⁻¹ a b) Filter.atTop (nhds (S₀⁻¹ a b)) := by
    have hadj_lim (c d : Fin 2) :
        Filter.Tendsto (fun w ↦ (S w).adjugate c d) Filter.atTop (nhds (S₀.adjugate c d)) := by
      fin_cases c <;> fin_cases d <;> simp only [adjugate_fin_two, Matrix.of_apply]
      · exact hS_entry 1 1
      · exact (hS_entry 0 1).neg
      · exact (hS_entry 1 0).neg
      · exact hS_entry 0 0
    have hformula :
        Filter.Tendsto (fun w ↦ ((S w).det)⁻¹ * (S w).adjugate a b)
          Filter.atTop (nhds ((S₀.det)⁻¹ * S₀.adjugate a b)) :=
      hdet_inv.mul (hadj_lim a b)
    have hS₀_inv_eq : (S₀.det)⁻¹ * S₀.adjugate a b = S₀⁻¹ a b := by
      rw [Matrix.inv_def, congrFun Ring.inverse_eq_inv' S₀.det, Matrix.smul_apply, smul_eq_mul]
    rw [hS₀_inv_eq] at hformula
    refine hformula.congr' ?_
    filter_upwards [hdet_ev] with w _hw
    rw [Matrix.inv_def, congrFun Ring.inverse_eq_inv' (S w).det, Matrix.smul_apply, smul_eq_mul]
  rw [← rankTwoGainUpdate_noDowndate_eq_rankOneGainUpdate hlam₀.ne' Γ_prev φ_k]
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  have hsub_lim :
      Filter.Tendsto
        (fun w ↦ (1 / lam) * (Γ_prev i j -
          ∑ k₂ : n, (∑ b : Fin 2, (∑ a : Fin 2, (∑ k₁ : n, Γ_prev i k₁ * Q w k₁ a) *
            (S w)⁻¹ a b) * Q w k₂ b) * Γ_prev k₂ j))
        Filter.atTop
        (nhds ((1 / lam) * (Γ_prev i j -
          ∑ k₂ : n, (∑ b : Fin 2, (∑ a : Fin 2, (∑ k₁ : n, Γ_prev i k₁ * Q₀ k₁ a) *
            S₀⁻¹ a b) * Q₀ k₂ b) * Γ_prev k₂ j))) := by
    refine tendsto_const_nhds.mul (tendsto_const_nhds.sub (tendsto_finsetSum _ fun k₂ _ ↦ ?_))
    refine (tendsto_finsetSum _ fun b _ ↦ ?_).mul tendsto_const_nhds
    refine (tendsto_finsetSum _ fun a _ ↦ ?_).mul (hQ_entry k₂ b)
    exact (tendsto_finsetSum _ fun k₁ _ ↦ tendsto_const_nhds.mul (hQ_entry k₁ a)).mul
      (hS_inv_entry a b)
  have hrew (M : Matrix n (Fin 2) ℝ) (C : Matrix (Fin 2) (Fin 2) ℝ) :
      (Γ_prev * M * C⁻¹ * Mᵀ * Γ_prev) i j =
        ∑ k₂ : n, (∑ b : Fin 2, (∑ a : Fin 2, (∑ k₁ : n, Γ_prev i k₁ * M k₁ a) *
          C⁻¹ a b) * M k₂ b) * Γ_prev k₂ j := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
  simpa only [rankTwoGainUpdate_def, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, hrew] using
    hsub_lim

/-- Every entry of `harmonicRegressor q k` has absolute value at most `1`, so
`‖harmonicRegressor q k‖ ≤ 1`. -/
theorem norm_harmonicRegressor_le_one {h : ℕ} (q : Fin (h + 1) → ℝ) (k : ℕ) :
    ‖harmonicRegressor q k‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [harmonicRegressor_apply, Real.norm_eq_abs]
  split_ifs
  · exact Real.abs_cos_le_one _
  · exact Real.abs_sin_le_one _

/-- **Asymptotic rank-two to rank-one gain convergence for the harmonic regressor**: for
`0 < lam < 1`, any step sequence `m : ℕ → ℕ`, and
`lam + harmonicRegressor q k ⬝ᵥ (Γ_prev *ᵥ harmonicRegressor q k) ≠ 0`, `rankTwoGainUpdate`
converges to `rankOneGainUpdate lam Γ_prev (harmonicRegressor q k)` as `w → ∞`. -/
theorem tendsto_harmonicRegressor_rankTwoGainUpdate_rankOneGainUpdate {h : ℕ}
    (q : Fin (h + 1) → ℝ) (k : ℕ) (m : ℕ → ℕ) {lam : ℝ} (hlam₀ : 0 < lam) (hlam₁ : lam < 1)
    (Γ_prev : Matrix (Fin (2 * (h + 1))) (Fin (2 * (h + 1))) ℝ)
    (hdenom : lam + harmonicRegressor q k ⬝ᵥ (Γ_prev *ᵥ harmonicRegressor q k) ≠ 0) :
    Filter.Tendsto
      (fun w ↦ rankTwoGainUpdate lam Γ_prev
        (Matrix.of fun i (j : Fin 2) ↦
          if j = 0 then harmonicRegressor q k i
          else downdatedRegressor lam w (harmonicRegressor q (m w)) i))
      Filter.atTop (nhds (rankOneGainUpdate lam Γ_prev (harmonicRegressor q k))) :=
  tendsto_rankTwoGainUpdate_rankOneGainUpdate hlam₀ hlam₁ Γ_prev (harmonicRegressor q k)
    ⟨1, fun w ↦ norm_harmonicRegressor_le_one q (m w)⟩ hdenom

end ForgettingLimit

/-! ### 4. Rank-One Kaczmarz Update, Singular-Gram Reductions, and Orthogonality -/

section RankOneKaczmarz

variable {n : Type*} [Fintype n]

/-- Rank-one Kaczmarz parameter update
`θ_prev - ((φ_k ⬝ᵥ θ_prev - y_k) / (φ_k ⬝ᵥ (Γ_prev *ᵥ φ_k))) • (Γ_prev *ᵥ φ_k)`. -/
noncomputable def rankOneKaczmarzUpdate (Γ_prev : Matrix n n ℝ) (φ_k : n → ℝ) (y_k : ℝ)
    (θ_prev : n → ℝ) : n → ℝ :=
  θ_prev - ((φ_k ⬝ᵥ θ_prev - y_k) / (φ_k ⬝ᵥ (Γ_prev *ᵥ φ_k))) • (Γ_prev *ᵥ φ_k)

/-- Definitional formula for `Papers.arxiv_2405_16903.rankOneKaczmarzUpdate`. -/
theorem rankOneKaczmarzUpdate_def (Γ_prev : Matrix n n ℝ) (φ_k : n → ℝ) (y_k : ℝ)
    (θ_prev : n → ℝ) :
    rankOneKaczmarzUpdate Γ_prev φ_k y_k θ_prev =
      θ_prev - ((φ_k ⬝ᵥ θ_prev - y_k) / (φ_k ⬝ᵥ (Γ_prev *ᵥ φ_k))) • (Γ_prev *ᵥ φ_k) := rfl

/-- Exact bridge between `Papers.arxiv_2405_16903.rankOneKaczmarzUpdate` and
`Matrix.weightedKaczmarzStep`. -/
@[simp, grind =]
theorem rankOneKaczmarzUpdate_eq_weightedKaczmarzStep (Γ_prev : Matrix n n ℝ) (φ_k : n → ℝ)
    (y_k : ℝ) (θ_prev : n → ℝ) :
    rankOneKaczmarzUpdate Γ_prev φ_k y_k θ_prev =
      weightedKaczmarzStep Γ_prev φ_k y_k θ_prev := by
  rw [rankOneKaczmarzUpdate_def, weightedKaczmarzStep_def]

/-- At identity gain `Γ_prev = 1`, `rankOneKaczmarzUpdate` reduces to the unweighted classical
`kaczmarzStep`. -/
@[simp 1100, grind =]
theorem rankOneKaczmarzUpdate_one [DecidableEq n] (φ_k : n → ℝ) (y_k : ℝ) (θ_prev : n → ℝ) :
    rankOneKaczmarzUpdate (1 : Matrix n n ℝ) φ_k y_k θ_prev =
      kaczmarzStep φ_k y_k θ_prev := by
  rw [rankOneKaczmarzUpdate_eq_weightedKaczmarzStep, weightedKaczmarzStep_one]

/-- **Singular `2 × 2` Gram observation**: at the zero-downdating matrix
`Q_k = noDowndateEndpointMatrix φ_k`, the Gram matrix `Q_kᵀ * Γ_prev * Q_k` is always
singular. -/
theorem not_isUnit_gram_noDowndateEndpointMatrix (Γ_prev : Matrix n n ℝ) (φ_k : n → ℝ) :
    ¬ IsUnit ((noDowndateEndpointMatrix φ_k)ᵀ * Γ_prev * noDowndateEndpointMatrix φ_k) := by
  intro hunit
  have hdet : IsUnit
      ((noDowndateEndpointMatrix φ_k)ᵀ * Γ_prev * noDowndateEndpointMatrix φ_k).det :=
    (isUnit_iff_isUnit_det _).mp hunit
  have hcol : ∀ a : Fin 2,
      ((noDowndateEndpointMatrix φ_k)ᵀ * Γ_prev * noDowndateEndpointMatrix φ_k) a 1 = 0 := by
    intro a
    simp [Matrix.mul_apply]
  have hz : ((noDowndateEndpointMatrix φ_k)ᵀ * Γ_prev * noDowndateEndpointMatrix φ_k).det = 0 := by
    rw [det_fin_two, hcol 0, hcol 1]
    ring
  exact hdet.ne_zero hz

/-- **Active single-column block reduction**: restricting `blockKaczmarzStep` to the single
active column `replicateCol (Fin 1) φ_k` recovers `rankOneKaczmarzUpdate`. -/
theorem blockKaczmarzStep_transpose_replicateCol (Γ_prev : Matrix n n ℝ) (φ_k : n → ℝ) (y_k : ℝ)
    (θ_prev : n → ℝ) :
    blockKaczmarzStep Γ_prev (replicateCol (Fin 1) φ_k)ᵀ (fun _ ↦ y_k) θ_prev =
      rankOneKaczmarzUpdate Γ_prev φ_k y_k θ_prev := by
  rw [transpose_replicateCol, blockKaczmarzStep_replicateRow_fin_one,
    rankOneKaczmarzUpdate_eq_weightedKaczmarzStep]

private lemma pinv_fin_two_top_left (c : ℝ) :
    (Matrix.of ![![c, (0 : ℝ)], ![0, 0]]).pinv = Matrix.of ![![c⁻¹, (0 : ℝ)], ![0, 0]] := by
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  by_cases hc : c = 0
  · subst hc
    rw [isMoorePenroseInverse_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
    · rw [IsHermitian]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
    · rw [IsHermitian]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  · rw [isMoorePenroseInverse_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, mul_inv_cancel₀ hc]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, inv_mul_cancel₀ hc]
    · rw [IsHermitian]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, mul_inv_cancel₀ hc]
    · rw [IsHermitian]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, inv_mul_cancel₀ hc]

/-- **Unconditional Moore–Penrose pseudoinverse reduction**: replacing the standard inverse by the
Moore–Penrose pseudoinverse in the moving-window block step on `Q_k = noDowndateEndpointMatrix φ_k`
and `y_tilde = ![y_k, 0]` recovers `rankOneKaczmarzUpdate` unconditionally for all `Γ_prev`, `φ_k`,
`y_k`, and `θ_prev`. -/
theorem blockKaczmarzStepPinv_noDowndateEndpointMatrix (Γ_prev : Matrix n n ℝ) (φ_k : n → ℝ)
    (y_k : ℝ) (θ_prev : n → ℝ) :
    blockKaczmarzStepPinv Γ_prev (noDowndateEndpointMatrix φ_k)ᵀ ![y_k, 0] θ_prev =
      rankOneKaczmarzUpdate Γ_prev φ_k y_k θ_prev := by
  let Q := noDowndateEndpointMatrix φ_k
  let c : ℝ := φ_k ⬝ᵥ (Γ_prev *ᵥ φ_k)
  have hgram : Qᵀ * Γ_prev * Q = Matrix.of ![![c, 0], ![0, 0]] := by
    ext a b
    fin_cases a <;> fin_cases b
    · dsimp
      simp only [Q, c, Matrix.mul_apply, Matrix.transpose_apply,
        noDowndateEndpointMatrix_apply_zero, dotProduct, mulVec, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    · simp [Q, Matrix.mul_apply]
    · simp [Q, Matrix.mul_apply]
    · simp [Q, Matrix.mul_apply]
  have hpinv : (Qᵀ * Γ_prev * Q).pinv = Matrix.of ![![c⁻¹, 0], ![0, 0]] := by
    rw [hgram, pinv_fin_two_top_left c]
  have hres : Qᵀ *ᵥ θ_prev - ![y_k, 0] = ![φ_k ⬝ᵥ θ_prev - y_k, 0] := by
    rw [mulVec_transpose_noDowndateEndpointMatrix]
    ext a
    fin_cases a <;> simp
  rw [blockKaczmarzStepPinv_eq_sub_mulVec_pinv, transpose_transpose, hpinv, hres,
    rankOneKaczmarzUpdate_def]
  congr 1
  ext i
  simp only [mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two,
    noDowndateEndpointMatrix_apply_zero, noDowndateEndpointMatrix_apply_one,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul,
    div_eq_mul_inv, c]
  ring

/-- At `lam = 0` and `1 ≤ w`, `blockKaczmarzStepPinv` applied to `windowEndpointMatrix 0 w φ k`
and `syntheticOutput 0 w y k` equals `rankOneKaczmarzUpdate`. -/
theorem blockKaczmarzStepPinv_windowEndpointMatrix_zero_lam {w : ℕ} (hw : 1 ≤ w)
    (Γ_prev : Matrix n n ℝ) (φ : ℕ → n → ℝ) (y : ℕ → ℝ) (k : ℕ) (θ_prev : n → ℝ) :
    blockKaczmarzStepPinv Γ_prev (windowEndpointMatrix 0 w φ k)ᵀ
        (syntheticOutput 0 w y k) θ_prev =
      rankOneKaczmarzUpdate Γ_prev (φ k) (y k) θ_prev := by
  have hw0 : w ≠ 0 := by omega
  have hsyn : syntheticOutput 0 w y k = ![y k, 0] := by
    ext j
    fin_cases j
    · simp
    · simp [hw0]
  rw [windowEndpointMatrix_zero_lam hw, hsyn]
  exact blockKaczmarzStepPinv_noDowndateEndpointMatrix Γ_prev (φ k) (y k) θ_prev

/-- Exact model output matching for `rankOneKaczmarzUpdate` whenever
`φ_k ⬝ᵥ (Γ_prev *ᵥ φ_k) ≠ 0`. -/
theorem dotProduct_rankOneKaczmarzUpdate {Γ_prev : Matrix n n ℝ} {φ_k : n → ℝ}
    (hdenom : φ_k ⬝ᵥ (Γ_prev *ᵥ φ_k) ≠ 0) (y_k : ℝ) (θ_prev : n → ℝ) :
    φ_k ⬝ᵥ rankOneKaczmarzUpdate Γ_prev φ_k y_k θ_prev = y_k := by
  rw [rankOneKaczmarzUpdate_eq_weightedKaczmarzStep]
  exact dotProduct_weightedKaczmarzStep hdenom y_k θ_prev

/-- Rank-one parameter-mismatch orthogonality `φ_k ⬝ᵥ (θ_k - θ_star) = 0` whenever
`φ_k ⬝ᵥ (Γ_prev *ᵥ φ_k) ≠ 0` and `φ_k ⬝ᵥ θ_star = y_k`. -/
theorem dotProduct_rankOneKaczmarzUpdate_sub_eq_zero {Γ_prev : Matrix n n ℝ} {φ_k : n → ℝ}
    (hdenom : φ_k ⬝ᵥ (Γ_prev *ᵥ φ_k) ≠ 0) {y_k : ℝ} (θ_prev : n → ℝ) {θ_star : n → ℝ}
    (hy : φ_k ⬝ᵥ θ_star = y_k) :
    φ_k ⬝ᵥ (rankOneKaczmarzUpdate Γ_prev φ_k y_k θ_prev - θ_star) = 0 := by
  rw [rankOneKaczmarzUpdate_eq_weightedKaczmarzStep]
  exact dotProduct_weightedKaczmarzStep_sub_eq_zero hdenom hy

/-- Idempotence of `rankOneKaczmarzUpdate` whenever `φ_k ⬝ᵥ (Γ_prev *ᵥ φ_k) ≠ 0`. -/
theorem rankOneKaczmarzUpdate_idem {Γ_prev : Matrix n n ℝ} {φ_k : n → ℝ}
    (hdenom : φ_k ⬝ᵥ (Γ_prev *ᵥ φ_k) ≠ 0) (y_k : ℝ) (θ_prev : n → ℝ) :
    rankOneKaczmarzUpdate Γ_prev φ_k y_k (rankOneKaczmarzUpdate Γ_prev φ_k y_k θ_prev) =
      rankOneKaczmarzUpdate Γ_prev φ_k y_k θ_prev := by
  rw [rankOneKaczmarzUpdate_eq_weightedKaczmarzStep]
  exact weightedKaczmarzStep_idem hdenom y_k θ_prev

/-- `Γ_prev⁻¹`-weighted Pythagorean error decomposition for `rankOneKaczmarzUpdate`. -/
theorem weightedNormSq_sub_eq_rankOneKaczmarzUpdate_add [DecidableEq n] {Γ_prev : Matrix n n ℝ}
    (hΓ : Γ_prev.PosDef) {φ_k : n → ℝ} (hφ : φ_k ≠ 0) {y_k : ℝ} {θ_prev θ_star : n → ℝ}
    (hy : φ_k ⬝ᵥ θ_star = y_k) :
    let θ_k := rankOneKaczmarzUpdate Γ_prev φ_k y_k θ_prev
    (θ_prev - θ_star) ⬝ᵥ (Γ_prev⁻¹ *ᵥ (θ_prev - θ_star)) =
      (θ_k - θ_star) ⬝ᵥ (Γ_prev⁻¹ *ᵥ (θ_k - θ_star)) +
        (φ_k ⬝ᵥ θ_prev - y_k) ^ 2 / (φ_k ⬝ᵥ (Γ_prev *ᵥ φ_k)) := by
  simpa only [rankOneKaczmarzUpdate_eq_weightedKaczmarzStep] using
    weightedNormSq_sub_eq_weightedKaczmarzStep_add hΓ hφ hy (x := θ_prev)

/-- Unconditional exact model output matching for `rankOneKaczmarzUpdate` on `harmonicRegressor`
under positive-definite gain `Γ_prev`. -/
theorem harmonicRegressor_dotProduct_rankOneKaczmarzUpdate {h : ℕ}
    {Γ_prev : Matrix (Fin (2 * (h + 1))) (Fin (2 * (h + 1))) ℝ} (hΓ : Γ_prev.PosDef)
    (q : Fin (h + 1) → ℝ) (k : ℕ) (y_k : ℝ) (θ_prev : Fin (2 * (h + 1)) → ℝ) :
    harmonicRegressor q k ⬝ᵥ
        rankOneKaczmarzUpdate Γ_prev (harmonicRegressor q k) y_k θ_prev =
      y_k := by
  rw [rankOneKaczmarzUpdate_eq_weightedKaczmarzStep]
  exact dotProduct_weightedKaczmarzStep_of_posDef hΓ (harmonicRegressor_ne_zero q k) y_k θ_prev

/-- Unconditional parameter-mismatch orthogonality for `rankOneKaczmarzUpdate` on
`harmonicRegressor` and `oscillatingSignal` under positive-definite gain `Γ_prev`. -/
theorem harmonicRegressor_dotProduct_rankOneKaczmarzUpdate_sub_eq_zero {h : ℕ}
    {Γ_prev : Matrix (Fin (2 * (h + 1))) (Fin (2 * (h + 1))) ℝ} (hΓ : Γ_prev.PosDef)
    (q : Fin (h + 1) → ℝ) (k : ℕ) (θ_prev θ_star : Fin (2 * (h + 1)) → ℝ) :
    harmonicRegressor q k ⬝ᵥ
        (rankOneKaczmarzUpdate Γ_prev (harmonicRegressor q k)
          (oscillatingSignal q θ_star k) θ_prev - θ_star) =
      0 := by
  rw [rankOneKaczmarzUpdate_eq_weightedKaczmarzStep]
  exact dotProduct_weightedKaczmarzStep_sub_eq_zero_of_posDef hΓ
    (harmonicRegressor_ne_zero q k) (oscillatingSignal_def q θ_star k).symm

end RankOneKaczmarz

/-! ### 5. Multi-Frequency Harmonic Regressor Moving-Window Synthesis & 4D Witness -/

section HarmonicMovingWindowSynthesis

/-- On the multi-frequency harmonic regressor and oscillating signal model,
`(windowEndpointMatrix lam w (harmonicRegressor q) k)ᵀ *ᵥ θ_star` equals the synthetic
endpoint output `syntheticOutput lam w (oscillatingSignal q θ_star) k`. -/
theorem harmonicRegressor_mulVec_transpose_windowEndpointMatrix {h : ℕ} (lam : ℝ) (w : ℕ)
    (q : Fin (h + 1) → ℝ) (θ_star : Fin (2 * (h + 1)) → ℝ) (k : ℕ) :
    (windowEndpointMatrix lam w (harmonicRegressor q) k)ᵀ *ᵥ θ_star =
      syntheticOutput lam w (oscillatingSignal q θ_star) k :=
  mulVec_transpose_windowEndpointMatrix_eq_syntheticOutput lam w
    (oscillatingSignal_def q θ_star k) (oscillatingSignal_def q θ_star (k - w))

/-- Current-endpoint oscillating-signal matching for `movingWindowKaczmarzUpdate` driven by
`harmonicRegressor q`. -/
theorem harmonicRegressor_dotProduct_curr_movingWindow {h : ℕ} {lam : ℝ} {w k : ℕ}
    {q : Fin (h + 1) → ℝ} {θ_star : Fin (2 * (h + 1)) → ℝ}
    {Γ_prev : Matrix (Fin (2 * (h + 1))) (Fin (2 * (h + 1))) ℝ}
    (hGram : IsUnit ((windowEndpointMatrix lam w (harmonicRegressor q) k)ᵀ * Γ_prev *
      windowEndpointMatrix lam w (harmonicRegressor q) k))
    (θ_prev : Fin (2 * (h + 1)) → ℝ) :
    harmonicRegressor q k ⬝ᵥ
        movingWindowKaczmarzUpdate Γ_prev (windowEndpointMatrix lam w (harmonicRegressor q) k)
          (syntheticOutput lam w (oscillatingSignal q θ_star) k) θ_prev =
      oscillatingSignal q θ_star k :=
  dotProduct_curr_movingWindowKaczmarzUpdate hGram θ_prev

/-- Trailing-endpoint oscillating-signal matching for `movingWindowKaczmarzUpdate` driven by
`harmonicRegressor q` when `0 < lam`. -/
theorem harmonicRegressor_dotProduct_prev_movingWindow {h : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {w k : ℕ} {q : Fin (h + 1) → ℝ} {θ_star : Fin (2 * (h + 1)) → ℝ}
    {Γ_prev : Matrix (Fin (2 * (h + 1))) (Fin (2 * (h + 1))) ℝ}
    (hGram : IsUnit ((windowEndpointMatrix lam w (harmonicRegressor q) k)ᵀ * Γ_prev *
      windowEndpointMatrix lam w (harmonicRegressor q) k))
    (θ_prev : Fin (2 * (h + 1)) → ℝ) :
    harmonicRegressor q (k - w) ⬝ᵥ
        movingWindowKaczmarzUpdate Γ_prev (windowEndpointMatrix lam w (harmonicRegressor q) k)
          (syntheticOutput lam w (oscillatingSignal q θ_star) k) θ_prev =
      oscillatingSignal q θ_star (k - w) :=
  dotProduct_prev_movingWindowKaczmarzUpdate hlam hGram θ_prev

/-- Extended orthogonality for `movingWindowKaczmarzUpdate` on the multi-frequency harmonic
regressor and oscillating signal model. -/
theorem harmonicRegressor_movingWindow_extended_orthogonality {h : ℕ} {lam : ℝ} {w k : ℕ}
    {q : Fin (h + 1) → ℝ} {θ_star : Fin (2 * (h + 1)) → ℝ}
    {Γ_prev : Matrix (Fin (2 * (h + 1))) (Fin (2 * (h + 1))) ℝ}
    (hGram : IsUnit ((windowEndpointMatrix lam w (harmonicRegressor q) k)ᵀ * Γ_prev *
      windowEndpointMatrix lam w (harmonicRegressor q) k))
    (θ_prev : Fin (2 * (h + 1)) → ℝ) :
    (windowEndpointMatrix lam w (harmonicRegressor q) k)ᵀ *ᵥ
      (movingWindowKaczmarzUpdate Γ_prev (windowEndpointMatrix lam w (harmonicRegressor q) k)
        (syntheticOutput lam w (oscillatingSignal q θ_star) k) θ_prev - θ_star) = 0 :=
  windowEndpointMatrix_extended_orthogonality hGram θ_prev
    (oscillatingSignal_def q θ_star k) (oscillatingSignal_def q θ_star (k - w))

/-- Current-endpoint mismatch orthogonality for `movingWindowKaczmarzUpdate` driven by
`harmonicRegressor q`. -/
theorem harmonicRegressor_dotProduct_curr_movingWindow_sub {h : ℕ} {lam : ℝ} {w k : ℕ}
    {q : Fin (h + 1) → ℝ} {θ_star : Fin (2 * (h + 1)) → ℝ}
    {Γ_prev : Matrix (Fin (2 * (h + 1))) (Fin (2 * (h + 1))) ℝ}
    (hGram : IsUnit ((windowEndpointMatrix lam w (harmonicRegressor q) k)ᵀ * Γ_prev *
      windowEndpointMatrix lam w (harmonicRegressor q) k))
    (θ_prev : Fin (2 * (h + 1)) → ℝ) :
    harmonicRegressor q k ⬝ᵥ
        (movingWindowKaczmarzUpdate Γ_prev (windowEndpointMatrix lam w (harmonicRegressor q) k)
          (syntheticOutput lam w (oscillatingSignal q θ_star) k) θ_prev - θ_star) =
      0 :=
  dotProduct_curr_movingWindowKaczmarzUpdate_sub hGram θ_prev (oscillatingSignal_def q θ_star k)

/-- Trailing-endpoint mismatch orthogonality for `movingWindowKaczmarzUpdate` driven by
`harmonicRegressor q` when `0 < lam`. -/
theorem harmonicRegressor_dotProduct_prev_movingWindow_sub {h : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {w k : ℕ} {q : Fin (h + 1) → ℝ} {θ_star : Fin (2 * (h + 1)) → ℝ}
    {Γ_prev : Matrix (Fin (2 * (h + 1))) (Fin (2 * (h + 1))) ℝ}
    (hGram : IsUnit ((windowEndpointMatrix lam w (harmonicRegressor q) k)ᵀ * Γ_prev *
      windowEndpointMatrix lam w (harmonicRegressor q) k))
    (θ_prev : Fin (2 * (h + 1)) → ℝ) :
    harmonicRegressor q (k - w) ⬝ᵥ
        (movingWindowKaczmarzUpdate Γ_prev (windowEndpointMatrix lam w (harmonicRegressor q) k)
          (syntheticOutput lam w (oscillatingSignal q θ_star) k) θ_prev - θ_star) =
      0 :=
  dotProduct_prev_movingWindowKaczmarzUpdate_sub hlam hGram θ_prev
    (oscillatingSignal_def q θ_star (k - w))

/-- Strict `A_prev`-weighted mismatch reduction for `movingWindowKaczmarzUpdate` driven by
`harmonicRegressor q` and `oscillatingSignal q θ_star`. -/
theorem harmonicRegressor_windowInfoNormSq_sub_lt {h : ℕ} {lam : ℝ} {w k : ℕ}
    {q : Fin (h + 1) → ℝ} {θ_star : Fin (2 * (h + 1)) → ℝ}
    {A_prev : Matrix (Fin (2 * (h + 1))) (Fin (2 * (h + 1))) ℝ} (hA : A_prev.PosDef)
    (hGram : IsUnit ((windowEndpointMatrix lam w (harmonicRegressor q) k)ᵀ * A_prev⁻¹ *
      windowEndpointMatrix lam w (harmonicRegressor q) k))
    (θ_prev : Fin (2 * (h + 1)) → ℝ)
    (hne : (windowEndpointMatrix lam w (harmonicRegressor q) k)ᵀ *ᵥ θ_prev ≠
      syntheticOutput lam w (oscillatingSignal q θ_star) k) :
    let θ_k := movingWindowKaczmarzUpdate A_prev⁻¹
      (windowEndpointMatrix lam w (harmonicRegressor q) k)
      (syntheticOutput lam w (oscillatingSignal q θ_star) k) θ_prev
    (θ_k - θ_star) ⬝ᵥ (A_prev *ᵥ (θ_k - θ_star)) <
      (θ_prev - θ_star) ⬝ᵥ (A_prev *ᵥ (θ_prev - θ_star)) := by
  intro θ_k
  have hAdet : IsUnit A_prev.det := (isUnit_iff_isUnit_det _).mp hA.isUnit
  have hinv_inv : (A_prev⁻¹)⁻¹ = A_prev :=
    Matrix.inv_eq_right_inv (Matrix.nonsing_inv_mul _ hAdet)
  have hstar : (windowEndpointMatrix lam w (harmonicRegressor q) k)ᵀ *ᵥ θ_star =
      syntheticOutput lam w (oscillatingSignal q θ_star) k :=
    harmonicRegressor_mulVec_transpose_windowEndpointMatrix lam w q θ_star k
  simpa only [θ_k, hinv_inv] using
    weightedNormSq_movingWindowKaczmarzUpdate_sub_lt hA.inv hGram θ_prev hstar hne

private lemma posDef_transpose_mul_mul_of_injective {n m : Type*} [Fintype n] [Fintype m]
    {Γ : Matrix n n ℝ} (hΓ : Γ.PosDef) {Q : Matrix n m ℝ} (hQ : Function.Injective Q.mulVec) :
    (Qᵀ * Γ * Q).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_mul,
      transpose_transpose, (by simpa [conjTranspose_eq_transpose_of_trivial] using
        hΓ.isHermitian.eq : Γᵀ = Γ), Matrix.mul_assoc]
  · have hQx : Q *ᵥ x ≠ 0 := fun hzero ↦ hx (hQ (by simpa only [mulVec_zero] using hzero))
    have hpos : 0 < (Q *ᵥ x) ⬝ᵥ (Γ *ᵥ (Q *ᵥ x)) := by simpa using hΓ.dotProduct_mulVec_pos hQx
    have heq : x ⬝ᵥ ((Qᵀ * Γ * Q) *ᵥ x) = (Q *ᵥ x) ⬝ᵥ (Γ *ᵥ (Q *ᵥ x)) := by
      calc x ⬝ᵥ ((Qᵀ * Γ * Q) *ᵥ x)
          = x ⬝ᵥ (Qᵀ *ᵥ (Γ *ᵥ (Q *ᵥ x))) := by simp only [mulVec_mulVec, Matrix.mul_assoc]
        _ = (Q *ᵥ x) ⬝ᵥ (Γ *ᵥ (Q *ᵥ x)) := by rw [dotProduct_mulVec, vecMul_transpose]
    simpa only [star_trivial, heq] using hpos

private lemma witness_phi_one :
    harmonicRegressor ![Real.pi / 4, 3 * Real.pi / 4] 1 =
      ![Real.sqrt 2 / 2, Real.sqrt 2 / 2, -(Real.sqrt 2 / 2), Real.sqrt 2 / 2] := by
  let q : Fin 2 → ℝ := ![Real.pi / 4, 3 * Real.pi / 4]
  have h3c : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_four]
  have h3s : Real.sin (3 * Real.pi / 4) = Real.sqrt 2 / 2 := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_four]
  ext i
  fin_cases i
  · simpa [q, Real.cos_pi_div_four] using harmonicRegressor_even q 1 0 (by decide)
  · simpa [q, Real.sin_pi_div_four] using harmonicRegressor_odd q 1 0 (by decide)
  · simpa [q, h3c] using harmonicRegressor_even q 1 1 (by decide)
  · simpa [q, h3s] using harmonicRegressor_odd q 1 1 (by decide)

private lemma witness_phi_two :
    harmonicRegressor ![Real.pi / 4, 3 * Real.pi / 4] 2 = ![0, 1, 0, -1] := by
  let q : Fin 2 → ℝ := ![Real.pi / 4, 3 * Real.pi / 4]
  have h1c : Real.cos (Real.pi / 4 * 2) = 0 := by
    rw [show Real.pi / 4 * 2 = Real.pi / 2 by ring, Real.cos_pi_div_two]
  have h1s : Real.sin (Real.pi / 4 * 2) = 1 := by
    rw [show Real.pi / 4 * 2 = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have h2c : Real.cos (3 * Real.pi / 4 * 2) = 0 := by
    rw [show 3 * Real.pi / 4 * 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_two, neg_zero]
  have h2s : Real.sin (3 * Real.pi / 4 * 2) = -1 := by
    rw [show 3 * Real.pi / 4 * 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_two]
  ext i
  fin_cases i
  · simpa [q, h1c] using harmonicRegressor_even q 2 0 (by decide)
  · simpa [q, h1s] using harmonicRegressor_odd q 2 0 (by decide)
  · simpa [q, h2c] using harmonicRegressor_even q 2 1 (by decide)
  · simpa [q, h2s] using harmonicRegressor_odd q 2 1 (by decide)

private lemma witness_phi_three :
    harmonicRegressor ![Real.pi / 4, 3 * Real.pi / 4] 3 =
      ![-(Real.sqrt 2 / 2), Real.sqrt 2 / 2, Real.sqrt 2 / 2, Real.sqrt 2 / 2] := by
  let q : Fin 2 → ℝ := ![Real.pi / 4, 3 * Real.pi / 4]
  have h1c : Real.cos (Real.pi / 4 * 3) = -(Real.sqrt 2 / 2) := by
    rw [show Real.pi / 4 * 3 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_four]
  have h1s : Real.sin (Real.pi / 4 * 3) = Real.sqrt 2 / 2 := by
    rw [show Real.pi / 4 * 3 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_four]
  have h2c : Real.cos (3 * Real.pi / 4 * 3) = Real.sqrt 2 / 2 := by
    rw [show 3 * Real.pi / 4 * 3 = Real.pi / 4 + 2 * Real.pi by ring, Real.cos_add_two_pi,
      Real.cos_pi_div_four]
  have h2s : Real.sin (3 * Real.pi / 4 * 3) = Real.sqrt 2 / 2 := by
    rw [show 3 * Real.pi / 4 * 3 = Real.pi / 4 + 2 * Real.pi by ring, Real.sin_add_two_pi,
      Real.sin_pi_div_four]
  ext i
  fin_cases i
  · simpa [q, h1c] using harmonicRegressor_even q 3 0 (by decide)
  · simpa [q, h1s] using harmonicRegressor_odd q 3 0 (by decide)
  · simpa [q, h2c] using harmonicRegressor_even q 3 1 (by decide)
  · simpa [q, h2s] using harmonicRegressor_odd q 3 1 (by decide)

private lemma witness_phi_four :
    harmonicRegressor ![Real.pi / 4, 3 * Real.pi / 4] 4 = ![-1, 0, -1, 0] := by
  let q : Fin 2 → ℝ := ![Real.pi / 4, 3 * Real.pi / 4]
  have h1c : Real.cos (Real.pi / 4 * 4) = -1 := by
    rw [show Real.pi / 4 * 4 = Real.pi by ring, Real.cos_pi]
  have h1s : Real.sin (Real.pi / 4 * 4) = 0 := by
    rw [show Real.pi / 4 * 4 = Real.pi by ring, Real.sin_pi]
  have h2c : Real.cos (3 * Real.pi / 4 * 4) = -1 := by
    rw [show 3 * Real.pi / 4 * 4 = Real.pi + 2 * Real.pi by ring, Real.cos_add_two_pi,
      Real.cos_pi]
  have h2s : Real.sin (3 * Real.pi / 4 * 4) = 0 := by
    rw [show 3 * Real.pi / 4 * 4 = Real.pi + 2 * Real.pi by ring, Real.sin_add_two_pi,
      Real.sin_pi]
  ext i
  fin_cases i <;> dsimp
  · simpa [q, h1c] using harmonicRegressor_even q 4 0 (by decide)
  · simpa [q, h1s] using harmonicRegressor_odd q 4 0 (by decide)
  · rw [harmonicRegressor_apply]
    simpa [q] using h2c
  · rw [harmonicRegressor_apply]
    simpa [q] using h2s

private lemma harmonicRegressor_eq_neg_of_cos_sin {h : ℕ} (q : Fin (h + 1) → ℝ) (k₁ k₂ : ℕ)
    (hc : ∀ j : Fin (h + 1), Real.cos (q j * k₁) = -Real.cos (q j * k₂))
    (hs : ∀ j : Fin (h + 1), Real.sin (q j * k₁) = -Real.sin (q j * k₂)) :
    harmonicRegressor q k₁ = -harmonicRegressor q k₂ := by
  ext i
  rw [Pi.neg_apply, harmonicRegressor_apply, harmonicRegressor_apply]
  split_ifs
  · exact hc _
  · exact hs _

private lemma witness_phi_five :
    harmonicRegressor ![Real.pi / 4, 3 * Real.pi / 4] 5 =
      -harmonicRegressor ![Real.pi / 4, 3 * Real.pi / 4] 1 := by
  refine harmonicRegressor_eq_neg_of_cos_sin _ 5 1 (fun j ↦ ?_) (fun j ↦ ?_)
  · fin_cases j <;> dsimp <;> simp only [Nat.cast_one, mul_one]
    · rw [show Real.pi / 4 * 5 = Real.pi / 4 + Real.pi by ring, Real.cos_add_pi]
    · rw [show 3 * Real.pi / 4 * 5 = (3 * Real.pi / 4 + Real.pi) + 2 * Real.pi by ring,
        Real.cos_add_two_pi, Real.cos_add_pi]
  · fin_cases j <;> dsimp <;> simp only [Nat.cast_one, mul_one]
    · rw [show Real.pi / 4 * 5 = Real.pi / 4 + Real.pi by ring, Real.sin_add_pi]
    · rw [show 3 * Real.pi / 4 * 5 = (3 * Real.pi / 4 + Real.pi) + 2 * Real.pi by ring,
        Real.sin_add_two_pi, Real.sin_add_pi]

private lemma witness_phi_six :
    harmonicRegressor ![Real.pi / 4, 3 * Real.pi / 4] 6 =
      -harmonicRegressor ![Real.pi / 4, 3 * Real.pi / 4] 2 := by
  refine harmonicRegressor_eq_neg_of_cos_sin _ 6 2 (fun j ↦ ?_) (fun j ↦ ?_)
  · fin_cases j <;> dsimp
    · rw [show Real.pi / 4 * 6 = Real.pi / 4 * 2 + Real.pi by ring, Real.cos_add_pi]
    · rw [show 3 * Real.pi / 4 * 6 = (3 * Real.pi / 4 * 2 + Real.pi) + 2 * Real.pi by ring,
        Real.cos_add_two_pi, Real.cos_add_pi]
  · fin_cases j <;> dsimp
    · rw [show Real.pi / 4 * 6 = Real.pi / 4 * 2 + Real.pi by ring, Real.sin_add_pi]
    · rw [show 3 * Real.pi / 4 * 6 = (3 * Real.pi / 4 * 2 + Real.pi) + 2 * Real.pi by ring,
        Real.sin_add_two_pi, Real.sin_add_pi]

private lemma witness_basis_frame :
    let φ := harmonicRegressor ![Real.pi / 4, 3 * Real.pi / 4]
    vecMulVec (φ 1) (φ 1) + vecMulVec (φ 2) (φ 2) +
      vecMulVec (φ 3) (φ 3) + vecMulVec (φ 4) (φ 4) =
      (2 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  intro φ
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [φ, witness_phi_one, witness_phi_two, witness_phi_three, witness_phi_four] <;>
    nlinarith [hsq]

private lemma vecMulVec_neg_neg {n : Type*} (u : n → ℝ) :
    vecMulVec (-u) (-u) = vecMulVec u u := by
  ext i j
  simp [vecMulVec_apply]

private lemma posSemidef_vecMulVec_real {n : Type*} [Finite n] (u : n → ℝ) :
    (vecMulVec u u).PosSemidef := by
  have := Fintype.ofFinite n
  simpa using posSemidef_vecMulVec_self_star u

/-- **Concrete two-frequency (`h = 1`, `ℝ^4`) joint moving-window and rank-one witness**:
with `q = ![π / 4, 3π / 4]`, `w = 5`, `k = 6`, `lam = 1 / 2`, `θ_star = ![1, -2, 3, 4]`, and
`θ_prev = 0`, all moving-window regularity, positive-definiteness, invertibility, rank-two gain
inversion, two-endpoint oscillating-signal matching, extended orthogonality, strict weighted
mismatch decrease, and rank-one gain/Kaczmarz properties hold simultaneously. -/
theorem harmonicRegressor_movingWindow_fin_four_witness :
    Nontrivial (Fin 4) ∧
      let q : Fin 2 → ℝ := ![Real.pi / 4, 3 * Real.pi / 4]
      let lam : ℝ := 1 / 2
      let w : ℕ := 5
      let k : ℕ := 6
      let φ := harmonicRegressor q
      let θ_star : Fin 4 → ℝ := ![1, -2, 3, 4]
      let y := oscillatingSignal q θ_star
      let θ_prev : Fin 4 → ℝ := 0
      let A_prev := windowInfoMatrix lam w φ (k - 1)
      let A_curr := windowInfoMatrix lam w φ k
      let Q_k := windowEndpointMatrix lam w φ k
      let Γ_prev := A_prev⁻¹
      let S := windowCapacitanceMatrix lam Γ_prev Q_k
      let θ_curr := movingWindowKaczmarzUpdate Γ_prev Q_k (syntheticOutput lam w y k) θ_prev
      let Γ_rank1 := rankOneGainUpdate lam Γ_prev (φ k)
      let θ_rank1 := rankOneKaczmarzUpdate Γ_prev (φ k) (y k) θ_prev
      1 ≤ w ∧ w + 1 ≤ k ∧ 0 < lam ∧ lam ≤ 1 ∧
        A_prev.PosDef ∧ IsUnit A_prev ∧ A_curr.PosDef ∧ IsUnit A_curr ∧ IsUnit S ∧
        A_curr⁻¹ = rankTwoGainUpdate lam Γ_prev Q_k ∧
        IsUnit (Q_kᵀ * Γ_prev * Q_k) ∧
        Q_kᵀ *ᵥ θ_curr = syntheticOutput lam w y k ∧
        φ k ⬝ᵥ θ_curr = y k ∧
        φ (k - w) ⬝ᵥ θ_curr = y (k - w) ∧
        Q_kᵀ *ᵥ (θ_curr - θ_star) = 0 ∧
        (θ_curr - θ_star) ⬝ᵥ (A_prev *ᵥ (θ_curr - θ_star)) <
          (θ_prev - θ_star) ⬝ᵥ (A_prev *ᵥ (θ_prev - θ_star)) ∧
        IsUnit (lam • A_prev + vecMulVec (φ k) (φ k)) ∧
        (lam • A_prev + vecMulVec (φ k) (φ k))⁻¹ = Γ_rank1 ∧
        Γ_rank1.PosDef ∧
        φ k ⬝ᵥ θ_rank1 = y k ∧
        φ k ⬝ᵥ (θ_rank1 - θ_star) = 0 := by
  refine ⟨⟨0, 1, by decide⟩, ?_⟩
  intro q lam w k φ θ_star y θ_prev A_prev A_curr Q_k Γ_prev S θ_curr Γ_rank1 θ_rank1
  let v₁ := vecMulVec (φ 1) (φ 1)
  let v₂ := vecMulVec (φ 2) (φ 2)
  let v₃ := vecMulVec (φ 3) (φ 3)
  let v₄ := vecMulVec (φ 4) (φ 4)
  have h5 : φ 5 = -φ 1 := witness_phi_five
  have h6 : φ 6 = -φ 2 := witness_phi_six
  have hv5 : vecMulVec (φ 5) (φ 5) = v₁ := by rw [h5, vecMulVec_neg_neg]
  have hv6 : vecMulVec (φ 6) (φ 6) = v₂ := by rw [h6, vecMulVec_neg_neg]
  have hframe : v₁ + v₂ + v₃ + v₄ = (2 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) :=
    witness_basis_frame
  have hA_prev_eq :
      A_prev = (1 / 8 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) +
        ((1 : ℝ) • v₁ + (1 / 16 : ℝ) • v₂ + (3 / 16 : ℝ) • v₃ + (7 / 16 : ℝ) • v₄) := by
    have hIcc : Finset.Icc (6 - 1 - (5 - 1)) (6 - 1) = {1, 2, 3, 4, 5} := by decide
    simp only [A_prev, windowInfoMatrix_def, k, w, lam, hIcc]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [Nat.reduceSub, pow_zero, pow_one, one_smul]
    rw [hv5]
    have hbase : (1 / 8 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) =
        (1 / 16 : ℝ) • (v₁ + v₂ + v₃ + v₄) := by
      rw [hframe, smul_smul]; norm_num
    rw [hbase]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    norm_num; ring
  have hA_prev_pd : A_prev.PosDef := by
    rw [hA_prev_eq]
    refine ((PosDef.one (n := Fin 4) (R := ℝ)).smul (by norm_num)).add_posSemidef ?_
    exact ((((posSemidef_vecMulVec_real (φ 1)).smul (by norm_num)).add
      ((posSemidef_vecMulVec_real (φ 2)).smul (by norm_num))).add
      ((posSemidef_vecMulVec_real (φ 3)).smul (by norm_num))).add
      ((posSemidef_vecMulVec_real (φ 4)).smul (by norm_num))
  have hA_prev_unit : IsUnit A_prev := hA_prev_pd.isUnit
  have hA_curr_eq :
      A_curr = (1 / 8 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) +
        ((7 / 16 : ℝ) • v₁ + (1 : ℝ) • v₂ + (1 / 16 : ℝ) • v₃ + (3 / 16 : ℝ) • v₄) := by
    have hIcc : Finset.Icc (6 - (5 - 1)) 6 = {2, 3, 4, 5, 6} := by decide
    simp only [A_curr, windowInfoMatrix_def, k, w, lam, hIcc]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [Nat.reduceSub, pow_zero, pow_one, one_smul]
    rw [hv5, hv6]
    have hbase : (1 / 8 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) =
        (1 / 16 : ℝ) • (v₁ + v₂ + v₃ + v₄) := by
      rw [hframe, smul_smul]; norm_num
    rw [hbase]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    norm_num; ring
  have hA_curr_pd : A_curr.PosDef := by
    rw [hA_curr_eq]
    refine ((PosDef.one (n := Fin 4) (R := ℝ)).smul (by norm_num)).add_posSemidef ?_
    exact ((((posSemidef_vecMulVec_real (φ 1)).smul (by norm_num)).add
      ((posSemidef_vecMulVec_real (φ 2)).smul (by norm_num))).add
      ((posSemidef_vecMulVec_real (φ 3)).smul (by norm_num))).add
      ((posSemidef_vecMulVec_real (φ 4)).smul (by norm_num))
  have hA_curr_unit : IsUnit A_curr := hA_curr_pd.isUnit
  have hS_unit : IsUnit S :=
    (isUnit_windowInfoMatrix_iff_capacitance (w := w) (k := k) (by omega) (by omega)
      (by norm_num) φ hA_prev_unit).mp hA_curr_unit
  have hQ_inj : Function.Injective Q_k.mulVec := by
    intro x z hxz
    have h0 : Q_k *ᵥ (x - z) = 0 := by rw [mulVec_sub, hxz, sub_self]
    have hcomb : (x 0 - z 0) • φ 6 + (Real.sqrt (lam ^ w) * (x 1 - z 1)) • φ 1 = 0 := by
      ext i
      have hi := congrFun h0 i
      simp only [Q_k, k, w, mulVec, dotProduct, Fin.sum_univ_two, windowEndpointMatrix_apply_zero,
        windowEndpointMatrix_apply_one, downdatedRegressor_apply, Pi.sub_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
      linarith
    have h12 : φ 1 ⬝ᵥ φ 2 = 0 := by
      change harmonicRegressor q 1 ⬝ᵥ harmonicRegressor q 2 = 0
      rw [show q = ![Real.pi / 4, 3 * Real.pi / 4] from rfl, witness_phi_one, witness_phi_two]
      simp [dotProduct, Fin.sum_univ_four]
    have h22 : φ 2 ⬝ᵥ φ 2 = 2 := by
      have h := harmonicRegressor_dotProduct_self q 2
      push_cast at h
      linarith
    have h11 : φ 1 ⬝ᵥ φ 1 = 2 := by
      have h := harmonicRegressor_dotProduct_self q 1
      push_cast at h
      linarith
    have hx0 : x 0 = z 0 := by
      have hd := congrArg (φ 2 ⬝ᵥ ·) hcomb
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, h6, dotProduct_neg, h22,
        dotProduct_comm (φ 2) (φ 1), h12, dotProduct_zero, smul_eq_mul, smul_eq_mul,
        mul_zero, add_zero] at hd
      linarith
    have hx1 : x 1 = z 1 := by
      have hd := congrArg (φ 1 ⬝ᵥ ·) hcomb
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, h6, dotProduct_neg,
        h12, h11, dotProduct_zero, smul_eq_mul, smul_eq_mul,
        neg_zero, mul_zero, zero_add] at hd
      have hsqrt_ne : Real.sqrt (lam ^ w) ≠ 0 :=
        (Real.sqrt_pos.mpr (pow_pos (by norm_num : (0 : ℝ) < lam) w)).ne'
      have hmul0 : Real.sqrt (lam ^ w) * (x 1 - z 1) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_left hsqrt_ne)
    ext j
    fin_cases j
    · exact hx0
    · exact hx1
  have hGram_unit : IsUnit (Q_kᵀ * Γ_prev * Q_k) :=
    (posDef_transpose_mul_mul_of_injective hA_prev_pd.inv hQ_inj).isUnit
  have hne : Q_kᵀ *ᵥ θ_prev ≠ syntheticOutput lam w y k := by
    intro h
    have h0 := congrFun h 0
    have hy6 : y 6 = 6 := by
      rw [show y 6 = φ 6 ⬝ᵥ θ_star from oscillatingSignal_def q θ_star 6, h6,
        show φ 2 = ![0, 1, 0, -1] from witness_phi_two]
      simp [θ_star, dotProduct, Fin.sum_univ_four]
      norm_num
    simp [Q_k, k, θ_prev, hy6] at h0
  exact ⟨by omega, by omega, by norm_num, by norm_num,
    hA_prev_pd, hA_prev_unit, hA_curr_pd, hA_curr_unit, hS_unit,
    inv_windowInfoMatrix_eq_rankTwoGainUpdate (by omega) (by omega) (by norm_num) φ
      hA_prev_unit hA_curr_unit,
    hGram_unit,
    mulVec_transpose_movingWindowKaczmarzUpdate hGram_unit (syntheticOutput lam w y k) θ_prev,
    harmonicRegressor_dotProduct_curr_movingWindow hGram_unit θ_prev,
    harmonicRegressor_dotProduct_prev_movingWindow (by norm_num) hGram_unit θ_prev,
    harmonicRegressor_movingWindow_extended_orthogonality hGram_unit θ_prev,
    harmonicRegressor_windowInfoNormSq_sub_lt hA_prev_pd hGram_unit θ_prev hne,
    isUnit_smul_add_vecMulVec_of_posDef (by norm_num) hA_prev_pd (φ k),
    inv_smul_add_vecMulVec_eq_rankOneGainUpdate_of_posDef (by norm_num) hA_prev_pd (φ k),
    posDef_rankOneGainUpdate (by norm_num) hA_prev_pd.inv (φ k),
    harmonicRegressor_dotProduct_rankOneKaczmarzUpdate hA_prev_pd.inv q k (y k) θ_prev,
    harmonicRegressor_dotProduct_rankOneKaczmarzUpdate_sub_eq_zero hA_prev_pd.inv q k θ_prev
      θ_star⟩

end HarmonicMovingWindowSynthesis

end Papers.arxiv_2405_16903

