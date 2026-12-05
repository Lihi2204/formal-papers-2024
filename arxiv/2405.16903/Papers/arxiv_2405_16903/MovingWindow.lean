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

public import PaperLib.LinearAlgebra.Matrix.Woodbury
public import PaperLib.NumericalAnalysis.LinearAlgebra.Kaczmarz

/-!
# Moving-Window Kaczmarz Projection Algorithms and Rank-Two Woodbury Updates

Lean 4 formalization (with standard axioms) of Section 2 (and the accompanying overview in
Section 1) of Alexander Stotsky, *Kaczmarz Projection Algorithms in Moving Window: Performance
Improvement via Extended Orthogonality & Forgetting* (`arXiv:2405.16903v1`), building on
`PaperLib.LinearAlgebra.Matrix.Woodbury` and
`PaperLib.NumericalAnalysis.LinearAlgebra.Kaczmarz` over arbitrary finite index types
`{n : Type*} [Fintype n]`:

1. **Moving-window carriers & rank-two information matrix update**: downdated regressor
   `Papers.arxiv_2405_16903.downdatedRegressor`, two-column endpoint matrix
   `Papers.arxiv_2405_16903.windowEndpointMatrix`, hyperbolic signature matrix
   `Papers.arxiv_2405_16903.windowSignatureMatrix`, exponentially weighted moving-window information
   matrix `Papers.arxiv_2405_16903.windowInfoMatrix`, symmetry and positive semidefiniteness, and
   the exact rank-two updating/downdating recurrence
   `Papers.arxiv_2405_16903.windowInfoMatrix_eq_smul_add_rank_two`.
2. **Rank-two Woodbury capacitance & gain update**: indefinite capacitance matrix
   `Papers.arxiv_2405_16903.windowCapacitanceMatrix`, rank-two inverse gain update
   `Papers.arxiv_2405_16903.rankTwoGainUpdate`, bidirectional invertibility equivalence
   `Papers.arxiv_2405_16903.isUnit_smul_add_windowSignature_iff`, exact inverse identities
   `Papers.arxiv_2405_16903.inv_smul_add_windowSignature_eq_rankTwoGainUpdate` and
   `Papers.arxiv_2405_16903.inv_windowInfoMatrix_eq_rankTwoGainUpdate`, and the multi-step recursive
   gain trajectory `Papers.arxiv_2405_16903.rankTwoGainSeq_eq_inv_windowInfoMatrix`.
3. **Moving-window Kaczmarz parameter update, endpoint matching & extended orthogonality**:
   synthetic output `Papers.arxiv_2405_16903.syntheticOutput`, parameter update
   `Papers.arxiv_2405_16903.movingWindowKaczmarzUpdate` bridged to `Matrix.blockKaczmarzStep`,
   exact synthetic and two-endpoint output matching, extended parameter-mismatch orthogonality,
   unconditional forgetting-factor scaling invariance, and `Γ_{k-1}⁻¹`-weighted (`A_{k-1}`-metric)
   Pythagorean and variational optimality.
4. **Non-vacuity witness**: concrete non-degenerate `Fin 2` moving-window witness exhibiting
   positive-definite information matrices, indefinite invertible capacitance, exact rank-two gain
   inversion, two-endpoint matching, extended orthogonality, and strict weighted error reduction.

## Main declarations

* `Papers.arxiv_2405_16903.downdatedRegressor`, `Papers.arxiv_2405_16903.windowEndpointMatrix`,
  `Papers.arxiv_2405_16903.windowSignatureMatrix`,
  `Papers.arxiv_2405_16903.mul_windowSignatureMatrix_transpose_eq`,
  `Papers.arxiv_2405_16903.windowEndpointMatrix_mul_signature_transpose_eq`,
  `Papers.arxiv_2405_16903.windowInfoMatrix`, `Papers.arxiv_2405_16903.isSymm_windowInfoMatrix`,
  `Papers.arxiv_2405_16903.posSemidef_windowInfoMatrix`,
  `Papers.arxiv_2405_16903.windowInfoMatrix_eq_smul_add_rank_two`,
  `Papers.arxiv_2405_16903.windowInfoMatrix_eq_smul_add_rank_two_of_pos`.
* `Papers.arxiv_2405_16903.windowCapacitanceMatrix`,
  `Papers.arxiv_2405_16903.isSymm_windowCapacitanceMatrix`,
  `Papers.arxiv_2405_16903.rankTwoGainUpdate`, `Papers.arxiv_2405_16903.isSymm_rankTwoGainUpdate`,
  `Papers.arxiv_2405_16903.isUnit_smul_add_windowSignature_iff`,
  `Papers.arxiv_2405_16903.inv_smul_add_windowSignature_eq_rankTwoGainUpdate`,
  `Papers.arxiv_2405_16903.inv_smul_add_windowSignature_eq_rankTwoGainUpdate_of_isUnit`,
  `Papers.arxiv_2405_16903.mul_rankTwoGainUpdate_eq_one`,
  `Papers.arxiv_2405_16903.rankTwoGainUpdate_mul_eq_one`,
  `Papers.arxiv_2405_16903.isUnit_windowInfoMatrix_iff_capacitance`,
  `Papers.arxiv_2405_16903.inv_windowInfoMatrix_eq_rankTwoGainUpdate`,
  `Papers.arxiv_2405_16903.inv_windowInfoMatrix_eq_rankTwoGainUpdate_of_isUnit_capacitance`,
  `Papers.arxiv_2405_16903.windowInfoMatrix_mul_rankTwoGainUpdate_eq_one`,
  `Papers.arxiv_2405_16903.rankTwoGainUpdate_mul_windowInfoMatrix_eq_one`,
  `Papers.arxiv_2405_16903.rankTwoGainSeq`, `Papers.arxiv_2405_16903.isSymm_rankTwoGainSeq`,
  `Papers.arxiv_2405_16903.rankTwoGainSeq_eq_inv_windowInfoMatrix`.
* `Papers.arxiv_2405_16903.syntheticOutput`,
  `Papers.arxiv_2405_16903.mulVec_transpose_windowEndpointMatrix_eq_syntheticOutput`,
  `Papers.arxiv_2405_16903.movingWindowKaczmarzUpdate`,
  `Papers.arxiv_2405_16903.movingWindowKaczmarzUpdate_eq_blockKaczmarzStep`,
  `Papers.arxiv_2405_16903.mulVec_transpose_movingWindowKaczmarzUpdate`,
  `Papers.arxiv_2405_16903.dotProduct_curr_movingWindowKaczmarzUpdate`,
  `Papers.arxiv_2405_16903.dotProduct_prev_movingWindowKaczmarzUpdate`,
  `Papers.arxiv_2405_16903.movingWindowKaczmarzUpdate_extended_orthogonality`,
  `Papers.arxiv_2405_16903.windowEndpointMatrix_extended_orthogonality`,
  `Papers.arxiv_2405_16903.dotProduct_curr_movingWindowKaczmarzUpdate_sub`,
  `Papers.arxiv_2405_16903.dotProduct_prev_movingWindowKaczmarzUpdate_sub`,
  `Papers.arxiv_2405_16903.movingWindowKaczmarzUpdate_forgetting_invariant`,
  `Papers.arxiv_2405_16903.weightedNormSq_sub_eq_movingWindowKaczmarzUpdate_add`,
  `Papers.arxiv_2405_16903.windowInfoNormSq_sub_eq_movingWindowKaczmarzUpdate_add`,
  `Papers.arxiv_2405_16903.weightedNormSq_movingWindowKaczmarzUpdate_sub_le`,
  `Papers.arxiv_2405_16903.weightedNormSq_movingWindowKaczmarzUpdate_sub_lt`,
  `Papers.arxiv_2405_16903.isLeast_weightedNormSq_sub_movingWindowKaczmarzUpdate`.
* `Papers.arxiv_2405_16903.movingWindow_nonvacuous_fin_two_witness`.

## Source correspondence

Corresponds to `Kacz_Arxiv.tex` (`arXiv:2405.16903v1`), Section 1
(lines 167–170) and Section 2 (lines 173–198):
* Line 184 (`φ̃_{k-w} = √(λ^w) φ_{k-w}`): `Papers.arxiv_2405_16903.downdatedRegressor`.
* Lines 185–188 (Equation (1)): `Papers.arxiv_2405_16903.windowEndpointMatrix`,
  `Papers.arxiv_2405_16903.windowSignatureMatrix`, `Papers.arxiv_2405_16903.windowInfoMatrix`,
  `Papers.arxiv_2405_16903.windowEndpointMatrix_mul_signature_transpose_eq`,
  `Papers.arxiv_2405_16903.windowInfoMatrix_eq_smul_add_rank_two`,
  `Papers.arxiv_2405_16903.windowInfoMatrix_eq_smul_add_rank_two_of_pos`.
* Lines 190–194, 197 (Equation (2)): `Papers.arxiv_2405_16903.windowCapacitanceMatrix`,
  `Papers.arxiv_2405_16903.rankTwoGainUpdate`,
  `Papers.arxiv_2405_16903.isUnit_smul_add_windowSignature_iff`,
  `Papers.arxiv_2405_16903.inv_smul_add_windowSignature_eq_rankTwoGainUpdate`,
  `Papers.arxiv_2405_16903.inv_windowInfoMatrix_eq_rankTwoGainUpdate`,
  `Papers.arxiv_2405_16903.rankTwoGainSeq`,
  `Papers.arxiv_2405_16903.rankTwoGainSeq_eq_inv_windowInfoMatrix`.
* Lines 169–170, 195–198 (Equation (3), two-endpoint output matching & extended orthogonality):
  `Papers.arxiv_2405_16903.syntheticOutput`, `Papers.arxiv_2405_16903.movingWindowKaczmarzUpdate`,
  `Papers.arxiv_2405_16903.movingWindowKaczmarzUpdate_eq_blockKaczmarzStep`,
  `Papers.arxiv_2405_16903.mulVec_transpose_movingWindowKaczmarzUpdate`,
  `Papers.arxiv_2405_16903.dotProduct_curr_movingWindowKaczmarzUpdate`,
  `Papers.arxiv_2405_16903.dotProduct_prev_movingWindowKaczmarzUpdate`,
  `Papers.arxiv_2405_16903.movingWindowKaczmarzUpdate_extended_orthogonality`,
  `Papers.arxiv_2405_16903.windowEndpointMatrix_extended_orthogonality`,
  `Papers.arxiv_2405_16903.dotProduct_curr_movingWindowKaczmarzUpdate_sub`,
  `Papers.arxiv_2405_16903.dotProduct_prev_movingWindowKaczmarzUpdate_sub`,
  `Papers.arxiv_2405_16903.movingWindowKaczmarzUpdate_forgetting_invariant`,
  `Papers.arxiv_2405_16903.weightedNormSq_sub_eq_movingWindowKaczmarzUpdate_add`,
  `Papers.arxiv_2405_16903.windowInfoNormSq_sub_eq_movingWindowKaczmarzUpdate_add`.
-/

@[expose] public section

namespace Papers.arxiv_2405_16903

open Matrix

/-! ### 1. Moving-Window Carriers and Rank-Two Information Matrix Update -/

section MovingWindowCarriers

variable {n : Type*}

/-- Exponentially downdated regressor `Real.sqrt (lam ^ w) • φ_old` leaving a moving window of
length `w` with forgetting factor `lam`. -/
noncomputable def downdatedRegressor (lam : ℝ) (w : ℕ) (φ_old : n → ℝ) : n → ℝ :=
  Real.sqrt (lam ^ w) • φ_old

/-- Definitional formula for `Papers.arxiv_2405_16903.downdatedRegressor`. -/
theorem downdatedRegressor_def (lam : ℝ) (w : ℕ) (φ_old : n → ℝ) :
    downdatedRegressor lam w φ_old = Real.sqrt (lam ^ w) • φ_old := rfl

@[simp, grind =]
theorem downdatedRegressor_apply (lam : ℝ) (w : ℕ) (φ_old : n → ℝ) (i : n) :
    downdatedRegressor lam w φ_old i = Real.sqrt (lam ^ w) * φ_old i := rfl

@[simp, grind =]
theorem downdatedRegressor_zero_right (lam : ℝ) (w : ℕ) :
    downdatedRegressor lam w (0 : n → ℝ) = 0 := by
  simp [downdatedRegressor_def]

@[simp, grind =]
theorem downdatedRegressor_one_left (w : ℕ) (φ_old : n → ℝ) :
    downdatedRegressor 1 w φ_old = φ_old := by
  simp [downdatedRegressor_def]

@[simp, grind =]
theorem downdatedRegressor_zero_window (lam : ℝ) (φ_old : n → ℝ) :
    downdatedRegressor lam 0 φ_old = φ_old := by
  simp [downdatedRegressor_def]

/-- Two-column endpoint matrix `[φ k, downdatedRegressor lam w (φ (k - w))]` pairing the entering
regressor at step `k` with the exponentially downdated exiting regressor at step `k - w`. -/
noncomputable def windowEndpointMatrix (lam : ℝ) (w : ℕ) (φ : ℕ → n → ℝ) (k : ℕ) :
    Matrix n (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if j = 0 then φ k i else downdatedRegressor lam w (φ (k - w)) i

/-- Definitional formula for `Papers.arxiv_2405_16903.windowEndpointMatrix`. -/
theorem windowEndpointMatrix_def (lam : ℝ) (w : ℕ) (φ : ℕ → n → ℝ) (k : ℕ) :
    windowEndpointMatrix lam w φ k =
      Matrix.of fun i j ↦ if j = 0 then φ k i else downdatedRegressor lam w (φ (k - w)) i := rfl

@[simp, grind =]
theorem windowEndpointMatrix_apply_zero (lam : ℝ) (w : ℕ) (φ : ℕ → n → ℝ) (k : ℕ) (i : n) :
    windowEndpointMatrix lam w φ k i 0 = φ k i := rfl

@[simp, grind =]
theorem windowEndpointMatrix_apply_one (lam : ℝ) (w : ℕ) (φ : ℕ → n → ℝ) (k : ℕ) (i : n) :
    windowEndpointMatrix lam w φ k i 1 = downdatedRegressor lam w (φ (k - w)) i := rfl

/-- Action of `(windowEndpointMatrix lam w φ k)ᵀ` on a parameter vector `θ`. -/
theorem mulVec_transpose_windowEndpointMatrix [Fintype n] (lam : ℝ) (w : ℕ) (φ : ℕ → n → ℝ)
    (k : ℕ) (θ : n → ℝ) :
    (windowEndpointMatrix lam w φ k)ᵀ *ᵥ θ =
      ![φ k ⬝ᵥ θ, downdatedRegressor lam w (φ (k - w)) ⬝ᵥ θ] := by
  ext j
  fin_cases j <;> simp [mulVec, dotProduct]

@[simp, grind =]
theorem mulVec_transpose_windowEndpointMatrix_zero [Fintype n] (lam : ℝ) (w : ℕ) (φ : ℕ → n → ℝ)
    (k : ℕ) (θ : n → ℝ) :
    ((windowEndpointMatrix lam w φ k)ᵀ *ᵥ θ) 0 = φ k ⬝ᵥ θ := by
  rw [mulVec_transpose_windowEndpointMatrix]; rfl

@[simp, grind =]
theorem mulVec_transpose_windowEndpointMatrix_one [Fintype n] (lam : ℝ) (w : ℕ) (φ : ℕ → n → ℝ)
    (k : ℕ) (θ : n → ℝ) :
    ((windowEndpointMatrix lam w φ k)ᵀ *ᵥ θ) 1 =
      Real.sqrt (lam ^ w) * (φ (k - w) ⬝ᵥ θ) := by
  rw [mulVec_transpose_windowEndpointMatrix]
  simp [downdatedRegressor_def, smul_dotProduct]

/-- Hyperbolic `2 × 2` signature matrix `diag[1, -1]` for simultaneous rank-one updating and
rank-one downdating. -/
def windowSignatureMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  diagonal ![1, -1]

/-- Definitional formula for `Papers.arxiv_2405_16903.windowSignatureMatrix`. -/
theorem windowSignatureMatrix_def :
    windowSignatureMatrix = diagonal ![1, -1] := rfl

@[simp, grind =]
theorem windowSignatureMatrix_apply_zero_zero : windowSignatureMatrix 0 0 = 1 := rfl

@[simp, grind =]
theorem windowSignatureMatrix_apply_one_one : windowSignatureMatrix 1 1 = -1 := rfl

@[simp, grind =]
theorem windowSignatureMatrix_apply_zero_one : windowSignatureMatrix 0 1 = 0 := by
  simp [windowSignatureMatrix_def]

@[simp, grind =]
theorem windowSignatureMatrix_apply_one_zero : windowSignatureMatrix 1 0 = 0 := by
  simp [windowSignatureMatrix_def]

@[simp, grind =]
theorem windowSignatureMatrix_mul_self :
    windowSignatureMatrix * windowSignatureMatrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

@[simp, grind =]
theorem windowSignatureMatrix_transpose :
    windowSignatureMatrixᵀ = windowSignatureMatrix := by
  rw [windowSignatureMatrix_def, diagonal_transpose]

/-- `Papers.arxiv_2405_16903.windowSignatureMatrix` is invertible. -/
theorem isUnit_windowSignatureMatrix : IsUnit windowSignatureMatrix :=
  ⟨⟨windowSignatureMatrix, windowSignatureMatrix, windowSignatureMatrix_mul_self,
    windowSignatureMatrix_mul_self⟩, rfl⟩

@[simp, grind =]
theorem inv_windowSignatureMatrix :
    windowSignatureMatrix⁻¹ = windowSignatureMatrix :=
  Matrix.inv_eq_right_inv windowSignatureMatrix_mul_self

/-- Outer-product expansion of `Q * windowSignatureMatrix * Qᵀ` as the difference of rank-one
column outer products. -/
theorem mul_windowSignatureMatrix_transpose_eq (Q : Matrix n (Fin 2) ℝ) :
    Q * windowSignatureMatrix * Qᵀ =
      vecMulVec (fun i ↦ Q i 0) (fun i ↦ Q i 0) - vecMulVec (fun i ↦ Q i 1) (fun i ↦ Q i 1) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.transpose_apply, vecMulVec_apply,
    Fin.sum_univ_two, windowSignatureMatrix_apply_zero_zero,
    windowSignatureMatrix_apply_zero_one, windowSignatureMatrix_apply_one_zero,
    windowSignatureMatrix_apply_one_one]
  ring

/-- For `0 ≤ lam`, `Q_k * windowSignatureMatrix * Q_kᵀ` equals the entering rank-one outer product
minus `lam ^ w` times the exiting rank-one outer product. -/
theorem windowEndpointMatrix_mul_signature_transpose_eq {lam : ℝ} (hlam : 0 ≤ lam) (w : ℕ)
    (φ : ℕ → n → ℝ) (k : ℕ) :
    windowEndpointMatrix lam w φ k * windowSignatureMatrix *
        (windowEndpointMatrix lam w φ k)ᵀ =
      vecMulVec (φ k) (φ k) - lam ^ w • vecMulVec (φ (k - w)) (φ (k - w)) := by
  rw [mul_windowSignatureMatrix_transpose_eq]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply,
    windowEndpointMatrix_apply_zero, windowEndpointMatrix_apply_one, downdatedRegressor_apply,
    smul_eq_mul]
  have hsq : Real.sqrt (lam ^ w) * Real.sqrt (lam ^ w) = lam ^ w :=
    Real.mul_self_sqrt (pow_nonneg hlam w)
  congr 1
  calc Real.sqrt (lam ^ w) * φ (k - w) i * (Real.sqrt (lam ^ w) * φ (k - w) j)
      = (Real.sqrt (lam ^ w) * Real.sqrt (lam ^ w)) * (φ (k - w) i * φ (k - w) j) := by ring
    _ = lam ^ w * (φ (k - w) i * φ (k - w) j) := by rw [hsq]

/-- Exponentially weighted moving-window information matrix over indices `j ∈ [k - (w - 1), k]`
with forgetting factor `lam` and window length `w`. -/
def windowInfoMatrix (lam : ℝ) (w : ℕ) (φ : ℕ → n → ℝ) (k : ℕ) : Matrix n n ℝ :=
  ∑ j ∈ Finset.Icc (k - (w - 1)) k, lam ^ (k - j) • vecMulVec (φ j) (φ j)

/-- Definitional formula for `Papers.arxiv_2405_16903.windowInfoMatrix`. -/
theorem windowInfoMatrix_def (lam : ℝ) (w : ℕ) (φ : ℕ → n → ℝ) (k : ℕ) :
    windowInfoMatrix lam w φ k =
      ∑ j ∈ Finset.Icc (k - (w - 1)) k, lam ^ (k - j) • vecMulVec (φ j) (φ j) := rfl

/-- `Papers.arxiv_2405_16903.windowInfoMatrix` is symmetric for every `lam`, `w`, `φ`, and `k`. -/
theorem isSymm_windowInfoMatrix (lam : ℝ) (w : ℕ) (φ : ℕ → n → ℝ) (k : ℕ) :
    (windowInfoMatrix lam w φ k).IsSymm := by
  rw [IsSymm, windowInfoMatrix_def]
  simp only [Matrix.transpose_sum, Matrix.transpose_smul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  congr 1
  ext i j
  simp [vecMulVec_apply, mul_comm]

/-- For `0 ≤ lam`, `Papers.arxiv_2405_16903.windowInfoMatrix` is positive semidefinite. -/
theorem posSemidef_windowInfoMatrix [Finite n] {lam : ℝ} (hlam : 0 ≤ lam) (w : ℕ)
    (φ : ℕ → n → ℝ) (k : ℕ) :
    (windowInfoMatrix lam w φ k).PosSemidef := by
  classical
  have := Fintype.ofFinite n
  rw [windowInfoMatrix_def]
  induction (Finset.Icc (k - (w - 1)) k) using Finset.induction_on with
  | empty => simp [PosSemidef.zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      have hv : (vecMulVec (φ a) (φ a)).PosSemidef := by
        simpa using posSemidef_vecMulVec_self_star (φ a)
      exact (hv.smul (pow_nonneg hlam _)).add ih

/-- **Rank-two moving-window information matrix recurrence**: for `1 ≤ w`, `w + 1 ≤ k`, and
`0 ≤ lam`, `windowInfoMatrix lam w φ k` equals `lam • windowInfoMatrix lam w φ (k - 1)` plus
the hyperbolic rank-two outer product `Q_k * windowSignatureMatrix * Q_kᵀ`. -/
theorem windowInfoMatrix_eq_smul_add_rank_two {w k : ℕ} (hw : 1 ≤ w) (hk : w + 1 ≤ k)
    {lam : ℝ} (hlam : 0 ≤ lam) (φ : ℕ → n → ℝ) :
    windowInfoMatrix lam w φ k =
      lam • windowInfoMatrix lam w φ (k - 1) +
        windowEndpointMatrix lam w φ k * windowSignatureMatrix *
          (windowEndpointMatrix lam w φ k)ᵀ := by
  let a : ℕ := k - w
  let b : ℕ := k - 1
  let mid : Finset ℕ := Finset.Icc (a + 1) b
  have hmem_k : k ∉ mid := by simp [mid]; omega
  have hmem_a : a ∉ mid := by simp [mid]
  have hIcc_curr : Finset.Icc (k - (w - 1)) k = insert k mid := by
    ext j; simp only [Finset.mem_insert, Finset.mem_Icc, mid]; omega
  have hIcc_prev : Finset.Icc ((k - 1) - (w - 1)) (k - 1) = insert a mid := by
    ext j; simp only [Finset.mem_insert, Finset.mem_Icc, mid]; omega
  have hmid :
      lam • (∑ j ∈ mid, lam ^ (b - j) • vecMulVec (φ j) (φ j)) =
        ∑ j ∈ mid, lam ^ (k - j) • vecMulVec (φ j) (φ j) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjb : j ≤ b := (Finset.mem_Icc.mp hj).2
    have hpow : k - j = (b - j) + 1 := by omega
    rw [smul_smul, hpow, pow_succ']
  have hcurr :
      windowInfoMatrix lam w φ k =
        vecMulVec (φ k) (φ k) + ∑ j ∈ mid, lam ^ (k - j) • vecMulVec (φ j) (φ j) := by
    rw [windowInfoMatrix_def, hIcc_curr, Finset.sum_insert hmem_k, Nat.sub_self, pow_zero,
      one_smul]
  have hprev :
      lam • windowInfoMatrix lam w φ (k - 1) =
        lam ^ w • vecMulVec (φ a) (φ a) +
          ∑ j ∈ mid, lam ^ (k - j) • vecMulVec (φ j) (φ j) := by
    rw [windowInfoMatrix_def, hIcc_prev, Finset.sum_insert hmem_a, smul_add, smul_smul]
    have hpow_w : b - a + 1 = w := by omega
    rw [show lam * lam ^ (b - a) = lam ^ w by rw [← pow_succ', hpow_w], hmid]
  rw [hcurr, hprev, windowEndpointMatrix_mul_signature_transpose_eq hlam w φ k]
  abel

/-- Positive-forgetting-factor specialization (`0 < lam`) of
`Papers.arxiv_2405_16903.windowInfoMatrix_eq_smul_add_rank_two`. -/
theorem windowInfoMatrix_eq_smul_add_rank_two_of_pos {w k : ℕ} (hw : 1 ≤ w) (hk : w + 1 ≤ k)
    {lam : ℝ} (hlam : 0 < lam) (φ : ℕ → n → ℝ) :
    windowInfoMatrix lam w φ k =
      lam • windowInfoMatrix lam w φ (k - 1) +
        windowEndpointMatrix lam w φ k * windowSignatureMatrix *
          (windowEndpointMatrix lam w φ k)ᵀ :=
  windowInfoMatrix_eq_smul_add_rank_two hw hk hlam.le φ

end MovingWindowCarriers

/-! ### 2. Rank-Two Woodbury Capacitance and Gain Matrix Update -/

section RankTwoWoodburyGain

variable {n : Type*} [Fintype n]

/-- Indefinite `2 × 2` capacitance matrix `lam • windowSignatureMatrix + Q_kᵀ * Γ_prev * Q_k`. -/
def windowCapacitanceMatrix (lam : ℝ) (Γ_prev : Matrix n n ℝ) (Q_k : Matrix n (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  lam • windowSignatureMatrix + Q_kᵀ * Γ_prev * Q_k

/-- Definitional formula for `Papers.arxiv_2405_16903.windowCapacitanceMatrix`. -/
theorem windowCapacitanceMatrix_def (lam : ℝ) (Γ_prev : Matrix n n ℝ)
    (Q_k : Matrix n (Fin 2) ℝ) :
    windowCapacitanceMatrix lam Γ_prev Q_k =
      lam • windowSignatureMatrix + Q_kᵀ * Γ_prev * Q_k := rfl

/-- Entrywise formula for `Papers.arxiv_2405_16903.windowCapacitanceMatrix`. -/
theorem windowCapacitanceMatrix_apply (lam : ℝ) (Γ_prev : Matrix n n ℝ)
    (Q_k : Matrix n (Fin 2) ℝ) (a b : Fin 2) :
    windowCapacitanceMatrix lam Γ_prev Q_k a b =
      lam * windowSignatureMatrix a b +
        (fun i ↦ Q_k i a) ⬝ᵥ (Γ_prev *ᵥ (fun i ↦ Q_k i b)) := by
  rw [windowCapacitanceMatrix_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  congr 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, mulVec, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

@[simp, grind =]
theorem windowCapacitanceMatrix_apply_zero_zero (lam : ℝ) (Γ_prev : Matrix n n ℝ)
    (Q_k : Matrix n (Fin 2) ℝ) :
    windowCapacitanceMatrix lam Γ_prev Q_k 0 0 =
      lam + (fun i ↦ Q_k i 0) ⬝ᵥ (Γ_prev *ᵥ (fun i ↦ Q_k i 0)) := by
  simp [windowCapacitanceMatrix_apply]

@[simp, grind =]
theorem windowCapacitanceMatrix_apply_zero_one (lam : ℝ) (Γ_prev : Matrix n n ℝ)
    (Q_k : Matrix n (Fin 2) ℝ) :
    windowCapacitanceMatrix lam Γ_prev Q_k 0 1 =
      (fun i ↦ Q_k i 0) ⬝ᵥ (Γ_prev *ᵥ (fun i ↦ Q_k i 1)) := by
  simp [windowCapacitanceMatrix_apply]

@[simp, grind =]
theorem windowCapacitanceMatrix_apply_one_zero (lam : ℝ) (Γ_prev : Matrix n n ℝ)
    (Q_k : Matrix n (Fin 2) ℝ) :
    windowCapacitanceMatrix lam Γ_prev Q_k 1 0 =
      (fun i ↦ Q_k i 1) ⬝ᵥ (Γ_prev *ᵥ (fun i ↦ Q_k i 0)) := by
  simp [windowCapacitanceMatrix_apply]

@[simp, grind =]
theorem windowCapacitanceMatrix_apply_one_one (lam : ℝ) (Γ_prev : Matrix n n ℝ)
    (Q_k : Matrix n (Fin 2) ℝ) :
    windowCapacitanceMatrix lam Γ_prev Q_k 1 1 =
      -lam + (fun i ↦ Q_k i 1) ⬝ᵥ (Γ_prev *ᵥ (fun i ↦ Q_k i 1)) := by
  simp [windowCapacitanceMatrix_apply]

/-- When `Γ_prev` is symmetric, `windowCapacitanceMatrix lam Γ_prev Q_k` is symmetric. -/
theorem isSymm_windowCapacitanceMatrix {Γ_prev : Matrix n n ℝ} (hΓ : Γ_prev.IsSymm)
    (lam : ℝ) (Q_k : Matrix n (Fin 2) ℝ) :
    (windowCapacitanceMatrix lam Γ_prev Q_k).IsSymm := by
  rw [IsSymm, windowCapacitanceMatrix_def, transpose_add, transpose_smul,
    windowSignatureMatrix_transpose, transpose_mul, transpose_mul, transpose_transpose, hΓ.eq,
    Matrix.mul_assoc]

/-- Rank-two Woodbury gain matrix update
`(1 / lam) • (Γ_prev - Γ_prev * Q_k * (windowCapacitanceMatrix lam Γ_prev Q_k)⁻¹ * Q_kᵀ * Γ_prev)`.
-/
noncomputable def rankTwoGainUpdate (lam : ℝ) (Γ_prev : Matrix n n ℝ)
    (Q_k : Matrix n (Fin 2) ℝ) : Matrix n n ℝ :=
  (1 / lam) •
    (Γ_prev - Γ_prev * Q_k * (windowCapacitanceMatrix lam Γ_prev Q_k)⁻¹ * Q_kᵀ * Γ_prev)

/-- Definitional formula for `Papers.arxiv_2405_16903.rankTwoGainUpdate`. -/
theorem rankTwoGainUpdate_def (lam : ℝ) (Γ_prev : Matrix n n ℝ) (Q_k : Matrix n (Fin 2) ℝ) :
    rankTwoGainUpdate lam Γ_prev Q_k =
      (1 / lam) •
        (Γ_prev -
          Γ_prev * Q_k * (windowCapacitanceMatrix lam Γ_prev Q_k)⁻¹ * Q_kᵀ * Γ_prev) := rfl

/-- When `Γ_prev` is symmetric, `rankTwoGainUpdate lam Γ_prev Q_k` is symmetric. -/
theorem isSymm_rankTwoGainUpdate {Γ_prev : Matrix n n ℝ} (hΓ : Γ_prev.IsSymm)
    (lam : ℝ) (Q_k : Matrix n (Fin 2) ℝ) :
    (rankTwoGainUpdate lam Γ_prev Q_k).IsSymm := by
  have hS : (windowCapacitanceMatrix lam Γ_prev Q_k)⁻¹ᵀ =
      (windowCapacitanceMatrix lam Γ_prev Q_k)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, (isSymm_windowCapacitanceMatrix hΓ lam Q_k).eq]
  rw [IsSymm, rankTwoGainUpdate_def, transpose_smul, transpose_sub]
  congr 1
  rw [hΓ.eq]
  congr 1
  simp only [transpose_mul, transpose_transpose, hΓ.eq, hS, Matrix.mul_assoc]

section WoodburyGainInverse

variable [DecidableEq n]

private lemma isUnit_smul_iff_of_ne_zero {m : Type*} [Fintype m] [DecidableEq m]
    {c : ℝ} (hc : c ≠ 0) (A : Matrix m m ℝ) : IsUnit (c • A) ↔ IsUnit A := by
  have hsmul : c • A = (c • (1 : Matrix m m ℝ)) * A := by rw [Matrix.smul_mul, Matrix.one_mul]
  have hcU : IsUnit (c • (1 : Matrix m m ℝ)) :=
    ⟨⟨c • 1, c⁻¹ • 1, by simp [smul_smul, hc], by simp [smul_smul, hc]⟩, rfl⟩
  rw [hsmul, IsUnit.mul_iff]
  exact and_iff_right hcU

private lemma inv_smul_eq_of_isUnit {m : Type*} [Fintype m] [DecidableEq m]
    {c : ℝ} (hc : c ≠ 0) {A : Matrix m m ℝ} (hA : IsUnit A) :
    (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  have hAdet : IsUnit A.det := (isUnit_iff_isUnit_det _).mp hA
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
    mul_nonsing_inv _ hAdet]

private lemma capacitance_woodbury_eq {lam : ℝ} (hlam : lam ≠ 0) {A_prev : Matrix n n ℝ}
    (hA : IsUnit A_prev) (Q_k : Matrix n (Fin 2) ℝ) :
    windowSignatureMatrix⁻¹ + Q_kᵀ * (lam • A_prev)⁻¹ * Q_k =
      lam⁻¹ • windowCapacitanceMatrix lam A_prev⁻¹ Q_k := by
  rw [inv_windowSignatureMatrix, inv_smul_eq_of_isUnit hlam hA, windowCapacitanceMatrix_def,
    smul_add, smul_smul, inv_mul_cancel₀ hlam, one_smul, Matrix.mul_smul, Matrix.smul_mul]

/-- **Bidirectional Woodbury invertibility equivalence**: for `lam ≠ 0` and invertible `A_prev`,
`lam • A_prev + Q_k * windowSignatureMatrix * Q_kᵀ` is invertible if and only if the `2 × 2`
capacitance matrix `windowCapacitanceMatrix lam A_prev⁻¹ Q_k` is invertible. -/
theorem isUnit_smul_add_windowSignature_iff {lam : ℝ} (hlam : lam ≠ 0)
    {A_prev : Matrix n n ℝ} (hA : IsUnit A_prev) (Q_k : Matrix n (Fin 2) ℝ) :
    IsUnit (lam • A_prev + Q_k * windowSignatureMatrix * Q_kᵀ) ↔
      IsUnit (windowCapacitanceMatrix lam A_prev⁻¹ Q_k) := by
  have hlamA : IsUnit (lam • A_prev) := (isUnit_smul_iff_of_ne_zero hlam A_prev).mpr hA
  rw [isUnit_add_mul_mul_iff Q_k Q_kᵀ hlamA isUnit_windowSignatureMatrix,
    capacitance_woodbury_eq hlam hA Q_k, isUnit_smul_iff_of_ne_zero (inv_ne_zero hlam)]

/-- **Rank-two Woodbury gain inverse identity** assuming invertibility of the `2 × 2` capacitance
matrix `windowCapacitanceMatrix lam A_prev⁻¹ Q_k`. -/
theorem inv_smul_add_windowSignature_eq_rankTwoGainUpdate {lam : ℝ} (hlam : lam ≠ 0)
    {A_prev : Matrix n n ℝ} (hA : IsUnit A_prev) {Q_k : Matrix n (Fin 2) ℝ}
    (hS : IsUnit (windowCapacitanceMatrix lam A_prev⁻¹ Q_k)) :
    (lam • A_prev + Q_k * windowSignatureMatrix * Q_kᵀ)⁻¹ =
      rankTwoGainUpdate lam A_prev⁻¹ Q_k := by
  have hlamA : IsUnit (lam • A_prev) := (isUnit_smul_iff_of_ne_zero hlam A_prev).mpr hA
  have hC : IsUnit (windowSignatureMatrix⁻¹ + Q_kᵀ * (lam • A_prev)⁻¹ * Q_k) := by
    rw [capacitance_woodbury_eq hlam hA Q_k, isUnit_smul_iff_of_ne_zero (inv_ne_zero hlam)]
    exact hS
  rw [add_mul_mul_inv_eq_sub (lam • A_prev) Q_k windowSignatureMatrix Q_kᵀ hlamA
    isUnit_windowSignatureMatrix hC]
  rw [capacitance_woodbury_eq hlam hA Q_k, inv_smul_eq_of_isUnit hlam hA,
    inv_smul_eq_of_isUnit (inv_ne_zero hlam) hS, inv_inv, rankTwoGainUpdate_def, one_div]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [mul_inv_cancel₀ hlam, mul_one, ← smul_sub]

/-- **Rank-two Woodbury gain inverse identity** assuming invertibility of
`lam • A_prev + Q_k * windowSignatureMatrix * Q_kᵀ`. -/
theorem inv_smul_add_windowSignature_eq_rankTwoGainUpdate_of_isUnit {lam : ℝ} (hlam : lam ≠ 0)
    {A_prev : Matrix n n ℝ} (hA : IsUnit A_prev) {Q_k : Matrix n (Fin 2) ℝ}
    (hAk : IsUnit (lam • A_prev + Q_k * windowSignatureMatrix * Q_kᵀ)) :
    (lam • A_prev + Q_k * windowSignatureMatrix * Q_kᵀ)⁻¹ =
      rankTwoGainUpdate lam A_prev⁻¹ Q_k :=
  inv_smul_add_windowSignature_eq_rankTwoGainUpdate hlam hA
    ((isUnit_smul_add_windowSignature_iff hlam hA Q_k).mp hAk)

/-- Right inverse check: `(lam • A_prev + Q_k * windowSignatureMatrix * Q_kᵀ) * Γ_k = 1` when
`Γ_k = rankTwoGainUpdate lam A_prev⁻¹ Q_k`. -/
theorem mul_rankTwoGainUpdate_eq_one {lam : ℝ} (hlam : lam ≠ 0) {A_prev : Matrix n n ℝ}
    (hA : IsUnit A_prev) {Q_k : Matrix n (Fin 2) ℝ}
    (hS : IsUnit (windowCapacitanceMatrix lam A_prev⁻¹ Q_k)) :
    (lam • A_prev + Q_k * windowSignatureMatrix * Q_kᵀ) *
        rankTwoGainUpdate lam A_prev⁻¹ Q_k = 1 := by
  have hAk : IsUnit (lam • A_prev + Q_k * windowSignatureMatrix * Q_kᵀ) :=
    (isUnit_smul_add_windowSignature_iff hlam hA Q_k).mpr hS
  rw [← inv_smul_add_windowSignature_eq_rankTwoGainUpdate hlam hA hS]
  exact Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hAk)

/-- Left inverse check: `Γ_k * (lam • A_prev + Q_k * windowSignatureMatrix * Q_kᵀ) = 1` when
`Γ_k = rankTwoGainUpdate lam A_prev⁻¹ Q_k`. -/
theorem rankTwoGainUpdate_mul_eq_one {lam : ℝ} (hlam : lam ≠ 0) {A_prev : Matrix n n ℝ}
    (hA : IsUnit A_prev) {Q_k : Matrix n (Fin 2) ℝ}
    (hS : IsUnit (windowCapacitanceMatrix lam A_prev⁻¹ Q_k)) :
    rankTwoGainUpdate lam A_prev⁻¹ Q_k *
        (lam • A_prev + Q_k * windowSignatureMatrix * Q_kᵀ) = 1 := by
  have hAk : IsUnit (lam • A_prev + Q_k * windowSignatureMatrix * Q_kᵀ) :=
    (isUnit_smul_add_windowSignature_iff hlam hA Q_k).mpr hS
  rw [← inv_smul_add_windowSignature_eq_rankTwoGainUpdate hlam hA hS]
  exact Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hAk)

/-- Moving-window invertibility equivalence connecting `windowInfoMatrix lam w φ k` and its
`2 × 2` capacitance matrix. -/
theorem isUnit_windowInfoMatrix_iff_capacitance {w k : ℕ} (hw : 1 ≤ w) (hk : w + 1 ≤ k)
    {lam : ℝ} (hlam : 0 < lam) (φ : ℕ → n → ℝ)
    (hA_prev : IsUnit (windowInfoMatrix lam w φ (k - 1))) :
    IsUnit (windowInfoMatrix lam w φ k) ↔
      IsUnit (windowCapacitanceMatrix lam (windowInfoMatrix lam w φ (k - 1))⁻¹
        (windowEndpointMatrix lam w φ k)) := by
  rw [windowInfoMatrix_eq_smul_add_rank_two hw hk hlam.le φ]
  exact isUnit_smul_add_windowSignature_iff hlam.ne' hA_prev (windowEndpointMatrix lam w φ k)

/-- **Connected moving-window inverse theorem**: under `1 ≤ w`, `w + 1 ≤ k`, `0 < lam`, and
invertibility of `windowInfoMatrix lam w φ (k - 1)` and `windowInfoMatrix lam w φ k`, the exact
inverse `(windowInfoMatrix lam w φ k)⁻¹` equals `rankTwoGainUpdate` applied to
`(windowInfoMatrix lam w φ (k - 1))⁻¹` and `windowEndpointMatrix lam w φ k`. -/
theorem inv_windowInfoMatrix_eq_rankTwoGainUpdate {w k : ℕ} (hw : 1 ≤ w) (hk : w + 1 ≤ k)
    {lam : ℝ} (hlam : 0 < lam) (φ : ℕ → n → ℝ)
    (hA_prev : IsUnit (windowInfoMatrix lam w φ (k - 1)))
    (hAk : IsUnit (windowInfoMatrix lam w φ k)) :
    (windowInfoMatrix lam w φ k)⁻¹ =
      rankTwoGainUpdate lam (windowInfoMatrix lam w φ (k - 1))⁻¹
        (windowEndpointMatrix lam w φ k) := by
  have hS : IsUnit (windowCapacitanceMatrix lam (windowInfoMatrix lam w φ (k - 1))⁻¹
      (windowEndpointMatrix lam w φ k)) :=
    (isUnit_windowInfoMatrix_iff_capacitance hw hk hlam φ hA_prev).mp hAk
  rw [windowInfoMatrix_eq_smul_add_rank_two hw hk hlam.le φ]
  exact inv_smul_add_windowSignature_eq_rankTwoGainUpdate hlam.ne' hA_prev hS

/-- Capacitance-hypothesis variant of
`Papers.arxiv_2405_16903.inv_windowInfoMatrix_eq_rankTwoGainUpdate`. -/
theorem inv_windowInfoMatrix_eq_rankTwoGainUpdate_of_isUnit_capacitance {w k : ℕ} (hw : 1 ≤ w)
    (hk : w + 1 ≤ k) {lam : ℝ} (hlam : 0 < lam) (φ : ℕ → n → ℝ)
    (hA_prev : IsUnit (windowInfoMatrix lam w φ (k - 1)))
    (hS : IsUnit (windowCapacitanceMatrix lam (windowInfoMatrix lam w φ (k - 1))⁻¹
      (windowEndpointMatrix lam w φ k))) :
    (windowInfoMatrix lam w φ k)⁻¹ =
      rankTwoGainUpdate lam (windowInfoMatrix lam w φ (k - 1))⁻¹
        (windowEndpointMatrix lam w φ k) :=
  inv_windowInfoMatrix_eq_rankTwoGainUpdate hw hk hlam φ hA_prev
    ((isUnit_windowInfoMatrix_iff_capacitance hw hk hlam φ hA_prev).mpr hS)

/-- Right inverse check for `windowInfoMatrix lam w φ k` and its rank-two gain update. -/
theorem windowInfoMatrix_mul_rankTwoGainUpdate_eq_one {w k : ℕ} (hw : 1 ≤ w) (hk : w + 1 ≤ k)
    {lam : ℝ} (hlam : 0 < lam) (φ : ℕ → n → ℝ)
    (hA_prev : IsUnit (windowInfoMatrix lam w φ (k - 1)))
    (hAk : IsUnit (windowInfoMatrix lam w φ k)) :
    windowInfoMatrix lam w φ k *
        rankTwoGainUpdate lam (windowInfoMatrix lam w φ (k - 1))⁻¹
          (windowEndpointMatrix lam w φ k) = 1 := by
  rw [← inv_windowInfoMatrix_eq_rankTwoGainUpdate hw hk hlam φ hA_prev hAk]
  exact Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hAk)

/-- Left inverse check for `windowInfoMatrix lam w φ k` and its rank-two gain update. -/
theorem rankTwoGainUpdate_mul_windowInfoMatrix_eq_one {w k : ℕ} (hw : 1 ≤ w) (hk : w + 1 ≤ k)
    {lam : ℝ} (hlam : 0 < lam) (φ : ℕ → n → ℝ)
    (hA_prev : IsUnit (windowInfoMatrix lam w φ (k - 1)))
    (hAk : IsUnit (windowInfoMatrix lam w φ k)) :
    rankTwoGainUpdate lam (windowInfoMatrix lam w φ (k - 1))⁻¹
          (windowEndpointMatrix lam w φ k) *
        windowInfoMatrix lam w φ k = 1 := by
  rw [← inv_windowInfoMatrix_eq_rankTwoGainUpdate hw hk hlam φ hA_prev hAk]
  exact Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hAk)

/-- Recursive rank-two gain trajectory starting from `Γ₀ = (windowInfoMatrix lam w φ k₀)⁻¹`
and advancing at each step `m + 1` via `rankTwoGainUpdate`. -/
noncomputable def rankTwoGainSeq (lam : ℝ) (w : ℕ) (φ : ℕ → n → ℝ) (k₀ : ℕ) :
    ℕ → Matrix n n ℝ
  | 0 => (windowInfoMatrix lam w φ k₀)⁻¹
  | m + 1 =>
      rankTwoGainUpdate lam (rankTwoGainSeq lam w φ k₀ m)
        (windowEndpointMatrix lam w φ (k₀ + (m + 1)))

@[simp, grind =]
theorem rankTwoGainSeq_zero (lam : ℝ) (w : ℕ) (φ : ℕ → n → ℝ) (k₀ : ℕ) :
    rankTwoGainSeq lam w φ k₀ 0 = (windowInfoMatrix lam w φ k₀)⁻¹ := rfl

@[simp, grind =]
theorem rankTwoGainSeq_succ (lam : ℝ) (w : ℕ) (φ : ℕ → n → ℝ) (k₀ m : ℕ) :
    rankTwoGainSeq lam w φ k₀ (m + 1) =
      rankTwoGainUpdate lam (rankTwoGainSeq lam w φ k₀ m)
        (windowEndpointMatrix lam w φ (k₀ + (m + 1))) := rfl

/-- Every iterate of `Papers.arxiv_2405_16903.rankTwoGainSeq` is symmetric. -/
theorem isSymm_rankTwoGainSeq (lam : ℝ) (w : ℕ) (φ : ℕ → n → ℝ) (k₀ m : ℕ) :
    (rankTwoGainSeq lam w φ k₀ m).IsSymm := by
  induction m with
  | zero =>
      rw [rankTwoGainSeq_zero, IsSymm, Matrix.transpose_nonsing_inv,
        (isSymm_windowInfoMatrix lam w φ k₀).eq]
  | succ m ih =>
      rw [rankTwoGainSeq_succ]
      exact isSymm_rankTwoGainUpdate ih lam (windowEndpointMatrix lam w φ (k₀ + (m + 1)))

/-- **Multi-step recursive gain-inverse theorem**: starting from `k₀ ≥ w`, if `1 ≤ w`, `0 < lam`,
and `windowInfoMatrix lam w φ (k₀ + m)` is invertible for all `m ≤ M`, then `rankTwoGainSeq`
equals `(windowInfoMatrix lam w φ (k₀ + m))⁻¹` at every step `m ≤ M`. -/
theorem rankTwoGainSeq_eq_inv_windowInfoMatrix {w k₀ M : ℕ} (hw : 1 ≤ w) (hk₀ : w ≤ k₀)
    {lam : ℝ} (hlam : 0 < lam) (φ : ℕ → n → ℝ)
    (hunit : ∀ m ≤ M, IsUnit (windowInfoMatrix lam w φ (k₀ + m))) :
    ∀ m ≤ M, rankTwoGainSeq lam w φ k₀ m = (windowInfoMatrix lam w φ (k₀ + m))⁻¹ := by
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
      have hk_ge : w + 1 ≤ k₀ + (m + 1) := by omega
      have hsub : k₀ + (m + 1) - 1 = k₀ + m := by omega
      have hA_prev : IsUnit (windowInfoMatrix lam w φ (k₀ + (m + 1) - 1)) := by
        rw [hsub]; exact hunit m (by omega)
      have hAk : IsUnit (windowInfoMatrix lam w φ (k₀ + (m + 1))) := hunit (m + 1) hm
      rw [rankTwoGainSeq_succ, ih (by omega),
        inv_windowInfoMatrix_eq_rankTwoGainUpdate hw hk_ge hlam φ hA_prev hAk, hsub]

end WoodburyGainInverse

end RankTwoWoodburyGain

/-! ### 3. Moving-Window Kaczmarz Update, Endpoint Matching, Orthogonality, and Optimality -/

section MovingWindowKaczmarz

variable {n : Type*} [Fintype n]

/-- Two-entry synthetic output vector `![y k, Real.sqrt (lam ^ w) * y (k - w)]` pairing the
entering measurement with the exponentially downdated exiting measurement. -/
noncomputable def syntheticOutput (lam : ℝ) (w : ℕ) (y : ℕ → ℝ) (k : ℕ) : Fin 2 → ℝ :=
  ![y k, Real.sqrt (lam ^ w) * y (k - w)]

/-- Definitional formula for `Papers.arxiv_2405_16903.syntheticOutput`. -/
theorem syntheticOutput_def (lam : ℝ) (w : ℕ) (y : ℕ → ℝ) (k : ℕ) :
    syntheticOutput lam w y k = ![y k, Real.sqrt (lam ^ w) * y (k - w)] := rfl

@[simp, grind =]
theorem syntheticOutput_apply_zero (lam : ℝ) (w : ℕ) (y : ℕ → ℝ) (k : ℕ) :
    syntheticOutput lam w y k 0 = y k := rfl

@[simp, grind =]
theorem syntheticOutput_apply_one (lam : ℝ) (w : ℕ) (y : ℕ → ℝ) (k : ℕ) :
    syntheticOutput lam w y k 1 = Real.sqrt (lam ^ w) * y (k - w) := rfl

@[simp, grind =]
theorem syntheticOutput_one_left (w : ℕ) (y : ℕ → ℝ) (k : ℕ) :
    syntheticOutput 1 w y k = ![y k, y (k - w)] := by
  simp [syntheticOutput_def]

/-- For every `lam : ℝ`, if `y k = φ k ⬝ᵥ θ_star` and `y (k - w) = φ (k - w) ⬝ᵥ θ_star`,
then `(windowEndpointMatrix lam w φ k)ᵀ *ᵥ θ_star = syntheticOutput lam w y k`. -/
theorem mulVec_transpose_windowEndpointMatrix_eq_syntheticOutput (lam : ℝ) (w : ℕ)
    {φ : ℕ → n → ℝ} {y : ℕ → ℝ} {θ_star : n → ℝ} {k : ℕ}
    (hyk : y k = φ k ⬝ᵥ θ_star) (hykw : y (k - w) = φ (k - w) ⬝ᵥ θ_star) :
    (windowEndpointMatrix lam w φ k)ᵀ *ᵥ θ_star = syntheticOutput lam w y k := by
  ext j
  fin_cases j
  · simp [hyk]
  · simp [hykw]

/-- Moving-window Kaczmarz parameter update
`θ_prev - (Γ_prev * Q_k * (Q_kᵀ * Γ_prev * Q_k)⁻¹) *ᵥ (Q_kᵀ *ᵥ θ_prev - y_tilde)`. -/
noncomputable def movingWindowKaczmarzUpdate (Γ_prev : Matrix n n ℝ)
    (Q_k : Matrix n (Fin 2) ℝ) (y_tilde : Fin 2 → ℝ) (θ_prev : n → ℝ) : n → ℝ :=
  θ_prev - (Γ_prev * Q_k * (Q_kᵀ * Γ_prev * Q_k)⁻¹) *ᵥ (Q_kᵀ *ᵥ θ_prev - y_tilde)

/-- Definitional formula for `Papers.arxiv_2405_16903.movingWindowKaczmarzUpdate`. -/
theorem movingWindowKaczmarzUpdate_def (Γ_prev : Matrix n n ℝ) (Q_k : Matrix n (Fin 2) ℝ)
    (y_tilde : Fin 2 → ℝ) (θ_prev : n → ℝ) :
    movingWindowKaczmarzUpdate Γ_prev Q_k y_tilde θ_prev =
      θ_prev - (Γ_prev * Q_k * (Q_kᵀ * Γ_prev * Q_k)⁻¹) *ᵥ (Q_kᵀ *ᵥ θ_prev - y_tilde) := rfl

/-- Exact bridge between `Papers.arxiv_2405_16903.movingWindowKaczmarzUpdate` and
`Matrix.blockKaczmarzStep`. -/
theorem movingWindowKaczmarzUpdate_eq_blockKaczmarzStep (Γ_prev : Matrix n n ℝ)
    (Q_k : Matrix n (Fin 2) ℝ) (y_tilde : Fin 2 → ℝ) (θ_prev : n → ℝ) :
    movingWindowKaczmarzUpdate Γ_prev Q_k y_tilde θ_prev =
      blockKaczmarzStep Γ_prev Q_kᵀ y_tilde θ_prev := by
  rw [movingWindowKaczmarzUpdate_def, blockKaczmarzStep_transpose]

/-- **Exact synthetic output matching**: whenever `Q_kᵀ * Γ_prev * Q_k` is invertible,
`Q_kᵀ *ᵥ movingWindowKaczmarzUpdate Γ_prev Q_k y_tilde θ_prev = y_tilde`. -/
theorem mulVec_transpose_movingWindowKaczmarzUpdate {Γ_prev : Matrix n n ℝ}
    {Q_k : Matrix n (Fin 2) ℝ} (hGram : IsUnit (Q_kᵀ * Γ_prev * Q_k))
    (y_tilde : Fin 2 → ℝ) (θ_prev : n → ℝ) :
    Q_kᵀ *ᵥ movingWindowKaczmarzUpdate Γ_prev Q_k y_tilde θ_prev = y_tilde := by
  rw [movingWindowKaczmarzUpdate_eq_blockKaczmarzStep]
  exact mulVec_transpose_blockKaczmarzStep_transpose hGram y_tilde θ_prev

/-- **Current-endpoint exact model matching**: when
`(windowEndpointMatrix lam w φ k)ᵀ * Γ_prev * windowEndpointMatrix lam w φ k` is invertible, the
updated model output at `φ k` equals `y k`. -/
theorem dotProduct_curr_movingWindowKaczmarzUpdate {lam : ℝ} {w : ℕ} {φ : ℕ → n → ℝ}
    {y : ℕ → ℝ} {k : ℕ} {Γ_prev : Matrix n n ℝ}
    (hGram : IsUnit ((windowEndpointMatrix lam w φ k)ᵀ * Γ_prev *
      windowEndpointMatrix lam w φ k))
    (θ_prev : n → ℝ) :
    φ k ⬝ᵥ movingWindowKaczmarzUpdate Γ_prev (windowEndpointMatrix lam w φ k)
      (syntheticOutput lam w y k) θ_prev = y k := by
  have h := congrFun
    (mulVec_transpose_movingWindowKaczmarzUpdate hGram (syntheticOutput lam w y k) θ_prev) 0
  simpa only [mulVec_transpose_windowEndpointMatrix_zero, syntheticOutput_apply_zero] using h

/-- **Trailing-endpoint exact model matching**: for `0 < lam` and invertible
`(windowEndpointMatrix lam w φ k)ᵀ * Γ_prev * windowEndpointMatrix lam w φ k`, the updated model
output at `φ (k - w)` equals `y (k - w)`. -/
theorem dotProduct_prev_movingWindowKaczmarzUpdate {lam : ℝ} (hlam : 0 < lam) {w : ℕ}
    {φ : ℕ → n → ℝ} {y : ℕ → ℝ} {k : ℕ} {Γ_prev : Matrix n n ℝ}
    (hGram : IsUnit ((windowEndpointMatrix lam w φ k)ᵀ * Γ_prev *
      windowEndpointMatrix lam w φ k))
    (θ_prev : n → ℝ) :
    φ (k - w) ⬝ᵥ movingWindowKaczmarzUpdate Γ_prev (windowEndpointMatrix lam w φ k)
      (syntheticOutput lam w y k) θ_prev = y (k - w) := by
  have h := congrFun
    (mulVec_transpose_movingWindowKaczmarzUpdate hGram (syntheticOutput lam w y k) θ_prev) 1
  simp only [mulVec_transpose_windowEndpointMatrix_one, syntheticOutput_apply_one] at h
  have hsqrt : Real.sqrt (lam ^ w) ≠ 0 := (Real.sqrt_pos.mpr (pow_pos hlam w)).ne'
  exact mul_left_cancel₀ hsqrt h

/-- **Extended orthogonality property**: whenever `Q_kᵀ * Γ_prev * Q_k` is invertible and
`Q_kᵀ *ᵥ θ_star = y_tilde`, the updated parameter mismatch `θ_k - θ_star` satisfies
`Q_kᵀ *ᵥ (θ_k - θ_star) = 0`. -/
theorem movingWindowKaczmarzUpdate_extended_orthogonality {Γ_prev : Matrix n n ℝ}
    {Q_k : Matrix n (Fin 2) ℝ} (hGram : IsUnit (Q_kᵀ * Γ_prev * Q_k))
    {y_tilde : Fin 2 → ℝ} (θ_prev : n → ℝ) {θ_star : n → ℝ}
    (hstar : Q_kᵀ *ᵥ θ_star = y_tilde) :
    Q_kᵀ *ᵥ (movingWindowKaczmarzUpdate Γ_prev Q_k y_tilde θ_prev - θ_star) = 0 := by
  rw [movingWindowKaczmarzUpdate_eq_blockKaczmarzStep]
  exact mulVec_transpose_blockKaczmarzStep_transpose_sub_eq_zero hGram hstar

/-- **Concrete extended orthogonality** for linear signals `y k = φ k ⬝ᵥ θ_star` and
`y (k - w) = φ (k - w) ⬝ᵥ θ_star`. -/
theorem windowEndpointMatrix_extended_orthogonality {lam : ℝ} {w : ℕ} {φ : ℕ → n → ℝ}
    {y : ℕ → ℝ} {k : ℕ} {Γ_prev : Matrix n n ℝ}
    (hGram : IsUnit ((windowEndpointMatrix lam w φ k)ᵀ * Γ_prev *
      windowEndpointMatrix lam w φ k))
    (θ_prev : n → ℝ) {θ_star : n → ℝ}
    (hyk : y k = φ k ⬝ᵥ θ_star) (hykw : y (k - w) = φ (k - w) ⬝ᵥ θ_star) :
    (windowEndpointMatrix lam w φ k)ᵀ *ᵥ
      (movingWindowKaczmarzUpdate Γ_prev (windowEndpointMatrix lam w φ k)
        (syntheticOutput lam w y k) θ_prev - θ_star) = 0 :=
  movingWindowKaczmarzUpdate_extended_orthogonality hGram θ_prev
    (mulVec_transpose_windowEndpointMatrix_eq_syntheticOutput lam w hyk hykw)

/-- Current-endpoint mismatch orthogonality `φ k ⬝ᵥ (θ_k - θ_star) = 0`. -/
theorem dotProduct_curr_movingWindowKaczmarzUpdate_sub {lam : ℝ} {w : ℕ} {φ : ℕ → n → ℝ}
    {y : ℕ → ℝ} {k : ℕ} {Γ_prev : Matrix n n ℝ}
    (hGram : IsUnit ((windowEndpointMatrix lam w φ k)ᵀ * Γ_prev *
      windowEndpointMatrix lam w φ k))
    (θ_prev : n → ℝ) {θ_star : n → ℝ} (hyk : y k = φ k ⬝ᵥ θ_star) :
    φ k ⬝ᵥ (movingWindowKaczmarzUpdate Γ_prev (windowEndpointMatrix lam w φ k)
      (syntheticOutput lam w y k) θ_prev - θ_star) = 0 := by
  rw [dotProduct_sub, dotProduct_curr_movingWindowKaczmarzUpdate hGram θ_prev, hyk, sub_self]

/-- Trailing-endpoint mismatch orthogonality `φ (k - w) ⬝ᵥ (θ_k - θ_star) = 0` for `0 < lam`. -/
theorem dotProduct_prev_movingWindowKaczmarzUpdate_sub {lam : ℝ} (hlam : 0 < lam) {w : ℕ}
    {φ : ℕ → n → ℝ} {y : ℕ → ℝ} {k : ℕ} {Γ_prev : Matrix n n ℝ}
    (hGram : IsUnit ((windowEndpointMatrix lam w φ k)ᵀ * Γ_prev *
      windowEndpointMatrix lam w φ k))
    (θ_prev : n → ℝ) {θ_star : n → ℝ} (hykw : y (k - w) = φ (k - w) ⬝ᵥ θ_star) :
    φ (k - w) ⬝ᵥ (movingWindowKaczmarzUpdate Γ_prev (windowEndpointMatrix lam w φ k)
      (syntheticOutput lam w y k) θ_prev - θ_star) = 0 := by
  rw [dotProduct_sub, dotProduct_prev_movingWindowKaczmarzUpdate hlam hGram θ_prev, hykw, sub_self]

/-- **Unconditional forgetting-factor scaling invariance**: for every `0 < lam` and arbitrary
`Γ_prev`, `movingWindowKaczmarzUpdate` with `windowEndpointMatrix lam w φ k` and
`syntheticOutput lam w y k` coincides with the unscaled `lam = 1` update with target
`![y k, y (k - w)]`. -/
theorem movingWindowKaczmarzUpdate_forgetting_invariant {lam : ℝ} (hlam : 0 < lam)
    (w : ℕ) (φ : ℕ → n → ℝ) (y : ℕ → ℝ) (k : ℕ) (Γ_prev : Matrix n n ℝ) (θ_prev : n → ℝ) :
    movingWindowKaczmarzUpdate Γ_prev (windowEndpointMatrix lam w φ k)
        (syntheticOutput lam w y k) θ_prev =
      movingWindowKaczmarzUpdate Γ_prev (windowEndpointMatrix 1 w φ k)
        ![y k, y (k - w)] θ_prev := by
  let s : Fin 2 → ℝ := ![1, Real.sqrt (lam ^ w)]
  have hs : ∀ j : Fin 2, s j ≠ 0 := by
    intro j
    fin_cases j
    · simp [s]
    · simp [s, (Real.sqrt_pos.mpr (pow_pos hlam w)).ne']
  have hQ : windowEndpointMatrix lam w φ k = windowEndpointMatrix 1 w φ k * diagonal s := by
    ext i j
    fin_cases j <;> simp [Matrix.mul_diagonal, s, mul_comm]
  have hy : syntheticOutput lam w y k = diagonal s *ᵥ ![y k, y (k - w)] := by
    ext j
    fin_cases j <;> simp [Matrix.mulVec_diagonal, s]
  rw [movingWindowKaczmarzUpdate_eq_blockKaczmarzStep,
    movingWindowKaczmarzUpdate_eq_blockKaczmarzStep, hQ, hy]
  exact blockKaczmarzStep_mul_diagonal_transpose Γ_prev (windowEndpointMatrix 1 w φ k)
    ![y k, y (k - w)] θ_prev hs

/-- **`Γ_prev⁻¹`-weighted Pythagorean error decomposition** for `movingWindowKaczmarzUpdate`. -/
theorem weightedNormSq_sub_eq_movingWindowKaczmarzUpdate_add [DecidableEq n]
    {Γ_prev : Matrix n n ℝ} (hΓ : Γ_prev.PosDef) {Q_k : Matrix n (Fin 2) ℝ}
    (hGram : IsUnit (Q_kᵀ * Γ_prev * Q_k)) {y_tilde : Fin 2 → ℝ} (θ_prev : n → ℝ)
    {θ_star : n → ℝ} (hstar : Q_kᵀ *ᵥ θ_star = y_tilde) :
    let θ_k := movingWindowKaczmarzUpdate Γ_prev Q_k y_tilde θ_prev
    (θ_prev - θ_star) ⬝ᵥ (Γ_prev⁻¹ *ᵥ (θ_prev - θ_star)) =
      (θ_k - θ_star) ⬝ᵥ (Γ_prev⁻¹ *ᵥ (θ_k - θ_star)) +
        (θ_prev - θ_k) ⬝ᵥ (Γ_prev⁻¹ *ᵥ (θ_prev - θ_k)) := by
  intro θ_k
  have hCW : IsUnit (Q_kᵀ * Γ_prev * (Q_kᵀ)ᵀ) := by
    simpa only [transpose_transpose] using hGram
  simpa only [θ_k, ← movingWindowKaczmarzUpdate_eq_blockKaczmarzStep] using
    weightedNormSq_sub_eq_blockKaczmarzStep_add hΓ hCW hstar (x := θ_prev)

/-- **`A_prev`-metric Pythagorean error decomposition** when `Γ_prev = A_prev⁻¹` for positive
definite `A_prev`. -/
theorem windowInfoNormSq_sub_eq_movingWindowKaczmarzUpdate_add [DecidableEq n]
    {A_prev : Matrix n n ℝ} (hA : A_prev.PosDef) {Q_k : Matrix n (Fin 2) ℝ}
    (hGram : IsUnit (Q_kᵀ * A_prev⁻¹ * Q_k)) {y_tilde : Fin 2 → ℝ} (θ_prev : n → ℝ)
    {θ_star : n → ℝ} (hstar : Q_kᵀ *ᵥ θ_star = y_tilde) :
    let θ_k := movingWindowKaczmarzUpdate A_prev⁻¹ Q_k y_tilde θ_prev
    (θ_prev - θ_star) ⬝ᵥ (A_prev *ᵥ (θ_prev - θ_star)) =
      (θ_k - θ_star) ⬝ᵥ (A_prev *ᵥ (θ_k - θ_star)) +
        (θ_prev - θ_k) ⬝ᵥ (A_prev *ᵥ (θ_prev - θ_k)) := by
  intro θ_k
  have hAdet : IsUnit A_prev.det := (isUnit_iff_isUnit_det _).mp hA.isUnit
  have hinv_inv : (A_prev⁻¹)⁻¹ = A_prev :=
    Matrix.inv_eq_right_inv (Matrix.nonsing_inv_mul _ hAdet)
  simpa only [hinv_inv] using
    weightedNormSq_sub_eq_movingWindowKaczmarzUpdate_add hA.inv hGram θ_prev hstar

/-- Monotone `Γ_prev⁻¹`-weighted error reduction for `movingWindowKaczmarzUpdate`. -/
theorem weightedNormSq_movingWindowKaczmarzUpdate_sub_le [DecidableEq n]
    {Γ_prev : Matrix n n ℝ} (hΓ : Γ_prev.PosDef) {Q_k : Matrix n (Fin 2) ℝ}
    (hGram : IsUnit (Q_kᵀ * Γ_prev * Q_k)) {y_tilde : Fin 2 → ℝ} (θ_prev : n → ℝ)
    {θ_star : n → ℝ} (hstar : Q_kᵀ *ᵥ θ_star = y_tilde) :
    let θ_k := movingWindowKaczmarzUpdate Γ_prev Q_k y_tilde θ_prev
    (θ_k - θ_star) ⬝ᵥ (Γ_prev⁻¹ *ᵥ (θ_k - θ_star)) ≤
      (θ_prev - θ_star) ⬝ᵥ (Γ_prev⁻¹ *ᵥ (θ_prev - θ_star)) := by
  intro θ_k
  have hCW : IsUnit (Q_kᵀ * Γ_prev * (Q_kᵀ)ᵀ) := by
    simpa only [transpose_transpose] using hGram
  simpa only [θ_k, ← movingWindowKaczmarzUpdate_eq_blockKaczmarzStep] using
    weightedNormSq_blockKaczmarzStep_sub_le hΓ hCW hstar (x := θ_prev)

/-- Strict `Γ_prev⁻¹`-weighted error reduction whenever `Q_kᵀ *ᵥ θ_prev ≠ y_tilde`. -/
theorem weightedNormSq_movingWindowKaczmarzUpdate_sub_lt [DecidableEq n]
    {Γ_prev : Matrix n n ℝ} (hΓ : Γ_prev.PosDef) {Q_k : Matrix n (Fin 2) ℝ}
    (hGram : IsUnit (Q_kᵀ * Γ_prev * Q_k)) {y_tilde : Fin 2 → ℝ} (θ_prev : n → ℝ)
    {θ_star : n → ℝ} (hstar : Q_kᵀ *ᵥ θ_star = y_tilde)
    (hne : Q_kᵀ *ᵥ θ_prev ≠ y_tilde) :
    let θ_k := movingWindowKaczmarzUpdate Γ_prev Q_k y_tilde θ_prev
    (θ_k - θ_star) ⬝ᵥ (Γ_prev⁻¹ *ᵥ (θ_k - θ_star)) <
      (θ_prev - θ_star) ⬝ᵥ (Γ_prev⁻¹ *ᵥ (θ_prev - θ_star)) := by
  intro θ_k
  have hCW : IsUnit (Q_kᵀ * Γ_prev * (Q_kᵀ)ᵀ) := by
    simpa only [transpose_transpose] using hGram
  simpa only [θ_k, ← movingWindowKaczmarzUpdate_eq_blockKaczmarzStep] using
    weightedNormSq_blockKaczmarzStep_sub_lt hΓ hCW hstar hne

/-- Variational `IsLeast` optimality of `movingWindowKaczmarzUpdate` in the `Γ_prev⁻¹`-metric
over `{z | Q_kᵀ *ᵥ z = y_tilde}`. -/
theorem isLeast_weightedNormSq_sub_movingWindowKaczmarzUpdate [DecidableEq n]
    {Γ_prev : Matrix n n ℝ} (hΓ : Γ_prev.PosDef) {Q_k : Matrix n (Fin 2) ℝ}
    (hGram : IsUnit (Q_kᵀ * Γ_prev * Q_k)) (y_tilde : Fin 2 → ℝ) (θ_prev : n → ℝ) :
    let θ_k := movingWindowKaczmarzUpdate Γ_prev Q_k y_tilde θ_prev
    IsLeast ((fun z : n → ℝ ↦ (z - θ_prev) ⬝ᵥ (Γ_prev⁻¹ *ᵥ (z - θ_prev))) ''
        {z | Q_kᵀ *ᵥ z = y_tilde})
      ((θ_k - θ_prev) ⬝ᵥ (Γ_prev⁻¹ *ᵥ (θ_k - θ_prev))) := by
  intro θ_k
  have hCW : IsUnit (Q_kᵀ * Γ_prev * (Q_kᵀ)ᵀ) := by
    simpa only [transpose_transpose] using hGram
  simpa only [θ_k, ← movingWindowKaczmarzUpdate_eq_blockKaczmarzStep] using
    isLeast_weightedNormSq_sub_blockKaczmarzStep hΓ hCW y_tilde θ_prev

end MovingWindowKaczmarz

/-! ### 4. Concrete Non-Vacuity Witness -/

section Witness

/-- Concrete non-degenerate `Fin 2` witness (`w = 2`, `k = 3`, `lam = 1 / 2`) jointly satisfying
all regularity, invertibility, and positive-definiteness hypotheses of the moving-window update,
Woodbury gain recursion, two-endpoint matching, extended orthogonality, and strict weighted error
reduction. -/
theorem movingWindow_nonvacuous_fin_two_witness :
    Nontrivial (Fin 2) ∧
      let lam : ℝ := 1 / 2
      let w : ℕ := 2
      let k : ℕ := 3
      let φ : ℕ → Fin 2 → ℝ := fun j ↦
        match j with
        | 0 => ![1, 1]
        | 1 => ![1, 0]
        | 2 => ![0, 1]
        | _ => ![1, 1]
      let θ_star : Fin 2 → ℝ := ![1, 2]
      let y : ℕ → ℝ := fun j ↦ φ j ⬝ᵥ θ_star
      let θ_prev : Fin 2 → ℝ := ![0, 0]
      let A_prev := windowInfoMatrix lam w φ (k - 1)
      let A_curr := windowInfoMatrix lam w φ k
      let Q_k := windowEndpointMatrix lam w φ k
      let Γ_prev := A_prev⁻¹
      let S := windowCapacitanceMatrix lam Γ_prev Q_k
      let θ_curr := movingWindowKaczmarzUpdate Γ_prev Q_k (syntheticOutput lam w y k) θ_prev
      1 ≤ w ∧ w + 1 ≤ k ∧ 0 < lam ∧ lam ≤ 1 ∧
        A_prev.PosDef ∧ IsUnit A_prev ∧ A_curr.PosDef ∧ IsUnit A_curr ∧ IsUnit S ∧
        A_curr⁻¹ = rankTwoGainUpdate lam Γ_prev Q_k ∧
        IsUnit (Q_kᵀ * Γ_prev * Q_k) ∧
        Q_kᵀ *ᵥ θ_curr = syntheticOutput lam w y k ∧
        φ k ⬝ᵥ θ_curr = y k ∧
        φ (k - w) ⬝ᵥ θ_curr = y (k - w) ∧
        Q_kᵀ *ᵥ (θ_curr - θ_star) = 0 ∧
        (θ_curr - θ_star) ⬝ᵥ (A_prev *ᵥ (θ_curr - θ_star)) <
          (θ_prev - θ_star) ⬝ᵥ (A_prev *ᵥ (θ_prev - θ_star)) := by
  refine ⟨⟨0, 1, by decide⟩, ?_⟩
  intro lam w k φ θ_star y θ_prev A_prev A_curr Q_k Γ_prev S θ_curr
  have hA_prev_eq : A_prev = diagonal ![(1 / 2 : ℝ), 1] := by
    simp only [A_prev, windowInfoMatrix_def, k, w, lam]
    have hIcc : Finset.Icc (3 - 1 - (2 - 1)) (3 - 1) = {1, 2} := by decide
    rw [hIcc]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [φ]
  have hA_prev_pd : A_prev.PosDef := by
    rw [hA_prev_eq]
    exact posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hA_prev_unit : IsUnit A_prev := hA_prev_pd.isUnit
  have hΓ_prev_eq : Γ_prev = diagonal ![(2 : ℝ), 1] := by
    rw [show Γ_prev = A_prev⁻¹ from rfl, hA_prev_eq]
    refine Matrix.inv_eq_right_inv ?_
    rw [diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hA_curr_eq : A_curr = Matrix.of ![![(1 : ℝ), 1], ![1, 3 / 2]] := by
    simp only [A_curr, windowInfoMatrix_def, k, w, lam]
    have hIcc : Finset.Icc (3 - (2 - 1)) 3 = {2, 3} := by decide
    rw [hIcc]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [φ]; norm_num
  have hA_curr_pd : A_curr.PosDef := by
    let d : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![(1 / 4 : ℝ), 1 / 6]
    let u : Fin 2 → ℝ := ![Real.sqrt 3 / 2, 2 / Real.sqrt 3]
    have hdecomp : A_curr = d + vecMulVec u u := by
      rw [hA_curr_eq]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.of_apply, Matrix.add_apply,
          diagonal_apply, vecMulVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one, d, u]
      · rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]; norm_num
      · norm_num
      · norm_num
      · rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]; norm_num
    have hd : d.PosDef := posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
    have hu : (vecMulVec u u).PosSemidef := by
      simpa using posSemidef_vecMulVec_self_star u
    rw [hdecomp]
    exact hd.add_posSemidef hu
  have hA_curr_unit : IsUnit A_curr := hA_curr_pd.isUnit
  have hS_unit : IsUnit S :=
    (isUnit_windowInfoMatrix_iff_capacitance (w := w) (k := k) (by norm_num) (by norm_num)
      (by norm_num) φ hA_prev_unit).mp hA_curr_unit
  have hsqrt : Real.sqrt (lam ^ w) = 1 / 2 := by
    have hval : lam ^ w = (1 / 2 : ℝ) ^ 2 := rfl
    rw [hval, Real.sqrt_sq (by norm_num)]
  have hGram_eq : Q_kᵀ * Γ_prev * Q_k = Matrix.of ![![(3 : ℝ), 1], ![1, 1 / 2]] := by
    rw [hΓ_prev_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q_k, Matrix.mul_apply, Fin.sum_univ_two, φ, downdatedRegressor_apply, hsqrt] <;>
      norm_num
  have hGram_unit : IsUnit (Q_kᵀ * Γ_prev * Q_k) := by
    rw [isUnit_iff_isUnit_det, hGram_eq, det_fin_two]
    norm_num
  have hne : Q_kᵀ *ᵥ θ_prev ≠ syntheticOutput lam w y k := by
    intro h
    have h0 : (Q_kᵀ *ᵥ θ_prev) 0 = syntheticOutput lam w y k 0 := congrFun h 0
    have h0' : (0 : ℝ) = 1 + 2 := by
      simpa [Q_k, k, θ_prev, y, θ_star, φ, mulVec, dotProduct, Fin.sum_univ_two] using h0
    norm_num at h0'
  have hstar : Q_kᵀ *ᵥ θ_star = syntheticOutput lam w y k :=
    mulVec_transpose_windowEndpointMatrix_eq_syntheticOutput lam w rfl rfl
  have hlt : (θ_curr - θ_star) ⬝ᵥ (Γ_prev⁻¹ *ᵥ (θ_curr - θ_star)) <
      (θ_prev - θ_star) ⬝ᵥ (Γ_prev⁻¹ *ᵥ (θ_prev - θ_star)) :=
    weightedNormSq_movingWindowKaczmarzUpdate_sub_lt hA_prev_pd.inv hGram_unit θ_prev hstar hne
  have hAdet : IsUnit A_prev.det := (isUnit_iff_isUnit_det _).mp hA_prev_unit
  have hinv_inv : Γ_prev⁻¹ = A_prev :=
    Matrix.inv_eq_right_inv (Matrix.nonsing_inv_mul _ hAdet)
  rw [hinv_inv] at hlt
  exact ⟨by omega, by omega, by norm_num, by norm_num, hA_prev_pd, hA_prev_unit, hA_curr_pd,
    hA_curr_unit, hS_unit,
    inv_windowInfoMatrix_eq_rankTwoGainUpdate (by omega) (by omega) (by norm_num) φ
      hA_prev_unit hA_curr_unit,
    hGram_unit,
    mulVec_transpose_movingWindowKaczmarzUpdate hGram_unit (syntheticOutput lam w y k) θ_prev,
    dotProduct_curr_movingWindowKaczmarzUpdate hGram_unit θ_prev,
    dotProduct_prev_movingWindowKaczmarzUpdate (by norm_num) hGram_unit θ_prev,
    windowEndpointMatrix_extended_orthogonality hGram_unit θ_prev rfl rfl,
    hlt⟩

end Witness

end Papers.arxiv_2405_16903
