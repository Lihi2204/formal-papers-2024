module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Lubicz, Maciej Skorski, "Quantifying
   Jitter Transfer for Differential Measurement: Enhancing Security of Oscillator-Based TRNGs",
   arXiv:2410.08259 (v1), https://arxiv.org/abs/2410.08259. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Perturbation
import TauCeti.Analysis.Matrix.Normed

/-!
# Volatility Recovery for Multi-Ring Oscillator TRNGs

Algebraic recovery, explicit block inversion, `ℓ_∞` conditioning bounds, and accumulated-volatility
formulations for recovering individual ring-oscillator jitter volatilities from differential
measurements.

## Main declarations

- `pairwiseTransferredVar`, `sq_vol_zero_of_homogeneous`,
  `pairwiseTransferredVar_eq_of_homogeneous`, `recoverVolatilitySq_method1`,
  `recoverVolatility_method1`: pairwise transferred jitter variance and volatility recovery under
  homogeneous technology.
- `accumulatedJitterVar`, `accumulatedJitterVar_transfer_eq`, `accumulatedThreeROMatrix`,
  `accumulatedThreeROMatrix_mulVec_eq`, `isUnit_accumulatedThreeROMatrix`,
  `accumulatedThreeROMatrix_mulVec_eq_iff`: three-oscillator accumulated-volatility linear system.
- `eq17_second_row_discrepancy`: counterexample witnessing the second-row typo in the compiled
  three-oscillator display.
- `volatilitySystemMatrix`, `volatilitySystemInvMatrix`, `transferredMeasurementVec`,
  `volatilitySystemMatrix_mulVec_sq`, `isUnit_volatilitySystemMatrix`,
  `inv_volatilitySystemMatrix`, `volatilitySystemMatrix_mulVec_eq_iff`: general
  `(m + 3)`-oscillator system and explicit block inverse.
- `maxFreqRatio`, `linfty_opNorm_volatilitySystemMatrix_le`,
  `linfty_opNorm_volatilitySystemInvMatrix_le`, `linftyCondNumber_volatilitySystemMatrix_le`,
  `relError_le_linftyCondNumber_mul`, `relError_volatilitySystemMatrix_le`: `ℓ_∞` operator norms,
  condition-number upper bound, and worst-case relative-error estimates.
- `linftyCondNumber_volatilitySystemMatrix_le_of_div_le`,
  `linftyCondNumber_volatilitySystemMatrix_const_succ`,
  `linftyCondNumber_volatilitySystemMatrix_const_three`, `cor4_three_oscillators_not_sharp`:
  stability under bounded frequency ratios, equal-frequency sharpness for `n ≥ 3`, and exact
  `n = 2` evaluation.
- `accumulatedVolatilitySystemMatrix`, `accumulatedVolatilitySystemInvMatrix`,
  `accumulatedVolatilitySystemMatrix_mulVec_sq`,
  `linftyCondNumber_accumulatedVolatilitySystemMatrix_le`,
  `relError_accumulatedVolatilitySystemMatrix_le`: general `(m + 3)`-oscillator accumulated
  volatility system, explicit inverse, and conditioning bounds.

## Source correspondence

Formalizes Section 3.1 (*Finding Oscillators' Volatilities*, `main.tex`, lines 341–622) and
Appendix A.5 (*Proof of `thm:system_solution`*, `main.tex`, lines 834–864) of David Lubicz and
Maciej Skorski, *Quantifying Jitter Transfer for Differential Measurement: Enhancing Security of
Oscillator-Based TRNGs* (`arXiv:2410.08259v1`), matching compiled continuous equation numbering:
- Method 1 under homogeneous technology (`σ_i ^ 2 * f_i = σ_0 ^ 2 * f_0`): Eq. (16)
  (`main.tex:355–360`).
- Three-oscillator measurement layout (`fig:indms`, `muro_smpl.pdf`) and display: Eq. (17)
  (`main.tex:404–410`).
- Accumulated transferred jitter and 3-RO linear system (`eq:matrix_solve`): Eqs. (18)–(19)
  (`main.tex:475–498`).
- General `(n + 1)`-oscillator linear system (`eq:volatilities_equations`, `n = m + 2`): Eq. (20)
  (`main.tex:527–567`).
- Theorem 3 (`thm:system_solution`) and Appendix A.5 block inverse, condition-number bound, and
  maximum frequency ratio: Eqs. (21)–(23) (`main.tex:569–615`) and Eqs. (39)–(40)
  (`main.tex:836–864`).
- Corollary 4 (`main.tex:617–619`, `863–864`) and the accumulated-volatility remark
  (`main.tex:621`).

## Formalization notes

- **Three-oscillator second-row display (`main.tex:407`, Eq. (17))**: the compiled display prints
  `(f₁ / f₀) ^ 2 * σ₂ ^ 2 + σ₂ ^ 2` for `(O₀, O₂)`, whereas Corollary 3 (`cor:transfer`),
  `eq:matrix_solve` (Eq. (19)), and `eq:volatilities_equations` (Eq. (20)) give
  `(f₂ / f₀) ^ 2 * σ₀ ^ 2 + σ₂ ^ 2`. `eq17_second_row_discrepancy` exhibits positive parameters
  witnessing the inequality (`2 ≠ 5`), and `transferredMeasurementVec` uses the consistent row.
- **Equal-frequency sharpness boundary (`main.tex:618, 863`)**: for `n ≥ 3` oscillators
  beyond the first (`Fin (m + 4)`), equal frequencies attain `κ_∞(M) = 5`
  (`linftyCondNumber_volatilitySystemMatrix_const_succ`), matching
  `(1 + L ^ 2) * (1 + (3 / 2) * L ^ 2)` at `L = 1`; for `n = 2` (`Fin 3`, three oscillators
  total), row `i ≥ 3` is absent and `cor4_three_oscillators_not_sharp` proves `κ_∞(M) = 3 ≠ 5`.
-/

public section

open scoped Matrix Matrix.Norms.Operator NNReal

namespace Papers.arxiv_2410_08259

/-! ### Pairwise Transferred Jitter Variance and Homogeneous-Technology Recovery -/

/-- Pairwise transferred jitter variance `(f_j / f_i) ^ 2 * σ_i ^ 2 + σ_j ^ 2` of `(O_i, O_j)`. -/
noncomputable def pairwiseTransferredVar (f_i σ_i f_j σ_j : ℝ) : ℝ :=
  (f_j / f_i) ^ 2 * σ_i ^ 2 + σ_j ^ 2

/-- Definitional expansion of `pairwiseTransferredVar`. -/
theorem pairwiseTransferredVar_def (f_i σ_i f_j σ_j : ℝ) :
    pairwiseTransferredVar f_i σ_i f_j σ_j = (f_j / f_i) ^ 2 * σ_i ^ 2 + σ_j ^ 2 := by rfl

/-- The pairwise transferred jitter variance is always nonnegative. -/
theorem pairwiseTransferredVar_nonneg (f_i σ_i f_j σ_j : ℝ) :
    0 ≤ pairwiseTransferredVar f_i σ_i f_j σ_j := by rw [pairwiseTransferredVar_def]; positivity

/-- Under `σ_0 ^ 2 * f_0 = σ_i ^ 2 * f_i` with `f_0 ≠ 0`, `σ_0 ^ 2 = σ_i ^ 2 * (f_i / f_0)`. -/
theorem sq_vol_zero_of_homogeneous {f_0 σ_0 f_i σ_i : ℝ} (hf0 : f_0 ≠ 0)
    (hhom : σ_0 ^ 2 * f_0 = σ_i ^ 2 * f_i) : σ_0 ^ 2 = σ_i ^ 2 * (f_i / f_0) := by
  rw [mul_div_assoc', ← hhom, mul_div_cancel_right₀ _ hf0]

/-- Under `σ_0 ^ 2 * f_0 = σ_i ^ 2 * f_i` and `f_0 ≠ 0`,
`pairwiseTransferredVar f_0 σ_0 f_i σ_i = σ_i ^ 2 * (1 + (f_i / f_0) ^ 3)`. -/
theorem pairwiseTransferredVar_eq_of_homogeneous {f_0 σ_0 f_i σ_i : ℝ} (hf0 : f_0 ≠ 0)
    (hhom : σ_0 ^ 2 * f_0 = σ_i ^ 2 * f_i) :
    pairwiseTransferredVar f_0 σ_0 f_i σ_i = σ_i ^ 2 * (1 + (f_i / f_0) ^ 3) := by
  rw [pairwiseTransferredVar_def, sq_vol_zero_of_homogeneous hf0 hhom]; ring

/-- Recovery of `σ_i ^ 2` from `pairwiseTransferredVar f_0 σ_0 f_i σ_i` under
`σ_0 ^ 2 * f_0 = σ_i ^ 2 * f_i` for positive `f_0` and `f_i`. -/
theorem recoverVolatilitySq_method1 {f_0 σ_0 f_i σ_i : ℝ} (hf0 : 0 < f_0) (hfi : 0 < f_i)
    (hhom : σ_0 ^ 2 * f_0 = σ_i ^ 2 * f_i) :
    σ_i ^ 2 = pairwiseTransferredVar f_0 σ_0 f_i σ_i / (1 + (f_i / f_0) ^ 3) := by
  have hden : 0 < 1 + (f_i / f_0) ^ 3 := by positivity
  rw [pairwiseTransferredVar_eq_of_homogeneous hf0.ne' hhom, mul_div_cancel_right₀ _ hden.ne']

/-- Recovery of `σ_i` from `pairwiseTransferredVar f_0 σ_0 f_i σ_i` under
`σ_0 ^ 2 * f_0 = σ_i ^ 2 * f_i` for `0 < f_0`, `0 < f_i`, and `0 ≤ σ_i`. -/
theorem recoverVolatility_method1 {f_0 σ_0 f_i σ_i : ℝ} (hf0 : 0 < f_0) (hfi : 0 < f_i)
    (hσi : 0 ≤ σ_i) (hhom : σ_0 ^ 2 * f_0 = σ_i ^ 2 * f_i) :
    σ_i = Real.sqrt (pairwiseTransferredVar f_0 σ_0 f_i σ_i / (1 + (f_i / f_0) ^ 3)) := by
  rw [← recoverVolatilitySq_method1 hf0 hfi hhom, Real.sqrt_sq hσi]

/-! ### Three-Oscillator Accumulated-Volatility System and Discrepancy Witness -/

/-- Concrete positive-parameter counterexample witnessing that `(f₁ / f₀) ^ 2 * σ₂ ^ 2 + σ₂ ^ 2`
differs from `pairwiseTransferredVar f₀ σ₀ f₂ σ₂`. -/
theorem eq17_second_row_discrepancy :
    let f₀ : ℝ := 1; let f₁ : ℝ := 1; let f₂ : ℝ := 2
    let σ₀ : ℝ := 1; let σ₁ : ℝ := 1; let σ₂ : ℝ := 1
    0 < f₀ ∧ 0 < f₁ ∧ 0 < f₂ ∧ 0 < σ₀ ∧ 0 < σ₁ ∧ 0 < σ₂ ∧
      (f₁ / f₀) ^ 2 * σ₂ ^ 2 + σ₂ ^ 2 = 2 ∧ pairwiseTransferredVar f₀ σ₀ f₂ σ₂ = 5 ∧
      (f₁ / f₀) ^ 2 * σ₂ ^ 2 + σ₂ ^ 2 ≠ pairwiseTransferredVar f₀ σ₀ f₂ σ₂ := by
  dsimp [pairwiseTransferredVar]; norm_num

/-- Accumulated jitter variance `σ_i ^ 2 (T_k) = T_k * σ_sq` over a clock period `T_k`. -/
def accumulatedJitterVar (T_k σ_sq : ℝ) : ℝ := T_k * σ_sq

/-- Definitional expansion of `accumulatedJitterVar`. -/
theorem accumulatedJitterVar_def (T_k σ_sq : ℝ) :
    accumulatedJitterVar T_k σ_sq = T_k * σ_sq := by rfl

/-- Period representation of `pairwiseTransferredVar` for `T_i = 1 / f_i`, `T_j = 1 / f_j`. -/
theorem pairwiseTransferredVar_inv_period {T_i T_j : ℝ} (hTj : T_j ≠ 0) (σ_i σ_j : ℝ) :
    pairwiseTransferredVar (1 / T_i) σ_i (1 / T_j) σ_j =
      (T_i / T_j) ^ 2 * σ_i ^ 2 + σ_j ^ 2 := by rw [pairwiseTransferredVar_def]; field_simp

/-- Accumulated transferred jitter variance relation expressed in terms of periods
`T₀, T_i, T_j`. -/
theorem accumulatedJitterVar_transfer_eq {T₀ T_i T_j : ℝ} (hT0 : T₀ ≠ 0) (hTj : T_j ≠ 0)
    (σ_i σ_j : ℝ) :
    (T_i ^ 3 / (T_j ^ 2 * T₀)) * accumulatedJitterVar T₀ (σ_i ^ 2) +
      (T_i / T₀) * accumulatedJitterVar T₀ (σ_j ^ 2) =
    accumulatedJitterVar T_i (pairwiseTransferredVar (1 / T_i) σ_i (1 / T_j) σ_j) := by
  rw [accumulatedJitterVar_def, accumulatedJitterVar_def, accumulatedJitterVar_def,
    pairwiseTransferredVar_inv_period hTj]; field_simp

/-- The `3 × 3` accumulated-volatility linear system matrix for clock periods `T₀, T₁, T₂`. -/
noncomputable def accumulatedThreeROMatrix (T₀ T₁ T₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![(T₀ / T₁) ^ 2, 1, 0], ![(T₀ / T₂) ^ 2, 0, 1],
              ![0, T₁ ^ 3 / (T₂ ^ 2 * T₀), T₁ / T₀]]

/-- Definitional expansion of `accumulatedThreeROMatrix`. -/
theorem accumulatedThreeROMatrix_def (T₀ T₁ T₂ : ℝ) :
    accumulatedThreeROMatrix T₀ T₁ T₂ =
      Matrix.of ![![(T₀ / T₁) ^ 2, 1, 0], ![(T₀ / T₂) ^ 2, 0, 1],
        ![0, T₁ ^ 3 / (T₂ ^ 2 * T₀), T₁ / T₀]] := by rfl

/-- Matrix-vector identity for the three-oscillator accumulated-volatility linear system. -/
theorem accumulatedThreeROMatrix_mulVec_eq {T₀ T₁ T₂ : ℝ} (hT0 : T₀ ≠ 0) (hT1 : T₁ ≠ 0)
    (hT2 : T₂ ≠ 0) (σ₀ σ₁ σ₂ : ℝ) :
    accumulatedThreeROMatrix T₀ T₁ T₂ *ᵥ
      ![accumulatedJitterVar T₀ (σ₀ ^ 2), accumulatedJitterVar T₀ (σ₁ ^ 2),
        accumulatedJitterVar T₀ (σ₂ ^ 2)] =
    ![accumulatedJitterVar T₀ (pairwiseTransferredVar (1 / T₀) σ₀ (1 / T₁) σ₁),
      accumulatedJitterVar T₀ (pairwiseTransferredVar (1 / T₀) σ₀ (1 / T₂) σ₂),
      accumulatedJitterVar T₁ (pairwiseTransferredVar (1 / T₁) σ₁ (1 / T₂) σ₂)] := by
  ext i; fin_cases i <;>
    simp [accumulatedThreeROMatrix, accumulatedJitterVar_def, pairwiseTransferredVar_def] <;>
    field_simp

/-- For `T₀ ≠ 0`, `T₁ ≠ 0`, `(accumulatedThreeROMatrix T₀ T₁ T₂).det = -2 * (T₀ * T₁ / T₂ ^ 2)`. -/
theorem det_accumulatedThreeROMatrix {T₀ T₁ T₂ : ℝ} (hT0 : T₀ ≠ 0) (hT1 : T₁ ≠ 0) :
    (accumulatedThreeROMatrix T₀ T₁ T₂).det = -2 * (T₀ * T₁ / T₂ ^ 2) := by
  rw [Matrix.det_fin_three]; simp [accumulatedThreeROMatrix]; field_simp; ring

/-- For positive periods `0 < T₀, 0 < T₁, 0 < T₂`, `(accumulatedThreeROMatrix T₀ T₁ T₂).det ≠ 0`. -/
theorem det_accumulatedThreeROMatrix_ne_zero {T₀ T₁ T₂ : ℝ} (hT0 : 0 < T₀) (hT1 : 0 < T₁)
    (hT2 : 0 < T₂) : (accumulatedThreeROMatrix T₀ T₁ T₂).det ≠ 0 := by
  rw [det_accumulatedThreeROMatrix hT0.ne' hT1.ne']
  have hpos : 0 < T₀ * T₁ / T₂ ^ 2 := by positivity
  linarith

/-- For positive periods `0 < T₀, 0 < T₁, 0 < T₂`, `IsUnit (accumulatedThreeROMatrix T₀ T₁ T₂)`. -/
theorem isUnit_accumulatedThreeROMatrix {T₀ T₁ T₂ : ℝ} (hT0 : 0 < T₀) (hT1 : 0 < T₁)
    (hT2 : 0 < T₂) : IsUnit (accumulatedThreeROMatrix T₀ T₁ T₂) :=
  (accumulatedThreeROMatrix T₀ T₁ T₂).isUnit_iff_isUnit_det.mpr
    (det_accumulatedThreeROMatrix_ne_zero hT0 hT1 hT2).isUnit

/-- Unique solution characterization for the three-oscillator accumulated-volatility linear
system. -/
theorem accumulatedThreeROMatrix_mulVec_eq_iff {T₀ T₁ T₂ : ℝ} (hT0 : 0 < T₀) (hT1 : 0 < T₁)
    (hT2 : 0 < T₂) (s b : Fin 3 → ℝ) :
    accumulatedThreeROMatrix T₀ T₁ T₂ *ᵥ s = b ↔
      s = (accumulatedThreeROMatrix T₀ T₁ T₂)⁻¹ *ᵥ b := by
  have hdet := (det_accumulatedThreeROMatrix_ne_zero hT0 hT1 hT2).isUnit
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  · rw [h, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-! ### General Oscillator Volatility System and Explicit Block Inverse -/

/-- The `(m + 3) × (m + 3)` differential-jitter linear system matrix for frequencies `f`. -/
noncomputable def volatilitySystemMatrix {m : ℕ} (f : Fin (m + 3) → ℝ) :
    Matrix (Fin (m + 3)) (Fin (m + 3)) ℝ :=
  Matrix.of fun i j ↦
    if i.val = 0 then if j.val = 0 then (f 1 / f 0) ^ 2 else if j.val = 1 then 1 else 0
    else if i.val = 1 then if j.val = 0 then (f 2 / f 0) ^ 2 else if j.val = 2 then 1 else 0
    else if i.val = 2 then if j.val = 1 then (f 2 / f 1) ^ 2 else if j.val = 2 then 1 else 0
    else if j.val = 0 then (f i / f 0) ^ 2 else if j = i then 1 else 0

/-- Explicit `(m + 3) × (m + 3)` inverse matrix corresponding to `volatilitySystemMatrix f`. -/
noncomputable def volatilitySystemInvMatrix {m : ℕ} (f : Fin (m + 3) → ℝ) :
    Matrix (Fin (m + 3)) (Fin (m + 3)) ℝ :=
  Matrix.of fun i j ↦
    if i.val = 0 then
      if j.val = 0 then f 0 ^ 2 / (2 * f 1 ^ 2) else if j.val = 1 then f 0 ^ 2 / (2 * f 2 ^ 2)
      else if j.val = 2 then -(f 0 ^ 2 / (2 * f 2 ^ 2)) else 0
    else if i.val = 1 then
      if j.val = 0 then 1 / 2 else if j.val = 1 then -(f 1 ^ 2 / (2 * f 2 ^ 2))
      else if j.val = 2 then f 1 ^ 2 / (2 * f 2 ^ 2) else 0
    else if i.val = 2 then
      if j.val = 0 then -(f 2 ^ 2 / (2 * f 1 ^ 2))
      else if j.val = 1 then 1 / 2 else if j.val = 2 then 1 / 2 else 0
    else
      if j.val = 0 then -(f i ^ 2 / (2 * f 1 ^ 2)) else if j.val = 1 then -(f i ^ 2 / (2 * f 2 ^ 2))
      else if j.val = 2 then f i ^ 2 / (2 * f 2 ^ 2) else if j = i then 1 else 0

/-- Measurement vector of pairwise transferred jitter variances for `m + 3` oscillators. -/
noncomputable def transferredMeasurementVec {m : ℕ} (f σ : Fin (m + 3) → ℝ) : Fin (m + 3) → ℝ :=
  fun i ↦
    if i.val = 0 then pairwiseTransferredVar (f 0) (σ 0) (f 1) (σ 1)
    else if i.val = 1 then pairwiseTransferredVar (f 0) (σ 0) (f 2) (σ 2)
    else if i.val = 2 then pairwiseTransferredVar (f 1) (σ 1) (f 2) (σ 2)
    else pairwiseTransferredVar (f 0) (σ 0) (f i) (σ i)

/-- Entrywise evaluation of `volatilitySystemMatrix`. -/
theorem volatilitySystemMatrix_apply {m : ℕ} (f : Fin (m + 3) → ℝ) (i j : Fin (m + 3)) :
    volatilitySystemMatrix f i j =
      if i.val = 0 then if j.val = 0 then (f 1 / f 0) ^ 2 else if j.val = 1 then 1 else 0
      else if i.val = 1 then if j.val = 0 then (f 2 / f 0) ^ 2 else if j.val = 2 then 1 else 0
      else if i.val = 2 then if j.val = 1 then (f 2 / f 1) ^ 2 else if j.val = 2 then 1 else 0
      else if j.val = 0 then (f i / f 0) ^ 2 else if j = i then 1 else 0 := by rfl

/-- Entrywise evaluation of `volatilitySystemInvMatrix`. -/
theorem volatilitySystemInvMatrix_apply {m : ℕ} (f : Fin (m + 3) → ℝ) (i j : Fin (m + 3)) :
    volatilitySystemInvMatrix f i j =
      if i.val = 0 then
        if j.val = 0 then f 0 ^ 2 / (2 * f 1 ^ 2) else if j.val = 1 then f 0 ^ 2 / (2 * f 2 ^ 2)
        else if j.val = 2 then -(f 0 ^ 2 / (2 * f 2 ^ 2)) else 0
      else if i.val = 1 then
        if j.val = 0 then 1 / 2 else if j.val = 1 then -(f 1 ^ 2 / (2 * f 2 ^ 2))
        else if j.val = 2 then f 1 ^ 2 / (2 * f 2 ^ 2) else 0
      else if i.val = 2 then
        if j.val = 0 then -(f 2 ^ 2 / (2 * f 1 ^ 2))
        else if j.val = 1 then 1 / 2 else if j.val = 2 then 1 / 2 else 0
      else
        if j.val = 0 then -(f i ^ 2 / (2 * f 1 ^ 2))
        else if j.val = 1 then -(f i ^ 2 / (2 * f 2 ^ 2))
        else if j.val = 2 then f i ^ 2 / (2 * f 2 ^ 2) else if j = i then 1 else 0 := by rfl

/-- Componentwise evaluation of `transferredMeasurementVec`. -/
theorem transferredMeasurementVec_apply {m : ℕ} (f σ : Fin (m + 3) → ℝ) (i : Fin (m + 3)) :
    transferredMeasurementVec f σ i =
      if i.val = 0 then pairwiseTransferredVar (f 0) (σ 0) (f 1) (σ 1)
      else if i.val = 1 then pairwiseTransferredVar (f 0) (σ 0) (f 2) (σ 2)
      else if i.val = 2 then pairwiseTransferredVar (f 1) (σ 1) (f 2) (σ 2)
      else pairwiseTransferredVar (f 0) (σ 0) (f i) (σ i) := by rfl

private lemma mod_one_add_three {m : ℕ} : 1 % (m + 3) = 1 := Nat.mod_eq_of_lt (by omega)
@[simp] private lemma mod_two_add_three {m : ℕ} : 2 % (m + 3) = 2 := Nat.mod_eq_of_lt (by omega)
private lemma val_two_fin {m : ℕ} : (2 : Fin (m + 3)).val = 2 := mod_two_add_three
@[simp] private lemma two_ne_zero_fin {m : ℕ} : (2 : Fin (m + 3)) ≠ 0 := fun h ↦ by
  have hv := congr_arg Fin.val h; change 2 % (m + 3) = 0 at hv; rw [mod_two_add_three] at hv; omega
@[simp] private lemma zero_ne_two_fin {m : ℕ} : (0 : Fin (m + 3)) ≠ 2 := two_ne_zero_fin.symm
@[simp] private lemma two_ne_one_fin {m : ℕ} : (2 : Fin (m + 3)) ≠ 1 := fun h ↦ by
  have hv := congr_arg Fin.val h; change 2 % (m + 3) = 1 % (m + 3) at hv
  rw [mod_two_add_three, mod_one_add_three] at hv; omega
@[simp] private lemma one_ne_two_fin {m : ℕ} : (1 : Fin (m + 3)) ≠ 2 := two_ne_one_fin.symm
private lemma val_ne_one_of_ne {m : ℕ} {j : Fin (m + 3)} (h : j ≠ 1) : j.val ≠ 1 :=
  fun hv ↦ h (Fin.ext (hv.trans mod_one_add_three.symm))
private lemma val_ne_two_of_ne {m : ℕ} {j : Fin (m + 3)} (h : j ≠ 2) : j.val ≠ 2 :=
  fun hv ↦ h (Fin.ext (hv.trans val_two_fin.symm))

private lemma sum_fin_three_support {M : Type*} [AddCommMonoid M] {m : ℕ}
    (g : Fin (m + 3) → M) (hg : ∀ j : Fin (m + 3), j ≠ 0 → j.val ≠ 1 → j.val ≠ 2 → g j = 0) :
    ∑ j : Fin (m + 3), g j = g 0 + g 1 + g 2 := by
  rw [← Finset.sum_subset (Finset.subset_univ ({(0 : Fin (m + 3)), 1, 2} : Finset (Fin (m + 3))))]
  · rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton, add_assoc]
  · intro j _ hj; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    exact hg j hj.1 (val_ne_one_of_ne hj.2.1) (val_ne_two_of_ne hj.2.2)

private lemma sum_fin_four_support {M : Type*} [AddCommMonoid M] {m : ℕ}
    (g : Fin (m + 3) → M) (i : Fin (m + 3)) (hi : 3 ≤ i.val)
    (hg : ∀ j : Fin (m + 3), j ≠ 0 → j.val ≠ 1 → j.val ≠ 2 → j ≠ i → g j = 0) :
    ∑ j : Fin (m + 3), g j = g 0 + g 1 + g 2 + g i := by
  have hi0 : (0 : Fin (m + 3)) ≠ i := fun h ↦ by have := congr_arg Fin.val h; simp at this; omega
  have hi1 : (1 : Fin (m + 3)) ≠ i := fun h ↦ by have := congr_arg Fin.val h; simp at this; omega
  have hi2 : (2 : Fin (m + 3)) ≠ i := fun h ↦ by have := congr_arg Fin.val h; simp at this; omega
  rw [← Finset.sum_subset
    (Finset.subset_univ ({(0 : Fin (m + 3)), 1, 2, i} : Finset (Fin (m + 3))))]
  · rw [Finset.sum_insert (by simp [hi0]), Finset.sum_insert (by simp [hi1]),
      Finset.sum_insert (by simp [hi2]), Finset.sum_singleton, add_assoc, add_assoc]
  · intro j _ hj; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    exact hg j hj.1 (val_ne_one_of_ne hj.2.1) (val_ne_two_of_ne hj.2.2.1) hj.2.2.2

/-- Component `0` of `volatilitySystemMatrix f *ᵥ x` is `(f 1 / f 0) ^ 2 * x 0 + x 1`. -/
theorem volatilitySystemMatrix_mulVec_zero {m : ℕ} (f x : Fin (m + 3) → ℝ) :
    (volatilitySystemMatrix f *ᵥ x) 0 = (f 1 / f 0) ^ 2 * x 0 + x 1 := by
  change ∑ j : Fin (m + 3), volatilitySystemMatrix f 0 j * x j = _; rw [sum_fin_three_support]
  · simp [volatilitySystemMatrix]
  · intro j hj0 hj1 _; simp [volatilitySystemMatrix, hj0, hj1]

/-- Component `1` of `volatilitySystemMatrix f *ᵥ x` is `(f 2 / f 0) ^ 2 * x 0 + x 2`. -/
theorem volatilitySystemMatrix_mulVec_one {m : ℕ} (f x : Fin (m + 3) → ℝ) :
    (volatilitySystemMatrix f *ᵥ x) 1 = (f 2 / f 0) ^ 2 * x 0 + x 2 := by
  change ∑ j : Fin (m + 3), volatilitySystemMatrix f 1 j * x j = _; rw [sum_fin_three_support]
  · simp [volatilitySystemMatrix]
  · intro j hj0 _ hj2; simp [volatilitySystemMatrix, hj0, hj2]

/-- Component `2` of `volatilitySystemMatrix f *ᵥ x` is `(f 2 / f 1) ^ 2 * x 1 + x 2`. -/
theorem volatilitySystemMatrix_mulVec_two {m : ℕ} (f x : Fin (m + 3) → ℝ) :
    (volatilitySystemMatrix f *ᵥ x) 2 = (f 2 / f 1) ^ 2 * x 1 + x 2 := by
  change ∑ j : Fin (m + 3), volatilitySystemMatrix f 2 j * x j = _; rw [sum_fin_three_support]
  · simp [volatilitySystemMatrix]
  · intro j _ hj1 hj2; simp [volatilitySystemMatrix, hj1, hj2]

/-- For `3 ≤ i.val`, `(volatilitySystemMatrix f *ᵥ x) i = (f i / f 0) ^ 2 * x 0 + x i`. -/
theorem volatilitySystemMatrix_mulVec_of_three_le {m : ℕ} (f x : Fin (m + 3) → ℝ)
    {i : Fin (m + 3)} (hi : 3 ≤ i.val) :
    (volatilitySystemMatrix f *ᵥ x) i = (f i / f 0) ^ 2 * x 0 + x i := by
  have hi0 : i ≠ 0 := fun h ↦ by subst h; simp at hi
  have hi1 : i.val ≠ 1 := by omega
  have hi2 : i.val ≠ 2 := by omega
  have h1i : (1 : Fin (m + 3)) ≠ i := fun h ↦ hi1 (by rw [← h]; exact mod_one_add_three)
  have h2i : (2 : Fin (m + 3)) ≠ i := fun h ↦ hi2 (by rw [← h]; exact val_two_fin)
  change ∑ j : Fin (m + 3), volatilitySystemMatrix f i j * x j = _
  rw [sum_fin_four_support _ i hi]; · simp [volatilitySystemMatrix, hi0, hi1, hi2, h1i, h2i]
  · intro j hj0 _ _ hji; simp [volatilitySystemMatrix, hi0, hi1, hi2, hj0, hji]

/-- Matrix-vector identity expressing `transferredMeasurementVec f σ` via
`volatilitySystemMatrix f` applied to `fun i ↦ (σ i) ^ 2`. -/
theorem volatilitySystemMatrix_mulVec_sq {m : ℕ} (f σ : Fin (m + 3) → ℝ) :
    volatilitySystemMatrix f *ᵥ (fun i ↦ (σ i) ^ 2) = transferredMeasurementVec f σ := by
  ext i; rcases eq_or_ne i 0 with rfl | hi0
  · rw [volatilitySystemMatrix_mulVec_zero]
    simp [transferredMeasurementVec, pairwiseTransferredVar_def]
  rcases eq_or_ne i.val 1 with hi1 | hi1
  · obtain rfl : i = 1 := Fin.ext (hi1.trans mod_one_add_three.symm)
    rw [volatilitySystemMatrix_mulVec_one]
    simp [transferredMeasurementVec, pairwiseTransferredVar_def]
  rcases eq_or_ne i.val 2 with hi2 | hi2
  · obtain rfl : i = 2 := Fin.ext (hi2.trans val_two_fin.symm)
    rw [volatilitySystemMatrix_mulVec_two]
    simp [transferredMeasurementVec, pairwiseTransferredVar_def]
  have hi0_val : i.val ≠ 0 := Fin.val_ne_zero_iff.mpr hi0
  rw [volatilitySystemMatrix_mulVec_of_three_le f _ (by omega)]
  simp [transferredMeasurementVec, hi0, hi1, hi2, pairwiseTransferredVar_def]

/-- Component `0` of `volatilitySystemInvMatrix f *ᵥ y`. -/
theorem volatilitySystemInvMatrix_mulVec_zero {m : ℕ} (f y : Fin (m + 3) → ℝ) :
    (volatilitySystemInvMatrix f *ᵥ y) 0 =
      (f 0 ^ 2 / (2 * f 1 ^ 2)) * y 0 + (f 0 ^ 2 / (2 * f 2 ^ 2)) * y 1 -
        (f 0 ^ 2 / (2 * f 2 ^ 2)) * y 2 := by
  change ∑ j : Fin (m + 3), volatilitySystemInvMatrix f 0 j * y j = _; rw [sum_fin_three_support]
  · simp [volatilitySystemInvMatrix]; ring
  · intro j hj0 hj1 hj2; simp [volatilitySystemInvMatrix, hj0, hj1, hj2]

/-- Component `1` of `volatilitySystemInvMatrix f *ᵥ y`. -/
theorem volatilitySystemInvMatrix_mulVec_one {m : ℕ} (f y : Fin (m + 3) → ℝ) :
    (volatilitySystemInvMatrix f *ᵥ y) 1 =
      (1 / 2) * y 0 - (f 1 ^ 2 / (2 * f 2 ^ 2)) * y 1 + (f 1 ^ 2 / (2 * f 2 ^ 2)) * y 2 := by
  change ∑ j : Fin (m + 3), volatilitySystemInvMatrix f 1 j * y j = _; rw [sum_fin_three_support]
  · simp [volatilitySystemInvMatrix]; ring
  · intro j hj0 hj1 hj2; simp [volatilitySystemInvMatrix, hj0, hj1, hj2]

/-- Component `2` of `volatilitySystemInvMatrix f *ᵥ y`. -/
theorem volatilitySystemInvMatrix_mulVec_two {m : ℕ} (f y : Fin (m + 3) → ℝ) :
    (volatilitySystemInvMatrix f *ᵥ y) 2 =
      -(f 2 ^ 2 / (2 * f 1 ^ 2)) * y 0 + (1 / 2) * y 1 + (1 / 2) * y 2 := by
  change ∑ j : Fin (m + 3), volatilitySystemInvMatrix f 2 j * y j = _; rw [sum_fin_three_support]
  · simp [volatilitySystemInvMatrix]
  · intro j hj0 hj1 hj2; simp [volatilitySystemInvMatrix, hj0, hj1, hj2]

/-- Component `i` of `volatilitySystemInvMatrix f *ᵥ y` for `3 ≤ i.val`. -/
theorem volatilitySystemInvMatrix_mulVec_of_three_le {m : ℕ} (f y : Fin (m + 3) → ℝ)
    {i : Fin (m + 3)} (hi : 3 ≤ i.val) :
    (volatilitySystemInvMatrix f *ᵥ y) i =
      -(f i ^ 2 / (2 * f 1 ^ 2)) * y 0 - (f i ^ 2 / (2 * f 2 ^ 2)) * y 1 +
        (f i ^ 2 / (2 * f 2 ^ 2)) * y 2 + y i := by
  have hi0 : i ≠ 0 := fun h ↦ by subst h; simp at hi
  have hi1 : i.val ≠ 1 := by omega
  have hi2 : i.val ≠ 2 := by omega
  change ∑ j : Fin (m + 3), volatilitySystemInvMatrix f i j * y j = _
  rw [sum_fin_four_support _ i hi]; · simp [volatilitySystemInvMatrix, hi0, hi1, hi2]; ring
  · intro j hj0 hj1 hj2 hji; simp [volatilitySystemInvMatrix, hi0, hi1, hi2, hj0, hj1, hj2, hji]

/-- Applying `volatilitySystemMatrix f` after `volatilitySystemInvMatrix f` is the identity. -/
theorem volatilitySystemMatrix_mulVec_inv_mulVec {m : ℕ} {f : Fin (m + 3) → ℝ}
    (hf : ∀ i : Fin (m + 3), 0 < f i) (y : Fin (m + 3) → ℝ) :
    volatilitySystemMatrix f *ᵥ (volatilitySystemInvMatrix f *ᵥ y) = y := by
  have hf0 := (hf 0).ne'; have hf1 := (hf 1).ne'; have hf2 := (hf 2).ne'
  ext i; rcases eq_or_ne i 0 with rfl | hi0
  · rw [volatilitySystemMatrix_mulVec_zero, volatilitySystemInvMatrix_mulVec_zero,
      volatilitySystemInvMatrix_mulVec_one]; field_simp; ring
  rcases eq_or_ne i.val 1 with hi1 | hi1
  · obtain rfl : i = 1 := Fin.ext (hi1.trans mod_one_add_three.symm)
    rw [volatilitySystemMatrix_mulVec_one, volatilitySystemInvMatrix_mulVec_zero,
      volatilitySystemInvMatrix_mulVec_two]; field_simp; ring
  rcases eq_or_ne i.val 2 with hi2 | hi2
  · obtain rfl : i = 2 := Fin.ext (hi2.trans val_two_fin.symm)
    rw [volatilitySystemMatrix_mulVec_two, volatilitySystemInvMatrix_mulVec_one,
      volatilitySystemInvMatrix_mulVec_two]; field_simp; ring
  have hi0_val : i.val ≠ 0 := Fin.val_ne_zero_iff.mpr hi0
  have hi3 : 3 ≤ i.val := by omega
  rw [volatilitySystemMatrix_mulVec_of_three_le f _ hi3, volatilitySystemInvMatrix_mulVec_zero,
    volatilitySystemInvMatrix_mulVec_of_three_le f y hi3]; field_simp; ring

/-- Applying `volatilitySystemInvMatrix f` after `volatilitySystemMatrix f` is the identity. -/
theorem volatilitySystemInvMatrix_mulVec_self_mulVec {m : ℕ} {f : Fin (m + 3) → ℝ}
    (hf : ∀ i : Fin (m + 3), 0 < f i) (x : Fin (m + 3) → ℝ) :
    volatilitySystemInvMatrix f *ᵥ (volatilitySystemMatrix f *ᵥ x) = x := by
  have hf0 := (hf 0).ne'; have hf1 := (hf 1).ne'; have hf2 := (hf 2).ne'
  ext i; rcases eq_or_ne i 0 with rfl | hi0
  · rw [volatilitySystemInvMatrix_mulVec_zero, volatilitySystemMatrix_mulVec_zero,
      volatilitySystemMatrix_mulVec_one, volatilitySystemMatrix_mulVec_two]; field_simp; ring
  rcases eq_or_ne i.val 1 with hi1 | hi1
  · obtain rfl : i = 1 := Fin.ext (hi1.trans mod_one_add_three.symm)
    rw [volatilitySystemInvMatrix_mulVec_one, volatilitySystemMatrix_mulVec_zero,
      volatilitySystemMatrix_mulVec_one, volatilitySystemMatrix_mulVec_two]; field_simp; ring
  rcases eq_or_ne i.val 2 with hi2 | hi2
  · obtain rfl : i = 2 := Fin.ext (hi2.trans val_two_fin.symm)
    rw [volatilitySystemInvMatrix_mulVec_two, volatilitySystemMatrix_mulVec_zero,
      volatilitySystemMatrix_mulVec_one, volatilitySystemMatrix_mulVec_two]; field_simp; ring
  have hi0_val : i.val ≠ 0 := Fin.val_ne_zero_iff.mpr hi0
  have hi3 : 3 ≤ i.val := by omega
  rw [volatilitySystemInvMatrix_mulVec_of_three_le f _ hi3, volatilitySystemMatrix_mulVec_zero,
    volatilitySystemMatrix_mulVec_one, volatilitySystemMatrix_mulVec_two,
    volatilitySystemMatrix_mulVec_of_three_le f x hi3]; field_simp; ring

/-- Right inverse identity `volatilitySystemMatrix f * volatilitySystemInvMatrix f = 1`. -/
theorem volatilitySystemMatrix_mul_inv {m : ℕ} {f : Fin (m + 3) → ℝ}
    (hf : ∀ i : Fin (m + 3), 0 < f i) :
    volatilitySystemMatrix f * volatilitySystemInvMatrix f = 1 := by
  ext i j
  have h := congr_fun (volatilitySystemMatrix_mulVec_inv_mulVec hf
    (fun k ↦ (1 : Matrix (Fin (m + 3)) (Fin (m + 3)) ℝ) k j)) i
  have hcol : (volatilitySystemInvMatrix f *ᵥ
      fun k ↦ (1 : Matrix (Fin (m + 3)) (Fin (m + 3)) ℝ) k j) =
      fun k ↦ volatilitySystemInvMatrix f k j := by
    ext k; change (volatilitySystemInvMatrix f * (1 : Matrix (Fin (m + 3)) (Fin (m + 3)) ℝ)) k j = _
    rw [Matrix.mul_one]
  rwa [hcol] at h

/-- Left inverse identity `volatilitySystemInvMatrix f * volatilitySystemMatrix f = 1`. -/
theorem volatilitySystemInvMatrix_mul_self {m : ℕ} {f : Fin (m + 3) → ℝ}
    (hf : ∀ i : Fin (m + 3), 0 < f i) :
    volatilitySystemInvMatrix f * volatilitySystemMatrix f = 1 := by
  ext i j
  have h := congr_fun (volatilitySystemInvMatrix_mulVec_self_mulVec hf
    (fun k ↦ (1 : Matrix (Fin (m + 3)) (Fin (m + 3)) ℝ) k j)) i
  have hcol : (volatilitySystemMatrix f *ᵥ
      fun k ↦ (1 : Matrix (Fin (m + 3)) (Fin (m + 3)) ℝ) k j) =
      fun k ↦ volatilitySystemMatrix f k j := by
    ext k; change (volatilitySystemMatrix f * (1 : Matrix (Fin (m + 3)) (Fin (m + 3)) ℝ)) k j = _
    rw [Matrix.mul_one]
  rwa [hcol] at h

/-- For positive frequencies `hf : ∀ i, 0 < f i`, `volatilitySystemMatrix f` is a unit. -/
theorem isUnit_volatilitySystemMatrix {m : ℕ} {f : Fin (m + 3) → ℝ}
    (hf : ∀ i : Fin (m + 3), 0 < f i) : IsUnit (volatilitySystemMatrix f) :=
  ⟨⟨volatilitySystemMatrix f, volatilitySystemInvMatrix f,
    volatilitySystemMatrix_mul_inv hf, volatilitySystemInvMatrix_mul_self hf⟩, rfl⟩

/-- Explicit formula for `(volatilitySystemMatrix f)⁻¹` when all frequencies are positive. -/
theorem inv_volatilitySystemMatrix {m : ℕ} {f : Fin (m + 3) → ℝ}
    (hf : ∀ i : Fin (m + 3), 0 < f i) :
    (volatilitySystemMatrix f)⁻¹ = volatilitySystemInvMatrix f :=
  Matrix.inv_eq_right_inv (volatilitySystemMatrix_mul_inv hf)

/-- Unique solution characterization for `volatilitySystemMatrix f *ᵥ x = y`. -/
theorem volatilitySystemMatrix_mulVec_eq_iff {m : ℕ} {f : Fin (m + 3) → ℝ}
    (hf : ∀ i : Fin (m + 3), 0 < f i) (x y : Fin (m + 3) → ℝ) :
    volatilitySystemMatrix f *ᵥ x = y ↔ x = volatilitySystemInvMatrix f *ᵥ y :=
  ⟨fun h ↦ h ▸ (volatilitySystemInvMatrix_mulVec_self_mulVec hf x).symm,
   fun h ↦ h ▸ volatilitySystemMatrix_mulVec_inv_mulVec hf y⟩

/-! ### Matrix Norms, Condition Number Bounds, and Relative Error Estimates -/

/-- Maximum pairwise frequency ratio `max_{i, j} (f i / f j)` over `Fin (m + 3)`. -/
noncomputable def maxFreqRatio {m : ℕ} (f : Fin (m + 3) → ℝ) : ℝ :=
  Finset.sup' Finset.univ Finset.univ_nonempty
    (fun p : Fin (m + 3) × Fin (m + 3) ↦ f p.1 / f p.2)

/-- Definitional expansion of `maxFreqRatio`. -/
theorem maxFreqRatio_def {m : ℕ} (f : Fin (m + 3) → ℝ) :
    maxFreqRatio f = Finset.sup' Finset.univ Finset.univ_nonempty
      (fun p : Fin (m + 3) × Fin (m + 3) ↦ f p.1 / f p.2) := by rfl

/-- Every pairwise frequency ratio `f i / f j` is bounded above by `maxFreqRatio f`. -/
theorem div_le_maxFreqRatio {m : ℕ} (f : Fin (m + 3) → ℝ) (i j : Fin (m + 3)) :
    f i / f j ≤ maxFreqRatio f :=
  Finset.le_sup' (fun p : Fin (m + 3) × Fin (m + 3) ↦ f p.1 / f p.2) (Finset.mem_univ (i, j))

/-- For positive frequencies `hf : ∀ i, 0 < f i`, `1 ≤ maxFreqRatio f`. -/
theorem one_le_maxFreqRatio {m : ℕ} {f : Fin (m + 3) → ℝ} (hf : ∀ i : Fin (m + 3), 0 < f i) :
    1 ≤ maxFreqRatio f := (div_self (hf 0).ne').symm.trans_le (div_le_maxFreqRatio f 0 0)

/-- For positive frequencies `hf : ∀ i, 0 < f i`, `(f i / f j) ^ 2 ≤ (maxFreqRatio f) ^ 2`. -/
theorem sq_div_le_sq_maxFreqRatio {m : ℕ} {f : Fin (m + 3) → ℝ}
    (hf : ∀ i : Fin (m + 3), 0 < f i) (i j : Fin (m + 3)) :
    (f i / f j) ^ 2 ≤ (maxFreqRatio f) ^ 2 := by
  have hpos : 0 ≤ f i / f j := div_nonneg (hf i).le (hf j).le
  exact sq_le_sq' (by linarith [div_le_maxFreqRatio f i j]) (div_le_maxFreqRatio f i j)

private lemma linfty_opNorm_le_iff {n : Type*} [Fintype n] (A : Matrix n n ℝ) {C : ℝ}
    (hC : 0 ≤ C) : ‖A‖ ≤ C ↔ ∀ i : n, ∑ j : n, ‖A i j‖ ≤ C := by
  rw [Matrix.linfty_opNorm_def, ← NNReal.coe_mk C hC, NNReal.coe_le_coe, Finset.sup_le_iff]
  refine ⟨fun h i ↦ by simpa [NNReal.coe_sum] using NNReal.coe_le_coe.mpr (h i (Finset.mem_univ i)),
    fun h i _ ↦ by rw [← NNReal.coe_le_coe]; simpa [NNReal.coe_sum] using h i⟩

private lemma row_sum_le_linfty_opNorm {n : Type*} [Fintype n] (A : Matrix n n ℝ) (i : n) :
    ∑ j : n, ‖A i j‖ ≤ ‖A‖ := by
  rw [Matrix.linfty_opNorm_def]
  have hi : (∑ j : n, ‖A i j‖₊ : ℝ≥0) ≤ Finset.univ.sup fun k : n ↦ ∑ j : n, ‖A k j‖₊ :=
    Finset.le_sup (f := fun k : n ↦ ∑ j : n, ‖A k j‖₊) (Finset.mem_univ i)
  simpa [NNReal.coe_sum] using NNReal.coe_le_coe.mpr hi

@[simp] private lemma sq_abs_div_abs (a b : ℝ) : (|a| / |b|) ^ 2 = (a / b) ^ 2 := by
  rw [div_pow, sq_abs, sq_abs, ← div_pow]

private lemma row_sum_volatilitySystemMatrix {m : ℕ} (f : Fin (m + 3) → ℝ) (i : Fin (m + 3)) :
    ∑ j : Fin (m + 3), ‖volatilitySystemMatrix f i j‖ =
      if i.val = 0 then (f 1 / f 0) ^ 2 + 1 else if i.val = 1 then (f 2 / f 0) ^ 2 + 1
      else if i.val = 2 then (f 2 / f 1) ^ 2 + 1 else (f i / f 0) ^ 2 + 1 := by
  rcases eq_or_ne i 0 with rfl | hi0
  · rw [sum_fin_three_support]; · simp [volatilitySystemMatrix]
    · intro j hj0 hj1 _; simp [volatilitySystemMatrix, hj0, hj1]
  rcases eq_or_ne i.val 1 with hi1 | hi1
  · rw [sum_fin_three_support]; · simp [volatilitySystemMatrix, hi0, hi1]
    · intro j hj0 _ hj2; simp [volatilitySystemMatrix, hi0, hi1, hj0, hj2]
  rcases eq_or_ne i.val 2 with hi2 | hi2
  · rw [sum_fin_three_support]; · simp [volatilitySystemMatrix, hi0, hi2]
    · intro j _ hj1 hj2; simp [volatilitySystemMatrix, hi0, hi2, hj1, hj2]
  have hi0_val : i.val ≠ 0 := Fin.val_ne_zero_iff.mpr hi0
  have h1i : (1 : Fin (m + 3)) ≠ i := fun h ↦ hi1 (by rw [← h]; exact mod_one_add_three)
  have h2i : (2 : Fin (m + 3)) ≠ i := fun h ↦ hi2 (by rw [← h]; exact val_two_fin)
  rw [sum_fin_four_support _ i (by omega)]; · simp [volatilitySystemMatrix, hi0, hi1, hi2, h1i, h2i]
  · intro j hj0 _ _ hji; simp [volatilitySystemMatrix, hi0, hi1, hi2, hj0, hji]

private lemma norm_half_sq_div (a b : ℝ) : ‖a ^ 2 / (2 * b ^ 2)‖ = (1 / 2 : ℝ) * (a / b) ^ 2 := by
  rw [Real.norm_of_nonneg (by positivity)]; ring

private lemma row_sum_volatilitySystemInvMatrix {m : ℕ} (f : Fin (m + 3) → ℝ) (i : Fin (m + 3)) :
    ∑ j : Fin (m + 3), ‖volatilitySystemInvMatrix f i j‖ =
      if i.val = 0 then (1 / 2 : ℝ) * (f 0 / f 1) ^ 2 + (f 0 / f 2) ^ 2
      else if i.val = 1 then (1 / 2 : ℝ) + (f 1 / f 2) ^ 2
      else if i.val = 2 then (1 / 2 : ℝ) * (f 2 / f 1) ^ 2 + 1
      else (1 / 2 : ℝ) * (f i / f 1) ^ 2 + (f i / f 2) ^ 2 + 1 := by
  rcases eq_or_ne i 0 with rfl | hi0
  · rw [sum_fin_three_support]
    · simp only [volatilitySystemInvMatrix, Matrix.of_apply, Fin.val_zero, ↓reduceIte,
        Fin.val_one', mod_one_add_three, one_ne_zero, val_two_fin, OfNat.ofNat_ne_zero,
        (by decide : (2 : ℕ) ≠ 1), norm_neg, norm_half_sq_div]; ring
    · intro j hj0 hj1 hj2; simp [volatilitySystemInvMatrix, hj0, hj1, hj2]
  rcases eq_or_ne i.val 1 with hi1 | hi1
  · rw [sum_fin_three_support]
    · simp only [volatilitySystemInvMatrix, Matrix.of_apply, hi1, one_ne_zero, ↓reduceIte,
        Fin.val_zero, Fin.val_one', mod_one_add_three, val_two_fin, OfNat.ofNat_ne_zero,
        (by decide : (2 : ℕ) ≠ 1), norm_neg, norm_half_sq_div]
      rw [Real.norm_of_nonneg (by norm_num)]; ring
    · intro j hj0 hj1 hj2; simp [volatilitySystemInvMatrix, hi0, hi1, hj0, hj1, hj2]
  rcases eq_or_ne i.val 2 with hi2 | hi2
  · rw [sum_fin_three_support]
    · simp only [volatilitySystemInvMatrix, Matrix.of_apply, hi2, OfNat.ofNat_ne_zero,
        (by decide : (2 : ℕ) ≠ 1), ↓reduceIte, Fin.val_zero, Fin.val_one', mod_one_add_three,
        one_ne_zero, val_two_fin, norm_neg, norm_half_sq_div]
      rw [Real.norm_of_nonneg (by norm_num)]; ring
    · intro j hj0 hj1 hj2; simp [volatilitySystemInvMatrix, hi0, hi2, hj0, hj1, hj2]
  have hi0_val : i.val ≠ 0 := Fin.val_ne_zero_iff.mpr hi0
  rw [sum_fin_four_support _ i (by omega)]
  · simp only [volatilitySystemInvMatrix, Matrix.of_apply, hi0_val, hi1, hi2, ↓reduceIte,
      Fin.val_zero, Fin.val_one', mod_one_add_three, one_ne_zero, val_two_fin,
      OfNat.ofNat_ne_zero, (by decide : (2 : ℕ) ≠ 1), norm_neg, norm_half_sq_div, norm_one]; ring
  · intro j hj0 hj1 hj2 hji; simp [volatilitySystemInvMatrix, hi0, hi1, hi2, hj0, hj1, hj2, hji]

/-- Upper bound on the `ℓ_∞` operator norm of `volatilitySystemMatrix f`. -/
theorem linfty_opNorm_volatilitySystemMatrix_le {m : ℕ} {f : Fin (m + 3) → ℝ}
    (hf : ∀ i : Fin (m + 3), 0 < f i) :
    ‖volatilitySystemMatrix f‖ ≤ 1 + (maxFreqRatio f) ^ 2 := by
  rw [linfty_opNorm_le_iff _ (by positivity)]; intro i; rw [row_sum_volatilitySystemMatrix]
  split_ifs <;> linarith [sq_div_le_sq_maxFreqRatio hf 1 0, sq_div_le_sq_maxFreqRatio hf 2 0,
    sq_div_le_sq_maxFreqRatio hf 2 1, sq_div_le_sq_maxFreqRatio hf i 0]

/-- Upper bound on the `ℓ_∞` operator norm of `volatilitySystemInvMatrix f`. -/
theorem linfty_opNorm_volatilitySystemInvMatrix_le {m : ℕ} {f : Fin (m + 3) → ℝ}
    (hf : ∀ i : Fin (m + 3), 0 < f i) :
    ‖volatilitySystemInvMatrix f‖ ≤ 1 + (3 / 2 : ℝ) * (maxFreqRatio f) ^ 2 := by
  rw [linfty_opNorm_le_iff _ (by positivity)]; intro i; rw [row_sum_volatilitySystemInvMatrix]
  have hLnonneg : 0 ≤ (maxFreqRatio f) ^ 2 := sq_nonneg _
  split_ifs <;> linarith [sq_div_le_sq_maxFreqRatio hf 0 1, sq_div_le_sq_maxFreqRatio hf 0 2,
    sq_div_le_sq_maxFreqRatio hf 1 2, sq_div_le_sq_maxFreqRatio hf 2 1,
    sq_div_le_sq_maxFreqRatio hf i 1, sq_div_le_sq_maxFreqRatio hf i 2]

/-- Upper bound on the `ℓ_∞` condition number of `volatilitySystemMatrix f`. -/
theorem linftyCondNumber_volatilitySystemMatrix_le {m : ℕ} {f : Fin (m + 3) → ℝ}
    (hf : ∀ i : Fin (m + 3), 0 < f i) :
    (volatilitySystemMatrix f).linftyCondNumber ≤
      (1 + (maxFreqRatio f) ^ 2) * (1 + (3 / 2 : ℝ) * (maxFreqRatio f) ^ 2) := by
  rw [Matrix.linftyCondNumber_def, inv_volatilitySystemMatrix hf]
  exact mul_le_mul (linfty_opNorm_volatilitySystemMatrix_le hf)
    (linfty_opNorm_volatilitySystemInvMatrix_le hf) (norm_nonneg _) (by positivity)

/-- Worst-case `ℓ_∞` relative error bound for an invertible real matrix via its condition
number. -/
theorem relError_le_linftyCondNumber_mul {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : IsUnit M) {x x_hat y y_hat : n → ℝ}
    (hy : M *ᵥ x = y) (hy_hat : M *ᵥ x_hat = y_hat) (hx : x ≠ 0) :
    ‖x_hat - x‖ / ‖x‖ ≤ M.linftyCondNumber * (‖y_hat - y‖ / ‖y‖) := by
  have hdet : IsUnit M.det := M.isUnit_iff_isUnit_det.mp hM
  have hx_inv : x = M⁻¹ *ᵥ y := by
    rw [← hy, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hdet, Matrix.one_mulVec]
  have hx_hat_inv : x_hat = M⁻¹ *ᵥ y_hat := by
    rw [← hy_hat, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hdet, Matrix.one_mulVec]
  have hy_ne : y ≠ 0 := fun hy0 ↦ hx (by rw [hx_inv, hy0, Matrix.mulVec_zero])
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx; have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
  have hdiff : ‖x_hat - x‖ ≤ ‖M⁻¹‖ * ‖y_hat - y‖ := by
    rw [show x_hat - x = M⁻¹ *ᵥ (y_hat - y) by rw [Matrix.mulVec_sub, ← hx_hat_inv, ← hx_inv]]
    exact Matrix.linfty_opNorm_mulVec M⁻¹ (y_hat - y)
  have hy_le : ‖y‖ ≤ ‖M‖ * ‖x‖ := hy ▸ Matrix.linfty_opNorm_mulVec M x
  have hprod : ‖x_hat - x‖ * ‖y‖ ≤ (M.linftyCondNumber * ‖y_hat - y‖) * ‖x‖ :=
    (mul_le_mul hdiff hy_le hy_pos.le (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq
      (by rw [Matrix.linftyCondNumber_def]; ring)
  rwa [mul_div_assoc', div_le_iff₀ hx_pos, div_mul_eq_mul_div, le_div_iff₀ hy_pos]

/-- Worst-case `ℓ_∞` relative error bound for solving `volatilitySystemMatrix f *ᵥ x = y`. -/
theorem relError_volatilitySystemMatrix_le {m : ℕ} {f : Fin (m + 3) → ℝ}
    (hf : ∀ i : Fin (m + 3), 0 < f i) {x x_hat y y_hat : Fin (m + 3) → ℝ}
    (hy : volatilitySystemMatrix f *ᵥ x = y)
    (hy_hat : volatilitySystemMatrix f *ᵥ x_hat = y_hat) (hx : x ≠ 0) :
    ‖x_hat - x‖ / ‖x‖ ≤
      (1 + (maxFreqRatio f) ^ 2) * (1 + (3 / 2 : ℝ) * (maxFreqRatio f) ^ 2) *
        (‖y_hat - y‖ / ‖y‖) :=
  (relError_le_linftyCondNumber_mul (isUnit_volatilitySystemMatrix hf) hy hy_hat hx).trans
    (mul_le_mul_of_nonneg_right (linftyCondNumber_volatilitySystemMatrix_le hf)
      (div_nonneg (norm_nonneg _) (norm_nonneg _)))

/-! ### Stability Under Comparable Frequencies and Equal-Frequency Evaluation -/

/-- If every pairwise frequency ratio satisfies `f i / f j ≤ B`, then `maxFreqRatio f ≤ B`. -/
theorem maxFreqRatio_le_of_div_le {m : ℕ} {f : Fin (m + 3) → ℝ} {B : ℝ}
    (hB : ∀ i j : Fin (m + 3), f i / f j ≤ B) : maxFreqRatio f ≤ B :=
  Finset.sup'_le _ _ fun p _ ↦ hB p.1 p.2

/-- Condition number bound for `volatilitySystemMatrix f` when every frequency ratio `f i / f j`
is bounded above by `B`. -/
theorem linftyCondNumber_volatilitySystemMatrix_le_of_div_le {m : ℕ} {f : Fin (m + 3) → ℝ}
    (hf : ∀ i : Fin (m + 3), 0 < f i) {B : ℝ} (hB : ∀ i j : Fin (m + 3), f i / f j ≤ B) :
    (volatilitySystemMatrix f).linftyCondNumber ≤ (1 + B ^ 2) * (1 + (3 / 2 : ℝ) * B ^ 2) := by
  have hL1 := one_le_maxFreqRatio hf; have hLB := maxFreqRatio_le_of_div_le hB
  have hsq : (maxFreqRatio f) ^ 2 ≤ B ^ 2 := sq_le_sq' (by linarith) hLB
  refine (linftyCondNumber_volatilitySystemMatrix_le hf).trans ?_
  exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)

/-- When all oscillator frequencies are equal to `c > 0`, `maxFreqRatio (fun _ ↦ c) = 1`. -/
theorem maxFreqRatio_const {m : ℕ} {c : ℝ} (hc : 0 < c) :
    maxFreqRatio (fun _ : Fin (m + 3) ↦ c) = 1 :=
  le_antisymm (maxFreqRatio_le_of_div_le fun _ _ ↦ by rw [div_self hc.ne'])
    (one_le_maxFreqRatio fun _ ↦ hc)

/-- At equal frequencies `c > 0`, `‖volatilitySystemMatrix (fun _ : Fin (m + 3) ↦ c)‖ = 2`. -/
theorem linfty_opNorm_volatilitySystemMatrix_const {m : ℕ} {c : ℝ} (hc : 0 < c) :
    ‖volatilitySystemMatrix (fun _ : Fin (m + 3) ↦ c)‖ = 2 := by
  refine le_antisymm ?_ ?_
  · have hle := linfty_opNorm_volatilitySystemMatrix_le (m := m) (f := fun _ ↦ c) (fun _ ↦ hc)
    rw [maxFreqRatio_const hc] at hle; linarith
  · have hrow := row_sum_le_linfty_opNorm (volatilitySystemMatrix (fun _ : Fin (m + 3) ↦ c)) 0
    rw [row_sum_volatilitySystemMatrix] at hrow; simp [div_self hc.ne'] at hrow; linarith

/-- Exact `ℓ_∞` operator norm of `volatilitySystemInvMatrix` at equal frequencies on
`Fin (m + 4)`. -/
theorem linfty_opNorm_volatilitySystemInvMatrix_const_succ {m : ℕ} {c : ℝ} (hc : 0 < c) :
    ‖volatilitySystemInvMatrix (fun _ : Fin (m + 4) ↦ c)‖ = 5 / 2 := by
  refine le_antisymm ?_ ?_
  · have hle := linfty_opNorm_volatilitySystemInvMatrix_le (m := m + 1)
      (f := fun _ : Fin (m + 4) ↦ c) (fun _ ↦ hc)
    rw [maxFreqRatio_const (m := m + 1) hc] at hle; linarith
  · let i3 : Fin (m + 4) := ⟨3, by omega⟩
    have hrow := row_sum_le_linfty_opNorm
      (volatilitySystemInvMatrix (fun _ : Fin (m + 4) ↦ c)) i3
    rw [row_sum_volatilitySystemInvMatrix (m := m + 1)] at hrow
    simp only [i3, (by decide : (3 : ℕ) ≠ 0), (by decide : (3 : ℕ) ≠ 1),
      (by decide : (3 : ℕ) ≠ 2), ↓reduceIte, div_self hc.ne'] at hrow; linarith

/-- Exact `ℓ_∞` condition number of `volatilitySystemMatrix` at equal frequencies on
`Fin (m + 4)`. -/
theorem linftyCondNumber_volatilitySystemMatrix_const_succ {m : ℕ} {c : ℝ} (hc : 0 < c) :
    (volatilitySystemMatrix (fun _ : Fin (m + 4) ↦ c)).linftyCondNumber = 5 := by
  rw [Matrix.linftyCondNumber_def,
    inv_volatilitySystemMatrix (m := m + 1) (f := fun _ : Fin (m + 4) ↦ c) (fun _ ↦ hc),
    linfty_opNorm_volatilitySystemMatrix_const (m := m + 1) hc,
    linfty_opNorm_volatilitySystemInvMatrix_const_succ hc]; norm_num

/-- Exact `ℓ_∞` operator norm of `volatilitySystemInvMatrix` at equal frequencies on `Fin 3`. -/
theorem linfty_opNorm_volatilitySystemInvMatrix_const_three {c : ℝ} (hc : 0 < c) :
    ‖volatilitySystemInvMatrix (fun _ : Fin 3 ↦ c)‖ = 3 / 2 := by
  refine le_antisymm ?_ ?_
  · rw [linfty_opNorm_le_iff _ (by norm_num)]; intro i
    rw [row_sum_volatilitySystemInvMatrix (m := 0)]
    fin_cases i <;> simp [div_self hc.ne'] <;> norm_num
  · have hrow := row_sum_le_linfty_opNorm (volatilitySystemInvMatrix (fun _ : Fin 3 ↦ c)) 0
    rw [row_sum_volatilitySystemInvMatrix (m := 0)] at hrow
    simp [div_self hc.ne'] at hrow; linarith

/-- Exact `ℓ_∞` condition number of `volatilitySystemMatrix` at equal frequencies on `Fin 3`. -/
theorem linftyCondNumber_volatilitySystemMatrix_const_three {c : ℝ} (hc : 0 < c) :
    (volatilitySystemMatrix (fun _ : Fin 3 ↦ c)).linftyCondNumber = 3 := by
  rw [Matrix.linftyCondNumber_def,
    inv_volatilitySystemMatrix (m := 0) (f := fun _ : Fin 3 ↦ c) (fun _ ↦ hc),
    linfty_opNorm_volatilitySystemMatrix_const (m := 0) hc,
    linfty_opNorm_volatilitySystemInvMatrix_const_three hc]; norm_num

/-- Boundary witness showing the equal-frequency `Fin 3` system has condition number `3 ≠ 5`. -/
theorem cor4_three_oscillators_not_sharp {c : ℝ} (hc : 0 < c) :
    (volatilitySystemMatrix (fun _ : Fin 3 ↦ c)).linftyCondNumber = 3 ∧
      (1 + (maxFreqRatio (fun _ : Fin 3 ↦ c)) ^ 2) *
        (1 + (3 / 2 : ℝ) * (maxFreqRatio (fun _ : Fin 3 ↦ c)) ^ 2) = 5 ∧
      (volatilitySystemMatrix (fun _ : Fin 3 ↦ c)).linftyCondNumber ≠
        (1 + (maxFreqRatio (fun _ : Fin 3 ↦ c)) ^ 2) *
          (1 + (3 / 2 : ℝ) * (maxFreqRatio (fun _ : Fin 3 ↦ c)) ^ 2) := by
  have hcond := linftyCondNumber_volatilitySystemMatrix_const_three hc
  have hL := maxFreqRatio_const (m := 0) hc
  refine ⟨hcond, by rw [hL]; norm_num, by rw [hcond, hL]; norm_num⟩

/-! ### General Accumulated-Volatility Linear System -/

/-- The `(m + 3) × (m + 3)` accumulated-volatility system matrix, matching
`accumulatedThreeROMatrix` on rows `0, 1, 2` and having `(T 0 / T i) ^ 2` at column `0` and `1`
at column `i` on rows `i ≥ 3`. -/
noncomputable def accumulatedVolatilitySystemMatrix {m : ℕ} (T : Fin (m + 3) → ℝ) :
    Matrix (Fin (m + 3)) (Fin (m + 3)) ℝ :=
  Matrix.of fun i j ↦
    if i.val = 0 then if j.val = 0 then (T 0 / T 1) ^ 2 else if j.val = 1 then 1 else 0
    else if i.val = 1 then if j.val = 0 then (T 0 / T 2) ^ 2 else if j.val = 2 then 1 else 0
    else if i.val = 2 then
      if j.val = 1 then T 1 ^ 3 / (T 2 ^ 2 * T 0) else if j.val = 2 then T 1 / T 0 else 0
    else if j.val = 0 then (T 0 / T i) ^ 2 else if j = i then 1 else 0

/-- Entrywise evaluation of `accumulatedVolatilitySystemMatrix`. -/
@[simp] theorem accumulatedVolatilitySystemMatrix_apply {m : ℕ} (T : Fin (m + 3) → ℝ)
    (i j : Fin (m + 3)) :
    accumulatedVolatilitySystemMatrix T i j =
      if i.val = 0 then if j.val = 0 then (T 0 / T 1) ^ 2 else if j.val = 1 then 1 else 0
      else if i.val = 1 then if j.val = 0 then (T 0 / T 2) ^ 2 else if j.val = 2 then 1 else 0
      else if i.val = 2 then
        if j.val = 1 then T 1 ^ 3 / (T 2 ^ 2 * T 0) else if j.val = 2 then T 1 / T 0 else 0
      else if j.val = 0 then (T 0 / T i) ^ 2 else if j = i then 1 else 0 := by rfl

/-- At `m = 0` (`Fin 3`), `accumulatedVolatilitySystemMatrix` equals `accumulatedThreeROMatrix`. -/
theorem accumulatedVolatilitySystemMatrix_finThree (T : Fin 3 → ℝ) :
    accumulatedVolatilitySystemMatrix (m := 0) T = accumulatedThreeROMatrix (T 0) (T 1) (T 2) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [accumulatedThreeROMatrix]

/-- Accumulated transferred jitter variance measurement vector for `m + 3` oscillators. -/
noncomputable def accumulatedTransferredMeasurementVec {m : ℕ} (T σ : Fin (m + 3) → ℝ) :
    Fin (m + 3) → ℝ := fun i ↦ accumulatedJitterVar (if i.val = 2 then T 1 else T 0)
  (transferredMeasurementVec (fun k ↦ 1 / T k) σ i)

/-- Componentwise evaluation of `accumulatedTransferredMeasurementVec`. -/
@[simp] theorem accumulatedTransferredMeasurementVec_apply {m : ℕ} (T σ : Fin (m + 3) → ℝ)
    (i : Fin (m + 3)) : accumulatedTransferredMeasurementVec T σ i = accumulatedJitterVar
    (if i.val = 2 then T 1 else T 0) (transferredMeasurementVec (fun k ↦ 1 / T k) σ i) := by rfl

/-- Explicit inverse `(m + 3) × (m + 3)` matrix of `accumulatedVolatilitySystemMatrix T`. -/
noncomputable def accumulatedVolatilitySystemInvMatrix {m : ℕ} (T : Fin (m + 3) → ℝ) :
    Matrix (Fin (m + 3)) (Fin (m + 3)) ℝ := volatilitySystemInvMatrix (fun i ↦ 1 / T i) *
  Matrix.diagonal (fun i : Fin (m + 3) ↦ if i.val = 2 then T 0 / T 1 else 1)

/-- Definitional expansion of `accumulatedVolatilitySystemInvMatrix`. -/
theorem accumulatedVolatilitySystemInvMatrix_def {m : ℕ} (T : Fin (m + 3) → ℝ) :
    accumulatedVolatilitySystemInvMatrix T = volatilitySystemInvMatrix (fun i ↦ 1 / T i) *
      Matrix.diagonal (fun i : Fin (m + 3) ↦ if i.val = 2 then T 0 / T 1 else 1) := by rfl

/-- Row-scaling identity relating `accumulatedVolatilitySystemMatrix T` to
`volatilitySystemMatrix (fun i ↦ 1 / T i)` via `diag (1, 1, T 1 / T 0, 1, ...)`. -/
theorem accumulatedVolatilitySystemMatrix_eq_diag_mul_volatilitySystemMatrix {m : ℕ}
    (T : Fin (m + 3) → ℝ) : accumulatedVolatilitySystemMatrix T =
    Matrix.diagonal (fun i : Fin (m + 3) ↦ if i.val = 2 then T 1 / T 0 else 1) *
      volatilitySystemMatrix (fun i ↦ 1 / T i) := by
  ext i j; rw [Matrix.diagonal_mul]
  simp only [accumulatedVolatilitySystemMatrix_apply, volatilitySystemMatrix, Matrix.of_apply]
  rcases eq_or_ne i.val 0 with hi0 | hi0
  · simp only [hi0, ↓reduceIte, (by decide : (0 : ℕ) ≠ 2), one_mul]
    split_ifs <;> simp [div_eq_mul_inv, mul_comm]
  rcases eq_or_ne i.val 1 with hi1 | hi1
  · simp only [hi1, ↓reduceIte, one_ne_zero, (by decide : (1 : ℕ) ≠ 2), one_mul]
    split_ifs <;> simp [div_eq_mul_inv, mul_comm]
  rcases eq_or_ne i.val 2 with hi2 | hi2
  · simp only [hi2, ↓reduceIte, OfNat.ofNat_ne_zero, (by decide : (2 : ℕ) ≠ 1)]
    split_ifs <;> simp [div_eq_mul_inv]; ring
  · simp only [hi0, hi1, hi2, ↓reduceIte, one_mul]; split_ifs <;> simp [div_eq_mul_inv, mul_comm]

/-- Action of `accumulatedVolatilitySystemMatrix T` on the accumulated-variance vector
`fun i ↦ accumulatedJitterVar (T 0) (σ i ^ 2)`. -/
theorem accumulatedVolatilitySystemMatrix_mulVec_sq {m : ℕ} {T : Fin (m + 3) → ℝ}
    (hT : ∀ i : Fin (m + 3), T i ≠ 0) (σ : Fin (m + 3) → ℝ) :
    accumulatedVolatilitySystemMatrix T *ᵥ (fun i ↦ accumulatedJitterVar (T 0) (σ i ^ 2)) =
      accumulatedTransferredMeasurementVec T σ := by
  rw [accumulatedVolatilitySystemMatrix_eq_diag_mul_volatilitySystemMatrix, ← Matrix.mulVec_mulVec,
    show (fun i ↦ accumulatedJitterVar (T 0) (σ i ^ 2)) = T 0 • fun i ↦ σ i ^ 2 from rfl,
    Matrix.mulVec_smul, volatilitySystemMatrix_mulVec_sq]
  ext i; simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul,
    accumulatedTransferredMeasurementVec_apply, accumulatedJitterVar_def]
  by_cases hi2 : i.val = 2
  · simp [hi2, ← mul_assoc, div_mul_cancel₀ _ (hT 0)]
  · simp [hi2]

private lemma diag_rowScale_mul_eq_one {m : ℕ} {T : Fin (m + 3) → ℝ} {a b : Fin (m + 3)}
    (ha : T a ≠ 0) (hb : T b ≠ 0) :
    Matrix.diagonal (fun i : Fin (m + 3) ↦ if i.val = 2 then T a / T b else 1) *
      Matrix.diagonal (fun i : Fin (m + 3) ↦ if i.val = 2 then T b / T a else 1) = 1 := by
  rw [Matrix.diagonal_mul_diagonal]; convert Matrix.diagonal_one with i
  split_ifs <;> [field_simp; exact mul_one 1]

/-- Right inverse identity for `accumulatedVolatilitySystemMatrix`. -/
theorem accumulatedVolatilitySystemMatrix_mul_inv {m : ℕ} {T : Fin (m + 3) → ℝ}
    (hT : ∀ i : Fin (m + 3), 0 < T i) :
    accumulatedVolatilitySystemMatrix T * accumulatedVolatilitySystemInvMatrix T = 1 := by
  rw [accumulatedVolatilitySystemMatrix_eq_diag_mul_volatilitySystemMatrix,
    accumulatedVolatilitySystemInvMatrix_def, Matrix.mul_assoc, ← Matrix.mul_assoc
    (volatilitySystemMatrix _), volatilitySystemMatrix_mul_inv (fun i ↦ one_div_pos.mpr (hT i)),
    Matrix.one_mul, diag_rowScale_mul_eq_one (hT 1).ne' (hT 0).ne']

/-- Left inverse identity for `accumulatedVolatilitySystemMatrix`. -/
theorem accumulatedVolatilitySystemInvMatrix_mul_self {m : ℕ} {T : Fin (m + 3) → ℝ}
    (hT : ∀ i : Fin (m + 3), 0 < T i) :
    accumulatedVolatilitySystemInvMatrix T * accumulatedVolatilitySystemMatrix T = 1 := by
  rw [accumulatedVolatilitySystemMatrix_eq_diag_mul_volatilitySystemMatrix,
    accumulatedVolatilitySystemInvMatrix_def, Matrix.mul_assoc, ← Matrix.mul_assoc
    (Matrix.diagonal _), diag_rowScale_mul_eq_one (hT 0).ne' (hT 1).ne', Matrix.one_mul,
    volatilitySystemInvMatrix_mul_self (fun i ↦ one_div_pos.mpr (hT i))]

/-- For positive periods `hT : ∀ i, 0 < T i`, `accumulatedVolatilitySystemMatrix T` is a unit. -/
theorem isUnit_accumulatedVolatilitySystemMatrix {m : ℕ} {T : Fin (m + 3) → ℝ}
    (hT : ∀ i : Fin (m + 3), 0 < T i) : IsUnit (accumulatedVolatilitySystemMatrix T) :=
  ⟨⟨accumulatedVolatilitySystemMatrix T, accumulatedVolatilitySystemInvMatrix T,
    accumulatedVolatilitySystemMatrix_mul_inv hT,
    accumulatedVolatilitySystemInvMatrix_mul_self hT⟩, rfl⟩

/-- Explicit matrix inverse of `accumulatedVolatilitySystemMatrix T` for positive periods. -/
theorem inv_accumulatedVolatilitySystemMatrix {m : ℕ} {T : Fin (m + 3) → ℝ}
    (hT : ∀ i : Fin (m + 3), 0 < T i) :
    (accumulatedVolatilitySystemMatrix T)⁻¹ = accumulatedVolatilitySystemInvMatrix T :=
  Matrix.inv_eq_right_inv (accumulatedVolatilitySystemMatrix_mul_inv hT)

/-- Unique recovery for the general `(m + 3)`-oscillator accumulated-volatility linear system. -/
theorem accumulatedVolatilitySystemMatrix_mulVec_eq_iff {m : ℕ} {T : Fin (m + 3) → ℝ}
    (hT : ∀ i : Fin (m + 3), 0 < T i) (x y : Fin (m + 3) → ℝ) :
    accumulatedVolatilitySystemMatrix T *ᵥ x = y ↔
      x = accumulatedVolatilitySystemInvMatrix T *ᵥ y :=
  ⟨fun h ↦ by rw [← h, Matrix.mulVec_mulVec, accumulatedVolatilitySystemInvMatrix_mul_self hT,
    Matrix.one_mulVec], fun h ↦ by rw [h, Matrix.mulVec_mulVec,
    accumulatedVolatilitySystemMatrix_mul_inv hT, Matrix.one_mulVec]⟩

/-- Symmetry of `maxFreqRatio` under period-frequency inversion `T ↦ (fun i ↦ 1 / T i)`. -/
theorem maxFreqRatio_one_div {m : ℕ} (T : Fin (m + 3) → ℝ) :
    maxFreqRatio (fun i ↦ 1 / T i) = maxFreqRatio T :=
  le_antisymm (maxFreqRatio_le_of_div_le fun i j ↦ by
    simpa [div_eq_mul_inv, mul_comm] using div_le_maxFreqRatio T j i) (maxFreqRatio_le_of_div_le
    fun i j ↦ by simpa [div_eq_mul_inv, mul_comm] using div_le_maxFreqRatio (fun k ↦ 1 / T k) j i)

private lemma linfty_opNorm_diag_rowScale_le {m : ℕ} {T : Fin (m + 3) → ℝ}
    (hT : ∀ i : Fin (m + 3), 0 < T i) (a b : Fin (m + 3)) : ‖Matrix.diagonal
    (fun i : Fin (m + 3) ↦ if i.val = 2 then T a / T b else 1)‖ ≤ maxFreqRatio T := by
  rw [Matrix.linfty_opNorm_diagonal, pi_norm_le_iff_of_nonneg (zero_le_one.trans
    (one_le_maxFreqRatio hT))]; intro i; split_ifs
  · rw [Real.norm_of_nonneg (div_nonneg (hT a).le (hT b).le)]; exact div_le_maxFreqRatio T a b
  · rw [norm_one]; exact one_le_maxFreqRatio hT

/-- Upper bound on the `ℓ_∞` condition number of `accumulatedVolatilitySystemMatrix T`. -/
theorem linftyCondNumber_accumulatedVolatilitySystemMatrix_le {m : ℕ} {T : Fin (m + 3) → ℝ}
    (hT : ∀ i : Fin (m + 3), 0 < T i) :
    (accumulatedVolatilitySystemMatrix T).linftyCondNumber ≤ (maxFreqRatio T) ^ 2 *
      ((1 + (maxFreqRatio T) ^ 2) * (1 + (3 / 2 : ℝ) * (maxFreqRatio T) ^ 2)) := by
  have hM := linfty_opNorm_volatilitySystemMatrix_le (fun i ↦ one_div_pos.mpr (hT i))
  have hMinv := linfty_opNorm_volatilitySystemInvMatrix_le (fun i ↦ one_div_pos.mpr (hT i))
  have hL : 0 ≤ maxFreqRatio T := zero_le_one.trans (one_le_maxFreqRatio hT)
  rw [maxFreqRatio_one_div] at hM hMinv
  rw [Matrix.linftyCondNumber_def, inv_accumulatedVolatilitySystemMatrix hT,
    accumulatedVolatilitySystemMatrix_eq_diag_mul_volatilitySystemMatrix,
    accumulatedVolatilitySystemInvMatrix_def]
  exact (mul_le_mul ((Matrix.linfty_opNorm_mul _ _).trans (mul_le_mul
    (linfty_opNorm_diag_rowScale_le hT 1 0) hM (norm_nonneg _) hL)) ((Matrix.linfty_opNorm_mul _
    _).trans (mul_le_mul hMinv (linfty_opNorm_diag_rowScale_le hT 0 1) (norm_nonneg _)
    (by positivity))) (norm_nonneg _) (mul_nonneg hL (by positivity))).trans_eq (by ring)

/-- Worst-case `ℓ_∞` relative error bound for `accumulatedVolatilitySystemMatrix T`. -/
theorem relError_accumulatedVolatilitySystemMatrix_le {m : ℕ} {T : Fin (m + 3) → ℝ}
    (hT : ∀ i : Fin (m + 3), 0 < T i) {x x_hat y y_hat : Fin (m + 3) → ℝ}
    (hy : accumulatedVolatilitySystemMatrix T *ᵥ x = y) (hy_hat :
    accumulatedVolatilitySystemMatrix T *ᵥ x_hat = y_hat) (hx : x ≠ 0) : ‖x_hat - x‖ / ‖x‖ ≤
    (maxFreqRatio T) ^ 2 * ((1 + (maxFreqRatio T) ^ 2) * (1 + (3 / 2 : ℝ) *
      (maxFreqRatio T) ^ 2)) * (‖y_hat - y‖ / ‖y‖) :=
  (relError_le_linftyCondNumber_mul (isUnit_accumulatedVolatilitySystemMatrix hT) hy hy_hat
    hx).trans (mul_le_mul_of_nonneg_right (linftyCondNumber_accumulatedVolatilitySystemMatrix_le hT)
      (div_nonneg (norm_nonneg _) (norm_nonneg _)))

/-! ### Non-Vacuity Witnesses -/

/-- Concrete non-vacuity witness for equal frequencies on `Fin 4` and distinct positive periods on
`Fin 3`. -/
theorem exists_volatilitySystem_and_accumulatedThreeRO_witness :
    ∃ (f : Fin 4 → ℝ) (T₀ T₁ T₂ : ℝ), f = (fun _ ↦ 1) ∧ (∀ i, 0 < f i) ∧
      IsUnit (volatilitySystemMatrix f) ∧ (volatilitySystemMatrix f).linftyCondNumber = 5 ∧
      (∀ y : Fin 4 → ℝ, volatilitySystemMatrix f *ᵥ ![1, 2, 3, 4] = y ↔ ![1, 2, 3, 4] =
        volatilitySystemInvMatrix f *ᵥ y) ∧ T₀ = 1 ∧ T₁ = 724 / 1000 ∧ T₂ = 652 / 1000 ∧
      0 < T₀ ∧ 0 < T₁ ∧ 0 < T₂ ∧ IsUnit (accumulatedThreeROMatrix T₀ T₁ T₂) ∧
      (accumulatedThreeROMatrix T₀ T₁ T₂).det ≠ 0 :=
  ⟨fun _ ↦ 1, 1, 724 / 1000, 652 / 1000, rfl, fun _ ↦ one_pos,
    isUnit_volatilitySystemMatrix (m := 1) fun _ ↦ one_pos,
    linftyCondNumber_volatilitySystemMatrix_const_succ (m := 0) one_pos, fun y ↦
      volatilitySystemMatrix_mulVec_eq_iff (m := 1) (fun _ ↦ one_pos) ![1, 2, 3, 4] y, rfl, rfl,
    rfl, one_pos, by norm_num, by norm_num, isUnit_accumulatedThreeROMatrix one_pos (by norm_num)
    (by norm_num), det_accumulatedThreeROMatrix_ne_zero one_pos (by norm_num) (by norm_num)⟩

/-- Concrete non-vacuity witness for `accumulatedVolatilitySystemMatrix` on `Fin 4` and the
`Fin 3` equal-frequency boundary witness `cor4_three_oscillators_not_sharp`. -/
theorem exists_accumulatedVolatilitySystem_and_cor4_witness :
    ∃ (T : Fin 4 → ℝ), (∀ i, 0 < T i) ∧
      IsUnit (accumulatedVolatilitySystemMatrix T) ∧
      (∀ x y : Fin 4 → ℝ, accumulatedVolatilitySystemMatrix T *ᵥ x = y ↔
        x = accumulatedVolatilitySystemInvMatrix T *ᵥ y) ∧
      (volatilitySystemMatrix (fun _ : Fin 3 ↦ (1 : ℝ))).linftyCondNumber = 3 :=
  ⟨fun _ ↦ 1, fun _ ↦ one_pos,
    isUnit_accumulatedVolatilitySystemMatrix (m := 1) fun _ ↦ one_pos,
    fun x y ↦ accumulatedVolatilitySystemMatrix_mulVec_eq_iff (m := 1) (fun _ ↦ one_pos) x y,
    (cor4_three_oscillators_not_sharp (c := 1) one_pos).1⟩

end Papers.arxiv_2410_08259
