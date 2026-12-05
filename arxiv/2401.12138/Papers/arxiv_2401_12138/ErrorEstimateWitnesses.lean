/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuwei Geng, Jasdeep Singh, Lili Ju, Boris
   Kramer, Zhu Wang, "Gradient Preserving Operator Inference: Data-Driven Reduced-Order Models
   for Equations with Gradient Structure", arXiv:2401.12138, https://arxiv.org/abs/2401.12138,
   DOI: https://doi.org/10.1016/j.cma.2024.117033. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_12138.ErrorEstimate

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Section 4 Counterexample and Intended-Domain Error Estimate Witnesses

Concrete `Fin 2` counterexample and non-vacuity witnesses for Section 4 (`\label{sec:err}`,
lines 775–926) of Yuwei Geng, Jasdeep Singh, Lili Ju, Boris Kramer, and Zhu Wang, *Gradient
Preserving Operator Inference: Data-Driven Reduced-Order Models for Equations with Gradient
Structure* (`arXiv:2401.12138`, `manuscript_R1.tex`).

## Main declarations

- **Erratum counterexample & witnesses**:
  `Papers.«arxiv-2401.12138».thm1_literal_coeff_counterexample_fin_two`,
  `Papers.«arxiv-2401.12138».gp_opinf_dissipative_error_witness_fin_two`,
  `Papers.«arxiv-2401.12138».errorConstC1_neg_witness_fin_two`.

## Source correspondence

- `manuscript_R1.tex`, Section `\label{sec:err}` (lines 775–926),
  strictly before `\end{document}`:
  - Theorem `\label{thm:1}` (`\eqref{eq:error_bound}`, L788):
    `Papers.«arxiv-2401.12138».thm1_literal_coeff_counterexample_fin_two`.
  - Standard and projected-snapshot error bounds (`\eqref{eq:error_bound}`, `\eqref{eq:F2}`):
    `Papers.«arxiv-2401.12138».gp_opinf_dissipative_error_witness_fin_two`,
    `Papers.«arxiv-2401.12138».errorConstC1_neg_witness_fin_two`.

## Formalization notes

- **Leading coefficient in Theorem `\label{thm:1}` (`manuscript_R1.tex`, L788)**:
  `Papers.«arxiv-2401.12138».thm1_literal_coeff_counterexample_fin_two` constructs a concrete
  `Fin 2 → Fin 1` trajectory at `T = 1/4` with `T * α(T) = 1/8 < 1` where the pooled constant
  `\max\{1 + C_2^2, 2\} T \alpha(T) = 1/4` applied to total error `1/4` gives `1/16 < 1/4`,
  violating `\eqref{eq:error_bound}`, while `Papers.«arxiv-2401.12138».errorBoundCoeff` gives
  `1/4 ≤ 1/4`.
-/

public section

open Matrix MeasureTheory
open scoped Matrix

namespace Papers.arxiv_2401_12138

/-! ### Counterexample and Intended-Domain Witnesses -/

section Witnesses

private lemma hasDerivAt_exp_mul (c t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ Real.exp (c * τ)) (c * Real.exp (c * t)) t := by
  rw [show c * Real.exp (c * t) = Real.exp (c * t) * c by ring]
  exact (Real.hasDerivAt_exp (c * t)).comp t
    (by simpa only [mul_one] using (hasDerivAt_id' t).const_mul c)

private lemma isQLipschitz_id_fin_two :
    Matrix.IsQLipschitz (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun y : Fin 2 → ℝ ↦ y) :=
  Matrix.IsQLipschitzWith.isQLipschitz
    ((Matrix.isQLipschitzWith_iff).mpr ⟨zero_le_one, fun _ _ ↦ by rw [one_mul]⟩)

private lemma qLipschitzConst_id_fin_two :
    Matrix.qLipschitzConst (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun y : Fin 2 → ℝ ↦ y) = 1 := by
  have h : (1 : Matrix (Fin 2) (Fin 2) ℝ).mulVec = fun y ↦ y := funext one_mulVec
  rw [← h, Matrix.qLipschitzConst_mulVec_eq (Matrix.PosDef.one (n := Fin 2) (R := ℝ)) 1,
    Matrix.qOpNorm_one (Matrix.PosDef.one (n := Fin 2) (R := ℝ))]

/-- Concrete `Fin 2` counterexample showing that the pooled leading constant
`max (1 + C₂²) 2 * T * α(T)` can fall strictly below the integrated error when `T * α(T) < 1`:
at `T = 1/4`, the pooled bound evaluates to `1/16 < 1/4`, whereas `errorBoundCoeff` gives
`1/4 ≤ 1/4`. -/
theorem thm1_literal_coeff_counterexample_fin_two :
    let D : Matrix (Fin 2) (Fin 2) ℝ := 0
    let gradH : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun y ↦ y
    let Phi : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
    let Dr : Matrix (Fin 1) (Fin 1) ℝ := 0
    let y : ℝ → Fin 2 → ℝ := fun _ ↦ ![1, 0]
    let yr : ℝ → Fin 1 → ℝ := fun _ ↦ 0
    let Dt_y : ℝ → Fin 2 → ℝ := fun _ ↦ 0
    let T : ℝ := 1 / 4
    Matrix.IsQOrthonormal (1 : Matrix (Fin 2) (Fin 2) ℝ) Phi ∧
      Matrix.IsQLipschitz (1 : Matrix (Fin 2) (Fin 2) ℝ) gradH ∧
      IsGradientFOMTrajectoryOn D gradH y (Set.Icc 0 T) ∧
      IsGradientFOMTrajectoryOn Dr (reducedGradH gradH Phi) yr (Set.Icc 0 T) ∧
      yr 0 = Phiᵀ *ᵥ y 0 ∧ ContinuousOn Dt_y (Set.Icc 0 T) ∧
      max (1 + errorConstC2 Phi Dr gradH ^ 2) 2 * T *
          errorBoundAlpha (errorConstC1 Phi Dr gradH) T *
        ((∫ t in (0 : ℝ)..T,
            Matrix.qNormSq (1 : Matrix (Fin 2) (Fin 2) ℝ) (projErrorRho Phi (y t))) +
          (∫ t in (0 : ℝ)..T, Matrix.qNormSq (1 : Matrix (Fin 2) (Fin 2) ℝ)
            (dataErrorZeta (fomRhs D gradH (y t)) (Dt_y t))) +
          ∫ t in (0 : ℝ)..T, Matrix.qNormSq (1 : Matrix (Fin 1) (Fin 1) ℝ)
            (optErrorEta Phi Dr gradH (Dt_y t) (y t))) <
        ∫ t in (0 : ℝ)..T, Matrix.qNormSq (1 : Matrix (Fin 2) (Fin 2) ℝ)
          (romApproxError Phi (y t) (yr t)) ∧
      ∫ t in (0 : ℝ)..T, Matrix.qNormSq (1 : Matrix (Fin 2) (Fin 2) ℝ)
          (romApproxError Phi (y t) (yr t)) ≤
        errorBoundCoeff (errorConstC1 Phi Dr gradH) (errorConstC2 Phi Dr gradH) T *
          ((∫ t in (0 : ℝ)..T,
              Matrix.qNormSq (1 : Matrix (Fin 2) (Fin 2) ℝ) (projErrorRho Phi (y t))) +
            (∫ t in (0 : ℝ)..T, Matrix.qNormSq (1 : Matrix (Fin 2) (Fin 2) ℝ)
              (dataErrorZeta (fomRhs D gradH (y t)) (Dt_y t))) +
            ∫ t in (0 : ℝ)..T, Matrix.qNormSq (1 : Matrix (Fin 1) (Fin 1) ℝ)
              (optErrorEta Phi Dr gradH (Dt_y t) (y t))) := by
  dsimp only
  let D : Matrix (Fin 2) (Fin 2) ℝ := 0
  let gradH : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun y ↦ y
  let Phi : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
  let Dr : Matrix (Fin 1) (Fin 1) ℝ := 0
  let y : ℝ → Fin 2 → ℝ := fun _ ↦ ![1, 0]
  let yr : ℝ → Fin 1 → ℝ := fun _ ↦ 0
  let Dt_y : ℝ → Fin 2 → ℝ := fun _ ↦ 0
  let T : ℝ := 1 / 4
  have hPhi : Matrix.IsQOrthonormal (1 : Matrix (Fin 2) (Fin 2) ℝ) Phi := by
    rw [Matrix.isQOrthonormal_def, Matrix.mul_one]
    ext i j; fin_cases i; fin_cases j; simp [Phi, Matrix.mul_apply]
  have htrajY : IsGradientFOMTrajectoryOn D gradH y (Set.Icc 0 T) :=
    (isGradientFOMTrajectoryOn_iff).mpr fun t _ ↦ by
      simpa only [D, zero_mulVec] using hasDerivAt_const t (![1, 0] : Fin 2 → ℝ)
  have htrajYr : IsGradientFOMTrajectoryOn Dr (reducedGradH gradH Phi) yr (Set.Icc 0 T) :=
    (isGradientFOMTrajectoryOn_iff).mpr fun t _ ↦ by
      simpa only [Dr, zero_mulVec] using hasDerivAt_const t (0 : Fin 1 → ℝ)
  have hy0 : yr 0 = Phiᵀ *ᵥ y 0 := by
    ext i; fin_cases i; simp [yr, Phi, y, mulVec, dotProduct]
  have hzeroM : Phi * Dr * Phiᵀ = 0 := by simp [Dr]
  have hC1 : errorConstC1 Phi Dr gradH = 0 := by
    rw [errorConstC1_def, hzeroM]
    have hz : (fun x : Fin 2 → ℝ ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ gradH x) = fun _ ↦ 0 := by
      ext x i; simp
    rw [hz, Matrix.qLogLipschitzConst_def]
    exact le_antisymm
      (csSup_le ⟨0, ![1, 0], 0, fun h ↦ by simpa using congrFun h 0, by simp⟩
        fun _ ⟨_, _, _, hc⟩ ↦ by simp [hc])
      (le_csSup ⟨0, fun _ ⟨_, _, _, hc⟩ ↦ by simp [hc]⟩
        ⟨![1, 0], 0, fun h ↦ by simpa using congrFun h 0, by simp⟩)
  have hC2 : errorConstC2 Phi Dr gradH = 0 := by
    rw [errorConstC2_def, hzeroM, Matrix.qOpNorm_zero, zero_mul]
  have hα : errorBoundAlpha (errorConstC1 Phi Dr gradH) T = 1 / 2 := by
    rw [hC1, errorBoundAlpha_zero_left]; norm_num [T]
  have hρ_pt : ∀ t, Matrix.qNormSq (1 : Matrix (Fin 2) (Fin 2) ℝ) (projErrorRho Phi (y t)) = 1 :=
    fun t ↦ by
      have hρt : projErrorRho Phi (y t) = ![1, 0] := by
        rw [projErrorRho_def]
        ext i; fin_cases i <;> simp [Phi, y, mulVec, dotProduct, Matrix.mul_apply]
      rw [hρt, Matrix.qNormSq_one]; simp [dotProduct, Fin.sum_univ_two]
  have he_pt : ∀ t, Matrix.qNormSq (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (romApproxError Phi (y t) (yr t)) = 1 := fun t ↦ by
    rw [romApproxError_def, show yr t = 0 from rfl, mulVec_zero, sub_zero, Matrix.qNormSq_one]
    simp [y, dotProduct, Fin.sum_univ_two]
  have hIρ : ∫ t in (0 : ℝ)..T,
      Matrix.qNormSq (1 : Matrix (Fin 2) (Fin 2) ℝ) (projErrorRho Phi (y t)) = 1 / 4 := by
    simp only [hρ_pt, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one, T]
  have hIe : ∫ t in (0 : ℝ)..T,
      Matrix.qNormSq (1 : Matrix (Fin 2) (Fin 2) ℝ) (romApproxError Phi (y t) (yr t)) = 1 / 4 := by
    simp only [he_pt, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one, T]
  have hIζ : ∫ t in (0 : ℝ)..T, Matrix.qNormSq (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (dataErrorZeta (fomRhs D gradH (y t)) (Dt_y t)) = 0 := by
    simp [fomRhs_def, D, Dt_y, dataErrorZeta_def]
  have hIη : ∫ t in (0 : ℝ)..T,
      Matrix.qNormSq (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (optErrorEta Phi Dr gradH (Dt_y t) (y t)) = 0 := by
    simp [optErrorEta_def, Dr, Dt_y]
  refine ⟨hPhi, isQLipschitz_id_fin_two, htrajY, htrajYr, hy0, continuousOn_const, ?_,
    fom_integral_qNormSq_one_romApproxError_le hPhi isQLipschitz_id_fin_two (by norm_num [T])
      htrajY htrajYr hy0 continuousOn_const⟩
  rw [hC2, hα, hIρ, hIe, hIζ, hIη]; norm_num [T]

/-- Non-degenerate intended-domain witness on `Fin 2 → Fin 1` for a dissipative FOM
`D = diag(-1, -2)`, non-coordinate orthonormal subspace `Phi = [3/5, 4/5]ᵀ`, inferred operator
`Dr = -1 ≠ 0` (distinct from `-41/25`), and nonzero `ρ, ζ, η, η_proj`, verifying both the
standard and projected-snapshot a priori error estimates. -/
theorem gp_opinf_dissipative_error_witness_fin_two :
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-1, -2]
    let gradH : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun y ↦ y
    let Phi : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then (3 / 5 : ℝ) else 4 / 5
    let Dr : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ -1
    let y : ℝ → Fin 2 → ℝ := fun t ↦ ![Real.exp (-t), Real.exp (-2 * t)]
    let yr : ℝ → Fin 1 → ℝ := fun t ↦ ![(7 / 5 : ℝ) * Real.exp (-t)]
    let Dt_y : ℝ → Fin 2 → ℝ := fun t ↦ ![-Real.exp (-t) + 1 / 10, -2 * Real.exp (-2 * t)]
    let T : ℝ := 1
    Dr ≠ 0 ∧ Dr ≠ reducedOperator Phi D ∧ IsNegDef D ∧ IsNegDef Dr ∧
      Matrix.IsQOrthonormal (1 : Matrix (Fin 2) (Fin 2) ℝ) Phi ∧
      Matrix.IsQLipschitz (1 : Matrix (Fin 2) (Fin 2) ℝ) gradH ∧
      errorConstC2 Phi Dr gradH = 1 ∧
      projErrorRho Phi (y 0) ≠ 0 ∧ dataErrorZeta (fomRhs D gradH (y 0)) (Dt_y 0) ≠ 0 ∧
      optErrorEta Phi Dr gradH (Dt_y 0) (y 0) ≠ 0 ∧
      optErrorEtaProj Phi Dr gradH (Dt_y 0) (y 0) ≠ 0 ∧
      ∫ t in (0 : ℝ)..T, Matrix.qNormSq (1 : Matrix (Fin 2) (Fin 2) ℝ)
          (romApproxError Phi (y t) (yr t)) ≤
        errorBoundCoeff (errorConstC1 Phi Dr gradH) (errorConstC2 Phi Dr gradH) T *
          ((∫ t in (0 : ℝ)..T,
              Matrix.qNormSq (1 : Matrix (Fin 2) (Fin 2) ℝ) (projErrorRho Phi (y t))) +
            (∫ t in (0 : ℝ)..T, Matrix.qNormSq (1 : Matrix (Fin 2) (Fin 2) ℝ)
              (dataErrorZeta (fomRhs D gradH (y t)) (Dt_y t))) +
            ∫ t in (0 : ℝ)..T, Matrix.qNormSq (1 : Matrix (Fin 1) (Fin 1) ℝ)
              (optErrorEta Phi Dr gradH (Dt_y t) (y t))) ∧
      ∫ t in (0 : ℝ)..T, Matrix.qNormSq (1 : Matrix (Fin 2) (Fin 2) ℝ)
          (romApproxError Phi (y t) (yr t)) ≤
        max 1 (T * errorBoundAlpha (errorConstC1 Phi Dr gradH) T) *
          ((∫ t in (0 : ℝ)..T,
              Matrix.qNormSq (1 : Matrix (Fin 2) (Fin 2) ℝ) (projErrorRho Phi (y t))) +
            (∫ t in (0 : ℝ)..T, Matrix.qNormSq (1 : Matrix (Fin 2) (Fin 2) ℝ)
              (dataErrorZeta (fomRhs D gradH (y t)) (Dt_y t))) +
            ∫ t in (0 : ℝ)..T, Matrix.qNormSq (1 : Matrix (Fin 1) (Fin 1) ℝ)
              (optErrorEtaProj Phi Dr gradH (Dt_y t) (y t))) := by
  dsimp only
  let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-1, -2]
  let gradH : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun y ↦ y
  let Phi : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then (3 / 5 : ℝ) else 4 / 5
  let Dr : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ -1
  let y : ℝ → Fin 2 → ℝ := fun t ↦ ![Real.exp (-t), Real.exp (-2 * t)]
  let yr : ℝ → Fin 1 → ℝ := fun t ↦ ![(7 / 5 : ℝ) * Real.exp (-t)]
  let Dt_y : ℝ → Fin 2 → ℝ := fun t ↦ ![-Real.exp (-t) + 1 / 10, -2 * Real.exp (-2 * t)]
  let T : ℝ := 1
  have hDr_ne0 : Dr ≠ 0 := fun h ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) h; norm_num [Dr] at h00
  have hDr_ne_spg : Dr ≠ reducedOperator Phi D := fun h ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) h
    simp [Dr, reducedOperator_def, Phi, D, Matrix.mul_apply, Fin.sum_univ_two] at h00
    norm_num at h00
  have hD_neg : IsNegDef D := (isNegDef_iff).mpr fun v hv ↦ by
    have hvne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h0; push Not at h0
      exact hv (by ext i; fin_cases i <;> [exact h0.1; exact h0.2])
    have hq : v ⬝ᵥ D *ᵥ v = -(v 0 ^ 2 + 2 * v 1 ^ 2) := by
      simp [D, dotProduct, mulVec_diagonal, Fin.sum_univ_two]; ring
    rw [hq]; rcases hvne with h0 | h1
    · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (v 1)]
    · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (v 0)]
  have hDr_neg : IsNegDef Dr := (isNegDef_iff).mpr fun v hv ↦ by
    have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (by ext i; fin_cases i; exact h0)
    have hq : v ⬝ᵥ Dr *ᵥ v = -(v 0 ^ 2) := by simp [Dr, dotProduct, mulVec]; ring
    rw [hq]; nlinarith [sq_pos_of_ne_zero hv0]
  have hPhi : Matrix.IsQOrthonormal (1 : Matrix (Fin 2) (Fin 2) ℝ) Phi := by
    rw [Matrix.isQOrthonormal_def, Matrix.mul_one]
    ext i j; fin_cases i; fin_cases j; simp [Phi, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hPeq : Phi * Dr * Phiᵀ = -Matrix.qOrthProj (1 : Matrix (Fin 2) (Fin 2) ℝ) Phi := by
    rw [Matrix.qOrthProj_def, Matrix.mul_one]
    have hDr_eq : Dr = (-1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j; fin_cases i; fin_cases j; simp [Dr]
    rw [hDr_eq, Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul]
  have hOp : Matrix.qOpNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) (Phi * Dr * Phiᵀ) = 1 := by
    rw [hPeq, Matrix.qOpNorm_def, Matrix.qOpNormFromTo_def]
    have heq : ∀ x : Fin 2 → ℝ,
        Matrix.qNorm (1 : Matrix (Fin 2) (Fin 2) ℝ)
          ((-Matrix.qOrthProj (1 : Matrix (Fin 2) (Fin 2) ℝ) Phi) *ᵥ x) =
        Matrix.qNorm (1 : Matrix (Fin 2) (Fin 2) ℝ)
          (Matrix.qOrthProj (1 : Matrix (Fin 2) (Fin 2) ℝ) Phi *ᵥ x) := fun x ↦ by
      rw [Matrix.neg_mulVec, Matrix.qNorm_neg]
    simp_rw [heq, ← Matrix.qOpNormFromTo_def, ← Matrix.qOpNorm_def]
    exact hPhi.qOpNorm_qOrthProj_eq_one Matrix.PosDef.one
  have hC2 : errorConstC2 Phi Dr gradH = 1 := by
    rw [errorConstC2_def, hOp, qLipschitzConst_id_fin_two, mul_one]
  have htrajY : IsGradientFOMTrajectoryOn D gradH y (Set.Icc 0 T) :=
    (isGradientFOMTrajectoryOn_iff).mpr fun t _ ↦ by
      rw [hasDerivAt_pi, Fin.forall_fin_two]
      have hy0f : (fun τ ↦ y τ 0) = fun τ ↦ Real.exp (-1 * τ) := by ext τ; simp [y]
      have hy1f : (fun τ ↦ y τ 1) = fun τ ↦ Real.exp (-2 * τ) := by ext τ; simp [y]
      have h0 : (D *ᵥ gradH (y t)) 0 = -1 * Real.exp (-1 * t) := by
        simp [D, gradH, y, mulVec_diagonal]
      have h1 : (D *ᵥ gradH (y t)) 1 = -2 * Real.exp (-2 * t) := by
        simp [D, gradH, y, mulVec_diagonal]
      exact ⟨by rw [hy0f, h0]; exact hasDerivAt_exp_mul (-1) t,
        by rw [hy1f, h1]; exact hasDerivAt_exp_mul (-2) t⟩
  have htrajYr : IsGradientFOMTrajectoryOn Dr (reducedGradH gradH Phi) yr (Set.Icc 0 T) :=
    (isGradientFOMTrajectoryOn_iff).mpr fun t _ ↦ by
      rw [hasDerivAt_pi, Fin.forall_fin_one]
      have hPhi_id : Phiᵀ * Phi = 1 := by
        simpa only [Matrix.mul_one] using
          (Matrix.isQOrthonormal_def (1 : Matrix (Fin 2) (Fin 2) ℝ) Phi).mp hPhi
      have hgradr : reducedGradH gradH Phi (yr t) = yr t := by
        rw [reducedGradH_def]
        change Phiᵀ *ᵥ (Phi *ᵥ yr t) = yr t; rw [mulVec_mulVec, hPhi_id, one_mulVec]
      have hyrf : (fun τ ↦ yr τ 0) = fun τ ↦ (7 / 5 : ℝ) * Real.exp (-1 * τ) := by ext τ; simp [yr]
      have h0 : (Dr *ᵥ reducedGradH gradH Phi (yr t)) 0 =
          (7 / 5 : ℝ) * (-1 * Real.exp (-1 * t)) := by
        rw [hgradr]; simp [Dr, yr, mulVec, dotProduct]
      rw [hyrf, h0]; exact (hasDerivAt_exp_mul (-1) t).const_mul (7 / 5 : ℝ)
  have hy0 : yr 0 = Phiᵀ *ᵥ y 0 := by
    ext i; fin_cases i; simp [yr, Phi, y, mulVec, dotProduct, Fin.sum_univ_two]; norm_num
  have hDt : ContinuousOn Dt_y (Set.Icc 0 T) := by
    refine continuousOn_pi.mpr fun i ↦ ?_; fin_cases i
    · exact (((Real.continuous_exp.comp continuous_neg).neg).add continuous_const).continuousOn
    · exact (continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
  have hρ_ne : projErrorRho Phi (y 0) ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0; rw [projErrorRho_apply] at h0
    simp [Phi, y, mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two] at h0; norm_num at h0
  have hζ_ne : dataErrorZeta (fomRhs D gradH (y 0)) (Dt_y 0) ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0; rw [dataErrorZeta_apply, fomRhs_apply] at h0
    simp [D, gradH, y, Dt_y, mulVec_diagonal] at h0
  have hη_ne : optErrorEta Phi Dr gradH (Dt_y 0) (y 0) ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0; rw [optErrorEta_apply] at h0
    simp [Phi, Dr, Dt_y, gradH, y, mulVec, dotProduct, Fin.sum_univ_two] at h0; norm_num at h0
  have hηp_ne : optErrorEtaProj Phi Dr gradH (Dt_y 0) (y 0) ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0; rw [optErrorEtaProj_apply] at h0
    simp [Phi, Dr, Dt_y, gradH, y, mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two] at h0
    norm_num at h0
  exact ⟨hDr_ne0, hDr_ne_spg, hD_neg, hDr_neg, hPhi, isQLipschitz_id_fin_two, hC2, hρ_ne, hζ_ne,
    hη_ne, hηp_ne, fom_integral_qNormSq_one_romApproxError_le hPhi isQLipschitz_id_fin_two
      zero_le_one htrajY htrajYr hy0 hDt,
    (fom_integral_qNormSq_one_romApproxError_le_proj hPhi isQLipschitz_id_fin_two zero_le_one
      htrajY htrajYr hy0 hDt).1⟩

/-- Full-rank orthogonal-basis witness on `Fin 2 → Fin 2` with negative logarithmic Lipschitz
constant `errorConstC1 Phi Dr gradH = -1 < 0` for a non-identity rotation basis `Phi` and
`Dr = diag(-1, -2)`. -/
theorem errorConstC1_neg_witness_fin_two :
    let Phi : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then (3 / 5 : ℝ) else if i = 0 ∧ j = 1 then -4 / 5
      else if i = 1 ∧ j = 0 then 4 / 5 else 3 / 5
    let Dr : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-1, -2]
    let gradH : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun y ↦ y
    Phi ≠ 1 ∧ Matrix.IsQOrthonormal (1 : Matrix (Fin 2) (Fin 2) ℝ) Phi ∧
      Matrix.IsQLipschitz (1 : Matrix (Fin 2) (Fin 2) ℝ) gradH ∧
      errorConstC1 Phi Dr gradH = -1 ∧ errorConstC1 Phi Dr gradH < 0 := by
  dsimp only
  let Phi : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then (3 / 5 : ℝ) else if i = 0 ∧ j = 1 then -4 / 5
    else if i = 1 ∧ j = 0 then 4 / 5 else 3 / 5
  let Dr : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-1, -2]
  let gradH : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun y ↦ y
  have hPhi_ne1 : Phi ≠ 1 := fun h ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h; norm_num [Phi] at h00
  have hPhi : Matrix.IsQOrthonormal (1 : Matrix (Fin 2) (Fin 2) ℝ) Phi := by
    rw [Matrix.isQOrthonormal_def, Matrix.mul_one]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Phi, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hPhi_id : Phiᵀ * Phi = 1 := by
    simpa only [Matrix.mul_one] using
      (Matrix.isQOrthonormal_def (1 : Matrix (Fin 2) (Fin 2) ℝ) Phi).mp hPhi
  have hPhiT : Phi * Phiᵀ = 1 := mul_eq_one_comm.mp hPhi_id
  have hcomp : Matrix.IsQLipschitz (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (fun x ↦ (Phi * Dr * Phiᵀ) *ᵥ gradH x) :=
    isQLipschitz_id_fin_two.mulVec_comp Matrix.PosDef.one (Phi * Dr * Phiᵀ)
  have hquad_id : ∀ w : Fin 2 → ℝ,
      dotProduct (Phi *ᵥ w) ((Phi * Dr * Phiᵀ) *ᵥ (Phi *ᵥ w)) = dotProduct w (Dr *ᵥ w) := fun w ↦ by
    have hact : (Phi * Dr * Phiᵀ) *ᵥ (Phi *ᵥ w) = Phi *ᵥ (Dr *ᵥ w) := by
      rw [mulVec_mulVec, Matrix.mul_assoc (Phi * Dr) Phiᵀ Phi, hPhi_id, Matrix.mul_one,
        ← mulVec_mulVec]
    rw [← Matrix.qInner_one, hact, hPhi.qInner_mulVec]
  have hray : ∀ x : Fin 2 → ℝ, dotProduct x ((Phi * Dr * Phiᵀ) *ᵥ x) ≤ -dotProduct x x :=
    fun x ↦ by
      set w : Fin 2 → ℝ := Phiᵀ *ᵥ x
      have hx : x = Phi *ᵥ w := by dsimp only [w]; rw [mulVec_mulVec, hPhiT, one_mulVec]
      have hnorm : dotProduct x x = dotProduct w w := by
        rw [hx]; simpa only [Matrix.qNormSq_one] using hPhi.qNormSq_mulVec w
      rw [hnorm, hx, hquad_id w]
      simp [Dr, dotProduct, mulVec_diagonal, Fin.sum_univ_two]; nlinarith [sq_nonneg (w 1)]
  have hC1 : errorConstC1 Phi Dr gradH = -1 := by
    refine le_antisymm ?_ ?_
    · rw [errorConstC1_def]
      refine (hcomp.qLogLipschitzConst_le_iff Matrix.PosDef.one).mpr fun u v ↦ ?_
      rw [Matrix.qInner_one, Matrix.qNormSq_one, ← mulVec_sub]
      simpa only [gradH, neg_one_mul] using hray (u - v)
    · have hle := hcomp.qInner_sub_le_qLogLipschitzConst Matrix.PosDef.one (Phi *ᵥ ![1, 0]) 0
      have hval : Matrix.qInner (1 : Matrix (Fin 2) (Fin 2) ℝ) (Phi *ᵥ ![1, 0] - 0)
          ((Phi * Dr * Phiᵀ) *ᵥ gradH (Phi *ᵥ ![1, 0]) - (Phi * Dr * Phiᵀ) *ᵥ gradH 0) = -1 := by
        rw [sub_zero, Matrix.qInner_one, show gradH 0 = 0 from rfl, mulVec_zero, sub_zero]
        change dotProduct (Phi *ᵥ ![1, 0]) ((Phi * Dr * Phiᵀ) *ᵥ (Phi *ᵥ ![1, 0])) = -1
        rw [hquad_id ![1, 0]]
        simp [Dr, dotProduct, mulVec_diagonal, Fin.sum_univ_two]
      have hnsq : Matrix.qNormSq (1 : Matrix (Fin 2) (Fin 2) ℝ) (Phi *ᵥ ![1, 0] - 0) = 1 := by
        rw [sub_zero, hPhi.qNormSq_mulVec]; simp [dotProduct, Fin.sum_univ_two]
      rw [errorConstC1_def]; rw [hval, hnsq, mul_one] at hle; exact hle
  exact ⟨hPhi_ne1, hPhi, isQLipschitz_id_fin_two, hC1, by rw [hC1]; norm_num⟩

end Witnesses

end Papers.arxiv_2401_12138
