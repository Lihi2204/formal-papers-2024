module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wencan Wang and Huanjun Zhang,
   "Indefinite linear quadratic control of mean-field backward stochastic differential equation",
   arXiv:2412.20650 (v1), https://arxiv.org/abs/2412.20650. Dedicated to the public domain (2024)
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_20650.MatrixRiccati

import PaperLib.Analysis.ODE.Caratheodory
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Gluing

/-!
# Backward Continuation for Forward LQ Matrix Riccati Equations

Subinterval solution predicates and global backward Carathéodory continuation under a priori
bounds for Wencan Wang and Huanjun Zhang, *Indefinite linear quadratic control of mean-field
backward stochastic differential equation* (`arXiv:2412.20650v1`, `Corollary 3.2`).

## Main declarations

- `Papers.arxiv_2412_20650.IsUniformlyPosDefOnIcc`,
  `Papers.arxiv_2412_20650.IsForwardRiccati1SolOn`,
  `Papers.arxiv_2412_20650.IsForwardRiccati2SolOn`.
- `Papers.arxiv_2412_20650.exists_isForwardRiccati1Sol_of_apriori`,
  `Papers.arxiv_2412_20650.exists_isForwardRiccati2Sol_of_apriori`,
  `Papers.arxiv_2412_20650.exists_isForwardRiccatiSol_of_apriori`.

## Source correspondence & errata

- `main.tex` (`arXiv:2412.20650v1`): Corollary 3.2
  (`lines 509–535`).
- None.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_20650

open MeasureTheory Filter Set
open scoped NNReal ENNReal Matrix Matrix.Norms.Frobenius InnerProductSpace Topology

/-! ### 1. Subinterval Riccati Predicates and Backward Continuation -/

section BackwardRiccatiContinuation

/-- Uniform positive definiteness on a closed subinterval `[a, b]`. -/
@[expose] def IsUniformlyPosDefOnIcc {k : ℕ} (a b : ℝ) (S : ℝ → Matrix (Fin k) (Fin k) ℝ) : Prop :=
  (∀ᵐ t ∂volume.restrict (Icc a b), (S t).IsSymm) ∧
    ∃ α > 0, ∀ᵐ t ∂volume.restrict (Icc a b), ∀ x : EuclideanSpace ℝ (Fin k),
      α * ‖x‖ ^ 2 ≤ ⟪matVecMul (S t) x, x⟫_ℝ

/-- Definitional expansion of `IsUniformlyPosDefOnIcc`. -/
theorem isUniformlyPosDefOnIcc_def {k : ℕ} (a b : ℝ) (S : ℝ → Matrix (Fin k) (Fin k) ℝ) :
    IsUniformlyPosDefOnIcc a b S =
      ((∀ᵐ t ∂volume.restrict (Icc a b), (S t).IsSymm) ∧
        ∃ α > 0, ∀ᵐ t ∂volume.restrict (Icc a b), ∀ x : EuclideanSpace ℝ (Fin k),
          α * ‖x‖ ^ 2 ≤ ⟪matVecMul (S t) x, x⟫_ℝ) := rfl

/-- Specialization of `IsUniformlyPosDefOnIcc` at `a = 0`. -/
@[simp, grind =] theorem isUniformlyPosDefOnIcc_zero_iff {k : ℕ} (T : ℝ≥0)
    (S : ℝ → Matrix (Fin k) (Fin k) ℝ) :
    IsUniformlyPosDefOnIcc 0 T S ↔ IsUniformlyPosDefOn T S := Iff.rfl

/-- Trivial uniform positive definiteness on a degenerate singleton interval `[a, a]`. -/
theorem isUniformlyPosDefOnIcc_self {k : ℕ} (a : ℝ) (S : ℝ → Matrix (Fin k) (Fin k) ℝ) :
    IsUniformlyPosDefOnIcc a a S := by
  have h0 : volume.restrict (Icc a a) = 0 := by
    rw [Measure.restrict_eq_zero, Icc_self, measure_singleton]
  exact ⟨by rw [h0]; simp, 1, zero_lt_one, by rw [h0]; simp⟩

/-- Strongly regular Carathéodory solution predicate for `\eqref{eq: Pi riccati1}` on `[t₁, T]`. -/
@[expose] def IsForwardRiccati1SolOn {n m : ℕ} (t₁ : ℝ) (T : ℝ≥0) (c : MeanFieldCoeffs n m)
    (w : MeanFieldWeights n m) (lam : ℝ) (PiMat : ℝ → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  AbsolutelyContinuousOnInterval PiMat t₁ T ∧ (∀ t ∈ Icc t₁ T, (PiMat t).IsSymm) ∧
    PiMat T = lam • 1 ∧ IsUniformlyPosDefOnIcc t₁ T (fun t ↦ forwardRiccatiBlockR1 w t (PiMat t)) ∧
    ∀ᵐ t ∂volume.restrict (Icc t₁ T), HasDerivAt PiMat (forwardRiccati1RHS c w t (PiMat t)) t

/-- Definitional expansion of `IsForwardRiccati1SolOn`. -/
theorem isForwardRiccati1SolOn_def {n m : ℕ} (t₁ : ℝ) (T : ℝ≥0) (c : MeanFieldCoeffs n m)
    (w : MeanFieldWeights n m) (lam : ℝ) (PiMat : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    IsForwardRiccati1SolOn t₁ T c w lam PiMat =
      (AbsolutelyContinuousOnInterval PiMat t₁ T ∧ (∀ t ∈ Icc t₁ T, (PiMat t).IsSymm) ∧
        PiMat T = lam • 1 ∧
        IsUniformlyPosDefOnIcc t₁ T (fun t ↦ forwardRiccatiBlockR1 w t (PiMat t)) ∧
        ∀ᵐ t ∂volume.restrict (Icc t₁ T),
          HasDerivAt PiMat (forwardRiccati1RHS c w t (PiMat t)) t) := rfl

/-- Specialization of `IsForwardRiccati1SolOn` to `[0, T]`. -/
@[simp, grind =] theorem isForwardRiccati1SolOn_zero_iff {n m : ℕ} (T : ℝ≥0)
    (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m) (lam : ℝ)
    (PiMat : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    IsForwardRiccati1SolOn 0 T c w lam PiMat ↔ IsForwardRiccati1Sol T c w lam PiMat := Iff.rfl

/-- Constant terminal profile satisfies `IsForwardRiccati1SolOn` on `[T, T]`. -/
theorem isForwardRiccati1SolOn_self {n m : ℕ} (T : ℝ≥0) (c : MeanFieldCoeffs n m)
    (w : MeanFieldWeights n m) (lam : ℝ) :
    IsForwardRiccati1SolOn T T c w lam (fun _ ↦ lam • 1) :=
  ⟨.refl _ _, fun _ _ ↦ Matrix.isSymm_one.smul lam, rfl, isUniformlyPosDefOnIcc_self _ _,
    by rw [show volume.restrict (Icc (T : ℝ) T) = 0 by
      rw [Measure.restrict_eq_zero, Icc_self, measure_singleton]]; simp⟩

/-- Strongly regular Carathéodory solution predicate for `\eqref{eq: Pi riccati2}` on `[t₁, T]`. -/
@[expose] def IsForwardRiccati2SolOn {n m : ℕ} (t₁ : ℝ) (T : ℝ≥0) (c : MeanFieldCoeffs n m)
    (w : MeanFieldWeights n m) (lam : ℝ) (PiMat PiTilde : ℝ → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  AbsolutelyContinuousOnInterval PiTilde t₁ T ∧ (∀ t ∈ Icc t₁ T, (PiTilde t).IsSymm) ∧
    PiTilde T = lam • 1 ∧
    IsUniformlyPosDefOnIcc t₁ T (fun t ↦ forwardRiccatiBlockR2 w t (PiMat t)) ∧
    ∀ᵐ t ∂volume.restrict (Icc t₁ T),
      HasDerivAt PiTilde (forwardRiccati2RHS c w t (PiMat t) (PiTilde t)) t

/-- Definitional expansion of `IsForwardRiccati2SolOn`. -/
theorem isForwardRiccati2SolOn_def {n m : ℕ} (t₁ : ℝ) (T : ℝ≥0) (c : MeanFieldCoeffs n m)
    (w : MeanFieldWeights n m) (lam : ℝ) (PiMat PiTilde : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    IsForwardRiccati2SolOn t₁ T c w lam PiMat PiTilde =
      (AbsolutelyContinuousOnInterval PiTilde t₁ T ∧ (∀ t ∈ Icc t₁ T, (PiTilde t).IsSymm) ∧
        PiTilde T = lam • 1 ∧
        IsUniformlyPosDefOnIcc t₁ T (fun t ↦ forwardRiccatiBlockR2 w t (PiMat t)) ∧
        ∀ᵐ t ∂volume.restrict (Icc t₁ T),
          HasDerivAt PiTilde (forwardRiccati2RHS c w t (PiMat t) (PiTilde t)) t) := rfl

/-- Specialization of `IsForwardRiccati2SolOn` to `[0, T]`. -/
@[simp, grind =] theorem isForwardRiccati2SolOn_zero_iff {n m : ℕ} (T : ℝ≥0)
    (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m) (lam : ℝ)
    (PiMat PiTilde : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    IsForwardRiccati2SolOn 0 T c w lam PiMat PiTilde ↔
      IsForwardRiccati2Sol T c w lam PiMat PiTilde := Iff.rfl

/-- Constant terminal profile satisfies `IsForwardRiccati2SolOn` on `[T, T]`. -/
theorem isForwardRiccati2SolOn_self {n m : ℕ} (T : ℝ≥0) (c : MeanFieldCoeffs n m)
    (w : MeanFieldWeights n m) (lam : ℝ) (PiMat : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    IsForwardRiccati2SolOn T T c w lam PiMat (fun _ ↦ lam • 1) :=
  ⟨.refl _ _, fun _ _ ↦ Matrix.isSymm_one.smul lam, rfl, isUniformlyPosDefOnIcc_self _ _,
    by rw [show volume.restrict (Icc (T : ℝ) T) = 0 by
      rw [Measure.restrict_eq_zero, Icc_self, measure_singleton]]; simp⟩

private abbrev symmPart {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 / 2 : ℝ) • (X + Xᵀ)

private lemma symmPart_isSymm {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) : (symmPart X).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose,
    add_comm]

private lemma symmPart_eq_self {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsSymm) :
    symmPart X = X := by rw [symmPart, hX.eq, ← two_smul ℝ X, smul_smul]; norm_num

private lemma norm_symmPart_sub_le {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℝ) :
    ‖symmPart X - symmPart Y‖ ≤ ‖X - Y‖ := by
  have hsub : symmPart X - symmPart Y = (1 / 2 : ℝ) • ((X - Y) + (X - Y)ᵀ) := by
    ext i j; simp [symmPart]; ring
  rw [hsub, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hadd := (norm_add_le (X - Y) (X - Y)ᵀ).trans_eq (by rw [Matrix.frobenius_norm_transpose])
  linarith

private abbrev radialBallClamp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℝ) (Y : E) : E := (if ‖Y‖ ≤ r then (1 : ℝ) else r / ‖Y‖) • Y

private lemma norm_radialBallClamp_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr : 0 < r) (Y : E) : ‖radialBallClamp r Y‖ ≤ r := by
  dsimp only [radialBallClamp]; split_ifs with h
  · simpa only [one_smul] using h
  · have hY : 0 < ‖Y‖ := hr.trans (lt_of_not_ge h)
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr.le hY.le), div_mul_cancel₀ _ hY.ne']

private lemma norm_radialBallClamp_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr : 0 < r) (Y Z : E) :
    ‖radialBallClamp r Y - radialBallClamp r Z‖ ≤ 2 * ‖Y - Z‖ := by
  have hcase {U V : E} (hU : ‖U‖ ≤ r) (hV : ¬ ‖V‖ ≤ r) : ‖U - (r / ‖V‖) • V‖ ≤ 2 * ‖U - V‖ := by
    have hVp : 0 < ‖V‖ := hr.trans (lt_of_not_ge hV)
    have hid : U - (r / ‖V‖) • V = (U - V) + ((‖V‖ - r) / ‖V‖) • V := by
      rw [sub_div, div_self hVp.ne', sub_smul, one_smul]; abel
    have hnr : 0 ≤ (‖V‖ - r) / ‖V‖ := div_nonneg (by linarith) hVp.le
    calc ‖U - (r / ‖V‖) • V‖ ≤ ‖U - V‖ + ‖((‖V‖ - r) / ‖V‖) • V‖ := hid ▸ norm_add_le _ _
      _ = ‖U - V‖ + (‖V‖ - r) := by
          rw [norm_smul, Real.norm_of_nonneg hnr, div_mul_cancel₀ _ hVp.ne']
      _ ≤ ‖U - V‖ + (‖V‖ - ‖U‖) := by linarith
      _ ≤ 2 * ‖U - V‖ := by linarith [norm_sub_norm_le V U, norm_sub_rev U V]
  dsimp only [radialBallClamp]; by_cases hY : ‖Y‖ ≤ r <;> by_cases hZ : ‖Z‖ ≤ r
  · simp [hY, hZ]; linarith [norm_nonneg (Y - Z)]
  · simp only [hY, ↓reduceIte, one_smul, hZ]; exact hcase hY hZ
  · simp only [hY, ↓reduceIte, hZ, one_smul]
    rw [norm_sub_rev, norm_sub_rev Y Z]; exact hcase hZ hY
  · simp only [hY, ↓reduceIte, hZ]
    have hYp : 0 < ‖Y‖ := hr.trans (lt_of_not_ge hY)
    have hZp : 0 < ‖Z‖ := hr.trans (lt_of_not_ge hZ)
    have hid : (r / ‖Y‖) • Y - (r / ‖Z‖) • Z =
        (r / ‖Y‖) • (Y - Z) + (r * (‖Z‖ - ‖Y‖) / (‖Y‖ * ‖Z‖)) • Z := by
      have hsc : r * (‖Z‖ - ‖Y‖) / (‖Y‖ * ‖Z‖) = r / ‖Y‖ - r / ‖Z‖ := by
        field_simp [hYp.ne', hZp.ne']
      rw [hsc, sub_smul, smul_sub]; abel
    have h1 : r / ‖Y‖ ≤ 1 := (div_le_one hYp).mpr (le_of_not_ge hY)
    calc ‖(r / ‖Y‖) • Y - (r / ‖Z‖) • Z‖
        ≤ ‖(r / ‖Y‖) • (Y - Z)‖ + ‖(r * (‖Z‖ - ‖Y‖) / (‖Y‖ * ‖Z‖)) • Z‖ :=
          hid ▸ norm_add_le _ _
      _ = (r / ‖Y‖) * ‖Y - Z‖ + (r / ‖Y‖) * |‖Z‖ - ‖Y‖| := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (div_nonneg hr.le hYp.le),
            Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hr, abs_of_pos (mul_pos hYp hZp)]
          congr 1; field_simp [hYp.ne', hZp.ne']
      _ ≤ 1 * ‖Y - Z‖ + 1 * ‖Y - Z‖ := add_le_add (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
          (mul_le_mul h1 (by rw [abs_sub_comm]; exact abs_norm_sub_norm_le Y Z)
            (abs_nonneg _) zero_le_one)
      _ = 2 * ‖Y - Z‖ := by ring

private abbrev retractSymmBall {n : ℕ} (P_b : Matrix (Fin n) (Fin n) ℝ) (r : ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  P_b + radialBallClamp r (symmPart X - P_b)

private lemma retractSymmBall_isSymm {n : ℕ} {P_b : Matrix (Fin n) (Fin n) ℝ} (hPb : P_b.IsSymm)
    (r : ℝ) (X : Matrix (Fin n) (Fin n) ℝ) : (retractSymmBall P_b r X).IsSymm :=
  hPb.add (((symmPart_isSymm X).sub hPb).smul _)

private lemma norm_retractSymmBall_sub_le {n : ℕ} (P_b : Matrix (Fin n) (Fin n) ℝ) {r : ℝ}
    (hr : 0 < r) (X : Matrix (Fin n) (Fin n) ℝ) : ‖retractSymmBall P_b r X - P_b‖ ≤ r := by
  simpa only [retractSymmBall, add_sub_cancel_left] using norm_radialBallClamp_le hr _

private lemma retractSymmBall_eq_self {n : ℕ} {P_b X : Matrix (Fin n) (Fin n) ℝ} {r : ℝ}
    (hX : X.IsSymm) (hnorm : ‖X - P_b‖ ≤ r) : retractSymmBall P_b r X = X := by
  simp [retractSymmBall, radialBallClamp, symmPart_eq_self hX, hnorm]

private lemma norm_retractSymmBall_sub_retractSymmBall_le {n : ℕ}
    (P_b : Matrix (Fin n) (Fin n) ℝ) {r : ℝ} (hr : 0 < r) (X Y : Matrix (Fin n) (Fin n) ℝ) :
    ‖retractSymmBall P_b r X - retractSymmBall P_b r Y‖ ≤ 2 * ‖X - Y‖ := by
  calc ‖retractSymmBall P_b r X - retractSymmBall P_b r Y‖
      = ‖radialBallClamp r (symmPart X - P_b) - radialBallClamp r (symmPart Y - P_b)‖ := by
        simp only [retractSymmBall, add_sub_add_left_eq_sub]
    _ ≤ 2 * ‖(symmPart X - P_b) - (symmPart Y - P_b)‖ := norm_radialBallClamp_sub_le hr _ _
    _ = 2 * ‖symmPart X - symmPart Y‖ := by rw [sub_sub_sub_cancel_right]
    _ ≤ 2 * ‖X - Y‖ := mul_le_mul_of_nonneg_left (norm_symmPart_sub_le X Y) (by norm_num)

private lemma exists_symm_backwardStep {n : ℕ} {a b r B L : ℝ}
    {f : ℝ → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {P_b : Matrix (Fin n) (Fin n) ℝ} (hab : a ≤ b) (hr : 0 < r) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hPb : P_b.IsSymm) (hstep : (b - a) * B ≤ r)
    (hmeas : ∀ X : Matrix (Fin n) (Fin n) ℝ, X.IsSymm → ‖X - P_b‖ ≤ r →
      AEStronglyMeasurable (fun t ↦ f t X) (volume.restrict (Icc a b)))
    (hae : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ X Y : Matrix (Fin n) (Fin n) ℝ,
      X.IsSymm → ‖X - P_b‖ ≤ r → Y.IsSymm → ‖Y - P_b‖ ≤ r →
        (f t X).IsSymm ∧ ‖f t X‖ ≤ B ∧ ‖f t X - f t Y‖ ≤ L * ‖X - Y‖) :
    ∃ P : ℝ → Matrix (Fin n) (Fin n) ℝ, AbsolutelyContinuousOnInterval P a b ∧ P b = P_b ∧
      (∀ t ∈ Icc a b, (P t).IsSymm ∧ ‖P t - P_b‖ ≤ r) ∧
      ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt P (f t (P t)) t := by
  let g := fun t X ↦ f t (retractSymmBall P_b r X)
  have hR_symm (X : Matrix (Fin n) (Fin n) ℝ) := retractSymmBall_isSymm hPb r X
  have hR_norm (X : Matrix (Fin n) (Fin n) ℝ) := norm_retractSymmBall_sub_le P_b hr X
  have hg : ODE.IsCaratheodoryLipschitzOn g a b (fun _ ↦ 2 * L) := by
    refine ⟨hab, integrableOn_const (hs := measure_Icc_lt_top.ne),
      Eventually.of_forall fun _ ↦ by positivity, fun X ↦ hmeas _ (hR_symm X) (hR_norm X), ?_, ?_⟩
    · exact (integrableOn_const (C := B) (hs := measure_Icc_lt_top.ne)).mono'
        (hmeas _ (hR_symm 0) (hR_norm 0))
        (hae.mono fun t ht ↦ (ht _ _ (hR_symm 0) (hR_norm 0) (hR_symm 0) (hR_norm 0)).2.1)
    · filter_upwards [hae] with t ht X Y
      exact ((ht _ _ (hR_symm X) (hR_norm X) (hR_symm Y) (hR_norm Y)).2.2.trans
        (mul_le_mul_of_nonneg_left (norm_retractSymmBall_sub_retractSymmBall_le P_b hr X Y) hL)
        ).trans_eq (by ring)
  set P := hg.backwardSol P_b; have hP_ac := hg.absolutelyContinuousOnInterval_backwardSol P_b
  have hP_b := hg.backwardSol_terminal P_b; let PT := fun t ↦ (P t)ᵀ
  have hPT_ac := absolutelyContinuousOnInterval_matrix_transpose hP_ac
  have hPT_cont : ContinuousOn PT (Icc a b) := uIcc_of_le hab ▸ hPT_ac.continuousOn
  have hPT_deriv : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt PT (g t (PT t)) t := by
    filter_upwards [hg.ae_hasDerivAt_backwardSol P_b, hae] with t hd ht
    have hRT : retractSymmBall P_b r (PT t) = retractSymmBall P_b r (P t) := by
      have hsp : symmPart (PT t) = symmPart (P t) := by simp [PT, symmPart, add_comm]
      simp [retractSymmBall, hsp]
    have hgt_s := (ht _ _ (hR_symm (P t)) (hR_norm (P t)) (hR_symm (P t)) (hR_norm (P t))).1
    exact (hasDerivAt_matrix_transpose hd).congr_deriv (by dsimp only [g]; rw [hRT]; exact hgt_s.eq)
  have hPT_int :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_sub_intervalIntegral_right
      hab (hg.integrableOn_comp hPT_cont)).mp ⟨hPT_ac, hPT_deriv⟩
  have hPT_eq : EqOn PT P (Icc a b) := hg.eqOn_backwardSol_of_eq_sub_intervalIntegral hPT_cont
    fun t ht ↦ by simpa only [PT, P, hg.backwardSol_terminal, hPb.eq] using hPT_int t ht
  have hball : ∀ t ∈ Icc a b, (P t).IsSymm ∧ ‖P t - P_b‖ ≤ r := fun t ht ↦ by
    refine ⟨hPT_eq ht, ?_⟩
    have hPeq := hg.backwardSol_eq_sub_intervalIntegral P_b t ht
    rw [show P t - P_b = -∫ s in t..b, g s (P s) by
      change hg.backwardSol P_b t - P_b = _; rw [hPeq, sub_sub_cancel_left], norm_neg]
    have hpt : ∀ᵐ s, s ∈ Ioc t b → ‖g s (P s)‖ ≤ B := by
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hae] with s hs hst
      exact (hs ⟨ht.1.trans hst.1.le, hst.2⟩ _ _ (hR_symm (P s)) (hR_norm (P s))
        (hR_symm (P s)) (hR_norm (P s))).2.1
    have h1 : ‖∫ s in t..b, g s (P s)‖ ≤ (b - t) * B :=
      (intervalIntegral.norm_integral_le_of_norm_le ht.2 hpt intervalIntegrable_const).trans_eq
        (by rw [intervalIntegral.integral_const, smul_eq_mul])
    exact (h1.trans (mul_le_mul_of_nonneg_right (by linarith [ht.1]) hB)).trans hstep
  refine ⟨P, hP_ac, hP_b, hball, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc, hg.ae_hasDerivAt_backwardSol P_b] with t ht hd
  exact hd.congr_deriv
    (by dsimp only [g]; rw [retractSymmBall_eq_self (hball t ht).1 (hball t ht).2])

private lemma isUnit_and_inv_norm_le_of_coercive {k : ℕ} {S : Matrix (Fin k) (Fin k) ℝ} {β : ℝ}
    (hβ : 0 < β) (hSymm : S.IsSymm)
    (hquad : ∀ x : EuclideanSpace ℝ (Fin k), β * ‖x‖ ^ 2 ≤ ⟪matVecMul S x, x⟫_ℝ) :
    IsUnit S ∧ ‖S⁻¹‖ ≤ Real.sqrt k / β := by
  have hpd : S.PosDef := (posDef_iff_isSymm_and_inner_pos S).mpr ⟨hSymm, fun x hx ↦
    lt_of_lt_of_le (mul_pos hβ (sq_pos_of_pos (norm_pos_iff.mpr hx))) (hquad x)⟩
  refine ⟨hpd.isUnit, ?_⟩
  have hcol (j : Fin k) : ‖matVecMul S⁻¹ (EuclideanSpace.single j 1)‖ ≤ 1 / β := by
    let y : EuclideanSpace ℝ (Fin k) := matVecMul S⁻¹ (EuclideanSpace.single j 1)
    by_cases hy : y = 0
    · simpa [y, hy] using div_nonneg zero_le_one hβ.le
    · have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
      have hSy : matVecMul S y = EuclideanSpace.single j 1 := by
        rw [matVecMul_matVecMul, Matrix.mul_nonsing_inv S
          ((Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit), one_matVecMul]
      have hcs : β * ‖y‖ ^ 2 ≤ ‖y‖ := ((hquad y).trans_eq (by rw [hSy])).trans
        ((real_inner_le_norm _ _).trans_eq (by simp))
      have hle : β * ‖y‖ ≤ 1 := by nlinarith
      rw [le_div_iff₀ hβ, mul_comm]; exact hle
  have hsum : ∑ i : Fin k, ∑ j : Fin k, (S⁻¹ i j) ^ 2 ≤ (k : ℝ) * (1 / β) ^ 2 := by
    have hswap : ∑ i : Fin k, ∑ j : Fin k, (S⁻¹ i j) ^ 2 =
        ∑ j : Fin k, ‖matVecMul S⁻¹ (EuclideanSpace.single j 1)‖ ^ 2 := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [EuclideanSpace.real_norm_sq_eq]; exact Finset.sum_congr rfl fun i _ ↦ by
        simp [matVecMul_apply, Matrix.mulVec, dotProduct, EuclideanSpace.single]
    rw [hswap]; exact (Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _)
      (hcol j) 2).trans_eq (by simp)
  have hnorm_sq : ‖S⁻¹‖ ^ 2 = ∑ i : Fin k, ∑ j : Fin k, (S⁻¹ i j) ^ 2 := by
    have hnn : 0 ≤ ∑ i : Fin k, ∑ j : Fin k, ‖S⁻¹ i j‖ ^ (2 : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
    rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast, ← Real.rpow_mul hnn]
    norm_num [Real.norm_eq_abs, sq_abs]
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [hnorm_sq, div_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
  simpa [one_div, inv_pow, div_eq_mul_inv] using hsum

private lemma norm_inv_sub_inv_le {k : ℕ} {S₁ S₂ : Matrix (Fin k) (Fin k) ℝ} {K : ℝ}
    (h₁ : IsUnit S₁) (h₂ : IsUnit S₂) (hn₁ : ‖S₁⁻¹‖ ≤ K) (hn₂ : ‖S₂⁻¹‖ ≤ K) :
    ‖S₁⁻¹ - S₂⁻¹‖ ≤ K ^ 2 * ‖S₁ - S₂‖ := by
  have hK : 0 ≤ K := (norm_nonneg _).trans hn₁
  have hd₁ := (Matrix.isUnit_iff_isUnit_det _).mp h₁
  have hd₂ := (Matrix.isUnit_iff_isUnit_det _).mp h₂
  have hid : S₁⁻¹ - S₂⁻¹ = S₁⁻¹ * (S₂ - S₁) * S₂⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hd₂,
      Matrix.mul_one, Matrix.nonsing_inv_mul _ hd₁, Matrix.one_mul]
  rw [hid]
  exact ((Matrix.frobenius_norm_mul _ _).trans (mul_le_mul_of_nonneg_right
    (Matrix.frobenius_norm_mul _ _) (norm_nonneg _))).trans
    ((mul_le_mul (mul_le_mul_of_nonneg_right hn₁ (norm_nonneg _)) hn₂ (norm_nonneg _)
      (mul_nonneg hK (norm_nonneg _))).trans_eq (by rw [norm_sub_rev S₂ S₁]; ring))

private lemma frobenius_norm_sq_eq {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) :
    ‖M‖ ^ 2 = ∑ i : Fin p, ∑ j : Fin q, (M i j) ^ 2 := by
  have h0 : 0 ≤ ∑ i : Fin p, ∑ j : Fin q, ‖M i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast, ← Real.rpow_mul h0]
  norm_num [Real.norm_eq_abs, sq_abs]

private lemma norm_colStackMat_le {n m k : ℕ} (L₁ : Matrix (Fin n) (Fin k) ℝ)
    (L₂ : Matrix (Fin m) (Fin k) ℝ) : ‖colStackMat L₁ L₂‖ ≤ ‖L₁‖ + ‖L₂‖ := by
  have hsq : ‖colStackMat L₁ L₂‖ ^ 2 = ‖L₁‖ ^ 2 + ‖L₂‖ ^ 2 := by
    rw [frobenius_norm_sq_eq, frobenius_norm_sq_eq, frobenius_norm_sq_eq, Fin.sum_univ_add]
    congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by simp
    · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by simp
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_; rw [hsq]
  nlinarith [norm_nonneg L₁, norm_nonneg L₂]

private lemma norm_symmBlockMat_inl_le {n m : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) :
    ‖blockInl n m * D * (blockInl n m)ᵀ‖ ≤ ‖D‖ := by
  have hzero : blockInl n m * D * (blockInl n m)ᵀ =
      symmBlockMat D (0 : Matrix (Fin n) (Fin m) ℝ) 0 := by rw [symmBlockMat_eq_sum]; simp
  rw [hzero]; set M := symmBlockMat D (0 : Matrix (Fin n) (Fin m) ℝ) 0
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (le_of_eq ?_)
  rw [frobenius_norm_sq_eq, frobenius_norm_sq_eq, Fin.sum_univ_add]
  have h1 : ∑ i : Fin n, ∑ j : Fin (n + m), (M (Fin.castAdd m i) j) ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, (D i j) ^ 2 := Finset.sum_congr rfl fun i _ ↦ by
    rw [Fin.sum_univ_add]
    have ha : ∑ j : Fin n, (M (Fin.castAdd m i) (Fin.castAdd m j)) ^ 2 =
        ∑ j : Fin n, (D i j) ^ 2 := Finset.sum_congr rfl fun j _ ↦ by
      simp only [M, symmBlockMat_castAdd_castAdd]
    have hb : ∑ j : Fin m, (M (Fin.castAdd m i) (Fin.natAdd n j)) ^ 2 = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        simp only [M, symmBlockMat_castAdd_natAdd, Matrix.zero_apply]; ring
    rw [ha, hb, add_zero]
  have h2 : ∑ i : Fin m, ∑ j : Fin (n + m), (M (Fin.natAdd n i) j) ^ 2 = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      rw [Fin.sum_univ_add]
      have ha : ∑ j : Fin n, (M (Fin.natAdd n i) (Fin.castAdd m j)) ^ 2 = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          simp only [M, symmBlockMat_natAdd_castAdd, Matrix.transpose_zero, Matrix.zero_apply]
          ring
      have hb : ∑ j : Fin m, (M (Fin.natAdd n i) (Fin.natAdd n j)) ^ 2 = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          simp only [M, symmBlockMat_natAdd_natAdd, Matrix.zero_apply]; ring
      rw [ha, hb, add_zero]
  rw [h1, h2, add_zero]

private lemma inner_blockInl_perturbation_ge {n m : ℕ} {S : Matrix (Fin (n + m)) (Fin (n + m)) ℝ}
    {D : Matrix (Fin n) (Fin n) ℝ} {α₀ : ℝ}
    (hq : ∀ x : EuclideanSpace ℝ (Fin (n + m)), α₀ * ‖x‖ ^ 2 ≤ ⟪matVecMul S x, x⟫_ℝ)
    (hD : ‖D‖ ≤ α₀ / 2) (x : EuclideanSpace ℝ (Fin (n + m))) :
    (α₀ / 2) * ‖x‖ ^ 2 ≤ ⟪matVecMul (S + blockInl n m * D * (blockInl n m)ᵀ) x, x⟫_ℝ := by
  let P := blockInl n m * D * (blockInl n m)ᵀ
  have habs : |⟪matVecMul P x, x⟫_ℝ| ≤ (α₀ / 2) * ‖x‖ ^ 2 :=
    ((Real.norm_eq_abs _).symm.trans_le (norm_inner_le_norm _ _)).trans
      ((mul_le_mul_of_nonneg_right (norm_matVecMul_le P x) (norm_nonneg x)).trans
        ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          ((norm_symmBlockMat_inl_le D).trans hD) (norm_nonneg x)) (norm_nonneg x)).trans_eq
          (by ring)))
  rw [add_matVecMul, inner_add_left]; linarith [hq x, (abs_le.mp habs).1]

private lemma glue_ac_on_Icc {E : Type*} [NormedAddCommGroup E] {a b c : ℝ} {P₁ P₂ : ℝ → E}
    (hab : a ≤ b) (hbc : b ≤ c) (h₁ : AbsolutelyContinuousOnInterval P₁ a b)
    (h₂ : AbsolutelyContinuousOnInterval P₂ b c) (hjoin : P₁ b = P₂ b) :
    let P := fun t ↦ if t ≤ b then P₁ t else P₂ t
    AbsolutelyContinuousOnInterval P a c ∧
      (∀ t ∈ Icc a b, P t = P₁ t) ∧ (∀ t ∈ Icc b c, P t = P₂ t) := by
  intro P; have heq₁ : ∀ t ∈ Icc a b, P t = P₁ t := fun t ht ↦ by dsimp only [P]; simp [ht.2]
  have heq₂ : ∀ t ∈ Icc b c, P t = P₂ t := fun t ht ↦ by
    dsimp only [P]
    split_ifs with htb
    · rw [le_antisymm htb ht.1, hjoin]
    · rfl
  exact ⟨(h₁.congr fun t ht ↦ (heq₁ t (uIcc_of_le hab ▸ ht)).symm).trans
    (h₂.congr fun t ht ↦ (heq₂ t (uIcc_of_le hbc ▸ ht)).symm), heq₁, heq₂⟩

private lemma ae_restrict_Icc_glue {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) {Q : ℝ → Prop}
    (h₁ : ∀ᵐ t ∂volume.restrict (Icc a b), t < b → Q t)
    (h₂ : ∀ᵐ t ∂volume.restrict (Icc b c), b < t → Q t) :
    ∀ᵐ t ∂volume.restrict (Icc a c), Q t := by
  have hne : ∀ᵐ t : ℝ, t ≠ b := by simp [ae_iff, measure_singleton]
  rw [(Icc_union_Icc_eq_Icc hab hbc).symm, ae_restrict_union_eq, Filter.eventually_sup]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hne, h₁] with t ht htb hq
    exact hq (lt_of_le_of_ne ht.2 htb)
  · filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hne, h₂] with t ht htb hq
    exact hq (lt_of_le_of_ne ht.1 htb.symm)

private lemma hasDerivAt_glue_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b s : ℝ} {P₁ P₂ : ℝ → E} {v : E} (hsb : s < b) (hd : HasDerivAt P₁ v s) :
    HasDerivAt (fun t ↦ if t ≤ b then P₁ t else P₂ t) v s :=
  hd.congr_of_eventuallyEq <| Filter.mem_of_superset (Iio_mem_nhds hsb) fun _ ht ↦ by
    simp [le_of_lt ht]

private lemma hasDerivAt_glue_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b s : ℝ} {P₁ P₂ : ℝ → E} {v : E} (hbs : b < s) (hd : HasDerivAt P₂ v s) :
    HasDerivAt (fun t ↦ if t ≤ b then P₁ t else P₂ t) v s :=
  hd.congr_of_eventuallyEq <| Filter.mem_of_superset (Ioi_mem_nhds hbs) fun _ ht ↦ by
    simp [not_le.mpr ht]

private lemma isUniformlyPosDefOnIcc_glue {k : ℕ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    {S : ℝ → Matrix (Fin k) (Fin k) ℝ} (h₁ : IsUniformlyPosDefOnIcc a b S)
    (h₂ : IsUniformlyPosDefOnIcc b c S) : IsUniformlyPosDefOnIcc a c S := by
  obtain ⟨hS₁, α₁, hα₁, hq₁⟩ := h₁; obtain ⟨hS₂, α₂, hα₂, hq₂⟩ := h₂
  refine ⟨ae_restrict_Icc_glue hab hbc (hS₁.mono fun _ h _ ↦ h) (hS₂.mono fun _ h _ ↦ h),
    min α₁ α₂, lt_min hα₁ hα₂, ae_restrict_Icc_glue hab hbc
      (hq₁.mono fun _ h _ x ↦ (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans
        (h x))
      (hq₂.mono fun _ h _ x ↦ (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans
        (h x))⟩

private lemma exists_symm_global_of_step_bounds {n : ℕ} {T : ℝ≥0} {r₀ B_rhs L_lip : ℝ}
    {f : ℝ → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {P_T : Matrix (Fin n) (Fin n) ℝ} {Inv : ℝ → (ℝ → Matrix (Fin n) (Fin n) ℝ) → Prop}
    (hr₀ : 0 < r₀) (hB0 : 0 ≤ B_rhs) (hL0 : 0 ≤ L_lip) (hPT : P_T.IsSymm)
    (hInvT : Inv T (fun _ ↦ P_T))
    (hstep : ∀ ⦃a b : ℝ⦄ (P_prev : ℝ → Matrix (Fin n) (Fin n) ℝ),
      0 ≤ a → a ≤ b → b ≤ T → b - a ≤ r₀ / (B_rhs + 1) →
      AbsolutelyContinuousOnInterval P_prev b T →
      (∀ t ∈ Icc b T, (P_prev t).IsSymm) → P_prev T = P_T → Inv b P_prev →
      (∀ᵐ t ∂volume.restrict (Icc b T), HasDerivAt P_prev (f t (P_prev t)) t) →
      (∀ X : Matrix (Fin n) (Fin n) ℝ, X.IsSymm → ‖X - P_prev b‖ ≤ r₀ →
        AEStronglyMeasurable (fun t ↦ f t X) (volume.restrict (Icc a b))) ∧
      (∀ᵐ t ∂volume.restrict (Icc a b), ∀ X Y : Matrix (Fin n) (Fin n) ℝ,
        X.IsSymm → ‖X - P_prev b‖ ≤ r₀ → Y.IsSymm → ‖Y - P_prev b‖ ≤ r₀ →
          (f t X).IsSymm ∧ ‖f t X‖ ≤ B_rhs ∧ ‖f t X - f t Y‖ ≤ L_lip * ‖X - Y‖) ∧
      (∀ P_loc : ℝ → Matrix (Fin n) (Fin n) ℝ,
        (∀ t ∈ Icc a b, (P_loc t).IsSymm ∧ ‖P_loc t - P_prev b‖ ≤ r₀) → P_loc b = P_prev b →
        Inv a (fun t ↦ if t ≤ b then P_loc t else P_prev t))) :
    ∃ P : ℝ → Matrix (Fin n) (Fin n) ℝ, AbsolutelyContinuousOnInterval P 0 T ∧
      (∀ t ∈ Icc (0 : ℝ) T, (P t).IsSymm) ∧ P T = P_T ∧ Inv 0 P ∧
      ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), HasDerivAt P (f t (P t)) t := by
  let δ : ℝ := r₀ / (B_rhs + 1); have hδ : 0 < δ := div_pos hr₀ (by positivity)
  let tPt : ℕ → ℝ := fun k ↦ max 0 ((T : ℝ) - k * δ)
  have htPt_mem (k : ℕ) : tPt k ∈ Icc (0 : ℝ) T :=
    ⟨le_max_left _ _, max_le T.coe_nonneg (by linarith [mul_nonneg (Nat.cast_nonneg k) hδ.le])⟩
  have hind : ∀ k : ℕ, ∃ P : ℝ → Matrix (Fin n) (Fin n) ℝ,
      AbsolutelyContinuousOnInterval P (tPt k) T ∧ (∀ t ∈ Icc (tPt k) T, (P t).IsSymm) ∧
      P T = P_T ∧ Inv (tPt k) P ∧
      ∀ᵐ t ∂volume.restrict (Icc (tPt k) T), HasDerivAt P (f t (P t)) t := by
    intro k; induction k with
    | zero =>
        have h0 : tPt 0 = (T : ℝ) := by simp [tPt]
        exact ⟨fun _ ↦ P_T, h0 ▸ .refl _ _, fun _ _ ↦ hPT, rfl, h0 ▸ hInvT, by
          rw [h0, show volume.restrict (Icc (T : ℝ) T) = 0 by
            rw [Measure.restrict_eq_zero, Icc_self, measure_singleton]]; simp⟩
    | succ k ih =>
        obtain ⟨P_prev, hP_ac, hP_symm, hP_T, hP_inv, hP_deriv⟩ := ih
        set b := tPt k; set a := tPt (k + 1)
        have hab : a ≤ b := by
          dsimp only [a, b, tPt]; push_cast; exact max_le_max_left 0 (by linarith)
        have hba_le : b - a ≤ δ := by
          dsimp only [a, b, tPt]; push_cast
          exact sub_le_iff_le_add.mpr (max_le
            (by linarith [le_max_left 0 ((T : ℝ) - (k + 1) * δ)])
            (by linarith [le_max_right 0 ((T : ℝ) - (k + 1) * δ)]))
        have hstep_r : (b - a) * B_rhs ≤ r₀ :=
          ((mul_le_mul_of_nonneg_right hba_le hB0).trans
            (mul_le_mul_of_nonneg_left (by linarith) hδ.le)).trans_eq
              (div_mul_cancel₀ r₀ (by positivity))
        have hb_mem := htPt_mem k; have ha_mem := htPt_mem (k + 1)
        obtain ⟨hmeas, hae, hInv_glue⟩ := hstep P_prev ha_mem.1 hab hb_mem.2 hba_le hP_ac
          hP_symm hP_T hP_inv hP_deriv
        obtain ⟨P_loc, hPloc_ac, hPloc_b, hPloc_ball, hPloc_deriv⟩ := exists_symm_backwardStep
          hab hr₀ hB0 hL0 (hP_symm b ⟨le_rfl, hb_mem.2⟩) hstep_r hmeas hae
        obtain ⟨hgl_ac, hgl_left, hgl_right⟩ := glue_ac_on_Icc hab hb_mem.2 hPloc_ac hP_ac hPloc_b
        refine ⟨fun t ↦ if t ≤ b then P_loc t else P_prev t, hgl_ac, fun t ht ↦ ?_,
          by rw [hgl_right T ⟨hb_mem.2, le_rfl⟩, hP_T], hInv_glue P_loc hPloc_ball hPloc_b,
          ae_restrict_Icc_glue hab hb_mem.2 ?_ ?_⟩
        · by_cases htb : t ≤ b
          · rw [hgl_left t ⟨ht.1, htb⟩]; exact (hPloc_ball t ⟨ht.1, htb⟩).1
          · rw [hgl_right t ⟨le_of_not_ge htb, ht.2⟩]; exact hP_symm t ⟨le_of_not_ge htb, ht.2⟩
        · filter_upwards [ae_restrict_mem measurableSet_Icc, hPloc_deriv] with t ht hd hlt
          rw [show (if t ≤ b then P_loc t else P_prev t) = P_loc t from hgl_left t ht]
          exact hasDerivAt_glue_left hlt hd
        · filter_upwards [ae_restrict_mem measurableSet_Icc, hP_deriv] with t ht hd hgt
          rw [show (if t ≤ b then P_loc t else P_prev t) = P_prev t from hgl_right t ht]
          exact hasDerivAt_glue_right hgt hd
  obtain ⟨N, hN⟩ := exists_nat_gt ((T : ℝ) / δ)
  have htN : tPt N = 0 := max_eq_left (by linarith [(div_lt_iff₀ hδ).mp hN])
  simpa only [htN] using hind N

private lemma riccatiForm_symm_norm_sub_le {n m : ℕ}
    {A Q S1 X Y : Matrix (Fin n) (Fin n) ℝ} {B S2 : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin n) (Fin n) ℝ} {W₁ W₂ : Matrix (Fin (n + m)) (Fin (n + m)) ℝ}
    {cA cB cC cQ cS1 cS2 M₁ K_inv K_diff : ℝ}
    (hcA0 : 0 ≤ cA) (hcB0 : 0 ≤ cB) (hcC0 : 0 ≤ cC) (hcS10 : 0 ≤ cS1) (hcS20 : 0 ≤ cS2)
    (hM₁ : 0 ≤ M₁) (hKinv : 0 ≤ K_inv) (hKdiff : 0 ≤ K_diff)
    (htA : ‖A‖ ≤ cA) (htB : ‖B‖ ≤ cB) (htC : ‖C‖ ≤ cC) (htQ : ‖Q‖ ≤ cQ) (htQs : Q.IsSymm)
    (htS1 : ‖S1‖ ≤ cS1) (htS2 : ‖S2‖ ≤ cS2) (hXs : X.IsSymm) (hXn : ‖X‖ ≤ M₁) (hYn : ‖Y‖ ≤ M₁)
    (hW₁s : W₁.IsSymm) (hW₁n : ‖W₁‖ ≤ K_inv) (hW₂n : ‖W₂‖ ≤ K_inv)
    (hWdiff : ‖W₁ - W₂‖ ≤ K_diff * ‖X - Y‖) :
    let LX := colStackMat (Cᵀ * X + S1ᵀ) (Bᵀ * X + S2ᵀ)
    let LY := colStackMat (Cᵀ * Y + S1ᵀ) (Bᵀ * Y + S2ᵀ)
    let gX := -(X * A + Aᵀ * X + Q - LXᵀ * W₁ * LX)
    let gY := -(Y * A + Aᵀ * Y + Q - LYᵀ * W₂ * LY); let K_L := (cC + cB) * M₁ + cS1 + cS2
    gX.IsSymm ∧ ‖gX‖ ≤ 2 * cA * M₁ + cQ + K_L ^ 2 * K_inv ∧
      ‖gX - gY‖ ≤ (2 * cA + 2 * K_L * K_inv * (cC + cB) + K_L ^ 2 * K_diff) * ‖X - Y‖ := by
  intro LX LY gX gY K_L; have hKL_nn : 0 ≤ K_L := by positivity
  have hmul_le {p q r : ℕ} (U : Matrix (Fin p) (Fin q) ℝ) (V : Matrix (Fin q) (Fin r) ℝ)
      (W : Matrix (Fin r) (Fin p) ℝ) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
      (hU : ‖U‖ ≤ a) (hV : ‖V‖ ≤ b) (hW : ‖W‖ ≤ c) : ‖U * V * W‖ ≤ a * b * c :=
    ((Matrix.frobenius_norm_mul _ _).trans
      (mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _))).trans
      (mul_le_mul (mul_le_mul hU hV (norm_nonneg _) ha) hW (norm_nonneg _) (mul_nonneg ha hb))
  have hL_le {Z : Matrix (Fin n) (Fin n) ℝ} (hZ : ‖Z‖ ≤ M₁) :
      ‖colStackMat (Cᵀ * Z + S1ᵀ) (Bᵀ * Z + S2ᵀ)‖ ≤ K_L := by
    have h1 : ‖Cᵀ * Z + S1ᵀ‖ ≤ cC * M₁ + cS1 := ((norm_add_le _ _).trans (add_le_add
      ((Matrix.frobenius_norm_mul _ _).trans_eq (by rw [Matrix.frobenius_norm_transpose]))
      (by rw [Matrix.frobenius_norm_transpose]))).trans
        (add_le_add (mul_le_mul htC hZ (norm_nonneg _) hcC0) htS1)
    have h2 : ‖Bᵀ * Z + S2ᵀ‖ ≤ cB * M₁ + cS2 := ((norm_add_le _ _).trans (add_le_add
      ((Matrix.frobenius_norm_mul _ _).trans_eq (by rw [Matrix.frobenius_norm_transpose]))
      (by rw [Matrix.frobenius_norm_transpose]))).trans
        (add_le_add (mul_le_mul htB hZ (norm_nonneg _) hcB0) htS2)
    exact ((norm_colStackMat_le _ _).trans (add_le_add h1 h2)).trans_eq (by dsimp only [K_L]; ring)
  have hLX := hL_le hXn; have hLY := hL_le hYn; refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.IsSymm]; dsimp only [gX]
    simp only [Matrix.transpose_neg, Matrix.transpose_sub, Matrix.transpose_add,
      Matrix.transpose_mul, Matrix.transpose_transpose, hXs.eq, htQs.eq, hW₁s.eq, Matrix.mul_assoc]
    rw [add_comm (Aᵀ * X) (X * A)]
  · have hquad : ‖LXᵀ * W₁ * LX‖ ≤ K_L ^ 2 * K_inv :=
      (hmul_le LXᵀ W₁ LX hKL_nn hKinv (by simpa using hLX) hW₁n hLX).trans_eq (by ring)
    have hlin : ‖X * A + Aᵀ * X + Q‖ ≤ 2 * cA * M₁ + cQ := by
      have ha : ‖X * A‖ ≤ cA * M₁ :=
        (Matrix.frobenius_norm_mul _ _).trans
          ((mul_le_mul hXn htA (norm_nonneg _) hM₁).trans_eq (mul_comm _ _))
      have hb : ‖Aᵀ * X‖ ≤ cA * M₁ :=
        (Matrix.frobenius_norm_mul _ _).trans (by
          rw [Matrix.frobenius_norm_transpose]
          exact mul_le_mul htA hXn (norm_nonneg _) hcA0)
      exact (norm_add_le _ _).trans (by linarith [norm_add_le (X * A) (Aᵀ * X)])
    dsimp only [gX]; rw [norm_neg]; exact (norm_sub_le _ _).trans (add_le_add hlin hquad)
  · have hLdiff : ‖LX - LY‖ ≤ (cC + cB) * ‖X - Y‖ := by
      have hsubL : LX - LY = colStackMat (Cᵀ * (X - Y)) (Bᵀ * (X - Y)) := by
        dsimp only [LX, LY]; rw [colStackMat_eq_add, colStackMat_eq_add, colStackMat_eq_add]
        simp only [Matrix.mul_add, Matrix.mul_sub]; abel
      rw [hsubL]
      have hC : ‖Cᵀ * (X - Y)‖ ≤ cC * ‖X - Y‖ :=
        (Matrix.frobenius_norm_mul _ _).trans (by
          rw [Matrix.frobenius_norm_transpose]
          exact mul_le_mul_of_nonneg_right htC (norm_nonneg _))
      have hB : ‖Bᵀ * (X - Y)‖ ≤ cB * ‖X - Y‖ :=
        (Matrix.frobenius_norm_mul _ _).trans (by
          rw [Matrix.frobenius_norm_transpose]
          exact mul_le_mul_of_nonneg_right htB (norm_nonneg _))
      exact (norm_colStackMat_le _ _).trans (by linarith)
    have hLdiffT : ‖(LX - LY)ᵀ‖ ≤ (cC + cB) * ‖X - Y‖ := by
      rw [Matrix.frobenius_norm_transpose]; exact hLdiff
    have ht1 : ‖(LX - LY)ᵀ * W₁ * LX‖ ≤ K_L * K_inv * (cC + cB) * ‖X - Y‖ :=
      (hmul_le (LX - LY)ᵀ W₁ LX (by positivity) hKinv hLdiffT hW₁n hLX).trans_eq (by ring)
    have ht2 : ‖LYᵀ * (W₁ - W₂) * LX‖ ≤ K_L ^ 2 * K_diff * ‖X - Y‖ :=
      (hmul_le LYᵀ (W₁ - W₂) LX hKL_nn (by positivity) (by simpa using hLY) hWdiff hLX).trans_eq
        (by ring)
    have ht3 : ‖LYᵀ * W₂ * (LX - LY)‖ ≤ K_L * K_inv * (cC + cB) * ‖X - Y‖ :=
      (hmul_le LYᵀ W₂ (LX - LY) hKL_nn hKinv (by simpa using hLY) hW₂n hLdiff).trans_eq (by ring)
    have hlin_d : ‖(X - Y) * A + Aᵀ * (X - Y)‖ ≤ 2 * cA * ‖X - Y‖ := by
      have ha : ‖(X - Y) * A‖ ≤ cA * ‖X - Y‖ :=
        (Matrix.frobenius_norm_mul _ _).trans
          ((mul_le_mul_of_nonneg_left htA (norm_nonneg _)).trans_eq (mul_comm _ _))
      have hb : ‖Aᵀ * (X - Y)‖ ≤ cA * ‖X - Y‖ :=
        (Matrix.frobenius_norm_mul _ _).trans (by
          rw [Matrix.frobenius_norm_transpose]
          exact mul_le_mul_of_nonneg_right htA (norm_nonneg _))
      exact (norm_add_le _ _).trans (by linarith)
    have hg_diff : gX - gY = -(((X - Y) * A + Aᵀ * (X - Y)) -
        ((LX - LY)ᵀ * W₁ * LX + LYᵀ * (W₁ - W₂) * LX + LYᵀ * W₂ * (LX - LY))) := by
      dsimp only [gX, gY]; simp only [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.mul_assoc]; abel
    rw [hg_diff, norm_neg]
    exact (norm_sub_le _ _).trans ((add_le_add hlin_d
      (((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
        (add_le_add (add_le_add ht1 ht2) ht3))).trans_eq (by ring))

/-- **Global Backward Continuation of `IsForwardRiccati1Sol` under A Priori Bounds**
(`Corollary 3.2`, `lines 509–535` of `main.tex`). -/
theorem exists_isForwardRiccati1Sol_of_apriori {n m : ℕ} {T : ℝ≥0}
    {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m} {lam α₀ M₀ δ₀ : ℝ}
    (hc : IsBoundedCoeffs T c) (hw : IsBoundedSymmWeights T w) (hα₀ : 0 < α₀) (hM₀ : 0 ≤ M₀)
    (hδ₀ : 0 < δ₀)
    (hapriori : ∀ t₁ ∈ Icc (0 : ℝ) T, ∀ P : ℝ → Matrix (Fin n) (Fin n) ℝ,
      IsForwardRiccati1SolOn t₁ T c w lam P → ‖P t₁‖ ≤ M₀ ∧
        ∀ᵐ t ∂volume.restrict (Icc (max 0 (t₁ - δ₀)) t₁),
          ∀ x : EuclideanSpace ℝ (Fin (n + m)),
            α₀ * ‖x‖ ^ 2 ≤ ⟪matVecMul (forwardRiccatiBlockR1 w t (P t₁)) x, x⟫_ℝ) :
    ∃ PiMat : ℝ → Matrix (Fin n) (Fin n) ℝ, IsForwardRiccati1Sol T c w lam PiMat := by
  obtain ⟨cA, hcA0, hAe⟩ := hc.1.exists_ae_norm_le
  obtain ⟨cB, hcB0, hBe⟩ := hc.2.2.1.exists_ae_norm_le
  obtain ⟨cC, hcC0, hCe⟩ := hc.2.2.2.2.1.exists_ae_norm_le
  obtain ⟨cQ, _, hQe⟩ := hw.memDetLinfty_Q.exists_ae_norm_le
  obtain ⟨cS1, hcS10, hS1e⟩ := hw.memDetLinfty_S1.exists_ae_norm_le
  obtain ⟨cS2, hcS20, hS2e⟩ := hw.memDetLinfty_S2.exists_ae_norm_le
  let r₀ := min 1 (α₀ / 2); let M₁ : ℝ := M₀ + 1
  let K_inv : ℝ := Real.sqrt (n + m : ℕ) / (α₀ / 2)
  let K_L : ℝ := (cC + cB) * M₁ + cS1 + cS2
  let B_rhs0 : ℝ := 2 * cA * M₁ + cQ + K_L ^ 2 * K_inv
  let B_rhs : ℝ := B_rhs0 + r₀ / δ₀
  let L_lip : ℝ := 2 * cA + 2 * K_L * K_inv * (cC + cB) + K_L ^ 2 * K_inv ^ 2
  have hr₀_pos : 0 < r₀ := lt_min zero_lt_one (half_pos hα₀)
  have hB0_nn : 0 ≤ B_rhs0 := by positivity
  have hstep_δ : r₀ / (B_rhs + 1) ≤ δ₀ := by
    refine (div_le_iff₀ (by positivity : 0 < B_rhs + 1)).mpr ?_
    have h1 : r₀ / δ₀ ≤ B_rhs + 1 := by dsimp only [B_rhs]; linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hδ₀.le
    rwa [mul_div_cancel₀ _ hδ₀.ne'] at h2
  obtain ⟨PiMat, hAc, hSymm, hT, hUp, hDeriv⟩ := exists_symm_global_of_step_bounds (T := T)
    (r₀ := r₀) (B_rhs := B_rhs) (L_lip := L_lip) (f := fun t X ↦ forwardRiccati1RHS c w t X)
    (P_T := lam • 1)
    (Inv := fun a P ↦ IsUniformlyPosDefOnIcc a T (fun t ↦ forwardRiccatiBlockR1 w t (P t)))
    hr₀_pos (by positivity) (by positivity) (Matrix.isSymm_one.smul lam)
    (isUniformlyPosDefOnIcc_self _ _)
    fun {a b} P_prev ha0 hab hbT hba hP_ac hP_symm hP_T hP_up hP_deriv ↦ by
      have hsub : Icc a b ⊆ Icc (0 : ℝ) T := Icc_subset_Icc ha0 hbT
      have hsub_loc : Icc a b ⊆ Icc (max 0 (b - δ₀)) b := by
        have hba_δ : b - a ≤ δ₀ := hba.trans hstep_δ
        exact Icc_subset_Icc_left (max_le ha0 (by linarith))
      obtain ⟨hPb_norm, hPb_coerc⟩ := hapriori b ⟨ha0.trans hab, hbT⟩ P_prev
        ⟨hP_ac, hP_symm, hP_T, hP_up, hP_deriv⟩
      have hPb_coerc' : ∀ᵐ t ∂volume.restrict (Icc (max 0 (b - δ₀)) b),
          ∀ x : EuclideanSpace ℝ (Fin (n + m)), α₀ * ‖x‖ ^ 2 ≤
            ⟪matVecMul (symmBlockMat (w.R11 t + P_prev b) (w.R12 t) (w.R22 t)) x, x⟫_ℝ := by
        simpa only [forwardRiccatiBlockR1_eq] using hPb_coerc
      have hsplit_symm (t : ℝ) (Z : Matrix (Fin n) (Fin n) ℝ) :
          symmBlockMat (w.R11 t + Z) (w.R12 t) (w.R22 t) =
            symmBlockMat (w.R11 t + P_prev b) (w.R12 t) (w.R22 t) +
              blockInl n m * (Z - P_prev b) * (blockInl n m)ᵀ := by
        simp only [symmBlockMat_eq_sum, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub,
          Matrix.sub_mul]; abel
      refine ⟨fun X _ _ ↦ ?_, ?_, fun P_loc hPloc_ball hPloc_b ↦ ?_⟩
      · have hmul_sm {p q r : ℕ} {U : ℝ → Matrix (Fin p) (Fin q) ℝ}
            {V : ℝ → Matrix (Fin q) (Fin r) ℝ}
            (hU : StronglyMeasurable ((Icc (0 : ℝ) T).domRestrict U))
            (hV : StronglyMeasurable ((Icc (0 : ℝ) T).domRestrict V)) :
            StronglyMeasurable ((Icc (0 : ℝ) T).domRestrict (fun t ↦ U t * V t)) :=
          (continuous_fst.matrix_mul continuous_snd).comp_stronglyMeasurable (hU.prodMk hV)
        have hL_mem := memDetLinfty_forwardRiccatiColL1 hc hw (memDetLinfty_const T X)
        have hRi_sm := stronglyMeasurable_domRestrict_matrix_inv
          (memDetLinfty_forwardRiccatiBlockR1 hw (memDetLinfty_const T X)).1
        have hf_sm : StronglyMeasurable ((Icc (0 : ℝ) T).domRestrict
            (fun t ↦ forwardRiccati1RHS c w t X)) := by
          have heq : ((Icc (0 : ℝ) T).domRestrict (fun t ↦ forwardRiccati1RHS c w t X)) =
              ((Icc (0 : ℝ) T).domRestrict (fun t ↦ -(X * c.A t + (c.A t)ᵀ * X + w.Q t -
                (forwardRiccatiColL1 c w t X)ᵀ * (forwardRiccatiBlockR1 w t X)⁻¹ *
                  forwardRiccatiColL1 c w t X))) := by
            ext t i j; simp [forwardRiccati1RHS_def]
          rw [heq]
          exact (((((hmul_sm (memDetLinfty_const T X).1 hc.1.1).add
            (hmul_sm hc.1.transpose.1 (memDetLinfty_const T X).1)).add
            hw.memDetLinfty_Q.1).sub
            (hmul_sm (hmul_sm hL_mem.transpose.1 hRi_sm) hL_mem.1)).neg)
        have hae : AEStronglyMeasurable (Function.extend Subtype.val
            ((Icc (0 : ℝ) T).domRestrict (fun t ↦ forwardRiccati1RHS c w t X))
            (fun _ ↦ (0 : Matrix (Fin n) (Fin n) ℝ))) (volume.restrict (Icc (0 : ℝ) T)) :=
          ((MeasurableEmbedding.subtype_coe measurableSet_Icc).stronglyMeasurable_extend hf_sm
            stronglyMeasurable_const).aestronglyMeasurable
        have hae_T : AEStronglyMeasurable (fun t ↦ forwardRiccati1RHS c w t X)
            (volume.restrict (Icc (0 : ℝ) T)) := by
          refine hae.congr ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
          change Function.extend Subtype.val
            ((Icc (0 : ℝ) T).domRestrict (fun s ↦ forwardRiccati1RHS c w s X))
            (fun _ ↦ (0 : Matrix (Fin n) (Fin n) ℝ)) (Subtype.val (⟨t, ht⟩ : Icc (0 : ℝ) T)) = _
          rw [Subtype.coe_injective.extend_apply]; rfl
        exact hae_T.mono_set hsub
      · filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hAe,
          ae_restrict_of_ae_restrict_of_subset hsub hBe,
          ae_restrict_of_ae_restrict_of_subset hsub hCe,
          ae_restrict_of_ae_restrict_of_subset hsub hQe,
          ae_restrict_of_ae_restrict_of_subset hsub hw.ae_isSymm_Q,
          ae_restrict_of_ae_restrict_of_subset hsub hS1e,
          ae_restrict_of_ae_restrict_of_subset hsub hS2e,
          ae_restrict_of_ae_restrict_of_subset hsub hw.ae_isSymm_R11,
          ae_restrict_of_ae_restrict_of_subset hsub hw.ae_isSymm_R22,
          ae_restrict_of_ae_restrict_of_subset hsub_loc hPb_coerc']
          with t htA htB htC htQ htQs htS1 htS2 ht11 ht22 htCoerc X Y hXs hXd hYs hYd
        have hnorm {Z : Matrix (Fin n) (Fin n) ℝ} (hZd : ‖Z - P_prev b‖ ≤ r₀) : ‖Z‖ ≤ M₁ :=
          (show ‖Z‖ = ‖(Z - P_prev b) + P_prev b‖ by abel_nf).trans_le
            (((norm_add_le _ _).trans (add_le_add (hZd.trans (min_le_left _ _))
              hPb_norm)).trans_eq (by dsimp only [M₁]; ring))
        have hRinv {Z : Matrix (Fin n) (Fin n) ℝ} (hZs : Z.IsSymm) (hZd : ‖Z - P_prev b‖ ≤ r₀) :
            let RZ := forwardRiccatiBlockR1 w t Z
            RZ.IsSymm ∧ IsUnit RZ ∧ ‖RZ⁻¹‖ ≤ K_inv := by
          intro RZ; have hRZs : RZ.IsSymm := by
            rw [show RZ = _ from forwardRiccatiBlockR1_eq w t Z]
            exact symmBlockMat_isSymm_iff.mpr ⟨ht11.add hZs, ht22⟩
          have hinv := isUnit_and_inv_norm_le_of_coercive (half_pos hα₀) hRZs fun x ↦ by
            rw [show RZ = _ from forwardRiccatiBlockR1_eq w t Z, hsplit_symm]
            exact inner_blockInl_perturbation_ge htCoerc (hZd.trans (min_le_right _ _)) x
          exact ⟨hRZs, hinv.1, by simpa [K_inv, Nat.cast_add] using hinv.2⟩
        obtain ⟨hRXs, hRXu, hRXi⟩ := hRinv hXs hXd; obtain ⟨_, hRYu, hRYi⟩ := hRinv hYs hYd
        have hRdiff : ‖(forwardRiccatiBlockR1 w t X)⁻¹ - (forwardRiccatiBlockR1 w t Y)⁻¹‖ ≤
            K_inv ^ 2 * ‖X - Y‖ := by
          have hsubR : forwardRiccatiBlockR1 w t X - forwardRiccatiBlockR1 w t Y =
              blockInl n m * (X - Y) * (blockInl n m)ᵀ := by
            simp only [forwardRiccatiBlockR1_eq, symmBlockMat_eq_sum, Matrix.mul_add,
              Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul]; abel
          exact (norm_inv_sub_inv_le hRXu hRYu hRXi hRYi).trans
            (mul_le_mul_of_nonneg_left (hsubR ▸ norm_symmBlockMat_inl_le (X - Y)) (sq_nonneg _))
        have hric := riccatiForm_symm_norm_sub_le hcA0 hcB0 hcC0 hcS10 hcS20 (by positivity)
          (by positivity) (sq_nonneg _) htA htB htC htQ htQs htS1 htS2 hXs (hnorm hXd)
          (hnorm hYd) (by rw [Matrix.IsSymm, symm_inv_transpose hRXs]) hRXi hRYi hRdiff
        rw [forwardRiccati1RHS_def, forwardRiccati1RHS_def, forwardRiccatiColL1_eq,
          forwardRiccatiColL1_eq]
        exact ⟨hric.1, hric.2.1.trans (le_add_of_nonneg_right (by positivity)), hric.2.2⟩
      · set P_new := fun t ↦ if t ≤ b then P_loc t else P_prev t
        have hgl_left : ∀ t ∈ Icc a b, P_new t = P_loc t := fun t ht ↦ by simp [P_new, ht.2]
        have hgl_right : ∀ t ∈ Icc b T, P_new t = P_prev t := fun t ht ↦ by
          dsimp only [P_new]
          split_ifs with htb
          · rw [le_antisymm htb ht.1, hPloc_b]
          · rfl
        have hup_loc : IsUniformlyPosDefOnIcc a b (fun t ↦ forwardRiccatiBlockR1 w t (P_new t)) :=
          ⟨by filter_upwards [ae_restrict_mem measurableSet_Icc,
                ae_restrict_of_ae_restrict_of_subset hsub hw.ae_isSymm_R11,
                ae_restrict_of_ae_restrict_of_subset hsub hw.ae_isSymm_R22] with t ht h11 h22
              rw [hgl_left t ht, forwardRiccatiBlockR1_eq]
              exact symmBlockMat_isSymm_iff.mpr ⟨h11.add (hPloc_ball t ht).1, h22⟩,
            α₀ / 2, half_pos hα₀, by
              filter_upwards [ae_restrict_mem measurableSet_Icc,
                ae_restrict_of_ae_restrict_of_subset hsub_loc hPb_coerc'] with t ht htC x
              rw [hgl_left t ht, forwardRiccatiBlockR1_eq, hsplit_symm]
              exact inner_blockInl_perturbation_ge htC
                ((hPloc_ball t ht).2.trans (min_le_right _ _)) x⟩
        have hup_prev : IsUniformlyPosDefOnIcc b T
            (fun t ↦ forwardRiccatiBlockR1 w t (P_new t)) := by
          obtain ⟨hS₂, α₂, hα₂, hq₂⟩ := hP_up; refine ⟨?_, α₂, hα₂, ?_⟩
          · filter_upwards [ae_restrict_mem measurableSet_Icc, hS₂] with t ht hSt
            rwa [hgl_right t ht]
          · filter_upwards [ae_restrict_mem measurableSet_Icc, hq₂] with t ht hqt x
            rw [hgl_right t ht]; exact hqt x
        exact isUniformlyPosDefOnIcc_glue hab hbT hup_loc hup_prev
  exact ⟨PiMat, hAc, hSymm, hT, hUp, hDeriv⟩

/-- **Global Backward Continuation of `IsForwardRiccati2Sol` under A Priori Norm Bound**
(`Corollary 3.2`, `lines 520–535` of `main.tex`). -/
theorem exists_isForwardRiccati2Sol_of_apriori {n m : ℕ} {T : ℝ≥0}
    {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m} {lam MTilde₀ : ℝ}
    {PiMat : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hc : IsBoundedCoeffs T c) (hw : IsBoundedSymmWeights T w) (hPi : MemDetLinfty T PiMat)
    (hR2 : IsUniformlyPosDefOn T (fun t ↦ forwardRiccatiBlockR2 w t (PiMat t))) (hM₀ : 0 ≤ MTilde₀)
    (hapriori : ∀ t₁ ∈ Icc (0 : ℝ) T, ∀ PTilde : ℝ → Matrix (Fin n) (Fin n) ℝ,
      IsForwardRiccati2SolOn t₁ T c w lam PiMat PTilde → ‖PTilde t₁‖ ≤ MTilde₀) :
    ∃ PiTilde : ℝ → Matrix (Fin n) (Fin n) ℝ, IsForwardRiccati2Sol T c w lam PiMat PiTilde := by
  let RTilde := fun t ↦ forwardRiccatiBlockR2 w t (PiMat t)
  have hRTi_mem := hR2.memDetLinfty_inv (memDetLinfty_forwardRiccatiBlockR2 hw hPi)
  obtain ⟨cA, hcA0, hAe⟩ := hc.memDetLinfty_ATilde.exists_ae_norm_le
  obtain ⟨cB, hcB0, hBe⟩ := hc.memDetLinfty_BTilde.exists_ae_norm_le
  obtain ⟨cC, hcC0, hCe⟩ := hc.memDetLinfty_CTilde.exists_ae_norm_le
  obtain ⟨cQ, _, hQe⟩ := hw.memDetLinfty_QTilde.exists_ae_norm_le
  obtain ⟨cS1, hcS10, hS1e⟩ := hw.memDetLinfty_S1Tilde.exists_ae_norm_le
  obtain ⟨cS2, hcS20, hS2e⟩ := hw.memDetLinfty_S2Tilde.exists_ae_norm_le
  obtain ⟨cRi, hcRi0, hRie⟩ := hRTi_mem.exists_ae_norm_le
  let M₁ : ℝ := MTilde₀ + 1; let K_L : ℝ := (cC + cB) * M₁ + cS1 + cS2
  have hup_sub {a : ℝ} (ha0 : 0 ≤ a) : IsUniformlyPosDefOnIcc a T RTilde := by
    obtain ⟨hS, α, hα, hq⟩ := hR2
    have hsub : Icc a (T : ℝ) ⊆ Icc (0 : ℝ) T := Icc_subset_Icc_left ha0
    exact ⟨ae_restrict_of_ae_restrict_of_subset hsub hS, α, hα,
      ae_restrict_of_ae_restrict_of_subset hsub hq⟩
  obtain ⟨PiTilde, hAc, hSymm, hT, _, hDeriv⟩ := exists_symm_global_of_step_bounds (T := T)
    (r₀ := 1) (B_rhs := 2 * cA * M₁ + cQ + K_L ^ 2 * cRi)
    (L_lip := 2 * cA + 2 * K_L * cRi * (cC + cB) + K_L ^ 2 * 0)
    (f := fun t X ↦ forwardRiccati2RHS c w t (PiMat t) X) (P_T := lam • 1)
    (Inv := fun _ _ ↦ True) zero_lt_one (by positivity) (by positivity)
    (Matrix.isSymm_one.smul lam) trivial
    fun {a b} P_prev ha0 hab hbT _ hP_ac hP_symm hP_T _ hP_deriv ↦ by
      have hsub : Icc a b ⊆ Icc (0 : ℝ) T := Icc_subset_Icc ha0 hbT
      have hPb_norm := hapriori b ⟨ha0.trans hab, hbT⟩ P_prev
        ⟨hP_ac, hP_symm, hP_T, hup_sub (ha0.trans hab), hP_deriv⟩
      refine ⟨fun X _ _ ↦ ?_, ?_, fun _ _ _ ↦ trivial⟩
      · have hL_mem := memDetLinfty_forwardRiccatiColL2 hc hw (memDetLinfty_const T X)
        have hf_mem : MemDetLinfty T (fun t ↦ forwardRiccati2RHS c w t (PiMat t) X) := by
          rw [show (fun t ↦ forwardRiccati2RHS c w t (PiMat t) X) = fun t ↦
            -(X * c.ATilde t + (c.ATilde t)ᵀ * X + w.QTilde t - (forwardRiccatiColL2 c w t X)ᵀ *
              (RTilde t)⁻¹ * forwardRiccatiColL2 c w t X)
            from funext fun t ↦ forwardRiccati2RHS_def c w t (PiMat t) X]
          exact ((((memDetLinfty_const T X).mul hc.memDetLinfty_ATilde).add
            (hc.memDetLinfty_ATilde.transpose.mul (memDetLinfty_const T X))).add
              hw.memDetLinfty_QTilde |>.sub ((hL_mem.transpose.mul hRTi_mem).mul hL_mem)).neg
        exact hf_mem.2.aestronglyMeasurable.mono_set hsub
      · filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hAe,
          ae_restrict_of_ae_restrict_of_subset hsub hBe,
          ae_restrict_of_ae_restrict_of_subset hsub hCe,
          ae_restrict_of_ae_restrict_of_subset hsub hQe,
          ae_restrict_of_ae_restrict_of_subset hsub hw.ae_isSymm_QTilde,
          ae_restrict_of_ae_restrict_of_subset hsub hS1e,
          ae_restrict_of_ae_restrict_of_subset hsub hS2e,
          ae_restrict_of_ae_restrict_of_subset hsub hRie,
          ae_restrict_of_ae_restrict_of_subset hsub hR2.1]
          with t htA htB htC htQ htQs htS1 htS2 htRi htRs X Y hXs hXd _ hYd
        have hnorm {Z : Matrix (Fin n) (Fin n) ℝ} (hZd : ‖Z - P_prev b‖ ≤ 1) : ‖Z‖ ≤ M₁ :=
          (show ‖Z‖ = ‖(Z - P_prev b) + P_prev b‖ by abel_nf).trans_le
            (((norm_add_le _ _).trans (add_le_add hZd hPb_norm)).trans_eq
              (by dsimp only [M₁]; ring))
        simpa only [forwardRiccati2RHS_def, forwardRiccatiColL2_eq] using
          riccatiForm_symm_norm_sub_le hcA0 hcB0 hcC0 hcS10 hcS20 (by positivity) hcRi0 le_rfl
            htA htB htC htQ htQs htS1 htS2 hXs (hnorm hXd) (hnorm hYd)
            (by rw [Matrix.IsSymm, symm_inv_transpose htRs]) htRi htRi
            (by simp only [sub_self, norm_zero, zero_mul, le_rfl])
  exact ⟨PiTilde, hAc, hSymm, hT, hR2, hDeriv⟩

/-- **Coupled Global Backward Continuation of `(IsForwardRiccati1Sol, IsForwardRiccati2Sol)`**
(`Corollary 3.2`, `lines 509–535` of `main.tex`). -/
theorem exists_isForwardRiccatiSol_of_apriori {n m : ℕ} {T : ℝ≥0}
    {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m} {lam α₀ M₀ δ₀ MTilde₀ : ℝ}
    (hc : IsBoundedCoeffs T c) (hw : IsBoundedSymmWeights T w) (hα₀ : 0 < α₀) (hM₀ : 0 ≤ M₀)
    (hδ₀ : 0 < δ₀) (hMTilde₀ : 0 ≤ MTilde₀)
    (hapriori1 : ∀ t₁ ∈ Icc (0 : ℝ) T, ∀ P : ℝ → Matrix (Fin n) (Fin n) ℝ,
      IsForwardRiccati1SolOn t₁ T c w lam P → ‖P t₁‖ ≤ M₀ ∧
        ∀ᵐ t ∂volume.restrict (Icc (max 0 (t₁ - δ₀)) t₁),
          ∀ x : EuclideanSpace ℝ (Fin (n + m)),
            α₀ * ‖x‖ ^ 2 ≤ ⟪matVecMul (forwardRiccatiBlockR1 w t (P t₁)) x, x⟫_ℝ)
    (hR2_of_sol1 : ∀ PiMat : ℝ → Matrix (Fin n) (Fin n) ℝ,
      IsForwardRiccati1Sol T c w lam PiMat →
        IsUniformlyPosDefOn T (fun t ↦ forwardRiccatiBlockR2 w t (PiMat t)))
    (hapriori2 : ∀ PiMat : ℝ → Matrix (Fin n) (Fin n) ℝ,
      IsForwardRiccati1Sol T c w lam PiMat → ∀ t₁ ∈ Icc (0 : ℝ) T,
        ∀ PTilde : ℝ → Matrix (Fin n) (Fin n) ℝ,
          IsForwardRiccati2SolOn t₁ T c w lam PiMat PTilde → ‖PTilde t₁‖ ≤ MTilde₀) :
    ∃ PiMat PiTilde : ℝ → Matrix (Fin n) (Fin n) ℝ,
      IsForwardRiccati1Sol T c w lam PiMat ∧ IsForwardRiccati2Sol T c w lam PiMat PiTilde := by
  obtain ⟨PiMat, hPiMat⟩ := exists_isForwardRiccati1Sol_of_apriori hc hw hα₀ hM₀ hδ₀ hapriori1
  obtain ⟨PiTilde, hPiTilde⟩ := exists_isForwardRiccati2Sol_of_apriori hc hw
    hPiMat.memDetLinfty (hR2_of_sol1 PiMat hPiMat) hMTilde₀ (hapriori2 PiMat hPiMat)
  exact ⟨PiMat, PiTilde, hPiMat, hPiTilde⟩

end BackwardRiccatiContinuation

end Papers.arxiv_2412_20650

end
