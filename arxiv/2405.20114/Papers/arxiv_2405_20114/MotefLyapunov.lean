module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rustem Islamov, Yuan Gao, Sebastian U.
   Stich, "Towards Faster Decentralized Stochastic Optimization with Communication Compression",
   arXiv:2405.20114 (v1), https://arxiv.org/abs/2405.20114. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_20114.Defs
public import Papers.arxiv_2405_20114.Compressors
public import Papers.arxiv_2405_20114.Algorithms
public import Papers.arxiv_2405_20114.Oracles
public import Papers.arxiv_2405_20114.TrackingDescent
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# `MoTEF` Momentum Error Bounds and Lyapunov Descent

Formalization in Lean with standard Lean axioms of the `MoTEF` momentum error descent lemmas,
momentum displacement bound, Lyapunov functional and absolute constants, general linear-system
Lyapunov descent step, verbatim Lemma 1, and tightened
consensus descent from Appendix B.1.1 of `arXiv:2405.20114v1`.

## Main declarations

* `Papers.arxiv_2405_20114.descent_hatG_motef`: Lemma 8,
  one-step descent on `hatG_err`.
* `Papers.arxiv_2405_20114.descent_tildeG_motef`: Lemma 9,
  one-step descent on `tildeG_err`.
* `Papers.arxiv_2405_20114.motef_M_sub_decomp`,
  `Papers.arxiv_2405_20114.integral_norm_motef_M_sub_sq_le`: orthogonal decomposition and
  Lemma 15 bound on `𝔼[‖M^{t+1} - M^t‖_F^2]`.
* `Papers.arxiv_2405_20114.motefLyapunov`, `Papers.arxiv_2405_20114.motefConstCLmb`–
  `Papers.arxiv_2405_20114.motefConstC7`, `Papers.arxiv_2405_20114.motefStdLyapunov`:
  `MoTEF` Lyapunov functional and explicit rational constants.
* `Papers.arxiv_2405_20114.motefLyapunov_step_le`: general linear-system one-step inequality
  for `MoTEF`.
* `Papers.arxiv_2405_20114.descent_motefStdLyapunov_consensus`,
  `Papers.arxiv_2405_20114.descent_motefStdLyapunov`: Appendix B.1.1 tightened consensus
  descent and verbatim Lemma 1.

## Source correspondence

* Section 3.2 (`\label{lem:descent_lyapunov_beerm}`, lines 304–345): `motefLyapunov`,
  `motefStdLyapunov`, `descent_motefStdLyapunov`.
* Appendix B:
  * Lemma 8 (`\label{lem:descent_Gt_hat}`, lines 778–795): `descent_hatG_motef`.
  * Lemma 9 (`\label{lem:descent_Gt_tilde}`, lines 797–823): `descent_tildeG_motef`.
  * Lemma 15 (`\label{lem:mom_bound}`, lines 903–917): `integral_norm_motef_M_sub_sq_le`.
  * Linear system and constants (`\label{eq:beerm_absolute_constants}`, lines 943–1139):
    `motefConstCLmb`–`motefConstC6`, `motefLyapunov_step_le`, `descent_motefStdLyapunov`.
  * Appendix B.1.1 (lines 1202–1215): `motefConstC7`, `descent_motefStdLyapunov_consensus`.

## Formalization Notes

None in the main statements of this module (lines 980 and 1028 print `6 λ^2 / α` instead of
`12 λ^2 / α` in the `Ω_2` row, and lines 1001 and 1053 print `36 η^2 γ L^2 n / ρ` instead of
`36 η^2 λ^2 L^2 n / (γ ρ)` in the `Ω_4` row; `motefLyapunov_step_le` uses the exact derived
coefficients, and all 7 column inequalities of `\label{eq:beerm_absolute_constants}` hold).
-/

public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius RealInnerProductSpace

namespace Papers.arxiv_2405_20114

section Helpers

variable {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω]

private lemma memLp_two_integrable_norm_sq {E : Type*} [NormedAddCommGroup E]
    {μ : Measure Ω} {f : Ω → E} (hf : MemLp f 2 μ) :
    Integrable (fun ω ↦ ‖f ω‖ ^ 2) μ :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf

private lemma memLp_two_integrable_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : Measure Ω} {f g : Ω → E}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun ω ↦ ⟪f ω, g ω⟫_ℝ) μ := by
  have h_eq : (fun ω ↦ ⟪f ω, g ω⟫_ℝ) =
      fun ω ↦ (2 : ℝ)⁻¹ * (‖f ω + g ω‖ ^ 2 - ‖f ω‖ ^ 2 - ‖g ω‖ ^ 2) := by
    ext ω; linarith [norm_add_sq_real (f ω) (g ω)]
  rw [h_eq]
  exact (((memLp_two_integrable_norm_sq (hf.add hg)).sub
    (memLp_two_integrable_norm_sq hf)).sub (memLp_two_integrable_norm_sq hg)).const_mul _

private lemma integral_norm_add_sq_eq_of_inner_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : Measure Ω} {A B : Ω → E}
    (hA : MemLp A 2 μ) (hB : MemLp B 2 μ) (hortho : (∫ ω, ⟪A ω, B ω⟫_ℝ ∂μ) = 0) :
    (∫ ω, ‖A ω + B ω‖ ^ 2 ∂μ) = (∫ ω, ‖A ω‖ ^ 2 ∂μ) + ∫ ω, ‖B ω‖ ^ 2 ∂μ := by
  have hA2 : Integrable (fun ω ↦ ‖A ω‖ ^ 2) μ := memLp_two_integrable_norm_sq hA
  have hB2 : Integrable (fun ω ↦ ‖B ω‖ ^ 2) μ := memLp_two_integrable_norm_sq hB
  have hAB : Integrable (fun ω ↦ 2 * ⟪A ω, B ω⟫_ℝ) μ :=
    (memLp_two_integrable_inner hA hB).const_mul 2
  have hA2AB : Integrable (fun ω ↦ ‖A ω‖ ^ 2 + 2 * ⟪A ω, B ω⟫_ℝ) μ := hA2.add hAB
  have hpt (ω : Ω) : ‖A ω + B ω‖ ^ 2 = (‖A ω‖ ^ 2 + 2 * ⟪A ω, B ω⟫_ℝ) + ‖B ω‖ ^ 2 :=
    norm_add_sq_real (A ω) (B ω)
  simp_rw [hpt]
  rw [integral_add hA2AB hB2, integral_add hA2 hAB, integral_const_mul, hortho, mul_zero,
    add_zero]

private lemma one_sub_sq_mul_norm_add_sq_le {E : Type*} [SeminormedAddCommGroup E]
    {lmb : ℝ} (hl₀ : 0 < lmb) (hl₁ : lmb ≤ 1) (a b : E) :
    (1 - lmb) ^ 2 * ‖a + b‖ ^ 2 ≤
      (1 - lmb) * ‖a‖ ^ 2 + ((1 - lmb) ^ 2 / lmb) * ‖b‖ ^ 2 := by
  have h1 : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  have hmul : (1 - lmb) ^ 2 * ‖a + b‖ ^ 2 ≤ (1 - lmb) ^ 2 * (‖a‖ + ‖b‖) ^ 2 :=
    mul_le_mul_of_nonneg_left h1 (sq_nonneg (1 - lmb))
  have hsq : 0 ≤ (1 - lmb) * (lmb * ‖a‖ - (1 - lmb) * ‖b‖) ^ 2 :=
    mul_nonneg (sub_nonneg.2 hl₁) (sq_nonneg _)
  have hid :
      lmb * ((1 - lmb) * ‖a‖ ^ 2 + ((1 - lmb) ^ 2 / lmb) * ‖b‖ ^ 2 -
        (1 - lmb) ^ 2 * (‖a‖ + ‖b‖) ^ 2) =
        (1 - lmb) * (lmb * ‖a‖ - (1 - lmb) * ‖b‖) ^ 2 := by
    field_simp [hl₀.ne']
    ring
  rw [← hid] at hsq
  have hnonneg :
      0 ≤ (1 - lmb) * ‖a‖ ^ 2 + ((1 - lmb) ^ 2 / lmb) * ‖b‖ ^ 2 -
        (1 - lmb) ^ 2 * (‖a‖ + ‖b‖) ^ 2 :=
    nonneg_of_mul_nonneg_right hsq hl₀
  linarith

private lemma frobenius_inner_smul_right (r : ℝ) (A B : Matrix (Fin d) (Fin n) ℝ) :
    ⟪A, r • B⟫_ℝ = r * ⟪A, B⟫_ℝ := by
  simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma integral_one_sub_smul_add_sq_le {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [SeminormedAddCommGroup F] {μ : Measure Ω} {lmb c : ℝ}
    (hl₀ : 0 < lmb) (hl₁ : lmb ≤ 1) {U V : Ω → E} {X : Ω → F}
    (hUV : Integrable (fun ω ↦ ‖(1 - lmb) • (U ω + V ω)‖ ^ 2) μ)
    (hU : Integrable (fun ω ↦ ‖U ω‖ ^ 2) μ) (hX : Integrable (fun ω ↦ ‖X ω‖ ^ 2) μ)
    (hVX : ∀ ω, ‖V ω‖ ^ 2 ≤ c * ‖X ω‖ ^ 2) :
    (∫ ω, ‖(1 - lmb) • (U ω + V ω)‖ ^ 2 ∂μ) ≤
      (1 - lmb) * (∫ ω, ‖U ω‖ ^ 2 ∂μ) + ((1 - lmb) ^ 2 * c / lmb) * ∫ ω, ‖X ω‖ ^ 2 ∂μ := by
  have hpt (ω : Ω) :
      ‖(1 - lmb) • (U ω + V ω)‖ ^ 2 ≤
        (1 - lmb) * ‖U ω‖ ^ 2 + ((1 - lmb) ^ 2 * c / lmb) * ‖X ω‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hq := one_sub_sq_mul_norm_add_sq_le hl₀ hl₁ (U ω) (V ω)
    have hmul := mul_le_mul_of_nonneg_left (hVX ω) (div_nonneg (sq_nonneg (1 - lmb)) hl₀.le)
    linarith [show ((1 - lmb) ^ 2 / lmb) * (c * ‖X ω‖ ^ 2) =
        ((1 - lmb) ^ 2 * c / lmb) * ‖X ω‖ ^ 2 by ring]
  have hi_u : Integrable (fun ω ↦ (1 - lmb) * ‖U ω‖ ^ 2) μ := hU.const_mul _
  have hi_x : Integrable (fun ω ↦ ((1 - lmb) ^ 2 * c / lmb) * ‖X ω‖ ^ 2) μ := hX.const_mul _
  have hi_ux : Integrable (fun ω ↦ (1 - lmb) * ‖U ω‖ ^ 2 +
      ((1 - lmb) ^ 2 * c / lmb) * ‖X ω‖ ^ 2) μ := hi_u.add hi_x
  have hint := integral_mono hUV hi_ux hpt
  rwa [integral_add hi_u hi_x, integral_const_mul, integral_const_mul] at hint

end Helpers

/-! ### Lemmas 8, 9, and 15: `MoTEF` momentum error descent and displacement bound -/

section MomentumBounds

variable {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω]

omit [MeasurableSpace Ω] in
/-- Orthogonal deterministic/noise decomposition of the `MoTEF` momentum increment
`M^{t+1} - M^t`. -/
theorem motef_M_sub_decomp
    (gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (γ η lmb : ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (Ch Cg g : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (s₀ : Ω → MotefState d n) (t : ℕ) (ω : Ω) :
    let S := motefIter γ η lmb W Ch Cg g s₀
    (S (t + 1) ω).M - (S t ω).M =
      lmb • (gradMatrix gradF (S (t + 1) ω).X - (S t ω).M) +
        lmb • (stochGradMatrix (g t) ω (S (t + 1) ω).X - gradMatrix gradF (S (t + 1) ω).X) := by
  dsimp only
  rw [motefIter_succ, motefStep_def, trackingStep_M, trackingStep_X,
    sub_smul, one_smul, smul_sub, smul_sub]
  abel

private lemma motefIter_X_succ_memLp_and_history {μ : Measure Ω}
    (γ η lmb : ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (Ch Cg g : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (s₀ : Ω → MotefState d n) (t : ℕ)
    (hS_t : StateMemLp (motefIter γ η lmb W Ch Cg g s₀ t) μ) :
    DependsOnHistory s₀ Ch Cg g t (motefIter γ η lmb W Ch Cg g s₀ t) ∧
      MatrixMemLp (fun ω ↦ (motefIter γ η lmb W Ch Cg g s₀ (t + 1) ω).X) μ ∧
      DependsOnHistory s₀ Ch Cg g t
        (fun ω ↦ (motefIter γ η lmb W Ch Cg g s₀ (t + 1) ω).X) := by
  have hdS := dependsOnHistory_motefIter γ η lmb W Ch Cg g s₀ t
  have hX'_eq (ω : Ω) : (motefIter γ η lmb W Ch Cg g s₀ (t + 1) ω).X =
      nextX γ η W (motefIter γ η lmb W Ch Cg g s₀ t ω) := by
    simp only [motefIter_succ, motefStep_def, trackingStep_X]
  refine ⟨hdS, ?_, ?_⟩
  · simp_rw [hX'_eq]; exact hS_t.nextX γ η W
  · simp_rw [hX'_eq]; exact hdS.comp (nextX γ η W)

/-- Lemma 8 (`\label{lem:descent_Gt_hat}`, lines 778–795): one-step descent of the column-sum
momentum error `Ĝ^t` for `MoTEF`. -/
theorem descent_hatG_motef {μ : Measure Ω} [IsFiniteMeasure μ]
    {L σ γ η lmb : ℝ} (hl₀ : 0 < lmb) (hl₁ : lmb ≤ 1)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hL : IsLocalSmooth L f gradF)
    {W : Matrix (Fin n) (Fin n) ℝ}
    {Ch Cg g : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {s₀ : Ω → MotefState d n}
    (hG : IsAdaptedStochasticGradOracle gradF s₀ Ch Cg g μ σ)
    (t : ℕ) (hS_t : StateMemLp (motefIter γ η lmb W Ch Cg g s₀ t) μ) :
    hatG_err gradF μ (motefIter γ η lmb W Ch Cg g s₀) (t + 1) ≤
      (1 - lmb) * hatG_err gradF μ (motefIter γ η lmb W Ch Cg g s₀) t +
        ((1 - lmb) ^ 2 * (n : ℝ) * L ^ 2 / lmb) *
          (∫ ω, ‖(motefIter γ η lmb W Ch Cg g s₀ (t + 1) ω).X -
            (motefIter γ η lmb W Ch Cg g s₀ t ω).X‖ ^ 2 ∂μ) +
        lmb ^ 2 * (n : ℝ) * σ ^ 2 := by
  let S := motefIter γ η lmb W Ch Cg g s₀
  obtain ⟨hdS, hX', hdX'⟩ := motefIter_X_succ_memLp_and_history γ η lmb W Ch Cg g s₀ t hS_t
  let Amat : Ω → Matrix (Fin d) (Fin n) ℝ := fun ω ↦
    (1 - lmb) • (gradMatrix gradF (S (t + 1) ω).X - (S t ω).M)
  have hAmat : MatrixMemLp Amat μ :=
    ((hL.matrixMemLp_gradMatrix hX').sub hS_t.M).smul (1 - lmb)
  have hdAmat : DependsOnHistory s₀ Ch Cg g t Amat :=
    (hdX'.comp (gradMatrix gradF)).comp₂ (hdS.comp MotefState.M)
      (fun A B ↦ (1 - lmb) • (A - B))
  let U : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
    sumCols (gradMatrix gradF (S t ω).X) - sumCols (S t ω).M
  let V : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
    sumCols (gradMatrix gradF (S (t + 1) ω).X) - sumCols (gradMatrix gradF (S t ω).X)
  let A : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ (1 - lmb) • (U ω + V ω)
  let B : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
    (-lmb) • sumCols (stochGradMatrix (g t) ω (S (t + 1) ω).X -
      gradMatrix gradF (S (t + 1) ω).X)
  have hA_eq (ω : Ω) : A ω = sumCols (Amat ω) := by
    simp only [A, Amat, U, V, sumCols_smul, sumCols_sub]; congr 1; abel
  have hA_fn : A = fun ω ↦ sumCols (Amat ω) := funext hA_eq
  have hA_mem : MemLp A 2 μ := by rw [hA_fn]; exact hAmat.sumCols
  have hnoise_mem :
      MatrixMemLp (fun ω ↦ stochGradMatrix (g t) ω (S (t + 1) ω).X -
        gradMatrix gradF (S (t + 1) ω).X) μ :=
    (hG.matrixMemLp_stochGradMatrix t hX' hdX').sub (hG.matrixMemLp_gradMatrix t hX' hdX')
  have hhortho_eq (ω : Ω) : ⟪A ω, B ω⟫_ℝ =
      (-lmb) * ⟪sumCols (Amat ω),
        sumCols (stochGradMatrix (g t) ω (S (t + 1) ω).X -
          gradMatrix gradF (S (t + 1) ω).X)⟫_ℝ := by
    rw [hA_eq ω]; dsimp only [B]; rw [real_inner_smul_right]
  have hortho : (∫ ω, ⟪A ω, B ω⟫_ℝ ∂μ) = 0 := by
    simp_rw [hhortho_eq]
    rw [integral_const_mul,
      hG.integral_inner_sumCols_stochGradMatrix_sub_eq_zero t hX' hAmat hdX' hdAmat, mul_zero]
  have hsplit (ω : Ω) :
      sumCols (gradMatrix gradF (S (t + 1) ω).X) - sumCols (S (t + 1) ω).M = A ω + B ω := by
    have hM_eq : (S (t + 1) ω).M =
        (1 - lmb) • (S t ω).M + lmb • stochGradMatrix (g t) ω (S (t + 1) ω).X := by
      simp only [S, motefIter_succ, motefStep_def, trackingStep_M, trackingStep_X]
    rw [hA_eq ω]
    simp only [Amat, B, hM_eq, sumCols_sub, sumCols_smul, sumCols_add, sub_smul, one_smul,
      neg_smul, smul_sub]
    abel
  have hpyth : hatG_err gradF μ S (t + 1) = (∫ ω, ‖A ω‖ ^ 2 ∂μ) + ∫ ω, ‖B ω‖ ^ 2 ∂μ := by
    rw [hatG_err_def]; simp_rw [hsplit]
    exact integral_norm_add_sq_eq_of_inner_zero
      hA_mem (hnoise_mem.sumCols.const_smul (-lmb)) hortho
  have hB_le : (∫ ω, ‖B ω‖ ^ 2 ∂μ) ≤ lmb ^ 2 * (n : ℝ) * σ ^ 2 := by
    have hB_pt (ω : Ω) : ‖B ω‖ ^ 2 =
        lmb ^ 2 * ‖sumCols (stochGradMatrix (g t) ω (S (t + 1) ω).X -
          gradMatrix gradF (S (t + 1) ω).X)‖ ^ 2 := by
      simp only [B, norm_smul, Real.norm_eq_abs, abs_neg, mul_pow, sq_abs]
    simp_rw [hB_pt]; rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left
      (hG.integral_norm_sumCols_stochGradMatrix_sub_sq_le t hX' hdX') (sq_nonneg lmb)).trans_eq
      (by ring)
  have hA_le := integral_one_sub_smul_add_sq_le hl₀ hl₁
    (memLp_two_integrable_norm_sq hA_mem)
    (memLp_two_integrable_norm_sq ((hL.matrixMemLp_gradMatrix hS_t.X).sumCols.sub hS_t.M.sumCols))
    (hX'.sub hS_t.X).integrable_frobenius_norm_sq
    (fun ω ↦ hL.norm_sumCols_gradMatrix_sub_sq_le (S (t + 1) ω).X (S t ω).X)
  have heq : (1 - lmb) ^ 2 * ((n : ℝ) * L ^ 2) / lmb =
      (1 - lmb) ^ 2 * (n : ℝ) * L ^ 2 / lmb := by ring
  rw [← hatG_err_def, heq] at hA_le
  dsimp only [A, S] at hpyth hA_le ⊢
  linarith only [hpyth, hA_le, hB_le]

/-- Lemma 9 (`\label{lem:descent_Gt_tilde}`, lines 797–823): one-step descent of the Frobenius
momentum error `G̃^t` for `MoTEF`. -/
theorem descent_tildeG_motef {μ : Measure Ω} [IsFiniteMeasure μ]
    {L σ γ η lmb : ℝ} (hl₀ : 0 < lmb) (hl₁ : lmb ≤ 1)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hL : IsLocalSmooth L f gradF)
    {W : Matrix (Fin n) (Fin n) ℝ}
    {Ch Cg g : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {s₀ : Ω → MotefState d n}
    (hG : IsAdaptedStochasticGradOracle gradF s₀ Ch Cg g μ σ)
    (t : ℕ) (hS_t : StateMemLp (motefIter γ η lmb W Ch Cg g s₀ t) μ) :
    tildeG_err gradF μ (motefIter γ η lmb W Ch Cg g s₀) (t + 1) ≤
      (1 - lmb) * tildeG_err gradF μ (motefIter γ η lmb W Ch Cg g s₀) t +
        ((1 - lmb) ^ 2 * L ^ 2 / lmb) *
          (∫ ω, ‖(motefIter γ η lmb W Ch Cg g s₀ (t + 1) ω).X -
            (motefIter γ η lmb W Ch Cg g s₀ t ω).X‖ ^ 2 ∂μ) +
        lmb ^ 2 * (n : ℝ) * σ ^ 2 := by
  let S := motefIter γ η lmb W Ch Cg g s₀
  obtain ⟨hdS, hX', hdX'⟩ := motefIter_X_succ_memLp_and_history γ η lmb W Ch Cg g s₀ t hS_t
  let U : Ω → Matrix (Fin d) (Fin n) ℝ := fun ω ↦ gradMatrix gradF (S t ω).X - (S t ω).M
  let V : Ω → Matrix (Fin d) (Fin n) ℝ := fun ω ↦
    gradMatrix gradF (S (t + 1) ω).X - gradMatrix gradF (S t ω).X
  let A : Ω → Matrix (Fin d) (Fin n) ℝ := fun ω ↦ (1 - lmb) • (U ω + V ω)
  let B : Ω → Matrix (Fin d) (Fin n) ℝ := fun ω ↦
    (-lmb) • (stochGradMatrix (g t) ω (S (t + 1) ω).X - gradMatrix gradF (S (t + 1) ω).X)
  have hA_eq (ω : Ω) : A ω = (1 - lmb) • (gradMatrix gradF (S (t + 1) ω).X - (S t ω).M) := by
    dsimp only [A, U, V]; congr 1; abel
  have hA_fn : A = fun ω ↦ (1 - lmb) • (gradMatrix gradF (S (t + 1) ω).X - (S t ω).M) :=
    funext hA_eq
  have hA : MatrixMemLp A μ := by
    rw [hA_fn]; exact ((hL.matrixMemLp_gradMatrix hX').sub hS_t.M).smul (1 - lmb)
  have hdA : DependsOnHistory s₀ Ch Cg g t A := by
    rw [hA_fn]
    exact (hdX'.comp (gradMatrix gradF)).comp₂ (hdS.comp MotefState.M)
      (fun M₁ M₂ ↦ (1 - lmb) • (M₁ - M₂))
  have hnoise_mem :
      MatrixMemLp (fun ω ↦ stochGradMatrix (g t) ω (S (t + 1) ω).X -
        gradMatrix gradF (S (t + 1) ω).X) μ :=
    (hG.matrixMemLp_stochGradMatrix t hX' hdX').sub (hG.matrixMemLp_gradMatrix t hX' hdX')
  have hhortho_eq (ω : Ω) : ⟪A ω, B ω⟫_ℝ =
      (-lmb) * ⟪A ω, stochGradMatrix (g t) ω (S (t + 1) ω).X -
        gradMatrix gradF (S (t + 1) ω).X⟫_ℝ := by
    dsimp only [B]; exact frobenius_inner_smul_right _ _ _
  have hortho : (∫ ω, ⟪A ω, B ω⟫_ℝ ∂μ) = 0 := by
    simp_rw [hhortho_eq]
    rw [integral_const_mul,
      hG.integral_frobenius_inner_stochGradMatrix_sub_eq_zero t hX' hA hdX' hdA, mul_zero]
  have hsplit (ω : Ω) : gradMatrix gradF (S (t + 1) ω).X - (S (t + 1) ω).M = A ω + B ω := by
    have hM_eq : (S (t + 1) ω).M =
        (1 - lmb) • (S t ω).M + lmb • stochGradMatrix (g t) ω (S (t + 1) ω).X := by
      simp only [S, motefIter_succ, motefStep_def, trackingStep_M, trackingStep_X]
    rw [hA_eq ω]
    simp only [B, hM_eq, sub_smul, one_smul, neg_smul, smul_sub]
    abel
  have hpyth : tildeG_err gradF μ S (t + 1) = (∫ ω, ‖A ω‖ ^ 2 ∂μ) + ∫ ω, ‖B ω‖ ^ 2 ∂μ := by
    rw [tildeG_err_def]; simp_rw [hsplit]
    exact integral_frobenius_norm_add_sq_eq hA (hnoise_mem.smul (-lmb)) hortho
  have hB_le : (∫ ω, ‖B ω‖ ^ 2 ∂μ) ≤ lmb ^ 2 * (n : ℝ) * σ ^ 2 := by
    have hB_pt (ω : Ω) : ‖B ω‖ ^ 2 =
        lmb ^ 2 * ‖stochGradMatrix (g t) ω (S (t + 1) ω).X -
          gradMatrix gradF (S (t + 1) ω).X‖ ^ 2 := by
      simp only [B, norm_smul, Real.norm_eq_abs, abs_neg, mul_pow, sq_abs]
    simp_rw [hB_pt]; rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left
      (hG.integral_frobenius_norm_stochGradMatrix_sub_sq_le t hX' hdX') (sq_nonneg lmb)).trans_eq
      (by ring)
  have hA_le := integral_one_sub_smul_add_sq_le hl₀ hl₁
    hA.integrable_frobenius_norm_sq
    ((hL.matrixMemLp_gradMatrix hS_t.X).sub hS_t.M).integrable_frobenius_norm_sq
    (hX'.sub hS_t.X).integrable_frobenius_norm_sq
    (fun ω ↦ hL.frobenius_norm_gradMatrix_sub_sq_le (S (t + 1) ω).X (S t ω).X)
  rw [← tildeG_err_def] at hA_le
  linarith only [hpyth, hA_le, hB_le]

private lemma motef_M_sub_ortho_bounds {μ : Measure Ω} [IsFiniteMeasure μ]
    {L σ γ η lmb : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hL : IsLocalSmooth L f gradF)
    {W : Matrix (Fin n) (Fin n) ℝ}
    {Ch Cg g : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {s₀ : Ω → MotefState d n}
    (hG : IsAdaptedStochasticGradOracle gradF s₀ Ch Cg g μ σ)
    (t : ℕ) (hS_t : StateMemLp (motefIter γ η lmb W Ch Cg g s₀ t) μ) :
    let S := motefIter γ η lmb W Ch Cg g s₀
    let Δ_det : Ω → Matrix (Fin d) (Fin n) ℝ := fun ω ↦
      lmb • (gradMatrix gradF (S (t + 1) ω).X - (S t ω).M)
    let Δ_noise : Ω → Matrix (Fin d) (Fin n) ℝ := fun ω ↦
      lmb • (stochGradMatrix (g t) ω (S (t + 1) ω).X - gradMatrix gradF (S (t + 1) ω).X)
    MatrixMemLp Δ_det μ ∧ MatrixMemLp Δ_noise μ ∧
      DependsOnHistory s₀ Ch Cg g t Δ_det ∧
      (∀ W_var, MatrixMemLp W_var μ → DependsOnHistory s₀ Ch Cg g t W_var →
        (∫ ω, ⟪W_var ω, Δ_noise ω⟫_ℝ ∂μ) = 0) ∧
      ((∫ ω, ‖Δ_det ω‖ ^ 2 ∂μ) ≤
        2 * lmb ^ 2 * tildeG_err gradF μ S t +
          2 * lmb ^ 2 * L ^ 2 * ∫ ω, ‖(S (t + 1) ω).X - (S t ω).X‖ ^ 2 ∂μ) ∧
      ((∫ ω, ‖Δ_noise ω‖ ^ 2 ∂μ) ≤ lmb ^ 2 * (n : ℝ) * σ ^ 2) := by
  intro S Δ_det Δ_noise
  obtain ⟨hdS, hX', hdX'⟩ := motefIter_X_succ_memLp_and_history γ η lmb W Ch Cg g s₀ t hS_t
  have hdet : MatrixMemLp Δ_det μ := ((hL.matrixMemLp_gradMatrix hX').sub hS_t.M).smul lmb
  have hddet : DependsOnHistory s₀ Ch Cg g t Δ_det :=
    (hdX'.comp (gradMatrix gradF)).comp₂ (hdS.comp MotefState.M) (fun M₁ M₂ ↦ lmb • (M₁ - M₂))
  have hnoise : MatrixMemLp Δ_noise μ :=
    ((hG.matrixMemLp_stochGradMatrix t hX' hdX').sub
      (hG.matrixMemLp_gradMatrix t hX' hdX')).smul lmb
  refine ⟨hdet, hnoise, hddet, ?_, ?_, ?_⟩
  · intro W_var hWvar hdWvar
    have h_eq (ω : Ω) : ⟪W_var ω, Δ_noise ω⟫_ℝ =
        lmb * ⟪W_var ω, stochGradMatrix (g t) ω (S (t + 1) ω).X -
          gradMatrix gradF (S (t + 1) ω).X⟫_ℝ :=
      frobenius_inner_smul_right _ _ _
    simp_rw [h_eq]
    rw [integral_const_mul,
      hG.integral_frobenius_inner_stochGradMatrix_sub_eq_zero t hX' hWvar hdX' hdWvar, mul_zero]
  · have hdet_pt (ω : Ω) :
        ‖Δ_det ω‖ ^ 2 ≤
          2 * lmb ^ 2 * ‖gradMatrix gradF (S t ω).X - (S t ω).M‖ ^ 2 +
            2 * lmb ^ 2 * L ^ 2 * ‖(S (t + 1) ω).X - (S t ω).X‖ ^ 2 := by
      have heq_sub : gradMatrix gradF (S (t + 1) ω).X - (S t ω).M =
          (gradMatrix gradF (S t ω).X - (S t ω).M) +
            (gradMatrix gradF (S (t + 1) ω).X - gradMatrix gradF (S t ω).X) := by abel
      have hnorm : ‖Δ_det ω‖ ^ 2 =
          lmb ^ 2 *
            ‖(gradMatrix gradF (S t ω).X - (S t ω).M) +
              (gradMatrix gradF (S (t + 1) ω).X - gradMatrix gradF (S t ω).X)‖ ^ 2 := by
        simp only [Δ_det, heq_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      set u := gradMatrix gradF (S t ω).X - (S t ω).M
      set v := gradMatrix gradF (S (t + 1) ω).X - gradMatrix gradF (S t ω).X
      have h1 : ‖u + v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2
      have hsq : 0 ≤ (‖u‖ - ‖v‖) ^ 2 := sq_nonneg _
      have hsmo := hL.frobenius_norm_gradMatrix_sub_sq_le (S (t + 1) ω).X (S t ω).X
      rw [hnorm]; nlinarith only [h1, hsq, hsmo, sq_nonneg lmb]
    have hi_g :
        Integrable (fun ω ↦ 2 * lmb ^ 2 * ‖gradMatrix gradF (S t ω).X - (S t ω).M‖ ^ 2) μ :=
      ((hL.matrixMemLp_gradMatrix hS_t.X).sub hS_t.M).integrable_frobenius_norm_sq.const_mul _
    have hi_x :
        Integrable (fun ω ↦ 2 * lmb ^ 2 * L ^ 2 * ‖(S (t + 1) ω).X - (S t ω).X‖ ^ 2) μ :=
      (hX'.sub hS_t.X).integrable_frobenius_norm_sq.const_mul _
    have hi_gx :
        Integrable (fun ω ↦
          2 * lmb ^ 2 * ‖gradMatrix gradF (S t ω).X - (S t ω).M‖ ^ 2 +
            2 * lmb ^ 2 * L ^ 2 * ‖(S (t + 1) ω).X - (S t ω).X‖ ^ 2) μ := hi_g.add hi_x
    have hint := integral_mono hdet.integrable_frobenius_norm_sq hi_gx hdet_pt
    rw [integral_add hi_g hi_x, integral_const_mul, integral_const_mul, ← tildeG_err_def] at hint
    exact hint
  · have hpt (ω : Ω) : ‖Δ_noise ω‖ ^ 2 =
        lmb ^ 2 * ‖stochGradMatrix (g t) ω (S (t + 1) ω).X -
          gradMatrix gradF (S (t + 1) ω).X‖ ^ 2 := by
      simp only [Δ_noise, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    simp_rw [hpt]; rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left
      (hG.integral_frobenius_norm_stochGradMatrix_sub_sq_le t hX' hdX') (sq_nonneg lmb)).trans_eq
      (by ring)

/-- Lemma 15 (`\label{lem:mom_bound}`, lines 903–917): expected squared momentum increment
bound for `MoTEF`. -/
theorem integral_norm_motef_M_sub_sq_le {μ : Measure Ω} [IsFiniteMeasure μ]
    {L σ γ η lmb : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hL : IsLocalSmooth L f gradF)
    {W : Matrix (Fin n) (Fin n) ℝ}
    {Ch Cg g : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {s₀ : Ω → MotefState d n}
    (hG : IsAdaptedStochasticGradOracle gradF s₀ Ch Cg g μ σ)
    (t : ℕ) (hS_t : StateMemLp (motefIter γ η lmb W Ch Cg g s₀ t) μ) :
    (∫ ω, ‖(motefIter γ η lmb W Ch Cg g s₀ (t + 1) ω).M -
        (motefIter γ η lmb W Ch Cg g s₀ t ω).M‖ ^ 2 ∂μ) ≤
      lmb ^ 2 * (n : ℝ) * σ ^ 2 +
        2 * lmb ^ 2 * tildeG_err gradF μ (motefIter γ η lmb W Ch Cg g s₀) t +
        2 * lmb ^ 2 * L ^ 2 *
          ∫ ω, ‖(motefIter γ η lmb W Ch Cg g s₀ (t + 1) ω).X -
            (motefIter γ η lmb W Ch Cg g s₀ t ω).X‖ ^ 2 ∂μ := by
  let S := motefIter γ η lmb W Ch Cg g s₀
  obtain ⟨hdet, hnoise, hddet, hortho, hdet_le, hnoise_le⟩ :=
    motef_M_sub_ortho_bounds hL hG t hS_t
  let Δ_det : Ω → Matrix (Fin d) (Fin n) ℝ := fun ω ↦
    lmb • (gradMatrix gradF (S (t + 1) ω).X - (S t ω).M)
  let Δ_noise : Ω → Matrix (Fin d) (Fin n) ℝ := fun ω ↦
    lmb • (stochGradMatrix (g t) ω (S (t + 1) ω).X - gradMatrix gradF (S (t + 1) ω).X)
  have hdecomp (ω : Ω) : (S (t + 1) ω).M - (S t ω).M = Δ_det ω + Δ_noise ω :=
    motef_M_sub_decomp gradF γ η lmb W Ch Cg g s₀ t ω
  have hpyth :
      (∫ ω, ‖(S (t + 1) ω).M - (S t ω).M‖ ^ 2 ∂μ) =
        (∫ ω, ‖Δ_det ω‖ ^ 2 ∂μ) + ∫ ω, ‖Δ_noise ω‖ ^ 2 ∂μ := by
    simp_rw [hdecomp]
    exact integral_frobenius_norm_add_sq_eq hdet hnoise (hortho Δ_det hdet hddet)
  linarith only [hpyth, hdet_le, hnoise_le]

end MomentumBounds

/-! ### `MoTEF` Lyapunov functional, constants, and general linear-system descent -/

section MotefLyapunov

variable {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- `MoTEF` Lyapunov functional
`Φ^t = F^t + (c₁ / (n² L)) Ĝ^t + (c₂ τ / (n L)) G̃^t + (c₃ L / (ρ³ n τ)) Ω_1^t +`
`(c₄ τ / (ρ n L)) Ω_2^t + (c₅ L / (ρ³ n τ)) Ω_3^t + (c₆ τ / (ρ n L)) Ω_4^t`. -/
def motefLyapunov (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (L fStar ρ τ c₁ c₂ c₃ c₄ c₅ c₆ : ℝ)
    (μ : Measure Ω) (S : ℕ → Ω → MotefState d n) (t : ℕ) : ℝ :=
  F_err f fStar μ S t +
    (c₁ / ((n : ℝ) ^ 2 * L)) * hatG_err gradF μ S t +
    (c₂ * τ / ((n : ℝ) * L)) * tildeG_err gradF μ S t +
    (c₃ * L / (ρ ^ 3 * (n : ℝ) * τ)) * Omega1_err μ S t +
    (c₄ * τ / (ρ * (n : ℝ) * L)) * Omega2_err μ S t +
    (c₅ * L / (ρ ^ 3 * (n : ℝ) * τ)) * Omega3_err μ S t +
    (c₆ * τ / (ρ * (n : ℝ) * L)) * Omega4_err μ S t

/-- Defining formula for `motefLyapunov`. -/
theorem motefLyapunov_def (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (L fStar ρ τ c₁ c₂ c₃ c₄ c₅ c₆ : ℝ)
    (μ : Measure Ω) (S : ℕ → Ω → MotefState d n) (t : ℕ) :
    motefLyapunov f gradF L fStar ρ τ c₁ c₂ c₃ c₄ c₅ c₆ μ S t =
      F_err f fStar μ S t +
        (c₁ / ((n : ℝ) ^ 2 * L)) * hatG_err gradF μ S t +
        (c₂ * τ / ((n : ℝ) * L)) * tildeG_err gradF μ S t +
        (c₃ * L / (ρ ^ 3 * (n : ℝ) * τ)) * Omega1_err μ S t +
        (c₄ * τ / (ρ * (n : ℝ) * L)) * Omega2_err μ S t +
        (c₅ * L / (ρ ^ 3 * (n : ℝ) * τ)) * Omega3_err μ S t +
        (c₆ * τ / (ρ * (n : ℝ) * L)) * Omega4_err μ S t := by rfl

/-- `F_err` is bounded above by `motefLyapunov` when the Lyapunov weights are nonnegative. -/
theorem F_err_le_motefLyapunov (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {L fStar ρ τ c₁ c₂ c₃ c₄ c₅ c₆ : ℝ}
    (hL : 0 ≤ L) (hρ : 0 ≤ ρ) (hτ : 0 ≤ τ)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hc₄ : 0 ≤ c₄) (hc₅ : 0 ≤ c₅) (hc₆ : 0 ≤ c₆)
    (μ : Measure Ω) (S : ℕ → Ω → MotefState d n) (t : ℕ) :
    F_err f fStar μ S t ≤ motefLyapunov f gradF L fStar ρ τ c₁ c₂ c₃ c₄ c₅ c₆ μ S t := by
  rw [motefLyapunov_def]
  have h1 : 0 ≤ (c₁ / ((n : ℝ) ^ 2 * L)) * hatG_err gradF μ S t :=
    mul_nonneg (div_nonneg hc₁ (by positivity)) (hatG_err_nonneg gradF μ S t)
  have h2 : 0 ≤ (c₂ * τ / ((n : ℝ) * L)) * tildeG_err gradF μ S t :=
    mul_nonneg (div_nonneg (mul_nonneg hc₂ hτ) (by positivity)) (tildeG_err_nonneg gradF μ S t)
  have h3 : 0 ≤ (c₃ * L / (ρ ^ 3 * (n : ℝ) * τ)) * Omega1_err μ S t :=
    mul_nonneg (div_nonneg (mul_nonneg hc₃ hL) (by positivity)) (Omega1_err_nonneg μ S t)
  have h4 : 0 ≤ (c₄ * τ / (ρ * (n : ℝ) * L)) * Omega2_err μ S t :=
    mul_nonneg (div_nonneg (mul_nonneg hc₄ hτ) (by positivity)) (Omega2_err_nonneg μ S t)
  have h5 : 0 ≤ (c₅ * L / (ρ ^ 3 * (n : ℝ) * τ)) * Omega3_err μ S t :=
    mul_nonneg (div_nonneg (mul_nonneg hc₅ hL) (by positivity)) (Omega3_err_nonneg μ S t)
  have h6 : 0 ≤ (c₆ * τ / (ρ * (n : ℝ) * L)) * Omega4_err μ S t :=
    mul_nonneg (div_nonneg (mul_nonneg hc₆ hτ) (by positivity)) (Omega4_err_nonneg μ S t)
  linarith

/-- Absolute stepsize constant `c_λ = 1 / 200`. -/
def motefConstCLmb : ℝ := 1 / 200
/-- Defining formula for `motefConstCLmb`. -/
theorem motefConstCLmb_def : motefConstCLmb = 1 / 200 := by rfl
/-- Absolute stepsize constant `c_γ = 1 / 200`. -/
def motefConstCGam : ℝ := 1 / 200
/-- Defining formula for `motefConstCGam`. -/
theorem motefConstCGam_def : motefConstCGam = 1 / 200 := by rfl
/-- Absolute stepsize constant `c_η = 1 / 100000`. -/
def motefConstCEta : ℝ := 1 / 100000
/-- Defining formula for `motefConstCEta`. -/
theorem motefConstCEta_def : motefConstCEta = 1 / 100000 := by rfl
/-- Absolute Lyapunov constant `c₁ = 1 / 500`. -/
def motefConstC1 : ℝ := 1 / 500
/-- Defining formula for `motefConstC1`. -/
theorem motefConstC1_def : motefConstC1 = 1 / 500 := by rfl
/-- Absolute Lyapunov constant `c₂ = 13 / 200000`. -/
def motefConstC2 : ℝ := 13 / 200000
/-- Defining formula for `motefConstC2`. -/
theorem motefConstC2_def : motefConstC2 = 13 / 200000 := by rfl
/-- Absolute Lyapunov constant `c₃ = 1 / 20`. -/
def motefConstC3 : ℝ := 1 / 20
/-- Defining formula for `motefConstC3`. -/
theorem motefConstC3_def : motefConstC3 = 1 / 20 := by rfl
/-- Absolute Lyapunov constant `c₄ = 1 / 400000`. -/
def motefConstC4 : ℝ := 1 / 400000
/-- Defining formula for `motefConstC4`. -/
theorem motefConstC4_def : motefConstC4 = 1 / 400000 := by rfl
/-- Absolute Lyapunov constant `c₅ = 9 / 100`. -/
def motefConstC5 : ℝ := 9 / 100
/-- Defining formula for `motefConstC5`. -/
theorem motefConstC5_def : motefConstC5 = 9 / 100 := by rfl
/-- Absolute Lyapunov constant `c₆ = 1 / 200000`. -/
def motefConstC6 : ℝ := 1 / 200000
/-- Defining formula for `motefConstC6`. -/
theorem motefConstC6_def : motefConstC6 = 1 / 200000 := by rfl
/-- Absolute consensus-margin constant `c₇ = 1 / 20000` (Appendix B.1.1). -/
def motefConstC7 : ℝ := 1 / 20000
/-- Defining formula for `motefConstC7`. -/
theorem motefConstC7_def : motefConstC7 = 1 / 20000 := by rfl

/-- Standard non-convex `MoTEF` Lyapunov functional instantiated with
`motefConstC1`–`motefConstC6`. -/
def motefStdLyapunov (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (L fStar ρ τ : ℝ) (μ : Measure Ω) (S : ℕ → Ω → MotefState d n) (t : ℕ) : ℝ :=
  motefLyapunov f gradF L fStar ρ τ
    motefConstC1 motefConstC2 motefConstC3 motefConstC4 motefConstC5 motefConstC6 μ S t

/-- Defining formula for `motefStdLyapunov`. -/
theorem motefStdLyapunov_def (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (L fStar ρ τ : ℝ) (μ : Measure Ω) (S : ℕ → Ω → MotefState d n) (t : ℕ) :
    motefStdLyapunov f gradF L fStar ρ τ μ S t =
      motefLyapunov f gradF L fStar ρ τ
        motefConstC1 motefConstC2 motefConstC3 motefConstC4 motefConstC5 motefConstC6 μ S t := by
  rfl

/-- `F_err` is bounded above by `motefStdLyapunov` when `0 ≤ L, ρ, τ`. -/
theorem F_err_le_motefStdLyapunov (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {L fStar ρ τ : ℝ} (hL : 0 ≤ L) (hρ : 0 ≤ ρ) (hτ : 0 ≤ τ)
    (μ : Measure Ω) (S : ℕ → Ω → MotefState d n) (t : ℕ) :
    F_err f fStar μ S t ≤ motefStdLyapunov f gradF L fStar ρ τ μ S t :=
  F_err_le_motefLyapunov f gradF hL hρ hτ (by norm_num [motefConstC1])
    (by norm_num [motefConstC2]) (by norm_num [motefConstC3]) (by norm_num [motefConstC4])
    (by norm_num [motefConstC5]) (by norm_num [motefConstC6]) μ S t

/-- Nonnegativity of `motefStdLyapunov` when `fStar` lower-bounds `globalObj f`. -/
theorem motefStdLyapunov_nonneg {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {L fStar ρ τ : ℝ} (hfStar : ∀ x : EuclideanSpace ℝ (Fin d), fStar ≤ globalObj f x)
    (hL : 0 ≤ L) (hρ : 0 ≤ ρ) (hτ : 0 ≤ τ)
    (μ : Measure Ω) (S : ℕ → Ω → MotefState d n) (t : ℕ) :
    0 ≤ motefStdLyapunov f gradF L fStar ρ τ μ S t :=
  (F_err_nonneg hfStar μ S t).trans (F_err_le_motefStdLyapunov f gradF hL hρ hτ μ S t)

private lemma motef_step_algebra
    {L α ρ γ η lmb n w₁ w₂ w₃ w₄ w₅ w₆ : ℝ}
    {f0 f1 eG x₁ x₂ x₃ x₄ x₅ x₆ x₇ y₁ y₂ y₃ y₄ y₅ y₆ dX dM dV dN sigSq : ℝ}
    (hα₀ : 0 < α) (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hl₀ : 0 < lmb) (hl₁ : lmb ≤ 1) (hn₀ : 0 < n)
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃)
    (hw₄ : 0 ≤ w₄) (hw₅ : 0 ≤ w₅) (hw₆ : 0 ≤ w₆)
    (hdX : 0 ≤ dX) (hdM : 0 ≤ dM) (hdN : dN ≤ sigSq)
    (hFt : f1 ≤ f0 - eG + (η / n ^ 2) * x₁ + (η * L ^ 2 / n) * x₅ -
      (η / 2 - η ^ 2 * L / 2) * x₇)
    (hHatG : y₁ ≤ (1 - lmb) * x₁ + ((1 - lmb) ^ 2 * n * L ^ 2 / lmb) * dX + sigSq)
    (hTildeG : y₂ ≤ (1 - lmb) * x₂ + ((1 - lmb) ^ 2 * L ^ 2 / lmb) * dX + sigSq)
    (hO1 : y₃ ≤ (1 - α / 2) * x₃ + (2 / α) * dX)
    (hO2 : y₄ ≤ (1 - α / 2) * x₄ + (2 / α) * dV)
    (hO3 : y₅ ≤ (1 - γ * ρ / 2) * x₅ + (24 * γ / ρ) * x₃ + (6 * η ^ 2 / (γ * ρ)) * x₆)
    (hO4 : y₆ ≤ (1 - γ * ρ / 2) * x₆ + (1 + 2 / (γ * ρ)) * (2 * γ ^ 2 * 4 * x₄ + 2 * dM) + dN)
    (hXd : dX ≤ 3 * γ ^ 2 * 4 * x₃ + 3 * γ ^ 2 * 4 * x₅ + 3 * η ^ 2 * x₆ + 3 * η ^ 2 * n * x₇)
    (hMd : dM ≤ 2 * lmb ^ 2 * x₂ + 2 * lmb ^ 2 * L ^ 2 * dX)
    (hVd : dV ≤ 3 * γ ^ 2 * 4 * x₄ + 3 * γ ^ 2 * 4 * x₆ + 3 * (dM + dN))
    (hx₄ : 0 ≤ x₄) :
    f1 + w₁ * y₁ + w₂ * y₂ + w₃ * y₃ + w₄ * y₄ + w₅ * y₅ + w₆ * y₆ ≤
      f0 - eG +
        (((1 - lmb) * w₁ + η / n ^ 2) * x₁ +
          ((1 - lmb) * w₂ + (12 * lmb ^ 2 / α) * w₄ + (12 * lmb ^ 2 / (γ * ρ)) * w₆) * x₂ +
          ((12 * L ^ 2 * n * γ ^ 2 / lmb) * w₁ + (12 * L ^ 2 * γ ^ 2 / lmb) * w₂ +
            (1 - α / 2 + 24 * γ ^ 2 / α) * w₃ + (144 * lmb ^ 2 * γ ^ 2 * L ^ 2 / α) * w₄ +
            (24 * γ / ρ) * w₅ + (144 * γ * lmb ^ 2 * L ^ 2 / ρ) * w₆) * x₃ +
          ((1 - α / 2 + 24 * γ ^ 2 / α) * w₄ + (24 * γ / ρ) * w₆) * x₄ +
          ((12 * L ^ 2 * n * γ ^ 2 / lmb) * w₁ + (12 * L ^ 2 * γ ^ 2 / lmb) * w₂ +
            (24 * γ ^ 2 / α) * w₃ + (144 * lmb ^ 2 * γ ^ 2 * L ^ 2 / α) * w₄ +
            (1 - γ * ρ / 2) * w₅ + (144 * γ * lmb ^ 2 * L ^ 2 / ρ) * w₆ +
            η * L ^ 2 / n) * x₅ +
          ((3 * L ^ 2 * n * η ^ 2 / lmb) * w₁ + (3 * L ^ 2 * η ^ 2 / lmb) * w₂ +
            (6 * η ^ 2 / α) * w₃ +
            (24 * γ ^ 2 / α + 36 * lmb ^ 2 * η ^ 2 * L ^ 2 / α) * w₄ +
            (6 * η ^ 2 / (γ * ρ)) * w₅ +
            (1 - γ * ρ / 2 + 36 * lmb ^ 2 * η ^ 2 * L ^ 2 / (γ * ρ)) * w₆) * x₆ +
          ((3 * L ^ 2 * n ^ 2 * η ^ 2 / lmb) * w₁ + (3 * L ^ 2 * n * η ^ 2 / lmb) * w₂ +
            (6 * η ^ 2 * n / α) * w₃ + (36 * η ^ 2 * lmb ^ 2 * L ^ 2 * n / α) * w₄ +
            (36 * η ^ 2 * lmb ^ 2 * L ^ 2 * n / (γ * ρ)) * w₆ -
            (η / 2 - η ^ 2 * L / 2)) * x₇) +
        (w₁ + w₂ + (6 / α) * w₄ + w₆) * sigSq := by
  have h1sub : (1 - lmb) ^ 2 ≤ 1 := by nlinarith only [hl₀, hl₁]
  have hc1 : (1 - lmb) ^ 2 * n * L ^ 2 / lmb ≤ n * L ^ 2 / lmb :=
    (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1sub hn₀.le) (sq_nonneg L))
      hl₀.le).trans_eq (by ring)
  have hc2 : (1 - lmb) ^ 2 * L ^ 2 / lmb ≤ L ^ 2 / lmb :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1sub (sq_nonneg L))
      hl₀.le).trans_eq (by ring)
  have hHatG' : y₁ ≤ (1 - lmb) * x₁ + (n * L ^ 2 / lmb) * dX + sigSq := by
    linarith only [hHatG, mul_le_mul_of_nonneg_right hc1 hdX]
  have hTildeG' : y₂ ≤ (1 - lmb) * x₂ + (L ^ 2 / lmb) * dX + sigSq := by
    linarith only [hTildeG, mul_le_mul_of_nonneg_right hc2 hdX]
  have hO2' : y₄ ≤ (1 - α / 2 + 24 * γ ^ 2 / α) * x₄ + (24 * γ ^ 2 / α) * x₆ +
      (6 / α) * dM + (6 / α) * sigSq := by
    have hm := mul_le_mul_of_nonneg_left hVd (by positivity : 0 ≤ 2 / α)
    have hns := mul_le_mul_of_nonneg_left hdN (by positivity : 0 ≤ 6 / α)
    have heq : (2 / α) * (3 * γ ^ 2 * 4 * x₄ + 3 * γ ^ 2 * 4 * x₆ + 3 * (dM + dN)) =
        (24 * γ ^ 2 / α) * x₄ + (24 * γ ^ 2 / α) * x₆ + (6 / α) * dM + (6 / α) * dN := by
      field_simp [hα₀.ne']; ring
    linarith only [hO2, hm, hns, heq]
  have hO4' : y₆ ≤ (1 - γ * ρ / 2) * x₆ + (24 * γ / ρ) * x₄ + (6 / (γ * ρ)) * dM + sigSq := by
    have hgr₀ : 0 < γ * ρ := mul_pos hγ₀ hρ₀
    have hgr₁ : γ * ρ ≤ 1 := (mul_le_mul hγ₁ hρ₁ hρ₀.le zero_le_one).trans_eq (one_mul 1)
    have hfac : 1 + 2 / (γ * ρ) ≤ 3 / (γ * ρ) := by
      rw [show (1 : ℝ) + 2 / (γ * ρ) = (γ * ρ + 2) / (γ * ρ) by field_simp [hgr₀.ne']]
      exact div_le_div_of_nonneg_right (by linarith only [hgr₁]) hgr₀.le
    have hnn : 0 ≤ 2 * γ ^ 2 * 4 * x₄ + 2 * dM := by positivity
    have hm := mul_le_mul_of_nonneg_right hfac hnn
    have heq : (3 / (γ * ρ)) * (2 * γ ^ 2 * 4 * x₄ + 2 * dM) =
        (24 * γ / ρ) * x₄ + (6 / (γ * ρ)) * dM := by
      field_simp [hγ₀.ne', hρ₀.ne']; ring
    linarith only [hO4, hm, heq, hdN]
  set kM := (6 / α) * w₄ + (6 / (γ * ρ)) * w₆
  set kX := (n * L ^ 2 / lmb) * w₁ + (L ^ 2 / lmb) * w₂ + (2 / α) * w₃ +
    kM * (2 * lmb ^ 2 * L ^ 2)
  have hmM := mul_le_mul_of_nonneg_left hMd (by positivity : 0 ≤ kM)
  have hmX := mul_le_mul_of_nonneg_left hXd (by positivity : 0 ≤ kX)
  have hw1 := mul_le_mul_of_nonneg_left hHatG' hw₁
  have hw2 := mul_le_mul_of_nonneg_left hTildeG' hw₂
  have hw3 := mul_le_mul_of_nonneg_left hO1 hw₃
  have hw4 := mul_le_mul_of_nonneg_left hO2' hw₄
  have hw5 := mul_le_mul_of_nonneg_left hO3 hw₅
  have hw6 := mul_le_mul_of_nonneg_left hO4' hw₆
  have hid :
      ((f0 - eG + (η / n ^ 2) * x₁ + (η * L ^ 2 / n) * x₅ - (η / 2 - η ^ 2 * L / 2) * x₇) +
        w₁ * ((1 - lmb) * x₁ + (n * L ^ 2 / lmb) * dX + sigSq) +
        w₂ * ((1 - lmb) * x₂ + (L ^ 2 / lmb) * dX + sigSq) +
        w₃ * ((1 - α / 2) * x₃ + (2 / α) * dX) +
        w₄ * ((1 - α / 2 + 24 * γ ^ 2 / α) * x₄ + (24 * γ ^ 2 / α) * x₆ +
          (6 / α) * dM + (6 / α) * sigSq) +
        w₅ * ((1 - γ * ρ / 2) * x₅ + (24 * γ / ρ) * x₃ + (6 * η ^ 2 / (γ * ρ)) * x₆) +
        w₆ * ((1 - γ * ρ / 2) * x₆ + (24 * γ / ρ) * x₄ + (6 / (γ * ρ)) * dM + sigSq)) +
        kM * (2 * lmb ^ 2 * x₂ + 2 * lmb ^ 2 * L ^ 2 * dX - dM) +
        kX * (3 * γ ^ 2 * 4 * x₃ + 3 * γ ^ 2 * 4 * x₅ + 3 * η ^ 2 * x₆ +
          3 * η ^ 2 * n * x₇ - dX) =
      f0 - eG +
        (((1 - lmb) * w₁ + η / n ^ 2) * x₁ +
          ((1 - lmb) * w₂ + (12 * lmb ^ 2 / α) * w₄ + (12 * lmb ^ 2 / (γ * ρ)) * w₆) * x₂ +
          ((12 * L ^ 2 * n * γ ^ 2 / lmb) * w₁ + (12 * L ^ 2 * γ ^ 2 / lmb) * w₂ +
            (1 - α / 2 + 24 * γ ^ 2 / α) * w₃ + (144 * lmb ^ 2 * γ ^ 2 * L ^ 2 / α) * w₄ +
            (24 * γ / ρ) * w₅ + (144 * γ * lmb ^ 2 * L ^ 2 / ρ) * w₆) * x₃ +
          ((1 - α / 2 + 24 * γ ^ 2 / α) * w₄ + (24 * γ / ρ) * w₆) * x₄ +
          ((12 * L ^ 2 * n * γ ^ 2 / lmb) * w₁ + (12 * L ^ 2 * γ ^ 2 / lmb) * w₂ +
            (24 * γ ^ 2 / α) * w₃ + (144 * lmb ^ 2 * γ ^ 2 * L ^ 2 / α) * w₄ +
            (1 - γ * ρ / 2) * w₅ + (144 * γ * lmb ^ 2 * L ^ 2 / ρ) * w₆ +
            η * L ^ 2 / n) * x₅ +
          ((3 * L ^ 2 * n * η ^ 2 / lmb) * w₁ + (3 * L ^ 2 * η ^ 2 / lmb) * w₂ +
            (6 * η ^ 2 / α) * w₃ +
            (24 * γ ^ 2 / α + 36 * lmb ^ 2 * η ^ 2 * L ^ 2 / α) * w₄ +
            (6 * η ^ 2 / (γ * ρ)) * w₅ +
            (1 - γ * ρ / 2 + 36 * lmb ^ 2 * η ^ 2 * L ^ 2 / (γ * ρ)) * w₆) * x₆ +
          ((3 * L ^ 2 * n ^ 2 * η ^ 2 / lmb) * w₁ + (3 * L ^ 2 * n * η ^ 2 / lmb) * w₂ +
            (6 * η ^ 2 * n / α) * w₃ + (36 * η ^ 2 * lmb ^ 2 * L ^ 2 * n / α) * w₄ +
            (36 * η ^ 2 * lmb ^ 2 * L ^ 2 * n / (γ * ρ)) * w₆ -
            (η / 2 - η ^ 2 * L / 2)) * x₇) +
        (w₁ + w₂ + (6 / α) * w₄ + w₆) * sigSq := by
    simp only [kX, kM]; field_simp [hα₀.ne', hρ₀.ne', hγ₀.ne', hl₀.ne', hn₀.ne']; ring
  linarith only [hFt, hw1, hw2, hw3, hw4, hw5, hw6, hmM, hmX, hid]

/-- General one-step linear-system inequality for the `MoTEF`
Lyapunov functional with arbitrary nonnegative weights `w₁..w₆` and target coefficients `t₁..t₆`,
using `descent_Omega4_orthogonal` so the noise term enters without `6 / (γ * ρ)` on `w₆`. -/
theorem motefLyapunov_step_le [NeZero n] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L α ρ σ γ η lmb : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) (hl₀ : 0 < lmb) (hl₁ : lmb ≤ 1) (hη : 0 ≤ η)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsMixingMatrix W ρ)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (fStar : ℝ)
    (hL : IsLocalSmooth L f gradF)
    {Ch Cg g : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {s₀ : Ω → MotefState d n}
    (hCh : IsAdaptedContractiveCompressor Ch μ (DependsOnHistory s₀ Ch Cg g) α)
    (hCg : IsAdaptedContractiveCompressor Cg μ (DependsOnPostGradHistory s₀ Ch Cg g) α)
    (hG : IsAdaptedStochasticGradOracle gradF s₀ Ch Cg g μ σ)
    (hinit : ∀ ω, avgCol (s₀ ω).V = avgCol (s₀ ω).M) (t : ℕ)
    (hS_t : StateMemLp (motefIter γ η lmb W Ch Cg g s₀ t) μ)
    (hS_succ : StateMemLp (motefIter γ η lmb W Ch Cg g s₀ (t + 1)) μ)
    {w₁ w₂ w₃ w₄ w₅ w₆ t₁ t₂ t₃ t₄ t₅ t₆ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃)
    (hw₄ : 0 ≤ w₄) (hw₅ : 0 ≤ w₅) (hw₆ : 0 ≤ w₆)
    (hcol1 : (1 - lmb) * w₁ + η / (n : ℝ) ^ 2 ≤ t₁)
    (hcol2 :
      (1 - lmb) * w₂ + (12 * lmb ^ 2 / α) * w₄ + (12 * lmb ^ 2 / (γ * ρ)) * w₆ ≤ t₂)
    (hcol3 :
      (12 * L ^ 2 * (n : ℝ) * γ ^ 2 / lmb) * w₁ + (12 * L ^ 2 * γ ^ 2 / lmb) * w₂ +
        (1 - α / 2 + 24 * γ ^ 2 / α) * w₃ + (144 * lmb ^ 2 * γ ^ 2 * L ^ 2 / α) * w₄ +
        (24 * γ / ρ) * w₅ + (144 * γ * lmb ^ 2 * L ^ 2 / ρ) * w₆ ≤ t₃)
    (hcol4 : (1 - α / 2 + 24 * γ ^ 2 / α) * w₄ + (24 * γ / ρ) * w₆ ≤ t₄)
    (hcol5 :
      (12 * L ^ 2 * (n : ℝ) * γ ^ 2 / lmb) * w₁ + (12 * L ^ 2 * γ ^ 2 / lmb) * w₂ +
        (24 * γ ^ 2 / α) * w₃ + (144 * lmb ^ 2 * γ ^ 2 * L ^ 2 / α) * w₄ +
        (1 - γ * ρ / 2) * w₅ + (144 * γ * lmb ^ 2 * L ^ 2 / ρ) * w₆ +
        η * L ^ 2 / (n : ℝ) ≤ t₅)
    (hcol6 :
      (3 * L ^ 2 * (n : ℝ) * η ^ 2 / lmb) * w₁ + (3 * L ^ 2 * η ^ 2 / lmb) * w₂ +
        (6 * η ^ 2 / α) * w₃ + (24 * γ ^ 2 / α + 36 * lmb ^ 2 * η ^ 2 * L ^ 2 / α) * w₄ +
        (6 * η ^ 2 / (γ * ρ)) * w₅ +
        (1 - γ * ρ / 2 + 36 * lmb ^ 2 * η ^ 2 * L ^ 2 / (γ * ρ)) * w₆ ≤ t₆)
    (hcol7 :
      (3 * L ^ 2 * (n : ℝ) ^ 2 * η ^ 2 / lmb) * w₁ + (3 * L ^ 2 * (n : ℝ) * η ^ 2 / lmb) * w₂ +
        (6 * η ^ 2 * (n : ℝ) / α) * w₃ + (36 * η ^ 2 * lmb ^ 2 * L ^ 2 * (n : ℝ) / α) * w₄ +
        (36 * η ^ 2 * lmb ^ 2 * L ^ 2 * (n : ℝ) / (γ * ρ)) * w₆ ≤ η / 2 - η ^ 2 * L / 2) :
    let S := motefIter γ η lmb W Ch Cg g s₀
    F_err f fStar μ S (t + 1) +
      w₁ * hatG_err gradF μ S (t + 1) + w₂ * tildeG_err gradF μ S (t + 1) +
      w₃ * Omega1_err μ S (t + 1) + w₄ * Omega2_err μ S (t + 1) +
      w₅ * Omega3_err μ S (t + 1) + w₆ * Omega4_err μ S (t + 1) ≤
      F_err f fStar μ S t - (η / 2) * expectedGradSq gradF μ S t +
        (t₁ * hatG_err gradF μ S t + t₂ * tildeG_err gradF μ S t +
          t₃ * Omega1_err μ S t + t₄ * Omega2_err μ S t +
          t₅ * Omega3_err μ S t + t₆ * Omega4_err μ S t) +
        (w₁ + w₂ + (6 / α) * w₄ + w₆) * lmb ^ 2 * (n : ℝ) * σ ^ 2 := by
  let S := motefIter γ η lmb W Ch Cg g s₀
  have hdS := dependsOnHistory_motefIter γ η lmb W Ch Cg g s₀ t
  have hVM : ∀ ω, avgCol (S t ω).V = avgCol (S t ω).M :=
    fun ω ↦ avgCol_motefIter_V hW γ η lmb Ch Cg g hinit t ω
  have hXbar : ∀ ω, avgCol (S (t + 1) ω).X = avgCol (S t ω).X - η • avgCol (S t ω).V := by
    intro ω; rw [avgCol_motefIter_X_succ hW γ η lmb Ch Cg g hinit t ω, hVM ω]
  have hX : ∀ ω, (S (t + 1) ω).X = nextX γ η W (S t ω) := by
    intro ω; simp only [S, motefIter_succ, motefStep_def, trackingStep_X]
  have hH : ∀ ω, (S (t + 1) ω).H =
      (S t ω).H + compressMatrix (Ch t) ω ((S (t + 1) ω).X - (S t ω).H) := by
    intro ω; simp only [S, motefIter_succ, motefStep_def, trackingStep_H, trackingStep_X]
  have hV : ∀ ω, (S (t + 1) ω).V =
      (S t ω).V + γ • ((S t ω).G * (W - 1)) + (S (t + 1) ω).M - (S t ω).M := by
    intro ω; simp only [S, motefIter_succ, motefStep_def, trackingStep_V, trackingStep_M]
  have hGupd : ∀ ω, (S (t + 1) ω).G =
      (S t ω).G + compressMatrix (Cg t) ω ((S (t + 1) ω).V - (S t ω).G) := by
    intro ω; simp only [S, motefIter_succ, motefStep_def, trackingStep_G, trackingStep_V]
  have haH : ∀ i : Fin n, DependsOnHistory s₀ Ch Cg g t
      (fun ω ↦ colVec ((S (t + 1) ω).X - (S t ω).H) i) := by
    intro i; simp_rw [hX]
    exact ((hdS.comp (nextX γ η W)).comp₂ (hdS.comp MotefState.H) (· - ·)).comp
      fun M ↦ colVec M i
  have haG : ∀ i : Fin n, DependsOnPostGradHistory s₀ Ch Cg g t
      (fun ω ↦ colVec ((S (t + 1) ω).V - (S t ω).G) i) := by
    intro i
    have hV_eq (ω : Ω) : (S (t + 1) ω).V - (S t ω).G =
        ((S t ω).V + γ • ((S t ω).G * (W - 1)) +
          ((1 - lmb) • (S t ω).M + lmb • stochGradMatrix (g t) ω (nextX γ η W (S t ω))) -
          (S t ω).M) - (S t ω).G := by
      simp only [S, motefIter_succ, motefStep_def, trackingStep_V]
    simp_rw [hV_eq]
    exact (dependsOnPostGradHistory_motefIter_V_succ_sub_G γ η lmb W Ch Cg g s₀ t).comp
      fun M ↦ colVec M i
  obtain ⟨hdet, hnoise, hddet, hortho, hMdet_le, hMnoise_le⟩ :=
    motef_M_sub_ortho_bounds hL hG t hS_t
  let Δ_det : Ω → Matrix (Fin d) (Fin n) ℝ := fun ω ↦
    lmb • (gradMatrix gradF (S (t + 1) ω).X - (S t ω).M)
  let Δ_noise : Ω → Matrix (Fin d) (Fin n) ℝ := fun ω ↦
    lmb • (stochGradMatrix (g t) ω (S (t + 1) ω).X - gradMatrix gradF (S (t + 1) ω).X)
  have hdecomp (ω : Ω) : (S (t + 1) ω).M - (S t ω).M = Δ_det ω + Δ_noise ω :=
    motef_M_sub_decomp gradF γ η lmb W Ch Cg g s₀ t ω
  have hMpyth :
      (∫ ω, ‖(S (t + 1) ω).M - (S t ω).M‖ ^ 2 ∂μ) =
        (∫ ω, ‖Δ_det ω‖ ^ 2 ∂μ) + ∫ ω, ‖Δ_noise ω‖ ^ 2 ∂μ := by
    simp_rw [hdecomp]
    exact integral_frobenius_norm_add_sq_eq hdet hnoise (hortho Δ_det hdet hddet)
  have hFt := descent_Ft hη fStar hL t hS_t hS_succ hVM hXbar
  have hO1 := descent_Omega1 hCh t hS_t hS_succ hH haH
  have hO2 := descent_Omega2 hCg t hS_t hS_succ hGupd haG
  have hO3 := descent_Omega3_simplified hW hγ₀ hγ₁ t hS_t hX
  have hO4 := descent_Omega4_orthogonal hW hγ₀ hγ₁ t hS_t hS_succ hV Δ_det Δ_noise hdecomp
    hdet hnoise hdS hddet hortho
  have hXd := integral_norm_nextX_sub_sq_le hW t hS_t hX
  have hVd := integral_norm_tracking_V_sub_sq_le hW t hS_t hS_succ hV
  rw [hMpyth] at hVd
  have hHatG := descent_hatG_motef hl₀ hl₁ hL hG t hS_t
  have hTildeG := descent_tildeG_motef hl₀ hl₁ hL hG t hS_t
  have halg := motef_step_algebra hCh.alpha_pos hW.rho_pos hW.rho_le_one hγ₀ hγ₁ hl₀ hl₁
    (Nat.cast_pos.2 (NeZero.pos n)) hw₁ hw₂ hw₃ hw₄ hw₅ hw₆
    (integral_nonneg fun ω ↦ sq_nonneg ‖(S (t + 1) ω).X - (S t ω).X‖)
    (integral_nonneg fun ω ↦ sq_nonneg ‖Δ_det ω‖) hMnoise_le
    hFt hHatG hTildeG hO1 hO2 hO3 hO4 hXd hMdet_le hVd (Omega2_err_nonneg μ S t)
  have hc1 := mul_le_mul_of_nonneg_right hcol1 (hatG_err_nonneg gradF μ S t)
  have hc2 := mul_le_mul_of_nonneg_right hcol2 (tildeG_err_nonneg gradF μ S t)
  have hc3 := mul_le_mul_of_nonneg_right hcol3 (Omega1_err_nonneg μ S t)
  have hc4 := mul_le_mul_of_nonneg_right hcol4 (Omega2_err_nonneg μ S t)
  have hc5 := mul_le_mul_of_nonneg_right hcol5 (Omega3_err_nonneg μ S t)
  have hc6 := mul_le_mul_of_nonneg_right hcol6 (Omega4_err_nonneg μ S t)
  have hc7 := mul_le_mul_of_nonneg_right (sub_nonneg.2 hcol7) (Omega5_err_nonneg μ S t)
  have hnoise_eq :
      (w₁ + w₂ + (6 / α) * w₄ + w₆) * (lmb ^ 2 * (n : ℝ) * σ ^ 2) =
        (w₁ + w₂ + (6 / α) * w₄ + w₆) * lmb ^ 2 * (n : ℝ) * σ ^ 2 := by ring
  change _ ≤ _ + _
  linarith only [halg, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hnoise_eq]

end MotefLyapunov

/-! ### Standard `MoTEF` descent and Lemma 1 -/

section StdDescent

private lemma mono_le_one {α ρ τ : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hτ₀ : 0 < τ) (hτ₁ : τ ≤ 1) (p q r : ℕ) :
    α ^ p * ρ ^ q * τ ^ r ≤ 1 := by
  have hp : α ^ p ≤ 1 := pow_le_one₀ hα₀.le hα₁
  have hq : ρ ^ q ≤ 1 := pow_le_one₀ hρ₀.le hρ₁
  have hr : τ ^ r ≤ 1 := pow_le_one₀ hτ₀.le hτ₁
  have h1 : α ^ p * ρ ^ q ≤ 1 :=
    (mul_le_mul hp hq (pow_nonneg hρ₀.le q) zero_le_one).trans_eq (one_mul 1)
  exact (mul_le_mul h1 hr (pow_nonneg hτ₀.le r) zero_le_one).trans_eq (one_mul 1)

variable {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Tightened one-step descent of `motefStdLyapunov` retaining the `- c₇ L α / (ρ τ n) Ω_3^t`
consensus margin from Appendix B.1.1 (lines 1202–1215). -/
theorem descent_motefStdLyapunov_consensus [NeZero n] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L α ρ σ τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ ≤ 1)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsMixingMatrix W ρ)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (fStar : ℝ)
    (hL : IsLocalSmooth L f gradF)
    {Ch Cg g : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {s₀ : Ω → MotefState d n}
    (hCh : IsAdaptedContractiveCompressor Ch μ (DependsOnHistory s₀ Ch Cg g) α)
    (hCg : IsAdaptedContractiveCompressor Cg μ (DependsOnPostGradHistory s₀ Ch Cg g) α)
    (hG : IsAdaptedStochasticGradOracle gradF s₀ Ch Cg g μ σ)
    (hs₀ : StateMemLp s₀ μ) (hinit : ∀ ω, avgCol (s₀ ω).V = avgCol (s₀ ω).M) (t : ℕ) :
    let γ := motefConstCGam * α * ρ
    let lmb := motefConstCLmb * α * ρ ^ 3 * τ
    let η := motefConstCEta * α * ρ ^ 3 * τ / L
    let S := motefIter γ η lmb W Ch Cg g s₀
    motefStdLyapunov f gradF L fStar ρ τ μ S (t + 1) ≤
      motefStdLyapunov f gradF L fStar ρ τ μ S t -
        (motefConstCEta * α * ρ ^ 3 * τ / (2 * L)) * expectedGradSq gradF μ S t -
        (motefConstC7 * L * α / (ρ * τ * (n : ℝ))) * Omega3_err μ S t +
        (motefConstCLmb ^ 2 * motefConstC1 * α ^ 2 * ρ ^ 6 / ((n : ℝ) * L)) * τ ^ 2 * σ ^ 2 +
        τ ^ 3 * σ ^ 2 *
          (3 * motefConstC4 * ρ + motefConstC2 * α * ρ ^ 2 +
            3 * motefConstC6 / motefConstCGam) *
          (2 * motefConstCLmb ^ 2 * α * ρ ^ 4 / L) := by
  dsimp only
  have hα₀ := hCh.alpha_pos; have hα₁ := hCh.alpha_le_one
  have hρ₀ := hW.rho_pos; have hρ₁ := hW.rho_le_one
  have hL₀ := hL.pos; have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.2 (NeZero.pos n)
  let γ := motefConstCGam * α * ρ
  let lmb := motefConstCLmb * α * ρ ^ 3 * τ
  let η := motefConstCEta * α * ρ ^ 3 * τ / L
  let S := motefIter γ η lmb W Ch Cg g s₀
  have hm_gam : α ^ 1 * ρ ^ 1 * τ ^ 0 ≤ 1 := mono_le_one hα₀ hα₁ hρ₀ hρ₁ hτ₀ hτ₁ 1 1 0
  have hm_lmb : α ^ 1 * ρ ^ 3 * τ ^ 1 ≤ 1 := mono_le_one hα₀ hα₁ hρ₀ hρ₁ hτ₀ hτ₁ 1 3 1
  have hm020 : α ^ 0 * ρ ^ 2 * τ ^ 0 ≤ 1 := mono_le_one hα₀ hα₁ hρ₀ hρ₁ hτ₀ hτ₁ 0 2 0
  have hm001 : α ^ 0 * ρ ^ 0 * τ ^ 1 ≤ 1 := mono_le_one hα₀ hα₁ hρ₀ hρ₁ hτ₀ hτ₁ 0 0 1
  have hm021 : α ^ 0 * ρ ^ 2 * τ ^ 1 ≤ 1 := mono_le_one hα₀ hα₁ hρ₀ hρ₁ hτ₀ hτ₁ 0 2 1
  have hm042 : α ^ 0 * ρ ^ 4 * τ ^ 2 ≤ 1 := mono_le_one hα₀ hα₁ hρ₀ hρ₁ hτ₀ hτ₁ 0 4 2
  have hm264 : α ^ 2 * ρ ^ 6 * τ ^ 4 ≤ 1 := mono_le_one hα₀ hα₁ hρ₀ hρ₁ hτ₀ hτ₁ 2 6 4
  have hm284 : α ^ 2 * ρ ^ 8 * τ ^ 4 ≤ 1 := mono_le_one hα₀ hα₁ hρ₀ hρ₁ hτ₀ hτ₁ 2 8 4
  have hm2104 : α ^ 2 * ρ ^ 10 * τ ^ 4 ≤ 1 := mono_le_one hα₀ hα₁ hρ₀ hρ₁ hτ₀ hτ₁ 2 10 4
  simp only [pow_zero, pow_one, one_mul, mul_one] at hm_gam hm_lmb hm020 hm001 hm021 hm042
  have hγ₀ : 0 < γ := by dsimp [γ]; rw [motefConstCGam]; positivity
  have hγ₁ : γ ≤ 1 := by dsimp [γ]; rw [motefConstCGam]; linarith only [hm_gam]
  have hl₀ : 0 < lmb := by dsimp [lmb]; rw [motefConstCLmb]; positivity
  have hl₁ : lmb ≤ 1 := by
    dsimp [lmb]; rw [motefConstCLmb]
    linarith only [hm_lmb, show (1 / 200) * α * ρ ^ 3 * τ = (1 / 200) * (α * ρ ^ 3 * τ) by ring]
  have hη : 0 ≤ η := by dsimp [η]; rw [motefConstCEta]; positivity
  have hS_t := stateMemLp_motefIter hCh hCg hG hs₀ γ η lmb W t
  have hS_succ := stateMemLp_motefIter hCh hCg hG hs₀ γ η lmb W (t + 1)
  let w₁ := motefConstC1 / ((n : ℝ) ^ 2 * L)
  let w₂ := motefConstC2 * τ / ((n : ℝ) * L)
  let w₃ := motefConstC3 * L / (ρ ^ 3 * (n : ℝ) * τ)
  let w₄ := motefConstC4 * τ / (ρ * (n : ℝ) * L)
  let w₅ := motefConstC5 * L / (ρ ^ 3 * (n : ℝ) * τ)
  let w₆ := motefConstC6 * τ / (ρ * (n : ℝ) * L)
  have hw₁ : 0 ≤ w₁ := by dsimp [w₁]; rw [motefConstC1]; positivity
  have hw₂ : 0 ≤ w₂ := by dsimp [w₂]; rw [motefConstC2]; positivity
  have hw₃ : 0 ≤ w₃ := by dsimp [w₃]; rw [motefConstC3]; positivity
  have hw₄ : 0 ≤ w₄ := by dsimp [w₄]; rw [motefConstC4]; positivity
  have hw₅ : 0 ≤ w₅ := by dsimp [w₅]; rw [motefConstC5]; positivity
  have hw₆ : 0 ≤ w₆ := by dsimp [w₆]; rw [motefConstC6]; positivity
  have hcol1 : (1 - lmb) * w₁ + η / (n : ℝ) ^ 2 ≤ w₁ := by
    have heq : w₁ - ((1 - lmb) * w₁ + η / (n : ℝ) ^ 2) = 0 := by
      simp only [w₁, lmb, η, motefConstCLmb, motefConstC1, motefConstCEta]
      field_simp [hL₀.ne', hn₀.ne']; ring
    linarith only [heq]
  have hcol2 :
      (1 - lmb) * w₂ + (12 * lmb ^ 2 / α) * w₄ + (12 * lmb ^ 2 / (γ * ρ)) * w₆ ≤ w₂ := by
    rw [← sub_nonneg]
    exact (mul_nonneg (by positivity : 0 ≤ α * ρ ^ 3 * τ ^ 2 / ((n : ℝ) * L))
      (by linarith only [hm001, hm021] :
        0 ≤ 13 / 40000000 - (3 / 10000000) * τ - (3 / 4000000000) * (ρ ^ 2 * τ))).trans_eq
      (by simp only [w₂, w₄, w₆, lmb, γ, motefConstCLmb, motefConstCGam, motefConstC2,
        motefConstC4, motefConstC6]; field_simp [hα₀.ne', hρ₀.ne', hL₀.ne', hn₀.ne']; ring)
  have hcol3 :
      (12 * L ^ 2 * (n : ℝ) * γ ^ 2 / lmb) * w₁ + (12 * L ^ 2 * γ ^ 2 / lmb) * w₂ +
        (1 - α / 2 + 24 * γ ^ 2 / α) * w₃ + (144 * lmb ^ 2 * γ ^ 2 * L ^ 2 / α) * w₄ +
        (24 * γ / ρ) * w₅ + (144 * γ * lmb ^ 2 * L ^ 2 / ρ) * w₆ ≤ w₃ := by
    rw [← sub_nonneg]
    exact (mul_nonneg (by positivity : 0 ≤ L * α / (ρ ^ 3 * (n : ℝ) * τ))
      (by linarith only [hm020, hm021, hm284, hm2104] :
        0 ≤ 71 / 5000 - (3 / 20000) * ρ ^ 2 - (39 / 10000000) * (ρ ^ 2 * τ) -
          (9 / 100000000000) * (α ^ 2 * ρ ^ 8 * τ ^ 4) -
          (9 / 40000000000000) * (α ^ 2 * ρ ^ 10 * τ ^ 4))).trans_eq
      (by simp only [w₁, w₂, w₃, w₄, w₅, w₆, lmb, γ, motefConstCLmb, motefConstCGam,
        motefConstC1, motefConstC2, motefConstC3, motefConstC4, motefConstC5, motefConstC6]
          field_simp [hα₀.ne', hρ₀.ne', hτ₀.ne', hL₀.ne', hn₀.ne']; ring)
  have hcol4 : (1 - α / 2 + 24 * γ ^ 2 / α) * w₄ + (24 * γ / ρ) * w₆ ≤ w₄ := by
    rw [← sub_nonneg]
    exact (mul_nonneg (by positivity : 0 ≤ α * τ / (ρ * (n : ℝ) * L))
      (by linarith only [hm020] : 0 ≤ 13 / 20000000 - (3 / 2000000000) * ρ ^ 2)).trans_eq
      (by simp only [w₄, w₆, γ, motefConstCGam, motefConstC4, motefConstC6]
          field_simp [hα₀.ne', hρ₀.ne', hL₀.ne', hn₀.ne']; ring)
  have hcol5 :
      (12 * L ^ 2 * (n : ℝ) * γ ^ 2 / lmb) * w₁ + (12 * L ^ 2 * γ ^ 2 / lmb) * w₂ +
        (24 * γ ^ 2 / α) * w₃ + (144 * lmb ^ 2 * γ ^ 2 * L ^ 2 / α) * w₄ +
        (1 - γ * ρ / 2) * w₅ + (144 * γ * lmb ^ 2 * L ^ 2 / ρ) * w₆ +
        η * L ^ 2 / (n : ℝ) ≤ w₅ - motefConstC7 * L * α / (ρ * τ * (n : ℝ)) := by
    rw [← sub_nonneg]
    exact (mul_nonneg (by positivity : 0 ≤ L * α / (ρ * (n : ℝ) * τ))
      (by linarith only [hm001, hm042, hm264, hm284] :
        0 ≤ 1 / 40000 - (39 / 10000000) * τ - (1 / 100000) * (ρ ^ 4 * τ ^ 2) -
          (9 / 100000000000) * (α ^ 2 * ρ ^ 6 * τ ^ 4) -
          (9 / 40000000000000) * (α ^ 2 * ρ ^ 8 * τ ^ 4))).trans_eq
      (by simp only [w₁, w₂, w₃, w₄, w₅, w₆, lmb, γ, η, motefConstCLmb, motefConstCGam,
        motefConstCEta, motefConstC1, motefConstC2, motefConstC3, motefConstC4, motefConstC5,
        motefConstC6, motefConstC7]
          field_simp [hα₀.ne', hρ₀.ne', hτ₀.ne', hL₀.ne', hn₀.ne']; ring)
  have hcol6 :
      (3 * L ^ 2 * (n : ℝ) * η ^ 2 / lmb) * w₁ + (3 * L ^ 2 * η ^ 2 / lmb) * w₂ +
        (6 * η ^ 2 / α) * w₃ + (24 * γ ^ 2 / α + 36 * lmb ^ 2 * η ^ 2 * L ^ 2 / α) * w₄ +
        (6 * η ^ 2 / (γ * ρ)) * w₅ +
        (1 - γ * ρ / 2 + 36 * lmb ^ 2 * η ^ 2 * L ^ 2 / (γ * ρ)) * w₆ ≤ w₆ := by
    rw [← sub_nonneg]
    exact (mul_nonneg (by positivity : 0 ≤ α * ρ * τ / ((n : ℝ) * L))
      (by linarith only [hm020, hm021, hm284, hm2104] :
        0 ≤ 1 / 5000000000 - (3 / 20000000000) * ρ ^ 2 -
          (39 / 10000000000000) * (ρ ^ 2 * τ) -
          (9 / 100000000000000000) * (α ^ 2 * ρ ^ 8 * τ ^ 4) -
          (9 / 40000000000000000000) * (α ^ 2 * ρ ^ 10 * τ ^ 4))).trans_eq
      (by simp only [w₁, w₂, w₃, w₄, w₅, w₆, lmb, γ, η, motefConstCLmb, motefConstCGam,
        motefConstCEta, motefConstC1, motefConstC2, motefConstC3, motefConstC4, motefConstC5,
        motefConstC6]; field_simp [hα₀.ne', hρ₀.ne', hτ₀.ne', hL₀.ne', hn₀.ne']; ring)
  have hcol7 :
      (3 * L ^ 2 * (n : ℝ) ^ 2 * η ^ 2 / lmb) * w₁ + (3 * L ^ 2 * (n : ℝ) * η ^ 2 / lmb) * w₂ +
        (6 * η ^ 2 * (n : ℝ) / α) * w₃ + (36 * η ^ 2 * lmb ^ 2 * L ^ 2 * (n : ℝ) / α) * w₄ +
        (36 * η ^ 2 * lmb ^ 2 * L ^ 2 * (n : ℝ) / (γ * ρ)) * w₆ ≤ η / 2 - η ^ 2 * L / 2 := by
    rw [← sub_nonneg]
    exact (mul_nonneg (by positivity : 0 ≤ α * ρ ^ 3 * τ / L)
      (by linarith only [hm001, hm_lmb, hm264, hm284] :
        0 ≤ 99997 / 20000000000 - (39 / 10000000000000) * τ -
          (1 / 20000000000) * (α * ρ ^ 3 * τ) -
          (9 / 100000000000000000) * (α ^ 2 * ρ ^ 6 * τ ^ 4) -
          (9 / 40000000000000000000) * (α ^ 2 * ρ ^ 8 * τ ^ 4))).trans_eq
      (by simp only [w₁, w₂, w₃, w₄, w₆, lmb, γ, η, motefConstCLmb, motefConstCGam,
        motefConstCEta, motefConstC1, motefConstC2, motefConstC3, motefConstC4, motefConstC6]
          field_simp [hα₀.ne', hρ₀.ne', hτ₀.ne', hL₀.ne', hn₀.ne']; ring)
  have hstep := motefLyapunov_step_le hγ₀ hγ₁ hl₀ hl₁ hη hW fStar hL hCh hCg hG hinit t
    hS_t hS_succ hw₁ hw₂ hw₃ hw₄ hw₅ hw₆ hcol1 hcol2 hcol3 hcol4 hcol5 hcol6 hcol7
  have hnoise_le :
      (w₁ + w₂ + (6 / α) * w₄ + w₆) * lmb ^ 2 * (n : ℝ) * σ ^ 2 ≤
        (motefConstCLmb ^ 2 * motefConstC1 * α ^ 2 * ρ ^ 6 / ((n : ℝ) * L)) * τ ^ 2 * σ ^ 2 +
          τ ^ 3 * σ ^ 2 *
            (3 * motefConstC4 * ρ + motefConstC2 * α * ρ ^ 2 +
              3 * motefConstC6 / motefConstCGam) *
            (2 * motefConstCLmb ^ 2 * α * ρ ^ 4 / L) := by
    rw [← sub_nonneg]
    have hm_ar := mul_nonneg (mul_nonneg (sq_nonneg (motefConstCLmb * σ)) (pow_nonneg hτ₀.le 3))
      (mul_nonneg (mul_nonneg hα₀.le (pow_nonneg hρ₀.le 4)) (inv_nonneg.2 hL₀.le))
    have hrem : 0 ≤ (1200 - α * ρ) * motefConstC6 + motefConstC2 * α * ρ ^ 2 := by
      rw [motefConstC6, motefConstC2]
      have h12 : 0 ≤ 1200 - α * ρ := by linarith only [hm_gam]
      positivity
    exact (mul_nonneg hm_ar hrem).trans_eq
      (by simp only [w₁, w₂, w₄, w₆, lmb, motefConstCGam, motefConstCLmb, motefConstC1,
        motefConstC2, motefConstC4, motefConstC6]
          field_simp [hα₀.ne', hρ₀.ne', hL₀.ne', hn₀.ne']; ring)
  have heta_eq : (η / 2) * expectedGradSq gradF μ S t =
      (motefConstCEta * α * ρ ^ 3 * τ / (2 * L)) * expectedGradSq gradF μ S t := by
    dsimp only [η]; ring
  rw [motefStdLyapunov_def, motefLyapunov_def, motefStdLyapunov_def, motefLyapunov_def]
  change _ ≤ _ + _ at hstep
  dsimp only [γ, lmb, η, S, w₁, w₂, w₃, w₄, w₅, w₆] at hstep hnoise_le heta_eq ⊢
  linarith only [hstep, hnoise_le, heta_eq]

/-- Lemma 1 (`\label{lem:descent_lyapunov_beerm}`, lines 335–345, 1127–1139): one-step descent of
the standard `MoTEF` Lyapunov functional `Φ^t = motefStdLyapunov ... t`. -/
theorem descent_motefStdLyapunov [NeZero n] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L α ρ σ τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ ≤ 1)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsMixingMatrix W ρ)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (fStar : ℝ)
    (hL : IsLocalSmooth L f gradF)
    {Ch Cg g : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {s₀ : Ω → MotefState d n}
    (hCh : IsAdaptedContractiveCompressor Ch μ (DependsOnHistory s₀ Ch Cg g) α)
    (hCg : IsAdaptedContractiveCompressor Cg μ (DependsOnPostGradHistory s₀ Ch Cg g) α)
    (hG : IsAdaptedStochasticGradOracle gradF s₀ Ch Cg g μ σ)
    (hs₀ : StateMemLp s₀ μ) (hinit : ∀ ω, avgCol (s₀ ω).V = avgCol (s₀ ω).M) (t : ℕ) :
    let γ := motefConstCGam * α * ρ
    let lmb := motefConstCLmb * α * ρ ^ 3 * τ
    let η := motefConstCEta * α * ρ ^ 3 * τ / L
    let S := motefIter γ η lmb W Ch Cg g s₀
    motefStdLyapunov f gradF L fStar ρ τ μ S (t + 1) ≤
      motefStdLyapunov f gradF L fStar ρ τ μ S t -
        (motefConstCEta * α * ρ ^ 3 * τ / (2 * L)) * expectedGradSq gradF μ S t +
        (motefConstCLmb ^ 2 * motefConstC1 * α ^ 2 * ρ ^ 6 / ((n : ℝ) * L)) * τ ^ 2 * σ ^ 2 +
        τ ^ 3 * σ ^ 2 *
          (3 * motefConstC4 * ρ + motefConstC2 * α * ρ ^ 2 +
            3 * motefConstC6 / motefConstCGam) *
          (2 * motefConstCLmb ^ 2 * α * ρ ^ 4 / L) := by
  dsimp only
  have hc := descent_motefStdLyapunov_consensus hτ₀ hτ₁ hW fStar hL hCh hCg hG hs₀ hinit t
  dsimp only at hc
  have hO3_nn :
      0 ≤ (motefConstC7 * L * α / (ρ * τ * (n : ℝ))) *
        Omega3_err μ (motefIter (motefConstCGam * α * ρ)
          (motefConstCEta * α * ρ ^ 3 * τ / L) (motefConstCLmb * α * ρ ^ 3 * τ)
          W Ch Cg g s₀) t := by
    have hα₀ := hCh.alpha_pos; have hρ₀ := hW.rho_pos; have hL₀ := hL.pos
    have hc7 : 0 ≤ motefConstC7 := by norm_num [motefConstC7]
    exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg hc7 hL₀.le) hα₀.le)
      (mul_nonneg (mul_nonneg hρ₀.le hτ₀.le) (Nat.cast_nonneg n))) (Omega3_err_nonneg μ _ t)
  linarith only [hc, hO3_nn]

end StdDescent

end Papers.arxiv_2405_20114
