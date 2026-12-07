module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rustem Islamov, Yuan Gao, Sebastian U.
   Stich, "Towards Faster Decentralized Stochastic Optimization with Communication Compression",
   arXiv:2405.20114 (v2), https://arxiv.org/abs/2405.20114. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_20114.Defs
public import Papers.arxiv_2405_20114.Compressors
public import Papers.arxiv_2405_20114.Algorithms
public import Papers.arxiv_2405_20114.Oracles
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Shared Descent and Contraction Lemmas for Gradient Tracking with Error Feedback

Formalization in Lean with standard Lean axioms of the shared one-step descent inequalities and
iterate/tracking displacement bounds used by both `MoTEF` and `MoTEF-VR` in `arXiv:2405.20114v2`.

## Main declarations

* `Papers.arxiv_2405_20114.integral_frobenius_norm_add_sq_eq`: Pythagorean identity in `L^2(μ)`
  for Frobenius-orthogonal random matrices.
* `Papers.arxiv_2405_20114.descent_Ft`: Lemma 7, one-step objective
  descent on `F_err f fStar μ S (t + 1)`.
* `Papers.arxiv_2405_20114.descent_Omega1`, `Papers.arxiv_2405_20114.descent_Omega2`:
  Lemmas 10 and 11, contraction of
  error-feedback compression errors `Ω_1^t` and `Ω_2^t`.
* `Papers.arxiv_2405_20114.descent_Omega3`,
  `Papers.arxiv_2405_20114.descent_Omega3_simplified`: Lemma 12,
  contraction of primal consensus error `Ω_3^t`.
* `Papers.arxiv_2405_20114.descent_Omega4`,
  `Papers.arxiv_2405_20114.descent_Omega4_orthogonal`: Lemma 13,
  standard and conditionally orthogonal contraction bounds for gradient-tracking consensus error
  `Ω_4^t`.
* `integral_norm_nextX_sub_sq_le`: Lemma 14, iterate displacement bound `𝔼[‖X^{t+1} - X^t‖_F^2]`.
* `integral_norm_tracking_V_sub_sq_le`: Lemma 16, gradient-tracking displacement bound
  `𝔼[‖V^{t+1} - V^t‖_F^2]`.

## Source correspondence

* Appendix B:
  * Lemma 7 (`\label{lem:descent_Ft}`, lines 736–776): `descent_Ft`.
  * Lemma 10 (`\label{lem:descent_Omega1}`, lines 825–830): `descent_Omega1`.
  * Lemma 11 (`\label{lem:descent_Omega2}`, lines 841–850): `descent_Omega2`.
  * Lemma 12 (`\label{lem:descent_Omega3}`, lines 852–875): `descent_Omega3`,
    `descent_Omega3_simplified`.
  * Lemma 13 (`\label{lem:descent_Omega4}`, lines 877–894): `descent_Omega4`,
    `descent_Omega4_orthogonal`.
  * Lemma 14 (`\label{lem:iterates_bound}`, lines 896–901): `integral_norm_nextX_sub_sq_le`.
  * Lemma 16 (`\label{lem:vt_bound}`, lines 920–940): `integral_norm_tracking_V_sub_sq_le`.

## Formalization Notes

None in this module (note line 742 of `arXiv:2405.20114v2` prints `-(-\eta/2 - \eta^2 L/2)` in
the intermediate derivation of Lemma 7, whereas line 1082 uses the intended coefficient
`-(\eta/2 - \eta^2 L/2)` proved in `descent_Ft`).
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

private lemma one_sub_mul_norm_add_sq_le {E : Type*} [SeminormedAddCommGroup E]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (a b : E) :
    (1 - α) * ‖a + b‖ ^ 2 ≤ (1 - α / 2) * ‖a‖ ^ 2 + (2 / α) * ‖b‖ ^ 2 := by
  have h1 : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  have hmul : (1 - α) * ‖a + b‖ ^ 2 ≤ (1 - α) * (‖a‖ + ‖b‖) ^ 2 :=
    mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hα₁)
  have hsq : 0 ≤ (α * ‖a‖ - 2 * (1 - α) * ‖b‖) ^ 2 := sq_nonneg _
  have hrem : 0 ≤ 2 * α * (3 - α) * ‖b‖ ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hα₀.le) (by linarith)) (sq_nonneg _)
  have hid :
      2 * α * ((1 - α / 2) * ‖a‖ ^ 2 + (2 / α) * ‖b‖ ^ 2 - (1 - α) * (‖a‖ + ‖b‖) ^ 2) =
        (α * ‖a‖ - 2 * (1 - α) * ‖b‖) ^ 2 + 2 * α * (3 - α) * ‖b‖ ^ 2 := by
    field_simp [hα₀.ne']
    ring
  have hsum :
      0 ≤ (α * ‖a‖ - 2 * (1 - α) * ‖b‖) ^ 2 + 2 * α * (3 - α) * ‖b‖ ^ 2 :=
    add_nonneg hsq hrem
  rw [← hid] at hsum
  have hnonneg :
      0 ≤ (1 - α / 2) * ‖a‖ ^ 2 + (2 / α) * ‖b‖ ^ 2 - (1 - α) * (‖a‖ + ‖b‖) ^ 2 :=
    nonneg_of_mul_nonneg_right hsum (by positivity)
  linarith

private lemma norm_add_sq_le_contractive {E : Type*} [SeminormedAddCommGroup E]
    {r : ℝ} (hr₀ : 0 < r) {a' a b : E}
    (ha' : ‖a'‖ ^ 2 ≤ (1 - r) * ‖a‖ ^ 2) :
    ‖a' + b‖ ^ 2 ≤ (1 - r / 2) * ‖a‖ ^ 2 + (1 + 2 / r) * ‖b‖ ^ 2 := by
  have h1 : ‖a' + b‖ ^ 2 ≤ (‖a'‖ + ‖b‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a' b) 2
  have ha'_sq : ‖a'‖ ^ 2 ≤ ‖a‖ ^ 2 := by nlinarith [sq_nonneg ‖a‖]
  have ha'_le : ‖a'‖ ≤ ‖a‖ := by nlinarith [norm_nonneg a', norm_nonneg a]
  have hcross : ‖a'‖ * ‖b‖ ≤ ‖a‖ * ‖b‖ := mul_le_mul_of_nonneg_right ha'_le (norm_nonneg b)
  have hsq : 0 ≤ (r * ‖a‖ - 2 * ‖b‖) ^ 2 := sq_nonneg _
  have hid :
      2 * r * ((1 - r / 2) * ‖a‖ ^ 2 + (1 + 2 / r) * ‖b‖ ^ 2 -
        ((1 - r) * ‖a‖ ^ 2 + 2 * (‖a‖ * ‖b‖) + ‖b‖ ^ 2)) =
        (r * ‖a‖ - 2 * ‖b‖) ^ 2 := by
    field_simp [hr₀.ne']
    ring
  have hnonneg :
      0 ≤ (1 - r / 2) * ‖a‖ ^ 2 + (1 + 2 / r) * ‖b‖ ^ 2 -
        ((1 - r) * ‖a‖ ^ 2 + 2 * (‖a‖ * ‖b‖) + ‖b‖ ^ 2) :=
    nonneg_of_mul_nonneg_right (hid.symm ▸ hsq) (by positivity)
  nlinarith [h1, ha', hcross, hnonneg]

private lemma one_add_two_div_le_three_div {r : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ 1) :
    1 + 2 / r ≤ 3 / r := by
  have h1 : 1 + 2 / r = (r + 2) / r := by field_simp [hr₀.ne']
  rw [h1]
  exact div_le_div_of_nonneg_right (by linarith) hr₀.le

private lemma norm_add_sq_le_two {E : Type*} [SeminormedAddCommGroup E] (a b : E) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h1 : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  have hsq : 0 ≤ (‖a‖ - ‖b‖) ^ 2 := sq_nonneg _
  nlinarith

private lemma norm_add_sq_le_three {E : Type*} [SeminormedAddCommGroup E] (a b c : E) :
    ‖a + b + c‖ ^ 2 ≤ 3 * ‖a‖ ^ 2 + 3 * ‖b‖ ^ 2 + 3 * ‖c‖ ^ 2 := by
  have htri : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ :=
    (norm_add_le (a + b) c).trans (add_le_add (norm_add_le a b) le_rfl)
  have h1 : ‖a + b + c‖ ^ 2 ≤ (‖a‖ + ‖b‖ + ‖c‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have h12 : 0 ≤ (‖a‖ - ‖b‖) ^ 2 := sq_nonneg _
  have h23 : 0 ≤ (‖b‖ - ‖c‖) ^ 2 := sq_nonneg _
  have h31 : 0 ≤ (‖c‖ - ‖a‖) ^ 2 := sq_nonneg _
  nlinarith

/-- Pythagorean identity in `L^2(μ)` for Frobenius-orthogonal random matrices. -/
theorem integral_frobenius_norm_add_sq_eq {μ : Measure Ω}
    {A B : Ω → Matrix (Fin d) (Fin n) ℝ}
    (hA : MatrixMemLp A μ) (hB : MatrixMemLp B μ)
    (hortho : (∫ ω, ⟪A ω, B ω⟫_ℝ ∂μ) = 0) :
    (∫ ω, ‖A ω + B ω‖ ^ 2 ∂μ) = (∫ ω, ‖A ω‖ ^ 2 ∂μ) + ∫ ω, ‖B ω‖ ^ 2 ∂μ := by
  have hA2 : Integrable (fun ω ↦ ‖A ω‖ ^ 2) μ := hA.integrable_frobenius_norm_sq
  have hB2 : Integrable (fun ω ↦ ‖B ω‖ ^ 2) μ := hB.integrable_frobenius_norm_sq
  have hAB : Integrable (fun ω ↦ 2 * ⟪A ω, B ω⟫_ℝ) μ :=
    (hA.integrable_frobenius_inner hB).const_mul 2
  have hA2AB : Integrable (fun ω ↦ ‖A ω‖ ^ 2 + 2 * ⟪A ω, B ω⟫_ℝ) μ := hA2.add hAB
  have hpt (ω : Ω) : ‖A ω + B ω‖ ^ 2 = (‖A ω‖ ^ 2 + 2 * ⟪A ω, B ω⟫_ℝ) + ‖B ω‖ ^ 2 :=
    @norm_add_sq_real (Matrix (Fin d) (Fin n) ℝ) _ _ (A ω) (B ω)
  simp_rw [hpt]
  rw [integral_add hA2AB hB2, integral_add hA2 hAB, integral_const_mul, hortho, mul_zero,
    add_zero]

end Helpers

/-! ### Lemma 7: General non-convex descent on `F^t` -/

section ObjectiveDescent

variable {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Lemma 7 (`\label{lem:descent_Ft}`, lines 736–776, sharp form matching line 1082): one-step
descent of the expected objective gap `F_err f fStar μ S (t + 1)` under local `L`-smoothness
and the average-iterate update `avgCol (S (t + 1) ω).X = avgCol (S t ω).X - η • avgCol (S t ω).V`.
-/
theorem descent_Ft [NeZero n] {μ : Measure Ω} [IsProbabilityMeasure μ] {L η : ℝ}
    (hη : 0 ≤ η) {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (fStar : ℝ)
    (hL : IsLocalSmooth L f gradF) {S : ℕ → Ω → MotefState d n} (t : ℕ)
    (hS_t : StateMemLp (S t) μ) (hS_succ : StateMemLp (S (t + 1)) μ)
    (hVM : ∀ ω, avgCol (S t ω).V = avgCol (S t ω).M)
    (hX : ∀ ω, avgCol (S (t + 1) ω).X = avgCol (S t ω).X - η • avgCol (S t ω).V) :
    F_err f fStar μ S (t + 1) ≤
      F_err f fStar μ S t - (η / 2) * expectedGradSq gradF μ S t +
        (η / (n : ℝ) ^ 2) * hatG_err gradF μ S t +
        (η * L ^ 2 / (n : ℝ)) * Omega3_err μ S t -
        (η / 2 - η ^ 2 * L / 2) * Omega5_err μ S t := by
  have hsmooth := hL.hasLipschitzGrad_globalObj
  have hpt (ω : Ω) :
      globalObj f (avgCol (S (t + 1) ω).X) - fStar ≤
        (((globalObj f (avgCol (S t ω).X) - fStar) -
          (η / 2) * ‖globalGrad gradF (avgCol (S t ω).X)‖ ^ 2) +
          (η / (n : ℝ) ^ 2) * ‖sumCols (gradMatrix gradF (S t ω).X) - sumCols (S t ω).M‖ ^ 2) +
          (η * L ^ 2 / (n : ℝ)) * ‖(S t ω).X - replicateCol (avgCol (S t ω).X)‖ ^ 2 -
          (η / 2 - η ^ 2 * L / 2) * ‖avgCol (S t ω).V‖ ^ 2 := by
    let xbar := avgCol (S t ω).X
    let vbar := avgCol (S t ω).V
    let gbar := globalGrad gradF xbar
    have hdesc := hsmooth.apply_le_add_inner_add_div_norm_sq xbar (avgCol (S (t + 1) ω).X)
    have hdiff : avgCol (S (t + 1) ω).X - xbar = -(η • vbar) := by
      rw [hX ω]; exact sub_sub_cancel_left xbar (η • vbar)
    rw [hdiff, inner_neg_right, inner_smul_right, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs] at hdesc
    have hsub_sq := norm_sub_sq_real gbar vbar
    have hsplit : gbar - vbar =
        (gbar - avgCol (gradMatrix gradF (S t ω).X)) +
          (avgCol (gradMatrix gradF (S t ω).X) - avgCol (S t ω).M) := by
      rw [← hVM ω]; abel
    have htwo : ‖gbar - vbar‖ ^ 2 ≤
        2 * ‖gbar - avgCol (gradMatrix gradF (S t ω).X)‖ ^ 2 +
          2 * ‖avgCol (gradMatrix gradF (S t ω).X) - avgCol (S t ω).M‖ ^ 2 := by
      rw [hsplit]; exact norm_add_sq_le_two _ _
    have hcons := hL.norm_globalGrad_avgCol_sub_avgCol_gradMatrix_sq_le (S t ω).X
    have havg : ‖avgCol (gradMatrix gradF (S t ω).X) - avgCol (S t ω).M‖ ^ 2 =
        (1 / (n : ℝ) ^ 2) * ‖sumCols (gradMatrix gradF (S t ω).X) - sumCols (S t ω).M‖ ^ 2 := by
      rw [avgCol_def, avgCol_def, ← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    have hcomb : (η / 2) * ‖gbar - vbar‖ ^ 2 ≤
        (η * L ^ 2 / (n : ℝ)) * ‖(S t ω).X - replicateCol xbar‖ ^ 2 +
          (η / (n : ℝ) ^ 2) * ‖sumCols (gradMatrix gradF (S t ω).X) - sumCols (S t ω).M‖ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left htwo (by positivity : 0 ≤ η / 2)
      have hcons_mul := mul_le_mul_of_nonneg_left hcons hη
      linarith [show η / 2 * (2 * ‖gbar - avgCol (gradMatrix gradF (S t ω).X)‖ ^ 2 +
          2 * ‖avgCol (gradMatrix gradF (S t ω).X) - avgCol (S t ω).M‖ ^ 2) =
          η * ‖gbar - avgCol (gradMatrix gradF (S t ω).X)‖ ^ 2 +
          (η / (n : ℝ) ^ 2) * ‖sumCols (gradMatrix gradF (S t ω).X) - sumCols (S t ω).M‖ ^ 2 by
        rw [havg]; ring,
        show η * ((L ^ 2 / (n : ℝ)) * ‖(S t ω).X - replicateCol xbar‖ ^ 2) =
          (η * L ^ 2 / (n : ℝ)) * ‖(S t ω).X - replicateCol xbar‖ ^ 2 by ring]
    have halg : -(η * ⟪gbar, vbar⟫_ℝ) + L / 2 * (η ^ 2 * ‖vbar‖ ^ 2) =
        -(η / 2) * ‖gbar‖ ^ 2 + (η / 2) * ‖gbar - vbar‖ ^ 2 -
          (η / 2 - η ^ 2 * L / 2) * ‖vbar‖ ^ 2 := by
      rw [hsub_sq]; ring
    linarith
  have hi_lhs : Integrable (fun ω ↦ globalObj f (avgCol (S (t + 1) ω).X) - fStar) μ :=
    hL.integrable_globalObj_sub fStar hS_succ.X.avgCol
  have hi_F : Integrable (fun ω ↦ globalObj f (avgCol (S t ω).X) - fStar) μ :=
    hL.integrable_globalObj_sub fStar hS_t.X.avgCol
  have hi_g : Integrable (fun ω ↦ (η / 2) * ‖globalGrad gradF (avgCol (S t ω).X)‖ ^ 2) μ :=
    (memLp_two_integrable_norm_sq (hL.memLp_globalGrad hS_t.X.avgCol)).const_mul _
  have hi_hG : Integrable (fun ω ↦
      (η / (n : ℝ) ^ 2) * ‖sumCols (gradMatrix gradF (S t ω).X) - sumCols (S t ω).M‖ ^ 2) μ :=
    (memLp_two_integrable_norm_sq
      ((hL.matrixMemLp_gradMatrix hS_t.X).sumCols.sub hS_t.M.sumCols)).const_mul _
  have hi_O3 : Integrable (fun ω ↦
      (η * L ^ 2 / (n : ℝ)) * ‖(S t ω).X - replicateCol (avgCol (S t ω).X)‖ ^ 2) μ :=
    (hS_t.X.sub (MatrixMemLp.replicateCol hS_t.X.avgCol)).integrable_frobenius_norm_sq.const_mul _
  have hi_O5 : Integrable (fun ω ↦ (η / 2 - η ^ 2 * L / 2) * ‖avgCol (S t ω).V‖ ^ 2) μ :=
    (memLp_two_integrable_norm_sq hS_t.V.avgCol).const_mul _
  have hi1 : Integrable (fun ω ↦
      (globalObj f (avgCol (S t ω).X) - fStar) -
        (η / 2) * ‖globalGrad gradF (avgCol (S t ω).X)‖ ^ 2) μ := hi_F.sub hi_g
  have hi2 : Integrable (fun ω ↦
      ((globalObj f (avgCol (S t ω).X) - fStar) -
        (η / 2) * ‖globalGrad gradF (avgCol (S t ω).X)‖ ^ 2) +
        (η / (n : ℝ) ^ 2) * ‖sumCols (gradMatrix gradF (S t ω).X) - sumCols (S t ω).M‖ ^ 2) μ :=
    hi1.add hi_hG
  have hi3 : Integrable (fun ω ↦
      (((globalObj f (avgCol (S t ω).X) - fStar) -
        (η / 2) * ‖globalGrad gradF (avgCol (S t ω).X)‖ ^ 2) +
        (η / (n : ℝ) ^ 2) * ‖sumCols (gradMatrix gradF (S t ω).X) - sumCols (S t ω).M‖ ^ 2) +
        (η * L ^ 2 / (n : ℝ)) * ‖(S t ω).X - replicateCol (avgCol (S t ω).X)‖ ^ 2) μ :=
    hi2.add hi_O3
  have hi_rhs : Integrable (fun ω ↦
      (((globalObj f (avgCol (S t ω).X) - fStar) -
        (η / 2) * ‖globalGrad gradF (avgCol (S t ω).X)‖ ^ 2) +
        (η / (n : ℝ) ^ 2) * ‖sumCols (gradMatrix gradF (S t ω).X) - sumCols (S t ω).M‖ ^ 2) +
        (η * L ^ 2 / (n : ℝ)) * ‖(S t ω).X - replicateCol (avgCol (S t ω).X)‖ ^ 2 -
        (η / 2 - η ^ 2 * L / 2) * ‖avgCol (S t ω).V‖ ^ 2) μ :=
    hi3.sub hi_O5
  have hint := integral_mono hi_lhs hi_rhs hpt
  rw [integral_sub hi3 hi_O5, integral_add hi2 hi_O3, integral_add hi1 hi_hG,
    integral_sub hi_F hi_g, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, ← F_err_def, ← F_err_def, ← expectedGradSq_def, ← hatG_err_def,
    ← Omega3_err_def, ← Omega5_err_def] at hint
  exact hint

end ObjectiveDescent

/-! ### Lemmas 10–11: Contraction of error-feedback compression errors `Ω_1^t` and `Ω_2^t` -/

section CompressionDescent

variable {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω]

private lemma descent_compressor_err {μ : Measure Ω}
    {C : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Adapted : ℕ → (Ω → EuclideanSpace ℝ (Fin d)) → Prop} {α : ℝ}
    (hC : IsAdaptedContractiveCompressor C μ Adapted α) (t : ℕ)
    {A B A' B' : Ω → Matrix (Fin d) (Fin n) ℝ}
    (hA : MatrixMemLp A μ) (hB : MatrixMemLp B μ) (hB' : MatrixMemLp B' μ)
    (hupd : ∀ ω, A' ω = A ω + compressMatrix (C t) ω (B' ω - A ω))
    (ha : ∀ i : Fin n, Adapted t (fun ω ↦ colVec (B' ω - A ω) i)) :
    (∫ ω, ‖A' ω - B' ω‖ ^ 2 ∂μ) ≤
      (1 - α / 2) * (∫ ω, ‖A ω - B ω‖ ^ 2 ∂μ) + (2 / α) * ∫ ω, ‖B' ω - B ω‖ ^ 2 ∂μ := by
  have hcomp_eq (ω : Ω) :
      A' ω - B' ω = compressMatrix (C t) ω (B' ω - A ω) - (B' ω - A ω) := by
    rw [hupd ω]; abel
  have hcontr := hC.integral_frobenius_norm_compressMatrix_sub_sq_le t
    (matrixMemLp_iff.1 (hB'.sub hA)) ha
  have hpt (ω : Ω) :
      (1 - α) * ‖B' ω - A ω‖ ^ 2 ≤
        (1 - α / 2) * ‖A ω - B ω‖ ^ 2 + (2 / α) * ‖B' ω - B ω‖ ^ 2 := by
    have hsplit : B' ω - A ω = -((A ω - B ω) + (B ω - B' ω)) := by abel
    rw [hsplit, norm_neg]
    have hle := one_sub_mul_norm_add_sq_le hC.alpha_pos hC.alpha_le_one
      (A ω - B ω) (B ω - B' ω)
    rwa [norm_sub_rev (B ω) (B' ω)] at hle
  have hi_lhs : Integrable (fun ω ↦ (1 - α) * ‖B' ω - A ω‖ ^ 2) μ :=
    (hB'.sub hA).integrable_frobenius_norm_sq.const_mul (1 - α)
  have hi_1 : Integrable (fun ω ↦ (1 - α / 2) * ‖A ω - B ω‖ ^ 2) μ :=
    (hA.sub hB).integrable_frobenius_norm_sq.const_mul (1 - α / 2)
  have hi_2 : Integrable (fun ω ↦ (2 / α) * ‖B' ω - B ω‖ ^ 2) μ :=
    (hB'.sub hB).integrable_frobenius_norm_sq.const_mul (2 / α)
  have hi_rhs : Integrable (fun ω ↦
      (1 - α / 2) * ‖A ω - B ω‖ ^ 2 + (2 / α) * ‖B' ω - B ω‖ ^ 2) μ := hi_1.add hi_2
  have hint := integral_mono hi_lhs hi_rhs hpt
  rw [integral_const_mul, integral_add hi_1 hi_2, integral_const_mul, integral_const_mul] at hint
  simp_rw [hcomp_eq]
  exact hcontr.trans hint

/-- Lemma 10 (`\label{lem:descent_Omega1}`, lines 825–830): one-step contraction of the primal
error-feedback compression error `Ω_1^{t+1} ≤ (1 - α / 2) Ω_1^t + (2 / α) 𝔼[‖X^{t+1} - X^t‖_F^2]`.
-/
theorem descent_Omega1 {μ : Measure Ω}
    {Ch : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Ah : ℕ → (Ω → EuclideanSpace ℝ (Fin d)) → Prop} {α : ℝ}
    (hCh : IsAdaptedContractiveCompressor Ch μ Ah α) {S : ℕ → Ω → MotefState d n} (t : ℕ)
    (hS_t : StateMemLp (S t) μ) (hS_succ : StateMemLp (S (t + 1)) μ)
    (hH : ∀ ω, (S (t + 1) ω).H =
      (S t ω).H + compressMatrix (Ch t) ω ((S (t + 1) ω).X - (S t ω).H))
    (ha : ∀ i : Fin n, Ah t (fun ω ↦ colVec ((S (t + 1) ω).X - (S t ω).H) i)) :
    Omega1_err μ S (t + 1) ≤
      (1 - α / 2) * Omega1_err μ S t + (2 / α) * ∫ ω, ‖(S (t + 1) ω).X - (S t ω).X‖ ^ 2 ∂μ := by
  rw [Omega1_err_def, Omega1_err_def]
  exact descent_compressor_err hCh t hS_t.H hS_t.X hS_succ.X hH ha

/-- Lemma 11 (`\label{lem:descent_Omega2}`, lines 841–850): one-step contraction of the
gradient-tracking error-feedback compression error
`Ω_2^{t+1} ≤ (1 - α / 2) Ω_2^t + (2 / α) 𝔼[‖V^{t+1} - V^t‖_F^2]`. -/
theorem descent_Omega2 {μ : Measure Ω}
    {Cg : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Ag : ℕ → (Ω → EuclideanSpace ℝ (Fin d)) → Prop} {α : ℝ}
    (hCg : IsAdaptedContractiveCompressor Cg μ Ag α) {S : ℕ → Ω → MotefState d n} (t : ℕ)
    (hS_t : StateMemLp (S t) μ) (hS_succ : StateMemLp (S (t + 1)) μ)
    (hG : ∀ ω, (S (t + 1) ω).G =
      (S t ω).G + compressMatrix (Cg t) ω ((S (t + 1) ω).V - (S t ω).G))
    (ha : ∀ i : Fin n, Ag t (fun ω ↦ colVec ((S (t + 1) ω).V - (S t ω).G) i)) :
    Omega2_err μ S (t + 1) ≤
      (1 - α / 2) * Omega2_err μ S t + (2 / α) * ∫ ω, ‖(S (t + 1) ω).V - (S t ω).V‖ ^ 2 ∂μ := by
  rw [Omega2_err_def, Omega2_err_def]
  exact descent_compressor_err hCg t hS_t.G hS_t.V hS_succ.V hG ha

end CompressionDescent

/-! ### Lemmas 12–13: Contraction of consensus errors `Ω_3^t` and `Ω_4^t` -/

section ConsensusDescent

variable {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω]

private lemma mixing_contractive_perturbation_sq_le [NeZero n]
    {W : Matrix (Fin n) (Fin n) ℝ} {ρ γ : ℝ} (hW : IsMixingMatrix W ρ)
    (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) (A B D : Matrix (Fin d) (Fin n) ℝ) :
    ‖(A * (1 + γ • (W - 1)) - replicateCol (avgCol A)) +
        (γ • ((B - A) * (W - 1)) + D)‖ ^ 2 ≤
      (1 - γ * ρ / 2) * ‖A - replicateCol (avgCol A)‖ ^ 2 +
        (1 + 2 / (γ * ρ)) * (2 * γ ^ 2 * 4 * ‖B - A‖ ^ 2 + 2 * ‖D‖ ^ 2) := by
  have hr₀ : 0 < γ * ρ := mul_pos hγ₀ hW.rho_pos
  have hcontr := hW.frobenius_norm_mul_affComb_sub_replicateCol_avgCol_sq_le hγ₀ hγ₁ A
  have hmain := norm_add_sq_le_contractive hr₀ (b := γ • ((B - A) * (W - 1)) + D) hcontr
  have hpert :
      ‖γ • ((B - A) * (W - 1)) + D‖ ^ 2 ≤ 2 * γ ^ 2 * 4 * ‖B - A‖ ^ 2 + 2 * ‖D‖ ^ 2 := by
    have htwo := norm_add_sq_le_two (γ • ((B - A) * (W - 1))) D
    have hspec := hW.frobenius_norm_mul_sub_one_sq_le (B - A)
    have hsmul : ‖γ • ((B - A) * (W - 1))‖ ^ 2 = γ ^ 2 * ‖(B - A) * (W - 1)‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hspec_mul : 2 * (γ ^ 2 * ‖(B - A) * (W - 1)‖ ^ 2) ≤ 2 * γ ^ 2 * 4 * ‖B - A‖ ^ 2 := by
      nlinarith [sq_nonneg γ]
    linarith
  have hfac : 0 ≤ 1 + 2 / (γ * ρ) := by positivity
  linarith [mul_le_mul_of_nonneg_left hpert hfac]

private lemma integral_mixing_contractive_perturbation_sq_le [NeZero n] {μ : Measure Ω}
    {W : Matrix (Fin n) (Fin n) ℝ} {ρ γ : ℝ} (hW : IsMixingMatrix W ρ)
    (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) {A B D : Ω → Matrix (Fin d) (Fin n) ℝ}
    (hA : MatrixMemLp A μ) (hB : MatrixMemLp B μ) (hD : MatrixMemLp D μ) :
    (∫ ω, ‖(A ω * (1 + γ • (W - 1)) - replicateCol (avgCol (A ω))) +
        (γ • ((B ω - A ω) * (W - 1)) + D ω)‖ ^ 2 ∂μ) ≤
      (1 - γ * ρ / 2) * (∫ ω, ‖A ω - replicateCol (avgCol (A ω))‖ ^ 2 ∂μ) +
        (1 + 2 / (γ * ρ)) *
          (2 * γ ^ 2 * 4 * (∫ ω, ‖B ω - A ω‖ ^ 2 ∂μ) + 2 * ∫ ω, ‖D ω‖ ^ 2 ∂μ) := by
  have hpt (ω : Ω) := mixing_contractive_perturbation_sq_le hW hγ₀ hγ₁ (A ω) (B ω) (D ω)
  have hL : MatrixMemLp (fun ω ↦
      (A ω * (1 + γ • (W - 1)) - replicateCol (avgCol (A ω))) +
        (γ • ((B ω - A ω) * (W - 1)) + D ω)) μ :=
    ((hA.mul_const _).sub (MatrixMemLp.replicateCol hA.avgCol)).add
      ((((hB.sub hA).mul_const _).smul γ).add hD)
  have hi_A : Integrable (fun ω ↦ (1 - γ * ρ / 2) * ‖A ω - replicateCol (avgCol (A ω))‖ ^ 2) μ :=
    (hA.sub (MatrixMemLp.replicateCol hA.avgCol)).integrable_frobenius_norm_sq.const_mul _
  have hi_B : Integrable (fun ω ↦ 2 * γ ^ 2 * 4 * ‖B ω - A ω‖ ^ 2) μ :=
    (hB.sub hA).integrable_frobenius_norm_sq.const_mul _
  have hi_D : Integrable (fun ω ↦ 2 * ‖D ω‖ ^ 2) μ :=
    hD.integrable_frobenius_norm_sq.const_mul 2
  have hi_sum : Integrable (fun ω ↦ 2 * γ ^ 2 * 4 * ‖B ω - A ω‖ ^ 2 + 2 * ‖D ω‖ ^ 2) μ :=
    hi_B.add hi_D
  have hi_scaled : Integrable (fun ω ↦
      (1 + 2 / (γ * ρ)) * (2 * γ ^ 2 * 4 * ‖B ω - A ω‖ ^ 2 + 2 * ‖D ω‖ ^ 2)) μ :=
    hi_sum.const_mul _
  have hi_rhs : Integrable (fun ω ↦
      (1 - γ * ρ / 2) * ‖A ω - replicateCol (avgCol (A ω))‖ ^ 2 +
        (1 + 2 / (γ * ρ)) * (2 * γ ^ 2 * 4 * ‖B ω - A ω‖ ^ 2 + 2 * ‖D ω‖ ^ 2)) μ :=
    hi_A.add hi_scaled
  have hint := integral_mono hL.integrable_frobenius_norm_sq hi_rhs hpt
  rw [integral_add hi_A hi_scaled, integral_const_mul, integral_const_mul,
    integral_add hi_B hi_D, integral_const_mul, integral_const_mul] at hint
  exact hint

/-- Lemma 12 (`\label{lem:descent_Omega3}`, lines 852–875): one-step contraction of the primal
consensus error `Ω_3^t`. -/
theorem descent_Omega3 [NeZero n] {μ : Measure Ω}
    {W : Matrix (Fin n) (Fin n) ℝ} {ρ γ η : ℝ} (hW : IsMixingMatrix W ρ)
    (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) {S : ℕ → Ω → MotefState d n} (t : ℕ)
    (hS_t : StateMemLp (S t) μ) (hX : ∀ ω, (S (t + 1) ω).X = nextX γ η W (S t ω)) :
    Omega3_err μ S (t + 1) ≤
      (1 - γ * ρ / 2) * Omega3_err μ S t +
        (1 + 2 / (γ * ρ)) *
          (2 * γ ^ 2 * 4 * Omega1_err μ S t + 2 * η ^ 2 * Omega4_err μ S t) := by
  let D : Ω → Matrix (Fin d) (Fin n) ℝ := fun ω ↦
    (-η) • ((S t ω).V - replicateCol (avgCol (S t ω).V))
  have hD : MatrixMemLp D μ :=
    (hS_t.V.sub (MatrixMemLp.replicateCol hS_t.V.avgCol)).smul (-η)
  have hsplit (ω : Ω) :
      (S (t + 1) ω).X - replicateCol (avgCol (S (t + 1) ω).X) =
        ((S t ω).X * (1 + γ • (W - 1)) - replicateCol (avgCol (S t ω).X)) +
          (γ • (((S t ω).H - (S t ω).X) * (W - 1)) + D ω) := by
    simp only [D]
    rw [hX ω, avgCol_nextX hW, nextX_def, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul,
      Matrix.sub_mul, smul_sub, replicateCol_sub, replicateCol_smul, smul_sub]
    simp_rw [neg_smul]
    abel
  have hint := integral_mixing_contractive_perturbation_sq_le hW hγ₀ hγ₁ hS_t.X hS_t.H hD
  have hD_int :
      (∫ ω, ‖D ω‖ ^ 2 ∂μ) = η ^ 2 * Omega4_err μ S t := by
    have hpt (ω : Ω) : ‖D ω‖ ^ 2 =
        η ^ 2 * ‖(S t ω).V - replicateCol (avgCol (S t ω).V)‖ ^ 2 := by
      simp only [D, norm_smul, Real.norm_eq_abs, abs_neg, mul_pow, sq_abs]
    simp_rw [hpt]
    rw [integral_const_mul, ← Omega4_err_def]
  rw [Omega3_err_def]
  simp_rw [hsplit]
  rw [← Omega3_err_def, ← Omega1_err_def, hD_int, ← mul_assoc] at hint
  exact hint

/-- Simplified corollary of Lemma 12 (`\label{eq:dsvnjwenfowe}`, line 990) using
`1 + 2 / (γ * ρ) ≤ 3 / (γ * ρ)`. -/
theorem descent_Omega3_simplified [NeZero n] {μ : Measure Ω}
    {W : Matrix (Fin n) (Fin n) ℝ} {ρ γ η : ℝ} (hW : IsMixingMatrix W ρ)
    (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) {S : ℕ → Ω → MotefState d n} (t : ℕ)
    (hS_t : StateMemLp (S t) μ) (hX : ∀ ω, (S (t + 1) ω).X = nextX γ η W (S t ω)) :
    Omega3_err μ S (t + 1) ≤
      (1 - γ * ρ / 2) * Omega3_err μ S t +
        (24 * γ / ρ) * Omega1_err μ S t + (6 * η ^ 2 / (γ * ρ)) * Omega4_err μ S t := by
  have h3 := descent_Omega3 hW hγ₀ hγ₁ t hS_t hX
  have hr₀ : 0 < γ * ρ := mul_pos hγ₀ hW.rho_pos
  have hr₁ : γ * ρ ≤ 1 := by nlinarith [hW.rho_pos, hW.rho_le_one]
  have hfac := one_add_two_div_le_three_div hr₀ hr₁
  have hnonneg :
      0 ≤ 2 * γ ^ 2 * 4 * Omega1_err μ S t + 2 * η ^ 2 * Omega4_err μ S t :=
    add_nonneg (mul_nonneg (by positivity) (Omega1_err_nonneg μ S t))
      (mul_nonneg (by positivity) (Omega4_err_nonneg μ S t))
  have hmul := mul_le_mul_of_nonneg_right hfac hnonneg
  have heq :
      3 / (γ * ρ) * (2 * γ ^ 2 * 4 * Omega1_err μ S t + 2 * η ^ 2 * Omega4_err μ S t) =
        (24 * γ / ρ) * Omega1_err μ S t + (6 * η ^ 2 / (γ * ρ)) * Omega4_err μ S t := by
    field_simp [hγ₀.ne', hW.rho_pos.ne']
    ring
  linarith

/-- Lemma 13 (`\label{lem:descent_Omega4}`, lines 877–894): one-step contraction of the
gradient-tracking consensus error `Ω_4^t`. -/
theorem descent_Omega4 [NeZero n] {μ : Measure Ω}
    {W : Matrix (Fin n) (Fin n) ℝ} {ρ γ : ℝ} (hW : IsMixingMatrix W ρ)
    (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) {S : ℕ → Ω → MotefState d n} (t : ℕ)
    (hS_t : StateMemLp (S t) μ) (hS_succ : StateMemLp (S (t + 1)) μ)
    (hV : ∀ ω, (S (t + 1) ω).V =
      (S t ω).V + γ • ((S t ω).G * (W - 1)) + (S (t + 1) ω).M - (S t ω).M) :
    Omega4_err μ S (t + 1) ≤
      (1 - γ * ρ / 2) * Omega4_err μ S t +
        (1 + 2 / (γ * ρ)) *
          (2 * γ ^ 2 * 4 * Omega2_err μ S t + 2 * ∫ ω, ‖(S (t + 1) ω).M - (S t ω).M‖ ^ 2 ∂μ) := by
  have hi_succ :
      Integrable (fun ω ↦ ‖(S (t + 1) ω).V - replicateCol (avgCol (S (t + 1) ω).V)‖ ^ 2) μ :=
    (hS_succ.V.sub (MatrixMemLp.replicateCol hS_succ.V.avgCol)).integrable_frobenius_norm_sq
  have hi_vprev :
      Integrable (fun ω ↦ ‖(S (t + 1) ω).V - replicateCol (avgCol (S t ω).V)‖ ^ 2) μ :=
    (hS_succ.V.sub (MatrixMemLp.replicateCol hS_t.V.avgCol)).integrable_frobenius_norm_sq
  have hle_min :
      Omega4_err μ S (t + 1) ≤
        ∫ ω, ‖(S (t + 1) ω).V - replicateCol (avgCol (S t ω).V)‖ ^ 2 ∂μ := by
    rw [Omega4_err_def]
    exact integral_mono hi_succ hi_vprev
      fun ω ↦ frobenius_norm_sub_replicateCol_avgCol_le (S (t + 1) ω).V (avgCol (S t ω).V)
  have hsplit (ω : Ω) :
      (S (t + 1) ω).V - replicateCol (avgCol (S t ω).V) =
        ((S t ω).V * (1 + γ • (W - 1)) - replicateCol (avgCol (S t ω).V)) +
          (γ • (((S t ω).G - (S t ω).V) * (W - 1)) + ((S (t + 1) ω).M - (S t ω).M)) := by
    rw [hV ω, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.sub_mul, smul_sub]
    abel
  have hint := integral_mixing_contractive_perturbation_sq_le hW hγ₀ hγ₁
    hS_t.V hS_t.G (hS_succ.M.sub hS_t.M)
  simp_rw [hsplit] at hle_min
  rw [← Omega4_err_def, ← Omega2_err_def] at hint
  exact hle_min.trans hint

/-- Orthogonal splitting refinement of Lemma 13: when
`M^{t+1} - M^t = Δ_det + Δ_noise` with `Δ_det` history-adapted at step `t` and `Δ_noise`
orthogonal to all step-`t` history-adapted `L^2(μ)` matrices, the noise term enters without the
`(1 + 2 / (γ * ρ)) * 2` amplification factor. -/
theorem descent_Omega4_orthogonal [NeZero n] {μ : Measure Ω}
    {W : Matrix (Fin n) (Fin n) ℝ} {ρ γ : ℝ} (hW : IsMixingMatrix W ρ)
    (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1)
    {s₀ : Ω → MotefState d n}
    {Ch Cg g : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {S : ℕ → Ω → MotefState d n} (t : ℕ)
    (hS_t : StateMemLp (S t) μ) (hS_succ : StateMemLp (S (t + 1)) μ)
    (hV : ∀ ω, (S (t + 1) ω).V =
      (S t ω).V + γ • ((S t ω).G * (W - 1)) + (S (t + 1) ω).M - (S t ω).M)
    (Δ_det Δ_noise : Ω → Matrix (Fin d) (Fin n) ℝ)
    (hsplit : ∀ ω, (S (t + 1) ω).M - (S t ω).M = Δ_det ω + Δ_noise ω)
    (hdet : MatrixMemLp Δ_det μ) (hnoise : MatrixMemLp Δ_noise μ)
    (hdS : DependsOnHistory s₀ Ch Cg g t (S t))
    (hddet : DependsOnHistory s₀ Ch Cg g t Δ_det)
    (hortho : ∀ W_var, MatrixMemLp W_var μ → DependsOnHistory s₀ Ch Cg g t W_var →
      (∫ ω, ⟪W_var ω, Δ_noise ω⟫_ℝ ∂μ) = 0) :
    Omega4_err μ S (t + 1) ≤
      (1 - γ * ρ / 2) * Omega4_err μ S t +
        (1 + 2 / (γ * ρ)) *
          (2 * γ ^ 2 * 4 * Omega2_err μ S t + 2 * ∫ ω, ‖Δ_det ω‖ ^ 2 ∂μ) +
        ∫ ω, ‖Δ_noise ω‖ ^ 2 ∂μ := by
  let A : Ω → Matrix (Fin d) (Fin n) ℝ := fun ω ↦
    ((S t ω).V * (1 + γ • (W - 1)) - replicateCol (avgCol (S t ω).V)) +
      (γ • (((S t ω).G - (S t ω).V) * (W - 1)) + Δ_det ω)
  have hA : MatrixMemLp A μ :=
    ((hS_t.V.mul_const _).sub (MatrixMemLp.replicateCol hS_t.V.avgCol)).add
      ((((hS_t.G.sub hS_t.V).mul_const _).smul γ).add hdet)
  have hdA : DependsOnHistory s₀ Ch Cg g t A :=
    hdS.comp₂ hddet fun s D ↦
      (s.V * (1 + γ • (W - 1)) - replicateCol (avgCol s.V)) + (γ • ((s.G - s.V) * (W - 1)) + D)
  have hV_eq (ω : Ω) : (S (t + 1) ω).V - replicateCol (avgCol (S t ω).V) = A ω + Δ_noise ω := by
    simp only [A]
    rw [hV ω, add_sub_assoc, hsplit ω, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul,
      Matrix.sub_mul, smul_sub]
    abel
  have hi_succ :
      Integrable (fun ω ↦ ‖(S (t + 1) ω).V - replicateCol (avgCol (S (t + 1) ω).V)‖ ^ 2) μ :=
    (hS_succ.V.sub (MatrixMemLp.replicateCol hS_succ.V.avgCol)).integrable_frobenius_norm_sq
  have hi_vprev :
      Integrable (fun ω ↦ ‖(S (t + 1) ω).V - replicateCol (avgCol (S t ω).V)‖ ^ 2) μ :=
    (hS_succ.V.sub (MatrixMemLp.replicateCol hS_t.V.avgCol)).integrable_frobenius_norm_sq
  have hle_min :
      Omega4_err μ S (t + 1) ≤
        ∫ ω, ‖(S (t + 1) ω).V - replicateCol (avgCol (S t ω).V)‖ ^ 2 ∂μ := by
    rw [Omega4_err_def]
    exact integral_mono hi_succ hi_vprev
      fun ω ↦ frobenius_norm_sub_replicateCol_avgCol_le (S (t + 1) ω).V (avgCol (S t ω).V)
  have hpyth :
      (∫ ω, ‖(S (t + 1) ω).V - replicateCol (avgCol (S t ω).V)‖ ^ 2 ∂μ) =
        (∫ ω, ‖A ω‖ ^ 2 ∂μ) + ∫ ω, ‖Δ_noise ω‖ ^ 2 ∂μ := by
    simp_rw [hV_eq]
    exact integral_frobenius_norm_add_sq_eq hA hnoise (hortho A hA hdA)
  have hint := integral_mixing_contractive_perturbation_sq_le hW hγ₀ hγ₁
    hS_t.V hS_t.G hdet
  rw [← Omega4_err_def, ← Omega2_err_def] at hint
  change (∫ ω, ‖A ω‖ ^ 2 ∂μ) ≤ _ at hint
  linarith

end ConsensusDescent

/-! ### Lemmas 14 & 16: Iterate and gradient-tracking displacement bounds -/

section DisplacementBounds

variable {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Lemma 14 (`\label{lem:iterates_bound}`, lines 896–901): expected squared iterate displacement
`𝔼[‖X^{t+1} - X^t‖_F^2] ≤ 12 γ^2 Ω_1^t + 12 γ^2 Ω_3^t + 3 η^2 Ω_4^t + 3 η^2 n Ω_5^t`. -/
theorem integral_norm_nextX_sub_sq_le [NeZero n] {μ : Measure Ω}
    {W : Matrix (Fin n) (Fin n) ℝ} {ρ γ η : ℝ} (hW : IsMixingMatrix W ρ)
    {S : ℕ → Ω → MotefState d n} (t : ℕ) (hS_t : StateMemLp (S t) μ)
    (hX : ∀ ω, (S (t + 1) ω).X = nextX γ η W (S t ω)) :
    (∫ ω, ‖(S (t + 1) ω).X - (S t ω).X‖ ^ 2 ∂μ) ≤
      3 * γ ^ 2 * 4 * Omega1_err μ S t + 3 * γ ^ 2 * 4 * Omega3_err μ S t +
        3 * η ^ 2 * Omega4_err μ S t + 3 * η ^ 2 * (n : ℝ) * Omega5_err μ S t := by
  have hpt (ω : Ω) :
      ‖(S (t + 1) ω).X - (S t ω).X‖ ^ 2 ≤
        ((3 * γ ^ 2 * 4 * ‖(S t ω).H - (S t ω).X‖ ^ 2 +
          3 * γ ^ 2 * 4 * ‖(S t ω).X - replicateCol (avgCol (S t ω).X)‖ ^ 2) +
          3 * η ^ 2 * ‖(S t ω).V - replicateCol (avgCol (S t ω).V)‖ ^ 2) +
          3 * η ^ 2 * (n : ℝ) * ‖avgCol (S t ω).V‖ ^ 2 := by
    have hsplit :
        (S (t + 1) ω).X - (S t ω).X =
          γ • (((S t ω).H - (S t ω).X) * (W - 1)) +
            γ • (((S t ω).X - replicateCol (avgCol (S t ω).X)) * (W - 1)) +
            (-(η • (S t ω).V)) := by
      have hrep := hW.replicateCol_mul_sub_one (avgCol (S t ω).X)
      rw [hX ω, nextX_def, Matrix.sub_mul, Matrix.sub_mul, hrep, sub_zero, smul_sub]
      abel
    have hthree := norm_add_sq_le_three
      (γ • (((S t ω).H - (S t ω).X) * (W - 1)))
      (γ • (((S t ω).X - replicateCol (avgCol (S t ω).X)) * (W - 1)))
      (-(η • (S t ω).V))
    have h1 : ‖γ • (((S t ω).H - (S t ω).X) * (W - 1))‖ ^ 2 ≤
        γ ^ 2 * (4 * ‖(S t ω).H - (S t ω).X‖ ^ 2) := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      exact mul_le_mul_of_nonneg_left
        (hW.frobenius_norm_mul_sub_one_sq_le ((S t ω).H - (S t ω).X)) (sq_nonneg γ)
    have h2 : ‖γ • (((S t ω).X - replicateCol (avgCol (S t ω).X)) * (W - 1))‖ ^ 2 ≤
        γ ^ 2 * (4 * ‖(S t ω).X - replicateCol (avgCol (S t ω).X)‖ ^ 2) := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      exact mul_le_mul_of_nonneg_left
        (hW.frobenius_norm_mul_sub_one_sq_le ((S t ω).X - replicateCol (avgCol (S t ω).X)))
        (sq_nonneg γ)
    have h3 : ‖-(η • (S t ω).V)‖ ^ 2 =
        η ^ 2 * (‖(S t ω).V - replicateCol (avgCol (S t ω).V)‖ ^ 2 +
          (n : ℝ) * ‖avgCol (S t ω).V‖ ^ 2) := by
      rw [norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        frobenius_norm_sq_eq_sub_avgCol_add (S t ω).V]
    rw [hsplit]
    linarith
  have hX_succ : MatrixMemLp (fun ω ↦ (S (t + 1) ω).X) μ := by
    have heq : (fun ω ↦ (S (t + 1) ω).X) = fun ω ↦ nextX γ η W (S t ω) := funext hX
    rw [heq]
    exact hS_t.nextX γ η W
  have hi_lhs : Integrable (fun ω ↦ ‖(S (t + 1) ω).X - (S t ω).X‖ ^ 2) μ :=
    (hX_succ.sub hS_t.X).integrable_frobenius_norm_sq
  have hi_O1 : Integrable (fun ω ↦ 3 * γ ^ 2 * 4 * ‖(S t ω).H - (S t ω).X‖ ^ 2) μ :=
    (hS_t.H.sub hS_t.X).integrable_frobenius_norm_sq.const_mul _
  have hi_O3 :
      Integrable (fun ω ↦
        3 * γ ^ 2 * 4 * ‖(S t ω).X - replicateCol (avgCol (S t ω).X)‖ ^ 2) μ :=
    (hS_t.X.sub (MatrixMemLp.replicateCol hS_t.X.avgCol)).integrable_frobenius_norm_sq.const_mul _
  have hi_O4 :
      Integrable (fun ω ↦
        3 * η ^ 2 * ‖(S t ω).V - replicateCol (avgCol (S t ω).V)‖ ^ 2) μ :=
    (hS_t.V.sub (MatrixMemLp.replicateCol hS_t.V.avgCol)).integrable_frobenius_norm_sq.const_mul _
  have hi_O5 : Integrable (fun ω ↦ 3 * η ^ 2 * (n : ℝ) * ‖avgCol (S t ω).V‖ ^ 2) μ :=
    (memLp_two_integrable_norm_sq hS_t.V.avgCol).const_mul _
  have hi12 : Integrable (fun ω ↦
      3 * γ ^ 2 * 4 * ‖(S t ω).H - (S t ω).X‖ ^ 2 +
        3 * γ ^ 2 * 4 * ‖(S t ω).X - replicateCol (avgCol (S t ω).X)‖ ^ 2) μ :=
    hi_O1.add hi_O3
  have hi123 : Integrable (fun ω ↦
      (3 * γ ^ 2 * 4 * ‖(S t ω).H - (S t ω).X‖ ^ 2 +
        3 * γ ^ 2 * 4 * ‖(S t ω).X - replicateCol (avgCol (S t ω).X)‖ ^ 2) +
        3 * η ^ 2 * ‖(S t ω).V - replicateCol (avgCol (S t ω).V)‖ ^ 2) μ :=
    hi12.add hi_O4
  have hi_rhs : Integrable (fun ω ↦
      ((3 * γ ^ 2 * 4 * ‖(S t ω).H - (S t ω).X‖ ^ 2 +
        3 * γ ^ 2 * 4 * ‖(S t ω).X - replicateCol (avgCol (S t ω).X)‖ ^ 2) +
        3 * η ^ 2 * ‖(S t ω).V - replicateCol (avgCol (S t ω).V)‖ ^ 2) +
        3 * η ^ 2 * (n : ℝ) * ‖avgCol (S t ω).V‖ ^ 2) μ :=
    hi123.add hi_O5
  have hint := integral_mono hi_lhs hi_rhs hpt
  rw [integral_add hi123 hi_O5, integral_add hi12 hi_O4, integral_add hi_O1 hi_O3,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    ← Omega1_err_def, ← Omega3_err_def, ← Omega4_err_def, ← Omega5_err_def] at hint
  exact hint

/-- Lemma 16 (`\label{lem:vt_bound}`, lines 920–940): expected squared gradient-tracking
displacement `𝔼[‖V^{t+1} - V^t‖_F^2] ≤ 12 γ^2 Ω_2^t + 12 γ^2 Ω_4^t + 3 𝔼[‖M^{t+1} - M^t‖_F^2]`.
-/
theorem integral_norm_tracking_V_sub_sq_le [NeZero n] {μ : Measure Ω}
    {W : Matrix (Fin n) (Fin n) ℝ} {ρ γ : ℝ} (hW : IsMixingMatrix W ρ)
    {S : ℕ → Ω → MotefState d n} (t : ℕ)
    (hS_t : StateMemLp (S t) μ) (hS_succ : StateMemLp (S (t + 1)) μ)
    (hV : ∀ ω, (S (t + 1) ω).V =
      (S t ω).V + γ • ((S t ω).G * (W - 1)) + (S (t + 1) ω).M - (S t ω).M) :
    (∫ ω, ‖(S (t + 1) ω).V - (S t ω).V‖ ^ 2 ∂μ) ≤
      3 * γ ^ 2 * 4 * Omega2_err μ S t + 3 * γ ^ 2 * 4 * Omega4_err μ S t +
        3 * ∫ ω, ‖(S (t + 1) ω).M - (S t ω).M‖ ^ 2 ∂μ := by
  have hpt (ω : Ω) :
      ‖(S (t + 1) ω).V - (S t ω).V‖ ^ 2 ≤
        (3 * γ ^ 2 * 4 * ‖(S t ω).G - (S t ω).V‖ ^ 2 +
          3 * γ ^ 2 * 4 * ‖(S t ω).V - replicateCol (avgCol (S t ω).V)‖ ^ 2) +
          3 * ‖(S (t + 1) ω).M - (S t ω).M‖ ^ 2 := by
    have hsplit :
        (S (t + 1) ω).V - (S t ω).V =
          γ • (((S t ω).G - (S t ω).V) * (W - 1)) +
            γ • (((S t ω).V - replicateCol (avgCol (S t ω).V)) * (W - 1)) +
            ((S (t + 1) ω).M - (S t ω).M) := by
      have hrep := hW.replicateCol_mul_sub_one (avgCol (S t ω).V)
      rw [hV ω, Matrix.sub_mul, Matrix.sub_mul, hrep, sub_zero, smul_sub]
      abel
    have hthree := norm_add_sq_le_three
      (γ • (((S t ω).G - (S t ω).V) * (W - 1)))
      (γ • (((S t ω).V - replicateCol (avgCol (S t ω).V)) * (W - 1)))
      ((S (t + 1) ω).M - (S t ω).M)
    have h1 : ‖γ • (((S t ω).G - (S t ω).V) * (W - 1))‖ ^ 2 ≤
        γ ^ 2 * (4 * ‖(S t ω).G - (S t ω).V‖ ^ 2) := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      exact mul_le_mul_of_nonneg_left
        (hW.frobenius_norm_mul_sub_one_sq_le ((S t ω).G - (S t ω).V)) (sq_nonneg γ)
    have h2 : ‖γ • (((S t ω).V - replicateCol (avgCol (S t ω).V)) * (W - 1))‖ ^ 2 ≤
        γ ^ 2 * (4 * ‖(S t ω).V - replicateCol (avgCol (S t ω).V)‖ ^ 2) := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      exact mul_le_mul_of_nonneg_left
        (hW.frobenius_norm_mul_sub_one_sq_le ((S t ω).V - replicateCol (avgCol (S t ω).V)))
        (sq_nonneg γ)
    rw [hsplit]
    linarith
  have hi_lhs : Integrable (fun ω ↦ ‖(S (t + 1) ω).V - (S t ω).V‖ ^ 2) μ :=
    (hS_succ.V.sub hS_t.V).integrable_frobenius_norm_sq
  have hi_O2 : Integrable (fun ω ↦ 3 * γ ^ 2 * 4 * ‖(S t ω).G - (S t ω).V‖ ^ 2) μ :=
    (hS_t.G.sub hS_t.V).integrable_frobenius_norm_sq.const_mul _
  have hi_O4 :
      Integrable (fun ω ↦
        3 * γ ^ 2 * 4 * ‖(S t ω).V - replicateCol (avgCol (S t ω).V)‖ ^ 2) μ :=
    (hS_t.V.sub (MatrixMemLp.replicateCol hS_t.V.avgCol)).integrable_frobenius_norm_sq.const_mul _
  have hi_M : Integrable (fun ω ↦ 3 * ‖(S (t + 1) ω).M - (S t ω).M‖ ^ 2) μ :=
    (hS_succ.M.sub hS_t.M).integrable_frobenius_norm_sq.const_mul 3
  have hi12 : Integrable (fun ω ↦
      3 * γ ^ 2 * 4 * ‖(S t ω).G - (S t ω).V‖ ^ 2 +
        3 * γ ^ 2 * 4 * ‖(S t ω).V - replicateCol (avgCol (S t ω).V)‖ ^ 2) μ :=
    hi_O2.add hi_O4
  have hi_rhs : Integrable (fun ω ↦
      (3 * γ ^ 2 * 4 * ‖(S t ω).G - (S t ω).V‖ ^ 2 +
        3 * γ ^ 2 * 4 * ‖(S t ω).V - replicateCol (avgCol (S t ω).V)‖ ^ 2) +
        3 * ‖(S (t + 1) ω).M - (S t ω).M‖ ^ 2) μ :=
    hi12.add hi_M
  have hint := integral_mono hi_lhs hi_rhs hpt
  rw [integral_add hi12 hi_M, integral_add hi_O2 hi_O4,
    integral_const_mul, integral_const_mul, integral_const_mul,
    ← Omega2_err_def, ← Omega4_err_def] at hint
  exact hint

end DisplacementBounds

end Papers.arxiv_2405_20114
