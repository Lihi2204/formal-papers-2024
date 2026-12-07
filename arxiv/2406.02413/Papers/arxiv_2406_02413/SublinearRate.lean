module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quoc Tran-Dinh, "Variance-Reduced Fast
   Krasnoselkii-Mann Methods for Finite-Sum Root-Finding Problems", arXiv:2406.02413 (v4),
   https://arxiv.org/abs/2406.02413. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_02413.KeyEstimate
public import PaperLib.Optimization.MonotoneEquation.ChambolleDossal

import Mathlib.MeasureTheory.Function.Holder

/-!
# Sublinear Convergence Rates and Iteration Complexity for `(VFKM)`

This module formalizes the auxiliary Lyapunov bounds on $\mathcal{E}_0$, $W_k$, and $Z_k$ together
with the $O(1/k^2)$ and $o(1/k^2)$ sublinear convergence rates and $O(1/\varepsilon)$ iteration
complexity of `(VFKM)` (`th:AVFR4NE_convergence`).

## Main declarations

- Sublinear technical bounds (`le:lower_bounding_Ec_0`, `le:AVFR4NE_key_bound_of_Wk`,
  `le:AVFR4NE_auxiliary_lemma2`): `le_lower_bounding_Ec_0`, `wkLyap`, `wkLyap_ae_descent`,
  `le_AVFR4NE_key_bound_of_Wk`, `zkLyap`, `le_AVFR4NE_auxiliary_lemma2`.
- Summability and main theorem (`th:AVFR4NE_convergence`):
  `summable_sublinear_step_and_stepDiffAvgSq`, `summable_sublinear_weighted_step_norm_sq`,
  `summable_sublinear_weighted_stepDiffAvgSq`, `summable_sublinear_weighted_delta`,
  `summable_sublinear_weighted_op_norm_sq`, `norm_op_sq_le_v_add_step`, `th_AVFR4NE_convergence`.

## Source correspondence

- `AVFR4NE_MOR2025_R2.tex` (`arXiv:2406.02413v4`), `th:AVFR4NE_convergence`,
  `le:lower_bounding_Ec_0`, `le:AVFR4NE_key_bound_of_Wk`, and `le:AVFR4NE_auxiliary_lemma2`.

## Formalization notes

- In `arXiv:2406.02413v4`, the proof of `le:AVFR4NE_auxiliary_lemma2` checks
  `(r + 1) * L * β < 1` using the `1 / ((r + 1) * L)` branch of `eq:AVFR4NE_constants` (which is
  not implied by the un-capped `β < betaBarSublinear` when `θ + θHat` is small). Here we give an
  unconditional proof valid for all `0 < β ≤ L⁻¹`, which enables using the un-capped
  `betaBarSublinear` threshold in `th_AVFR4NE_convergence` and downstream complexity results.
- In `le:AVFR4NE_key_bound_of_Wk`, `v^0 = 0` at `k = 0` since `γ₀ = 0` and `θ₀ = 0`, so
  `W_0 = 0` a.s., which trivially satisfies the upper bound used in `C₁`.
-/

namespace Papers.arxiv_2406_02413

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Topology

public section

private theorem xPrev_of_pos {α : Type*} (x : ℕ → α) {k : ℕ} (hk : 1 ≤ k) :
    xPrev x k = x (k - 1) := by
  cases k with
  | zero => omega
  | succ m => simp

private theorem condExp_add3_smul
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {m : MeasurableSpace Ω}
    {f g h : Ω → ℝ} {a b c : ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) :
    μ[a • f + b • g + c • h | m] =ᵐ[μ] a • μ[f | m] + b • μ[g | m] + c • μ[h | m] := by
  filter_upwards [condExp_add ((hf.smul a).add (hg.smul b)) (hh.smul c) m,
    condExp_add (hf.smul a) (hg.smul b) m,
    condExp_smul (μ := μ) a f m, condExp_smul (μ := μ) b g m, condExp_smul (μ := μ) c h m]
    with ω h1 h2 hs1 hs2 hs3
  simp only [Pi.add_apply, Pi.smul_apply] at h1 h2 hs1 hs2 hs3 ⊢
  rw [h1, h2, hs1, hs2, hs3]

private theorem condExp_smul_zero_ae
    {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {m : MeasurableSpace Ω}
    (c : ℝ) {e : Ω → E} (he : μ[e | m] =ᵐ[μ] 0) :
    μ[(fun ω ↦ c • e ω) | m] =ᵐ[μ] 0 := by
  have hsmul : μ[(fun ω ↦ c • e ω) | m] =ᵐ[μ] c • μ[e | m] := condExp_smul (μ := μ) c e m
  filter_upwards [hsmul, he] with ω h1 h2
  simp only [Pi.smul_apply, Pi.zero_apply] at h1 h2 ⊢; rw [h1, h2, smul_zero]

private theorem condExp_smul_norm_sq_ae
    {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {m : MeasurableSpace Ω} (c : ℝ) (e : Ω → E) :
    μ[(fun ω ↦ ‖c • e ω‖ ^ 2) | m] =ᵐ[μ] (c ^ 2) • μ[(fun ω ↦ ‖e ω‖ ^ 2) | m] := by
  have hfun : (fun ω ↦ ‖c • e ω‖ ^ 2) = (c ^ 2) • fun ω ↦ ‖e ω‖ ^ 2 := by
    ext ω; simp only [Pi.smul_apply, smul_eq_mul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hfun]; exact condExp_smul (μ := μ) _ _ m

private theorem integral_sub_const_mul2 {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {f g h : Ω → ℝ} {a b : ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) :
    ∫ ω, (f ω - a * g ω - b * h ω) ∂μ = (∫ ω, f ω ∂μ) - a * (∫ ω, g ω ∂μ) - b * ∫ ω, h ω ∂μ := by
  have h1 : Integrable (fun ω ↦ f ω - a * g ω) μ := hf.sub (hg.const_mul a)
  rw [integral_sub h1 (hh.const_mul b), integral_sub hf (hg.const_mul a),
    integral_const_mul, integral_const_mul]

private theorem integral_add_const_mul2 {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {f g h : Ω → ℝ} {a b : ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) :
    ∫ ω, (f ω + a * g ω + b * h ω) ∂μ = (∫ ω, f ω ∂μ) + a * (∫ ω, g ω ∂μ) + b * ∫ ω, h ω ∂μ := by
  have h1 : Integrable (fun ω ↦ f ω + a * g ω) μ := hf.add (hg.const_mul a)
  rw [integral_add h1 (hh.const_mul b), integral_add hf (hg.const_mul a),
    integral_const_mul, integral_const_mul]

private theorem integral_add_const_mul3 {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {f g h : Ω → ℝ} {a b c : ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) :
    ∫ ω, (a * f ω + b * g ω + c * h ω) ∂μ =
      a * (∫ ω, f ω ∂μ) + b * (∫ ω, g ω ∂μ) + c * ∫ ω, h ω ∂μ := by
  have h1 : Integrable (fun ω ↦ a * f ω + b * g ω) μ := (hf.const_mul a).add (hg.const_mul b)
  rw [integral_add h1 (hh.const_mul c), integral_add (hf.const_mul a) (hg.const_mul b),
    integral_const_mul, integral_const_mul, integral_const_mul]

private theorem integral_sub_add_add_const_mul {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {f g h u : Ω → ℝ} {a b c : ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) (hu : Integrable u μ) :
    ∫ ω, (f ω - a * g ω + b * h ω + c * u ω) ∂μ =
      (∫ ω, f ω ∂μ) - a * (∫ ω, g ω ∂μ) + b * (∫ ω, h ω ∂μ) + c * ∫ ω, u ω ∂μ := by
  have h1 : Integrable (fun ω ↦ f ω - a * g ω) μ := hf.sub (hg.const_mul a)
  have h2 : Integrable (fun ω ↦ f ω - a * g ω + b * h ω) μ := h1.add (hh.const_mul b)
  rw [integral_add h2 (hu.const_mul c), integral_add h1 (hh.const_mul b),
    integral_sub hf (hg.const_mul a), integral_const_mul, integral_const_mul, integral_const_mul]

/-! ### Sublinear Technical Lemmas (`le:lower_bounding_Ec_0`, `le:AVFR4NE_key_bound_of_Wk`,
`le:AVFR4NE_auxiliary_lemma2`) -/

section SublinearTechnicalLemmas

variable {E Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Initial Lyapunov upper bound $\mathcal{E}_0 \le C_0 \|x^0 - x^\star\|^2$ a.s.
(`le:lower_bounding_Ec_0`, `eq:Ec0_lower_bound`). -/
theorem le_lower_bounding_Ec_0
    {n : ℕ} (hn : 0 < n) {L beta r rho thetaHat : ℝ} {G : Fin n → E → E}
    (hG : IsAveragedCocoercive L G) {xStar : E}
    (hxStar : xStar ∈ MonotoneEquation.zeroSet (finiteSumOp G))
    (hr : 0 < r) {x sTilde : ℕ → Ω → E} {delta : ℕ → Ω → ℝ}
    (hVFKM : IsVFKM (finiteSumOp G) (sublinearTheta r) (sublinearGamma r)
      (sublinearEta r beta) ℱ x sTilde)
    (hΔ0 : delta 0 =ᵐ[μ] 0) :
    ecLyap G beta r 1 (sublinearT r) rho thetaHat delta x xStar 0 ≤ᵐ[μ]
      fun ω ↦ sublinearC0 r L beta * ‖x 0 ω - xStar‖ ^ 2 := by
  have hγ0 : sublinearGamma r 0 = 0 := by simp
  have hr2 : r + 2 ≠ 0 := by linarith
  filter_upwards [hΔ0] with ω hΔ0ω
  have hΔ0' : delta 0 ω = 0 := hΔ0ω
  have hstep0 : x 1 ω - x 0 ω = -(sublinearEta r beta 0 • finiteSumOp G (x 0 ω)) :=
    hVFKM.step_zero hγ0 ω
  have hvec : sublinearT r 1 • (x 1 ω - x 0 ω) = -(2 * r * beta) • finiteSumOp G (x 0 ω) := by
    rw [hstep0, smul_neg, smul_smul, sublinearT_apply, sublinearEta_apply, neg_smul, neg_inj]
    congr 1; push_cast; field_simp [hr2]; ring
  set z : E := x 0 ω - xStar
  set g : E := finiteSumOp G (x 0 ω)
  have hG0 : ‖g‖ ^ 2 ≤ L ^ 2 * ‖z‖ ^ 2 := by
    have hlip := hG.norm_finiteSumOp_sub_le hn (x 0 ω) xStar
    rw [MonotoneEquation.mem_zeroSet_iff.mp hxStar, sub_zero] at hlip
    simpa [g, z, mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hlip 2
  have hy1 : ‖r • z + (-(2 * r * beta)) • g‖ ^ 2 ≤
      2 * r ^ 2 * ‖z‖ ^ 2 + 8 * r ^ 2 * beta ^ 2 * ‖g‖ ^ 2 := by
    have hnn := sq_nonneg ‖r • z - (-(2 * r * beta)) • g‖
    simp only [norm_add_sq_real, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs] at hnn ⊢
    linarith
  have hy2 : 4 * r ^ 2 * beta * (⟪g, z⟫_ℝ - beta * ‖g‖ ^ 2) ≤ r ^ 2 * ‖z‖ ^ 2 := by
    have hnn := sq_nonneg ‖(2 * beta) • g - z‖
    simp only [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_left] at hnn
    nlinarith [sq_nonneg r]
  have hG0_mul := mul_le_mul_of_nonneg_left hG0 (by positivity : 0 ≤ 8 * r ^ 2 * beta ^ 2)
  rw [ecLyap_apply, lkLyap_apply, qkLyap_apply, sublinearC0_def, stepDiffAvgSq_zero, hΔ0', hvec]
  simp only [sublinearT_apply, Nat.cast_zero, zero_add, add_sub_cancel_right, mul_zero, add_zero,
    one_mul]
  change 4 * r * beta * r * (⟪g, z⟫_ℝ - beta * ‖g‖ ^ 2) +
      (‖r • z + (-(2 * r * beta)) • g‖ ^ 2 + r * ‖z‖ ^ 2) ≤
    r * (1 + 3 * r + 8 * r * L ^ 2 * beta ^ 2) * ‖z‖ ^ 2
  linarith

/-- Step-1 summability bounds from `ecLyap_ae_descent` and `le_lower_bounding_Ec_0`: both
`(2k + r + 3) * ∫ ‖x_{k+1} - x_k‖^2` and `(k + 1 + r)^2 * ∫ U_{k+1}` are summable with explicit
series upper bounds `C₀ ‖x₀ - xStar‖^2` and `(C₀ / Λ) ‖x₀ - xStar‖^2`. -/
theorem summable_sublinear_step_and_stepDiffAvgSq [CompleteSpace E] [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 0 < n) {L beta r rho theta thetaHat : ℝ} {G : Fin n → E → E}
    (hG : IsAveragedCocoercive L G) {xStar x₀ : E}
    (hxStar : xStar ∈ MonotoneEquation.zeroSet (finiteSumOp G))
    (hr : 2 < r) (hβ_pos : 0 < beta)
    (hβ_lt : beta < betaBarSublinear r rho theta thetaHat L)
    {x sTilde : ℕ → Ω → E} {delta : ℕ → Ω → ℝ}
    (hx0 : ∀ ω, x 0 ω = x₀)
    (hVFKM : IsVFKM (finiteSumOp G) (sublinearTheta r) (sublinearGamma r)
      (sublinearEta r beta) ℱ x sTilde)
    (hVR : IsVarianceReducedEstimator G (sublinearGamma r) ℱ μ x sTilde
      rho theta thetaHat delta)
    (hΔ0 : delta 0 =ᵐ[μ] 0) :
    Summable (fun k : ℕ ↦ (2 * (k : ℝ) + r + 3) * ∫ ω, ‖x (k + 1) ω - x k ω‖ ^ 2 ∂μ) ∧
      (∑' k : ℕ, (2 * (k : ℝ) + r + 3) * ∫ ω, ‖x (k + 1) ω - x k ω‖ ^ 2 ∂μ ≤
        sublinearC0 r L beta * ‖x₀ - xStar‖ ^ 2) ∧
      Summable (fun k : ℕ ↦
        ((k : ℝ) + 1 + r) ^ 2 * ∫ ω, stepDiffAvgSq G (fun m ↦ x m ω) (k + 1) ∂μ) ∧
      (∑' k : ℕ, ((k : ℝ) + 1 + r) ^ 2 * ∫ ω, stepDiffAvgSq G (fun m ↦ x m ω) (k + 1) ∂μ ≤
        sublinearC0 r L beta / lambdaSublinear r rho theta thetaHat L beta *
          ‖x₀ - xStar‖ ^ 2) := by
  have hr0 : 0 < r := by linarith
  have hβ_inv : beta ≤ L⁻¹ :=
    (hβ_lt.trans (betaBarSublinear_lt_inv_L hr0 hVR.rho_pos hVR.theta_pos hVR.thetaHat_nonneg
      hG.pos)).le
  have hlam_pos : 0 < lambdaSublinear r rho theta thetaHat L beta :=
    lambdaSublinear_pos hr0 hVR.rho_pos hVR.theta_pos hVR.thetaHat_nonneg hG.pos hβ_pos hβ_lt
  let ξ : ℕ → ℝ := fun k ↦ ∫ ω, ecLyap G beta r 1 (sublinearT r) rho thetaHat delta x xStar k ω ∂μ
  let a : ℕ → ℝ := fun k ↦ (2 * (k : ℝ) + r + 3) * ∫ ω, ‖x (k + 1) ω - x k ω‖ ^ 2 ∂μ
  let b : ℕ → ℝ := fun k ↦
    lambdaSublinear r rho theta thetaHat L beta * ((k : ℝ) + 1 + r) ^ 2 *
      ∫ ω, stepDiffAvgSq G (fun m ↦ x m ω) (k + 1) ∂μ
  have hξ_nn : ∀ k, 0 ≤ ξ k := fun k ↦
    integral_nonneg_of_ae (ecLyap_ae_nonneg hn hG hxStar hr0.le zero_le_one hβ_pos.le hβ_inv
      (fun m ↦ by rw [sublinearT_apply]; linarith [Nat.cast_nonneg (α := ℝ) m]) hVR k)
  have ha_nn : ∀ k, 0 ≤ a k := fun k ↦
    mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hb_nn : ∀ k, 0 ≤ b k := fun k ↦
    mul_nonneg (by positivity) (integral_nonneg fun _ ↦ stepDiffAvgSq_nonneg _ _ _)
  have hrec : ∀ k, ξ (k + 1) ≤ ξ k - (a k + b k) + 0 := fun k ↦ by
    have hdesc := ecLyap_ae_descent hn hG hxStar hr hβ_pos hβ_lt hVFKM hVR (Nat.succ_pos k)
    have hE_int := integrable_ecLyap hG beta r 1 (sublinearT r) hVR xStar k
    have hU_int := hVR.integrable_stepDiffAvgSq hG (k + 1)
    have hdx_int : Integrable (fun ω ↦ ‖x (k + 1) ω - x k ω‖ ^ 2) μ := by
      simpa only [Pi.sub_apply] using
        ((hVR.memLp_x (k + 1)).sub (hVR.memLp_x k)).integrable_norm_pow (by norm_num)
    have hint := integral_mono_ae integrable_condExp
      ((hE_int.sub (hU_int.const_mul _)).sub (hdx_int.const_mul _)) hdesc
    simp only [Pi.sub_apply] at hint
    rw [integral_condExp (ℱ.le (k + 1)), integral_sub_const_mul2 hE_int hU_int hdx_int] at hint
    have h1 : 2 * ((k + 1 : ℕ) : ℝ) + r + 1 = 2 * (k : ℝ) + r + 3 := by push_cast; ring
    have h2 : ((k + 1 : ℕ) : ℝ) + r = (k : ℝ) + 1 + r := by push_cast; ring
    simp only [ξ, a, b, h1, h2] at hint ⊢; linarith
  have hξ0 : ξ 0 ≤ sublinearC0 r L beta * ‖x₀ - xStar‖ ^ 2 := by
    have h0 := le_lower_bounding_Ec_0 hn hG hxStar hr0 hVFKM hΔ0 (rho := rho) (thetaHat := thetaHat)
    have hint := integral_mono_ae (integrable_ecLyap hG beta r 1 (sublinearT r) hVR xStar 0)
      (by simp only [hx0]; exact integrable_const _) h0
    simpa [ξ, hx0] using hint
  obtain ⟨_, hsum_ab, _, htsum_ab, _⟩ := MonotoneEquation.quasi_fejer_additive_bounds
    hξ_nn (fun k ↦ add_nonneg (ha_nn k) (hb_nn k)) (fun _ ↦ le_rfl) hrec summable_zero
  rw [tsum_zero, add_zero] at htsum_ab
  have hsum_a : Summable a :=
    hsum_ab.of_nonneg_of_le ha_nn fun k ↦ le_add_of_nonneg_right (hb_nn k)
  have hsum_b : Summable b :=
    hsum_ab.of_nonneg_of_le hb_nn fun k ↦ le_add_of_nonneg_left (ha_nn k)
  have htsum_a : ∑' k, a k ≤ sublinearC0 r L beta * ‖x₀ - xStar‖ ^ 2 :=
    (hsum_a.tsum_le_tsum (fun k ↦ le_add_of_nonneg_right (hb_nn k)) hsum_ab).trans
      (htsum_ab.trans hξ0)
  have htsum_b : ∑' k, b k ≤ sublinearC0 r L beta * ‖x₀ - xStar‖ ^ 2 :=
    (hsum_b.tsum_le_tsum (fun k ↦ le_add_of_nonneg_left (ha_nn k)) hsum_ab).trans
      (htsum_ab.trans hξ0)
  have hU_eq : (fun k : ℕ ↦ ((k : ℝ) + 1 + r) ^ 2 *
      ∫ ω, stepDiffAvgSq G (fun m ↦ x m ω) (k + 1) ∂μ) =
      fun k ↦ (lambdaSublinear r rho theta thetaHat L beta)⁻¹ * b k := by
    ext k; simp only [b, mul_assoc, inv_mul_cancel_left₀ hlam_pos.ne']
  have hsum_U : Summable (fun k : ℕ ↦ ((k : ℝ) + 1 + r) ^ 2 *
      ∫ ω, stepDiffAvgSq G (fun m ↦ x m ω) (k + 1) ∂μ) := by
    rw [hU_eq]; exact hsum_b.mul_left _
  have htsum_U : ∑' k : ℕ, ((k : ℝ) + 1 + r) ^ 2 *
      ∫ ω, stepDiffAvgSq G (fun m ↦ x m ω) (k + 1) ∂μ ≤
      sublinearC0 r L beta / lambdaSublinear r rho theta thetaHat L beta * ‖x₀ - xStar‖ ^ 2 := by
    rw [hU_eq, tsum_mul_left]
    calc (lambdaSublinear r rho theta thetaHat L beta)⁻¹ * ∑' k, b k
        ≤ (lambdaSublinear r rho theta thetaHat L beta)⁻¹ *
            (sublinearC0 r L beta * ‖x₀ - xStar‖ ^ 2) :=
          mul_le_mul_of_nonneg_left htsum_b (inv_nonneg.mpr hlam_pos.le)
      _ = sublinearC0 r L beta / lambdaSublinear r rho theta thetaHat L beta *
            ‖x₀ - xStar‖ ^ 2 := by ring
  exact ⟨hsum_a, htsum_a, hsum_U, htsum_U⟩

/-- Summability of `(2k + r + 3) * ∫ ‖x_{k+1} - x_k‖^2` under the sublinear schedule. -/
theorem summable_sublinear_weighted_step_norm_sq [CompleteSpace E] [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 0 < n) {L beta r rho theta thetaHat : ℝ} {G : Fin n → E → E}
    (hG : IsAveragedCocoercive L G) {xStar x₀ : E}
    (hxStar : xStar ∈ MonotoneEquation.zeroSet (finiteSumOp G))
    (hr : 2 < r) (hβ_pos : 0 < beta) (hβ_lt : beta < betaBarSublinear r rho theta thetaHat L)
    {x sTilde : ℕ → Ω → E} {delta : ℕ → Ω → ℝ} (hx0 : ∀ ω, x 0 ω = x₀)
    (hVFKM : IsVFKM (finiteSumOp G) (sublinearTheta r) (sublinearGamma r)
      (sublinearEta r beta) ℱ x sTilde)
    (hVR : IsVarianceReducedEstimator G (sublinearGamma r) ℱ μ x sTilde rho theta thetaHat delta)
    (hΔ0 : delta 0 =ᵐ[μ] 0) :
    Summable (fun k : ℕ ↦ (2 * (k : ℝ) + r + 3) * ∫ ω, ‖x (k + 1) ω - x k ω‖ ^ 2 ∂μ) :=
  (summable_sublinear_step_and_stepDiffAvgSq hn hG hxStar hr hβ_pos hβ_lt hx0 hVFKM hVR hΔ0).1

/-- Summability of `(k + r)^2 * ∫ U_k` under the sublinear schedule. -/
theorem summable_sublinear_weighted_stepDiffAvgSq [CompleteSpace E] [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 0 < n) {L beta r rho theta thetaHat : ℝ} {G : Fin n → E → E}
    (hG : IsAveragedCocoercive L G) {xStar x₀ : E}
    (hxStar : xStar ∈ MonotoneEquation.zeroSet (finiteSumOp G))
    (hr : 2 < r) (hβ_pos : 0 < beta) (hβ_lt : beta < betaBarSublinear r rho theta thetaHat L)
    {x sTilde : ℕ → Ω → E} {delta : ℕ → Ω → ℝ} (hx0 : ∀ ω, x 0 ω = x₀)
    (hVFKM : IsVFKM (finiteSumOp G) (sublinearTheta r) (sublinearGamma r)
      (sublinearEta r beta) ℱ x sTilde)
    (hVR : IsVarianceReducedEstimator G (sublinearGamma r) ℱ μ x sTilde rho theta thetaHat delta)
    (hΔ0 : delta 0 =ᵐ[μ] 0) :
    Summable (fun k : ℕ ↦ ((k : ℝ) + r) ^ 2 * ∫ ω, stepDiffAvgSq G (fun m ↦ x m ω) k ∂μ) := by
  have h := (summable_sublinear_step_and_stepDiffAvgSq hn hG hxStar hr hβ_pos hβ_lt hx0 hVFKM hVR
    hΔ0).2.2.1
  rw [← summable_nat_add_iff 1]
  simpa [Nat.cast_add, Nat.cast_one] using h

/-- Finite partial-sum bound for weighted `∫ Δ_{k+1}` in terms of weighted `∫ U_{k+1}`. -/
theorem sum_range_sublinear_weighted_delta_le [CompleteSpace E] [IsFiniteMeasure μ]
    {n : ℕ} {L r rho theta thetaHat : ℝ} {G : Fin n → E → E} (hG : IsAveragedCocoercive L G)
    (hr : 0 < r) {x sTilde : ℕ → Ω → E} {delta : ℕ → Ω → ℝ}
    (hVR : IsVarianceReducedEstimator G (sublinearGamma r) ℱ μ x sTilde rho theta thetaHat delta)
    (hΔ0 : delta 0 =ᵐ[μ] 0) (K : ℕ) :
    ∑ k ∈ Finset.range K, ((k : ℝ) + 1 + r) ^ 2 * ∫ ω, delta (k + 1) ω ∂μ ≤
      (theta + thetaHat) / rho *
        ∑ k ∈ Finset.range K,
          ((k : ℝ) + 1 + r) ^ 2 * ∫ ω, stepDiffAvgSq G (fun m ↦ x m ω) (k + 1) ∂μ := by
  let d : ℕ → ℝ := fun m ↦ ((m : ℝ) + r) ^ 2 * ∫ ω, delta m ω ∂μ
  let u : ℕ → ℝ := fun m ↦ ((m : ℝ) + r) ^ 2 * ∫ ω, stepDiffAvgSq G (fun j ↦ x j ω) m ∂μ
  let ξ : ℕ → ℝ := fun m ↦ (1 - rho) * d m + thetaHat * u m
  have hrec : ∀ k, ξ (k + 1) ≤ ξ k - rho * d (k + 1) + (theta + thetaHat) * u (k + 1) := fun k ↦ by
    have ht : ∀ m, r + 1 ≤ sublinearT r m := fun m ↦ by
      rw [sublinearT_apply]; linarith [Nat.cast_nonneg (α := ℝ) m]
    have hwd := weighted_delta_condExp_le hr ht (sublinearGamma_eq_param r) hVR (Nat.succ_pos k)
    have h1i := hVR.integrable_delta k
    have h2i := hVR.integrable_stepDiffAvgSq hG (k + 1)
    have h3i := hVR.integrable_stepDiffAvgSq hG k
    have hint := integral_mono_ae (integrable_condExp.const_mul _)
      (((h1i.const_mul _).add (h2i.const_mul _)).add (h3i.const_mul _)) hwd
    simp only [Pi.add_apply] at hint
    rw [integral_const_mul, integral_condExp (ℱ.le (k + 1)),
      integral_add_const_mul3 h1i h2i h3i] at hint
    have h1 : sublinearT r (k + 1) - 1 = ((k + 1 : ℕ) : ℝ) + r := by rw [sublinearT_apply]; ring
    have h2 : sublinearT r k - 1 = (k : ℝ) + r := by rw [sublinearT_apply]; ring
    simp only [Nat.succ_sub_one, Nat.succ_eq_add_one] at hint
    rw [h1, h2] at hint; dsimp only [ξ, d, u]; linarith
  have htele := MonotoneEquation.sum_range_add_le_of_succ_le_sub_add hrec K
  have hξ0 : ξ 0 = 0 := by
    have hd0 : ∫ ω, delta 0 ω ∂μ = 0 := by rw [integral_congr_ae hΔ0]; simp
    simp [ξ, d, u, hd0]
  have hξK : 0 ≤ ξ K := by
    have h1r : 0 ≤ 1 - rho := sub_nonneg.mpr hVR.rho_le_one
    have htH := hVR.thetaHat_nonneg
    have hdK : 0 ≤ d K := mul_nonneg (sq_nonneg _) (integral_nonneg_of_ae (hVR.nonneg_delta K))
    have huK : 0 ≤ u K :=
      mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ stepDiffAvgSq_nonneg _ _ _)
    positivity
  rw [hξ0, zero_add, ← Finset.mul_sum, ← Finset.mul_sum] at htele
  have hdiv := div_le_div_of_nonneg_right (show rho * ∑ k ∈ Finset.range K, d (k + 1) ≤
    (theta + thetaHat) * ∑ k ∈ Finset.range K, u (k + 1) by linarith) hVR.rho_pos.le
  rw [mul_div_cancel_left₀ _ hVR.rho_pos.ne', mul_div_right_comm] at hdiv
  simpa only [d, u, Nat.cast_add, Nat.cast_one] using hdiv

/-- Summability of `(k + r)^2 * ∫ Δ_k` under the sublinear schedule. -/
theorem summable_sublinear_weighted_delta [CompleteSpace E] [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 0 < n) {L beta r rho theta thetaHat : ℝ} {G : Fin n → E → E}
    (hG : IsAveragedCocoercive L G) {xStar x₀ : E}
    (hxStar : xStar ∈ MonotoneEquation.zeroSet (finiteSumOp G))
    (hr : 2 < r) (hβ_pos : 0 < beta) (hβ_lt : beta < betaBarSublinear r rho theta thetaHat L)
    {x sTilde : ℕ → Ω → E} {delta : ℕ → Ω → ℝ} (hx0 : ∀ ω, x 0 ω = x₀)
    (hVFKM : IsVFKM (finiteSumOp G) (sublinearTheta r) (sublinearGamma r)
      (sublinearEta r beta) ℱ x sTilde)
    (hVR : IsVarianceReducedEstimator G (sublinearGamma r) ℱ μ x sTilde rho theta thetaHat delta)
    (hΔ0 : delta 0 =ᵐ[μ] 0) :
    Summable (fun k : ℕ ↦ ((k : ℝ) + r) ^ 2 * ∫ ω, delta k ω ∂μ) := by
  have hU_sum := (summable_sublinear_step_and_stepDiffAvgSq hn hG hxStar hr hβ_pos hβ_lt hx0 hVFKM
    hVR hΔ0).2.2.1
  have hsucc : Summable (fun k : ℕ ↦ ((k : ℝ) + 1 + r) ^ 2 * ∫ ω, delta (k + 1) ω ∂μ) := by
    refine summable_of_sum_range_le
      (c := (theta + thetaHat) / rho *
        ∑' k : ℕ, ((k : ℝ) + 1 + r) ^ 2 * ∫ ω, stepDiffAvgSq G (fun m ↦ x m ω) (k + 1) ∂μ)
      (fun k ↦ mul_nonneg (sq_nonneg _) (integral_nonneg_of_ae (hVR.nonneg_delta (k + 1))))
      (fun K ↦ (sum_range_sublinear_weighted_delta_le hG (by linarith) hVR hΔ0 K).trans
        (mul_le_mul_of_nonneg_left (hU_sum.sum_le_tsum _ fun k _ ↦
          mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ stepDiffAvgSq_nonneg _ _ _))
          (div_nonneg (add_nonneg hVR.theta_pos.le hVR.thetaHat_nonneg) hVR.rho_pos.le)))
  rw [← summable_nat_add_iff 1]
  simpa [Nat.cast_add, Nat.cast_one] using hsucc

/-- Auxiliary Lyapunov function $W_k$ (`eq:AVFR4NE_Wk_def`). -/
noncomputable def wkLyap {n : ℕ} (G : Fin n → E → E) (beta r rho thetaHat : ℝ)
    (delta : ℕ → Ω → ℝ) (x : ℕ → Ω → E) (k : ℕ) (ω : Ω) : ℝ :=
  ((k : ℝ) + r - 1) * ((k : ℝ) + r + 2) *
      ‖x (k + 1) ω - x k ω + sublinearEta r beta k • finiteSumOp G (x k ω)‖ ^ 2 +
    4 * beta ^ 2 * (1 - rho) * ((k : ℝ) + r) ^ 2 / rho * delta k ω +
    4 * beta ^ 2 * thetaHat * ((k : ℝ) + r) ^ 2 / rho * stepDiffAvgSq G (fun m ↦ x m ω) k

theorem wkLyap_def {n : ℕ} (G : Fin n → E → E) (beta r rho thetaHat : ℝ)
    (delta : ℕ → Ω → ℝ) (x : ℕ → Ω → E) (k : ℕ) :
    wkLyap G beta r rho thetaHat delta x k = fun ω ↦
      ((k : ℝ) + r - 1) * ((k : ℝ) + r + 2) *
          ‖x (k + 1) ω - x k ω + sublinearEta r beta k • finiteSumOp G (x k ω)‖ ^ 2 +
        4 * beta ^ 2 * (1 - rho) * ((k : ℝ) + r) ^ 2 / rho * delta k ω +
        4 * beta ^ 2 * thetaHat * ((k : ℝ) + r) ^ 2 / rho * stepDiffAvgSq G (fun m ↦ x m ω) k := by
  rfl

@[simp]
theorem wkLyap_apply {n : ℕ} (G : Fin n → E → E) (beta r rho thetaHat : ℝ)
    (delta : ℕ → Ω → ℝ) (x : ℕ → Ω → E) (k : ℕ) (ω : Ω) :
    wkLyap G beta r rho thetaHat delta x k ω =
      ((k : ℝ) + r - 1) * ((k : ℝ) + r + 2) *
          ‖x (k + 1) ω - x k ω + sublinearEta r beta k • finiteSumOp G (x k ω)‖ ^ 2 +
        4 * beta ^ 2 * (1 - rho) * ((k : ℝ) + r) ^ 2 / rho * delta k ω +
        4 * beta ^ 2 * thetaHat * ((k : ℝ) + r) ^ 2 / rho * stepDiffAvgSq G (fun m ↦ x m ω) k := by
  rfl

theorem stronglyMeasurable_wkLyap [CompleteSpace E] {n : ℕ} {L : ℝ} {G : Fin n → E → E}
    (hG : IsAveragedCocoercive L G) (beta r rho thetaHat : ℝ) {γ : ℕ → ℝ}
    {x sTilde : ℕ → Ω → E} {theta : ℝ} {delta : ℕ → Ω → ℝ}
    (hVR : IsVarianceReducedEstimator G γ ℱ μ x sTilde rho theta thetaHat delta) (k : ℕ) :
    StronglyMeasurable[ℱ (k + 1)] (wkLyap G beta r rho thetaHat delta x k) := by
  simp only [wkLyap_def]
  have hxk := (hVR.adapted_x k).mono (ℱ.mono (Nat.le_succ k))
  have hv := ((hVR.adapted_x (k + 1)).sub hxk).add
    ((hG.stronglyMeasurable_finiteSumOp hxk).const_smul (sublinearEta r beta k))
  have hUk := (stronglyMeasurable_stepDiffAvgSq hG hVR.adapted_x k).mono (ℱ.mono (Nat.le_succ k))
  exact (((hv.norm.pow 2).const_mul _).add ((hVR.adapted_delta k).const_mul _)).add
    (hUk.const_mul _)

theorem integrable_wkLyap [CompleteSpace E] [IsFiniteMeasure μ] {n : ℕ} {L : ℝ} {G : Fin n → E → E}
    (hG : IsAveragedCocoercive L G) (beta r rho thetaHat : ℝ) {γ : ℕ → ℝ}
    {x sTilde : ℕ → Ω → E} {theta : ℝ} {delta : ℕ → Ω → ℝ}
    (hVR : IsVarianceReducedEstimator G γ ℱ μ x sTilde rho theta thetaHat delta) (k : ℕ) :
    Integrable (wkLyap G beta r rho thetaHat delta x k) μ := by
  simp only [wkLyap_def]
  have hv := ((hVR.memLp_x (k + 1)).sub (hVR.memLp_x k)).add
    ((hG.memLp_finiteSumOp (hVR.memLp_x k)).const_smul (sublinearEta r beta k))
  exact (((hv.integrable_norm_pow (by norm_num)).const_mul _).add
    ((hVR.integrable_delta k).const_mul _)).add ((hVR.integrable_stepDiffAvgSq hG k).const_mul _)

private theorem norm_sq_convex_combo {s a : ℝ} (hs : 0 < s) (h1ms : 0 < 1 - s) (u w : E) :
    ‖s • u + a • w‖ ^ 2 ≤ s * ‖u‖ ^ 2 + a ^ 2 / (1 - s) * ‖w‖ ^ 2 := by
  have hnn := mul_nonneg hs.le (sq_nonneg ‖(1 - s) • u - a • w‖)
  simp only [norm_add_sq_real, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_left, real_inner_smul_right] at hnn ⊢
  have hmul : (1 - s) * (s * ‖u‖ ^ 2 + a ^ 2 / (1 - s) * ‖w‖ ^ 2) =
      (1 - s) * s * ‖u‖ ^ 2 + a ^ 2 * ‖w‖ ^ 2 := by field_simp [h1ms.ne']
  exact le_of_mul_le_mul_left (by rw [hmul]; linarith) h1ms

/-- One-step conditional bound for `wkLyap` (`eq:AVFR4NE_Wk_bound`), valid for all `k ≥ 1`, `r > 2`,
and `beta > 0`. -/
theorem wkLyap_ae_descent [CompleteSpace E] [IsFiniteMeasure μ]
    {n : ℕ} {L beta r rho theta thetaHat : ℝ} {G : Fin n → E → E}
    (hG : IsAveragedCocoercive L G) (hr : 2 < r) (hβ_pos : 0 < beta)
    {x sTilde : ℕ → Ω → E} {delta : ℕ → Ω → ℝ}
    (hVFKM : IsVFKM (finiteSumOp G) (sublinearTheta r) (sublinearGamma r)
      (sublinearEta r beta) ℱ x sTilde)
    (hVR : IsVarianceReducedEstimator G (sublinearGamma r) ℱ μ x sTilde rho theta thetaHat delta)
    {k : ℕ} (hk : 1 ≤ k) :
    μ[wkLyap G beta r rho thetaHat delta x k | ℱ k] ≤ᵐ[μ] fun ω ↦
      wkLyap G beta r rho thetaHat delta x (k - 1) ω -
        (r - 2) * ((k : ℝ) + r + 1) *
          ‖x k ω - x (k - 1) ω +
            sublinearEta r beta (k - 1) • finiteSumOp G (x (k - 1) ω)‖ ^ 2 +
        2 * (2 * (k : ℝ) + r + 1) / r * ‖x k ω - x (k - 1) ω‖ ^ 2 +
        4 * beta ^ 2 * (theta + thetaHat) * ((k : ℝ) + r) ^ 2 / rho *
          stepDiffAvgSq G (fun m ↦ x m ω) k := by
  let K : ℝ := k
  let s : ℝ := K * (K + r + 1) / ((K + r - 1) * (K + r + 2))
  let v : ℕ → Ω → E := fun m ω ↦
    x (m + 1) ω - x m ω + sublinearEta r beta m • finiteSumOp G (x m ω)
  let b : Ω → E := fun ω ↦
    s • v (k - 1) ω + (sublinearTheta r k - s) • (x k ω - x (k - 1) ω)
  let e : Ω → E := fun ω ↦
    sTilde k ω - exactSOp (finiteSumOp G) (sublinearGamma r) (fun m ↦ x m ω) k
  have hk1 : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr hk
  have hKm1 : ((k - 1 : ℕ) : ℝ) = K - 1 := by rw [Nat.cast_sub hk, Nat.cast_one]
  have hkr1 : 0 < K + r - 1 := by linarith
  have hkr2 : 0 < K + r + 2 := by linarith
  have hkr : 0 < K + r := by linarith
  have hden_s : 0 < r * K + (r - 1) * (r + 2) := by nlinarith
  have hs_pos : 0 < s := by dsimp only [s]; positivity
  have h1ms : 1 - s = (r * K + (r - 1) * (r + 2)) / ((K + r - 1) * (K + r + 2)) := by
    dsimp only [s]; field_simp [hkr1.ne', hkr2.ne']; ring
  have h1ms_pos : 0 < 1 - s := by rw [h1ms]; positivity
  have hη_prev : sublinearEta r beta (k - 1) = 2 * beta * (K + r - 1) / (K + r + 1) := by
    rw [sublinearEta_apply, hKm1]; ring
  have hs_eta : s * sublinearEta r beta (k - 1) = sublinearEta r beta k * sublinearGamma r k := by
    rw [hη_prev, sublinearEta_apply, sublinearGamma_apply]
    change (K * (K + r + 1) / ((K + r - 1) * (K + r + 2))) *
        (2 * beta * (K + r - 1) / (K + r + 1)) =
      (2 * beta * (K + r) / (K + r + 2)) * (K / (K + r))
    field_simp [hkr1.ne', hkr2.ne', hkr.ne', show K + r + 1 ≠ 0 by linarith]
  have hv_eq : v k =ᵐ[μ] b + fun ω ↦ (-sublinearEta r beta k) • e ω := by
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    have hstep : x (k + 1) ω - x k ω =
        sublinearTheta r k • (x k ω - x (k - 1) ω) - sublinearEta r beta k • sTilde k ω := by
      simpa [xPrev_of_pos x hk] using hVFKM.step_sub k ω
    have hS : exactSOp (finiteSumOp G) (sublinearGamma r) (fun m ↦ x m ω) k =
        finiteSumOp G (x k ω) - sublinearGamma r k • finiteSumOp G (x (k - 1) ω) := by
      rw [exactSOp_apply, xPrev_of_pos (fun m ↦ x m ω) hk]
    have hxk1 : x (k - 1 + 1) ω = x k ω := by rw [Nat.sub_add_cancel hk]
    simp only [Pi.add_apply, v, b, e, hstep, hS, hxk1, smul_add, smul_sub, sub_smul, neg_smul,
      smul_smul, hs_eta]
    abel
  have hxk_m := hVR.adapted_x k
  have hxk1_m := (hVR.adapted_x (k - 1)).mono (ℱ.mono (Nat.sub_le k 1))
  have hvprev_m : StronglyMeasurable[ℱ k] (v (k - 1)) := by
    have hxk_eq : x (k - 1 + 1) = x k := by rw [Nat.sub_add_cancel hk]
    change StronglyMeasurable[ℱ k] (fun ω ↦ x (k - 1 + 1) ω - x (k - 1) ω +
      sublinearEta r beta (k - 1) • finiteSumOp G (x (k - 1) ω))
    rw [hxk_eq]
    exact (hxk_m.sub hxk1_m).add ((hG.stronglyMeasurable_finiteSumOp hxk1_m).const_smul _)
  have hb_m : StronglyMeasurable[ℱ k] b :=
    (hvprev_m.const_smul s).add ((hxk_m.sub hxk1_m).const_smul _)
  have hvprev_L2 : MemLp (v (k - 1)) 2 μ :=
    ((hVR.memLp_x (k - 1 + 1)).sub (hVR.memLp_x (k - 1))).add
      ((hG.memLp_finiteSumOp (hVR.memLp_x (k - 1))).const_smul _)
  have hb_L2 : MemLp b 2 μ :=
    (hvprev_L2.const_smul s).add (((hVR.memLp_x k).sub (hVR.memLp_x (k - 1))).const_smul _)
  have he_L2 : MemLp e 2 μ := (hVR.memLp_sTilde k).sub (hVR.memLp_exactSOp hG k)
  have hpyth := condExp_norm_add_sq_ae_eq_of_condExp_zero hb_m hb_L2 (he_L2.const_smul _)
    (condExp_smul_zero_ae (-sublinearEta r beta k) (hVR.unbiased k hk)) hv_eq
  have he_sq : μ[(fun ω ↦ ‖(-sublinearEta r beta k) • e ω‖ ^ 2) | ℱ k] =ᵐ[μ]
      (sublinearEta r beta k ^ 2) • μ[(fun ω ↦ ‖e ω‖ ^ 2) | ℱ k] := by
    simpa only [neg_sq] using condExp_smul_norm_sq_ae (μ := μ) (m := ℱ k) (-sublinearEta r beta k) e
  let cV : ℝ := (K + r - 1) * (K + r + 2)
  let cΔ : ℝ := 4 * beta ^ 2 * (1 - rho) * (K + r) ^ 2 / rho
  let cU : ℝ := 4 * beta ^ 2 * thetaHat * (K + r) ^ 2 / rho
  have hvk_int : Integrable (fun ω ↦ ‖v k ω‖ ^ 2) μ :=
    (((hVR.memLp_x (k + 1)).sub (hVR.memLp_x k)).add
      ((hG.memLp_finiteSumOp (hVR.memLp_x k)).const_smul _)).integrable_norm_pow (by norm_num)
  have hUk_int := hVR.integrable_stepDiffAvgSq hG k
  have hwk_split : μ[wkLyap G beta r rho thetaHat delta x k | ℱ k] =ᵐ[μ]
      cV • μ[(fun ω ↦ ‖v k ω‖ ^ 2) | ℱ k] + cΔ • μ[delta k | ℱ k] +
        cU • μ[(fun ω ↦ stepDiffAvgSq G (fun m ↦ x m ω) k) | ℱ k] := by
    have heq : wkLyap G beta r rho thetaHat delta x k =
        cV • (fun ω ↦ ‖v k ω‖ ^ 2) + cΔ • delta k +
          cU • fun ω ↦ stepDiffAvgSq G (fun m ↦ x m ω) k := by
      ext ω; simp [wkLyap_apply, cV, cΔ, cU, v, K]
    rw [heq]; exact condExp_add3_smul hvk_int (hVR.integrable_delta k) hUk_int
  have hcond_Uk : μ[(fun ω ↦ stepDiffAvgSq G (fun m ↦ x m ω) k) | ℱ k] =
      fun ω ↦ stepDiffAvgSq G (fun m ↦ x m ω) k :=
    condExp_of_stronglyMeasurable (ℱ.le k) (stronglyMeasurable_stepDiffAvgSq hG hVR.adapted_x k)
      hUk_int
  have ht : ∀ m, r + 1 ≤ sublinearT r m := fun m ↦ by
    rw [sublinearT_apply]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hcV_s : cV * s = (K + r - 2) * (K + r + 1) - (r - 2) * (K + r + 1) := by
    dsimp only [cV, s]; field_simp [hkr1.ne', hkr2.ne']; ring
  have hcV_dx : cV * ((sublinearTheta r k - s) ^ 2 / (1 - s)) ≤ 2 * (2 * K + r + 1) / r := by
    have heq : cV * ((sublinearTheta r k - s) ^ 2 / (1 - s)) =
        4 * K ^ 2 / (r * K + (r - 1) * (r + 2)) := by
      rw [sublinearTheta_apply, h1ms]; change ((K + r - 1) * (K + r + 2)) *
        ((K / (K + r + 2) - K * (K + r + 1) / ((K + r - 1) * (K + r + 2))) ^ 2 /
          ((r * K + (r - 1) * (r + 2)) / ((K + r - 1) * (K + r + 2)))) =
        4 * K ^ 2 / (r * K + (r - 1) * (r + 2))
      field_simp [hkr1.ne', hkr2.ne', hden_s.ne']; ring
    rw [heq, div_le_div_iff₀ hden_s (by linarith : 0 < r)]
    have hdiff : 2 * (2 * K + r + 1) * (r * K + (r - 1) * (r + 2)) - 4 * K ^ 2 * r =
        2 * K * (r * (r + 1) + 2 * (r - 1) * (r + 2)) + 2 * (r + 1) * (r - 1) * (r + 2) := by ring
    have hpos : 0 ≤ 2 * K * (r * (r + 1) + 2 * (r - 1) * (r + 2)) +
        2 * (r + 1) * (r - 1) * (r + 2) := by
      have : 0 ≤ r - 1 := by linarith
      positivity
    linarith
  have hcV_eta : cV * sublinearEta r beta k ^ 2 ≤ 4 * beta ^ 2 * (K + r) ^ 2 := by
    rw [sublinearEta_apply]
    have heq : cV * (2 * beta * (K + r) / (K + r + 2)) ^ 2 =
        4 * beta ^ 2 * (K + r) ^ 2 * ((K + r - 1) / (K + r + 2)) := by
      dsimp only [cV]; field_simp [hkr2.ne']; ring
    change cV * (2 * beta * (K + r) / (K + r + 2)) ^ 2 ≤ 4 * beta ^ 2 * (K + r) ^ 2
    rw [heq]
    have hle1 : (K + r - 1) / (K + r + 2) ≤ 1 := (div_le_one hkr2).mpr (by linarith)
    nlinarith [mul_nonneg (by positivity : 0 ≤ 4 * beta ^ 2) (sq_nonneg (K + r))]
  filter_upwards [hwk_split, hpyth, he_sq, hVR.var_le k hk,
      condExp_nonneg (hVR.nonneg_delta k) (m := ℱ k),
      scaled_delta_telescope_ae (beta := beta) (by linarith : 0 < r) ht
        (sublinearGamma_eq_param r) hVR hk] with ω hwkω hpyω heω hvarω hΔ_nonneg hΔω
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hcond_Uk] at hwkω hpyω
  simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at heω hΔ_nonneg
  have hconv := norm_sq_convex_combo (a := sublinearTheta r k - s) hs_pos h1ms_pos
    (v (k - 1) ω) (x k ω - x (k - 1) ω)
  have h1 := mul_le_mul_of_nonneg_left hconv (by positivity : 0 ≤ cV)
  have h2 := mul_le_mul_of_nonneg_right hcV_dx (sq_nonneg ‖x k ω - x (k - 1) ω‖)
  have h3 := mul_le_mul_of_nonneg_left hvarω (by positivity : 0 ≤ cV * sublinearEta r beta k ^ 2)
  have h4 := mul_le_mul_of_nonneg_right hcV_eta hΔ_nonneg
  have htm_k : sublinearT r k - 1 = K + r := by rw [sublinearT_apply]; dsimp [K]; ring
  have htm_p : sublinearT r (k - 1) - 1 = K + r - 1 := by rw [sublinearT_apply, hKm1]; ring
  rw [htm_k, htm_p] at hΔω
  rw [hwkω, hpyω, heω, wkLyap_apply, hKm1]
  have hxk1 : x (k - 1 + 1) ω = x k ω := by rw [Nat.sub_add_cancel hk]
  have hv_def : v (k - 1) ω = x k ω - x (k - 1) ω +
      sublinearEta r beta (k - 1) • finiteSumOp G (x (k - 1) ω) := by simp only [v, hxk1]
  have h1' : cV * ‖b ω‖ ^ 2 ≤
      ((K + r - 2) * (K + r + 1) - (r - 2) * (K + r + 1)) * ‖v (k - 1) ω‖ ^ 2 +
        cV * ((sublinearTheta r k - s) ^ 2 / (1 - s)) * ‖x k ω - x (k - 1) ω‖ ^ 2 := by
    have h1e := h1
    rw [mul_add, ← mul_assoc cV s, hcV_s, ← mul_assoc cV] at h1e
    exact h1e
  have hcoeff_prev : (K - 1 + r - 1) * (K - 1 + r + 2) = (K + r - 2) * (K + r + 1) := by ring
  have hkr_prev : (K - 1 + r) ^ 2 = (K + r - 1) ^ 2 := by ring
  rw [hcoeff_prev, hkr_prev, hxk1, ← hv_def]
  dsimp only [cΔ, cU, K] at *
  linarith [h1', h2, h3, h4, hΔω]

/-- Technical Lemma `le:AVFR4NE_key_bound_of_Wk`: combines the one-step conditional bound on $W_k$
(`eq:AVFR4NE_Wk_bound`) with summability and the series bound on $(k + r)^2 \mathbb{E}[\Delta_k]$
(`eq:AVFR4NE_Deltak_bound`). -/
theorem le_AVFR4NE_key_bound_of_Wk [CompleteSpace E] [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 0 < n) {L beta r rho theta thetaHat : ℝ} {G : Fin n → E → E}
    (hG : IsAveragedCocoercive L G) {xStar x₀ : E}
    (hxStar : xStar ∈ MonotoneEquation.zeroSet (finiteSumOp G))
    (hr : 2 < r) (hβ_pos : 0 < beta) (hβ_lt : beta < betaBarSublinear r rho theta thetaHat L)
    {x sTilde : ℕ → Ω → E} {delta : ℕ → Ω → ℝ} (hx0 : ∀ ω, x 0 ω = x₀)
    (hVFKM : IsVFKM (finiteSumOp G) (sublinearTheta r) (sublinearGamma r)
      (sublinearEta r beta) ℱ x sTilde)
    (hVR : IsVarianceReducedEstimator G (sublinearGamma r) ℱ μ x sTilde rho theta thetaHat delta)
    (hΔ0 : delta 0 =ᵐ[μ] 0) :
    (∀ k ≥ 1, μ[wkLyap G beta r rho thetaHat delta x k | ℱ k] ≤ᵐ[μ] fun ω ↦
      wkLyap G beta r rho thetaHat delta x (k - 1) ω -
        (r - 2) * ((k : ℝ) + r + 1) *
          ‖x k ω - x (k - 1) ω +
            sublinearEta r beta (k - 1) • finiteSumOp G (x (k - 1) ω)‖ ^ 2 +
        2 * (2 * (k : ℝ) + r + 1) / r * ‖x k ω - x (k - 1) ω‖ ^ 2 +
        4 * beta ^ 2 * (theta + thetaHat) * ((k : ℝ) + r) ^ 2 / rho *
          stepDiffAvgSq G (fun m ↦ x m ω) k) ∧
    Summable (fun k : ℕ ↦ ((k : ℝ) + 1 + r) ^ 2 * ∫ ω, delta (k + 1) ω ∂μ) ∧
    (∑' k : ℕ, ((k : ℝ) + 1 + r) ^ 2 * ∫ ω, delta (k + 1) ω ∂μ ≤
      (theta + thetaHat) / rho *
        ∑' k : ℕ, ((k : ℝ) + 1 + r) ^ 2 * ∫ ω, stepDiffAvgSq G (fun m ↦ x m ω) (k + 1) ∂μ) := by
  have hU_sum := (summable_sublinear_step_and_stepDiffAvgSq hn hG hxStar hr hβ_pos hβ_lt hx0 hVFKM
    hVR hΔ0).2.2.1
  have hΔ_sum : Summable (fun k : ℕ ↦ ((k : ℝ) + 1 + r) ^ 2 * ∫ ω, delta (k + 1) ω ∂μ) := by
    have h := (summable_nat_add_iff 1).mpr
      (summable_sublinear_weighted_delta hn hG hxStar hr hβ_pos hβ_lt hx0 hVFKM hVR hΔ0)
    simpa [Nat.cast_add, Nat.cast_one] using h
  refine ⟨fun k hk ↦ wkLyap_ae_descent hG hr hβ_pos hVFKM hVR hk, hΔ_sum, ?_⟩
  refine le_of_tendsto' hΔ_sum.hasSum.tendsto_sum_nat fun K ↦ ?_
  exact (sum_range_sublinear_weighted_delta_le hG (by linarith) hVR hΔ0 K).trans
    (mul_le_mul_of_nonneg_left (hU_sum.sum_le_tsum _ fun k _ ↦
      mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ stepDiffAvgSq_nonneg _ _ _))
      (div_nonneg (add_nonneg hVR.theta_pos.le hVR.thetaHat_nonneg) hVR.rho_pos.le))

/-- Auxiliary Lyapunov function $Z_k$ (`eq:AVFR4NE_Zk_def`). -/
noncomputable def zkLyap {n : ℕ} (G : Fin n → E → E) (beta r rho thetaHat : ℝ)
    (delta : ℕ → Ω → ℝ) (x : ℕ → Ω → E) (k : ℕ) (ω : Ω) : ℝ :=
  ((k : ℝ) + r + 2) ^ 2 * ‖x (k + 1) ω - x k ω‖ ^ 2 +
    4 * beta ^ 2 * (1 - rho) * ((k : ℝ) + r) ^ 2 / rho * delta k ω +
    4 * beta ^ 2 * thetaHat * ((k : ℝ) + r) ^ 2 / rho * stepDiffAvgSq G (fun m ↦ x m ω) k

omit [InnerProductSpace ℝ E] in
theorem zkLyap_def {n : ℕ} (G : Fin n → E → E) (beta r rho thetaHat : ℝ)
    (delta : ℕ → Ω → ℝ) (x : ℕ → Ω → E) (k : ℕ) :
    zkLyap G beta r rho thetaHat delta x k = fun ω ↦
      ((k : ℝ) + r + 2) ^ 2 * ‖x (k + 1) ω - x k ω‖ ^ 2 +
        4 * beta ^ 2 * (1 - rho) * ((k : ℝ) + r) ^ 2 / rho * delta k ω +
        4 * beta ^ 2 * thetaHat * ((k : ℝ) + r) ^ 2 / rho * stepDiffAvgSq G (fun m ↦ x m ω) k := by
  rfl

omit [InnerProductSpace ℝ E] in
@[simp]
theorem zkLyap_apply {n : ℕ} (G : Fin n → E → E) (beta r rho thetaHat : ℝ)
    (delta : ℕ → Ω → ℝ) (x : ℕ → Ω → E) (k : ℕ) (ω : Ω) :
    zkLyap G beta r rho thetaHat delta x k ω =
      ((k : ℝ) + r + 2) ^ 2 * ‖x (k + 1) ω - x k ω‖ ^ 2 +
        4 * beta ^ 2 * (1 - rho) * ((k : ℝ) + r) ^ 2 / rho * delta k ω +
        4 * beta ^ 2 * thetaHat * ((k : ℝ) + r) ^ 2 / rho * stepDiffAvgSq G (fun m ↦ x m ω) k := by
  rfl

theorem stronglyMeasurable_zkLyap [CompleteSpace E] {n : ℕ} {L : ℝ} {G : Fin n → E → E}
    (hG : IsAveragedCocoercive L G) (beta r rho thetaHat : ℝ) {γ : ℕ → ℝ}
    {x sTilde : ℕ → Ω → E} {theta : ℝ} {delta : ℕ → Ω → ℝ}
    (hVR : IsVarianceReducedEstimator G γ ℱ μ x sTilde rho theta thetaHat delta) (k : ℕ) :
    StronglyMeasurable[ℱ (k + 1)] (zkLyap G beta r rho thetaHat delta x k) := by
  simp only [zkLyap_def]
  have hdx := (hVR.adapted_x (k + 1)).sub ((hVR.adapted_x k).mono (ℱ.mono (Nat.le_succ k)))
  have hUk := (stronglyMeasurable_stepDiffAvgSq hG hVR.adapted_x k).mono (ℱ.mono (Nat.le_succ k))
  exact (((hdx.norm.pow 2).const_mul _).add ((hVR.adapted_delta k).const_mul _)).add
    (hUk.const_mul _)

theorem integrable_zkLyap [CompleteSpace E] [IsFiniteMeasure μ] {n : ℕ} {L : ℝ} {G : Fin n → E → E}
    (hG : IsAveragedCocoercive L G) (beta r rho thetaHat : ℝ) {γ : ℕ → ℝ}
    {x sTilde : ℕ → Ω → E} {theta : ℝ} {delta : ℕ → Ω → ℝ}
    (hVR : IsVarianceReducedEstimator G γ ℱ μ x sTilde rho theta thetaHat delta) (k : ℕ) :
    Integrable (zkLyap G beta r rho thetaHat delta x k) μ := by
  simp only [zkLyap_def]
  have hdx := ((hVR.memLp_x (k + 1)).sub (hVR.memLp_x k)).integrable_norm_pow (by norm_num)
  exact ((hdx.const_mul _).add ((hVR.integrable_delta k).const_mul _)).add
    ((hVR.integrable_stepDiffAvgSq hG k).const_mul _)

/-- Unconditional one-step conditional bound for $Z_k$ (`le:AVFR4NE_auxiliary_lemma2`,
`eq:AVFR4NE_Zk_bound`), valid for all $r > 0$, $0 < \beta \le L^{-1}$, and $k \ge 1$. -/
theorem le_AVFR4NE_auxiliary_lemma2 [CompleteSpace E] [IsFiniteMeasure μ]
    {n : ℕ} (hn : 0 < n) {L beta r rho theta thetaHat : ℝ} {G : Fin n → E → E}
    (hG : IsAveragedCocoercive L G) (hr : 0 < r) (hβ_pos : 0 < beta) (hβ_le : beta ≤ L⁻¹)
    {x sTilde : ℕ → Ω → E} {delta : ℕ → Ω → ℝ}
    (hVFKM : IsVFKM (finiteSumOp G) (sublinearTheta r) (sublinearGamma r)
      (sublinearEta r beta) ℱ x sTilde)
    (hVR : IsVarianceReducedEstimator G (sublinearGamma r) ℱ μ x sTilde rho theta thetaHat delta)
    {k : ℕ} (hk : 1 ≤ k) :
    μ[zkLyap G beta r rho thetaHat delta x k | ℱ k] ≤ᵐ[μ] fun ω ↦
      zkLyap G beta r rho thetaHat delta x (k - 1) ω +
        4 * r * beta ^ 2 * (2 * (k : ℝ) + r + 3) * ‖finiteSumOp G (x k ω)‖ ^ 2 +
        4 * beta ^ 2 * (theta + thetaHat) * ((k : ℝ) + r) ^ 2 / rho *
          stepDiffAvgSq G (fun m ↦ x m ω) k := by
  let K : ℝ := k
  let u : Ω → E := fun ω ↦ K • ((x k ω - x (k - 1) ω) -
    (2 * beta) • (finiteSumOp G (x k ω) - finiteSumOp G (x (k - 1) ω)))
  let b : Ω → E := fun ω ↦ u ω - (2 * beta * r) • finiteSumOp G (x k ω)
  let e : Ω → E := fun ω ↦
    sTilde k ω - exactSOp (finiteSumOp G) (sublinearGamma r) (fun m ↦ x m ω) k
  let w : Ω → E := fun ω ↦ (K + r + 2) • (x (k + 1) ω - x k ω)
  have hKm1 : ((k - 1 : ℕ) : ℝ) = K - 1 := by rw [Nat.cast_sub hk, Nat.cast_one]
  have hkr2 : 0 < K + r + 2 := by positivity
  have hkr : 0 < K + r := by positivity
  have hw_eq : w =ᵐ[μ] b + fun ω ↦ (-(2 * beta * (K + r))) • e ω := by
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    have hstep : x (k + 1) ω - x k ω =
        sublinearTheta r k • (x k ω - x (k - 1) ω) - sublinearEta r beta k • sTilde k ω := by
      simpa [xPrev_of_pos x hk] using hVFKM.step_sub k ω
    have hS : exactSOp (finiteSumOp G) (sublinearGamma r) (fun m ↦ x m ω) k =
        finiteSumOp G (x k ω) - sublinearGamma r k • finiteSumOp G (x (k - 1) ω) := by
      rw [exactSOp_apply, xPrev_of_pos (fun m ↦ x m ω) hk]
    have h1 : (K + r + 2) * sublinearTheta r k = K := by
      rw [sublinearTheta_apply]; change (K + r + 2) * (K / (K + r + 2)) = K
      field_simp [hkr2.ne']
    have h2 : (K + r + 2) * sublinearEta r beta k = 2 * beta * (K + r) := by
      rw [sublinearEta_apply]; change (K + r + 2) * (2 * beta * (K + r) / (K + r + 2)) = _
      field_simp [hkr2.ne']
    have h3 : (K + r + 2) * (sublinearEta r beta k * sublinearGamma r k) = 2 * beta * K := by
      rw [sublinearEta_apply, sublinearGamma_apply]
      change (K + r + 2) * ((2 * beta * (K + r) / (K + r + 2)) * (K / (K + r))) = _
      field_simp [hkr2.ne', hkr.ne']
    have hdecomp : sTilde k ω = finiteSumOp G (x k ω) -
        sublinearGamma r k • finiteSumOp G (x (k - 1) ω) + e ω := by simp [e, hS]
    change (K + r + 2) • (x (k + 1) ω - x k ω) =
      u ω - (2 * beta * r) • finiteSumOp G (x k ω) + (-(2 * beta * (K + r))) • e ω
    rw [hstep, hdecomp]
    simp only [u, smul_add, smul_sub, neg_smul, smul_smul, h1, h2, h3]
    have hlin : (2 * beta * (K + r)) • finiteSumOp G (x k ω) =
        (K * (2 * beta)) • finiteSumOp G (x k ω) + (2 * beta * r) • finiteSumOp G (x k ω) := by
      rw [← add_smul]; congr 1; ring
    have hlin2 : (K * (2 * beta)) • finiteSumOp G (x (k - 1) ω) =
        (2 * beta * K) • finiteSumOp G (x (k - 1) ω) := by congr 1; ring
    rw [hlin, hlin2]; abel
  have hxk_m := hVR.adapted_x k
  have hxk1_m := (hVR.adapted_x (k - 1)).mono (ℱ.mono (Nat.sub_le k 1))
  have hGxk_m := hG.stronglyMeasurable_finiteSumOp hxk_m
  have hGxk1_m := hG.stronglyMeasurable_finiteSumOp hxk1_m
  have hb_m : StronglyMeasurable[ℱ k] b :=
    (((hxk_m.sub hxk1_m).sub ((hGxk_m.sub hGxk1_m).const_smul _)).const_smul K).sub
      (hGxk_m.const_smul _)
  have hb_L2 : MemLp b 2 μ :=
    ((((hVR.memLp_x k).sub (hVR.memLp_x (k - 1))).sub
      (((hG.memLp_finiteSumOp (hVR.memLp_x k)).sub
        (hG.memLp_finiteSumOp (hVR.memLp_x (k - 1)))).const_smul _)).const_smul K).sub
      ((hG.memLp_finiteSumOp (hVR.memLp_x k)).const_smul _)
  have he_L2 : MemLp e 2 μ := (hVR.memLp_sTilde k).sub (hVR.memLp_exactSOp hG k)
  have hpyth := condExp_norm_add_sq_ae_eq_of_condExp_zero hb_m hb_L2 (he_L2.const_smul _)
    (condExp_smul_zero_ae (-(2 * beta * (K + r))) (hVR.unbiased k hk)) hw_eq
  have he_sq : μ[(fun ω ↦ ‖(-(2 * beta * (K + r))) • e ω‖ ^ 2) | ℱ k] =ᵐ[μ]
      (4 * beta ^ 2 * (K + r) ^ 2) • μ[(fun ω ↦ ‖e ω‖ ^ 2) | ℱ k] := by
    have h := condExp_smul_norm_sq_ae (μ := μ) (m := ℱ k) (-(2 * beta * (K + r))) e
    have hcoeff : (-(2 * beta * (K + r))) ^ 2 = 4 * beta ^ 2 * (K + r) ^ 2 := by ring
    rwa [hcoeff] at h
  let cΔ : ℝ := 4 * beta ^ 2 * (1 - rho) * (K + r) ^ 2 / rho
  let cU : ℝ := 4 * beta ^ 2 * thetaHat * (K + r) ^ 2 / rho
  have hw_int : Integrable (fun ω ↦ ‖w ω‖ ^ 2) μ :=
    (((hVR.memLp_x (k + 1)).sub (hVR.memLp_x k)).const_smul _).integrable_norm_pow (by norm_num)
  have hUk_int := hVR.integrable_stepDiffAvgSq hG k
  have hzk_split : μ[zkLyap G beta r rho thetaHat delta x k | ℱ k] =ᵐ[μ]
      μ[(fun ω ↦ ‖w ω‖ ^ 2) | ℱ k] + cΔ • μ[delta k | ℱ k] +
        cU • μ[(fun ω ↦ stepDiffAvgSq G (fun m ↦ x m ω) k) | ℱ k] := by
    have heq : zkLyap G beta r rho thetaHat delta x k =
        (1 : ℝ) • (fun ω ↦ ‖w ω‖ ^ 2) + cΔ • delta k +
          cU • fun ω ↦ stepDiffAvgSq G (fun m ↦ x m ω) k := by
      ext ω
      simp only [zkLyap_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, w, cΔ, cU, K,
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [heq]
    have h3 := condExp_add3_smul (m := ℱ k) (a := (1 : ℝ)) (b := cΔ) (c := cU)
      hw_int (hVR.integrable_delta k) hUk_int
    simpa only [one_smul] using h3
  have hcond_Uk : μ[(fun ω ↦ stepDiffAvgSq G (fun m ↦ x m ω) k) | ℱ k] =
      fun ω ↦ stepDiffAvgSq G (fun m ↦ x m ω) k :=
    condExp_of_stronglyMeasurable (ℱ.le k) (stronglyMeasurable_stepDiffAvgSq hG hVR.adapted_x k)
      hUk_int
  have ht : ∀ m, r + 1 ≤ sublinearT r m := fun m ↦ by
    rw [sublinearT_apply]; linarith [Nat.cast_nonneg (α := ℝ) m]
  filter_upwards [hzk_split, hpyth, he_sq, hVR.var_le k hk,
      scaled_delta_telescope_ae (beta := beta) hr ht (sublinearGamma_eq_param r) hVR hk]
    with ω hzkω hpyω heω hvarω hΔω
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hcond_Uk] at hzkω hpyω heω
  have hu_le : ‖u ω‖ ^ 2 ≤ K ^ 2 * ‖x k ω - x (k - 1) ω‖ ^ 2 := by
    set dx := x k ω - x (k - 1) ω
    set dg := finiteSumOp G (x k ω) - finiteSumOp G (x (k - 1) ω)
    have hco : L⁻¹ * ‖dg‖ ^ 2 ≤ ⟪dg, dx⟫_ℝ := hG.isCocoercive_finiteSumOp hn (x k ω) (x (k - 1) ω)
    have hsub : ‖dx - (2 * beta) • dg‖ ^ 2 ≤ ‖dx‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right,
        real_inner_comm dg dx]
      have hdiff : 0 ≤ (L⁻¹ - beta) * ‖dg‖ ^ 2 := mul_nonneg (sub_nonneg.mpr hβ_le) (sq_nonneg _)
      nlinarith
    have hnorm : ‖u ω‖ ^ 2 = K ^ 2 * ‖dx - (2 * beta) • dg‖ ^ 2 := by
      simp only [u, dx, dg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [hnorm]; exact mul_le_mul_of_nonneg_left hsub (sq_nonneg K)
  have hb_le : ‖b ω‖ ^ 2 ≤ (K + r + 1) ^ 2 * ‖x k ω - x (k - 1) ω‖ ^ 2 +
      4 * r * beta ^ 2 * (2 * K + r + 3) * ‖finiteSumOp G (x k ω)‖ ^ 2 := by
    have hnn := mul_nonneg hr.le
      (sq_nonneg ‖u ω + (2 * beta * (2 * K + 3)) • finiteSumOp G (x k ω)‖)
    have hb_exp : (2 * K + 3) * ‖b ω‖ ^ 2 ≤ (2 * K + r + 3) * ‖u ω‖ ^ 2 +
        (2 * K + 3) * (2 * K + r + 3) * (4 * r * beta ^ 2) * ‖finiteSumOp G (x k ω)‖ ^ 2 := by
      dsimp only [b]
      simp only [norm_add_sq_real, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        real_inner_smul_right] at hnn ⊢
      linarith
    have hpoly : (2 * K + r + 3) * K ^ 2 ≤ (2 * K + 3) * (K + r + 1) ^ 2 := by
      have hK0 : 0 ≤ K := Nat.cast_nonneg k
      nlinarith [sq_nonneg (r + 1), sq_nonneg K]
    have hstep1 := mul_le_mul_of_nonneg_left hu_le (by positivity : 0 ≤ 2 * K + r + 3)
    have hstep2 := mul_le_mul_of_nonneg_right hpoly (sq_nonneg ‖x k ω - x (k - 1) ω‖)
    have h2K3 : 0 < 2 * K + 3 := by positivity
    nlinarith
  have he_le := mul_le_mul_of_nonneg_left hvarω (by positivity : 0 ≤ 4 * beta ^ 2 * (K + r) ^ 2)
  have htm_k : sublinearT r k - 1 = K + r := by rw [sublinearT_apply]; dsimp [K]; ring
  have htm_p : sublinearT r (k - 1) - 1 = K + r - 1 := by rw [sublinearT_apply, hKm1]; ring
  rw [htm_k, htm_p] at hΔω
  rw [hzkω, hpyω, heω, zkLyap_apply, hKm1, Nat.sub_add_cancel hk]
  dsimp only [cΔ, cU, K] at *
  have h1 : (K - 1 + r + 2) ^ 2 = (K + r + 1) ^ 2 := by ring
  have h2 : (K - 1 + r) ^ 2 = (K + r - 1) ^ 2 := by ring
  rw [h1, h2]
  linear_combination hb_le + he_le + hΔω

end SublinearTechnicalLemmas

/-! ### Main Sublinear Convergence Theorem (`th:AVFR4NE_convergence`) -/

section SublinearConvergence

variable {E Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Almost-sure nonnegativity of `wkLyap` for $r \ge 1$. -/
theorem wkLyap_ae_nonneg [CompleteSpace E] {n : ℕ} {beta r rho theta thetaHat : ℝ}
    {G : Fin n → E → E} {γ : ℕ → ℝ} {x sTilde : ℕ → Ω → E} {delta : ℕ → Ω → ℝ}
    (hr : 1 ≤ r) (hVR : IsVarianceReducedEstimator G γ ℱ μ x sTilde rho theta thetaHat delta)
    (k : ℕ) : 0 ≤ᵐ[μ] wkLyap G beta r rho thetaHat delta x k := by
  filter_upwards [hVR.nonneg_delta k] with ω hΔ
  have h1r : 0 ≤ 1 - rho := sub_nonneg.mpr hVR.rho_le_one
  have hkr1 : 0 ≤ (k : ℝ) + r - 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hkr2 : 0 ≤ (k : ℝ) + r + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hUk := stepDiffAvgSq_nonneg G (fun m ↦ x m ω) k
  have hrho := hVR.rho_pos
  have htH := hVR.thetaHat_nonneg
  have hΔ' : 0 ≤ delta k ω := hΔ
  rw [wkLyap_apply]; positivity

private theorem integral_wkLyap_nonneg [CompleteSpace E] {n : ℕ} {beta r rho theta thetaHat : ℝ}
    {G : Fin n → E → E} {γ : ℕ → ℝ} {x sTilde : ℕ → Ω → E} {delta : ℕ → Ω → ℝ}
    (hr : 1 ≤ r) (hVR : IsVarianceReducedEstimator G γ ℱ μ x sTilde rho theta thetaHat delta)
    (k : ℕ) : 0 ≤ ∫ ω, wkLyap G beta r rho thetaHat delta x k ω ∂μ :=
  integral_nonneg_of_ae (wkLyap_ae_nonneg hr hVR k)

/-- Almost-sure nonnegativity of `zkLyap`. -/
theorem zkLyap_ae_nonneg [CompleteSpace E] {n : ℕ} {beta r rho theta thetaHat : ℝ}
    {G : Fin n → E → E} {γ : ℕ → ℝ} {x sTilde : ℕ → Ω → E} {delta : ℕ → Ω → ℝ}
    (hVR : IsVarianceReducedEstimator G γ ℱ μ x sTilde rho theta thetaHat delta) (k : ℕ) :
    0 ≤ᵐ[μ] zkLyap G beta r rho thetaHat delta x k := by
  filter_upwards [hVR.nonneg_delta k] with ω hΔ
  have h1r : 0 ≤ 1 - rho := sub_nonneg.mpr hVR.rho_le_one
  have hUk := stepDiffAvgSq_nonneg G (fun m ↦ x m ω) k
  have hrho := hVR.rho_pos
  have htH := hVR.thetaHat_nonneg
  have hΔ' : 0 ≤ delta k ω := hΔ
  rw [zkLyap_apply]; positivity

private theorem integral_zkLyap_nonneg [CompleteSpace E] {n : ℕ} {beta r rho theta thetaHat : ℝ}
    {G : Fin n → E → E} {γ : ℕ → ℝ} {x sTilde : ℕ → Ω → E} {delta : ℕ → Ω → ℝ}
    (hVR : IsVarianceReducedEstimator G γ ℱ μ x sTilde rho theta thetaHat delta) (k : ℕ) :
    0 ≤ ∫ ω, zkLyap G beta r rho thetaHat delta x k ω ∂μ :=
  integral_nonneg_of_ae (zkLyap_ae_nonneg hVR k)

/-- Pointwise operator-norm bound $\frac{2\beta^2 r^2}{(r+2)^2} \|g\|^2 \le
\|dx + \eta_k g\|^2 + \|dx\|^2$ (`eq:AVFR4NE_proof15`). -/
theorem norm_op_sq_le_v_add_step {r beta : ℝ} (hr : 0 < r) (hβ : 0 < beta) (k : ℕ)
    (dx g : E) :
    2 * beta ^ 2 * r ^ 2 / (r + 2) ^ 2 * ‖g‖ ^ 2 ≤
      ‖dx + sublinearEta r beta k • g‖ ^ 2 + ‖dx‖ ^ 2 := by
  have hη := sublinearEta_ge hr hβ k
  have hsq : (2 * beta * r / (r + 2)) ^ 2 ≤ sublinearEta r beta k ^ 2 :=
    pow_le_pow_left₀ (by positivity) hη 2
  have hy : sublinearEta r beta k ^ 2 / 2 * ‖g‖ ^ 2 ≤
      ‖dx + sublinearEta r beta k • g‖ ^ 2 + ‖dx‖ ^ 2 := by
    have hnn := sq_nonneg ‖(dx + sublinearEta r beta k • g) + dx‖
    have hid : (dx + sublinearEta r beta k • g) - dx = sublinearEta r beta k • g := by abel
    have hpar := norm_add_sq_real (dx + sublinearEta r beta k • g) dx
    have hsub := norm_sub_sq_real (dx + sublinearEta r beta k • g) dx
    rw [hid, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hsub
    linarith
  have hc : 2 * beta ^ 2 * r ^ 2 / (r + 2) ^ 2 = (2 * beta * r / (r + 2)) ^ 2 / 2 := by
    field_simp [show r + 2 ≠ 0 by linarith]
  rw [hc]
  exact (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg ‖g‖)).trans hy

private theorem sublinear_wk_bounds [CompleteSpace E] [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 0 < n) {L beta r rho theta thetaHat : ℝ} {G : Fin n → E → E}
    (hG : IsAveragedCocoercive L G) {xStar x₀ : E}
    (hxStar : xStar ∈ MonotoneEquation.zeroSet (finiteSumOp G))
    (hr : 2 < r) (hβ_pos : 0 < beta) (hβ_lt : beta < betaBarSublinear r rho theta thetaHat L)
    {x sTilde : ℕ → Ω → E} {delta : ℕ → Ω → ℝ} (hx0 : ∀ ω, x 0 ω = x₀)
    (hVFKM : IsVFKM (finiteSumOp G) (sublinearTheta r) (sublinearGamma r)
      (sublinearEta r beta) ℱ x sTilde)
    (hVR : IsVarianceReducedEstimator G (sublinearGamma r) ℱ μ x sTilde rho theta thetaHat delta)
    (hΔ0 : delta 0 =ᵐ[μ] 0) :
    (∃ l ≥ 0, Tendsto (fun k ↦ ∫ ω, wkLyap G beta r rho thetaHat delta x k ω ∂μ) atTop (𝓝 l)) ∧
      Summable (fun k : ℕ ↦ ((k : ℝ) + r + 2) *
        ∫ ω, ‖x (k + 1) ω - x k ω + sublinearEta r beta k • finiteSumOp G (x k ω)‖ ^ 2 ∂μ) ∧
      ((r - 2) * ∑' k : ℕ, ((k : ℝ) + r + 2) *
          ∫ ω, ‖x (k + 1) ω - x k ω + sublinearEta r beta k • finiteSumOp G (x k ω)‖ ^ 2 ∂μ ≤
        sublinearC1 r rho theta thetaHat L beta * ‖x₀ - xStar‖ ^ 2) ∧
      (∀ k : ℕ, ∫ ω, wkLyap G beta r rho thetaHat delta x k ω ∂μ ≤
        sublinearC1 r rho theta thetaHat L beta * ‖x₀ - xStar‖ ^ 2) := by
  have hr0 : 0 < r := by linarith
  have hr2 : 0 < r - 2 := by linarith
  obtain ⟨hdx_sum, hdx_tsum, hU_sum, hU_tsum⟩ :=
    summable_sublinear_step_and_stepDiffAvgSq hn hG hxStar hr hβ_pos hβ_lt hx0 hVFKM hVR hΔ0
  let W : ℕ → ℝ := fun k ↦ ∫ ω, wkLyap G beta r rho thetaHat delta x k ω ∂μ
  let V : ℕ → ℝ := fun k ↦ (r - 2) * ((k : ℝ) + r + 2) *
    ∫ ω, ‖x (k + 1) ω - x k ω + sublinearEta r beta k • finiteSumOp G (x k ω)‖ ^ 2 ∂μ
  let eps : ℕ → ℝ := fun k ↦
    2 / r * ((2 * (k : ℝ) + r + 3) * ∫ ω, ‖x (k + 1) ω - x k ω‖ ^ 2 ∂μ) +
    4 * beta ^ 2 * (theta + thetaHat) / rho *
      (((k : ℝ) + 1 + r) ^ 2 * ∫ ω, stepDiffAvgSq G (fun m ↦ x m ω) (k + 1) ∂μ)
  have hW_nn : ∀ k, 0 ≤ W k := fun k ↦ integral_wkLyap_nonneg (by linarith) hVR k
  have hV_nn : ∀ k, 0 ≤ V k := fun k ↦
    mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)
  have heps_nn : ∀ k, 0 ≤ eps k := fun k ↦
    add_nonneg (mul_nonneg (by positivity) (mul_nonneg (by positivity)
      (integral_nonneg fun _ ↦ sq_nonneg _)))
      (mul_nonneg (div_nonneg (mul_nonneg (by positivity : 0 ≤ 4 * beta ^ 2)
        (add_nonneg hVR.theta_pos.le hVR.thetaHat_nonneg)) hVR.rho_pos.le)
        (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ stepDiffAvgSq_nonneg _ _ _)))
  have hrec : ∀ k, W (k + 1) ≤ W k - V k + eps k := fun k ↦ by
    have hdesc := wkLyap_ae_descent hG hr hβ_pos hVFKM hVR (Nat.succ_pos k)
    have hWi := integrable_wkLyap hG beta r rho thetaHat hVR k
    have hVi : Integrable (fun ω ↦
        ‖x (k + 1) ω - x k ω + sublinearEta r beta k • finiteSumOp G (x k ω)‖ ^ 2) μ := by
      simpa only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply] using
        (((hVR.memLp_x (k + 1)).sub (hVR.memLp_x k)).add
          ((hG.memLp_finiteSumOp (hVR.memLp_x k)).const_smul _)).integrable_norm_pow (by norm_num)
    have hdxi : Integrable (fun ω ↦ ‖x (k + 1) ω - x k ω‖ ^ 2) μ := by
      simpa only [Pi.sub_apply] using
        ((hVR.memLp_x (k + 1)).sub (hVR.memLp_x k)).integrable_norm_pow (by norm_num)
    have hUi := hVR.integrable_stepDiffAvgSq hG (k + 1)
    have hint := integral_mono_ae integrable_condExp
      (((hWi.sub (hVi.const_mul _)).add (hdxi.const_mul _)).add (hUi.const_mul _)) hdesc
    simp only [Pi.add_apply, Pi.sub_apply] at hint
    rw [integral_condExp (ℱ.le (k + 1)),
      integral_sub_add_add_const_mul hWi hVi hdxi hUi] at hint
    have h1 : ((k + 1 : ℕ) : ℝ) + r + 1 = (k : ℝ) + r + 2 := by push_cast; ring
    have h2 : 2 * ((k + 1 : ℕ) : ℝ) + r + 1 = 2 * (k : ℝ) + r + 3 := by push_cast; ring
    have h3 : ((k + 1 : ℕ) : ℝ) + r = (k : ℝ) + 1 + r := by push_cast; ring
    simp only [Nat.succ_eq_add_one] at hint
    rw [h1, h2, h3] at hint
    refine hint.trans_eq ?_
    dsimp only [W, V, eps]; ring
  have heps_sum : Summable eps := (hdx_sum.mul_left _).add (hU_sum.mul_left _)
  have hW0 : W 0 = 0 := by
    have hae : wkLyap G beta r rho thetaHat delta x 0 =ᵐ[μ] 0 := by
      filter_upwards [hΔ0] with ω hΔ0ω
      have h0 : x 1 ω - x 0 ω + sublinearEta r beta 0 • finiteSumOp G (x 0 ω) = 0 := by
        rw [hVFKM.step_zero (by simp) ω]; abel
      have hΔ0' : delta 0 ω = 0 := hΔ0ω
      change wkLyap G beta r rho thetaHat delta x 0 ω = 0
      rw [wkLyap_apply, h0, hΔ0', stepDiffAvgSq_zero]; simp
    rw [show W 0 = ∫ ω, wkLyap G beta r rho thetaHat delta x 0 ω ∂μ from rfl,
      integral_congr_ae hae]; simp
  have hbound_C1 : W 0 + ∑' k, eps k ≤
      sublinearC1 r rho theta thetaHat L beta * ‖x₀ - xStar‖ ^ 2 := by
    rw [hW0, zero_add, (hdx_sum.mul_left _).tsum_add (hU_sum.mul_left _),
      tsum_mul_left, tsum_mul_left]
    have hlam_pos := lambdaSublinear_pos hr0 hVR.rho_pos hVR.theta_pos hVR.thetaHat_nonneg hG.pos
      hβ_pos hβ_lt
    have h1 := mul_le_mul_of_nonneg_left hdx_tsum (by positivity : 0 ≤ 2 / r)
    have h2 := mul_le_mul_of_nonneg_left hU_tsum
      (div_nonneg (mul_nonneg (by positivity : 0 ≤ 4 * beta ^ 2)
        (add_nonneg hVR.theta_pos.le hVR.thetaHat_nonneg)) hVR.rho_pos.le)
    have hpsi : 4 * beta ^ 2 * (theta + thetaHat) / rho *
        (sublinearC0 r L beta / lambdaSublinear r rho theta thetaHat L beta * ‖x₀ - xStar‖ ^ 2) =
        psiSublinear r rho theta thetaHat L beta * sublinearC0 r L beta * ‖x₀ - xStar‖ ^ 2 := by
      rw [psiSublinear_def]; field_simp [hVR.rho_pos.ne', hlam_pos.ne']
    have hinit_nn : 0 ≤ 4 * r ^ 2 * (r - 1) * L ^ 2 * beta ^ 2 / (r + 2) * ‖x₀ - xStar‖ ^ 2 := by
      have : 0 ≤ r - 1 := by linarith
      positivity
    rw [sublinearC1_def]
    linarith [show (4 * r ^ 2 * (r - 1) * L ^ 2 * beta ^ 2 / (r + 2) +
        (2 / r + psiSublinear r rho theta thetaHat L beta) * sublinearC0 r L beta) *
        ‖x₀ - xStar‖ ^ 2 =
      4 * r ^ 2 * (r - 1) * L ^ 2 * beta ^ 2 / (r + 2) * ‖x₀ - xStar‖ ^ 2 +
        2 / r * (sublinearC0 r L beta * ‖x₀ - xStar‖ ^ 2) +
        psiSublinear r rho theta thetaHat L beta * sublinearC0 r L beta * ‖x₀ - xStar‖ ^ 2 by ring]
  obtain ⟨hW_lim, hV_sum, _, hV_tsum, hW_le⟩ := MonotoneEquation.quasi_fejer_additive_bounds
    hW_nn hV_nn heps_nn hrec heps_sum
  have hV_eq : V = fun k : ℕ ↦ (r - 2) * (((k : ℝ) + r + 2) *
      ∫ ω, ‖x (k + 1) ω - x k ω + sublinearEta r beta k • finiteSumOp G (x k ω)‖ ^ 2 ∂μ) := by
    ext k; simp only [V, mul_assoc]
  have hsum_v : Summable (fun k : ℕ ↦ ((k : ℝ) + r + 2) *
      ∫ ω, ‖x (k + 1) ω - x k ω + sublinearEta r beta k • finiteSumOp G (x k ω)‖ ^ 2 ∂μ) := by
    have h := hV_sum.mul_left (r - 2)⁻¹
    rw [hV_eq] at h
    simpa only [inv_mul_cancel_left₀ hr2.ne'] using h
  have htsum_v : (r - 2) * ∑' k : ℕ, ((k : ℝ) + r + 2) *
        ∫ ω, ‖x (k + 1) ω - x k ω + sublinearEta r beta k • finiteSumOp G (x k ω)‖ ^ 2 ∂μ ≤
      sublinearC1 r rho theta thetaHat L beta * ‖x₀ - xStar‖ ^ 2 := by
    rw [← tsum_mul_left, ← hV_eq]
    exact hV_tsum.trans hbound_C1
  exact ⟨hW_lim, hsum_v, htsum_v, fun k ↦ (hW_le k).trans hbound_C1⟩

/-- Summability and explicit series bound for `(2k + r + 3) * ∫ ‖G(x k)‖^2`
(second line of `eq:AVFR4NE_convergence`). -/
theorem summable_sublinear_weighted_op_norm_sq [CompleteSpace E] [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 0 < n) {L beta r rho theta thetaHat : ℝ} {G : Fin n → E → E}
    (hG : IsAveragedCocoercive L G) {xStar x₀ : E}
    (hxStar : xStar ∈ MonotoneEquation.zeroSet (finiteSumOp G))
    (hr : 2 < r) (hβ_pos : 0 < beta) (hβ_lt : beta < betaBarSublinear r rho theta thetaHat L)
    {x sTilde : ℕ → Ω → E} {delta : ℕ → Ω → ℝ} (hx0 : ∀ ω, x 0 ω = x₀)
    (hVFKM : IsVFKM (finiteSumOp G) (sublinearTheta r) (sublinearGamma r)
      (sublinearEta r beta) ℱ x sTilde)
    (hVR : IsVarianceReducedEstimator G (sublinearGamma r) ℱ μ x sTilde rho theta thetaHat delta)
    (hΔ0 : delta 0 =ᵐ[μ] 0) :
    Summable (fun k : ℕ ↦ (2 * (k : ℝ) + r + 3) * ∫ ω, ‖finiteSumOp G (x k ω)‖ ^ 2 ∂μ) ∧
      (∑' k : ℕ, (2 * (k : ℝ) + r + 3) * ∫ ω, ‖finiteSumOp G (x k ω)‖ ^ 2 ∂μ ≤
        (r + 2) ^ 2 / (2 * beta ^ 2 * r ^ 2) *
          (sublinearC0 r L beta + 2 * sublinearC1 r rho theta thetaHat L beta / (r - 2)) *
          ‖x₀ - xStar‖ ^ 2) := by
  have hr0 : 0 < r := by linarith
  have hr2 : 0 < r - 2 := by linarith
  obtain ⟨hdx_sum, hdx_tsum, _, _⟩ :=
    summable_sublinear_step_and_stepDiffAvgSq hn hG hxStar hr hβ_pos hβ_lt hx0 hVFKM hVR hΔ0
  obtain ⟨_, hv_sum, hv_tsum, _⟩ :=
    sublinear_wk_bounds hn hG hxStar hr hβ_pos hβ_lt hx0 hVFKM hVR hΔ0
  let cG : ℝ := 2 * beta ^ 2 * r ^ 2 / (r + 2) ^ 2
  have hcG_pos : 0 < cG := by dsimp [cG]; positivity
  have hpt : ∀ k : ℕ, cG * ((2 * (k : ℝ) + r + 3) * ∫ ω, ‖finiteSumOp G (x k ω)‖ ^ 2 ∂μ) ≤
      2 * (((k : ℝ) + r + 2) *
        ∫ ω, ‖x (k + 1) ω - x k ω + sublinearEta r beta k • finiteSumOp G (x k ω)‖ ^ 2 ∂μ) +
      (2 * (k : ℝ) + r + 3) * ∫ ω, ‖x (k + 1) ω - x k ω‖ ^ 2 ∂μ := fun k ↦ by
    have hGi : Integrable (fun ω ↦ ‖finiteSumOp G (x k ω)‖ ^ 2) μ :=
      (hG.memLp_finiteSumOp (hVR.memLp_x k)).integrable_norm_pow (by norm_num)
    have hVi : Integrable (fun ω ↦
        ‖x (k + 1) ω - x k ω + sublinearEta r beta k • finiteSumOp G (x k ω)‖ ^ 2) μ := by
      simpa only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply] using
        (((hVR.memLp_x (k + 1)).sub (hVR.memLp_x k)).add
          ((hG.memLp_finiteSumOp (hVR.memLp_x k)).const_smul _)).integrable_norm_pow (by norm_num)
    have hdxi : Integrable (fun ω ↦ ‖x (k + 1) ω - x k ω‖ ^ 2) μ := by
      simpa only [Pi.sub_apply] using
        ((hVR.memLp_x (k + 1)).sub (hVR.memLp_x k)).integrable_norm_pow (by norm_num)
    have hint := integral_mono (hGi.const_mul cG) (hVi.add hdxi) fun ω ↦
      norm_op_sq_le_v_add_step hr0 hβ_pos k (x (k + 1) ω - x k ω) (finiteSumOp G (x k ω))
    simp only [Pi.add_apply] at hint
    rw [integral_const_mul, integral_add hVi hdxi] at hint
    have hmul := mul_le_mul_of_nonneg_left hint (by positivity : 0 ≤ 2 * (k : ℝ) + r + 3)
    have hcoeff : 2 * (k : ℝ) + r + 3 ≤ 2 * ((k : ℝ) + r + 2) := by linarith
    have hv_le := mul_le_mul_of_nonneg_right hcoeff (integral_nonneg (μ := μ) fun ω ↦
      sq_nonneg ‖x (k + 1) ω - x k ω + sublinearEta r beta k • finiteSumOp G (x k ω)‖)
    linarith [show (2 * (k : ℝ) + r + 3) * (cG * ∫ ω, ‖finiteSumOp G (x k ω)‖ ^ 2 ∂μ) =
        cG * ((2 * (k : ℝ) + r + 3) * ∫ ω, ‖finiteSumOp G (x k ω)‖ ^ 2 ∂μ) by ring,
      show 2 * ((k : ℝ) + r + 2) *
          ∫ ω, ‖x (k + 1) ω - x k ω + sublinearEta r beta k • finiteSumOp G (x k ω)‖ ^ 2 ∂μ =
        2 * (((k : ℝ) + r + 2) *
          ∫ ω, ‖x (k + 1) ω - x k ω + sublinearEta r beta k • finiteSumOp G (x k ω)‖ ^ 2 ∂μ) by
        ring,
      show (2 * (k : ℝ) + r + 3) *
          (∫ ω, ‖x (k + 1) ω - x k ω + sublinearEta r beta k • finiteSumOp G (x k ω)‖ ^ 2 ∂μ +
            ∫ ω, ‖x (k + 1) ω - x k ω‖ ^ 2 ∂μ) =
        (2 * (k : ℝ) + r + 3) *
          ∫ ω, ‖x (k + 1) ω - x k ω + sublinearEta r beta k • finiteSumOp G (x k ω)‖ ^ 2 ∂μ +
        (2 * (k : ℝ) + r + 3) * ∫ ω, ‖x (k + 1) ω - x k ω‖ ^ 2 ∂μ by ring]
  have hdom_sum : Summable (fun k : ℕ ↦ 2 * (((k : ℝ) + r + 2) *
      ∫ ω, ‖x (k + 1) ω - x k ω + sublinearEta r beta k • finiteSumOp G (x k ω)‖ ^ 2 ∂μ) +
      (2 * (k : ℝ) + r + 3) * ∫ ω, ‖x (k + 1) ω - x k ω‖ ^ 2 ∂μ) :=
    (hv_sum.mul_left 2).add hdx_sum
  have hcG_sum : Summable (fun k : ℕ ↦
      cG * ((2 * (k : ℝ) + r + 3) * ∫ ω, ‖finiteSumOp G (x k ω)‖ ^ 2 ∂μ)) :=
    hdom_sum.of_nonneg_of_le (fun k ↦ mul_nonneg hcG_pos.le
      (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _))) hpt
  have hG_sum : Summable (fun k : ℕ ↦
      (2 * (k : ℝ) + r + 3) * ∫ ω, ‖finiteSumOp G (x k ω)‖ ^ 2 ∂μ) := by
    simpa [inv_mul_cancel_left₀ hcG_pos.ne'] using hcG_sum.mul_left cG⁻¹
  have htsum_cG : cG * ∑' k : ℕ, (2 * (k : ℝ) + r + 3) * ∫ ω, ‖finiteSumOp G (x k ω)‖ ^ 2 ∂μ ≤
      (sublinearC0 r L beta + 2 * sublinearC1 r rho theta thetaHat L beta / (r - 2)) *
        ‖x₀ - xStar‖ ^ 2 := by
    have hle := hcG_sum.tsum_le_tsum hpt hdom_sum
    rw [(hv_sum.mul_left 2).tsum_add hdx_sum, tsum_mul_left, tsum_mul_left] at hle
    have hv_div : ∑' k : ℕ, ((k : ℝ) + r + 2) *
        ∫ ω, ‖x (k + 1) ω - x k ω + sublinearEta r beta k • finiteSumOp G (x k ω)‖ ^ 2 ∂μ ≤
        sublinearC1 r rho theta thetaHat L beta * ‖x₀ - xStar‖ ^ 2 / (r - 2) :=
      (le_div_iff₀ hr2).mpr (by linarith)
    linarith [show (sublinearC0 r L beta + 2 * sublinearC1 r rho theta thetaHat L beta / (r - 2)) *
        ‖x₀ - xStar‖ ^ 2 = sublinearC0 r L beta * ‖x₀ - xStar‖ ^ 2 +
          2 * (sublinearC1 r rho theta thetaHat L beta * ‖x₀ - xStar‖ ^ 2 / (r - 2)) by ring]
  refine ⟨hG_sum, ?_⟩
  have hdiv := (le_div_iff₀' hcG_pos).mpr htsum_cG
  have hinv : ((sublinearC0 r L beta + 2 * sublinearC1 r rho theta thetaHat L beta / (r - 2)) *
      ‖x₀ - xStar‖ ^ 2) / cG =
      (r + 2) ^ 2 / (2 * beta ^ 2 * r ^ 2) *
        (sublinearC0 r L beta + 2 * sublinearC1 r rho theta thetaHat L beta / (r - 2)) *
        ‖x₀ - xStar‖ ^ 2 := by
    dsimp [cG]; field_simp [hr0.ne', hβ_pos.ne', show r + 2 ≠ 0 by linarith]
  rwa [hinv] at hdiv

/-- Main sublinear convergence and iteration-complexity theorem for `(VFKM)`
(`th:AVFR4NE_convergence`), establishing all four parts:
(a) summability bounds (`eq:AVFR4NE_convergence`),
(b) Big-O $O(1/k^2)$ rates (`eq:AVFR4NE_convergence2b`),
(c) Small-o $o(1/k^2)$ limits (`eq:AVFR4NE_convergence2c`), and
(d) $O(1/\varepsilon)$ iteration complexity. -/
theorem th_AVFR4NE_convergence [CompleteSpace E] [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 0 < n) {L beta r rho theta thetaHat : ℝ} {G : Fin n → E → E}
    (hG : IsAveragedCocoercive L G) {xStar x₀ : E}
    (hxStar : xStar ∈ MonotoneEquation.zeroSet (finiteSumOp G))
    (hr : 2 < r) (hβ_pos : 0 < beta) (hβ_lt : beta < betaBarSublinear r rho theta thetaHat L)
    {x sTilde : ℕ → Ω → E} {delta : ℕ → Ω → ℝ} (hx0 : ∀ ω, x 0 ω = x₀)
    (hVFKM : IsVFKM (finiteSumOp G) (sublinearTheta r) (sublinearGamma r)
      (sublinearEta r beta) ℱ x sTilde)
    (hVR : IsVarianceReducedEstimator G (sublinearGamma r) ℱ μ x sTilde rho theta thetaHat delta)
    (hΔ0 : delta 0 =ᵐ[μ] 0) :
    (Summable (fun k : ℕ ↦ (2 * (k : ℝ) + r + 3) * ∫ ω, ‖x (k + 1) ω - x k ω‖ ^ 2 ∂μ) ∧
      (∑' k : ℕ, (2 * (k : ℝ) + r + 3) * ∫ ω, ‖x (k + 1) ω - x k ω‖ ^ 2 ∂μ ≤
        sublinearC0 r L beta * ‖x₀ - xStar‖ ^ 2) ∧
      Summable (fun k : ℕ ↦ (2 * (k : ℝ) + r + 3) * ∫ ω, ‖finiteSumOp G (x k ω)‖ ^ 2 ∂μ) ∧
      (∑' k : ℕ, (2 * (k : ℝ) + r + 3) * ∫ ω, ‖finiteSumOp G (x k ω)‖ ^ 2 ∂μ ≤
        (r + 2) ^ 2 / (2 * beta ^ 2 * r ^ 2) *
          (sublinearC0 r L beta + 2 * sublinearC1 r rho theta thetaHat L beta / (r - 2)) *
          ‖x₀ - xStar‖ ^ 2)) ∧
    ((∀ k : ℕ, ∫ ω, ‖x (k + 1) ω - x k ω‖ ^ 2 ∂μ ≤
        sublinearC2 r rho theta thetaHat L beta * ‖x₀ - xStar‖ ^ 2 / ((k : ℝ) + r + 2) ^ 2) ∧
      (∀ k : ℕ, ∫ ω, ‖finiteSumOp G (x k ω)‖ ^ 2 ∂μ ≤
        sublinearC3 r rho theta thetaHat L beta * ‖x₀ - xStar‖ ^ 2 /
          (beta ^ 2 * ((k : ℝ) + r - 1) * ((k : ℝ) + r + 2)))) ∧
    (Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * ∫ ω, ‖x (k + 1) ω - x k ω‖ ^ 2 ∂μ) atTop (𝓝 0) ∧
      Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * ∫ ω, ‖finiteSumOp G (x k ω)‖ ^ 2 ∂μ) atTop (𝓝 0)) ∧
    (∀ ε > 0, ∀ k : ℕ,
      Real.sqrt (sublinearC3 r rho theta thetaHat L beta) * ‖x₀ - xStar‖ / (beta * ε) ≤
        (k : ℝ) + r - 1 →
      ∫ ω, ‖finiteSumOp G (x k ω)‖ ^ 2 ∂μ ≤ ε ^ 2) := by
  have hr0 : 0 < r := by linarith
  have hβ_inv : beta ≤ L⁻¹ :=
    (hβ_lt.trans (betaBarSublinear_lt_inv_L hr0 hVR.rho_pos hVR.theta_pos hVR.thetaHat_nonneg
      hG.pos)).le
  have hlam_pos := lambdaSublinear_pos hr0 hVR.rho_pos hVR.theta_pos hVR.thetaHat_nonneg hG.pos
    hβ_pos hβ_lt
  obtain ⟨hdx_sum, hdx_tsum, hU_sum, hU_tsum⟩ :=
    summable_sublinear_step_and_stepDiffAvgSq hn hG hxStar hr hβ_pos hβ_lt hx0 hVFKM hVR hΔ0
  obtain ⟨⟨lW, _, hW_tend⟩, hv_sum, _, hW_le⟩ :=
    sublinear_wk_bounds hn hG hxStar hr hβ_pos hβ_lt hx0 hVFKM hVR hΔ0
  obtain ⟨hG_sum, hG_tsum⟩ :=
    summable_sublinear_weighted_op_norm_sq hn hG hxStar hr hβ_pos hβ_lt hx0 hVFKM hVR hΔ0
  have hΔ_sum0 := summable_sublinear_weighted_delta hn hG hxStar hr hβ_pos hβ_lt hx0 hVFKM hVR hΔ0
  have hU_sum0 := summable_sublinear_weighted_stepDiffAvgSq hn hG hxStar hr hβ_pos hβ_lt hx0 hVFKM
    hVR hΔ0
  have hΔ_tend : Tendsto (fun k : ℕ ↦ ((k : ℝ) + r) ^ 2 * ∫ ω, delta k ω ∂μ) atTop (𝓝 0) :=
    hΔ_sum0.tendsto_atTop_zero
  have hU_tend : Tendsto (fun k : ℕ ↦
      ((k : ℝ) + r) ^ 2 * ∫ ω, stepDiffAvgSq G (fun m ↦ x m ω) k ∂μ) atTop (𝓝 0) :=
    hU_sum0.tendsto_atTop_zero
  -- Step 3: Big-O and small-o for v^k
  let vNorm : ℕ → ℝ := fun k ↦
    ∫ ω, ‖x (k + 1) ω - x k ω + sublinearEta r beta k • finiteSumOp G (x k ω)‖ ^ 2 ∂μ
  have hV_int : ∀ k, Integrable (fun ω ↦
      ‖x (k + 1) ω - x k ω + sublinearEta r beta k • finiteSumOp G (x k ω)‖ ^ 2) μ := fun k ↦ by
    simpa only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply] using
      (((hVR.memLp_x (k + 1)).sub (hVR.memLp_x k)).add
        ((hG.memLp_finiteSumOp (hVR.memLp_x k)).const_smul _)).integrable_norm_pow (by norm_num)
  have hWk_decomp : ∀ k, ∫ ω, wkLyap G beta r rho thetaHat delta x k ω ∂μ =
      ((k : ℝ) + r - 1) * ((k : ℝ) + r + 2) * vNorm k +
        4 * beta ^ 2 * (1 - rho) / rho * (((k : ℝ) + r) ^ 2 * ∫ ω, delta k ω ∂μ) +
        4 * beta ^ 2 * thetaHat / rho *
          (((k : ℝ) + r) ^ 2 * ∫ ω, stepDiffAvgSq G (fun m ↦ x m ω) k ∂μ) := fun k ↦ by
    simp only [wkLyap_def]
    rw [integral_add_const_mul3 (hV_int k) (hVR.integrable_delta k)
      (hVR.integrable_stepDiffAvgSq hG k)]
    dsimp only [vNorm]; ring
  have hv_bigO : ∀ k, vNorm k ≤
      sublinearC1 r rho theta thetaHat L beta * ‖x₀ - xStar‖ ^ 2 /
        (((k : ℝ) + r - 1) * ((k : ℝ) + r + 2)) := fun k ↦ by
    have hden : 0 < ((k : ℝ) + r - 1) * ((k : ℝ) + r + 2) :=
      mul_pos (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
    refine (le_div_iff₀' hden).mpr ?_
    have h1r : 0 ≤ 1 - rho := sub_nonneg.mpr hVR.rho_le_one
    have hrho := hVR.rho_pos
    have htH := hVR.thetaHat_nonneg
    have hΔnn : 0 ≤ ((k : ℝ) + r) ^ 2 * ∫ ω, delta k ω ∂μ :=
      mul_nonneg (sq_nonneg _) (integral_nonneg_of_ae (hVR.nonneg_delta k))
    have hUnn : 0 ≤ ((k : ℝ) + r) ^ 2 * ∫ ω, stepDiffAvgSq G (fun m ↦ x m ω) k ∂μ :=
      mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ stepDiffAvgSq_nonneg _ _ _)
    have hle := hW_le k
    rw [hWk_decomp k] at hle
    have ht1 : 0 ≤ 4 * beta ^ 2 * (1 - rho) / rho * (((k : ℝ) + r) ^ 2 * ∫ ω, delta k ω ∂μ) := by
      positivity
    have ht2 : 0 ≤ 4 * beta ^ 2 * thetaHat / rho *
        (((k : ℝ) + r) ^ 2 * ∫ ω, stepDiffAvgSq G (fun m ↦ x m ω) k ∂μ) := by positivity
    linarith
  have hv_tend : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * vNorm k) atTop (𝓝 0) := by
    have hq_tend : Tendsto (fun k : ℕ ↦ ((k : ℝ) + (r - 1)) * ((k : ℝ) + (r + 2)) * vNorm k)
        atTop (𝓝 lW) := by
      have hsub := (hW_tend.sub (hΔ_tend.const_mul (4 * beta ^ 2 * (1 - rho) / rho))).sub
        (hU_tend.const_mul (4 * beta ^ 2 * thetaHat / rho))
      simp only [mul_zero, sub_zero] at hsub
      refine hsub.congr fun k ↦ ?_
      rw [hWk_decomp k]; ring
    have hv_sum' : Summable (fun k : ℕ ↦ (1 * (k : ℝ) + (r + 2)) * vNorm k) := by
      simpa only [one_mul, add_assoc] using hv_sum
    exact (MonotoneEquation.tendsto_quadratic_mul_zero_of_summable_linear_mul zero_lt_one
      (fun k ↦ integral_nonneg fun _ ↦ sq_nonneg _) hv_sum' ⟨lW, hq_tend⟩).2
  -- Step 4: Big-O and small-o for ‖x(k+1) - x k‖^2 via Z_k
  let Z : ℕ → ℝ := fun k ↦ ∫ ω, zkLyap G beta r rho thetaHat delta x k ω ∂μ
  let epsZ : ℕ → ℝ := fun k ↦
    4 * r * beta ^ 2 * ((2 * ((k + 1 : ℕ) : ℝ) + r + 3) *
      ∫ ω, ‖finiteSumOp G (x (k + 1) ω)‖ ^ 2 ∂μ) +
    4 * beta ^ 2 * (theta + thetaHat) / rho *
      (((k : ℝ) + 1 + r) ^ 2 * ∫ ω, stepDiffAvgSq G (fun m ↦ x m ω) (k + 1) ∂μ)
  have hZ_nn : ∀ k, 0 ≤ Z k := fun k ↦ integral_zkLyap_nonneg hVR k
  have hepsZ_nn : ∀ k, 0 ≤ epsZ k := fun k ↦
    add_nonneg (mul_nonneg (by positivity) (mul_nonneg (by positivity)
      (integral_nonneg fun _ ↦ sq_nonneg _)))
      (mul_nonneg (div_nonneg (mul_nonneg (by positivity : 0 ≤ 4 * beta ^ 2)
        (add_nonneg hVR.theta_pos.le hVR.thetaHat_nonneg)) hVR.rho_pos.le)
        (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ stepDiffAvgSq_nonneg _ _ _)))
  have hZ_rec : ∀ k, Z (k + 1) ≤ Z k - 0 + epsZ k := fun k ↦ by
    have hdesc := le_AVFR4NE_auxiliary_lemma2 hn hG hr0 hβ_pos hβ_inv hVFKM hVR (Nat.succ_pos k)
    have hZi := integrable_zkLyap hG beta r rho thetaHat hVR k
    have hGi : Integrable (fun ω ↦ ‖finiteSumOp G (x (k + 1) ω)‖ ^ 2) μ :=
      (hG.memLp_finiteSumOp (hVR.memLp_x (k + 1))).integrable_norm_pow (by norm_num)
    have hUi := hVR.integrable_stepDiffAvgSq hG (k + 1)
    have hint := integral_mono_ae integrable_condExp
      ((hZi.add (hGi.const_mul _)).add (hUi.const_mul _)) hdesc
    simp only [Pi.add_apply] at hint
    rw [integral_condExp (ℱ.le (k + 1)), integral_add_const_mul2 hZi hGi hUi] at hint
    have h3 : ((k + 1 : ℕ) : ℝ) + r = (k : ℝ) + 1 + r := by push_cast; ring
    simp only [Nat.succ_eq_add_one] at hint
    rw [h3] at hint
    refine hint.trans_eq ?_
    dsimp only [Z, epsZ]; ring
  have hG_shift_sum : Summable (fun k : ℕ ↦
      (2 * ((k + 1 : ℕ) : ℝ) + r + 3) * ∫ ω, ‖finiteSumOp G (x (k + 1) ω)‖ ^ 2 ∂μ) :=
    (summable_nat_add_iff 1).mpr hG_sum
  have hG_shift_le : ∑' k : ℕ, (2 * ((k + 1 : ℕ) : ℝ) + r + 3) *
        ∫ ω, ‖finiteSumOp G (x (k + 1) ω)‖ ^ 2 ∂μ ≤
      ∑' k : ℕ, (2 * (k : ℝ) + r + 3) * ∫ ω, ‖finiteSumOp G (x k ω)‖ ^ 2 ∂μ := by
    have hsplit := hG_sum.tsum_eq_zero_add
    have h0 : 0 ≤ (2 * ((0 : ℕ) : ℝ) + r + 3) * ∫ ω, ‖finiteSumOp G (x 0 ω)‖ ^ 2 ∂μ :=
      mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)
    linarith
  have hepsZ_sum : Summable epsZ := (hG_shift_sum.mul_left _).add (hU_sum.mul_left _)
  obtain ⟨⟨lZ, _, hZ_tend⟩, _, _, _, hZ_le⟩ := MonotoneEquation.quasi_fejer_additive_bounds
    hZ_nn (fun _ ↦ le_rfl) hepsZ_nn hZ_rec hepsZ_sum
  have hZ0 : Z 0 ≤ 4 * r ^ 2 * L ^ 2 * beta ^ 2 * ‖x₀ - xStar‖ ^ 2 := by
    have hae : zkLyap G beta r rho thetaHat delta x 0 ≤ᵐ[μ]
        fun _ ↦ 4 * r ^ 2 * L ^ 2 * beta ^ 2 * ‖x₀ - xStar‖ ^ 2 := by
      filter_upwards [hΔ0] with ω hΔ0ω
      have hΔ0' : delta 0 ω = 0 := hΔ0ω
      have hstep0 := hVFKM.step_zero (by simp) ω
      have hlip := hG.norm_finiteSumOp_sub_le hn (x 0 ω) xStar
      rw [MonotoneEquation.mem_zeroSet_iff.mp hxStar, sub_zero, hx0 ω] at hlip
      have hG0 : ‖finiteSumOp G x₀‖ ^ 2 ≤ L ^ 2 * ‖x₀ - xStar‖ ^ 2 := by
        simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hlip 2
      have hnorm : ((0 : ℕ) + r + 2) ^ 2 * ‖x 1 ω - x 0 ω‖ ^ 2 =
          4 * r ^ 2 * beta ^ 2 * ‖finiteSumOp G x₀‖ ^ 2 := by
        rw [hstep0, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, sublinearEta_apply,
          hx0 ω]
        have hr2 : r + 2 ≠ 0 := by linarith
        simp only [Nat.cast_zero, zero_add]; field_simp [hr2]; ring
      rw [zkLyap_apply, stepDiffAvgSq_zero, hΔ0', mul_zero, add_zero, mul_zero, add_zero, hnorm]
      have := mul_le_mul_of_nonneg_left hG0 (by positivity : 0 ≤ 4 * r ^ 2 * beta ^ 2)
      linarith
    have hint := integral_mono_ae (integrable_zkLyap hG beta r rho thetaHat hVR 0)
      (integrable_const _) hae
    simpa [Z] using hint
  have hZ_C2 : ∀ k, Z k ≤ sublinearC2 r rho theta thetaHat L beta * ‖x₀ - xStar‖ ^ 2 := fun k ↦ by
    refine (hZ_le k).trans ?_
    rw [(hG_shift_sum.mul_left _).tsum_add (hU_sum.mul_left _), tsum_mul_left, tsum_mul_left]
    have h1 := mul_le_mul_of_nonneg_left (hG_shift_le.trans hG_tsum)
      (by positivity : 0 ≤ 4 * r * beta ^ 2)
    have h2 := mul_le_mul_of_nonneg_left hU_tsum
      (div_nonneg (mul_nonneg (by positivity : 0 ≤ 4 * beta ^ 2)
        (add_nonneg hVR.theta_pos.le hVR.thetaHat_nonneg)) hVR.rho_pos.le)
    have hcoefG : 4 * r * beta ^ 2 * ((r + 2) ^ 2 / (2 * beta ^ 2 * r ^ 2) *
        (sublinearC0 r L beta + 2 * sublinearC1 r rho theta thetaHat L beta / (r - 2)) *
        ‖x₀ - xStar‖ ^ 2) =
        (2 * (r + 2) ^ 2 / r * sublinearC0 r L beta +
          4 * (r + 2) ^ 2 * sublinearC1 r rho theta thetaHat L beta / (r * (r - 2))) *
          ‖x₀ - xStar‖ ^ 2 := by
      field_simp [hr0.ne', hβ_pos.ne', show r - 2 ≠ 0 by linarith]; ring
    have hcoefU : 4 * beta ^ 2 * (theta + thetaHat) / rho *
        (sublinearC0 r L beta / lambdaSublinear r rho theta thetaHat L beta * ‖x₀ - xStar‖ ^ 2) =
        psiSublinear r rho theta thetaHat L beta * sublinearC0 r L beta * ‖x₀ - xStar‖ ^ 2 := by
      rw [psiSublinear_def]; field_simp [hVR.rho_pos.ne', hlam_pos.ne']
    rw [sublinearC2_def]
    linarith [show (4 * r ^ 2 * L ^ 2 * beta ^ 2 +
        (psiSublinear r rho theta thetaHat L beta + 2 * (r + 2) ^ 2 / r) * sublinearC0 r L beta +
        4 * (r + 2) ^ 2 * sublinearC1 r rho theta thetaHat L beta / (r * (r - 2))) *
        ‖x₀ - xStar‖ ^ 2 =
      4 * r ^ 2 * L ^ 2 * beta ^ 2 * ‖x₀ - xStar‖ ^ 2 +
        psiSublinear r rho theta thetaHat L beta * sublinearC0 r L beta * ‖x₀ - xStar‖ ^ 2 +
        (2 * (r + 2) ^ 2 / r * sublinearC0 r L beta +
          4 * (r + 2) ^ 2 * sublinearC1 r rho theta thetaHat L beta / (r * (r - 2))) *
          ‖x₀ - xStar‖ ^ 2 by ring]
  have hZk_decomp : ∀ k, Z k = ((k : ℝ) + r + 2) ^ 2 * ∫ ω, ‖x (k + 1) ω - x k ω‖ ^ 2 ∂μ +
      4 * beta ^ 2 * (1 - rho) / rho * (((k : ℝ) + r) ^ 2 * ∫ ω, delta k ω ∂μ) +
      4 * beta ^ 2 * thetaHat / rho *
        (((k : ℝ) + r) ^ 2 * ∫ ω, stepDiffAvgSq G (fun m ↦ x m ω) k ∂μ) := fun k ↦ by
    have hdxi : Integrable (fun ω ↦ ‖x (k + 1) ω - x k ω‖ ^ 2) μ := by
      simpa only [Pi.sub_apply] using
        ((hVR.memLp_x (k + 1)).sub (hVR.memLp_x k)).integrable_norm_pow (by norm_num)
    simp only [Z, zkLyap_def]
    rw [integral_add_const_mul3 hdxi (hVR.integrable_delta k)
      (hVR.integrable_stepDiffAvgSq hG k)]; ring
  have hdx_bigO : ∀ k : ℕ, ∫ ω, ‖x (k + 1) ω - x k ω‖ ^ 2 ∂μ ≤
      sublinearC2 r rho theta thetaHat L beta * ‖x₀ - xStar‖ ^ 2 /
        ((k : ℝ) + r + 2) ^ 2 := fun k ↦ by
    have hden : 0 < ((k : ℝ) + r + 2) ^ 2 := by positivity
    refine (le_div_iff₀' hden).mpr ?_
    have h1r : 0 ≤ 1 - rho := sub_nonneg.mpr hVR.rho_le_one
    have hrho := hVR.rho_pos
    have htH := hVR.thetaHat_nonneg
    have hΔnn : 0 ≤ ((k : ℝ) + r) ^ 2 * ∫ ω, delta k ω ∂μ :=
      mul_nonneg (sq_nonneg _) (integral_nonneg_of_ae (hVR.nonneg_delta k))
    have hUnn : 0 ≤ ((k : ℝ) + r) ^ 2 * ∫ ω, stepDiffAvgSq G (fun m ↦ x m ω) k ∂μ :=
      mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ stepDiffAvgSq_nonneg _ _ _)
    have hle := hZ_C2 k
    rw [hZk_decomp k] at hle
    have ht1 : 0 ≤ 4 * beta ^ 2 * (1 - rho) / rho * (((k : ℝ) + r) ^ 2 * ∫ ω, delta k ω ∂μ) := by
      positivity
    have ht2 : 0 ≤ 4 * beta ^ 2 * thetaHat / rho *
        (((k : ℝ) + r) ^ 2 * ∫ ω, stepDiffAvgSq G (fun m ↦ x m ω) k ∂μ) := by positivity
    linarith
  have hdx_tend : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * ∫ ω, ‖x (k + 1) ω - x k ω‖ ^ 2 ∂μ)
      atTop (𝓝 0) := by
    have hq_tend : Tendsto (fun k : ℕ ↦
        ((k : ℝ) + (r + 2)) * ((k : ℝ) + (r + 2)) * ∫ ω, ‖x (k + 1) ω - x k ω‖ ^ 2 ∂μ)
        atTop (𝓝 lZ) := by
      have hsub := (hZ_tend.sub (hΔ_tend.const_mul (4 * beta ^ 2 * (1 - rho) / rho))).sub
        (hU_tend.const_mul (4 * beta ^ 2 * thetaHat / rho))
      simp only [mul_zero, sub_zero] at hsub
      refine hsub.congr fun k ↦ ?_
      rw [hZk_decomp k]; ring
    have hdx_sum' : Summable (fun k : ℕ ↦
        (2 * (k : ℝ) + (r + 3)) * ∫ ω, ‖x (k + 1) ω - x k ω‖ ^ 2 ∂μ) := by
      simpa only [add_assoc] using hdx_sum
    exact (MonotoneEquation.tendsto_quadratic_mul_zero_of_summable_linear_mul zero_lt_two
      (fun k ↦ integral_nonneg fun _ ↦ sq_nonneg _) hdx_sum' ⟨lZ, hq_tend⟩).2
  -- Step 5: Big-O, small-o, and ε-complexity for ‖G(x k)‖^2
  have hG_le_v_dx : ∀ k : ℕ, ∫ ω, ‖finiteSumOp G (x k ω)‖ ^ 2 ∂μ ≤
      (r + 2) ^ 2 / (2 * beta ^ 2 * r ^ 2) *
        (vNorm k + ∫ ω, ‖x (k + 1) ω - x k ω‖ ^ 2 ∂μ) := fun k ↦ by
    have hGi : Integrable (fun ω ↦ ‖finiteSumOp G (x k ω)‖ ^ 2) μ :=
      (hG.memLp_finiteSumOp (hVR.memLp_x k)).integrable_norm_pow (by norm_num)
    have hdxi : Integrable (fun ω ↦ ‖x (k + 1) ω - x k ω‖ ^ 2) μ := by
      simpa only [Pi.sub_apply] using
        ((hVR.memLp_x (k + 1)).sub (hVR.memLp_x k)).integrable_norm_pow (by norm_num)
    have hint := integral_mono (hGi.const_mul (2 * beta ^ 2 * r ^ 2 / (r + 2) ^ 2))
      ((hV_int k).add hdxi) fun ω ↦
        norm_op_sq_le_v_add_step hr0 hβ_pos k (x (k + 1) ω - x k ω) (finiteSumOp G (x k ω))
    simp only [Pi.add_apply] at hint
    rw [integral_const_mul, integral_add (hV_int k) hdxi] at hint
    have hmul := mul_le_mul_of_nonneg_left hint
      (by positivity : 0 ≤ (r + 2) ^ 2 / (2 * beta ^ 2 * r ^ 2))
    have hcancel : (r + 2) ^ 2 / (2 * beta ^ 2 * r ^ 2) *
        (2 * beta ^ 2 * r ^ 2 / (r + 2) ^ 2 * ∫ ω, ‖finiteSumOp G (x k ω)‖ ^ 2 ∂μ) =
        ∫ ω, ‖finiteSumOp G (x k ω)‖ ^ 2 ∂μ := by
      field_simp [hr0.ne', hβ_pos.ne', show r + 2 ≠ 0 by linarith]
    rwa [hcancel] at hmul
  have hG_bigO : ∀ k : ℕ, ∫ ω, ‖finiteSumOp G (x k ω)‖ ^ 2 ∂μ ≤
      sublinearC3 r rho theta thetaHat L beta * ‖x₀ - xStar‖ ^ 2 /
        (beta ^ 2 * ((k : ℝ) + r - 1) * ((k : ℝ) + r + 2)) := fun k ↦ by
    have hkr1 : 0 < (k : ℝ) + r - 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hkr2 : 0 < (k : ℝ) + r + 2 := by positivity
    have hle_den : ((k : ℝ) + r - 1) * ((k : ℝ) + r + 2) ≤ ((k : ℝ) + r + 2) ^ 2 := by nlinarith
    have hdx_weak : ∫ ω, ‖x (k + 1) ω - x k ω‖ ^ 2 ∂μ ≤
        sublinearC2 r rho theta thetaHat L beta * ‖x₀ - xStar‖ ^ 2 /
          (((k : ℝ) + r - 1) * ((k : ℝ) + r + 2)) :=
      (hdx_bigO k).trans (div_le_div_of_nonneg_left
        (mul_nonneg (sublinearC2_pos hr hVR.rho_pos hVR.theta_pos hVR.thetaHat_nonneg hG.pos
          hβ_pos hβ_lt).le (sq_nonneg _)) (mul_pos hkr1 hkr2) hle_den)
    refine (hG_le_v_dx k).trans ?_
    have hsum := mul_le_mul_of_nonneg_left (add_le_add (hv_bigO k) hdx_weak)
      (by positivity : 0 ≤ (r + 2) ^ 2 / (2 * beta ^ 2 * r ^ 2))
    refine hsum.trans_eq ?_
    rw [sublinearC3_def]; field_simp [hr0.ne', hβ_pos.ne', hkr1.ne', hkr2.ne']
  have hG_tend : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * ∫ ω, ‖finiteSumOp G (x k ω)‖ ^ 2 ∂μ)
      atTop (𝓝 0) := by
    refine squeeze_zero (g := fun k : ℕ ↦ ((r + 2) ^ 2 / (2 * beta ^ 2 * r ^ 2)) *
        ((k : ℝ) ^ 2 * vNorm k + (k : ℝ) ^ 2 * ∫ ω, ‖x (k + 1) ω - x k ω‖ ^ 2 ∂μ))
      (fun k ↦ mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _))
      (fun k ↦ ?_) ?_
    · exact (mul_le_mul_of_nonneg_left (hG_le_v_dx k) (sq_nonneg _)).trans_eq (by ring)
    · have h := (hv_tend.add hdx_tend).const_mul ((r + 2) ^ 2 / (2 * beta ^ 2 * r ^ 2))
      simpa only [add_zero, mul_zero] using h
  have hcomplex : ∀ ε > 0, ∀ k : ℕ,
      Real.sqrt (sublinearC3 r rho theta thetaHat L beta) * ‖x₀ - xStar‖ / (beta * ε) ≤
        (k : ℝ) + r - 1 →
      ∫ ω, ‖finiteSumOp G (x k ω)‖ ^ 2 ∂μ ≤ ε ^ 2 := fun ε hε k hk_ge ↦ by
    have hC3_nn := sublinearC3_nonneg hr hVR.rho_pos hVR.theta_pos hVR.thetaHat_nonneg hG.pos
      hβ_pos hβ_lt
    have hkr1 : 0 < (k : ℝ) + r - 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hkr2 : 0 < (k : ℝ) + r + 2 := by positivity
    have hsq := pow_le_pow_left₀ (by positivity) hk_ge 2
    rw [div_pow, mul_pow, Real.sq_sqrt hC3_nn, mul_pow, div_le_iff₀ (by positivity)] at hsq
    refine (hG_bigO k).trans ((div_le_iff₀ (by positivity)).mpr ?_)
    have hle_prod : ((k : ℝ) + r - 1) ^ 2 ≤ ((k : ℝ) + r - 1) * ((k : ℝ) + r + 2) := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left hle_prod (by positivity : 0 ≤ ε ^ 2 * beta ^ 2)
    linarith
  exact ⟨⟨hdx_sum, hdx_tsum, hG_sum, hG_tsum⟩, ⟨hdx_bigO, hG_bigO⟩, ⟨hdx_tend, hG_tend⟩, hcomplex⟩

end SublinearConvergence

end

end Papers.arxiv_2406_02413
