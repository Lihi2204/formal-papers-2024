module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joan Ponce, Horst R. Thieme, "A
   Kermack--McKendrick type epidemic model with double threshold phenomenon (and a possible
   application to Covid-19)", arXiv:2409.17278 (v1), https://arxiv.org/abs/2409.17278v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_17278.AbstractConvexJumps
public import Papers.arxiv_2409_17278.DistributedVolterra
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Final-Size Curve, Convexity, and Jump Threshold for Distributed Resistance

Leibniz derivatives, asymptotics, convexity/concavity inheritance, quadratic behavior near zero,
smooth subthreshold regularity, jump existence, unique critical point under increasing resistance
density, and jump threshold $\mathcal{T} < \mathcal{R}_\diamond$ in Joan Ponce and Horst R. Thieme,
*"A Kermack--McKendrick type epidemic model with double threshold phenomenon (and a possible
application to Covid-19)"* (`arXiv:2409.17278v1`), under standard Lean axioms.

## Main declarations
- `hasDerivWithinAt_distributedKernel`, `hasDerivWithinAt_distributedDerivIntegral`,
  `contDiffOn_distributedKernel`, `distributedDerivIntegral_eq_subst`, `distributedKernel_le`,
  `tendsto_distributedResponse_atTop`, `tendsto_distributedKernel_atTop`,
  `tendsto_distributedDerivIntegral_atTop`, `exists_pos_distributedDerivIntegral`,
  `not_convexOn_or_concaveOn_distributedKernel`, `distributedDerivIntegral_lt_one`,
  `deriv_distributedKernel_lt`
- `concaveOn_distributedKernel_of_support_bdd`, `convexOn_distributedKernel_of_monotoneOn`,
  `behav_zero_distributed`, `finalSizeCurve_distributedKernel_le`, `fin_size_convex_cave`
- `distributed_finalSize_derivative`, `tendsto_distributedCumForce_unique_finalSize`,
  `distributed_jump_exists`, `density_creates_jump`, `distributedJumpThreshold_props`

## Source correspondence & errata
`main.tex`, Remark `re:F-R0` and Section 6 (`sec:dist-final-size`,
L1958--2203). Source discrepancies: None.
-/

public section
namespace Papers.arxiv_2409_17278
open Filter MeasureTheory Set Topology
open scoped Interval

/-! ### Leibniz derivatives, $C^2$ regularity, and substitution -/
private noncomputable def sigmaExt (σ : ℝ → ℝ) (m : ℝ) : ℝ := σ (max m 0)
private noncomputable def derivIntegralExt (σ : ℝ → ℝ) (y : ℝ) : ℝ :=
  Real.exp (-y) * ∫ m in (0 : ℝ)..y, sigmaExt σ m * Real.exp m
private noncomputable def kernelExt (R_d : ℝ) (σ : ℝ → ℝ) (y : ℝ) : ℝ :=
  R_d * ((∫ m in (0 : ℝ)..y, sigmaExt σ m) - derivIntegralExt σ y)
private lemma continuous_sigmaExt {σ} (hσ : ContinuousOn σ (Ici 0)) : Continuous (sigmaExt σ) :=
  hσ.comp_continuous (continuous_id.max continuous_const) fun m ↦ le_max_right m 0
private lemma continuous_sigmaExt_mul_exp {σ} (hσ : ContinuousOn σ (Ici 0)) :
    Continuous (fun m ↦ sigmaExt σ m * Real.exp m) :=
  (continuous_sigmaExt hσ).mul Real.continuous_exp
private lemma continuous_integral_right {g : ℝ → ℝ} (hg : Continuous g) (y : ℝ) :
    HasDerivAt (fun u ↦ ∫ m in (0 : ℝ)..u, g m) (g y) y :=
  intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 y)
    (hg.stronglyMeasurableAtFilter volume (𝓝 y)) hg.continuousAt
private lemma eqOn_derivIntegralExt (σ : ℝ → ℝ) :
    EqOn (derivIntegralExt σ) (distributedDerivIntegral σ) (Ici 0) := fun y (hy : 0 ≤ y) ↦ by
  dsimp only [derivIntegralExt]
  rw [distributedDerivIntegral_apply, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun m hm ↦ ?_; rw [uIcc_of_le hy] at hm
  rw [sigmaExt, max_eq_left hm.1, Real.exp_sub, div_eq_mul_inv, Real.exp_neg]; ring
private lemma eqOn_kernelExt (R_d : ℝ) {σ} (hσ : ContinuousOn σ (Ici 0)) :
    EqOn (kernelExt R_d σ) (distributedKernel R_d σ) (Ici 0) := fun y (hy : 0 ≤ y) ↦ by
  have hg₁ := continuous_sigmaExt hσ
  have hg₂ : Continuous (fun m ↦ Real.exp (-y) * (sigmaExt σ m * Real.exp m)) :=
    continuous_const.mul (continuous_sigmaExt_mul_exp hσ)
  dsimp only [kernelExt, derivIntegralExt]; rw [distributedKernel_apply]; congr 1
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (hg₁.intervalIntegrable 0 y) (hg₂.intervalIntegrable 0 y)]
  refine intervalIntegral.integral_congr fun m hm ↦ ?_; rw [uIcc_of_le hy] at hm
  rw [sigmaExt, max_eq_left hm.1, skellam_apply, neg_sub, Real.exp_sub, div_eq_mul_inv,
    Real.exp_neg]; ring
private lemma hasDerivAt_derivIntegralExt {σ} (hσ : ContinuousOn σ (Ici 0)) (y : ℝ) :
    HasDerivAt (derivIntegralExt σ) (sigmaExt σ y - derivIntegralExt σ y) y := by
  have hd : HasDerivAt (fun u ↦ Real.exp (-u)) (-Real.exp (-y)) y := by
    convert (hasDerivAt_neg y).exp using 1; ring
  convert hd.mul (continuous_integral_right (continuous_sigmaExt_mul_exp hσ) y) using 1
  · rfl
  · dsimp only [derivIntegralExt]
    have h1 : Real.exp (-y) * Real.exp y = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    linear_combination sigmaExt σ y * h1.symm
private lemma hasDerivAt_kernelExt (R_d : ℝ) {σ} (hσ : ContinuousOn σ (Ici 0)) (y : ℝ) :
    HasDerivAt (kernelExt R_d σ) (R_d * derivIntegralExt σ y) y := by
  convert (((continuous_integral_right (continuous_sigmaExt hσ) y).sub
    (hasDerivAt_derivIntegralExt hσ y)).const_mul R_d) using 1 <;> [rfl; ring]
private lemma contDiff_derivIntegralExt {σ} (hσ : ContinuousOn σ (Ici 0)) :
    ContDiff ℝ 1 (derivIntegralExt σ) := by
  have hd : Differentiable ℝ (derivIntegralExt σ) :=
    fun y ↦ (hasDerivAt_derivIntegralExt hσ y).differentiableAt
  exact contDiff_one_iff_deriv.mpr ⟨hd, (funext fun y ↦ (hasDerivAt_derivIntegralExt hσ y).deriv) ▸
    (continuous_sigmaExt hσ).sub hd.continuous⟩
private lemma contDiff_kernelExt (R_d : ℝ) {σ} (hσ : ContinuousOn σ (Ici 0)) :
    ContDiff ℝ 2 (kernelExt R_d σ) :=
  (contDiff_succ_iff_deriv (n := 1)).mpr ⟨fun y ↦ (hasDerivAt_kernelExt R_d hσ y).differentiableAt,
    by simp, (funext fun y ↦ (hasDerivAt_kernelExt R_d hσ y).deriv) ▸
      contDiff_const.mul (contDiff_derivIntegralExt hσ)⟩

/-- At $y = 0$, `distributedDerivIntegral σ 0` vanishes. -/
theorem distributedDerivIntegral_zero (σ : ℝ → ℝ) : distributedDerivIntegral σ 0 = 0 := by simp

private lemma hdw_distributedKernel (R_d : ℝ) {σ} (hσ : ContinuousOn σ (Ici 0)) {y} (hy : 0 ≤ y) :
    HasDerivWithinAt (distributedKernel R_d σ) (R_d * distributedDerivIntegral σ y) (Ici 0) y :=
  eqOn_derivIntegralExt σ hy ▸ ((hasDerivAt_kernelExt R_d hσ y).hasDerivWithinAt).congr
    (eqOn_kernelExt R_d hσ).symm (eqOn_kernelExt R_d hσ hy).symm
private lemma hd_distributedKernel (R_d : ℝ) {σ} (hσ : ContinuousOn σ (Ici 0)) {y} (hy : 0 < y) :
    HasDerivAt (distributedKernel R_d σ) (R_d * distributedDerivIntegral σ y) y :=
  (hdw_distributedKernel R_d hσ hy.le).hasDerivAt (Ici_mem_nhds hy)
private lemma dw_distributedKernel (R_d : ℝ) {σ} (hσ : ContinuousOn σ (Ici 0)) {y} (hy : 0 ≤ y) :
    derivWithin (distributedKernel R_d σ) (Ici 0) y = R_d * distributedDerivIntegral σ y :=
  (hdw_distributedKernel R_d hσ hy).derivWithin (uniqueDiffOn_Ici 0 y hy)
private lemma dw_distributedKernel_zero (R_d : ℝ) {σ} (hσ : ContinuousOn σ (Ici 0)) :
    derivWithin (distributedKernel R_d σ) (Ici 0) 0 = 0 := by
  rw [dw_distributedKernel R_d hσ le_rfl, distributedDerivIntegral_zero, mul_zero]

/-- Leibniz derivative formulas for `distributedKernel R_d σ` on $[0, \infty)$ and at $0$. -/
theorem hasDerivWithinAt_distributedKernel (R_d : ℝ) {σ : ℝ → ℝ} (hσ_cont : ContinuousOn σ (Ici 0))
    {y : ℝ} (hy : 0 ≤ y) :
    HasDerivWithinAt (distributedKernel R_d σ) (R_d * distributedDerivIntegral σ y) (Ici 0) y ∧
      derivWithin (distributedKernel R_d σ) (Ici 0) y = R_d * distributedDerivIntegral σ y ∧
      derivWithin (distributedKernel R_d σ) (Ici 0) 0 = 0 ∧
      (0 < y → HasDerivAt (distributedKernel R_d σ) (R_d * distributedDerivIntegral σ y) y) :=
  ⟨hdw_distributedKernel R_d hσ_cont hy, dw_distributedKernel R_d hσ_cont hy,
    dw_distributedKernel_zero R_d hσ_cont, hd_distributedKernel R_d hσ_cont⟩

private lemma hdw_distributedDerivIntegral {σ} (hσ : ContinuousOn σ (Ici 0)) {y} (hy : 0 ≤ y) :
    HasDerivWithinAt (distributedDerivIntegral σ) (σ y - distributedDerivIntegral σ y) (Ici 0) y :=
  (show sigmaExt σ y = σ y by rw [sigmaExt, max_eq_left hy]) ▸ eqOn_derivIntegralExt σ hy ▸
    ((hasDerivAt_derivIntegralExt hσ y).hasDerivWithinAt).congr
      (eqOn_derivIntegralExt σ).symm (eqOn_derivIntegralExt σ hy).symm

/-- Leibniz derivative of `distributedDerivIntegral σ` and second derivative of $F$. -/
theorem hasDerivWithinAt_distributedDerivIntegral {σ : ℝ → ℝ} (hσ_cont : ContinuousOn σ (Ici 0))
    {y : ℝ} (hy : 0 ≤ y) :
    HasDerivWithinAt (distributedDerivIntegral σ) (σ y - distributedDerivIntegral σ y) (Ici 0) y ∧
      ∀ R_d : ℝ, HasDerivWithinAt (derivWithin (distributedKernel R_d σ) (Ici 0))
        (R_d * (σ y - distributedDerivIntegral σ y)) (Ici 0) y :=
  ⟨hdw_distributedDerivIntegral hσ_cont hy, fun R_d ↦
    ((hdw_distributedDerivIntegral hσ_cont hy).const_mul R_d).congr
      (fun _ hu ↦ dw_distributedKernel R_d hσ_cont hu) (dw_distributedKernel R_d hσ_cont hy)⟩

/-- Twice continuous differentiability of `distributedKernel R_d σ` on $[0, \infty)$. -/
theorem contDiffOn_distributedKernel (R_d : ℝ) {σ : ℝ → ℝ} (hσ_cont : ContinuousOn σ (Ici 0)) :
    ContDiffOn ℝ 2 (distributedKernel R_d σ) (Ici 0) :=
  (contDiff_kernelExt R_d hσ_cont).contDiffOn.congr (eqOn_kernelExt R_d hσ_cont).symm

/-- Change of variables $\int_0^y \sigma(m) e^{m - y}\,dm = \int_0^y \sigma(y - m) e^{-m}\,dm$. -/
theorem distributedDerivIntegral_eq_subst (σ : ℝ → ℝ) (y : ℝ) :
    distributedDerivIntegral σ y = ∫ m in (0 : ℝ)..y, σ (y - m) * Real.exp (-m) := by
  have h := intervalIntegral.integral_comp_sub_left (fun m ↦ σ m * Real.exp (m - y)) y (a := 0)
    (b := y)
  rw [distributedDerivIntegral_apply]; rw [sub_self, sub_zero] at h; rw [← h]
  exact intervalIntegral.integral_congr fun m _ ↦ by congr 2; ring

/-! ### Bounds, asymptotics, and strict derivative bound -/
/-- The distributed final-size kernel vanishes at $0$: $F(0) = 0$. -/
theorem distributedKernel_zero (R_d : ℝ) (σ : ℝ → ℝ) : distributedKernel R_d σ 0 = 0 := by simp

/-- Continuity of `distributedKernel R_d σ` on $[0, \infty)$ for continuous $\sigma$. -/
theorem continuousOn_distributedKernel (R_d : ℝ) {σ : ℝ → ℝ} (hσ_cont : ContinuousOn σ (Ici 0)) :
    ContinuousOn (distributedKernel R_d σ) (Ici 0) :=
  (contDiffOn_distributedKernel R_d hσ_cont).continuousOn

private lemma distributedDerivIntegral_nonneg {σ} (hσ : ∀ m ≥ (0 : ℝ), 0 ≤ σ m) {y} (hy : 0 ≤ y) :
    0 ≤ distributedDerivIntegral σ y := by
  rw [distributedDerivIntegral_apply]; exact intervalIntegral.integral_nonneg (μ := volume) hy
    fun m hm ↦ mul_nonneg (hσ m hm.1) (Real.exp_pos _).le
private lemma eq_deriv_distributedKernel (R_d : ℝ) {σ} (hσ : ContinuousOn σ (Ici 0)) {y}
    (hy : 0 < y) :
    deriv (distributedKernel R_d σ) y = derivWithin (distributedKernel R_d σ) (Ici 0) y :=
  ((hd_distributedKernel R_d hσ hy).deriv).trans (dw_distributedKernel R_d hσ hy.le).symm

/-- Monotonicity of `distributedKernel R_d σ` on $[0, \infty)$ for $\mathcal{R}_\diamond \ge 0$. -/
theorem monotoneOn_distributedKernel {R_d : ℝ} {σ : ℝ → ℝ} (hR : 0 ≤ R_d)
    (hσ_cont : ContinuousOn σ (Ici 0)) (hσ_nonneg : ∀ m ≥ 0, 0 ≤ σ m) :
    MonotoneOn (distributedKernel R_d σ) (Ici 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (continuousOn_distributedKernel R_d hσ_cont)
    (by rw [interior_Ici]; exact fun y hy ↦ (hd_distributedKernel R_d hσ_cont
      hy).differentiableAt.differentiableWithinAt) ?_
  rw [interior_Ici]; intro y hy; rw [(hd_distributedKernel R_d hσ_cont hy).deriv]
  exact mul_nonneg hR (distributedDerivIntegral_nonneg hσ_nonneg hy.le)

private lemma norm_mul_skellam_posPart_le {σ : ℝ → ℝ} (hσ : ∀ m ≥ 0, 0 ≤ σ m) (y : ℝ) :
    ∀ᵐ m ∂volume.restrict (Ici (0 : ℝ)), ‖σ m * skellam (posPart (y - m))‖ ≤ σ m := by
  filter_upwards [ae_restrict_mem measurableSet_Ici] with m hm
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hσ m hm) (skellam_nonneg (posPart_nonneg _)))]
  exact mul_le_of_le_one_right (hσ m hm) (skellam_le_one _)
private lemma distributedResponse_integrableOn {σ} (hσ : ∀ m ≥ (0 : ℝ), 0 ≤ σ m)
    (hσ_int : IntegrableOn σ (Ici 0) volume) (y : ℝ) :
    IntegrableOn (fun m ↦ σ m * skellam (posPart (y - m))) (Ici 0) volume := by
  have hcont : Continuous (fun m ↦ skellam (posPart (y - m))) := continuous_skellam.comp
    (lipschitzWith_posPart.continuous.comp (continuous_const.sub continuous_id))
  exact hσ_int.mono' (hσ_int.aestronglyMeasurable.mul hcont.aestronglyMeasurable.restrict)
    (norm_mul_skellam_posPart_le hσ y)
private lemma bddAbove_image_distributedKernel {R_d : ℝ} {σ} (hR : 0 ≤ R_d)
    (hσ : ∀ m ≥ (0 : ℝ), 0 ≤ σ m) (hσ_int : IntegrableOn σ (Ici 0) volume) :
    BddAbove (distributedKernel R_d σ '' Ici 0) := by
  refine ⟨R_d * ∫ m in Ici (0 : ℝ), σ m, ?_⟩; rintro _ ⟨y, hy, rfl⟩
  rw [← mul_distributedResponse_eq_distributedKernel R_d σ hy, distributedResponse_apply]
  exact mul_le_mul_of_nonneg_left (setIntegral_mono_on
    (distributedResponse_integrableOn hσ hσ_int y) hσ_int measurableSet_Ici fun m hm ↦
      mul_le_of_le_one_right (hσ m hm) (skellam_le_one _)) hR

/-- Upper bounds $F(y) \le \mathcal{R}_\diamond f(y) \le \mathcal{R}_\diamond$ on $[0, \infty)$. -/
theorem distributedKernel_le {R_d : ℝ} {σ : ℝ → ℝ} (hR : 0 ≤ R_d) (hσ_nonneg : ∀ m ≥ 0, 0 ≤ σ m)
    (hσ_int : IntegrableOn σ (Ici 0) volume) (hσ_norm : (∫ m in Ici (0 : ℝ), σ m) = 1) {y : ℝ}
    (hy : 0 ≤ y) : distributedKernel R_d σ y ≤ R_d * skellam y ∧ R_d * skellam y ≤ R_d := by
  refine ⟨?_, mul_le_of_le_one_right hR (skellam_le_one y)⟩
  rw [← mul_distributedResponse_eq_distributedKernel R_d σ hy, distributedResponse_apply]
  refine mul_le_mul_of_nonneg_left ?_ hR
  have hle := setIntegral_mono_on (distributedResponse_integrableOn hσ_nonneg hσ_int y)
    (hσ_int.mul_const (skellam y)) measurableSet_Ici fun m hm ↦ mul_le_mul_of_nonneg_left
      (skellam_mono (by rw [posPart_apply]; exact max_le (sub_le_self y hm) hy)) (hσ_nonneg m hm)
  rwa [integral_mul_const, hσ_norm, one_mul] at hle

/-- Continuity, monotonicity, $[0, 1]$ bounds, and limit $1$ of `distributedResponse σ`. -/
theorem tendsto_distributedResponse_atTop {σ : ℝ → ℝ} (hσ_nonneg : ∀ m ≥ 0, 0 ≤ σ m)
    (hσ_int : IntegrableOn σ (Ici 0) volume) (hσ_norm : (∫ m in Ici (0 : ℝ), σ m) = 1) :
    Continuous (distributedResponse σ) ∧ Monotone (distributedResponse σ) ∧
      (∀ y, 0 ≤ distributedResponse σ y ∧ distributedResponse σ y ≤ 1) ∧
      Tendsto (distributedResponse σ) atTop (𝓝 1) := by
  refine ⟨?_, fun y₁ y₂ h12 ↦ ?_, fun y ↦ ⟨?_, ?_⟩, ?_⟩
  · rw [distributedResponse_def]; exact continuous_of_dominated
      (fun y ↦ (distributedResponse_integrableOn hσ_nonneg hσ_int y).aestronglyMeasurable)
      (norm_mul_skellam_posPart_le hσ_nonneg) hσ_int
      (ae_of_all _ fun m ↦ continuous_const.mul (lipschitzWith_skellam_posPart m).continuous)
  · rw [distributedResponse_apply, distributedResponse_apply]
    exact setIntegral_mono_on (distributedResponse_integrableOn hσ_nonneg hσ_int y₁)
      (distributedResponse_integrableOn hσ_nonneg hσ_int y₂) measurableSet_Ici fun m hm ↦
      mul_le_mul_of_nonneg_left (skellam_mono (posPart_mono (sub_le_sub_right h12 m)))
        (hσ_nonneg m hm)
  · rw [distributedResponse_apply]; exact setIntegral_nonneg measurableSet_Ici fun m hm ↦
      mul_nonneg (hσ_nonneg m hm) (skellam_nonneg (posPart_nonneg _))
  · rw [distributedResponse_apply, ← hσ_norm]
    exact setIntegral_mono_on (distributedResponse_integrableOn hσ_nonneg hσ_int y) hσ_int
      measurableSet_Ici fun m hm ↦ mul_le_of_le_one_right (hσ_nonneg m hm) (skellam_le_one _)
  · rw [distributedResponse_def, ← hσ_norm]
    refine tendsto_integral_filter_of_dominated_convergence σ (Eventually.of_forall fun y ↦
      (distributedResponse_integrableOn hσ_nonneg hσ_int y).aestronglyMeasurable)
      (Eventually.of_forall (norm_mul_skellam_posPart_le hσ_nonneg)) hσ_int (ae_of_all _ fun m ↦ ?_)
    have hsub : Tendsto (fun y ↦ posPart (y - m)) atTop atTop :=
      (tendsto_atTop_add_const_right atTop (-m) tendsto_id).congr' (by
        filter_upwards [Ici_mem_atTop m] with y hy
        dsimp only [id]; rw [posPart_of_nonneg (sub_nonneg.mpr hy), sub_eq_add_neg])
    simpa using (tendsto_skellam_atTop.comp hsub).const_mul (σ m)

/-- Asymptotic limit `distributedKernel R_d σ y → R_d` and `kernelLimit` identity. -/
theorem tendsto_distributedKernel_atTop {R_d : ℝ} {σ : ℝ → ℝ} (hR : 0 ≤ R_d)
    (hσ_cont : ContinuousOn σ (Ici 0)) (hσ_nonneg : ∀ m ≥ 0, 0 ≤ σ m)
    (hσ_int : IntegrableOn σ (Ici 0) volume) (hσ_norm : (∫ m in Ici (0 : ℝ), σ m) = 1) :
    Tendsto (distributedKernel R_d σ) atTop (𝓝 R_d) ∧
      kernelLimit (distributedKernel R_d σ) = R_d := by
  have hlim := ((tendsto_distributedResponse_atTop hσ_nonneg hσ_int hσ_norm).2.2.2).const_mul R_d
  rw [mul_one] at hlim
  have ht := hlim.congr' (by filter_upwards [Ici_mem_atTop (0 : ℝ)] with y hy
                             exact mul_distributedResponse_eq_distributedKernel R_d σ hy)
  exact ⟨ht, tendsto_nhds_unique (tendsto_kernelLimit
    (monotoneOn_distributedKernel hR hσ_cont hσ_nonneg)
    (bddAbove_image_distributedKernel hR hσ_nonneg hσ_int)) ht⟩

/-- Dominated-convergence limits at $+\infty$ for `distributedDerivIntegral` and $F'$. -/
theorem tendsto_distributedDerivIntegral_atTop (R_d : ℝ) {σ : ℝ → ℝ}
    (hσ_cont : ContinuousOn σ (Ici 0)) (hσ_nonneg : ∀ m ≥ 0, 0 ≤ σ m)
    (hσ_int : IntegrableOn σ (Ici 0) volume) :
    Tendsto (distributedDerivIntegral σ) atTop (𝓝 0) ∧
      Tendsto (derivWithin (distributedKernel R_d σ) (Ici 0)) atTop (𝓝 0) := by
  set Φ : ℝ → ℝ → ℝ := fun y m ↦ (Iic y).indicator (fun m ↦ σ m * Real.exp (m - y)) m
  have hmeas : ∀ y : ℝ, AEStronglyMeasurable (Φ y) (volume.restrict (Ici 0)) := fun y ↦
    (hσ_int.aestronglyMeasurable.mul ((Real.continuous_exp.comp
      (continuous_id.sub continuous_const)).aestronglyMeasurable.restrict)).indicator
      measurableSet_Iic
  have hlim : Tendsto (fun y ↦ ∫ m in Ici (0 : ℝ), Φ y m) atTop
      (𝓝 (∫ _ in Ici (0 : ℝ), (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence σ (Eventually.of_forall hmeas)
      (Eventually.of_forall fun y ↦ ?_) hσ_int (ae_of_all _ fun m ↦ ?_)
    · filter_upwards [ae_restrict_mem measurableSet_Ici] with m hm; dsimp only [Φ]
      by_cases hmy : m ∈ Iic y
      · rw [Set.indicator_of_mem hmy, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (hσ_nonneg m hm) (Real.exp_pos _).le)]
        exact mul_le_of_le_one_right (hσ_nonneg m hm)
          (Real.exp_le_one_iff.mpr (sub_nonpos.mpr hmy))
      · rw [Set.indicator_of_notMem hmy, norm_zero]; exact hσ_nonneg m hm
    · have h0 := (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul (σ m * Real.exp m)
      rw [mul_zero] at h0; refine h0.congr' ?_
      filter_upwards [Ici_mem_atTop m] with y (hy : m ≤ y); dsimp only [Φ, Function.comp_def]
      rw [Set.indicator_of_mem (show m ∈ Iic y from hy), mul_assoc, ← Real.exp_add, sub_eq_add_neg]
  rw [integral_zero] at hlim
  have hg0 : Tendsto (distributedDerivIntegral σ) atTop (𝓝 0) := hlim.congr' (by
    filter_upwards [Ici_mem_atTop (0 : ℝ)] with y hy
    have hinter : Ici (0 : ℝ) ∩ Iic y = Icc 0 y := rfl; dsimp only [Φ]
    rw [setIntegral_indicator measurableSet_Iic, hinter, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hy, ← distributedDerivIntegral_apply])
  have hF' := hg0.const_mul R_d; rw [mul_zero] at hF'
  exact ⟨hg0, hF'.congr' (by filter_upwards [Ici_mem_atTop (0 : ℝ)] with y hy
                             exact (dw_distributedKernel R_d hσ_cont hy).symm)⟩

/-- Strict positivity `0 < distributedDerivIntegral σ y` for sufficiently large $y > 0$. -/
theorem exists_pos_distributedDerivIntegral {σ : ℝ → ℝ} (hσ_cont : ContinuousOn σ (Ici 0))
    (hσ_nonneg : ∀ m ≥ 0, 0 ≤ σ m) (hσ_int : IntegrableOn σ (Ici 0) volume)
    (hσ_norm : (∫ m in Ici (0 : ℝ), σ m) = 1) :
    ∃ y₀ > 0, ∀ y ≥ y₀, 0 < distributedDerivIntegral σ y := by
  have hlim := (tendsto_distributedResponse_atTop hσ_nonneg hσ_int hσ_norm).2.2.2
  obtain ⟨y₀, hy₀_pos, hy₀_resp⟩ :=
    ((eventually_gt_atTop (0 : ℝ)).and (hlim.eventually (Ioi_mem_nhds zero_lt_one))).exists
  refine ⟨y₀, hy₀_pos, fun y hy ↦ ?_⟩; have hg := continuous_sigmaExt_mul_exp hσ_cont
  have hpos : 0 < ∫ m in (0 : ℝ)..y₀, σ m * skellam (y₀ - m) := by
    rwa [← distributedResponse_eq_intervalIntegral σ hy₀_pos.le]
  have hc1 : ContinuousOn (fun m ↦ σ m * skellam (y₀ - m)) (uIcc 0 y₀) :=
    uIcc_of_le hy₀_pos.le ▸ (hσ_cont.mono Icc_subset_Ici_self).mul
      (continuous_skellam.comp (continuous_const.sub continuous_id)).continuousOn
  have h1 : (∫ m in (0 : ℝ)..y₀, σ m * skellam (y₀ - m)) ≤
      ∫ m in (0 : ℝ)..y₀, sigmaExt σ m * Real.exp m :=
    intervalIntegral.integral_mono_on hy₀_pos.le hc1.intervalIntegrable
      (hg.intervalIntegrable 0 y₀) fun m hm ↦ by
        rw [sigmaExt, max_eq_left hm.1]; exact mul_le_mul_of_nonneg_left
          ((skellam_le_one _).trans (Real.one_le_exp hm.1)) (hσ_nonneg m hm.1)
  have h2 : (∫ m in (0 : ℝ)..y₀, sigmaExt σ m * Real.exp m) ≤
      ∫ m in (0 : ℝ)..y, sigmaExt σ m * Real.exp m := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable 0 y₀)
      (hg.intervalIntegrable y₀ y)]
    refine le_add_of_nonneg_right (intervalIntegral.integral_nonneg (μ := volume) hy fun m hm ↦ ?_)
    rw [sigmaExt, max_eq_left (hy₀_pos.le.trans hm.1)]
    exact mul_nonneg (hσ_nonneg m (hy₀_pos.le.trans hm.1)) (Real.exp_pos m).le
  rw [← eqOn_derivIntegralExt σ (hy₀_pos.le.trans hy), derivIntegralExt]
  exact mul_pos (Real.exp_pos (-y)) (hpos.trans_le (h1.trans h2))

/-- On $[0, \infty)$, $F'$ is neither monotone nor antitone and $F$ is neither convex nor concave.
-/
theorem not_convexOn_or_concaveOn_distributedKernel {R_d : ℝ} {σ : ℝ → ℝ} (hR : 0 < R_d)
    (hσ_cont : ContinuousOn σ (Ici 0)) (hσ_nonneg : ∀ m ≥ 0, 0 ≤ σ m)
    (hσ_int : IntegrableOn σ (Ici 0) volume) (hσ_norm : (∫ m in Ici (0 : ℝ), σ m) = 1) :
    ¬ MonotoneOn (derivWithin (distributedKernel R_d σ) (Ici 0)) (Ici 0) ∧
      ¬ AntitoneOn (derivWithin (distributedKernel R_d σ) (Ici 0)) (Ici 0) ∧
      ¬ ConvexOn ℝ (Ici 0) (distributedKernel R_d σ) ∧
      ¬ ConcaveOn ℝ (Ici 0) (distributedKernel R_d σ) := by
  set F := distributedKernel R_d σ
  obtain ⟨y₀, hy₀_pos, hy₀⟩ :=
    exists_pos_distributedDerivIntegral hσ_cont hσ_nonneg hσ_int hσ_norm
  have hF'y₀ : 0 < derivWithin F (Ici 0) y₀ :=
    (dw_distributedKernel R_d hσ_cont hy₀_pos.le).symm ▸ mul_pos hR (hy₀ y₀ le_rfl)
  have hnm : ¬ MonotoneOn (derivWithin F (Ici 0)) (Ici 0) := fun hm ↦ hF'y₀.not_ge (ge_of_tendsto
    (tendsto_distributedDerivIntegral_atTop R_d hσ_cont hσ_nonneg hσ_int).2
    (eventually_ge_atTop y₀ |>.mono fun y hy ↦ hm hy₀_pos.le (hy₀_pos.le.trans hy) hy))
  have hna : ¬ AntitoneOn (derivWithin F (Ici 0)) (Ici 0) := fun ha ↦ hF'y₀.not_ge
    ((ha (le_rfl : (0 : ℝ) ∈ Ici 0) hy₀_pos.le hy₀_pos.le).trans_eq
      (dw_distributedKernel_zero R_d hσ_cont))
  have hd : DifferentiableOn ℝ F (Ici 0) :=
    fun y hy ↦ (hdw_distributedKernel R_d hσ_cont hy).differentiableWithinAt
  exact ⟨hnm, hna,
    fun hc ↦ hnm (monotoneOn_derivWithin_Ici_of_convexOn Subset.rfl (uniqueDiffOn_Ici 0) hd hc),
    fun hc ↦ hna (hc.antitoneOn_derivWithin hd)⟩

/-- Strict upper bound `distributedDerivIntegral σ y < 1` on $[0, \infty)$. -/
theorem distributedDerivIntegral_lt_one {σ : ℝ → ℝ} (hσ_cont : ContinuousOn σ (Ici 0))
    (hσ_nonneg : ∀ m ≥ 0, 0 ≤ σ m) (hσ_int : IntegrableOn σ (Ici 0) volume)
    (hσ_norm : (∫ m in Ici (0 : ℝ), σ m) = 1) {y : ℝ} (hy : 0 ≤ y) :
    distributedDerivIntegral σ y < 1 := by
  have hsum : distributedResponse σ y + distributedDerivIntegral σ y = ∫ m in (0 : ℝ)..y, σ m := by
    have hk := (eqOn_kernelExt 1 hσ_cont hy).trans
      (mul_distributedResponse_eq_distributedKernel 1 σ hy).symm
    have hc : (∫ m in (0 : ℝ)..y, sigmaExt σ m) = ∫ m in (0 : ℝ)..y, σ m :=
      intervalIntegral.integral_congr fun m hm ↦ by
        rw [uIcc_of_le hy] at hm; rw [sigmaExt, max_eq_left hm.1]
    dsimp only [kernelExt] at hk
    rw [eqOn_derivIntegralExt σ hy, one_mul, one_mul, hc] at hk; linarith
  have hint_le : (∫ m in (0 : ℝ)..y, σ m) ≤ 1 := by
    rw [intervalIntegral.integral_of_le hy, ← hσ_norm]
    exact setIntegral_mono_set hσ_int
      ((ae_restrict_iff' measurableSet_Ici).mpr (ae_of_all _ hσ_nonneg))
      (Eventually.of_forall fun _ hx ↦ hx.1.le)
  rcases ((tendsto_distributedResponse_atTop hσ_nonneg hσ_int hσ_norm).2.2.1 y).1.eq_or_lt
      with hresp0 | hresp_pos
  · refine lt_of_le_of_ne (by linarith) fun heq1 ↦ ?_
    have hc : 1 < (2 : ℝ) * ∫ m in (0 : ℝ)..y, σ m := by linarith
    have hest := distributed_finalSize_estim_below hσ_nonneg hσ_int hy hc
    have hKy0 : distributedKernel 2 σ y = 0 := by
      rw [← mul_distributedResponse_eq_distributedKernel 2 σ hy, ← hresp0, mul_zero]
    have hiter : ∀ n, finalSizeIter (distributedKernel 2 σ) n y = y := fun n ↦ by
      induction n with
      | zero => exact finalSizeIter_zero _ y
      | succ _ ih => rw [finalSizeIter_succ, ih, hKy0, zero_add]
    have hzy : finalSizeCurve (distributedKernel 2 σ) y = y := by
      rw [finalSizeCurve_apply]; simp_rw [hiter, ciSup_const]
    linarith [skellamRoot_pos hc]
  · linarith

/-- Strict bound $F'(y) < \mathcal{R}_\diamond$ on $[0, \infty)$ for $\mathcal{R}_\diamond > 0$. -/
theorem deriv_distributedKernel_lt {R_d : ℝ} {σ : ℝ → ℝ} (hR : 0 < R_d)
    (hσ_cont : ContinuousOn σ (Ici 0)) (hσ_nonneg : ∀ m ≥ 0, 0 ≤ σ m)
    (hσ_int : IntegrableOn σ (Ici 0) volume) (hσ_norm : (∫ m in Ici (0 : ℝ), σ m) = 1) {y : ℝ}
    (hy : 0 ≤ y) : derivWithin (distributedKernel R_d σ) (Ici 0) y < R_d := by
  rw [dw_distributedKernel R_d hσ_cont hy]
  exact (mul_lt_mul_of_pos_left
    (distributedDerivIntegral_lt_one hσ_cont hσ_nonneg hσ_int hσ_norm hy) hR).trans_eq (mul_one R_d)

/-! ### Convexity and concavity of $F$ and $z$, and quadratic behavior near zero -/
/-- If $\sigma(m) = 0$ on $[m_2, \infty)$, then $F'$ decreases and $F$ is concave there. -/
theorem concaveOn_distributedKernel_of_support_bdd {R_d m₂ : ℝ} {σ : ℝ → ℝ} (hR : 0 ≤ R_d)
    (hσ_cont : ContinuousOn σ (Ici 0)) (hσ_nonneg : ∀ m ≥ 0, 0 ≤ σ m) (hm₂ : 0 ≤ m₂)
    (hσ_zero : ∀ m ≥ m₂, σ m = 0) :
    AntitoneOn (derivWithin (distributedKernel R_d σ) (Ici 0)) (Ici m₂) ∧
      ConcaveOn ℝ (Ici m₂) (distributedKernel R_d σ) := by
  set F := distributedKernel R_d σ; set C := ∫ m in (0 : ℝ)..m₂, sigmaExt σ m * Real.exp m
  have hC_nn : 0 ≤ C := intervalIntegral.integral_nonneg (μ := volume) hm₂ fun m hm ↦ by
    rw [sigmaExt, max_eq_left hm.1]; exact mul_nonneg (hσ_nonneg m hm.1) (Real.exp_pos m).le
  have hg := continuous_sigmaExt_mul_exp hσ_cont
  have hF'_eq : ∀ y ∈ Ici m₂, derivWithin F (Ici 0) y = R_d * (Real.exp (-y) * C) :=
    fun y (hy : m₂ ≤ y) ↦ by
      have hy0 := hm₂.trans hy
      rw [dw_distributedKernel R_d hσ_cont hy0, ← eqOn_derivIntegralExt σ hy0, derivIntegralExt,
        ← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable 0 m₂)
          (hg.intervalIntegrable m₂ y)]
      have htail : (∫ m in m₂..y, sigmaExt σ m * Real.exp m) = 0 :=
        (intervalIntegral.integral_congr fun m hm ↦ by
          rw [uIcc_of_le hy] at hm
          rw [sigmaExt, max_eq_left (hm₂.trans hm.1), hσ_zero m hm.1, zero_mul]).trans
          intervalIntegral.integral_zero
      rw [htail, add_zero]
  have hanti : AntitoneOn (derivWithin F (Ici 0)) (Ici m₂) := fun y₁ hy₁ y₂ hy₂ h12 ↦ by
    rw [hF'_eq y₁ hy₁, hF'_eq y₂ hy₂]; exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg h12)) hC_nn) hR
  refine ⟨hanti, AntitoneOn.concaveOn_of_deriv (convex_Ici m₂)
    ((continuousOn_distributedKernel R_d hσ_cont).mono (Ici_subset_Ici.mpr hm₂))
    (by rw [interior_Ici]; exact fun y hy ↦ (hd_distributedKernel R_d hσ_cont
      (hm₂.trans_lt hy)).differentiableAt.differentiableWithinAt) ?_⟩
  rw [interior_Ici]; intro y₁ hy₁ y₂ hy₂ h12
  rw [eq_deriv_distributedKernel R_d hσ_cont (hm₂.trans_lt hy₁),
    eq_deriv_distributedKernel R_d hσ_cont (hm₂.trans_lt hy₂)]; exact hanti hy₁.le hy₂.le h12

/-- If $\sigma$ increases on $[0, m_1]$, then $F'$ increases and $F$ is convex on $[0, m_1]$. -/
theorem convexOn_distributedKernel_of_monotoneOn {R_d m₁ : ℝ} {σ : ℝ → ℝ} (hR : 0 ≤ R_d)
    (hσ_cont : ContinuousOn σ (Ici 0)) (hσ_nonneg : ∀ m ≥ 0, 0 ≤ σ m)
    (hσ_mono : MonotoneOn σ (Icc 0 m₁)) :
    MonotoneOn (derivWithin (distributedKernel R_d σ) (Ici 0)) (Icc 0 m₁) ∧
      ConvexOn ℝ (Icc 0 m₁) (distributedKernel R_d σ) := by
  set F := distributedKernel R_d σ
  have hint : ∀ (y a b : ℝ), a ≤ b → b ≤ y →
      IntervalIntegrable (fun m ↦ σ (y - m) * Real.exp (-m)) volume a b := fun y a b hab hby ↦
    (uIcc_of_le hab ▸ (hσ_cont.comp (continuousOn_const.sub continuousOn_id)
      fun m (hm : m ∈ Icc a b) ↦ sub_nonneg.mpr (hm.2.trans hby)).mul
      (Real.continuous_exp.comp continuous_neg).continuousOn).intervalIntegrable
  have hmono : MonotoneOn (derivWithin F (Ici 0)) (Icc 0 m₁) := fun y₁ hy₁ y₂ hy₂ h12 ↦ by
    rw [dw_distributedKernel R_d hσ_cont hy₁.1, dw_distributedKernel R_d hσ_cont hy₂.1,
      distributedDerivIntegral_eq_subst σ y₁, distributedDerivIntegral_eq_subst σ y₂]
    refine mul_le_mul_of_nonneg_left ?_ hR
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint y₂ 0 y₁ hy₁.1 h12)
      (hint y₂ y₁ y₂ h12 le_rfl)]
    linarith [intervalIntegral.integral_mono_on hy₁.1 (hint y₁ 0 y₁ hy₁.1 le_rfl)
        (hint y₂ 0 y₁ hy₁.1 h12) fun m hm ↦ mul_le_mul_of_nonneg_right
          (hσ_mono ⟨sub_nonneg.mpr hm.2, (sub_le_self y₁ hm.1).trans hy₁.2⟩
            ⟨sub_nonneg.mpr (hm.2.trans h12), (sub_le_self y₂ hm.1).trans hy₂.2⟩
            (sub_le_sub_right h12 m)) (Real.exp_pos (-m)).le,
      intervalIntegral.integral_nonneg (μ := volume) h12 fun m hm ↦
        mul_nonneg (hσ_nonneg _ (sub_nonneg.mpr hm.2)) (Real.exp_pos (-m)).le]
  refine ⟨hmono, MonotoneOn.convexOn_of_deriv (convex_Icc 0 m₁)
    ((continuousOn_distributedKernel R_d hσ_cont).mono Icc_subset_Ici_self)
    (by rw [interior_Icc]; exact fun y hy ↦ (hd_distributedKernel R_d hσ_cont
      hy.1).differentiableAt.differentiableWithinAt) ?_⟩
  rw [interior_Icc]; intro y₁ hy₁ y₂ hy₂ h12
  rw [eq_deriv_distributedKernel R_d hσ_cont hy₁.1, eq_deriv_distributedKernel R_d hσ_cont hy₂.1]
  exact hmono ⟨hy₁.1.le, hy₁.2.le⟩ ⟨hy₂.1.le, hy₂.2.le⟩ h12

/-- Quadratic behavior $(z(x) - x) / x^2 \to \mathcal{R}_\diamond \sigma(0) / 2$ of $z$ at $0^+$. -/
theorem behav_zero_distributed {R_d : ℝ} {σ : ℝ → ℝ} (hR : 0 ≤ R_d)
    (hσ_cont : ContinuousOn σ (Ici 0)) (hσ_nonneg : ∀ m ≥ 0, 0 ≤ σ m)
    (hσ_int : IntegrableOn σ (Ici 0) volume) :
    let z := finalSizeCurve (distributedKernel R_d σ)
    HasDerivWithinAt z 1 (Ici 0) 0 ∧
      HasDerivWithinAt (derivWithin z (Ici 0)) (R_d * σ 0) (Ici 0) 0 ∧
      derivWithin z (Ici 0) 0 = 1 ∧ derivWithin (derivWithin z (Ici 0)) (Ici 0) 0 = R_d * σ 0 ∧
      Tendsto (fun x ↦ (z x - x) / x ^ 2) (𝓝[>] 0) (𝓝 (R_d * σ 0 / 2)) := by
  intro z; have hF''0 : HasDerivWithinAt (derivWithin (distributedKernel R_d σ) (Ici 0))
      (R_d * σ 0) (Ici 0) 0 := by
    simpa [distributedDerivIntegral_zero] using
      (hasDerivWithinAt_distributedDerivIntegral hσ_cont le_rfl).2 R_d
  obtain ⟨hz'0, hz''0, hlim⟩ := behav_zero_of_deriv_zero
    (continuousOn_distributedKernel R_d hσ_cont)
    (monotoneOn_distributedKernel hR hσ_cont hσ_nonneg)
    (bddAbove_image_distributedKernel hR hσ_nonneg hσ_int) (distributedKernel_zero R_d σ)
    zero_lt_one (((contDiffOn_distributedKernel R_d hσ_cont).of_le one_le_two).mono
      Ico_subset_Ici_self) (dw_distributedKernel_zero R_d hσ_cont) hF''0
  exact ⟨hz'0, hz''0, hz'0.derivWithin (uniqueDiffOn_Ici 0 0 le_rfl),
    hz''0.derivWithin (uniqueDiffOn_Ici 0 0 le_rfl), hlim⟩

/-- Upper bound $z(x) \le x + \mathcal{R}_\diamond$ on $[0, \infty)$. -/
theorem finalSizeCurve_distributedKernel_le {R_d : ℝ} {σ : ℝ → ℝ} (hR : 0 ≤ R_d)
    (hσ_cont : ContinuousOn σ (Ici 0)) (hσ_nonneg : ∀ m ≥ 0, 0 ≤ σ m)
    (hσ_int : IntegrableOn σ (Ici 0) volume) (hσ_norm : (∫ m in Ici (0 : ℝ), σ m) = 1) {x : ℝ}
    (hx : 0 ≤ x) : finalSizeCurve (distributedKernel R_d σ) x ≤ x + R_d := by
  have hsub := (finalSizeCurve_sub_le_kernelLimit
    (monotoneOn_distributedKernel hR hσ_cont hσ_nonneg)
    (bddAbove_image_distributedKernel hR hσ_nonneg hσ_int) (distributedKernel_zero R_d σ) hx).2
  rw [(tendsto_distributedKernel_atTop hR hσ_cont hσ_nonneg hσ_int hσ_norm).2] at hsub; linarith

/-- Convexity and concavity inheritance for $z$ on $[0, m_1]$ and $[m_2, \infty)$. -/
theorem fin_size_convex_cave {R_d : ℝ} {σ : ℝ → ℝ} (hR : 0 ≤ R_d)
    (hσ_cont : ContinuousOn σ (Ici 0)) (hσ_nonneg : ∀ m ≥ 0, 0 ≤ σ m)
    (hσ_int : IntegrableOn σ (Ici 0) volume) (hσ_norm : (∫ m in Ici (0 : ℝ), σ m) = 1) :
    let z := finalSizeCurve (distributedKernel R_d σ)
    (∀ m₁ : ℝ, MonotoneOn σ (Icc 0 (z m₁)) → ConvexOn ℝ (Icc 0 m₁) z) ∧
      (∀ m₁ ≥ 0, MonotoneOn σ (Icc 0 (m₁ + R_d)) → ConvexOn ℝ (Icc 0 m₁) z) ∧
      (∀ m₂ ≥ 0, (∀ m ≥ m₂, σ m = 0) → ConcaveOn ℝ (Ici m₂) z) := by
  intro z; have hF_mono := monotoneOn_distributedKernel hR hσ_cont hσ_nonneg
  have hF_bdd := bddAbove_image_distributedKernel hR hσ_nonneg hσ_int
  have hF0 := distributedKernel_zero R_d σ
  have hconv1 : ∀ m₁ : ℝ, MonotoneOn σ (Icc 0 (z m₁)) → ConvexOn ℝ (Icc 0 m₁) z :=
    fun m₁ hmono ↦ (convexOn_finalSizeCurve_Icc hF_mono hF_bdd hF0 le_rfl
      (convexOn_distributedKernel_of_monotoneOn hR hσ_cont hσ_nonneg hmono).2).1
  exact ⟨hconv1, fun m₁ hm₁ hmono ↦ hconv1 m₁ (hmono.mono <| Icc_subset_Icc_right <|
    finalSizeCurve_distributedKernel_le hR hσ_cont hσ_nonneg hσ_int hσ_norm hm₁),
    fun m₂ hm₂ hzero ↦ (concaveOn_finalSizeCurve_Ici hF_mono hF_bdd hF0 hm₂
      (concaveOn_distributedKernel_of_support_bdd hR hσ_cont hσ_nonneg hm₂ hzero).2).1⟩

/-! ### Smooth subthreshold regime, jump existence, convexity-induced jumps, and threshold -/
private lemma contDiffOn_two_finalSizeCurve_distributed {R_d σ} (hσ : ContinuousOn σ (Ici 0))
    (hF_mono : MonotoneOn (distributedKernel R_d σ) (Ici 0))
    (hF_bdd : BddAbove (distributedKernel R_d σ '' Ici 0)) {s : Set ℝ} (hs_sub : s ⊆ Ici 0)
    (hs_ud : UniqueDiffOn ℝ s) (h_lt : ∀ x ∈ s, R_d * distributedDerivIntegral σ
      (finalSizeCurve (distributedKernel R_d σ) x) < 1)
    (hz_hdw : ∀ x ∈ s, HasDerivWithinAt (finalSizeCurve (distributedKernel R_d σ))
      ((1 - R_d * distributedDerivIntegral σ
        (finalSizeCurve (distributedKernel R_d σ) x))⁻¹) (Ici 0) x) :
    ContDiffOn ℝ 2 (finalSizeCurve (distributedKernel R_d σ)) s := by
  set z := finalSizeCurve (distributedKernel R_d σ)
  have hz_diff : DifferentiableOn ℝ z s :=
    fun x hx ↦ ((hz_hdw x hx).mono hs_sub).differentiableWithinAt
  have hz'_eq : ∀ x ∈ s, derivWithin z s x = (1 - R_d * distributedDerivIntegral σ (z x))⁻¹ :=
    fun x hx ↦ ((hz_hdw x hx).mono hs_sub).derivWithin (hs_ud x hx)
  have hz_maps : MapsTo z s (Ici 0) := fun x hx ↦
    finalSizeCurve_nonneg hF_mono hF_bdd (distributedKernel_zero R_d σ) (hs_sub hx)
  have hg_c1 := (contDiff_derivIntegralExt hσ).contDiffOn.congr (eqOn_derivIntegralExt σ).symm
  have hz_c1 : ContDiffOn ℝ 1 z s := (contDiffOn_one_iff_derivWithin hs_ud).mpr ⟨hz_diff,
    ((continuousOn_const.sub ((continuousOn_const.mul hg_c1.continuousOn).comp
      hz_diff.continuousOn hz_maps)).inv₀ fun x hx ↦ sub_ne_zero.mpr (h_lt x hx).ne').congr hz'_eq⟩
  exact (contDiffOn_succ_iff_derivWithin (n := 1) hs_ud).mpr ⟨hz_diff, by simp,
    ((contDiffOn_const.sub ((contDiffOn_const.mul hg_c1).comp hz_c1 hz_maps)).inv
      fun x hx ↦ sub_ne_zero.mpr (h_lt x hx).ne').congr hz'_eq⟩

/-- Subthreshold regime: unique root, $C^2$ smoothness of $z$, derivative formula, and limits. -/
theorem distributed_finalSize_derivative {R_d : ℝ} {σ : ℝ → ℝ} (hR : 0 ≤ R_d)
    (hσ_cont : ContinuousOn σ (Ici 0)) (hσ_nonneg : ∀ m ≥ 0, 0 ≤ σ m)
    (hσ_int : IntegrableOn σ (Ici 0) volume)
    (hsub : ∀ y ≥ 0, R_d * distributedDerivIntegral σ y < 1) :
    let F := distributedKernel R_d σ; let z := finalSizeCurve F
    (∀ x ≥ 0, ∃! y : ℝ, 0 ≤ y ∧ y = F y + x) ∧ ContDiffOn ℝ 2 z (Ici 0) ∧
      (∀ x ≥ 0, HasDerivWithinAt z ((1 - R_d * distributedDerivIntegral σ (z x))⁻¹) (Ici 0) x) ∧
      derivWithin z (Ici 0) 0 = 1 ∧ Tendsto (derivWithin z (Ici 0)) atTop (𝓝 1) ∧
      derivWithin (derivWithin z (Ici 0)) (Ici 0) 0 = R_d * σ 0 := by
  intro F z; have hF_cont := continuousOn_distributedKernel R_d hσ_cont
  have hF_mono := monotoneOn_distributedKernel hR hσ_cont hσ_nonneg
  have hF_bdd := bddAbove_image_distributedKernel hR hσ_nonneg hσ_int
  have hF0 := distributedKernel_zero R_d σ
  obtain ⟨hE_sm, _, _, _, hz_dp, _⟩ := sol_nojumps_app hF_cont hF_mono hF_bdd hF0
    (fun y hy ↦ (hdw_distributedKernel R_d hσ_cont hy).differentiableWithinAt)
    (fun y hy ↦ (dw_distributedKernel R_d hσ_cont hy).trans_lt (hsub y hy))
  have hz_uniq : ∀ x ≥ 0, ∃! y : ℝ, 0 ≤ y ∧ y = F y + x := fun x hx ↦
    ⟨z x, ⟨finalSizeCurve_nonneg hF_mono hF_bdd hF0 hx,
      finalSizeCurve_eq hF_cont hF_mono hF_bdd hF0 hx⟩, fun y ⟨hy0, hyeq⟩ ↦
      hE_sm.injOn hy0 (finalSizeCurve_nonneg hF_mono hF_bdd hF0 hx) (by
        rw [excessMap_apply, excessMap_finalSizeCurve hF_cont hF_mono hF_bdd hF0 hx]; linarith)⟩
  have hz_hdw : ∀ x ≥ 0,
      HasDerivWithinAt z ((1 - R_d * distributedDerivIntegral σ (z x))⁻¹) (Ici 0) x := fun x hx ↦ by
    have hzx0 := finalSizeCurve_nonneg hF_mono hF_bdd hF0 hx
    have hEd : HasDerivWithinAt (excessMap F)
        (1 - R_d * distributedDerivIntegral σ (z x)) (Ici 0) (z x) := by
      rw [excessMap_def]; exact (hasDerivWithinAt_id (z x) (Ici 0)).sub
        (hdw_distributedKernel R_d hσ_cont hzx0)
    have h1 := (hz_dp x hx).1; rwa [hEd.derivWithin (uniqueDiffOn_Ici 0 (z x) hzx0)] at h1
  have hz_c2 := contDiffOn_two_finalSizeCurve_distributed hσ_cont hF_mono hF_bdd Subset.rfl
    (uniqueDiffOn_Ici 0)
    (fun x hx ↦ hsub (z x) (finalSizeCurve_nonneg hF_mono hF_bdd hF0 hx)) hz_hdw
  have hb0 := behav_zero_distributed hR hσ_cont hσ_nonneg hσ_int
  have hz'_top : Tendsto (derivWithin z (Ici 0)) atTop (𝓝 1) := by
    have hg_top := (tendsto_distributedDerivIntegral_atTop R_d hσ_cont hσ_nonneg hσ_int).1.comp
      (tendsto_finalSizeCurve_atTop hF_mono hF_bdd hF0)
    have hinv_top : Tendsto (fun x ↦ (1 - R_d * distributedDerivIntegral σ (z x))⁻¹) atTop
        (𝓝 ((1 - R_d * 0)⁻¹)) := (tendsto_const_nhds.sub (hg_top.const_mul R_d)).inv₀ (by norm_num)
    rw [mul_zero, sub_zero, inv_one] at hinv_top
    exact hinv_top.congr' (by filter_upwards [Ici_mem_atTop (0 : ℝ)] with x hx
                              exact ((hz_hdw x hx).derivWithin (uniqueDiffOn_Ici 0 x hx)).symm)
  exact ⟨hz_uniq, hz_c2, hz_hdw, hb0.2.2.1, hz'_top, hb0.2.2.2.1⟩

/-- Subthreshold uniqueness of $J(\infty) = \lim_{t \to \infty} J(t)$ in the final-size equation. -/
theorem tendsto_distributedCumForce_unique_finalSize {ξ σ J₀ : ℝ → ℝ} {J₀_inf : ℝ}
    (hσ_cont : ContinuousOn σ (Ici 0)) (hσ_nonneg : ∀ m ≥ 0, 0 ≤ σ m)
    (hσ_int : IntegrableOn σ (Ici 0) volume) (hσ_norm : (∫ m in Ici (0 : ℝ), σ m) = 1)
    (hξ_nonneg : ∀ a ≥ 0, 0 ≤ ξ a) (hξ_int : IntegrableOn ξ (Ici 0) volume)
    (hJ₀_cont : ContinuousOn J₀ (Ici 0)) (hJ₀_mono : MonotoneOn J₀ (Ici 0))
    (hJ₀_nonneg : ∀ t ≥ 0, 0 ≤ J₀ t) (hJ₀_lim : Tendsto J₀ atTop (𝓝 J₀_inf))
    (hsub : ∀ y ≥ 0, (∫ a in Ici (0 : ℝ), ξ a) * distributedDerivIntegral σ y < 1) :
    let R_d := ∫ a in Ici (0 : ℝ), ξ a; let J_inf := finalSizeCurve (distributedKernel R_d σ) J₀_inf
    Tendsto (distributedCumForce ξ σ J₀) atTop (𝓝 J_inf) ∧
      ∀ y ≥ 0, y = distributedKernel R_d σ y + J₀_inf ↔ y = J_inf := by
  intro R_d J_inf
  have hfs := tendsto_distributedCumForce_atTop hσ_nonneg hσ_int hσ_norm hξ_nonneg hξ_int hJ₀_cont
    hJ₀_mono hJ₀_nonneg hJ₀_lim
  obtain ⟨w, ⟨_, hw_eq⟩, hw_uni⟩ := (distributed_finalSize_derivative
    (setIntegral_nonneg measurableSet_Ici hξ_nonneg) hσ_cont hσ_nonneg hσ_int hsub).1 J₀_inf
    (ge_of_tendsto hJ₀_lim (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ hJ₀_nonneg t ht))
  have hwJ : w = J_inf := (hw_uni J_inf ⟨hfs.2.2.2.1.1, hfs.2.2.1⟩).symm; subst hwJ
  exact ⟨hfs.1, fun y hy ↦ ⟨fun hyeq ↦ hw_uni y ⟨hy, hyeq⟩, fun hyJ ↦ hyJ ▸ hw_eq⟩⟩

private lemma pos_of_one_lt_mul_distributedDerivIntegral {R_d z₂ : ℝ} {σ : ℝ → ℝ}
    (hσ : ∀ m ≥ 0, 0 ≤ σ m) (hz₂ : 0 ≤ z₂) (hgt : 1 < R_d * distributedDerivIntegral σ z₂) :
    0 < R_d ∧ 0 < z₂ :=
  ⟨by by_contra! hle
      linarith [mul_nonpos_of_nonpos_of_nonneg hle (distributedDerivIntegral_nonneg hσ hz₂)],
    lt_of_le_of_ne hz₂ fun h0 ↦ by
      rw [← h0, distributedDerivIntegral_zero, mul_zero] at hgt; linarith⟩

/-- Existence of a jump discontinuity of $z$ when $F'(z_2) > 1$ for some $z_2 \ge 0$. -/
theorem distributed_jump_exists {R_d : ℝ} {σ : ℝ → ℝ} (hσ_cont : ContinuousOn σ (Ici 0))
    (hσ_nonneg : ∀ m ≥ 0, 0 ≤ σ m) (hσ_int : IntegrableOn σ (Ici 0) volume)
    (hex : ∃ z₂ ≥ 0, 1 < R_d * distributedDerivIntegral σ z₂) :
    (∃ x₁ ∈ Ici (0 : ℝ), ¬ ContinuousWithinAt (finalSizeCurve (distributedKernel R_d σ))
        (Ici 0) x₁) ∧ ¬ ContinuousOn (finalSizeCurve (distributedKernel R_d σ)) (Ici 0) := by
  obtain ⟨z₂, hz₂, hgt⟩ := hex
  obtain ⟨hR_pos, hz₂_pos⟩ := pos_of_one_lt_mul_distributedDerivIntegral hσ_nonneg hz₂ hgt
  have hd := hd_distributedKernel R_d hσ_cont hz₂_pos
  obtain ⟨x₁, hx₁_mem, hdiscont⟩ := sol_jumps (continuousOn_distributedKernel R_d hσ_cont)
    (monotoneOn_distributedKernel hR_pos.le hσ_cont hσ_nonneg)
    (bddAbove_image_distributedKernel hR_pos.le hσ_nonneg hσ_int)
    (distributedKernel_zero R_d σ) hz₂_pos hd.differentiableAt (hd.deriv.symm ▸ hgt)
  exact ⟨⟨x₁, hx₁_mem.1, hdiscont⟩, fun hc ↦ hdiscont (hc x₁ hx₁_mem.1)⟩

private lemma distributedDerivIntegral_injOn_pos {z₂ σ} (hσ_cont : ContinuousOn σ (Ici 0))
    (hσ_nonneg : ∀ m ≥ 0, 0 ≤ σ m) (hσ_mono : MonotoneOn σ (Icc 0 z₂)) {u v : ℝ}
    (hu : u ∈ Ioo 0 z₂) (hv : v ∈ Ioo 0 z₂) (hgu_pos : 0 < distributedDerivIntegral σ u)
    (huv_eq : distributedDerivIntegral σ u = distributedDerivIntegral σ v) : u = v := by
  suffices hno : ∀ a b : ℝ, a ∈ Ioo 0 z₂ → b ∈ Ioo 0 z₂ → a < b →
      0 < distributedDerivIntegral σ a →
      distributedDerivIntegral σ a ≠ distributedDerivIntegral σ b by
    rcases lt_trichotomy u v with hlt | rfl | hgt
    · exact absurd huv_eq (hno u v hu hv hlt hgu_pos)
    · rfl
    · exact absurd huv_eq.symm (hno v u hv hu hgt (huv_eq ▸ hgu_pos))
  intro a b ha hb hab hga_pos heq; set g := distributedDerivIntegral σ
  have hσa_pos : 0 < σ a := by
    by_contra! hle; refine hga_pos.ne' (by
      dsimp only [g]; rw [distributedDerivIntegral_apply]
      refine (intervalIntegral.integral_congr fun m hm ↦ ?_).trans intervalIntegral.integral_zero
      rw [uIcc_of_le ha.1.le] at hm
      rw [le_antisymm ((hσ_mono ⟨hm.1, hm.2.trans ha.2.le⟩ ⟨ha.1.le, ha.2.le⟩ hm.2).trans hle)
        (hσ_nonneg m hm.1), zero_mul])
  have hg_cont := continuous_sigmaExt_mul_exp hσ_cont
  have hga_lt : g a < σ a := by
    have hle : (∫ m in (0 : ℝ)..a, sigmaExt σ m * Real.exp m) ≤
        ∫ m in (0 : ℝ)..a, σ a * Real.exp m :=
      intervalIntegral.integral_mono_on ha.1.le (hg_cont.intervalIntegrable 0 a)
        ((continuous_const.mul Real.continuous_exp).intervalIntegrable 0 a) fun m hm ↦ by
          rw [sigmaExt, max_eq_left hm.1]; exact mul_le_mul_of_nonneg_right
            (hσ_mono ⟨hm.1, hm.2.trans ha.2.le⟩ ⟨ha.1.le, ha.2.le⟩ hm.2) (Real.exp_pos m).le
    rw [intervalIntegral.integral_const_mul, integral_exp, Real.exp_zero] at hle
    have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos (-a)).le
    have h1 : Real.exp (-a) * Real.exp a = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hexp : Real.exp (-a) * (σ a * (Real.exp a - 1)) = σ a * (1 - Real.exp (-a)) := by
      linear_combination σ a * h1
    dsimp only [g]; rw [← eqOn_derivIntegralExt σ ha.1.le, derivIntegralExt]
    exact (hmul.trans_eq hexp).trans_lt (by
      simpa using mul_lt_mul_of_pos_left (sub_lt_self 1 (Real.exp_pos (-a))) hσa_pos)
  have hg_mono : MonotoneOn g (Icc 0 z₂) := fun y₁ hy₁ y₂ hy₂ h12 ↦ by
    have hle := (convexOn_distributedKernel_of_monotoneOn zero_le_one hσ_cont hσ_nonneg hσ_mono).1
      hy₁ hy₂ h12
    rwa [dw_distributedKernel 1 hσ_cont hy₁.1, dw_distributedKernel 1 hσ_cont hy₂.1, one_mul,
      one_mul] at hle
  have hg_const : ∀ w ∈ Icc a b, g w = g a := fun w hw ↦
    le_antisymm ((hg_mono ⟨ha.1.le.trans hw.1, hw.2.trans hb.2.le⟩ ⟨hb.1.le, hb.2.le⟩ hw.2).trans
      heq.symm.le) (hg_mono ⟨ha.1.le, ha.2.le⟩ ⟨ha.1.le.trans hw.1, hw.2.trans hb.2.le⟩ hw.1)
  have hhdw1 := (hdw_distributedDerivIntegral hσ_cont ha.1.le).mono
    fun w (hw : w ∈ Icc a b) ↦ ha.1.le.trans hw.1
  have hhdw0 := (hasDerivWithinAt_const a (Icc a b) (g a)).congr hg_const rfl
  have hud := uniqueDiffOn_Icc hab a ⟨le_rfl, hab.le⟩
  linarith [(hhdw1.derivWithin hud).symm.trans (hhdw0.derivWithin hud)]

/-- Convexity-created jump: unique $z_1$ and $x_1$, $C^2$ convexity on $[0, x_1)$, and jump. -/
theorem density_creates_jump {R_d z₂ : ℝ} {σ : ℝ → ℝ} (hσ_cont : ContinuousOn σ (Ici 0))
    (hσ_nonneg : ∀ m ≥ 0, 0 ≤ σ m) (hσ_int : IntegrableOn σ (Ici 0) volume) (hz₂ : 0 ≤ z₂)
    (hσ_mono : MonotoneOn σ (Icc 0 z₂)) (hgt : 1 < R_d * distributedDerivIntegral σ z₂) :
    let F := distributedKernel R_d σ; let z := finalSizeCurve F
    (∃! z₁ : ℝ, z₁ ∈ Ioo 0 z₂ ∧ R_d * distributedDerivIntegral σ z₁ = 1) ∧
      ∀ z₁ ∈ Ioo 0 z₂, R_d * distributedDerivIntegral σ z₁ = 1 →
        let x₁ := excessMap F z₁
        x₁ ∈ Ioo 0 z₁ ∧ (∀ x ∈ Icc 0 z₁, z x = z₁ ↔ x = x₁) ∧
          ContDiffOn ℝ 2 z (Ico 0 x₁) ∧ ConvexOn ℝ (Icc 0 x₁) z ∧ ContinuousOn z (Icc 0 x₁) ∧
          z x₁ = z₁ ∧ derivWithin z (Ici 0) 0 = 1 ∧
          derivWithin (derivWithin z (Ici 0)) (Ici 0) 0 = R_d * σ 0 ∧
          Tendsto (deriv z) (𝓝[<] x₁) atTop ∧ (∀ x > x₁, z₂ < z x) := by
  intro F z; obtain ⟨hR_pos, hz₂_pos⟩ := pos_of_one_lt_mul_distributedDerivIntegral hσ_nonneg hz₂
    hgt
  have hF_cont := continuousOn_distributedKernel R_d hσ_cont
  have hF_mono := monotoneOn_distributedKernel hR_pos.le hσ_cont hσ_nonneg
  have hF_bdd := bddAbove_image_distributedKernel hR_pos.le hσ_nonneg hσ_int
  have hF0 := distributedKernel_zero R_d σ
  obtain ⟨z₁₀, hz₁₀_mem, hg_z₁₀, hg_lt₀, hx₁_pos₀, _, _, hz_conv₀, hz_cont₀, hz'_blowup₀,
      hz_lt₀, hz_x₁₀, hz_gt_z₂₀, _, hz_hdw₀⟩ := sol_jumps_convex_app1 hF_cont hF_mono hF_bdd hF0
    (fun y hy ↦ (hdw_distributedKernel R_d hσ_cont hy).differentiableWithinAt) hz₂_pos
    (convexOn_distributedKernel_of_monotoneOn hR_pos.le hσ_cont hσ_nonneg hσ_mono).2
    ((dw_distributedKernel_zero R_d hσ_cont).trans_lt zero_lt_one)
    (dw_distributedKernel R_d hσ_cont hz₂ ▸ hgt)
  have hz₁₀_eq1 : R_d * distributedDerivIntegral σ z₁₀ = 1 :=
    dw_distributedKernel R_d hσ_cont hz₁₀_mem.1.le ▸ hg_z₁₀
  have hz₁_uniq : ∀ z₁' : ℝ, z₁' ∈ Ioo 0 z₂ ∧ R_d * distributedDerivIntegral σ z₁' = 1 →
      z₁' = z₁₀ := fun z₁' ⟨hz₁'_mem, hz₁'_eq⟩ ↦
    distributedDerivIntegral_injOn_pos hσ_cont hσ_nonneg hσ_mono hz₁'_mem hz₁₀_mem
      (lt_of_le_of_ne (distributedDerivIntegral_nonneg hσ_nonneg hz₁'_mem.1.le) fun h0 ↦ by
        rw [← h0, mul_zero] at hz₁'_eq; linarith)
      (mul_left_cancel₀ hR_pos.ne' (hz₁'_eq.trans hz₁₀_eq1.symm))
  refine ⟨⟨z₁₀, ⟨hz₁₀_mem, hz₁₀_eq1⟩, hz₁_uniq⟩, fun z₁ hz₁_mem hz₁_eq ↦ ?_⟩
  have h_eq : z₁ = z₁₀ := hz₁_uniq z₁ ⟨hz₁_mem, hz₁_eq⟩; subst z₁; intro x₁
  have hFz₁₀_pos : 0 < F z₁₀ := lt_of_le_of_ne (F_nonneg_of_nonneg hF_mono hF0 hz₁₀_mem.1.le)
    fun h0 ↦ by
      have hconst : ∀ y ∈ Icc 0 z₁₀, F y = 0 := fun y hy ↦ le_antisymm
        ((hF_mono hy.1 hz₁₀_mem.1.le hy.2).trans h0.symm.le) (F_nonneg_of_nonneg hF_mono hF0 hy.1)
      have hhdw1 : HasDerivWithinAt F 1 (Icc 0 z₁₀) z₁₀ := hg_z₁₀ ▸
        (hdw_distributedKernel R_d hσ_cont hz₁₀_mem.1.le |>.congr_deriv
          (dw_distributedKernel R_d hσ_cont hz₁₀_mem.1.le).symm).mono Icc_subset_Ici_self
      have hhdw0 := (hasDerivWithinAt_const z₁₀ (Icc 0 z₁₀) (0 : ℝ)).congr hconst
        (hconst z₁₀ ⟨hz₁₀_mem.1.le, le_rfl⟩)
      have hud := uniqueDiffOn_Icc hz₁₀_mem.1 z₁₀ ⟨hz₁₀_mem.1.le, le_rfl⟩
      linarith [(hhdw1.derivWithin hud).symm.trans (hhdw0.derivWithin hud)]
  have hx₁_lt : x₁ < z₁₀ := by dsimp only [x₁]; rw [excessMap_apply]; linarith
  have hx₁_uniq : ∀ x ∈ Icc 0 z₁₀, z x = z₁₀ ↔ x = x₁ := fun x hx ↦
    ⟨fun hzx ↦ (strictMonoOn_finalSizeCurve hF_cont hF_mono hF_bdd hF0).injOn hx.1 hx₁_pos₀.le
      (hzx.trans hz_x₁₀.symm), fun hxx₁ ↦ hxx₁ ▸ hz_x₁₀⟩
  have hz_c2 := contDiffOn_two_finalSizeCurve_distributed hσ_cont hF_mono hF_bdd
    Ico_subset_Ici_self (uniqueDiffOn_Ico 0 x₁)
    (fun x hx ↦ dw_distributedKernel R_d hσ_cont (finalSizeCurve_nonneg hF_mono hF_bdd hF0 hx.1) ▸
      hg_lt₀ (z x) ⟨finalSizeCurve_nonneg hF_mono hF_bdd hF0 hx.1, hz_lt₀ x hx⟩)
    (fun x hx ↦ by
      simpa [dw_distributedKernel R_d hσ_cont (finalSizeCurve_nonneg hF_mono hF_bdd hF0 hx.1)]
        using hz_hdw₀ x hx)
  have hb0 := behav_zero_distributed hR_pos.le hσ_cont hσ_nonneg hσ_int
  exact ⟨⟨hx₁_pos₀, hx₁_lt⟩, hx₁_uniq, hz_c2, hz_conv₀, hz_cont₀, hz_x₁₀, hb0.2.2.1,
    hb0.2.2.2.1, hz'_blowup₀, hz_gt_z₂₀⟩

/-- Threshold properties of $\mathcal{T} < \mathcal{R}_\diamond$: attained maximum, smoothness for
$\mathcal{T} < 1$, and jump discontinuity for $\mathcal{T} > 1$. -/
theorem distributedJumpThreshold_props {R_d : ℝ} {σ : ℝ → ℝ} (hR : 0 < R_d)
    (hσ_cont : ContinuousOn σ (Ici 0)) (hσ_nonneg : ∀ m ≥ 0, 0 ≤ σ m)
    (hσ_int : IntegrableOn σ (Ici 0) volume) (hσ_norm : (∫ m in Ici (0 : ℝ), σ m) = 1) :
    let F := distributedKernel R_d σ; let z := finalSizeCurve F
    distributedJumpThreshold R_d σ = jumpThreshold F ∧
      (∃ y_max ≥ 0, IsGreatest (distributedDerivIntegral σ '' Ici 0)
          (distributedDerivIntegral σ y_max) ∧
        distributedJumpThreshold R_d σ = R_d * distributedDerivIntegral σ y_max) ∧
      distributedJumpThreshold R_d σ < R_d ∧
      (distributedJumpThreshold R_d σ < 1 → ContDiffOn ℝ 2 z (Ici 0) ∧ ContinuousOn z (Ici 0)) ∧
      (1 < distributedJumpThreshold R_d σ → ¬ ContinuousOn z (Ici 0)) := by
  intro F z; set g := distributedDerivIntegral σ
  have hg_cont : ContinuousOn g (Ici 0) :=
    fun y hy ↦ (hdw_distributedDerivIntegral hσ_cont hy).continuousWithinAt
  obtain ⟨y₀, hy₀_pos, hy₀_gt⟩ :=
    exists_pos_distributedDerivIntegral hσ_cont hσ_nonneg hσ_int hσ_norm
  obtain ⟨M, hM_lt⟩ := Filter.eventually_atTop.mp ((tendsto_distributedDerivIntegral_atTop R_d
    hσ_cont hσ_nonneg hσ_int).1.eventually (Iio_mem_nhds (hy₀_gt y₀ le_rfl)))
  obtain ⟨y_max, hy_max_mem, hy_max_on⟩ := isCompact_Icc.exists_isMaxOn
    ⟨0, le_rfl, hy₀_pos.le.trans (le_max_left y₀ M)⟩ (hg_cont.mono Icc_subset_Ici_self)
  have hgreat_g : IsGreatest (g '' Ici 0) (g y_max) := ⟨⟨y_max, hy_max_mem.1, rfl⟩, by
    rintro _ ⟨y, hy, rfl⟩; by_cases hyK : y ≤ max y₀ M
    · exact hy_max_on ⟨hy, hyK⟩
    · push Not at hyK; exact (hM_lt y ((le_max_right y₀ M).trans hyK.le)).le.trans
        (hy_max_on ⟨hy₀_pos.le, le_max_left y₀ M⟩)⟩
  have hT_eq : distributedJumpThreshold R_d σ = R_d * g y_max := by
    rw [distributedJumpThreshold_def, hgreat_g.csSup_eq]
  have hgreat_F' : IsGreatest (derivWithin F (Ici 0) '' Ici 0) (R_d * g y_max) :=
    ⟨⟨y_max, hy_max_mem.1, dw_distributedKernel R_d hσ_cont hy_max_mem.1⟩, by
      rintro _ ⟨y, hy, rfl⟩; rw [dw_distributedKernel R_d hσ_cont hy]
      exact mul_le_mul_of_nonneg_left (hgreat_g.2 ⟨y, hy, rfl⟩) hR.le⟩
  refine ⟨by rw [hT_eq, jumpThreshold_def, hgreat_F'.csSup_eq], ⟨y_max, hy_max_mem.1, hgreat_g,
    hT_eq⟩, hT_eq ▸ (mul_lt_mul_of_pos_left (distributedDerivIntegral_lt_one hσ_cont hσ_nonneg
      hσ_int hσ_norm hy_max_mem.1) hR).trans_eq (mul_one R_d), fun hlt1 ↦ ?_, fun hgt1 ↦
      (distributed_jump_exists hσ_cont hσ_nonneg hσ_int ⟨y_max, hy_max_mem.1, hT_eq ▸ hgt1⟩).2⟩
  have hc2 := (distributed_finalSize_derivative hR.le hσ_cont hσ_nonneg hσ_int fun y hy ↦
    (mul_le_mul_of_nonneg_left (hgreat_g.2 ⟨y, hy, rfl⟩) hR.le).trans_lt (hT_eq ▸ hlt1)).2.1
  exact ⟨hc2, hc2.continuousOn⟩
end Papers.arxiv_2409_17278
