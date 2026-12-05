module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Curtis McDonald, Andrew R. Barron, "Rapid
   Bayesian Computation and Estimation for Neural Networks via Log-Concave Coupling",
   arXiv:2411.17667, https://arxiv.org/abs/2411.17667, DOI: https://doi.org/10.4171/MSL/59.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_17667.ReverseConditional
public import PaperLib.Probability.LogSobolev.BakryEmery
public import PaperLib.Probability.LogSobolev.BoundedLogConcave
public import PaperLib.Probability.LogSobolev.HolleyStroock

/-!
# Reverse Conditional Log-Sobolev Inequalities and Unconstrained Marginal Density

Formalizes Bobkov's bounded-support log-Sobolev inequality for `p(w | ξ)` and the
Holley–Stroock perturbation LSI for `p*(w | ξ)` in Appendix Section 7.4 (`\label{LSI_app}`) of
`arXiv:2411.17667` (`McDonald_Barron_Log_Concave_arxiv_august_2026.tex`, lines 1359--1393), along
with basic positivity and continuity properties of `p(ξ)` and `p*(ξ)`.

## Main declarations

- `Papers.«arxiv-2411.17667».logSobolevInequality_unconstrainedReverseMeasure` and
  `Papers.«arxiv-2411.17667».logSobolevInequality_constrainedReverseMeasure`.
- `Papers.«arxiv-2411.17667».unconstrainedMarginalDensity_pos`,
  `Papers.«arxiv-2411.17667».continuous_unconstrainedMarginalDensity`,
  `Papers.«arxiv-2411.17667».isProbabilityDensity_unconstrainedMarginalDensity`.
- `Papers.«arxiv-2411.17667».constrainedMarginalDensity_pos`,
  `Papers.«arxiv-2411.17667».constrainedMarginalDensity_eq_zero_of_notMem`.

## Source correspondence

- Appendix Section 7.4 (`\label{LSI_app}`, eq. 1388).

## Formalization notes

None for Appendix Section 7.4.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ContDiff ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2411_17667

/-! ### 4. Appendix Section 7.4 Log-Sobolev Analysis (`\label{LSI_app}`, lines 1359--1399) -/

theorem unconstrainedReverseMeasure_eq_withDensity {N K d : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ) (c : Fin K → ℝ)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) (β : ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (ξ : EuclideanSpace ℝ (Fin N × Fin K)) :
    unconstrainedReverseMeasure x y c ψ β ρ ξ =
      volume.withDensity (fun w ↦ ENNReal.ofReal (unconstrainedReverseDensity x y c ψ β ρ ξ w))
        := by
  have := isProbabilityMeasure_posteriorMeasure x y c hψ β
  let g : EuclideanSpace ℝ (Fin K × Fin d) → ℝ :=
    fun w ↦ -(ρ / 2) * ‖ξ - dataLinearMap x w‖ ^ 2
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  have hg_int : Integrable (fun w ↦ Real.exp (g w)) (posteriorMeasure x y c ψ β) := by
    obtain ⟨M, hM⟩ := (isCompact_productL1Ball K d).exists_bound_of_continuousOn
      (Real.continuous_exp.comp hg_cont).continuousOn
    refine Integrable.of_mem_Icc (-M) M
      (Real.continuous_exp.comp hg_cont).measurable.aemeasurable ?_
    filter_upwards [ae_mem_productL1Ball_posteriorMeasure x y c ψ β] with w hw
    exact abs_le.mp (by simpa [Real.norm_eq_abs] using hM w hw)
  let Zξ : ℝ := ∫ w, Real.exp (g w) ∂posteriorMeasure x y c ψ β
  have hZξ_pos : 0 < Zξ := integral_exp_pos hg_int
  have hZξ_eq : unconstrainedMarginalDensity x y c ψ β ρ ξ =
      (ρ / (2 * π)) ^ (((N * K : ℕ) : ℝ) / 2) * Zξ := by
    dsimp only [Zξ]
    rw [unconstrainedMarginalDensity_def]
    simp_rw [unconstrainedJointDensity_def, posteriorDensity_def]
    rw [posteriorMeasure_def, integral_tilted]
    simp_rw [smul_eq_mul, ← posteriorNormConst_eq_integral_prior]
    rw [continuousPriorMeasure_def, Convex.integral_uniformBodyMeasure_eq, smul_eq_mul,
      ← integral_const_mul, ← integral_indicator (measurableSet_productL1Ball K d),
      ← integral_const_mul]
    congr 1; ext w
    by_cases hw : w ∈ productL1Ball K d
    · rw [Set.indicator_of_mem hw, posteriorUnnormDensity_of_mem x y c ψ β hw,
        forwardGaussianDensity_eq_rpow_exp x hρ w ξ]
      dsimp only [g]; ring
    · rw [Set.indicator_of_notMem hw, posteriorUnnormDensity_of_notMem x y c ψ β hw,
        zero_div, zero_mul, mul_zero]
  rw [unconstrainedReverseMeasure_def, Measure.tilted, posteriorMeasure_eq_withDensity x y c hψ β]
  have hm1 : Measurable (fun w ↦ ENNReal.ofReal (posteriorDensity x y c ψ β w)) :=
    (measurable_posteriorDensity x y c hψ.measurable β).ennreal_ofReal
  have hm2 : Measurable (fun w ↦ ENNReal.ofReal (Real.exp (g w) / Zξ)) :=
    ((Real.continuous_exp.comp hg_cont).measurable.div_const _).ennreal_ofReal
  have hden_eq : (∫ x_2, Real.exp (-(ρ / 2) * ‖ξ - dataLinearMap x x_2‖ ^ 2)
      ∂volume.withDensity (fun w ↦ ENNReal.ofReal (posteriorDensity x y c ψ β w))) = Zξ := by
    rw [← posteriorMeasure_eq_withDensity x y c hψ β]
  have hrw : (fun x_1 ↦ ENNReal.ofReal (Real.exp (-(ρ / 2) * ‖ξ - dataLinearMap x x_1‖ ^ 2) /
      ∫ x_2, Real.exp (-(ρ / 2) * ‖ξ - dataLinearMap x x_2‖ ^ 2)
        ∂volume.withDensity (fun w ↦ ENNReal.ofReal (posteriorDensity x y c ψ β w)))) =
      fun w ↦ ENNReal.ofReal (Real.exp (g w) / Zξ) := by
    ext w; rw [hden_eq]
  rw [hrw, ← withDensity_mul volume hm1 hm2]
  congr 1; ext w
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (posteriorDensity_nonneg x y c ψ β w)]
  congr 1
  rw [unconstrainedReverseDensity_def, unconstrainedJointDensity_def,
    forwardGaussianDensity_eq_rpow_exp x hρ w ξ, hZξ_eq]
  have hpow_ne : (ρ / (2 * π)) ^ (((N * K : ℕ) : ℝ) / 2) ≠ 0 := by positivity
  dsimp only [g]
  field_simp [hpow_ne, hZξ_pos.ne']

/-- **Appendix Section 7.4 (Bobkov LSI for `p(w | ξ)`, line 1378)**:
For `ρ ≥ ρ_0`, `unconstrainedReverseMeasure` satisfies `LogSobolevInequality (5 * K ^ 2)`
(matching `10 * K ^ 2` in the un-halved LSI convention). -/
theorem logSobolevInequality_unconstrainedReverseMeasure {N K d : ℕ}
    {x : Fin N → EuclideanSpace ℝ (Fin d)} {y : Fin N → ℝ} {c : Fin K → ℝ}
    {ψ : ℝ → ℝ} {a₀ a₂ β V ρ : ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hβ : 0 < β) (hV : 0 ≤ V) (hρ : 0 < ρ)
    (hx : ∀ (i : Fin N) (j : Fin d), |x i j| ≤ 1)
    (hc : ∀ k : Fin K, |c k| ≤ V / (K : ℝ))
    (hψ₀ : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |ψ t| ≤ a₀)
    (hψ₂ : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |iteratedDeriv 2 ψ t| ≤ a₂)
    (hρ_ge : rhoBase a₂ β (residualBound y a₀ V) V K ≤ ρ)
    (ξ : EuclideanSpace ℝ (Fin N × Fin K)) :
    (unconstrainedReverseMeasure x y c ψ β ρ ξ).LogSobolevInequality (5 * (K : ℝ) ^ 2) := by
  have hlc := isLogConcaveDensity_unconstrainedReverseDensity
    (y := y) (c := c) hψ hβ hV hρ hx hc hψ₀ hψ₂ hρ_ge ξ
  have hmeas := Measure.isLogConcaveMeasure_of_isLogConcaveDensity hlc
  rw [unconstrainedReverseMeasure_eq_withDensity x y c hψ.continuous β hρ ξ]
  refine Measure.LogSobolevInequality.bobkov_boundedLogConcave_closedBall_zero
    hmeas (Nat.cast_nonneg K) ?_
  rw [withDensity_apply _ (Metric.isClosed_closedBall (x := (0 : EuclideanSpace ℝ (Fin K × Fin d)))
    (ε := (K : ℝ))).measurableSet.compl]
  have hzero : ∀ w ∈ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin K × Fin d)) (K : ℝ))ᶜ,
      ENNReal.ofReal (unconstrainedReverseDensity x y c ψ β ρ ξ w) = 0 := fun w hw ↦ by
    have hw_not : w ∉ productL1Ball K d :=
      fun hm ↦ hw (productL1Ball_subset_closedBall K d hm)
    simp [unconstrainedReverseDensity_def, unconstrainedJointDensity_def,
      posteriorDensity_of_notMem x y c ψ β hw_not]
  rw [setLIntegral_congr_fun
    (Metric.isClosed_closedBall (x := (0 : EuclideanSpace ℝ (Fin K × Fin d)))
      (ε := (K : ℝ))).measurableSet.compl hzero]
  simp

/-- **Appendix Section 7.4 (Holley–Stroock LSI for `p*(w | ξ)`, eq. 1388)**:
For `ρ ≥ ρ_0` and `0 < δ < 1`, `constrainedReverseMeasure` satisfies
`LogSobolevInequality (5 * K ^ 2 / (1 - δ))` (matching `10 * K ^ 2 / (1 - δ)` un-halved). -/
theorem logSobolevInequality_constrainedReverseMeasure {N K d : ℕ}
    (hN : 1 ≤ N) (hK : 1 ≤ K) (h₁ : 1 ≤ d)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} {y : Fin N → ℝ} {c : Fin K → ℝ}
    {ψ : ℝ → ℝ} {a₀ a₂ β V ρ δ : ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hβ : 0 < β) (hV : 0 ≤ V) (hρ : 0 < ρ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hx : ∀ (i : Fin N) (j : Fin d), |x i j| ≤ 1)
    (hc : ∀ k : Fin K, |c k| ≤ V / (K : ℝ))
    (hψ₀ : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |ψ t| ≤ a₀)
    (hψ₂ : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |iteratedDeriv 2 ψ t| ≤ a₂)
    (hρ_ge : rhoBase a₂ β (residualBound y a₀ V) V K ≤ ρ)
    (ξ : EuclideanSpace ℝ (Fin N × Fin K)) :
    (constrainedReverseMeasure x y c ψ β ρ δ ξ).LogSobolevInequality
      (5 * (K : ℝ) ^ 2 / (1 - δ)) := by
  have hbase := logSobolevInequality_unconstrainedReverseMeasure
    (y := y) (c := c) hψ hβ hV hρ hx hc hψ₀ hψ₂ hρ_ge ξ
  have hZ_cont : Continuous (logCouplingNormConst x ρ δ) :=
    (contDiff_logCouplingNormConst hN hK h₁ x hρ hδ0 hδ1.le).continuous
  have hlc := isLogConcaveDensity_unconstrainedReverseDensity
    (y := y) (c := c) hψ hβ hV hρ hx hc hψ₀ hψ₂ hρ_ge ξ
  have hunc_prob : IsProbabilityMeasure (unconstrainedReverseMeasure x y c ψ β ρ ξ) := by
    rw [unconstrainedReverseMeasure_eq_withDensity x y c hψ.continuous β hρ ξ]
    exact (Measure.isLogConcaveMeasure_of_isLogConcaveDensity hlc).isProbabilityMeasure
  have htilted_eq : constrainedReverseMeasure x y c ψ β ρ δ ξ =
      (unconstrainedReverseMeasure x y c ψ β ρ ξ).tilted
        (fun w ↦ -logCouplingNormConst x ρ δ w) := by
    rw [constrainedReverseMeasure_def, unconstrainedReverseMeasure_def, tilted_tilted]
    · congr 1
    · have := isProbabilityMeasure_posteriorMeasure x y c hψ.continuous β
      obtain ⟨M, hM⟩ := (isCompact_productL1Ball K d).exists_bound_of_continuousOn
        (Real.continuous_exp.comp (by fun_prop : Continuous fun w ↦
          -(ρ / 2) * ‖ξ - dataLinearMap x w‖ ^ 2)).continuousOn
      refine Integrable.of_mem_Icc (-M) M
        (Real.continuous_exp.comp (by fun_prop : Continuous fun w ↦
          -(ρ / 2) * ‖ξ - dataLinearMap x w‖ ^ 2)).measurable.aemeasurable ?_
      filter_upwards [ae_mem_productL1Ball_posteriorMeasure x y c ψ β] with w hw
      exact abs_le.mp (by simpa [Real.norm_eq_abs] using hM w hw)
  rw [htilted_eq]
  have hosc : ∀ᵐ w ∂(unconstrainedReverseMeasure x y c ψ β ρ ξ),
      -logCouplingNormConst x ρ δ w ∈ Set.Icc (0 : ℝ) (-Real.log (1 - δ)) := by
    have hm_unc : Measurable (unconstrainedReverseDensity x y c ψ β ρ ξ) := by
      rw [show unconstrainedReverseDensity x y c ψ β ρ ξ = fun w ↦
          (posteriorDensity x y c ψ β w * forwardGaussianDensity x ρ w ξ) /
            unconstrainedMarginalDensity x y c ψ β ρ ξ from funext fun _ ↦ rfl]
      exact ((measurable_posteriorDensity x y c hψ.continuous.measurable β).mul
        (continuous_forwardGaussianDensity_left x hρ ξ).measurable).div_const _
    rw [unconstrainedReverseMeasure_eq_withDensity x y c hψ.continuous β hρ ξ,
      ae_withDensity_iff hm_unc.ennreal_ofReal]
    refine ae_of_all _ fun w hw ↦ ?_
    have hw_ball : w ∈ productL1Ball K d := by
      by_contra hnot
      have : unconstrainedReverseDensity x y c ψ β ρ ξ w = 0 := by
        simp [unconstrainedReverseDensity_def, unconstrainedJointDensity_def,
          posteriorDensity_of_notMem x y c ψ β hnot]
      exact hw (by simp [this])
    obtain ⟨h1, h2⟩ := log_one_sub_le_logCouplingNormConst hN hK h₁ hx hρ hδ0 hδ1 hw_ball
    exact ⟨by linarith, by linarith⟩
  have hlsi := hbase.tilted (by positivity) hZ_cont.neg.aestronglyMeasurable hosc
  have hexp_eq : Real.exp (-Real.log (1 - δ) - 0) * (5 * (K : ℝ) ^ 2) =
      5 * (K : ℝ) ^ 2 / (1 - δ) := by
    rw [sub_zero, Real.exp_neg, Real.exp_log (by linarith)]
    ring
  rwa [hexp_eq] at hlsi

theorem integrable_unconstrainedJointDensity {N K d : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ) (c : Fin K → ℝ)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) (β : ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (ξ : EuclideanSpace ℝ (Fin N × Fin K)) :
    Integrable (fun w ↦ unconstrainedJointDensity x y c ψ β ρ w ξ) volume := by
  have hind : (fun w ↦ unconstrainedJointDensity x y c ψ β ρ w ξ) =
      (productL1Ball K d).indicator (fun w ↦
        ((volume.real (productL1Ball K d))⁻¹ / posteriorNormConst x y c ψ β) *
          Real.exp (-β * sqLoss x y c ψ w) * forwardGaussianDensity x ρ w ξ) := by
    ext w; by_cases hw : w ∈ productL1Ball K d
    · simp [unconstrainedJointDensity_def, posteriorDensity_of_mem x y c ψ β hw, hw]
    · simp [unconstrainedJointDensity_def, hw]
  rw [hind, integrable_indicator_iff (measurableSet_productL1Ball K d)]
  exact ((continuous_const.mul (Real.continuous_exp.comp
    (continuous_const.mul (continuous_sqLoss x y c hψ)))).mul
    (continuous_forwardGaussianDensity_left x hρ ξ)).continuousOn.integrableOn_compact
    (isCompact_productL1Ball K d)

theorem unconstrainedMarginalDensity_pos {N K d : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ) (c : Fin K → ℝ)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) (β : ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (ξ : EuclideanSpace ℝ (Fin N × Fin K)) :
    0 < unconstrainedMarginalDensity x y c ψ β ρ ξ := by
  have hint_unc : Integrable (fun w ↦ unconstrainedJointDensity x y c ψ β ρ w ξ) volume :=
    integrable_unconstrainedJointDensity x y c hψ β hρ ξ
  rw [unconstrainedMarginalDensity_def]
  refine (integral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun w ↦ mul_nonneg (posteriorDensity_nonneg x y c ψ β w)
      (forwardGaussianDensity_nonneg x ρ w ξ)) hint_unc).mpr ?_
  exact (isOpen_interior.measure_pos volume ⟨0, zero_mem_interior_productL1Ball K d⟩).trans_le
    (measure_mono fun w hw ↦ by
      rw [Function.mem_support]
      have hw_ball : w ∈ productL1Ball K d := interior_subset hw
      have hw_pos : 0 < posteriorDensity x y c ψ β w := by
        rw [posteriorDensity_of_mem x y c ψ β hw_ball]
        exact mul_pos (div_pos (inv_pos.mpr (volume_real_pos_productL1Ball K d))
          (posteriorNormConst_pos x y c hψ β)) (Real.exp_pos _)
      exact (mul_pos hw_pos (forwardGaussianDensity_pos x hρ w ξ)).ne')

theorem continuous_unconstrainedMarginalDensity {N K d : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ) (c : Fin K → ℝ)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) (β : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    Continuous (unconstrainedMarginalDensity x y c ψ β ρ) := by
  rw [continuous_iff_seqContinuous]
  intro u v huv
  let C₁ : ℝ := ((volume.real (productL1Ball K d))⁻¹ / posteriorNormConst x y c ψ β) *
    ((ρ / (2 * π)) ^ (((N * K : ℕ) : ℝ) / 2))
  let bound : EuclideanSpace ℝ (Fin K × Fin d) → ℝ :=
    (productL1Ball K d).indicator fun w ↦ C₁ * Real.exp (-β * sqLoss x y c ψ w)
  have hbound_int : Integrable bound volume := by
    rw [integrable_indicator_iff (measurableSet_productL1Ball K d)]
    exact (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_sqLoss x y c hψ)))).continuousOn.integrableOn_compact
      (isCompact_productL1Ball K d)
  refine tendsto_integral_of_dominated_convergence bound
    (fun n ↦ ?_) hbound_int (fun n ↦ ae_of_all _ fun w ↦ ?_) (ae_of_all _ fun w ↦ ?_)
  · have hind : (fun w ↦ unconstrainedJointDensity x y c ψ β ρ w (u n)) =
        (productL1Ball K d).indicator (fun w ↦
          ((volume.real (productL1Ball K d))⁻¹ / posteriorNormConst x y c ψ β) *
            Real.exp (-β * sqLoss x y c ψ w) * forwardGaussianDensity x ρ w (u n)) := by
      ext w; by_cases hw : w ∈ productL1Ball K d
      · simp [unconstrainedJointDensity_def, posteriorDensity_of_mem x y c ψ β hw, hw]
      · simp [unconstrainedJointDensity_def, hw]
    rw [hind]
    exact (((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_sqLoss x y c hψ)))).mul
      (continuous_forwardGaussianDensity_left x hρ (u n))).measurable.indicator
        (measurableSet_productL1Ball K d)).aestronglyMeasurable
  · by_cases hw : w ∈ productL1Ball K d
    · rw [unconstrainedJointDensity_def, Real.norm_of_nonneg (mul_nonneg
        (posteriorDensity_nonneg x y c ψ β w) (forwardGaussianDensity_nonneg x ρ w (u n)))]
      simp only [bound, Set.indicator_of_mem hw, posteriorDensity_of_mem x y c ψ β hw,
        forwardGaussianDensity_eq_rpow_exp x hρ w (u n), C₁]
      have hexp_le : Real.exp (-(ρ / 2) * ‖u n - dataLinearMap x w‖ ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))
      have hpref_nn : 0 ≤ ((volume.real (productL1Ball K d))⁻¹ / posteriorNormConst x y c ψ β) *
          Real.exp (-β * sqLoss x y c ψ w) :=
        mul_nonneg (div_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
          (posteriorNormConst_pos x y c hψ β).le) (Real.exp_pos _).le
      have hrpow_nn : 0 ≤ (ρ / (2 * π)) ^ (((N * K : ℕ) : ℝ) / 2) := by positivity
      calc ((volume.real (productL1Ball K d))⁻¹ / posteriorNormConst x y c ψ β) *
              Real.exp (-β * sqLoss x y c ψ w) *
              ((ρ / (2 * π)) ^ (((N * K : ℕ) : ℝ) / 2) *
                Real.exp (-(ρ / 2) * ‖u n - dataLinearMap x w‖ ^ 2))
          ≤ ((volume.real (productL1Ball K d))⁻¹ / posteriorNormConst x y c ψ β) *
              Real.exp (-β * sqLoss x y c ψ w) *
              ((ρ / (2 * π)) ^ (((N * K : ℕ) : ℝ) / 2) * 1) := by gcongr
        _ = _ := by ring
    · simp [bound, unconstrainedJointDensity_def, hw]
  · exact ((continuous_forwardGaussianDensity_right x hρ w).const_mul _).tendsto v |>.comp huv

theorem isProbabilityDensity_unconstrainedMarginalDensity {N K d : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ) (c : Fin K → ℝ)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) (β : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    InformationTheory.IsProbabilityDensity (unconstrainedMarginalDensity x y c ψ β ρ) := by
  have hnn : ∀ ξ, 0 ≤ unconstrainedMarginalDensity x y c ψ β ρ ξ := fun ξ ↦
    (unconstrainedMarginalDensity_pos x y c hψ β hρ ξ).le
  have hmeas : Measurable (unconstrainedMarginalDensity x y c ψ β ρ) :=
    (continuous_unconstrainedMarginalDensity x y c hψ β hρ).measurable
  let K_fun : EuclideanSpace ℝ (Fin K × Fin d) × EuclideanSpace ℝ (Fin N × Fin K) → ℝ :=
    fun p ↦ unconstrainedJointDensity x y c ψ β ρ p.1 p.2
  have hK_meas : Measurable K_fun := by
    have hdens_2 : Measurable (fun p : EuclideanSpace ℝ (Fin K × Fin d) ×
        EuclideanSpace ℝ (Fin N × Fin K) ↦ forwardGaussianDensity x ρ p.1 p.2) := by
      simp_rw [fun p : EuclideanSpace ℝ (Fin K × Fin d) × EuclideanSpace ℝ (Fin N × Fin K) ↦
        forwardGaussianDensity_eq_rpow_exp x hρ p.1 p.2]
      exact (Continuous.measurable (by fun_prop : Continuous fun p :
        EuclideanSpace ℝ (Fin K × Fin d) × EuclideanSpace ℝ (Fin N × Fin K) ↦
        (ρ / (2 * π)) ^ (((N * K : ℕ) : ℝ) / 2) *
          Real.exp (-(ρ / 2) * ‖p.2 - dataLinearMap x p.1‖ ^ 2)))
    exact ((measurable_posteriorDensity x y c hψ.measurable β).comp measurable_fst).mul hdens_2
  have hlint : ∫⁻ ξ, ENNReal.ofReal (unconstrainedMarginalDensity x y c ψ β ρ ξ) = 1 := by
    have hcongr : ∀ ξ, ENNReal.ofReal (unconstrainedMarginalDensity x y c ψ β ρ ξ) =
        ∫⁻ w, ENNReal.ofReal (K_fun (w, ξ)) := by
      intro ξ
      have hint_w : Integrable (fun w ↦ K_fun (w, ξ)) volume :=
        integrable_unconstrainedJointDensity x y c hψ β hρ ξ
      rw [unconstrainedMarginalDensity_def, ofReal_integral_eq_lintegral_ofReal hint_w
        (ae_of_all _ fun w ↦ mul_nonneg (posteriorDensity_nonneg x y c ψ β w)
          (forwardGaussianDensity_nonneg x ρ w ξ))]
    simp_rw [hcongr]
    rw [lintegral_lintegral_swap (hK_meas.comp measurable_swap).ennreal_ofReal.aemeasurable]
    have hinner (w : EuclideanSpace ℝ (Fin K × Fin d)) :
        (∫⁻ ξ, ENNReal.ofReal (K_fun (w, ξ))) =
          ENNReal.ofReal (posteriorDensity x y c ψ β w) := by
      have hint_ξ : Integrable (forwardGaussianDensity x ρ w) volume := by
        have huniv := (instIsProbabilityMeasureForwardGaussianMeasure x ρ w).measure_univ
        rw [forwardGaussianMeasure_eq_withDensity x hρ w, withDensity_apply _ MeasurableSet.univ,
          Measure.restrict_univ] at huniv
        refine ⟨(continuous_forwardGaussianDensity_right x hρ w).aestronglyMeasurable, ?_⟩
        rw [HasFiniteIntegral]
        calc (∫⁻ ξ, ‖forwardGaussianDensity x ρ w ξ‖ₑ)
            = ∫⁻ ξ, ENNReal.ofReal (forwardGaussianDensity x ρ w ξ) := by
              congr 1; ext ξ; exact Real.eNorm_eq_ofReal (forwardGaussianDensity_nonneg x ρ w ξ)
          _ = 1 := huniv
          _ < ⊤ := ENNReal.one_lt_top
      have hof := ofReal_integral_eq_lintegral_ofReal hint_ξ
        (ae_of_all _ (forwardGaussianDensity_nonneg x ρ w))
      rw [integral_forwardGaussianDensity_eq_one x hρ w, ENNReal.ofReal_one] at hof
      have hcongr2 : (∫⁻ ξ, ENNReal.ofReal (posteriorDensity x y c ψ β w *
          forwardGaussianDensity x ρ w ξ)) =
          ENNReal.ofReal (posteriorDensity x y c ψ β w) *
            ∫⁻ ξ, ENNReal.ofReal (forwardGaussianDensity x ρ w ξ) := by
        simp_rw [ENNReal.ofReal_mul (posteriorDensity_nonneg x y c ψ β w)]
        exact lintegral_const_mul _
          (continuous_forwardGaussianDensity_right x hρ w).measurable.ennreal_ofReal
      dsimp only [K_fun]
      simp_rw [unconstrainedJointDensity_def]
      rw [hcongr2, ← hof, mul_one]
    simp_rw [hinner]
    have hint_p : Integrable (posteriorDensity x y c ψ β) volume := by
      have hind : posteriorDensity x y c ψ β = (productL1Ball K d).indicator (fun w ↦
          ((volume.real (productL1Ball K d))⁻¹ / posteriorNormConst x y c ψ β) *
            Real.exp (-β * sqLoss x y c ψ w)) := by
        ext w; by_cases hw : w ∈ productL1Ball K d
        · simp [posteriorDensity_of_mem x y c ψ β hw, hw]
        · simp [hw]
      rw [hind, integrable_indicator_iff (measurableSet_productL1Ball K d)]
      exact (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul
          (continuous_sqLoss x y c hψ)))).continuousOn.integrableOn_compact
        (isCompact_productL1Ball K d)
    have hof_p := ofReal_integral_eq_lintegral_ofReal hint_p
      (ae_of_all _ (posteriorDensity_nonneg x y c ψ β))
    rw [integral_posteriorDensity_eq_one x y c hψ β, ENNReal.ofReal_one] at hof_p
    exact hof_p.symm
  have hint : Integrable (unconstrainedMarginalDensity x y c ψ β ρ) volume := by
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    simp_rw [Real.eNorm_eq_ofReal (hnn _)]
    rw [hlint]; exact ENNReal.one_lt_top
  have hof := ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn)
  rw [hlint, ← ENNReal.ofReal_one] at hof
  exact ⟨hnn, hint, (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hnn) zero_le_one).mp hof⟩

theorem constrainedMarginalDensity_pos {N K d : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K) (h₁ : 1 ≤ d)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ) (c : Fin K → ℝ)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) (β : ℝ) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {ξ : EuclideanSpace ℝ (Fin N × Fin K)} (hξ : ξ ∈ constraintSetB x ρ δ) :
    0 < constrainedMarginalDensity x y c ψ β ρ δ ξ := by
  have hZ_pos (w : EuclideanSpace ℝ (Fin K × Fin d)) : 0 < couplingNormConst x ρ δ w :=
    couplingNormConst_pos hN hK h₁ x hρ hδ0 hδ1.le w
  have hZ_cont : Continuous (couplingNormConst (K := K) x ρ δ) :=
    (contDiff_couplingNormConst (K := K) x hρ δ).continuous
  rw [constrainedMarginalDensity_def]
  simp_rw [posteriorDensity_def, div_mul_eq_mul_div]
  rw [integral_div]
  refine div_pos ?_ (posteriorNormConst_pos x y c hψ β)
  rw [show (fun w ↦ posteriorUnnormDensity x y c ψ β w *
      constrainedForwardDensity x ρ δ w ξ) = (productL1Ball K d).indicator (fun w ↦
      (volume.real (productL1Ball K d))⁻¹ * Real.exp (-β * sqLoss x y c ψ w) *
        (forwardGaussianDensity x ρ w ξ / couplingNormConst x ρ δ w)) from by
    ext w; by_cases hw : w ∈ productL1Ball K d
    · simp [hw, constrainedForwardDensity_def, hξ]
    · simp [hw]]
  rw [integral_indicator (measurableSet_productL1Ball K d)]
  refine (setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun w ↦
    mul_nonneg (mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) (Real.exp_pos _).le)
      (div_nonneg (forwardGaussianDensity_nonneg x ρ w ξ) (hZ_pos w).le)) ?_).mpr ?_
  · exact ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_sqLoss x y c hψ)))).mul
      ((continuous_forwardGaussianDensity_left x hρ ξ).div hZ_cont
        fun w ↦ (hZ_pos w).ne')).continuousOn.integrableOn_compact (isCompact_productL1Ball K d)
  · refine lt_of_lt_of_le
      (isOpen_interior.measure_pos volume ⟨0, zero_mem_interior_productL1Ball K d⟩)
      (measure_mono fun w' hw' ↦ ⟨?_, interior_subset hw'⟩)
    rw [Function.mem_support]
    exact (mul_pos (mul_pos (inv_pos.mpr (volume_real_pos_productL1Ball K d)) (Real.exp_pos _))
      (div_pos (forwardGaussianDensity_pos x hρ w' ξ) (hZ_pos w'))).ne'

theorem constrainedMarginalDensity_eq_zero_of_notMem {N K d : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ) (c : Fin K → ℝ)
    (ψ : ℝ → ℝ) (β ρ δ : ℝ) {ξ : EuclideanSpace ℝ (Fin N × Fin K)}
    (hξ : ξ ∉ constraintSetB x ρ δ) :
    constrainedMarginalDensity x y c ψ β ρ δ ξ = 0 := by
  simp [constrainedMarginalDensity_def, constrainedForwardDensity_def, hξ]


end Papers.arxiv_2411_17667

end
