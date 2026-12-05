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

public import Papers.arxiv_2411_17667.ReverseLogSobolev

/-!
# Constrained Marginal Probability Density, Ratio Bounds, and Marginal LSI

Formalizes continuity and probability-density normalization of `p*(ξ)`, the marginal ratio bound
`p*(ξ) / p(ξ) ∈ [1, (1 - δ)⁻¹]` on `B`, and the log-Sobolev inequality for `p*(ξ)` in Appendix
Section 7.4 (`\label{LSI_app}`, lines 1390--1399) of `arXiv:2411.17667`
(`McDonald_Barron_Log_Concave_arxiv_august_2026.tex`).

## Main declarations

- `Papers.«arxiv-2411.17667».continuousOn_constrainedMarginalDensity`.
- `Papers.«arxiv-2411.17667».isProbabilityDensity_constrainedMarginalDensity`.
- `Papers.«arxiv-2411.17667».constrainedMarginalDensity_div_bounds` (`eq. 1394`).
- `Papers.«arxiv-2411.17667».logSobolevInequality_constrainedMarginalMeasure` (`line 1398`).

## Source correspondence

- Appendix Section 7.4 (`\label{LSI_app}`, lines 1390--1399).
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ContDiff ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2411_17667

theorem continuousOn_constrainedMarginalDensity {N K d : ℕ}
    (hN : 1 ≤ N) (hK : 1 ≤ K) (h₁ : 1 ≤ d)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ) (c : Fin K → ℝ)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) (β : ℝ) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ContinuousOn (constrainedMarginalDensity x y c ψ β ρ δ) (constraintSetB x ρ δ) := by
  have hZ_pos (w : EuclideanSpace ℝ (Fin K × Fin d)) : 0 < couplingNormConst x ρ δ w :=
    couplingNormConst_pos hN hK h₁ x hρ hδ0 hδ1.le w
  have hZ_cont : Continuous (couplingNormConst (K := K) x ρ δ) :=
    (contDiff_couplingNormConst (K := K) x hρ δ).continuous
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
  intro u v huv
  have hun (n : ℕ) : (u n).1 ∈ constraintSetB x ρ δ := (u n).2
  have hv : v.1 ∈ constraintSetB x ρ δ := v.2
  let C₁ : ℝ := ((volume.real (productL1Ball K d))⁻¹ / posteriorNormConst x y c ψ β) *
    ((ρ / (2 * π)) ^ (((N * K : ℕ) : ℝ) / 2))
  let bound : EuclideanSpace ℝ (Fin K × Fin d) → ℝ :=
    (productL1Ball K d).indicator fun w ↦
      C₁ * Real.exp (-β * sqLoss x y c ψ w) / couplingNormConst x ρ δ w
  have hbound_int : Integrable bound volume := by
    rw [integrable_indicator_iff (measurableSet_productL1Ball K d)]
    exact ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_sqLoss x y c hψ)))).div hZ_cont
      fun w ↦ (hZ_pos w).ne').continuousOn.integrableOn_compact (isCompact_productL1Ball K d)
  refine tendsto_integral_of_dominated_convergence bound
    (fun n ↦ ?_) hbound_int (fun n ↦ ae_of_all _ fun w ↦ ?_) (ae_of_all _ fun w ↦ ?_)
  · have hind : (fun w ↦ posteriorDensity x y c ψ β w *
        constrainedForwardDensity x ρ δ w (u n).1) = (productL1Ball K d).indicator (fun w ↦
        ((volume.real (productL1Ball K d))⁻¹ / posteriorNormConst x y c ψ β) *
          Real.exp (-β * sqLoss x y c ψ w) *
          (forwardGaussianDensity x ρ w (u n).1 / couplingNormConst x ρ δ w)) := by
      ext w; by_cases hw : w ∈ productL1Ball K d
      · simp [posteriorDensity_of_mem x y c ψ β hw, constrainedForwardDensity_def, hun n, hw]
      · simp [hw]
    rw [hind]
    exact (((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_sqLoss x y c hψ)))).mul
      ((continuous_forwardGaussianDensity_left x hρ (u n).1).div hZ_cont
        fun w ↦ (hZ_pos w).ne')).measurable.indicator (measurableSet_productL1Ball K
          d)).aestronglyMeasurable
  · by_cases hw : w ∈ productL1Ball K d
    · rw [constrainedForwardDensity_def, Real.norm_of_nonneg (mul_nonneg
        (posteriorDensity_nonneg x y c ψ β w)
        (Set.indicator_nonneg (fun _ _ ↦ div_nonneg (forwardGaussianDensity_nonneg x ρ w _)
          (hZ_pos w).le) _))]
      simp only [bound, Set.indicator_of_mem hw, posteriorDensity_of_mem x y c ψ β hw,
        Set.indicator_of_mem (hun n), forwardGaussianDensity_eq_rpow_exp x hρ w (u n).1, C₁]
      have hexp_le : Real.exp (-(ρ / 2) * ‖(u n).1 - dataLinearMap x w‖ ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))
      have hpref_nn : 0 ≤ ((volume.real (productL1Ball K d))⁻¹ / posteriorNormConst x y c ψ β) *
          Real.exp (-β * sqLoss x y c ψ w) :=
        mul_nonneg (div_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
          (posteriorNormConst_pos x y c hψ β).le) (Real.exp_pos _).le
      have hZw_nn : 0 ≤ couplingNormConst x ρ δ w := (hZ_pos w).le
      calc ((volume.real (productL1Ball K d))⁻¹ / posteriorNormConst x y c ψ β) *
              Real.exp (-β * sqLoss x y c ψ w) *
              ((ρ / (2 * π)) ^ (((N * K : ℕ) : ℝ) / 2) *
                Real.exp (-(ρ / 2) * ‖(u n).1 - dataLinearMap x w‖ ^ 2) /
                couplingNormConst x ρ δ w)
          ≤ ((volume.real (productL1Ball K d))⁻¹ / posteriorNormConst x y c ψ β) *
              Real.exp (-β * sqLoss x y c ψ w) *
              ((ρ / (2 * π)) ^ (((N * K : ℕ) : ℝ) / 2) * 1 /
                couplingNormConst x ρ δ w) := by gcongr
        _ = _ := by ring
    · simp [bound, hw]
  · by_cases hw : w ∈ productL1Ball K d
    · have hind_u : (fun n : ℕ ↦ posteriorDensity x y c ψ β w *
          constrainedForwardDensity x ρ δ w (u n).1) = fun n ↦
          posteriorDensity x y c ψ β w *
            (forwardGaussianDensity x ρ w (u n).1 / couplingNormConst x ρ δ w) := by
        ext n; simp [constrainedForwardDensity_def, hun n]
      rw [hind_u, constrainedForwardDensity_def, Set.indicator_of_mem hv]
      have hc : Tendsto (fun ξ' : EuclideanSpace ℝ (Fin N × Fin K) ↦
          posteriorDensity x y c ψ β w *
            (forwardGaussianDensity x ρ w ξ' / couplingNormConst x ρ δ w))
          (𝓝 v.1) (𝓝 (posteriorDensity x y c ψ β w *
            (forwardGaussianDensity x ρ w v.1 / couplingNormConst x ρ δ w))) :=
        ((continuous_forwardGaussianDensity_right x hρ w).div_const _ |>.const_mul _).tendsto v.1
      exact hc.comp (continuous_subtype_val.tendsto v |>.comp huv)
    · simp [hw]

theorem isProbabilityDensity_constrainedMarginalDensity {N K d : ℕ}
    (hN : 1 ≤ N) (hK : 1 ≤ K) (h₁ : 1 ≤ d)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ) (c : Fin K → ℝ)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) (β : ℝ) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    InformationTheory.IsProbabilityDensity (constrainedMarginalDensity x y c ψ β ρ δ) := by
  let B := constraintSetB (K := K) x ρ δ
  have hB_meas : MeasurableSet B := measurableSet_constraintSetB (K := K) x ρ δ
  have hZ_pos (w : EuclideanSpace ℝ (Fin K × Fin d)) : 0 < couplingNormConst x ρ δ w :=
    couplingNormConst_pos hN hK h₁ x hρ hδ0 hδ1.le w
  have hZ_cont : Continuous (couplingNormConst (K := K) x ρ δ) :=
    (contDiff_couplingNormConst (K := K) x hρ δ).continuous
  have hm_pos {ξ : EuclideanSpace ℝ (Fin N × Fin K)} (hξ : ξ ∈ B) :
      0 < constrainedMarginalDensity x y c ψ β ρ δ ξ :=
    constrainedMarginalDensity_pos hN hK h₁ x y c hψ β hρ hδ0 hδ1 hξ
  have hm_zero {ξ : EuclideanSpace ℝ (Fin N × Fin K)} (hξ : ξ ∉ B) :
      constrainedMarginalDensity x y c ψ β ρ δ ξ = 0 :=
    constrainedMarginalDensity_eq_zero_of_notMem x y c ψ β ρ δ hξ
  have hm_cont_B : ContinuousOn (constrainedMarginalDensity x y c ψ β ρ δ) B :=
    continuousOn_constrainedMarginalDensity hN hK h₁ x y c hψ β hρ hδ0 hδ1
  have hnn : ∀ ξ, 0 ≤ constrainedMarginalDensity x y c ψ β ρ δ ξ := fun ξ ↦ by
    by_cases hξ : ξ ∈ B
    · exact (hm_pos hξ).le
    · simp [hm_zero hξ]
  have hmeas : Measurable (constrainedMarginalDensity x y c ψ β ρ δ) := by
    classical
    have hind : constrainedMarginalDensity x y c ψ β ρ δ =
        B.indicator (constrainedMarginalDensity x y c ψ β ρ δ) := by
      ext ξ; by_cases hξ : ξ ∈ B <;> simp [hξ, hm_zero]
    rw [hind, show B.indicator (constrainedMarginalDensity x y c ψ β ρ δ) =
        B.piecewise (constrainedMarginalDensity x y c ψ β ρ δ) 0 from by
      ext ξ; by_cases hξ : ξ ∈ B <;> simp [hξ]]
    exact hm_cont_B.measurable_piecewise continuousOn_const hB_meas
  let K_fun : EuclideanSpace ℝ (Fin K × Fin d) × EuclideanSpace ℝ (Fin N × Fin K) → ℝ :=
    fun p ↦ posteriorDensity x y c ψ β p.1 * constrainedForwardDensity x ρ δ p.1 p.2
  have hK_meas : Measurable K_fun := by
    have hind : K_fun = (Set.univ ×ˢ B).indicator (fun p ↦
        posteriorDensity x y c ψ β p.1 *
          (forwardGaussianDensity x ρ p.1 p.2 / couplingNormConst x ρ δ p.1)) := by
      ext ⟨w, ξ⟩; by_cases hξ : ξ ∈ B
      · have hξB : ξ ∈ constraintSetB x ρ δ := hξ
        simp [K_fun, constrainedForwardDensity_def, hξ, hξB]
      · have hξB : ξ ∉ constraintSetB x ρ δ := hξ
        simp [K_fun, constrainedForwardDensity_def, hξ, hξB]
    rw [hind]
    refine Measurable.indicator ?_ (MeasurableSet.univ.prod hB_meas)
    have hdens_2 : Measurable (fun p : EuclideanSpace ℝ (Fin K × Fin d) ×
        EuclideanSpace ℝ (Fin N × Fin K) ↦ forwardGaussianDensity x ρ p.1 p.2) := by
      simp_rw [fun p : EuclideanSpace ℝ (Fin K × Fin d) × EuclideanSpace ℝ (Fin N × Fin K) ↦
        forwardGaussianDensity_eq_rpow_exp x hρ p.1 p.2]
      exact (Continuous.measurable (by fun_prop : Continuous fun p :
        EuclideanSpace ℝ (Fin K × Fin d) × EuclideanSpace ℝ (Fin N × Fin K) ↦
        (ρ / (2 * π)) ^ (((N * K : ℕ) : ℝ) / 2) *
          Real.exp (-(ρ / 2) * ‖p.2 - dataLinearMap x p.1‖ ^ 2)))
    exact ((measurable_posteriorDensity x y c hψ.measurable β).comp measurable_fst).mul
      (hdens_2.div (hZ_cont.measurable.comp measurable_fst))
  have hlint : ∫⁻ ξ, ENNReal.ofReal (constrainedMarginalDensity x y c ψ β ρ δ ξ) = 1 := by
    have hcongr : ∀ ξ, ENNReal.ofReal (constrainedMarginalDensity x y c ψ β ρ δ ξ) =
        ∫⁻ w, ENNReal.ofReal (K_fun (w, ξ)) := by
      intro ξ
      by_cases hξ : ξ ∈ B
      · have hξB : ξ ∈ constraintSetB x ρ δ := hξ
        have hint_w : Integrable (fun w ↦ K_fun (w, ξ)) volume := by
          have hind : (fun w ↦ K_fun (w, ξ)) = (productL1Ball K d).indicator (fun w ↦
              ((volume.real (productL1Ball K d))⁻¹ / posteriorNormConst x y c ψ β) *
                Real.exp (-β * sqLoss x y c ψ w) *
                (forwardGaussianDensity x ρ w ξ / couplingNormConst x ρ δ w)) := by
            ext w; by_cases hw : w ∈ productL1Ball K d
            · simp [K_fun, posteriorDensity_of_mem x y c ψ β hw, constrainedForwardDensity_def,
                hξB, hw]
            · simp [K_fun, hw]
          rw [hind, integrable_indicator_iff (measurableSet_productL1Ball K d)]
          exact ((continuous_const.mul (Real.continuous_exp.comp
            (continuous_const.mul (continuous_sqLoss x y c hψ)))).mul
            ((continuous_forwardGaussianDensity_left x hρ ξ).div hZ_cont
              fun w ↦ (hZ_pos w).ne')).continuousOn.integrableOn_compact
            (isCompact_productL1Ball K d)
        rw [constrainedMarginalDensity_def, ofReal_integral_eq_lintegral_ofReal hint_w
          (ae_of_all _ fun w ↦ mul_nonneg (posteriorDensity_nonneg x y c ψ β w)
            (Set.indicator_nonneg (fun _ _ ↦ div_nonneg (forwardGaussianDensity_nonneg x ρ w _)
              (hZ_pos w).le) _))]
      · have hξB : ξ ∉ constraintSetB x ρ δ := hξ
        simp [hm_zero hξ, K_fun, constrainedForwardDensity_def, hξB]
    simp_rw [hcongr]
    rw [lintegral_lintegral_swap (hK_meas.comp measurable_swap).ennreal_ofReal.aemeasurable]
    have hinner (w : EuclideanSpace ℝ (Fin K × Fin d)) :
        (∫⁻ ξ, ENNReal.ofReal (K_fun (w, ξ))) =
          ENNReal.ofReal (posteriorDensity x y c ψ β w) := by
      by_cases hw : w ∈ productL1Ball K d
      · have hint_ξ : Integrable (fun ξ ↦ constrainedForwardDensity x ρ δ w ξ) volume := by
          simp_rw [constrainedForwardDensity_def]
          rw [integrable_indicator_iff hB_meas]
          have huniv := (instIsProbabilityMeasureForwardGaussianMeasure x ρ w).measure_univ
          rw [forwardGaussianMeasure_eq_withDensity x hρ w, withDensity_apply _
            MeasurableSet.univ,
            Measure.restrict_univ] at huniv
          refine Integrable.div_const ⟨(continuous_forwardGaussianDensity_right x hρ
            w).aestronglyMeasurable.restrict, ?_⟩ _
          rw [HasFiniteIntegral]
          calc (∫⁻ ξ in B, ‖forwardGaussianDensity x ρ w ξ‖ₑ)
              ≤ ∫⁻ ξ, ‖forwardGaussianDensity x ρ w ξ‖ₑ := setLIntegral_le_lintegral _ _
            _ = 1 := by simpa only [Real.eNorm_eq_ofReal (forwardGaussianDensity_nonneg x ρ w
                _)] using huniv
            _ < ⊤ := ENNReal.one_lt_top
        have h1 : ∫ ξ, constrainedForwardDensity x ρ δ w ξ = 1 := by
          simp_rw [constrainedForwardDensity_def]
          rw [integral_indicator hB_meas, integral_div,
            ← couplingNormConst_def, div_self (hZ_pos w).ne']
        have hpos_p : 0 ≤ posteriorDensity x y c ψ β w := posteriorDensity_nonneg x y c ψ β w
        have hnn_f : ∀ ξ, 0 ≤ constrainedForwardDensity x ρ δ w ξ := fun ξ ↦
          Set.indicator_nonneg (fun _ _ ↦ div_nonneg (forwardGaussianDensity_nonneg x ρ w _)
            (hZ_pos w).le) ξ
        have hof := ofReal_integral_eq_lintegral_ofReal hint_ξ (ae_of_all _ hnn_f)
        rw [h1, ENNReal.ofReal_one] at hof
        have hcongr2 : (∫⁻ ξ, ENNReal.ofReal (posteriorDensity x y c ψ β w *
            constrainedForwardDensity x ρ δ w ξ)) =
            ENNReal.ofReal (posteriorDensity x y c ψ β w) *
              ∫⁻ ξ, ENNReal.ofReal (constrainedForwardDensity x ρ δ w ξ) := by
          simp_rw [ENNReal.ofReal_mul hpos_p]
          exact lintegral_const_mul _ (by
            have hm : Measurable (constrainedForwardDensity x ρ δ w) := by
              have heq : constrainedForwardDensity x ρ δ w = B.indicator (fun ξ ↦
                  forwardGaussianDensity x ρ w ξ / couplingNormConst x ρ δ w) :=
                funext fun ξ ↦ constrainedForwardDensity_def x ρ δ w ξ
              rw [heq]
              exact ((continuous_forwardGaussianDensity_right x hρ w).measurable.div_const
                _).indicator hB_meas
            exact hm.ennreal_ofReal)
        dsimp only [K_fun]
        rw [hcongr2, ← hof, mul_one]
      · simp [K_fun, hw]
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
  have hint : Integrable (constrainedMarginalDensity x y c ψ β ρ δ) volume := by
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    simp_rw [Real.eNorm_eq_ofReal (hnn _)]
    rw [hlint]; exact ENNReal.one_lt_top
  have hof := ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn)
  rw [hlint, ← ENNReal.ofReal_one] at hof
  exact ⟨hnn, hint, (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hnn) zero_le_one).mp hof⟩

/-- **Appendix Section 7.4 (Marginal density ratio bound on `B`, eq. 1394)**:
For `ξ ∈ B`, `1 ≤ p*(ξ) / p(ξ) ≤ (1 - δ)⁻¹`. -/
theorem constrainedMarginalDensity_div_bounds {N K d : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K) (h₁ : 1 ≤ d)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hx : ∀ (i : Fin N) (j : Fin d), |x i j| ≤ 1)
    (y : Fin N → ℝ) (c : Fin K → ℝ) {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (β : ℝ) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {ξ : EuclideanSpace ℝ (Fin N × Fin K)} (hξ : ξ ∈ constraintSetB x ρ δ) :
    1 ≤ constrainedMarginalDensity x y c ψ β ρ δ ξ /
        unconstrainedMarginalDensity x y c ψ β ρ ξ ∧
      constrainedMarginalDensity x y c ψ β ρ δ ξ /
        unconstrainedMarginalDensity x y c ψ β ρ ξ ≤ (1 - δ)⁻¹ := by
  have hint_unc : Integrable (fun w ↦ unconstrainedJointDensity x y c ψ β ρ w ξ) volume :=
    integrable_unconstrainedJointDensity x y c hψ β hρ ξ
  have hint_con : Integrable (fun w ↦ posteriorDensity x y c ψ β w *
      constrainedForwardDensity x ρ δ w ξ) volume := by
    have hZ_pos (w : EuclideanSpace ℝ (Fin K × Fin d)) : 0 < couplingNormConst x ρ δ w :=
      couplingNormConst_pos hN hK h₁ x hρ hδ0 hδ1.le w
    have hZ_cont : Continuous (couplingNormConst (K := K) x ρ δ) :=
      (contDiff_couplingNormConst (K := K) x hρ δ).continuous
    have hind : (fun w ↦ posteriorDensity x y c ψ β w * constrainedForwardDensity x ρ δ w ξ) =
        (productL1Ball K d).indicator (fun w ↦
          ((volume.real (productL1Ball K d))⁻¹ / posteriorNormConst x y c ψ β) *
            Real.exp (-β * sqLoss x y c ψ w) *
            (forwardGaussianDensity x ρ w ξ / couplingNormConst x ρ δ w)) := by
      ext w; by_cases hw : w ∈ productL1Ball K d
      · simp [posteriorDensity_of_mem x y c ψ β hw, constrainedForwardDensity_def, hξ, hw]
      · simp [hw]
    rw [hind, integrable_indicator_iff (measurableSet_productL1Ball K d)]
    exact ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_sqLoss x y c hψ)))).mul
      ((continuous_forwardGaussianDensity_left x hρ ξ).div hZ_cont
        fun w ↦ (hZ_pos w).ne')).continuousOn.integrableOn_compact (isCompact_productL1Ball K d)
  have hunc_pos : 0 < unconstrainedMarginalDensity x y c ψ β ρ ξ :=
    unconstrainedMarginalDensity_pos x y c hψ β hρ ξ
  have hlow : unconstrainedMarginalDensity x y c ψ β ρ ξ ≤
      constrainedMarginalDensity x y c ψ β ρ δ ξ := by
    rw [unconstrainedMarginalDensity_def, constrainedMarginalDensity_def]
    refine integral_mono hint_unc hint_con fun w ↦ ?_
    by_cases hw : w ∈ productL1Ball K d
    · rw [unconstrainedJointDensity_def, constrainedForwardDensity_def, Set.indicator_of_mem hξ]
      refine mul_le_mul_of_nonneg_left ?_ (posteriorDensity_nonneg x y c ψ β w)
      exact le_div_self (forwardGaussianDensity_nonneg x ρ w ξ)
        (couplingNormConst_pos hN hK h₁ x hρ hδ0 hδ1.le w) (couplingNormConst_le_one x hρ δ w)
    · simp [unconstrainedJointDensity_def, posteriorDensity_of_notMem x y c ψ β hw]
  have hhigh : constrainedMarginalDensity x y c ψ β ρ δ ξ ≤
      (1 - δ)⁻¹ * unconstrainedMarginalDensity x y c ψ β ρ ξ := by
    rw [constrainedMarginalDensity_def, unconstrainedMarginalDensity_def, ← integral_const_mul]
    refine integral_mono hint_con (hint_unc.const_mul _) fun w ↦ ?_
    by_cases hw : w ∈ productL1Ball K d
    · rw [unconstrainedJointDensity_def, constrainedForwardDensity_def, Set.indicator_of_mem hξ]
      have hZ_ge := one_sub_le_couplingNormConst hN hK h₁ hx hρ hδ0 hδ1.le hw
      have hpos_nn : 0 ≤ posteriorDensity x y c ψ β w * forwardGaussianDensity x ρ w ξ :=
        mul_nonneg (posteriorDensity_nonneg x y c ψ β w) (forwardGaussianDensity_nonneg x ρ w ξ)
      calc posteriorDensity x y c ψ β w *
              (forwardGaussianDensity x ρ w ξ / couplingNormConst x ρ δ w)
          = (posteriorDensity x y c ψ β w * forwardGaussianDensity x ρ w ξ) /
              couplingNormConst x ρ δ w := by ring
        _ ≤ (posteriorDensity x y c ψ β w * forwardGaussianDensity x ρ w ξ) / (1 - δ) :=
            div_le_div_of_nonneg_left hpos_nn (by linarith) hZ_ge
        _ = (1 - δ)⁻¹ * (posteriorDensity x y c ψ β w * forwardGaussianDensity x ρ w ξ) := by ring
    · simp [unconstrainedJointDensity_def, posteriorDensity_of_notMem x y c ψ β hw]
  exact ⟨(one_le_div hunc_pos).mpr hlow, (div_le_iff₀ hunc_pos).mpr hhigh⟩

/-- **Appendix Section 7.4 (Bobkov + Holley–Stroock LSI for `p*(ξ)`, line 1398)**:
If `constraintSetB x ρ δ ⊆ Metric.closedBall c_ball r` (`0 ≤ r`) and `p(ξ)` is log-concave on `B`,
then the constrained marginal measure `p*(ξ) dξ` satisfies `LogSobolevInequality (5 r² / (1 - δ))`
(matching `10 r² / (1 - δ)` in the un-halved LSI convention). -/
theorem logSobolevInequality_constrainedMarginalMeasure {N K d : ℕ}
    (hN : 1 ≤ N) (hK : 1 ≤ K) (h₁ : 1 ≤ d)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hx : ∀ (i : Fin N) (j : Fin d), |x i j| ≤ 1)
    (y : Fin N → ℝ) (c : Fin K → ℝ) {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (β : ℝ) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {c_ball : EuclideanSpace ℝ (Fin N × Fin K)} {r : ℝ} (hr : 0 ≤ r)
    (hB_sub : constraintSetB (K := K) x ρ δ ⊆ Metric.closedBall c_ball r)
    (hunc_conc : ConcaveOn ℝ (constraintSetB (K := K) x ρ δ)
      (Real.log ∘ unconstrainedMarginalDensity x y c ψ β ρ)) :
    (volume.withDensity fun ξ ↦
      ENNReal.ofReal (constrainedMarginalDensity x y c ψ β ρ δ ξ)).LogSobolevInequality
      (5 * r ^ 2 / (1 - δ)) := by
  classical
  let B := constraintSetB (K := K) x ρ δ
  let p := unconstrainedMarginalDensity x y c ψ β ρ
  let p_star := constrainedMarginalDensity x y c ψ β ρ δ
  have hB_meas : MeasurableSet B := measurableSet_constraintSetB (K := K) x ρ δ
  have hB_conv : Convex ℝ B := convex_constraintSetB x ρ δ
  have hprob_unc := isProbabilityDensity_unconstrainedMarginalDensity x y c hψ β hρ
  have hprob_con := isProbabilityDensity_constrainedMarginalDensity hN hK h₁ x y c hψ β hρ hδ0 hδ1
  have hunc_pos (ξ : EuclideanSpace ℝ (Fin N × Fin K)) : 0 < p ξ :=
    unconstrainedMarginalDensity_pos x y c hψ β hρ ξ
  have hp_cont : Continuous p := continuous_unconstrainedMarginalDensity x y c hψ β hρ
  have hp_star_cont : ContinuousOn p_star B :=
    continuousOn_constrainedMarginalDensity hN hK h₁ x y c hψ β hρ hδ0 hδ1
  have hp_star_pos {ξ : EuclideanSpace ℝ (Fin N × Fin K)} (hξ : ξ ∈ B) : 0 < p_star ξ :=
    constrainedMarginalDensity_pos hN hK h₁ x y c hψ β hρ hδ0 hδ1 hξ
  have hp_star_zero {ξ : EuclideanSpace ℝ (Fin N × Fin K)} (hξ : ξ ∉ B) : p_star ξ = 0 :=
    constrainedMarginalDensity_eq_zero_of_notMem x y c ψ β ρ δ hξ
  let Z_B : ℝ := ∫ ξ in B, p ξ
  have hZB_pos : 0 < Z_B := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ fun ξ ↦ (hunc_pos ξ).le) hprob_unc.integrable.integrableOn).mpr ?_
    exact (isOpen_interior.measure_pos volume
        ⟨0, zero_mem_interior_constraintSetB hN hK h₁ x hρ hδ0 hδ1.le⟩).trans_le
      (measure_mono fun ξ hξ ↦ ⟨(hunc_pos ξ).ne', interior_subset hξ⟩)
  let φ_unc_B : EuclideanSpace ℝ (Fin N × Fin K) → ℝ := B.indicator fun ξ ↦ p ξ / Z_B
  have hφ_nn (ξ : EuclideanSpace ℝ (Fin N × Fin K)) : 0 ≤ φ_unc_B ξ :=
    Set.indicator_nonneg (fun _ _ ↦ div_nonneg (hunc_pos _).le hZB_pos.le) ξ
  have hφ_meas : Measurable φ_unc_B :=
    (hp_cont.measurable.div_const Z_B).indicator hB_meas
  have hφ_prob : InformationTheory.IsProbabilityDensity φ_unc_B := by
    refine ⟨hφ_nn, (hprob_unc.integrable.div_const Z_B).indicator hB_meas, ?_⟩
    rw [integral_indicator hB_meas, integral_div]
    exact div_self hZB_pos.ne'
  have hφ_supp : Function.support φ_unc_B = B := by
    ext ξ; rw [Function.mem_support]; by_cases hξ : ξ ∈ B
    · simp [φ_unc_B, hξ, (hunc_pos ξ).ne', hZB_pos.ne']
    · simp [φ_unc_B, hξ]
  have hφ_lc : IsLogConcaveDensity φ_unc_B := by
    rw [isLogConcaveDensity_iff_concaveOn_log]
    refine ⟨hφ_prob, hφ_supp ▸ hB_conv, ?_⟩
    rw [hφ_supp]
    have hlog_eq : Set.EqOn (fun ξ ↦ (Real.log ∘ p) ξ + (-Real.log Z_B))
        (Real.log ∘ φ_unc_B) B := fun ξ hξ ↦ by
      simp only [Function.comp_apply, φ_unc_B, Set.indicator_of_mem hξ,
        Real.log_div (hunc_pos ξ).ne' hZB_pos.ne']
      ring
    exact (hunc_conc.add (concaveOn_const (-Real.log Z_B) hB_conv)).congr hlog_eq
  let μ_unc_B : Measure (EuclideanSpace ℝ (Fin N × Fin K)) :=
    volume.withDensity fun ξ ↦ ENNReal.ofReal (φ_unc_B ξ)
  have hμ_lc : IsLogConcaveMeasure μ_unc_B :=
    Measure.isLogConcaveMeasure_of_isLogConcaveDensity hφ_lc
  have hμ_prob : IsProbabilityMeasure μ_unc_B := hμ_lc.isProbabilityMeasure
  have hμ_supp : μ_unc_B (Metric.closedBall c_ball r)ᶜ = 0 := by
    rw [withDensity_apply _ (Metric.isClosed_closedBall (x := c_ball) (ε := r)).measurableSet.compl]
    have hzero : ∀ ξ ∈ (Metric.closedBall c_ball r)ᶜ, ENNReal.ofReal (φ_unc_B ξ) = 0 :=
        fun ξ hξ ↦ by
      have hξB : ξ ∉ B := fun hm ↦ hξ (hB_sub hm)
      simp [φ_unc_B, hξB]
    rw [setLIntegral_congr_fun
      (Metric.isClosed_closedBall (x := c_ball) (ε := r)).measurableSet.compl hzero]
    simp
  have hbase_lsi : μ_unc_B.LogSobolevInequality (5 * r ^ 2) :=
    Measure.LogSobolevInequality.bobkov_boundedLogConcave_closedBall hμ_lc hr hμ_supp
  let g : EuclideanSpace ℝ (Fin N × Fin K) → ℝ :=
    B.indicator fun ξ ↦ Real.log (p_star ξ / p ξ)
  have hg_contB : ContinuousOn (fun ξ ↦ Real.log (p_star ξ / p ξ)) B :=
    ContinuousOn.comp Real.continuousOn_log (hp_star_cont.div hp_cont.continuousOn
      fun ξ _ ↦ (hunc_pos ξ).ne') fun ξ hξ ↦ (div_pos (hp_star_pos hξ) (hunc_pos ξ)).ne'
  have hg_meas : Measurable g := by
    rw [show g = B.piecewise (fun ξ ↦ Real.log (p_star ξ / p ξ)) 0 from by
      ext ξ; by_cases hξ : ξ ∈ B <;> simp [g, hξ]]
    exact hg_contB.measurable_piecewise continuousOn_const hB_meas
  have hg_bounds : ∀ ξ, g ξ ∈ Set.Icc (0 : ℝ) (-Real.log (1 - δ)) := fun ξ ↦ by
    have h1d_le : 1 - δ ≤ 1 := by linarith
    have hneg_nn : 0 ≤ -Real.log (1 - δ) :=
      neg_nonneg.mpr (Real.log_nonpos (by linarith) h1d_le)
    by_cases hξ : ξ ∈ B
    · simp only [g, Set.indicator_of_mem hξ, Set.mem_Icc]
      obtain ⟨hlow, hhigh⟩ :=
        constrainedMarginalDensity_div_bounds hN hK h₁ hx y c hψ β hρ hδ0 hδ1 hξ
      have hdiv_pos : 0 < p_star ξ / p ξ := div_pos (hp_star_pos hξ) (hunc_pos ξ)
      exact ⟨Real.log_nonneg hlow,
        (Real.log_le_log hdiv_pos hhigh).trans_eq (Real.log_inv (1 - δ))⟩
    · simp [g, hξ, hneg_nn]
  have htilted_eq : μ_unc_B.tilted g =
      volume.withDensity fun ξ ↦ ENNReal.ofReal (p_star ξ) := by
    have hZ_tilt : ∫ ξ, Real.exp (g ξ) ∂μ_unc_B = Z_B⁻¹ := by
      have hdens : (fun ξ ↦ ENNReal.ofReal (φ_unc_B ξ)) = fun ξ ↦ ↑(φ_unc_B ξ).toNNReal :=
        funext fun _ ↦ (ENNReal.coe_toNNReal ENNReal.ofReal_ne_top).symm
      dsimp only [μ_unc_B]
      rw [← setIntegral_univ, hdens, setIntegral_withDensity_eq_setIntegral_smul
          hφ_meas.real_toNNReal _ MeasurableSet.univ, setIntegral_univ]
      have hcongr : (fun ξ ↦ (φ_unc_B ξ).toNNReal • Real.exp (g ξ)) =
          fun ξ ↦ p_star ξ / Z_B := by
        ext ξ
        rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (hφ_nn ξ)]
        by_cases hξ : ξ ∈ B
        · have hdiv_pos : 0 < p_star ξ / p ξ := div_pos (hp_star_pos hξ) (hunc_pos ξ)
          simp only [φ_unc_B, g, Set.indicator_of_mem hξ, Real.exp_log hdiv_pos]
          field_simp [(hunc_pos ξ).ne', hZB_pos.ne']
        · simp [φ_unc_B, hξ, hp_star_zero hξ]
      rw [hcongr, integral_div, hprob_con.integral_eq_one, one_div]
    rw [Measure.tilted, hZ_tilt]
    have hm1 : Measurable (fun ξ ↦ ENNReal.ofReal (φ_unc_B ξ)) := hφ_meas.ennreal_ofReal
    have hm2 : Measurable (fun ξ ↦ ENNReal.ofReal (Real.exp (g ξ) / Z_B⁻¹)) :=
      ((Real.continuous_exp.measurable.comp hg_meas).div_const _).ennreal_ofReal
    dsimp only [μ_unc_B]
    rw [← withDensity_mul volume hm1 hm2]
    congr 1; ext ξ
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (hφ_nn ξ)]
    congr 1
    by_cases hξ : ξ ∈ B
    · have hdiv_pos : 0 < p_star ξ / p ξ := div_pos (hp_star_pos hξ) (hunc_pos ξ)
      simp only [φ_unc_B, g, Set.indicator_of_mem hξ, Real.exp_log hdiv_pos]
      field_simp [(hunc_pos ξ).ne', hZB_pos.ne']
    · simp [φ_unc_B, hξ, hp_star_zero hξ]
  have hlsi := hbase_lsi.tilted (by positivity) hg_meas.aestronglyMeasurable
    (ae_of_all _ hg_bounds)
  have hexp_eq : Real.exp (-Real.log (1 - δ) - 0) * (5 * r ^ 2) = 5 * r ^ 2 / (1 - δ) := by
    rw [sub_zero, Real.exp_neg, Real.exp_log (by linarith)]
    ring
  rw [htilted_eq, hexp_eq] at hlsi
  exact hlsi

end Papers.arxiv_2411_17667

end
