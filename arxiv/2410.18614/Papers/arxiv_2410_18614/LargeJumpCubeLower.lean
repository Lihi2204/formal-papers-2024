module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haojie Hou, Xicheng Zhang, "Heat kernel
   estimates for nonlocal kinetic operators", arXiv:2410.18614,
   https://arxiv.org/abs/2410.18614. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_18614/README.md.
-/

public import Papers.arxiv_2410_18614.LargeJumpCubeUpper

import Papers.arxiv_2410_18614.ProfileIntegrals

/-!
# Large-Jump Cube Entry Bounds: Step 3 Lower Bound and Full Lemma 2.3

Formalization of Step 3 of Lemma 2.3 and the complete two-sided Lemma 2.3 of Haojie Hou and
Xicheng Zhang, *"Heat kernel estimates for nonlocal kinetic
operators"* (`arXiv:2410.18614`), proved in Lean with standard Lean axioms.

## Main declarations

* `largeJumpCubeSeriesTerm_two_le_prob`: Lower bound $\mathbb{P}(Z_1^{(1)} \in Q_1(z)) \ge I_2(z)$.
* `prob_largeJump_mem_phaseCube_ge`: Lemma 2.3 lower bound.
* `prob_largeJump_mem_phaseCube_ge_profile`: Profile form of the Lemma 2.3 lower bound in terms of
  `kineticKernelN ((d : ℝ) + α) z`.
* `prob_largeJump_mem_phaseCube_bounds`: Full two-sided Lemma 2.3 in integral
  form.
* `prob_largeJump_mem_phaseCube_profile_bounds`: Full two-sided Lemma 2.3 in asymptotic-profile
  form $\mathcal{N}_{d+\alpha}(z)$.

## Source correspondence

* `Heat-Kernel-Estimate-11.18.tex`:
  * Section 2, Lemma 2.3.
-/

public section
noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2410_18614

section Step3Lower

variable {d : ℕ}
local notation "Ed" => EuclideanSpace ℝ (Fin d)

/-- The compound Poisson cube-entry probability dominates its $n = 2$ series term $I_2(z)$. -/
theorem largeJumpCubeSeriesTerm_two_le_prob (hd : 1 ≤ d) {α : ℝ} (hα0 : 0 < α)
    (hα2 : α < 2) {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ) (hκ₀ : 1 ≤ hκ.κ₀)
    (z : PhaseSpace d) :
    largeJumpCubeSeriesTerm α κ z 2 ≤
      (compoundPoissonLaw (largeJumpMeasure1 α κ)).real
        {ω | kineticPath (fun s ↦ compoundPoissonPath s ω) 1 ∈ phaseCube 1 z} := by
  let _ := largeJumpMeasure1_isFiniteMeasure hd hα0 hα2 hκ
  let _ := isProbabilityMeasure_normalizedLargeJumpMeasure hd hα0 hα2 hκ
  obtain ⟨_, _, hlam_pos, _⟩ := largeJumpMass_bounds_of_one_le hd hα0 hα2 hκ hκ₀
  let lam := (largeJumpMeasure1 α κ).real univ
  let μ := normalizedLargeJumpMeasure α κ
  rw [prob_kineticPath_compoundPoisson_mem_phaseCube (largeJumpMeasure1 α κ) hlam_pos 1 z]
  let f : ℕ → ℝ := fun n ↦
    if n = 0 then (phaseCube 1 z).indicator (fun _ ↦ Real.exp (-lam)) 0
    else largeJumpCubeSeriesTerm α κ z n
  have hf_eq : (∑' n : ℕ,
      if n = 0 then (phaseCube 1 z).indicator (fun _ ↦ Real.exp (-lam)) 0
      else (lam ^ n * Real.exp (-lam) / (n.factorial : ℝ)) *
        ∫ s in Set.Icc (0 : Fin n → ℝ) 1, ∫ y : Fin n → Ed,
          ({y : Fin n → Ed | ∑ j, s j • y j ∈ Metric.closedBall (phasePos z) 1 ∧
              ∑ j, y j ∈ Metric.closedBall (phaseVel z) 1}).indicator (fun _ ↦ (1 : ℝ)) y
          ∂(Measure.pi fun _ ↦ (ENNReal.ofReal lam⁻¹) • largeJumpMeasure1 α κ)) =
      ∑' n : ℕ, f n := by
    refine tsum_congr fun n ↦ ?_
    by_cases hn0 : n = 0
    · simp [f, hn0]
    · simp [f, hn0, largeJumpCubeSeriesTerm_def, normalizedLargeJumpMeasure_def, lam]
  rw [hf_eq]
  have hf_nn : ∀ n : ℕ, 0 ≤ f n := by
    intro n
    dsimp [f]
    split_ifs
    · exact Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) 0
    · exact largeJumpCubeSeriesTerm_nonneg α κ z n
  have hf_dom : ∀ n : ℕ, f n ≤ (lam ^ n / (n.factorial : ℝ)) * Real.exp (-lam) := by
    intro n
    dsimp [f]
    split_ifs with hn0
    · subst hn0
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
      exact Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ (Real.exp_pos _).le)
    · rw [largeJumpCubeSeriesTerm_def]
      dsimp only
      have hvol1 : (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)).real
          (Set.Icc (0 : Fin n → ℝ) 1) = 1 := by
        have hpi : Set.Icc (0 : Fin n → ℝ) 1 = univ.pi fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1 := by
          ext u; simp [Pi.le_def]
        rw [measureReal_def, hpi, Measure.pi_pi, Real.volume_Icc]
        simp
      have hint_le1 : (∫ s in Set.Icc (0 : Fin n → ℝ) 1, ∫ y : Fin n → Ed,
          ({y : Fin n → Ed | ∑ j, s j • y j ∈ Metric.closedBall (phasePos z) 1 ∧
              ∑ j, y j ∈ Metric.closedBall (phaseVel z) 1}).indicator (fun _ ↦ (1 : ℝ)) y
          ∂(Measure.pi fun _ ↦ μ)) ≤ 1 := by
        let S12 : Set ((Fin n → ℝ) × (Fin n → Ed)) :=
          {q | ∑ j, q.1 j • q.2 j ∈ Metric.closedBall (phasePos z) 1 ∧
            ∑ j, q.2 j ∈ Metric.closedBall (phaseVel z) 1}
        have hS12 : MeasurableSet S12 :=
          ((Finset.measurable_fun_sum _ fun j _ ↦
            ((measurable_pi_apply j).comp measurable_fst).smul
              ((measurable_pi_apply j).comp measurable_snd))
              isClosed_closedBall.measurableSet).inter
            ((Finset.measurable_fun_sum _ fun j _ ↦
              (measurable_pi_apply j).comp measurable_snd) isClosed_closedBall.measurableSet)
        calc (∫ s in Set.Icc (0 : Fin n → ℝ) 1, ∫ y : Fin n → Ed,
              ({y : Fin n → Ed | (s, y) ∈ S12}).indicator (fun _ ↦ (1 : ℝ)) y
              ∂(Measure.pi fun _ ↦ μ))
            ≤ ∫ _s in Set.Icc (0 : Fin n → ℝ) 1, (1 : ℝ) := by
              refine setIntegral_mono_on (integrableOn_integral_indicator_pi μ hS12)
                (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc fun s _ ↦ ?_
              calc (∫ y : Fin n → Ed,
                    ({y : Fin n → Ed | (s, y) ∈ S12}).indicator (fun _ ↦ (1 : ℝ)) y
                    ∂(Measure.pi fun _ ↦ μ))
                  ≤ ∫ _ : Fin n → Ed, (1 : ℝ) ∂(Measure.pi fun _ ↦ μ) :=
                    integral_mono_of_nonneg
                      (ae_of_all _ fun y ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y)
                      (integrable_const 1)
                      (ae_of_all _ fun _ ↦
                        Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one))
                _ = 1 := by simp
          _ = 1 := by
              rw [MeasureTheory.volume_pi, setIntegral_const, smul_eq_mul, hvol1, mul_one]
      calc (lam ^ n * Real.exp (-lam) / (n.factorial : ℝ)) *
            ∫ s in Set.Icc (0 : Fin n → ℝ) 1, ∫ y : Fin n → Ed,
              ({y : Fin n → Ed | ∑ j, s j • y j ∈ Metric.closedBall (phasePos z) 1 ∧
                  ∑ j, y j ∈ Metric.closedBall (phaseVel z) 1}).indicator (fun _ ↦ (1 : ℝ)) y
              ∂(Measure.pi fun _ ↦ μ)
          ≤ (lam ^ n * Real.exp (-lam) / (n.factorial : ℝ)) * 1 :=
            mul_le_mul_of_nonneg_left hint_le1 (by positivity)
        _ = (lam ^ n / (n.factorial : ℝ)) * Real.exp (-lam) := by ring
  have hsum_f : Summable f :=
    Summable.of_nonneg_of_le hf_nn hf_dom
      ((Real.summable_pow_div_factorial lam).mul_right (Real.exp (-lam)))
  simpa [f] using hsum_f.le_tsum 2 fun k _ ↦ hf_nn k

private lemma ball_shift_subset_largeJump {w : Ed} (hw : 1 < ‖w‖) :
    let cw : Ed := (1 + 1 / (20 * ‖w‖)) • w
    ∀ y ∈ Metric.closedBall cw (1 / 40 : ℝ),
      y ∈ Metric.closedBall w (1 / 10 : ℝ) ∧ 1 < ‖y‖ ∧ ‖y‖ ≤ ‖w‖ + 1 := by
  intro cw y hy
  have hw_pos : 0 < ‖w‖ := by linarith
  have hw_ne : ‖w‖ ≠ 0 := hw_pos.ne'
  simp only [Metric.mem_closedBall, dist_eq_norm] at hy ⊢
  have hcw_sub : cw - w = (1 / (20 * ‖w‖)) • w := by
    dsimp [cw]; rw [add_smul, one_smul]; abel
  have hcw_sub_norm : ‖cw - w‖ = 1 / 20 := by
    rw [hcw_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    field_simp [hw_ne]
  have hcw_norm : ‖cw‖ = ‖w‖ + 1 / 20 := by
    dsimp [cw]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    field_simp [hw_ne]
  have hy_sub_w : ‖y - w‖ ≤ 1 / 10 := by
    calc ‖y - w‖ = ‖(y - cw) + (cw - w)‖ := by congr 1; abel
      _ ≤ ‖y - cw‖ + ‖cw - w‖ := norm_add_le _ _
      _ ≤ 1 / 40 + 1 / 20 := by linarith
      _ ≤ 1 / 10 := by norm_num
  have hy_gt1 : 1 < ‖y‖ := by
    have htri : ‖cw‖ ≤ ‖y‖ + ‖y - cw‖ := by
      calc ‖cw‖ = ‖y - (y - cw)‖ := by congr 1; abel
        _ ≤ ‖y‖ + ‖y - cw‖ := norm_sub_le _ _
    linarith
  have hy_le : ‖y‖ ≤ ‖w‖ + 1 := by
    have htri : ‖y‖ ≤ ‖w‖ + ‖y - w‖ := by
      calc ‖y‖ = ‖w + (y - w)‖ := by congr 1; abel
        _ ≤ ‖w‖ + ‖y - w‖ := norm_add_le _ _
    linarith
  exact ⟨hy_sub_w, hy_gt1, hy_le⟩

private lemma integral_y0_ball_ge (hd : 1 ≤ d) {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ) (hκ₀ : 1 ≤ hκ.κ₀)
    {v y₁ : Ed} (hw : 1 < ‖v - y₁‖) :
    let lam := (largeJumpMeasure1 α κ).real univ
    let μ := normalizedLargeJumpMeasure α κ
    ((1 / 40 : ℝ) ^ d * unitBallVol d) / (lam * (‖v - y₁‖ + 1) ^ ((d : ℝ) + α)) ≤
      ∫ y₀ : Ed,
        ({y₀ : Ed | y₀ + y₁ ∈ Metric.closedBall v (1 / 10 : ℝ)}).indicator
          (fun _ ↦ (1 : ℝ)) y₀ ∂μ := by
  dsimp only
  let lam := (largeJumpMeasure1 α κ).real univ
  obtain ⟨_, _, hlam_pos, _⟩ := largeJumpMass_bounds_of_one_le hd hα0 hα2 hκ hκ₀
  have hda_pos : 0 < (d : ℝ) + α := by positivity
  rw [integral_normalizedLargeJumpMeasure_eq hd hα0 hα2 hκ]
  let w := v - y₁
  let cw : Ed := (1 + 1 / (20 * ‖w‖)) • w
  let Bw := Metric.closedBall cw (1 / 40 : ℝ)
  let c_low : ℝ := (1 / lam) * (‖w‖ + 1) ^ (-((d : ℝ) + α))
  have hdom : ∀ y₀ : Ed,
      c_low * Bw.indicator (fun _ ↦ (1 : ℝ)) y₀ ≤
        jumpProbDensity α κ lam y₀ *
          ({y₀ : Ed | y₀ + y₁ ∈ Metric.closedBall v (1 / 10 : ℝ)}).indicator
            (fun _ ↦ (1 : ℝ)) y₀ := by
    intro y₀
    by_cases hy₀ : y₀ ∈ Bw
    · obtain ⟨hball, hy1, hyle⟩ := ball_shift_subset_largeJump hw y₀ hy₀
      have hy_mem : y₀ ∈ {u : Ed | u + y₁ ∈ Metric.closedBall v (1 / 10 : ℝ)} := by
        simp only [mem_ofPred_eq, Metric.mem_closedBall, dist_eq_norm] at hball ⊢
        have heq : y₀ + y₁ - v = y₀ - w := by dsimp [w]; abel
        rw [heq]; exact hball
      rw [Set.indicator_of_mem hy₀, mul_one, Set.indicator_of_mem hy_mem, mul_one]
      have hrpow : (‖w‖ + 1) ^ (-((d : ℝ) + α)) ≤ ‖y₀‖ ^ (-((d : ℝ) + α)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hyle (by linarith)
      calc c_low
          ≤ (1 / lam) * ‖y₀‖ ^ (-((d : ℝ) + α)) :=
            mul_le_mul_of_nonneg_left hrpow (by positivity)
        _ ≤ jumpProbDensity α κ lam y₀ := jumpProbDensity_ge hκ hκ₀ hlam_pos hy1
    · rw [Set.indicator_of_notMem hy₀, mul_zero]
      exact mul_nonneg (jumpProbDensity_nonneg hκ hlam_pos y₀)
        (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y₀)
  have hint_low : Integrable (fun y₀ : Ed ↦ c_low * Bw.indicator (fun _ ↦ (1 : ℝ)) y₀) volume :=
    ((integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator
      measurableSet_closedBall).const_mul c_low
  let A₀ : Set Ed := {y₀ : Ed | y₀ + y₁ ∈ Metric.closedBall v (1 / 10 : ℝ)}
  have hA₀_eq : A₀ = Metric.closedBall w (1 / 10 : ℝ) := by
    ext y₀
    simp only [A₀, w, mem_ofPred_eq, Metric.mem_closedBall, dist_eq_norm]
    have heq : y₀ + y₁ - v = y₀ - (v - y₁) := by abel
    rw [heq]
  have hint_high : Integrable (fun y₀ : Ed ↦
      jumpProbDensity α κ lam y₀ * A₀.indicator (fun _ ↦ (1 : ℝ)) y₀) volume := by
    let C_hi : ℝ := hκ.κ₁ / lam
    have h_hi : Integrable (fun y₀ : Ed ↦ C_hi * A₀.indicator (fun _ ↦ (1 : ℝ)) y₀) volume := by
      rw [hA₀_eq]
      exact ((integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator
        measurableSet_closedBall).const_mul C_hi
    have hA₀_meas : MeasurableSet A₀ := by rw [hA₀_eq]; exact measurableSet_closedBall
    refine h_hi.mono'
      ((measurable_jumpProbDensity α hκ lam).mul
        (measurable_const.indicator hA₀_meas)).aestronglyMeasurable
      (ae_of_all _ fun y₀ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (jumpProbDensity_nonneg hκ hlam_pos y₀)
      (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y₀))]
    by_cases hyA : y₀ ∈ A₀
    · rw [Set.indicator_of_mem hyA, mul_one, mul_one]
      by_cases hy1 : 1 < ‖y₀‖
      · have hrpow : ‖y₀‖ ^ (-((d : ℝ) + α)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hy1.le (by linarith)
        calc jumpProbDensity α κ lam y₀
            ≤ (hκ.κ₁ / lam) * ‖y₀‖ ^ (-((d : ℝ) + α)) := jumpProbDensity_le hκ hlam_pos y₀
          _ ≤ (hκ.κ₁ / lam) * 1 :=
              mul_le_mul_of_nonneg_left hrpow
                (div_nonneg (hκ.κ₀_pos.le.trans hκ.κ₀_le_κ₁) hlam_pos.le)
          _ = C_hi := mul_one _
      · have hd0 : jumpProbDensity α κ lam y₀ = 0 := by
          rw [jumpProbDensity_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hy1
        rw [hd0]
        exact div_nonneg (hκ.κ₀_pos.le.trans hκ.κ₀_le_κ₁) hlam_pos.le
    · rw [Set.indicator_of_notMem hyA, mul_zero, mul_zero]
  calc ((1 / 40 : ℝ) ^ d * unitBallVol d) / (lam * (‖w‖ + 1) ^ ((d : ℝ) + α))
      = c_low * ((1 / 40 : ℝ) ^ d * unitBallVol d) := by
          dsimp [c_low]
          rw [Real.rpow_neg (by linarith [norm_nonneg w]), inv_eq_one_div]
          ring
    _ = ∫ y₀ : Ed, c_low * Bw.indicator (fun _ ↦ (1 : ℝ)) y₀ := by
          rw [integral_const_mul, integral_indicator measurableSet_closedBall, setIntegral_const,
            smul_eq_mul, mul_one, volume_real_closedBall cw (by norm_num)]
    _ ≤ ∫ y₀ : Ed, jumpProbDensity α κ lam y₀ * A₀.indicator (fun _ ↦ (1 : ℝ)) y₀ :=
          integral_mono hint_low hint_high hdom

private lemma integral_y1_shear_ge (hd : 1 ≤ d) {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ) (hκ₀ : 1 ≤ hκ.κ₀)
    (z : PhaseSpace d) {s₀ s₁ : ℝ} (hs_lo : 1 / 3 < |s₁ - s₀|) (hs_hi : |s₁ - s₀| < 2 / 5) :
    let lam := (largeJumpMeasure1 α κ).real univ
    let μ := normalizedLargeJumpMeasure α κ
    ((1 / 4 : ℝ) * (3 : ℝ) ^ (-((d : ℝ) + α)) * unitBallVol d / lam) *
        (‖transportShear s₀ z‖ + 1) ^ (-((d : ℝ) + α)) ≤
      ∫ y₁ : Ed,
        ({y₁ : Ed | (s₁ - s₀) • y₁ ∈ Metric.closedBall (transportShear s₀ z) (9 / 10 : ℝ)} ∩
          {y₁ : Ed | 1 < ‖phaseVel z - y₁‖}).indicator (fun _ ↦ (1 : ℝ)) y₁ ∂μ := by
  dsimp only
  let lam := (largeJumpMeasure1 α κ).real univ
  obtain ⟨_, _, hlam_pos, _⟩ := largeJumpMass_bounds_of_one_le hd hα0 hα2 hκ hκ₀
  have hda_pos : 0 < (d : ℝ) + α := by positivity
  have hvol_pos := unitBallVol_pos hd
  rw [integral_normalizedLargeJumpMeasure_eq hd hα0 hα2 hκ]
  let c := s₁ - s₀
  have hc_ne : c ≠ 0 := by
    intro h0; dsimp [c] at h0; rw [h0, abs_zero] at hs_lo; linarith
  let u := transportShear s₀ z
  let A₁ : Set Ed := {y₁ : Ed | c • y₁ ∈ Metric.closedBall u (9 / 10 : ℝ)}
  have hA₁_eq : A₁ = Metric.closedBall (c⁻¹ • u) ((9 / 10 : ℝ) / |c|) := by
    simpa [A₁] using preimage_smul_add_closedBall hc_ne 0 u (9 / 10 : ℝ)
  have hA₁_meas : MeasurableSet A₁ := by rw [hA₁_eq]; exact measurableSet_closedBall
  let E_good : Set Ed := A₁ ∩ ({y₁ : Ed | 1 < ‖phaseVel z - y₁‖} ∩ {y₁ : Ed | 1 < ‖y₁‖})
  have hE_good_meas : MeasurableSet E_good :=
    hA₁_meas.inter ((isOpen_lt continuous_const
      (continuous_norm.comp (continuous_const.sub continuous_id))).measurableSet.inter
      (isOpen_lt continuous_const continuous_norm).measurableSet)
  let A_full : Set Ed := A₁ ∩ {y₁ : Ed | 1 < ‖phaseVel z - y₁‖}
  have hA_full_meas : MeasurableSet A_full :=
    hA₁_meas.inter (isOpen_lt continuous_const
      (continuous_norm.comp (continuous_const.sub continuous_id))).measurableSet
  let c_low : ℝ := (1 / lam) * (3 : ℝ) ^ (-((d : ℝ) + α)) * (‖u‖ + 1) ^ (-((d : ℝ) + α))
  have hdom : ∀ y₁ : Ed,
      c_low * E_good.indicator (fun _ ↦ (1 : ℝ)) y₁ ≤
        jumpProbDensity α κ lam y₁ * A_full.indicator (fun _ ↦ (1 : ℝ)) y₁ := by
    intro y₁
    by_cases hy : y₁ ∈ E_good
    · have hy_full : y₁ ∈ A_full := ⟨hy.1, hy.2.1⟩
      rw [Set.indicator_of_mem hy, mul_one, Set.indicator_of_mem hy_full, mul_one]
      have hcy : ‖c • y₁ - u‖ ≤ 9 / 10 := by
        simpa [A₁, Metric.mem_closedBall, dist_eq_norm] using hy.1
      have hcy_norm : |c| * ‖y₁‖ ≤ ‖u‖ + 1 := by
        have htri : ‖c • y₁‖ ≤ ‖u‖ + ‖c • y₁ - u‖ := by
          calc ‖c • y₁‖ = ‖u + (c • y₁ - u)‖ := by congr 1; abel
            _ ≤ ‖u‖ + ‖c • y₁ - u‖ := norm_add_le _ _
        rw [norm_smul, Real.norm_eq_abs] at htri
        linarith
      have hy_le : ‖y₁‖ ≤ 3 * (‖u‖ + 1) := by
        have h1 : (1 / 3 : ℝ) * ‖y₁‖ ≤ |c| * ‖y₁‖ :=
          mul_le_mul_of_nonneg_right hs_lo.le (norm_nonneg y₁)
        linarith
      have hrpow : (3 : ℝ) ^ (-((d : ℝ) + α)) * (‖u‖ + 1) ^ (-((d : ℝ) + α)) ≤
          ‖y₁‖ ^ (-((d : ℝ) + α)) := by
        have hmul : (3 * (‖u‖ + 1)) ^ (-((d : ℝ) + α)) =
            (3 : ℝ) ^ (-((d : ℝ) + α)) * (‖u‖ + 1) ^ (-((d : ℝ) + α)) :=
          Real.mul_rpow (by norm_num) (by linarith [norm_nonneg u])
        rw [← hmul]
        exact Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans hy.2.2) hy_le (by linarith)
      calc c_low
          ≤ (1 / lam) * ‖y₁‖ ^ (-((d : ℝ) + α)) := by
            dsimp [c_low]; rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left hrpow (by positivity)
        _ ≤ jumpProbDensity α κ lam y₁ := jumpProbDensity_ge hκ hκ₀ hlam_pos hy.2.2
    · rw [Set.indicator_of_notMem hy, mul_zero]
      exact mul_nonneg (jumpProbDensity_nonneg hκ hlam_pos y₁)
        (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y₁)
  have hint_low : Integrable (fun y₁ : Ed ↦ c_low * E_good.indicator (fun _ ↦ (1 : ℝ)) y₁)
      volume := by
    have hint_A₁ : Integrable (A₁.indicator (fun _ ↦ (1 : ℝ))) volume := by
      rw [hA₁_eq]
      exact (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator
        measurableSet_closedBall
    refine (hint_A₁.mono' (measurable_const.indicator hE_good_meas).aestronglyMeasurable
      (ae_of_all _ fun y₁ ↦ ?_)).const_mul c_low
    rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y₁)]
    by_cases hy : y₁ ∈ E_good
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy.1]
    · rw [Set.indicator_of_notMem hy]
      exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y₁
  have hint_high : Integrable (fun y₁ : Ed ↦
      jumpProbDensity α κ lam y₁ * A_full.indicator (fun _ ↦ (1 : ℝ)) y₁) volume := by
    let C_hi : ℝ := hκ.κ₁ / lam
    have h_hi : Integrable (fun y₁ : Ed ↦ C_hi * A₁.indicator (fun _ ↦ (1 : ℝ)) y₁) volume := by
      rw [hA₁_eq]
      exact ((integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator
        measurableSet_closedBall).const_mul C_hi
    refine h_hi.mono'
      ((measurable_jumpProbDensity α hκ lam).mul
        (measurable_const.indicator hA_full_meas)).aestronglyMeasurable
      (ae_of_all _ fun y₁ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (jumpProbDensity_nonneg hκ hlam_pos y₁)
      (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y₁))]
    by_cases hyf : y₁ ∈ A_full
    · rw [Set.indicator_of_mem hyf, mul_one, Set.indicator_of_mem hyf.1, mul_one]
      by_cases hy1 : 1 < ‖y₁‖
      · have hrpow : ‖y₁‖ ^ (-((d : ℝ) + α)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hy1.le (by linarith)
        calc jumpProbDensity α κ lam y₁
            ≤ (hκ.κ₁ / lam) * ‖y₁‖ ^ (-((d : ℝ) + α)) := jumpProbDensity_le hκ hlam_pos y₁
          _ ≤ (hκ.κ₁ / lam) * 1 :=
              mul_le_mul_of_nonneg_left hrpow
                (div_nonneg (hκ.κ₀_pos.le.trans hκ.κ₀_le_κ₁) hlam_pos.le)
          _ = C_hi := mul_one _
      · have hd0' : jumpProbDensity α κ lam y₁ = 0 := by
          rw [jumpProbDensity_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hy1
        rw [hd0']
        exact div_nonneg (hκ.κ₀_pos.le.trans hκ.κ₀_le_κ₁) hlam_pos.le
    · rw [Set.indicator_of_notMem hyf, mul_zero]
      exact mul_nonneg (div_nonneg (hκ.κ₀_pos.le.trans hκ.κ₀_le_κ₁) hlam_pos.le)
        (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y₁)
  have hvol_good : (1 / 4 : ℝ) * unitBallVol d ≤
      ∫ y₁ : Ed, E_good.indicator (fun _ ↦ (1 : ℝ)) y₁ := by
    have hpt_ind : ∀ y₁ : Ed,
        A₁.indicator (fun _ ↦ (1 : ℝ)) y₁ ≤
          E_good.indicator (fun _ ↦ (1 : ℝ)) y₁ +
            (Metric.closedBall (phaseVel z) 1).indicator (fun _ ↦ (1 : ℝ)) y₁ +
            (Metric.closedBall (0 : Ed) 1).indicator (fun _ ↦ (1 : ℝ)) y₁ := by
      intro y₁
      have hnn_E : 0 ≤ E_good.indicator (fun _ ↦ (1 : ℝ)) y₁ :=
        Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y₁
      have hnn_Bv : 0 ≤ (Metric.closedBall (phaseVel z) 1).indicator (fun _ ↦ (1 : ℝ)) y₁ :=
        Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y₁
      have hnn_B0 : 0 ≤ (Metric.closedBall (0 : Ed) 1).indicator (fun _ ↦ (1 : ℝ)) y₁ :=
        Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y₁
      by_cases hyA : y₁ ∈ A₁
      · rw [Set.indicator_of_mem hyA]
        by_cases hv1 : 1 < ‖phaseVel z - y₁‖
        · by_cases hy1 : 1 < ‖y₁‖
          · have hg : y₁ ∈ E_good := ⟨hyA, hv1, hy1⟩
            rw [Set.indicator_of_mem hg]
            linarith
          · push Not at hy1
            have hb0 : y₁ ∈ Metric.closedBall (0 : Ed) 1 := by
              simpa [Metric.mem_closedBall, dist_eq_norm] using hy1
            rw [Set.indicator_of_mem hb0]
            linarith
        · push Not at hv1
          have hbv : y₁ ∈ Metric.closedBall (phaseVel z) 1 := by
            simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hv1
          rw [Set.indicator_of_mem hbv]
          linarith
      · rw [Set.indicator_of_notMem hyA]
        linarith
    have hint_A₁ : Integrable (A₁.indicator (fun _ ↦ (1 : ℝ))) volume := by
      rw [hA₁_eq]
      exact (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator
        measurableSet_closedBall
    have hint_E : Integrable (E_good.indicator (fun _ ↦ (1 : ℝ))) volume := by
      refine hint_A₁.mono' (measurable_const.indicator hE_good_meas).aestronglyMeasurable
        (ae_of_all _ fun y₁ ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y₁)]
      by_cases hy : y₁ ∈ E_good
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy.1]
      · rw [Set.indicator_of_notMem hy]
        exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y₁
    have hint_Bv : Integrable ((Metric.closedBall (phaseVel z) 1).indicator (fun _ ↦ (1 : ℝ)))
        volume :=
      (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator
        measurableSet_closedBall
    have hint_B0 : Integrable ((Metric.closedBall (0 : Ed) 1).indicator (fun _ ↦ (1 : ℝ)))
        volume :=
      (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator
        measurableSet_closedBall
    have hsum_int : ∫ y₁ : Ed, A₁.indicator (fun _ ↦ (1 : ℝ)) y₁ ≤
        (∫ y₁ : Ed, E_good.indicator (fun _ ↦ (1 : ℝ)) y₁) + unitBallVol d + unitBallVol d := by
      calc ∫ y₁ : Ed, A₁.indicator (fun _ ↦ (1 : ℝ)) y₁
          ≤ ∫ y₁ : Ed, (E_good.indicator (fun _ ↦ (1 : ℝ)) y₁ +
              (Metric.closedBall (phaseVel z) 1).indicator (fun _ ↦ (1 : ℝ)) y₁ +
              (Metric.closedBall (0 : Ed) 1).indicator (fun _ ↦ (1 : ℝ)) y₁) :=
            integral_mono hint_A₁ ((hint_E.add hint_Bv).add hint_B0) hpt_ind
        _ = (∫ y₁ : Ed, E_good.indicator (fun _ ↦ (1 : ℝ)) y₁) +
              (∫ y₁ : Ed, (Metric.closedBall (phaseVel z) 1).indicator (fun _ ↦ (1 : ℝ)) y₁) +
              ∫ y₁ : Ed, (Metric.closedBall (0 : Ed) 1).indicator (fun _ ↦ (1 : ℝ)) y₁ := by
            have hint_EBv : Integrable (fun y₁ : Ed ↦
                E_good.indicator (fun _ ↦ (1 : ℝ)) y₁ +
                  (Metric.closedBall (phaseVel z) 1).indicator (fun _ ↦ (1 : ℝ)) y₁) volume :=
              hint_E.add hint_Bv
            rw [integral_add hint_EBv hint_B0, integral_add hint_E hint_Bv]
        _ = (∫ y₁ : Ed, E_good.indicator (fun _ ↦ (1 : ℝ)) y₁) +
              unitBallVol d + unitBallVol d := by
            simp [integral_indicator measurableSet_closedBall,
              volume_real_closedBall _ zero_le_one]
    have hA₁_eval : ∫ y₁ : Ed, A₁.indicator (fun _ ↦ (1 : ℝ)) y₁ =
        ((9 / 10 : ℝ) / |c|) ^ d * unitBallVol d := by
      rw [hA₁_eq, integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul,
        mul_one, volume_real_closedBall _ (by positivity)]
    have hpow_ge : (9 / 4 : ℝ) ≤ ((9 / 10 : ℝ) / |c|) ^ d := by
      have hc_pos : 0 < |c| := by linarith
      have hdiv : (9 / 4 : ℝ) ≤ (9 / 10 : ℝ) / |c| := by
        rw [le_div_iff₀ hc_pos]; linarith
      calc (9 / 4 : ℝ) = (9 / 4 : ℝ) ^ (1 : ℕ) := (pow_one _).symm
        _ ≤ (9 / 4 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hd
        _ ≤ ((9 / 10 : ℝ) / |c|) ^ d := pow_le_pow_left₀ (by norm_num) hdiv d
    have hA₁_ge : (9 / 4 : ℝ) * unitBallVol d ≤
        ∫ y₁ : Ed, A₁.indicator (fun _ ↦ (1 : ℝ)) y₁ := by
      rw [hA₁_eval]; exact mul_le_mul_of_nonneg_right hpow_ge hvol_pos.le
    linarith
  calc ((1 / 4 : ℝ) * (3 : ℝ) ^ (-((d : ℝ) + α)) * unitBallVol d / lam) *
          (‖u‖ + 1) ^ (-((d : ℝ) + α))
      = c_low * ((1 / 4 : ℝ) * unitBallVol d) := by dsimp [c_low]; ring
    _ ≤ c_low * ∫ y₁ : Ed, E_good.indicator (fun _ ↦ (1 : ℝ)) y₁ :=
          mul_le_mul_of_nonneg_left hvol_good (by dsimp [c_low]; positivity)
    _ = ∫ y₁ : Ed, c_low * E_good.indicator (fun _ ↦ (1 : ℝ)) y₁ := (integral_const_mul _ _).symm
    _ ≤ ∫ y₁ : Ed, jumpProbDensity α κ lam y₁ * A_full.indicator (fun _ ↦ (1 : ℝ)) y₁ :=
          integral_mono hint_low hint_high hdom

private lemma time_gap_integral_ge {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Icc (0 : ℝ) 1) :
    (1 / 15 : ℝ) ≤
      ∫ s₁ in Set.Icc (0 : ℝ) 1,
        ({s₁ : ℝ | 1 / 3 < |s₁ - s₀|} ∩ {s₁ : ℝ | |s₁ - s₀| < 2 / 5}).indicator
          (fun _ ↦ (1 : ℝ)) s₁ := by
  let T : Set ℝ := {s₁ : ℝ | 1 / 3 < |s₁ - s₀|} ∩ {s₁ : ℝ | |s₁ - s₀| < 2 / 5}
  have hT_meas : MeasurableSet T :=
    (isOpen_lt continuous_const (continuous_id.sub continuous_const).abs).measurableSet.inter
      (isOpen_lt (continuous_id.sub continuous_const).abs continuous_const).measurableSet
  have hint_T : IntegrableOn (T.indicator (fun _ ↦ (1 : ℝ))) (Set.Icc (0 : ℝ) 1) := by
    refine (integrableOn_const measure_Icc_lt_top.ne (C := 1)).mono'
      (measurable_const.indicator hT_meas).aestronglyMeasurable.restrict
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)]
    exact Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one)
  by_cases hhalf : s₀ ≤ 1 / 2
  · let J := Set.Ioo (s₀ + 1 / 3) (s₀ + 2 / 5)
    have hJ_sub_Icc : J ⊆ Set.Icc (0 : ℝ) 1 := fun x hx ↦
      ⟨by linarith [hs₀.1, hx.1], by linarith [hhalf, hx.2]⟩
    have hJ_sub_T : J ⊆ T := fun x hx ↦ by
      dsimp [T]
      simp only [mem_inter_iff, mem_ofPred_eq]
      rw [abs_of_pos (by linarith [hx.1])]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hvol_J : (volume : Measure ℝ).real J = 1 / 15 := by
      dsimp [J]
      rw [measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
      ring
    calc (1 / 15 : ℝ)
        = ∫ x in Set.Icc (0 : ℝ) 1, J.indicator (fun _ ↦ (1 : ℝ)) x := by
            rw [setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.2 hJ_sub_Icc,
              setIntegral_const, smul_eq_mul, mul_one, hvol_J]
      _ ≤ ∫ x in Set.Icc (0 : ℝ) 1, T.indicator (fun _ ↦ (1 : ℝ)) x := by
            refine setIntegral_mono_on
              ((integrableOn_const measure_Icc_lt_top.ne (C := 1)).mono'
                (measurable_const.indicator measurableSet_Ioo).aestronglyMeasurable.restrict
                (ae_of_all _ fun x ↦ by
                  rw [Real.norm_eq_abs,
                    abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)]
                  exact Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one)))
              hint_T measurableSet_Icc fun x _ ↦ by
                by_cases hx : x ∈ J
                · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hJ_sub_T hx)]
                · rw [Set.indicator_of_notMem hx]
                  exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
  · push Not at hhalf
    let J := Set.Ioo (s₀ - 2 / 5) (s₀ - 1 / 3)
    have hJ_sub_Icc : J ⊆ Set.Icc (0 : ℝ) 1 := fun x hx ↦
      ⟨by linarith [hhalf, hx.1], by linarith [hs₀.2, hx.2]⟩
    have hJ_sub_T : J ⊆ T := fun x hx ↦ by
      dsimp [T]
      simp only [mem_inter_iff, mem_ofPred_eq]
      rw [abs_of_neg (by linarith [hx.2])]
      exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hvol_J : (volume : Measure ℝ).real J = 1 / 15 := by
      dsimp [J]
      rw [measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
      ring
    calc (1 / 15 : ℝ)
        = ∫ x in Set.Icc (0 : ℝ) 1, J.indicator (fun _ ↦ (1 : ℝ)) x := by
            rw [setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.2 hJ_sub_Icc,
              setIntegral_const, smul_eq_mul, mul_one, hvol_J]
      _ ≤ ∫ x in Set.Icc (0 : ℝ) 1, T.indicator (fun _ ↦ (1 : ℝ)) x := by
            refine setIntegral_mono_on
              ((integrableOn_const measure_Icc_lt_top.ne (C := 1)).mono'
                (measurable_const.indicator measurableSet_Ioo).aestronglyMeasurable.restrict
                (ae_of_all _ fun x ↦ by
                  rw [Real.norm_eq_abs,
                    abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)]
                  exact Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one)))
              hint_T measurableSet_Icc fun x _ ↦ by
                by_cases hx : x ∈ J
                · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hJ_sub_T hx)]
                · rw [Set.indicator_of_notMem hx]
                  exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x

/-- **Lemma 2.3 Lower Bound** in integral form: under `(1.7)`
with $\kappa_0 \ge 1$, $\mathbb{P}(Z_1^{(1)} \in Q_1(z))$ dominates
$C_0 \frac{e^{-c_0 \kappa_1}}{(\|z\| + 1)^{d + \alpha}}
\int_0^1 (\|\Gamma_s z\| + 1)^{-(d + \alpha)} ds$. -/
theorem prob_largeJump_mem_phaseCube_ge (hd : 1 ≤ d) {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ), 1 ≤ hκ.κ₀ →
      ∀ z : PhaseSpace d,
        C₀ * (Real.exp (-cZero d α * hκ.κ₁) / (‖z‖ + 1) ^ ((d : ℝ) + α)) *
          (∫ s in (0 : ℝ)..1, (‖transportShear s z‖ + 1) ^ (-((d : ℝ) + α))) ≤
          (compoundPoissonLaw (largeJumpMeasure1 α κ)).real
            {ω | kineticPath (fun s ↦ compoundPoissonPath s ω) 1 ∈ phaseCube 1 z} := by
  let C₀ : ℝ := (1 / 120 : ℝ) * (1 / 40 : ℝ) ^ d * (21 : ℝ) ^ (-((d : ℝ) + α)) *
    (unitBallVol d) ^ 2
  have hvol_pos := unitBallVol_pos hd
  have hC₀_pos : 0 < C₀ := by dsimp [C₀]; positivity
  refine ⟨C₀, hC₀_pos, fun {κ} hκ hκ₀ z ↦ ?_⟩
  refine le_trans ?_ (largeJumpCubeSeriesTerm_two_le_prob hd hα0 hα2 hκ hκ₀ z)
  rw [largeJumpCubeSeriesTerm_def]
  dsimp only
  let lam := (largeJumpMeasure1 α κ).real univ
  let μ := normalizedLargeJumpMeasure α κ
  let _ := isProbabilityMeasure_normalizedLargeJumpMeasure hd hα0 hα2 hκ
  obtain ⟨_, hlam_le, hlam_pos, _⟩ := largeJumpMass_bounds_of_one_le hd hα0 hα2 hκ hκ₀
  have hda_pos : 0 < (d : ℝ) + α := by positivity
  let T_s : Set (Fin 2 → ℝ) := {s | 1 / 3 < |s 1 - s 0|} ∩ {s | |s 1 - s 0| < 2 / 5}
  have hT_s_meas : MeasurableSet T_s :=
    (isOpen_lt continuous_const
      ((continuous_apply 1).sub (continuous_apply 0)).abs).measurableSet.inter
      (isOpen_lt ((continuous_apply 1).sub (continuous_apply 0)).abs
        continuous_const).measurableSet
  let K_inner : ℝ := ((1 / 4 : ℝ) * (1 / 40 : ℝ) ^ d * (21 : ℝ) ^ (-((d : ℝ) + α)) *
    (unitBallVol d) ^ 2) / (lam ^ 2 * (‖z‖ + 1) ^ ((d : ℝ) + α))
  have hinner_ge : ∀ s ∈ Set.Icc (0 : Fin 2 → ℝ) 1,
      K_inner * T_s.indicator (fun _ ↦ (1 : ℝ)) s *
        (‖transportShear (s 0) z‖ + 1) ^ (-((d : ℝ) + α)) ≤
        ∫ y : Fin 2 → Ed,
          ({y : Fin 2 → Ed |
            ∑ j, s j • y j ∈ Metric.closedBall (phasePos z) 1 ∧
            ∑ j, y j ∈ Metric.closedBall (phaseVel z) 1}).indicator (fun _ ↦ (1 : ℝ)) y
          ∂(Measure.pi fun _ ↦ μ) := by
    intro s hs
    by_cases hsT : s ∈ T_s
    · rw [Set.indicator_of_mem hsT, mul_one]
      let e0 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 ↦ Ed) 0
      let e1 := MeasurableEquiv.funUnique (Fin 1) Ed
      have he1_mp : MeasurePreserving e1.symm μ (Measure.pi fun _ : Fin 1 ↦ μ) :=
        (measurePreserving_funUnique μ (Fin 1)).symm
      let F : (Fin 2 → Ed) → ℝ :=
        ({y : Fin 2 → Ed |
          ∑ j, s j • y j ∈ Metric.closedBall (phasePos z) 1 ∧
          ∑ j, y j ∈ Metric.closedBall (phaseVel z) 1}).indicator (fun _ ↦ (1 : ℝ))
      have hF_meas : Measurable F :=
        measurable_const.indicator
          (((Finset.measurable_fun_sum _ fun j _ ↦
            (measurable_pi_apply j).const_smul (s j)) isClosed_closedBall.measurableSet).inter
            ((Finset.measurable_fun_sum _ fun j _ ↦
              measurable_pi_apply j) isClosed_closedBall.measurableSet))
      have hF_bdd : ∃ C : ℝ, ∀ y, |F y| ≤ C := ⟨1, fun y ↦ by
        dsimp [F]
        rw [abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y)]
        exact Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one)⟩
      change _ ≤ ∫ y : Fin 2 → Ed, F y ∂(Measure.pi fun _ ↦ μ)
      rw [integral_pi_split_coord μ 0 hF_meas hF_bdd,
        ← he1_mp.integral_comp e1.symm.measurableEmbedding]
      let A_y1 : Set Ed :=
        {y₁ : Ed | (s 1 - s 0) • y₁ ∈ Metric.closedBall (transportShear (s 0) z) (9 / 10 : ℝ)} ∩
          {y₁ : Ed | 1 < ‖phaseVel z - y₁‖}
      have hA_y1_meas : MeasurableSet A_y1 :=
        ((measurable_id.const_smul (s 1 - s 0)) measurableSet_closedBall).inter
          (isOpen_lt continuous_const
            (continuous_norm.comp (continuous_const.sub continuous_id))).measurableSet
      let c_y0 : ℝ := ((1 / 40 : ℝ) ^ d * (7 : ℝ) ^ (-((d : ℝ) + α)) * unitBallVol d) /
        (lam * (‖z‖ + 1) ^ ((d : ℝ) + α))
      have hs00 : 0 ≤ s 0 := hs.1 0
      have hs01 : s 0 ≤ 1 := hs.2 0
      have hs0_mem : s 0 ∈ Set.Icc (0 : ℝ) 1 := ⟨hs00, hs01⟩
      have hpt_y1 : ∀ y₁ : Ed,
          c_y0 * A_y1.indicator (fun _ ↦ (1 : ℝ)) y₁ ≤
            ∫ y₀ : Ed, F (e0.symm (y₀, e1.symm y₁)) ∂μ := by
        intro y₁
        by_cases hy₁ : y₁ ∈ A_y1
        · rw [Set.indicator_of_mem hy₁, mul_one]
          have hv_y1_le : ‖phaseVel z - y₁‖ + 1 ≤ 7 * (‖z‖ + 1) := by
            have hsh_norm : ‖transportShear (s 0) z‖ ≤ 2 * ‖z‖ :=
              norm_transportShear_le hs0_mem z
            have hcy1 : ‖(s 1 - s 0) • y₁ - transportShear (s 0) z‖ ≤ 9 / 10 := by
              simpa [Metric.mem_closedBall, dist_eq_norm] using hy₁.1
            have htri1 : |s 1 - s 0| * ‖y₁‖ ≤ 2 * ‖z‖ + 9 / 10 := by
              have ht : ‖(s 1 - s 0) • y₁‖ ≤
                  ‖transportShear (s 0) z‖ + ‖(s 1 - s 0) • y₁ - transportShear (s 0) z‖ := by
                calc ‖(s 1 - s 0) • y₁‖
                    = ‖transportShear (s 0) z +
                        ((s 1 - s 0) • y₁ - transportShear (s 0) z)‖ := by congr 1; abel
                  _ ≤ _ := norm_add_le _ _
              rw [norm_smul, Real.norm_eq_abs] at ht
              linarith
            have hy1_norm : ‖y₁‖ ≤ 6 * ‖z‖ + 3 := by
              have h13 : (1 / 3 : ℝ) * ‖y₁‖ ≤ |s 1 - s 0| * ‖y₁‖ :=
                mul_le_mul_of_nonneg_right hsT.1.le (norm_nonneg y₁)
              linarith
            have htri2 : ‖phaseVel z - y₁‖ ≤ ‖phaseVel z‖ + ‖y₁‖ := norm_sub_le _ _
            linarith [norm_phaseVel_le z]
          have hrpow_7 : (7 : ℝ) ^ (-((d : ℝ) + α)) / (‖z‖ + 1) ^ ((d : ℝ) + α) ≤
              1 / (‖phaseVel z - y₁‖ + 1) ^ ((d : ℝ) + α) := by
            have h1 : (‖phaseVel z - y₁‖ + 1) ^ ((d : ℝ) + α) ≤
                (7 : ℝ) ^ ((d : ℝ) + α) * (‖z‖ + 1) ^ ((d : ℝ) + α) := by
              rw [← Real.mul_rpow (by norm_num) (by linarith [norm_nonneg z])]
              exact Real.rpow_le_rpow (by positivity) hv_y1_le hda_pos.le
            rw [Real.rpow_neg (by norm_num), inv_eq_one_div, div_div]
            exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by positivity) _) h1
          have hsub_y0 : ∀ y₀ : Ed,
              ({y₀ : Ed | y₀ + y₁ ∈ Metric.closedBall (phaseVel z) (1 / 10 : ℝ)}).indicator
                (fun _ ↦ (1 : ℝ)) y₀ ≤ F (e0.symm (y₀, e1.symm y₁)) := by
            intro y₀
            by_cases hy₀ : y₀ + y₁ ∈ Metric.closedBall (phaseVel z) (1 / 10 : ℝ)
            · have hy₀' : y₀ ∈ {u : Ed | u + y₁ ∈ Metric.closedBall (phaseVel z) (1 / 10 : ℝ)} :=
                hy₀
              have hF_mem : e0.symm (y₀, e1.symm y₁) ∈ {y : Fin 2 → Ed |
                  ∑ j, s j • y j ∈ Metric.closedBall (phasePos z) 1 ∧
                  ∑ j, y j ∈ Metric.closedBall (phaseVel z) 1} := by
                have hsum1 : ∑ j : Fin 2, s j • (e0.symm (y₀, e1.symm y₁)) j =
                    (s 0) • y₀ + (s 1) • y₁ := by
                  rw [Fin.sum_univ_two]; simp [e0, e1]
                have hsum2 : ∑ j : Fin 2, (e0.symm (y₀, e1.symm y₁)) j = y₀ + y₁ := by
                  rw [Fin.sum_univ_two]; simp [e0, e1]
                simp only [mem_ofPred_eq, hsum1, hsum2, Metric.mem_closedBall, dist_eq_norm]
                simp only [Metric.mem_closedBall, dist_eq_norm] at hy₀
                have hcy1 := hy₁.1
                simp only [mem_ofPred_eq, Metric.mem_closedBall, dist_eq_norm,
                  transportShear_def] at hcy1
                refine ⟨?_, by linarith⟩
                have hvec : ((s 0) • y₀ + (s 1) • y₁) - phasePos z =
                    (s 0) • (y₀ + y₁ - phaseVel z) +
                      ((s 1 - s 0) • y₁ - (phasePos z - (s 0) • phaseVel z)) := by
                  simp only [smul_sub, sub_smul, smul_add]; abel
                calc ‖((s 0) • y₀ + (s 1) • y₁) - phasePos z‖
                    = ‖(s 0) • (y₀ + y₁ - phaseVel z) +
                        ((s 1 - s 0) • y₁ - (phasePos z - (s 0) • phaseVel z))‖ := by rw [hvec]
                  _ ≤ ‖(s 0) • (y₀ + y₁ - phaseVel z)‖ +
                        ‖(s 1 - s 0) • y₁ - (phasePos z - (s 0) • phaseVel z)‖ := norm_add_le _ _
                  _ = |s 0| * ‖y₀ + y₁ - phaseVel z‖ +
                        ‖(s 1 - s 0) • y₁ - (phasePos z - (s 0) • phaseVel z)‖ := by
                        rw [norm_smul, Real.norm_eq_abs]
                  _ ≤ 1 * (1 / 10) + 9 / 10 := by
                        rw [abs_of_nonneg hs00]
                        exact add_le_add (mul_le_mul hs01 hy₀ (norm_nonneg _) zero_le_one) hcy1
                  _ = 1 := by norm_num
              rw [Set.indicator_of_mem hy₀']
              dsimp [F]
              rw [Set.indicator_of_mem hF_mem]
            · have hy₀' : y₀ ∉ {u : Ed | u + y₁ ∈ Metric.closedBall (phaseVel z) (1 / 10 : ℝ)} :=
                hy₀
              rw [Set.indicator_of_notMem hy₀']
              exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
          have hint_ind : Integrable (fun y₀ : Ed ↦
              ({y₀ : Ed | y₀ + y₁ ∈ Metric.closedBall (phaseVel z) (1 / 10 : ℝ)}).indicator
                (fun _ ↦ (1 : ℝ)) y₀) μ := by
            refine Integrable.of_bound
              (measurable_const.indicator
                ((measurable_id.add measurable_const)
                  measurableSet_closedBall)).aestronglyMeasurable
              1 (ae_of_all _ fun y₀ ↦ ?_)
            rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y₀)]
            exact Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one)
          have hint_F0 : Integrable (fun y₀ : Ed ↦ F (e0.symm (y₀, e1.symm y₁))) μ := by
            refine Integrable.of_bound
              (hF_meas.comp (e0.symm.measurable.comp
                (measurable_id.prodMk measurable_const))).aestronglyMeasurable
              1 (ae_of_all _ fun y₀ ↦ ?_)
            rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)]
            exact Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one)
          calc c_y0
              = (((1 / 40 : ℝ) ^ d * unitBallVol d) / lam) *
                  ((7 : ℝ) ^ (-((d : ℝ) + α)) / (‖z‖ + 1) ^ ((d : ℝ) + α)) := by
                  dsimp [c_y0]; ring
            _ ≤ (((1 / 40 : ℝ) ^ d * unitBallVol d) / lam) *
                  (1 / (‖phaseVel z - y₁‖ + 1) ^ ((d : ℝ) + α)) :=
                  mul_le_mul_of_nonneg_left hrpow_7 (by positivity)
            _ = ((1 / 40 : ℝ) ^ d * unitBallVol d) /
                  (lam * (‖phaseVel z - y₁‖ + 1) ^ ((d : ℝ) + α)) := by ring
            _ ≤ ∫ y₀ : Ed,
                  ({y₀ : Ed | y₀ + y₁ ∈ Metric.closedBall (phaseVel z) (1 / 10 : ℝ)}).indicator
                    (fun _ ↦ (1 : ℝ)) y₀ ∂μ :=
                  integral_y0_ball_ge hd hα0 hα2 hκ hκ₀ hy₁.2
            _ ≤ ∫ y₀ : Ed, F (e0.symm (y₀, e1.symm y₁)) ∂μ :=
                  integral_mono hint_ind hint_F0 hsub_y0
        · rw [Set.indicator_of_notMem hy₁, mul_zero]
          exact integral_nonneg fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
      have hint_Ay1 : Integrable (fun y₁ : Ed ↦ c_y0 * A_y1.indicator (fun _ ↦ (1 : ℝ)) y₁) μ := by
        refine (Integrable.of_bound (measurable_const.indicator hA_y1_meas).aestronglyMeasurable 1
          (ae_of_all _ fun y₁ ↦ ?_)).const_mul c_y0
        rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y₁)]
        exact Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one)
      have hint_rhs_y1 :
          Integrable (fun y₁ : Ed ↦ ∫ y₀ : Ed, F (e0.symm (y₀, e1.symm y₁)) ∂μ) μ := by
        have hunc : Measurable fun p : Ed × Ed ↦ F (e0.symm (p.1, e1.symm p.2)) :=
          hF_meas.comp (e0.symm.measurable.comp
            (measurable_fst.prodMk (e1.symm.measurable.comp measurable_snd)))
        refine Integrable.of_bound
          hunc.stronglyMeasurable.integral_prod_left.measurable.aestronglyMeasurable
          1 (ae_of_all _ fun y₁ ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦
          Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)]
        calc ∫ y₀ : Ed, F (e0.symm (y₀, e1.symm y₁)) ∂μ
            ≤ ∫ _ : Ed, (1 : ℝ) ∂μ :=
              integral_mono_of_nonneg
                (ae_of_all _ fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
                (integrable_const 1)
                (ae_of_all _ fun _ ↦
                  Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one))
          _ = 1 := by simp
      have h21 : (7 : ℝ) ^ (-((d : ℝ) + α)) * (3 : ℝ) ^ (-((d : ℝ) + α)) =
          (21 : ℝ) ^ (-((d : ℝ) + α)) := by
        rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
      calc K_inner * (‖transportShear (s 0) z‖ + 1) ^ (-((d : ℝ) + α))
          = c_y0 * (((1 / 4 : ℝ) * (3 : ℝ) ^ (-((d : ℝ) + α)) * unitBallVol d / lam) *
              (‖transportShear (s 0) z‖ + 1) ^ (-((d : ℝ) + α))) := by
              dsimp [K_inner, c_y0]
              rw [← h21]; ring
        _ ≤ c_y0 * ∫ y₁ : Ed, A_y1.indicator (fun _ ↦ (1 : ℝ)) y₁ ∂μ :=
              mul_le_mul_of_nonneg_left
                (integral_y1_shear_ge hd hα0 hα2 hκ hκ₀ z hsT.1 hsT.2)
                (by dsimp [c_y0]; positivity)
        _ = ∫ y₁ : Ed, c_y0 * A_y1.indicator (fun _ ↦ (1 : ℝ)) y₁ ∂μ :=
              (integral_const_mul _ _).symm
        _ ≤ ∫ y₁ : Ed, (fun u : Fin 1 → Ed ↦ ∫ y₀ : Ed, F (e0.symm (y₀, u)) ∂μ) (e1.symm y₁) ∂μ :=
              integral_mono hint_Ay1 hint_rhs_y1 hpt_y1
    · rw [Set.indicator_of_notMem hsT, mul_zero, zero_mul]
      exact integral_nonneg fun y ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y
  have hg_cont : Continuous fun t : ℝ ↦ (‖transportShear t z‖ + 1) ^ (-((d : ℝ) + α)) := by
    refine Continuous.rpow_const ?_ fun t ↦
      Or.inl (by linarith [norm_nonneg (transportShear t z)])
    exact ((continuous_const.sub (continuous_id.smul continuous_const)).norm).add continuous_const
  let S12 : Set ((Fin 2 → ℝ) × (Fin 2 → Ed)) :=
    {q | ∑ j, q.1 j • q.2 j ∈ Metric.closedBall (phasePos z) 1 ∧
      ∑ j, q.2 j ∈ Metric.closedBall (phaseVel z) 1}
  have hS12 : MeasurableSet S12 :=
    ((Finset.measurable_fun_sum _ fun j _ ↦
      ((measurable_pi_apply j).comp measurable_fst).smul
        ((measurable_pi_apply j).comp measurable_snd)) isClosed_closedBall.measurableSet).inter
      ((Finset.measurable_fun_sum _ fun j _ ↦
        (measurable_pi_apply j).comp measurable_snd) isClosed_closedBall.measurableSet)
  have hint_s_low : IntegrableOn (fun s : Fin 2 → ℝ ↦
      K_inner * T_s.indicator (fun _ ↦ (1 : ℝ)) s *
        (‖transportShear (s 0) z‖ + 1) ^ (-((d : ℝ) + α))) (Set.Icc (0 : Fin 2 → ℝ) 1) := by
    have hcont_bdd : IntegrableOn (fun s : Fin 2 → ℝ ↦
        K_inner * (‖transportShear (s 0) z‖ + 1) ^ (-((d : ℝ) + α)))
        (Set.Icc (0 : Fin 2 → ℝ) 1) :=
      ((hg_cont.comp (continuous_apply 0)).continuousOn.integrableOn_compact
        isCompact_Icc).const_mul K_inner
    refine hcont_bdd.mono'
      (((measurable_const.indicator hT_s_meas).const_mul K_inner).mul
        (hg_cont.comp (continuous_apply 0)).measurable).aestronglyMeasurable.restrict
      (ae_of_all _ fun s ↦ ?_)
    have hnn1 : 0 ≤ K_inner := by dsimp [K_inner]; positivity
    have hnn2 : 0 ≤ (‖transportShear (s 0) z‖ + 1) ^ (-((d : ℝ) + α)) :=
      Real.rpow_nonneg (by linarith [norm_nonneg (transportShear (s 0) z)]) _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
      (mul_nonneg hnn1 (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) s)) hnn2)]
    have hind_le : T_s.indicator (fun _ ↦ (1 : ℝ)) s ≤ 1 :=
      Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one)
    calc K_inner * T_s.indicator (fun _ ↦ (1 : ℝ)) s *
          (‖transportShear (s 0) z‖ + 1) ^ (-((d : ℝ) + α))
        ≤ K_inner * 1 * (‖transportShear (s 0) z‖ + 1) ^ (-((d : ℝ) + α)) := by gcongr
      _ = K_inner * (‖transportShear (s 0) z‖ + 1) ^ (-((d : ℝ) + α)) := by ring
  have hs_eval_ge : (1 / 15 : ℝ) * K_inner *
      (∫ t in (0 : ℝ)..1, (‖transportShear t z‖ + 1) ^ (-((d : ℝ) + α))) ≤
      ∫ s in Set.Icc (0 : Fin 2 → ℝ) 1,
        K_inner * T_s.indicator (fun _ ↦ (1 : ℝ)) s *
          (‖transportShear (s 0) z‖ + 1) ^ (-((d : ℝ) + α)) := by
    let eR0 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 ↦ ℝ) 0
    have heR0_mp : MeasurePreserving eR0 (Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ))
        ((volume : Measure ℝ).prod (Measure.pi fun _ : Fin 1 ↦ (volume : Measure ℝ))) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin 2 ↦ (volume : Measure ℝ)) 0
    have hpre0 : eR0.symm ⁻¹' Set.Icc (0 : Fin 2 → ℝ) 1 =
        Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : Fin 1 → ℝ) 1 := by
      ext p
      simp only [eR0, mem_preimage, mem_prod, mem_Icc, Pi.le_def, Pi.zero_apply, Pi.one_apply,
        MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_zero]
      refine ⟨fun h ↦ ⟨⟨by simpa using h.1 0, by simpa using h.2 0⟩,
        ⟨fun i ↦ by simpa using h.1 i.succ, fun i ↦ by simpa using h.2 i.succ⟩⟩,
        fun ⟨h0, hs⟩ ↦ ⟨fun i ↦ Fin.cases h0.1 (fun k ↦ hs.1 k) i,
          fun i ↦ Fin.cases h0.2 (fun k ↦ hs.2 k) i⟩⟩
    rw [MeasureTheory.volume_pi,
      ← heR0_mp.symm.setIntegral_preimage_emb eR0.symm.measurableEmbedding, hpre0]
    let T2 : Set (ℝ × (Fin 1 → ℝ)) := {p | 1 / 3 < |p.2 0 - p.1|} ∩ {p | |p.2 0 - p.1| < 2 / 5}
    have hT2_meas : MeasurableSet T2 := by
      have hc : Continuous fun p : ℝ × (Fin 1 → ℝ) ↦ |p.2 0 - p.1| := by fun_prop
      exact (isOpen_lt (continuous_const : Continuous fun _ ↦ (1 / 3 : ℝ)) hc).measurableSet.inter
        (isOpen_lt hc (continuous_const : Continuous fun _ ↦ (2 / 5 : ℝ))).measurableSet
    have hfn_eq : (fun p : ℝ × (Fin 1 → ℝ) ↦
        K_inner * T_s.indicator (fun _ ↦ (1 : ℝ)) (eR0.symm p) *
          (‖transportShear ((eR0.symm p) 0) z‖ + 1) ^ (-((d : ℝ) + α))) =
        fun p : ℝ × (Fin 1 → ℝ) ↦
          K_inner * (‖transportShear p.1 z‖ + 1) ^ (-((d : ℝ) + α)) *
            T2.indicator (fun _ ↦ (1 : ℝ)) p := by
      ext p
      have hs0 : (eR0.symm p) 0 = p.1 := by simp [eR0]
      have hs1 : (eR0.symm p) 1 = p.2 0 := by simp [eR0]
      have hmem : eR0.symm p ∈ T_s ↔ p ∈ T2 := by
        simp [T_s, T2, hs0, hs1]
      rw [hs0]
      by_cases hp : p ∈ T2
      · rw [Set.indicator_of_mem (hmem.2 hp), Set.indicator_of_mem hp]; ring
      · rw [Set.indicator_of_notMem (fun h ↦ hp (hmem.1 h)), Set.indicator_of_notMem hp]; ring
    have hint_prod : IntegrableOn (fun p : ℝ × (Fin 1 → ℝ) ↦
        K_inner * (‖transportShear p.1 z‖ + 1) ^ (-((d : ℝ) + α)) *
          T2.indicator (fun _ ↦ (1 : ℝ)) p)
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : Fin 1 → ℝ) 1)
        ((volume : Measure ℝ).prod (Measure.pi fun _ : Fin 1 ↦ (volume : Measure ℝ))) := by
      have hbdd : IntegrableOn (fun p : ℝ × (Fin 1 → ℝ) ↦
          K_inner * (‖transportShear p.1 z‖ + 1) ^ (-((d : ℝ) + α)))
          (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : Fin 1 → ℝ) 1)
          ((volume : Measure ℝ).prod (Measure.pi fun _ : Fin 1 ↦ (volume : Measure ℝ))) :=
        ((hg_cont.comp continuous_fst).continuousOn.integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)).const_mul K_inner
      refine hbdd.mono'
        (((hg_cont.comp continuous_fst).measurable.const_mul K_inner).mul
          (measurable_const.indicator hT2_meas)).aestronglyMeasurable.restrict
        (ae_of_all _ fun p ↦ ?_)
      have hnn1 : 0 ≤ K_inner := by dsimp [K_inner]; positivity
      have hnn2 : 0 ≤ (‖transportShear p.1 z‖ + 1) ^ (-((d : ℝ) + α)) :=
        Real.rpow_nonneg (by linarith [norm_nonneg (transportShear p.1 z)]) _
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hnn1 hnn2)
        (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) p))]
      calc K_inner * (‖transportShear p.1 z‖ + 1) ^ (-((d : ℝ) + α)) *
            T2.indicator (fun _ ↦ (1 : ℝ)) p
          ≤ K_inner * (‖transportShear p.1 z‖ + 1) ^ (-((d : ℝ) + α)) * 1 :=
            mul_le_mul_of_nonneg_left
              (Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one))
              (mul_nonneg hnn1 hnn2)
        _ = K_inner * (‖transportShear p.1 z‖ + 1) ^ (-((d : ℝ) + α)) := mul_one _
    rw [hfn_eq, setIntegral_prod _ hint_prod]
    let eR1 := MeasurableEquiv.funUnique (Fin 1) ℝ
    have heR1_mp : MeasurePreserving eR1 (Measure.pi fun _ : Fin 1 ↦ (volume : Measure ℝ))
        (volume : Measure ℝ) :=
      measurePreserving_funUnique (volume : Measure ℝ) (Fin 1)
    have hpre1 : eR1.symm ⁻¹' Set.Icc (0 : Fin 1 → ℝ) 1 = Set.Icc (0 : ℝ) 1 := by
      ext t; simp [eR1, Pi.le_def]
    let sliceSet : ℝ → Set ℝ := fun s₀ ↦
      {s₁ : ℝ | 1 / 3 < |s₁ - s₀|} ∩ {s₁ : ℝ | |s₁ - s₀| < 2 / 5}
    have hslice_eq : ∀ s₀ : ℝ,
        (∫ u in Set.Icc (0 : Fin 1 → ℝ) 1,
          K_inner * (‖transportShear s₀ z‖ + 1) ^ (-((d : ℝ) + α)) *
            T2.indicator (fun _ ↦ (1 : ℝ)) (s₀, u)
          ∂(Measure.pi fun _ : Fin 1 ↦ (volume : Measure ℝ))) =
        K_inner * (‖transportShear s₀ z‖ + 1) ^ (-((d : ℝ) + α)) *
          ∫ s₁ in Set.Icc (0 : ℝ) 1, (sliceSet s₀).indicator (fun _ ↦ (1 : ℝ)) s₁ := by
      intro s₀
      rw [← integral_const_mul,
        ← heR1_mp.symm.setIntegral_preimage_emb eR1.symm.measurableEmbedding, hpre1]
      congr 1
    let T2R : Set (ℝ × ℝ) := {q | 1 / 3 < |q.2 - q.1|} ∩ {q | |q.2 - q.1| < 2 / 5}
    have hT2R_meas : MeasurableSet T2R :=
      (isOpen_lt continuous_const (continuous_snd.sub continuous_fst).abs).measurableSet.inter
        (isOpen_lt (continuous_snd.sub continuous_fst).abs continuous_const).measurableSet
    have hint_rhs_s0 : IntegrableOn (fun s₀ : ℝ ↦
        K_inner * (‖transportShear s₀ z‖ + 1) ^ (-((d : ℝ) + α)) *
          ∫ s₁ in Set.Icc (0 : ℝ) 1, (sliceSet s₀).indicator (fun _ ↦ (1 : ℝ)) s₁)
        (Set.Icc (0 : ℝ) 1) := by
      have hmeas_inner : Measurable fun s₀ : ℝ ↦
          ∫ s₁ in Set.Icc (0 : ℝ) 1, T2R.indicator (fun _ ↦ (1 : ℝ)) (s₀, s₁) :=
        (measurable_const.indicator hT2R_meas).stronglyMeasurable.integral_prod_right'.measurable
      have hmeas_eq : (fun s₀ : ℝ ↦
          ∫ s₁ in Set.Icc (0 : ℝ) 1, (sliceSet s₀).indicator (fun _ ↦ (1 : ℝ)) s₁) =
          fun s₀ : ℝ ↦ ∫ s₁ in Set.Icc (0 : ℝ) 1, T2R.indicator (fun _ ↦ (1 : ℝ)) (s₀, s₁) := by
        ext s₀
        refine setIntegral_congr_fun measurableSet_Icc fun s₁ _ ↦ ?_
        by_cases h : s₁ ∈ sliceSet s₀
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show (s₀, s₁) ∈ T2R from h)]
        · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (show (s₀, s₁) ∉ T2R from h)]
      refine (hg_cont.integrableOn_Icc.const_mul K_inner).mono'
        (((hg_cont.measurable.const_mul K_inner).mul
          (by rw [hmeas_eq]; exact hmeas_inner)).aestronglyMeasurable.restrict)
        (ae_of_all _ fun s₀ ↦ ?_)
      have hnn1 : 0 ≤ K_inner := by dsimp [K_inner]; positivity
      have hnn2 : 0 ≤ (‖transportShear s₀ z‖ + 1) ^ (-((d : ℝ) + α)) :=
        Real.rpow_nonneg (by linarith [norm_nonneg (transportShear s₀ z)]) _
      have hint_nn : 0 ≤ ∫ s₁ in Set.Icc (0 : ℝ) 1,
          (sliceSet s₀).indicator (fun _ ↦ (1 : ℝ)) s₁ :=
        setIntegral_nonneg measurableSet_Icc fun s₁ _ ↦
          Set.indicator_nonneg (fun _ _ ↦ zero_le_one) s₁
      have hint_le1 : (∫ s₁ in Set.Icc (0 : ℝ) 1,
          (sliceSet s₀).indicator (fun _ ↦ (1 : ℝ)) s₁) ≤ 1 := by
        have hTs0_meas : MeasurableSet (sliceSet s₀) :=
          (isOpen_lt continuous_const (continuous_id.sub continuous_const).abs).measurableSet.inter
            (isOpen_lt (continuous_id.sub continuous_const).abs continuous_const).measurableSet
        calc (∫ s₁ in Set.Icc (0 : ℝ) 1, (sliceSet s₀).indicator (fun _ ↦ (1 : ℝ)) s₁)
            ≤ ∫ _s₁ in Set.Icc (0 : ℝ) 1, (1 : ℝ) :=
              setIntegral_mono_on
                ((integrableOn_const measure_Icc_lt_top.ne (C := 1)).mono'
                  (measurable_const.indicator hTs0_meas).aestronglyMeasurable.restrict
                  (ae_of_all _ fun x ↦ by
                    rw [Real.norm_eq_abs,
                      abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)]
                    exact Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one)))
                (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc fun x _ ↦
                Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one)
          _ = 1 := by simp
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hnn1 hnn2) hint_nn)]
      calc K_inner * (‖transportShear s₀ z‖ + 1) ^ (-((d : ℝ) + α)) *
            ∫ s₁ in Set.Icc (0 : ℝ) 1, (sliceSet s₀).indicator (fun _ ↦ (1 : ℝ)) s₁
          ≤ K_inner * (‖transportShear s₀ z‖ + 1) ^ (-((d : ℝ) + α)) * 1 :=
            mul_le_mul_of_nonneg_left hint_le1 (mul_nonneg hnn1 hnn2)
        _ = K_inner * (‖transportShear s₀ z‖ + 1) ^ (-((d : ℝ) + α)) := mul_one _
    rw [setIntegral_congr_fun measurableSet_Icc fun s₀ _ ↦ hslice_eq s₀]
    calc (1 / 15 : ℝ) * K_inner *
          (∫ t in (0 : ℝ)..1, (‖transportShear t z‖ + 1) ^ (-((d : ℝ) + α)))
        = ∫ s₀ in Set.Icc (0 : ℝ) 1,
            ((1 / 15 : ℝ) * K_inner) * (‖transportShear s₀ z‖ + 1) ^ (-((d : ℝ) + α)) := by
            rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
              integral_const_mul]
      _ ≤ ∫ s₀ in Set.Icc (0 : ℝ) 1,
            K_inner * (‖transportShear s₀ z‖ + 1) ^ (-((d : ℝ) + α)) *
              ∫ s₁ in Set.Icc (0 : ℝ) 1, (sliceSet s₀).indicator (fun _ ↦ (1 : ℝ)) s₁ := by
            refine setIntegral_mono_on
              (hg_cont.integrableOn_Icc.const_mul ((1 / 15 : ℝ) * K_inner))
              hint_rhs_s0 measurableSet_Icc fun s₀ hs₀ ↦ ?_
            have h15 := time_gap_integral_ge hs₀
            have hnn : 0 ≤ K_inner * (‖transportShear s₀ z‖ + 1) ^ (-((d : ℝ) + α)) :=
              mul_nonneg (by dsimp [K_inner]; positivity)
                (Real.rpow_nonneg (by linarith [norm_nonneg (transportShear s₀ z)]) _)
            calc ((1 / 15 : ℝ) * K_inner) * (‖transportShear s₀ z‖ + 1) ^ (-((d : ℝ) + α))
                = K_inner * (‖transportShear s₀ z‖ + 1) ^ (-((d : ℝ) + α)) * (1 / 15 : ℝ) := by
                  ring
              _ ≤ K_inner * (‖transportShear s₀ z‖ + 1) ^ (-((d : ℝ) + α)) *
                    ∫ s₁ in Set.Icc (0 : ℝ) 1, (sliceSet s₀).indicator (fun _ ↦ (1 : ℝ)) s₁ :=
                  mul_le_mul_of_nonneg_left h15 hnn
  have hs_mono : (∫ s in Set.Icc (0 : Fin 2 → ℝ) 1,
      K_inner * T_s.indicator (fun _ ↦ (1 : ℝ)) s *
        (‖transportShear (s 0) z‖ + 1) ^ (-((d : ℝ) + α))) ≤
      ∫ s in Set.Icc (0 : Fin 2 → ℝ) 1, ∫ y : Fin 2 → Ed,
        ({y : Fin 2 → Ed |
          ∑ j, s j • y j ∈ Metric.closedBall (phasePos z) 1 ∧
          ∑ j, y j ∈ Metric.closedBall (phaseVel z) 1}).indicator (fun _ ↦ (1 : ℝ)) y
        ∂(Measure.pi fun _ ↦ μ) :=
    setIntegral_mono_on hint_s_low (integrableOn_integral_indicator_pi μ hS12)
      measurableSet_Icc hinner_ge
  have hexp_ge : Real.exp (-cZero d α * hκ.κ₁) ≤ Real.exp (-lam) :=
    Real.exp_le_exp.2 (by linarith)
  have hfac2 : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num
  have hlam2_ne : lam ^ 2 ≠ 0 := pow_ne_zero 2 hlam_pos.ne'
  have hz_ne : (‖z‖ + 1 : ℝ) ^ ((d : ℝ) + α) ≠ 0 :=
    (Real.rpow_pos_of_pos (by linarith [norm_nonneg z]) _).ne'
  have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..1, (‖transportShear s z‖ + 1) ^ (-((d : ℝ) + α)) :=
    intervalIntegral.integral_nonneg zero_le_one fun s _ ↦
      Real.rpow_nonneg (by linarith [norm_nonneg (transportShear s z)]) _
  calc C₀ * (Real.exp (-cZero d α * hκ.κ₁) / (‖z‖ + 1) ^ ((d : ℝ) + α)) *
        (∫ s in (0 : ℝ)..1, (‖transportShear s z‖ + 1) ^ (-((d : ℝ) + α)))
      ≤ C₀ * (Real.exp (-lam) / (‖z‖ + 1) ^ ((d : ℝ) + α)) *
          (∫ s in (0 : ℝ)..1, (‖transportShear s z‖ + 1) ^ (-((d : ℝ) + α))) := by
        gcongr
    _ = (lam ^ 2 * Real.exp (-lam) / ((2 : ℕ).factorial : ℝ)) *
          ((1 / 15 : ℝ) * K_inner *
            ∫ s in (0 : ℝ)..1, (‖transportShear s z‖ + 1) ^ (-((d : ℝ) + α))) := by
        have hK_eq : K_inner = (30 * C₀) / (lam ^ 2 * (‖z‖ + 1) ^ ((d : ℝ) + α)) := by
          dsimp [C₀, K_inner]; ring
        rw [hfac2, hK_eq]
        generalize hL2 : lam ^ 2 = L2 at hlam2_ne ⊢
        field_simp [hlam2_ne, hz_ne]
        ring
    _ ≤ (lam ^ 2 * Real.exp (-lam) / ((2 : ℕ).factorial : ℝ)) *
          ∫ s in Set.Icc (0 : Fin 2 → ℝ) 1, ∫ y : Fin 2 → Ed,
            ({y : Fin 2 → Ed |
              ∑ j, s j • y j ∈ Metric.closedBall (phasePos z) 1 ∧
              ∑ j, y j ∈ Metric.closedBall (phaseVel z) 1}).indicator (fun _ ↦ (1 : ℝ)) y
            ∂(Measure.pi fun _ ↦ μ) :=
        mul_le_mul_of_nonneg_left (hs_eval_ge.trans hs_mono) (by positivity)

/-- **Profile form of the Lemma 2.3 lower bound** (combining `prob_largeJump_mem_phaseCube_ge`
with Lemma 2.7 `integral_rpow_norm_transportShear_asymp`):
$C_0 e^{-c_0 \kappa_1} \mathcal{N}_{d+\alpha}(z) \le \mathbb{P}(Z_1^{(1)} \in Q_1(z))$. -/
theorem prob_largeJump_mem_phaseCube_ge_profile (hd : 1 ≤ d) {α : ℝ} (hα0 : 0 < α)
    (hα2 : α < 2) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ), 1 ≤ hκ.κ₀ →
      ∀ z : PhaseSpace d,
        C₀ * Real.exp (-cZero d α * hκ.κ₁) * kineticKernelN ((d : ℝ) + α) z ≤
          (compoundPoissonLaw (largeJumpMeasure1 α κ)).real
            {ω | kineticPath (fun s ↦ compoundPoissonPath s ω) 1 ∈ phaseCube 1 z} := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := prob_largeJump_mem_phaseCube_ge hd hα0 hα2
  have hβ : 1 < (d : ℝ) + α := by
    have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd
    linarith
  obtain ⟨C₂, hC₂_ge1, hC₂⟩ := integral_rpow_norm_transportShear_asymp (d := d) hβ
  have hC₂_pos : 0 < C₂ := by linarith
  refine ⟨C₁ * C₂⁻¹, mul_pos hC₁_pos (inv_pos.2 hC₂_pos), fun {κ} hκ hκ₀ z ↦ ?_⟩
  have hz_pos : 0 < ‖z‖ + 1 := by linarith [norm_nonneg z]
  have hmul_pow : (‖z‖ + 1) * (‖z‖ + 1) ^ ((d : ℝ) + α) = (‖z‖ + 1) ^ (1 + ((d : ℝ) + α)) := by
    calc (‖z‖ + 1) * (‖z‖ + 1) ^ ((d : ℝ) + α)
        = (‖z‖ + 1) ^ (1 : ℝ) * (‖z‖ + 1) ^ ((d : ℝ) + α) := by rw [Real.rpow_one]
      _ = (‖z‖ + 1) ^ (1 + ((d : ℝ) + α)) := (Real.rpow_add hz_pos 1 _).symm
  have hN_eq : (1 / (‖z‖ + 1) ^ ((d : ℝ) + α)) * (shearFactor ((d : ℝ) + α) z / (‖z‖ + 1)) =
      kineticKernelN ((d : ℝ) + α) z := by
    rw [kineticKernelN_def, add_comm (1 : ℝ) ‖z‖, Real.rpow_neg hz_pos.le, inv_eq_one_div,
      ← hmul_pow]
    have hne1 : (‖z‖ + 1) ^ ((d : ℝ) + α) ≠ 0 := (Real.rpow_pos_of_pos hz_pos _).ne'
    field_simp [hne1, hz_pos.ne']
  calc (C₁ * C₂⁻¹) * Real.exp (-cZero d α * hκ.κ₁) * kineticKernelN ((d : ℝ) + α) z
      = C₁ * (Real.exp (-cZero d α * hκ.κ₁) / (‖z‖ + 1) ^ ((d : ℝ) + α)) *
          (C₂⁻¹ * (shearFactor ((d : ℝ) + α) z / (‖z‖ + 1))) := by
        rw [← hN_eq]; ring
    _ ≤ C₁ * (Real.exp (-cZero d α * hκ.κ₁) / (‖z‖ + 1) ^ ((d : ℝ) + α)) *
          ∫ s in (0 : ℝ)..1, (‖transportShear s z‖ + 1) ^ (-((d : ℝ) + α)) :=
        mul_le_mul_of_nonneg_left (hC₂ z).1 (by positivity)
    _ ≤ (compoundPoissonLaw (largeJumpMeasure1 α κ)).real
          {ω | kineticPath (fun s ↦ compoundPoissonPath s ω) 1 ∈ phaseCube 1 z} :=
        hC₁ hκ hκ₀ z

/-- **Lemma 2.3** in full two-sided integral form: under `(1.7)` with
$\kappa_0 \ge 1$, there exist constants $C_0, C_1 > 0$ depending only on $d$ and $\alpha$ such that
for all $z \in \mathbb{R}^{2d}$, the cube-entry probability $\mathbb{P}(Z_1^{(1)} \in Q_1(z))$ lies
between $C_0 \frac{e^{-c_0 \kappa_1}}{(\|z\| + 1)^{d + \alpha}}
\int_0^1 (\|\Gamma_s z\| + 1)^{-(d + \alpha)} ds$ and
$C_1 \frac{\kappa_1^{3 + 2d + 2\alpha}}{(\|z\| + 1)^{d + \alpha}}
\int_0^1 (\|\Gamma_s z\| + 1)^{-(d + \alpha)} ds$. -/
theorem prob_largeJump_mem_phaseCube_bounds (hd : 1 ≤ d) {α : ℝ} (hα0 : 0 < α)
    (hα2 : α < 2) :
    ∃ C₀ C₁ : ℝ, 0 < C₀ ∧ 0 < C₁ ∧
      ∀ {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ), 1 ≤ hκ.κ₀ →
        ∀ z : PhaseSpace d,
          C₀ * (Real.exp (-cZero d α * hκ.κ₁) / (‖z‖ + 1) ^ ((d : ℝ) + α)) *
            (∫ s in (0 : ℝ)..1, (‖transportShear s z‖ + 1) ^ (-((d : ℝ) + α))) ≤
            (compoundPoissonLaw (largeJumpMeasure1 α κ)).real
              {ω | kineticPath (fun s ↦ compoundPoissonPath s ω) 1 ∈ phaseCube 1 z} ∧
          (compoundPoissonLaw (largeJumpMeasure1 α κ)).real
              {ω | kineticPath (fun s ↦ compoundPoissonPath s ω) 1 ∈ phaseCube 1 z} ≤
            C₁ * (hκ.κ₁ ^ (3 + 2 * (d : ℝ) + 2 * α) / (‖z‖ + 1) ^ ((d : ℝ) + α)) *
              ∫ s in (0 : ℝ)..1, (‖transportShear s z‖ + 1) ^ (-((d : ℝ) + α)) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := prob_largeJump_mem_phaseCube_ge hd hα0 hα2
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := prob_largeJump_mem_phaseCube_le hd hα0 hα2
  exact ⟨C₀, C₁, hC₀_pos, hC₁_pos, fun hκ hκ₀ z ↦ ⟨hC₀ hκ hκ₀ z, hC₁ hκ hκ₀ z⟩⟩

/-- **Lemma 2.3** combined with Lemma 2.7 in sharp
two-sided asymptotic-profile form $\mathcal{N}_{d + \alpha}(z)$ (with the sharper
$\kappa_1^{2 + 2d + 2\alpha}$ upper exponent). -/
theorem prob_largeJump_mem_phaseCube_profile_bounds (hd : 1 ≤ d) {α : ℝ} (hα0 : 0 < α)
    (hα2 : α < 2) :
    ∃ C₀ C₁ : ℝ, 0 < C₀ ∧ 0 < C₁ ∧
      ∀ {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ), 1 ≤ hκ.κ₀ →
        ∀ z : PhaseSpace d,
          C₀ * Real.exp (-cZero d α * hκ.κ₁) * kineticKernelN ((d : ℝ) + α) z ≤
            (compoundPoissonLaw (largeJumpMeasure1 α κ)).real
              {ω | kineticPath (fun s ↦ compoundPoissonPath s ω) 1 ∈ phaseCube 1 z} ∧
          (compoundPoissonLaw (largeJumpMeasure1 α κ)).real
              {ω | kineticPath (fun s ↦ compoundPoissonPath s ω) 1 ∈ phaseCube 1 z} ≤
            C₁ * hκ.κ₁ ^ (2 + 2 * (d : ℝ) + 2 * α) * kineticKernelN ((d : ℝ) + α) z := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := prob_largeJump_mem_phaseCube_ge_profile hd hα0 hα2
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := prob_largeJump_mem_phaseCube_le_profile hd hα0 hα2
  exact ⟨C₀, C₁, hC₀_pos, hC₁_pos, fun hκ hκ₀ z ↦ ⟨hC₀ hκ hκ₀ z, hC₁ hκ hκ₀ z⟩⟩

end Step3Lower

end Papers.arxiv_2410_18614
