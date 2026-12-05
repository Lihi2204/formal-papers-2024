module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Padilla-Garza, Luke Peilen, Eric
   Thoma, "Emergence of a Poisson process in weakly interacting particle systems",
   arXiv:2405.02625, https://arxiv.org/abs/2405.02625. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_02625.ThermalDensityConvergence

/-!
# Microscopic Ball-Average Convergence and Qualitative Tail Bounds for `μ_θ`

Formalizes Section 3, Lemma 3.6 (`\label{lem:convergence}`, `\label{eq:microconv}`) and
Remark 3.7 (`\label{rem:qual}`, `\label{eq:limLtheta}`) of Padilla-Garza, Peilen, and Thoma
(`arXiv:2405.02625`):
- `Papers.«arxiv-2405.02625».tendsto_measure_ball_average_gt`: convergence in Lebesgue measure of
  microscopic ball averages `⨍_{B(x, δ_n)} |μ_{θ_n}(s) - μ_V(x)| ds` to `0`.
- `Papers.«arxiv-2405.02625».ae_tendsto_ball_average_of_summable`: a.e. convergence along
  `L^1`-summable sequences.
- `Papers.«arxiv-2405.02625».tendsto_neg_log_thermalNormalization`: `-θ_n⁻¹ log L_{θ_n} → 2 c_∞`.
- `Papers.«arxiv-2405.02625».thermalDensity_le_exp_bound`: quantitative exponential tail bound.
-/

@[expose] public section

noncomputable section

open Bornology Filter InformationTheory MeasureTheory Metric Real Set Topology
open scoped BoundedContinuousFunction ENNReal Finset NNReal RealInnerProductSpace

namespace Papers.arxiv_2405_02625

section MicroscopicConvergence

variable {d : ℕ}

/-- **Lemma 3.6 (`\label{lem:convergence}`, equation `(3.42)` — convergence in measure of
microscopic ball averages)**: under `ent[μ_V] < ∞`, for any `θ_n → ∞` (`α₀ < θ_n`), `δ_n > 0` with
`δ_n → 0`, and `ε > 0`,
`volume {x | ε < ⨍ s in Metric.ball x (δ_n), |μ_{θ_n}(s) - μ_V(x)| ∂volume} → 0`
as `n → ∞`. -/
theorem tendsto_measure_ball_average_gt {g V : Space d → ℝ} {α₀ : ℝ}
    (hg : IsWeaklyInteracting g) (hV : IsAdmissiblePotential V α₀)
    (hent : boltzmannEntropy (equilibriumMeasure hg hV : Measure (Space d)) < ⊤)
    {θ δ : ℕ → ℝ} (hθ : ∀ n, α₀ < θ n) (hθ_top : Tendsto θ atTop atTop)
    (hδ_pos : ∀ n, 0 < δ n) (hδ_zero : Tendsto δ atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto
      (fun n ↦
        volume
          {x : Space d |
            ε < ⨍ s in Metric.ball x (δ n),
              |thermalDensity hg hV (hθ n) s - equilibriumDensity hg hV x| ∂volume})
      atTop (𝓝 0) := by
  let ρV : Space d → ℝ := equilibriumDensity hg hV
  let ρθ : ℕ → Space d → ℝ := fun n ↦ thermalDensity hg hV (hθ n)
  have hρV_meas : Measurable ρV := measurable_equilibriumDensity hg hV
  have hρV_int : Integrable ρV volume := integrable_equilibriumDensity hg hV
  have hρθ_meas : ∀ n, Measurable (ρθ n) := fun n ↦ measurable_thermalDensity hg hV (hθ n)
  have hρθ_int : ∀ n, Integrable (ρθ n) volume := fun n ↦ integrable_thermalDensity hg hV (hθ n)
  have hL1 := tendsto_thermalDensity_L1 hg hV hent hθ hθ_top
  -- Bound the superlevel set by `{ε / 2 < M(ρθ n - ρV)} ∪ {ε / 2 < ⨍_{B(x, δ_n)} |ρV(s) - ρV(x)|}`
  let E_max : ℕ → Set (Space d) := fun n ↦
    {x : Space d |
      ENNReal.ofReal (ε / 2) < TauCeti.maximalFunction volume (fun s ↦ ρθ n s - ρV s) x}
  let E_leb : ℕ → Set (Space d) := fun n ↦
    {x : Space d | ε / 2 < ⨍ s in Metric.ball x (δ n), |ρV s - ρV x| ∂volume}
  have hsub : ∀ n,
      {x : Space d | ε < ⨍ s in Metric.ball x (δ n), |ρθ n s - ρV x| ∂volume} ⊆
        E_max n ∪ E_leb n := by
    intro n x hx
    rw [mem_ofPred_eq] at hx
    by_cases hleb : ε / 2 < ⨍ s in Metric.ball x (δ n), |ρV s - ρV x| ∂volume
    · exact Or.inr hleb
    · push Not at hleb
      refine Or.inl ?_
      rw [mem_ofPred_eq]
      have htri :
          (⨍ s in Metric.ball x (δ n), |ρθ n s - ρV x| ∂volume) ≤
            (⨍ s in Metric.ball x (δ n), |ρθ n s - ρV s| ∂volume) +
              ⨍ s in Metric.ball x (δ n), |ρV s - ρV x| ∂volume := by
        have h1_int : IntegrableOn (fun s ↦ |ρθ n s - ρV s|) (Metric.ball x (δ n)) volume :=
          ((hρθ_int n).sub hρV_int).abs.integrableOn
        have h2_int : IntegrableOn (fun s ↦ |ρV s - ρV x|) (Metric.ball x (δ n)) volume :=
          (hρV_int.integrableOn.sub (integrableOn_const (hs := measure_ball_lt_top.ne))).abs
        rw [← average_add h1_int h2_int,
          setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr ENNReal.toReal_nonneg)
        refine setIntegral_mono_ae_restrict
          ((hρθ_int n).integrableOn.sub (integrableOn_const (hs := measure_ball_lt_top.ne))).abs
          (h1_int.add h2_int)
          (ae_of_all _ fun s ↦ abs_sub_le (ρθ n s) (ρV s) (ρV x))
      have havg_gt : ε / 2 < ⨍ s in Metric.ball x (δ n), |ρθ n s - ρV s| ∂volume := by linarith
      have h_enn_avg : ENNReal.ofReal (ε / 2) <
          ⨍⁻ s in Metric.ball x (δ n), ‖ρθ n s - ρV s‖ₑ ∂volume := by
        have h_eq : ENNReal.ofReal (⨍ s in Metric.ball x (δ n), |ρθ n s - ρV s| ∂volume) =
            ⨍⁻ s in Metric.ball x (δ n), ‖ρθ n s - ρV s‖ₑ ∂volume := by
          rw [setAverage_eq, setLAverage_eq, smul_eq_mul]
          change ENNReal.ofReal (((volume (Metric.ball x (δ n))).toReal)⁻¹ *
            ∫ s in Metric.ball x (δ n), |ρθ n s - ρV s| ∂volume) = _
          have hint_abs : IntegrableOn (fun s ↦ |ρθ n s - ρV s|) (Metric.ball x (δ n)) volume :=
            ((hρθ_int n).sub hρV_int).abs.integrableOn
          rw [ENNReal.ofReal_mul (inv_nonneg.mpr ENNReal.toReal_nonneg),
            ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos (measure_ball_pos volume x (hδ_pos n)).ne'
              measure_ball_lt_top.ne),
            ENNReal.ofReal_toReal measure_ball_lt_top.ne,
            ofReal_integral_eq_lintegral_ofReal hint_abs
              (ae_of_all _ fun _ ↦ abs_nonneg _),
            div_eq_mul_inv, mul_comm (∫⁻ s in Metric.ball x (δ n), ‖ρθ n s - ρV s‖ₑ ∂volume)]
          congr 1
          exact lintegral_congr fun s ↦ (Real.eNorm_eq_ofReal_abs _).symm
        rw [← h_eq]
        exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans (half_pos hε) havg_gt)).mpr havg_gt
      exact lt_of_lt_of_le h_enn_avg
        (TauCeti.setLAverage_le_maximalFunction volume (fun s ↦ ρθ n s - ρV s) x (hδ_pos n))
  have hmax_tend : Tendsto (fun n ↦ volume (E_max n)) atTop (𝓝 0) := by
    have hε2_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_pos.mpr (half_pos hε)
    have hε2_top : ENNReal.ofReal (ε / 2) ≠ ⊤ := ENNReal.ofReal_ne_top
    have hweak_bound : ∀ n,
        volume (E_max n) ≤
          (ENNReal.ofReal (ε / 2))⁻¹ *
            (4 ^ Module.finrank ℝ (Space d) *
              ENNReal.ofReal (∫ s : Space d, |ρθ n s - ρV s| ∂volume)) := by
      intro n
      have h1 := TauCeti.mul_measure_lt_maximalFunction_le volume (fun s ↦ ρθ n s - ρV s)
        (ENNReal.ofReal (ε / 2))
      have h_lin : (∫⁻ s : Space d, ‖ρθ n s - ρV s‖ₑ ∂volume) =
          ENNReal.ofReal (∫ s : Space d, |ρθ n s - ρV s| ∂volume) := by
        have hint_abs : Integrable (fun s ↦ |ρθ n s - ρV s|) volume :=
          ((hρθ_int n).sub hρV_int).abs
        rw [ofReal_integral_eq_lintegral_ofReal hint_abs
          (ae_of_all _ fun _ ↦ abs_nonneg _)]
        congr 1 with s
        rw [Real.eNorm_eq_ofReal_abs]
      rw [h_lin] at h1
      calc volume (E_max n)
          = (ENNReal.ofReal (ε / 2))⁻¹ * (ENNReal.ofReal (ε / 2) * volume (E_max n)) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hε2_pos.ne' hε2_top, one_mul]
        _ ≤ _ := mul_le_mul_right h1 _
    have hrhs_tend : Tendsto (fun n ↦
        (ENNReal.ofReal (ε / 2))⁻¹ *
          (4 ^ Module.finrank ℝ (Space d) *
            ENNReal.ofReal (∫ s : Space d, |ρθ n s - ρV s| ∂volume)))
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun n ↦ ENNReal.ofReal (∫ s : Space d, |ρθ n s - ρV s| ∂volume))
          atTop (𝓝 0) := by
        rw [← ENNReal.ofReal_zero]
        exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hL1
      have hmul := ENNReal.Tendsto.const_mul h0
        (a := (ENNReal.ofReal (ε / 2))⁻¹ * 4 ^ Module.finrank ℝ (Space d))
        (Or.inr (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hε2_pos.ne')
          (ENNReal.pow_ne_top (by norm_num))))
      simpa [mul_assoc] using hmul
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs_tend
      (fun _ ↦ bot_le) hweak_bound
  have hleb_tend : Tendsto (fun n ↦ volume (E_leb n)) atTop (𝓝 0) := by
    by_cases hd : d = 0
    · subst hd
      have hemp : ∀ n, E_leb n = ∅ := fun n ↦ by
        ext x
        simp only [E_leb, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
        have hzero : (fun s : Space 0 ↦ |ρV s - ρV x|) = fun _ ↦ 0 := by
          ext s; simp [Subsingleton.elim s x]
        rw [hzero,
          setAverage_const (measure_ball_pos volume x (hδ_pos n)).ne' measure_ball_lt_top.ne]
        exact (half_pos hε).le
      simp [hemp]
    · have _ : Nontrivial (Space d) :=
        ⟨⟨0, EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero hd⟩ 1, fun h ↦ by
          have := congrArg (fun v : Space d ↦ v ⟨0, Nat.pos_of_ne_zero hd⟩) h
          simp at this⟩⟩
      have hae_leb : ∀ᵐ x ∂volume,
          Tendsto (fun r ↦ ⨍ s in Metric.closedBall x r, ‖ρV s - ρV x‖ ∂volume) (𝓝[>] 0) (𝓝 0) :=
        IsUnifLocDoublingMeasure.ae_tendsto_average_closedBall_norm_sub volume
          hρV_int.locallyIntegrable
      have hae_ev : ∀ᵐ x ∂volume, ∀ᶠ n in atTop, x ∉ E_leb n := by
        filter_upwards [hae_leb] with x hx
        have h_nhds : Tendsto (fun n ↦ δ n) atTop (𝓝[>] 0) :=
          tendsto_nhdsWithin_iff.mpr ⟨hδ_zero, Eventually.of_forall hδ_pos⟩
        have h_tend_n := hx.comp h_nhds
        filter_upwards [h_tend_n.eventually_lt_const (half_pos hε)] with n hn
        rw [mem_ofPred_eq, not_lt]
        have h_ball_le :
            (⨍ s in Metric.ball x (δ n), |ρV s - ρV x| ∂volume) ≤
              ⨍ s in Metric.closedBall x (δ n), ‖ρV s - ρV x‖ ∂volume := by
          rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
          have hvol_eq : volume (Metric.closedBall x (δ n)) = volume (Metric.ball x (δ n)) :=
            Measure.addHaar_closedBall_eq_addHaar_ball volume x (δ n)
          have hvol_real :
              volume.real (Metric.closedBall x (δ n)) = volume.real (Metric.ball x (δ n)) :=
            congrArg ENNReal.toReal hvol_eq
          rw [hvol_real]
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr ENNReal.toReal_nonneg)
          have h_int_cb : IntegrableOn (fun s ↦ ‖ρV s - ρV x‖) (Metric.closedBall x (δ n)) volume :=
            (hρV_int.integrableOn.sub
              (integrableOn_const (hs := measure_closedBall_lt_top.ne))).norm
          refine setIntegral_mono_set h_int_cb
            (ae_of_all _ fun s ↦ norm_nonneg (ρV s - ρV x))
            (ae_of_all _ fun _ hx ↦ Metric.ball_subset_closedBall hx)
        exact h_ball_le.trans hn.le
      -- Dominated convergence via Chebyshev finite-measure envelope `K_fin`:
      -- `E_leb n ⊆ {x | ε / 4 < M(ρV)(x)} ∪ {x | ε / 4 < |ρV x|}` which has finite volume.
      let K_fin : Set (Space d) :=
        {x : Space d | ENNReal.ofReal (ε / 4) < TauCeti.maximalFunction volume ρV x} ∪
          {x : Space d | ε / 4 < |ρV x|}
      have hK_meas : MeasurableSet K_fin :=
        (TauCeti.measurable_maximalFunction volume ρV measurableSet_Ioi).union
          (measurableSet_lt measurable_const (measurable_norm.comp hρV_meas))
      have hK_fin : volume K_fin < ⊤ := by
        refine lt_of_le_of_lt (measure_union_le _ _) (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)
        · have hε4_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 4) :=
            ENNReal.ofReal_pos.mpr (by linarith)
          have h1 := TauCeti.mul_measure_lt_maximalFunction_le volume ρV (ENNReal.ofReal (ε / 4))
          have h_lin : (∫⁻ s : Space d, ‖ρV s‖ₑ ∂volume) < ⊤ := by
            have : (∫⁻ s : Space d, ‖ρV s‖ₑ ∂volume) =
                ENNReal.ofReal (∫ s : Space d, |ρV s| ∂volume) := by
              rw [ofReal_integral_eq_lintegral_ofReal hρV_int.abs
                (ae_of_all _ fun _ ↦ abs_nonneg _)]
              congr 1 with s; rw [Real.eNorm_eq_ofReal_abs]
            rw [this]; exact ENNReal.ofReal_lt_top
          have hmul_lt : ENNReal.ofReal (ε / 4) *
              volume {x : Space d | ENNReal.ofReal (ε / 4) < TauCeti.maximalFunction volume ρV x} <
              ⊤ :=
            lt_of_le_of_lt h1 (ENNReal.mul_lt_top (ENNReal.pow_lt_top (by norm_num)) h_lin)
          rcases ENNReal.mul_lt_top_iff.mp hmul_lt with ⟨_, hlt⟩ | h0 | h0
          · exact hlt
          · exact absurd h0 hε4_pos.ne'
          · simp [h0]
        · have hcheb := mul_meas_ge_le_lintegral₀ (μ := volume) (f := fun x ↦ ‖ρV x‖ₑ)
            hρV_int.eNorm.aemeasurable (ENNReal.ofReal (ε / 4))
          have h_eq : {x : Space d | ε / 4 < |ρV x|} ⊆
              {x : Space d | ENNReal.ofReal (ε / 4) ≤ ‖ρV x‖ₑ} := by
            intro x hx
            rw [mem_ofPred_eq, Real.eNorm_eq_ofReal_abs]
            exact ENNReal.ofReal_le_ofReal (le_of_lt hx)
          have hmul_lt : ENNReal.ofReal (ε / 4) *
              volume {x : Space d | ENNReal.ofReal (ε / 4) ≤ ‖ρV x‖ₑ} < ⊤ := by
            refine lt_of_le_of_lt hcheb ?_
            have : (∫⁻ s : Space d, ‖ρV s‖ₑ ∂volume) =
                ENNReal.ofReal (∫ s : Space d, |ρV s| ∂volume) := by
              rw [ofReal_integral_eq_lintegral_ofReal hρV_int.abs
                (ae_of_all _ fun _ ↦ abs_nonneg _)]
              congr 1 with s; rw [Real.eNorm_eq_ofReal_abs]
            rw [this]; exact ENNReal.ofReal_lt_top
          refine (measure_mono h_eq).trans_lt ?_
          rcases ENNReal.mul_lt_top_iff.mp hmul_lt with ⟨_, hlt⟩ | h0 | h0
          · exact hlt
          · exact absurd h0 (ENNReal.ofReal_pos.mpr (by linarith)).ne'
          · simp [h0]
      have hE_meas : ∀ n, MeasurableSet (E_leb n) := by
        intro n
        have h_num : Measurable fun x : Space d ↦
            ∫ s in Metric.ball x (δ n), |ρV s - ρV x| ∂volume := by
          have h_prod : StronglyMeasurable fun p : Space d × Space d ↦
              if dist p.2 p.1 < δ n then |ρV p.2 - ρV p.1| else 0 :=
            (Measurable.ite
              (measurableSet_lt (continuous_snd.dist continuous_fst).measurable measurable_const)
              (measurable_norm.comp
                ((hρV_meas.comp measurable_snd).sub (hρV_meas.comp measurable_fst)))
              measurable_const).stronglyMeasurable
          have h_eq : (fun x : Space d ↦ ∫ s in Metric.ball x (δ n), |ρV s - ρV x| ∂volume) =
              fun x ↦ ∫ s, (if dist s x < δ n then |ρV s - ρV x| else 0) ∂volume := by
            ext x
            rw [← integral_indicator Metric.isOpen_ball.measurableSet]
            congr 1 with s
          rw [h_eq]
          exact h_prod.integral_prod_right'.measurable
        have h_den : Measurable fun x : Space d ↦ volume.real (Metric.ball x (δ n)) := by
          have h_prod : StronglyMeasurable fun p : Space d × Space d ↦
              if dist p.2 p.1 < δ n then (1 : ℝ) else 0 :=
            (Measurable.ite
              (measurableSet_lt (continuous_snd.dist continuous_fst).measurable measurable_const)
              measurable_const measurable_const).stronglyMeasurable
          have h_eq : (fun x : Space d ↦ volume.real (Metric.ball x (δ n))) =
              fun x ↦ ∫ s, (if dist s x < δ n then (1 : ℝ) else 0) ∂volume := by
            ext x
            rw [← integral_indicator_one (μ := volume) Metric.isOpen_ball.measurableSet]
            congr 1 with s
          rw [h_eq]
          exact h_prod.integral_prod_right'.measurable
        have h_avg : Measurable fun x : Space d ↦
            ⨍ s in Metric.ball x (δ n), |ρV s - ρV x| ∂volume := by
          have h_eq : (fun x : Space d ↦ ⨍ s in Metric.ball x (δ n), |ρV s - ρV x| ∂volume) =
              fun x ↦ (volume.real (Metric.ball x (δ n)))⁻¹ *
                ∫ s in Metric.ball x (δ n), |ρV s - ρV x| ∂volume := by
            ext x; rw [setAverage_eq, smul_eq_mul]
          rw [h_eq]
          exact h_den.inv.mul h_num
        exact measurableSet_lt measurable_const h_avg
      have hE_sub_K : ∀ n, E_leb n ⊆ K_fin := by
        intro n x hx
        rw [mem_ofPred_eq] at hx
        by_cases hx2 : ε / 4 < |ρV x|
        · exact Or.inr hx2
        · push Not at hx2
          refine Or.inl ?_
          rw [mem_ofPred_eq]
          have htri : (⨍ s in Metric.ball x (δ n), |ρV s - ρV x| ∂volume) ≤
              (⨍ s in Metric.ball x (δ n), |ρV s| ∂volume) + |ρV x| := by
            have h1 : (⨍ s in Metric.ball x (δ n), |ρV s - ρV x| ∂volume) ≤
                ⨍ s in Metric.ball x (δ n), (|ρV s| + |ρV x|) ∂volume := by
              rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
              refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr ENNReal.toReal_nonneg)
              refine setIntegral_mono_ae_restrict
                (hρV_int.integrableOn.sub (integrableOn_const (hs := measure_ball_lt_top.ne))).abs
                (hρV_int.abs.integrableOn.add
                  (integrableOn_const (hs := measure_ball_lt_top.ne)))
                (ae_of_all _ fun s ↦ abs_sub _ _)
            have h2 : (⨍ s in Metric.ball x (δ n), (|ρV s| + |ρV x|) ∂volume) =
                (⨍ s in Metric.ball x (δ n), |ρV s| ∂volume) + |ρV x| := by
              rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul,
                integral_add hρV_int.abs.integrableOn
                  (integrableOn_const (hs := measure_ball_lt_top.ne)),
                setIntegral_const, smul_eq_mul, mul_add, ← mul_assoc, measureReal_def,
                inv_mul_cancel₀ (ENNReal.toReal_pos
                  (measure_ball_pos volume x (hδ_pos n)).ne' measure_ball_lt_top.ne).ne',
                one_mul]
            exact h1.trans_eq h2
          have havg_gt : ε / 4 < ⨍ s in Metric.ball x (δ n), |ρV s| ∂volume := by linarith
          have h_enn : ENNReal.ofReal (ε / 4) < ⨍⁻ s in Metric.ball x (δ n), ‖ρV s‖ₑ ∂volume := by
            have h_eq : ENNReal.ofReal (⨍ s in Metric.ball x (δ n), |ρV s| ∂volume) =
                ⨍⁻ s in Metric.ball x (δ n), ‖ρV s‖ₑ ∂volume := by
              rw [setAverage_eq, setLAverage_eq, smul_eq_mul]
              change ENNReal.ofReal (((volume (Metric.ball x (δ n))).toReal)⁻¹ *
                ∫ s in Metric.ball x (δ n), |ρV s| ∂volume) = _
              rw [ENNReal.ofReal_mul (inv_nonneg.mpr ENNReal.toReal_nonneg),
                ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos
                  (measure_ball_pos volume x (hδ_pos n)).ne' measure_ball_lt_top.ne),
                ENNReal.ofReal_toReal measure_ball_lt_top.ne,
                ofReal_integral_eq_lintegral_ofReal hρV_int.abs.integrableOn
                  (ae_of_all _ fun _ ↦ abs_nonneg _),
                div_eq_mul_inv, mul_comm (∫⁻ s in Metric.ball x (δ n), ‖ρV s‖ₑ ∂volume)]
              congr 1
              exact lintegral_congr fun s ↦ (Real.eNorm_eq_ofReal_abs _).symm
            rw [← h_eq]
            exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr havg_gt
          exact lt_of_lt_of_le h_enn (TauCeti.setLAverage_le_maximalFunction volume ρV x (hδ_pos n))
      have hrew_vol : ∀ n,
          volume (E_leb n) =
            ∫⁻ x : Space d, (E_leb n).indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂volume := fun n ↦ by
        rw [lintegral_indicator (hE_meas n), setLIntegral_one]
      simp_rw [hrew_vol]
      have hdom := tendsto_lintegral_of_dominated_convergence
        (fun x : Space d ↦ K_fin.indicator (fun _ ↦ (1 : ℝ≥0∞)) x)
        (F := fun n x ↦ (E_leb n).indicator (fun _ ↦ (1 : ℝ≥0∞)) x)
        (f := fun _ ↦ (0 : ℝ≥0∞))
        (fun n ↦ (measurable_const.indicator (hE_meas n)))
        (fun n ↦ ae_of_all _ fun x ↦ by
          by_cases hx : x ∈ E_leb n
          · simp [hx, hE_sub_K n hx]
          · simp [hx])
        (by
          rw [lintegral_indicator hK_meas, setLIntegral_one]
          exact hK_fin.ne)
        (hae_ev.mono fun x hx ↦ by
          have hev : ∀ᶠ n in atTop, (E_leb n).indicator (fun _ ↦ (1 : ℝ≥0∞)) x = 0 :=
            hx.mono fun n hn ↦ Set.indicator_of_notMem hn _
          exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
      simpa using hdom
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hmax_tend.add hleb_tend) (fun _ ↦ bot_le) (fun n ↦ ?_)
  exact (measure_mono (hsub n)).trans (measure_union_le _ _)

/-- **Lemma 3.6 (`\label{lem:convergence}`, equation `(3.42)` — almost-everywhere convergence along
`L^1`-summable density sequences)**: for any sequence of integrable functions `ρ_n` with
`∑' n, ‖ρ_n - μ_V‖_{L^1} < ∞`, for almost every `x ∈ ℝ^d` and every `δ_n > 0` with `δ_n → 0`,
`⨍ s in Metric.ball x (δ_n), |ρ_n(s) - μ_V(x)| ∂volume → 0` as `n → ∞`. -/
theorem ae_tendsto_ball_average_of_summable_densities {g V : Space d → ℝ} {α₀ : ℝ}
    (hg : IsWeaklyInteracting g) (hV : IsAdmissiblePotential V α₀)
    (hent : boltzmannEntropy (equilibriumMeasure hg hV : Measure (Space d)) < ⊤)
    {ρ : ℕ → Space d → ℝ} (hρ_int : ∀ n, Integrable (ρ n) volume)
    {δ : ℕ → ℝ} (hδ_pos : ∀ n, 0 < δ n) (hδ_zero : Tendsto δ atTop (𝓝 0))
    (hsumm : Summable (fun n ↦ ∫ s : Space d, |ρ n s - equilibriumDensity hg hV s| ∂volume)) :
    ∀ᵐ x ∂volume,
      Tendsto
        (fun n ↦ ⨍ s in Metric.ball x (δ n), |ρ n s - equilibriumDensity hg hV x| ∂volume)
        atTop (𝓝 0) := by
  let ρV : Space d → ℝ := equilibriumDensity hg hV
  let ρθ : ℕ → Space d → ℝ := ρ
  have hρV_int : Integrable ρV volume := integrable_equilibriumDensity hg hV
  have hρθ_int : ∀ n, Integrable (ρθ n) volume := hρ_int
  by_cases hd : d = 0
  · subst hd
    refine ae_of_all _ fun x ↦ ?_
    have hball_univ : ∀ n, Metric.ball x (δ n) = Set.univ := fun n ↦
      Set.eq_univ_of_forall fun s ↦ by
        rw [Metric.mem_ball, Subsingleton.elim s x, dist_self]
        exact hδ_pos n
    have havg_eq : ∀ n,
        (⨍ s in Metric.ball x (δ n), |ρθ n s - ρV x| ∂volume) =
          (volume.real (Set.univ : Set (Space 0)))⁻¹ *
            ∫ s : Space 0, |ρθ n s - ρV s| ∂volume := fun n ↦ by
      rw [hball_univ n, setAverage_eq, Measure.restrict_univ, smul_eq_mul]
      congr 2 with s
      rw [Subsingleton.elim s x]
    rw [funext havg_eq]
    simpa using hsumm.tendsto_atTop_zero.const_mul (volume.real (Set.univ : Set (Space 0)))⁻¹
  · have h0d : 0 < d := Nat.pos_of_ne_zero hd
    let e0 : Space d := EuclideanSpace.single ⟨0, h0d⟩ 1
    have he0 : (0 : Space d) ≠ e0 := fun h ↦ by
      have := congrArg (fun v : Space d ↦ v ⟨0, h0d⟩) h
      simp [e0] at this
    have _ : Nontrivial (Space d) := ⟨⟨0, e0, he0⟩⟩
    have hae_leb : ∀ᵐ x ∂volume,
        Tendsto (fun r ↦ ⨍ s in Metric.closedBall x r, ‖ρV s - ρV x‖ ∂volume) (𝓝[>] 0) (𝓝 0) :=
      IsUnifLocDoublingMeasure.ae_tendsto_average_closedBall_norm_sub volume
        hρV_int.locallyIntegrable
    -- Show for every `k : ℕ`, eventually `M(ρθ n - ρV) x ≤ 1 / (k + 1)` a.e. via Borel-Cantelli
    have hae_k : ∀ k : ℕ, ∀ᵐ x ∂volume, ∀ᶠ n in atTop,
        TauCeti.maximalFunction volume (fun s ↦ ρθ n s - ρV s) x ≤
          ENNReal.ofReal (1 / (k + 1 : ℝ)) := by
      intro k
      let A : ℕ → Set (Space d) := fun n ↦
        {x : Space d | ENNReal.ofReal (1 / (k + 1 : ℝ)) <
          TauCeti.maximalFunction volume (fun s ↦ ρθ n s - ρV s) x}
      have hsumm_A : (∑' n : ℕ, volume (A n)) ≠ ⊤ := by
        have hk_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / (k + 1 : ℝ)) :=
          ENNReal.ofReal_pos.mpr (by positivity)
        have hk_top : ENNReal.ofReal (1 / (k + 1 : ℝ)) ≠ ⊤ := ENNReal.ofReal_ne_top
        have hle_n : ∀ n, volume (A n) ≤
            (ENNReal.ofReal (1 / (k + 1 : ℝ)))⁻¹ *
              (4 ^ Module.finrank ℝ (Space d) *
                ENNReal.ofReal (∫ s : Space d, |ρθ n s - ρV s| ∂volume)) := by
          intro n
          have h1 := TauCeti.mul_measure_lt_maximalFunction_le volume (fun s ↦ ρθ n s - ρV s)
            (ENNReal.ofReal (1 / (k + 1 : ℝ)))
          have h_lin : (∫⁻ s : Space d, ‖ρθ n s - ρV s‖ₑ ∂volume) =
              ENNReal.ofReal (∫ s : Space d, |ρθ n s - ρV s| ∂volume) := by
            have hint_abs : Integrable (fun s ↦ |ρθ n s - ρV s|) volume :=
              ((hρθ_int n).sub hρV_int).abs
            rw [ofReal_integral_eq_lintegral_ofReal hint_abs
              (ae_of_all _ fun _ ↦ abs_nonneg _)]
            congr 1 with s; rw [Real.eNorm_eq_ofReal_abs]
          rw [h_lin] at h1
          calc volume (A n)
              = (ENNReal.ofReal (1 / (k + 1 : ℝ)))⁻¹ *
                  (ENNReal.ofReal (1 / (k + 1 : ℝ)) * volume (A n)) := by
                rw [← mul_assoc, ENNReal.inv_mul_cancel hk_pos.ne' hk_top, one_mul]
            _ ≤ _ := mul_le_mul_right h1 _
        have hsumm_enn : (∑' n : ℕ,
            ENNReal.ofReal (∫ s : Space d, |ρθ n s - ρV s| ∂volume)) ≠ ⊤ := by
          rw [← ENNReal.ofReal_tsum_of_nonneg
            (fun n ↦ integral_nonneg fun _ ↦ abs_nonneg _) hsumm]
          exact ENNReal.ofReal_ne_top
        refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hle_n)
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
        exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hk_pos.ne')
          (ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num)) hsumm_enn)
      have hbc := ae_eventually_notMem hsumm_A
      filter_upwards [hbc] with x hx
      filter_upwards [hx] with n hn
      exact not_lt.mp hn
    filter_upwards [hae_leb, ae_all_iff.mpr hae_k] with x hx_leb hx
    have hx_max :
        Tendsto (fun n ↦ (TauCeti.maximalFunction volume (fun s ↦ ρθ n s - ρV s) x).toReal)
          atTop (𝓝 0) := by
      refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hx k)
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
      have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hN n hn)
      rw [ENNReal.toReal_ofReal (by positivity)] at hle
      exact hle.trans_lt hk
    have h_fin_ev : ∀ᶠ n in atTop,
        TauCeti.maximalFunction volume (fun s ↦ ρθ n s - ρV s) x < ⊤ := by
      filter_upwards [hx 0] with n hn
      exact lt_of_le_of_lt hn ENNReal.ofReal_lt_top
    have h_nhds : Tendsto (fun n ↦ δ n) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hδ_zero, Eventually.of_forall hδ_pos⟩
    have h_leb_n := hx_leb.comp h_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hx_max.add h_leb_n)
      (Eventually.of_forall fun _ ↦ average_nonneg fun _ ↦ abs_nonneg _) ?_
    filter_upwards [h_fin_ev] with n h_fin
    have htri :
        (⨍ s in Metric.ball x (δ n), |ρθ n s - ρV x| ∂volume) ≤
          (⨍ s in Metric.ball x (δ n), |ρθ n s - ρV s| ∂volume) +
            ⨍ s in Metric.ball x (δ n), |ρV s - ρV x| ∂volume := by
      have h1_int : IntegrableOn (fun s ↦ |ρθ n s - ρV s|) (Metric.ball x (δ n)) volume :=
        ((hρθ_int n).sub hρV_int).abs.integrableOn
      have h2_int : IntegrableOn (fun s ↦ |ρV s - ρV x|) (Metric.ball x (δ n)) volume :=
        (hρV_int.integrableOn.sub (integrableOn_const (hs := measure_ball_lt_top.ne))).abs
      rw [← average_add h1_int h2_int,
        setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr ENNReal.toReal_nonneg)
      refine setIntegral_mono_ae_restrict
        ((hρθ_int n).integrableOn.sub (integrableOn_const (hs := measure_ball_lt_top.ne))).abs
        (h1_int.add h2_int)
        (ae_of_all _ fun s ↦ abs_sub_le (ρθ n s) (ρV s) (ρV x))
    have havg_max :
        (⨍ s in Metric.ball x (δ n), |ρθ n s - ρV s| ∂volume) ≤
          (TauCeti.maximalFunction volume (fun s ↦ ρθ n s - ρV s) x).toReal := by
      have h_eq : ENNReal.ofReal (⨍ s in Metric.ball x (δ n), |ρθ n s - ρV s| ∂volume) =
          ⨍⁻ s in Metric.ball x (δ n), ‖ρθ n s - ρV s‖ₑ ∂volume := by
        rw [setAverage_eq, setLAverage_eq, smul_eq_mul]
        change ENNReal.ofReal (((volume (Metric.ball x (δ n))).toReal)⁻¹ *
          ∫ s in Metric.ball x (δ n), |ρθ n s - ρV s| ∂volume) = _
        have hint_abs : IntegrableOn (fun s ↦ |ρθ n s - ρV s|) (Metric.ball x (δ n)) volume :=
          ((hρθ_int n).sub hρV_int).abs.integrableOn
        rw [ENNReal.ofReal_mul (inv_nonneg.mpr ENNReal.toReal_nonneg),
          ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos (measure_ball_pos volume x (hδ_pos n)).ne'
            measure_ball_lt_top.ne),
          ENNReal.ofReal_toReal measure_ball_lt_top.ne,
          ofReal_integral_eq_lintegral_ofReal hint_abs
            (ae_of_all _ fun _ ↦ abs_nonneg _),
          div_eq_mul_inv, mul_comm (∫⁻ s in Metric.ball x (δ n), ‖ρθ n s - ρV s‖ₑ ∂volume)]
        congr 1
        exact lintegral_congr fun s ↦ (Real.eNorm_eq_ofReal_abs _).symm
      have h_enn := h_eq.le.trans
        (TauCeti.setLAverage_le_maximalFunction volume (fun s ↦ ρθ n s - ρV s) x (hδ_pos n))
      exact (ENNReal.ofReal_le_iff_le_toReal h_fin.ne).mp h_enn
    have h_ball_le :
        (⨍ s in Metric.ball x (δ n), |ρV s - ρV x| ∂volume) ≤
          ⨍ s in Metric.closedBall x (δ n), ‖ρV s - ρV x‖ ∂volume := by
      rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
      have hvol_eq : volume (Metric.closedBall x (δ n)) = volume (Metric.ball x (δ n)) :=
        Measure.addHaar_closedBall_eq_addHaar_ball volume x (δ n)
      have hvol_real :
          volume.real (Metric.closedBall x (δ n)) = volume.real (Metric.ball x (δ n)) :=
        congrArg ENNReal.toReal hvol_eq
      rw [hvol_real]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr ENNReal.toReal_nonneg)
      have h_int_cb : IntegrableOn (fun s ↦ ‖ρV s - ρV x‖) (Metric.closedBall x (δ n)) volume :=
        (hρV_int.integrableOn.sub (integrableOn_const (hs := measure_closedBall_lt_top.ne))).norm
      refine setIntegral_mono_set h_int_cb
        (ae_of_all _ fun s ↦ norm_nonneg (ρV s - ρV x))
        (ae_of_all _ fun _ hx ↦ Metric.ball_subset_closedBall hx)
    have hnorm_abs :
        (⨍ s in Metric.closedBall x (δ n), ‖ρV s - ρV x‖ ∂volume) =
          ⨍ s in Metric.closedBall x (δ n), |ρV s - ρV x| ∂volume := rfl
    linarith

/-- **Lemma 3.6 (`\label{lem:convergence}`, equation `(3.42)` — almost-everywhere convergence along
`L^1`-summable sequences)**: when `∑' n, ‖μ_{θ_n} - μ_V‖_{L^1} < ∞`, for almost every
`x ∈ ℝ^d` and every `δ_n > 0` with `δ_n → 0`,
`⨍ s in Metric.ball x (δ_n), |μ_{θ_n}(s) - μ_V(x)| ∂volume → 0` as `n → ∞`. -/
theorem ae_tendsto_ball_average_of_summable {g V : Space d → ℝ} {α₀ : ℝ}
    (hg : IsWeaklyInteracting g) (hV : IsAdmissiblePotential V α₀)
    (hent : boltzmannEntropy (equilibriumMeasure hg hV : Measure (Space d)) < ⊤)
    {θ δ : ℕ → ℝ} (hθ : ∀ n, α₀ < θ n)
    (hδ_pos : ∀ n, 0 < δ n) (hδ_zero : Tendsto δ atTop (𝓝 0))
    (hsumm : Summable (fun n ↦ ∫ s : Space d,
      |thermalDensity hg hV (hθ n) s - equilibriumDensity hg hV s| ∂volume)) :
    ∀ᵐ x ∂volume,
      Tendsto
        (fun n ↦
          ⨍ s in Metric.ball x (δ n),
            |thermalDensity hg hV (hθ n) s - equilibriumDensity hg hV x| ∂volume)
        atTop (𝓝 0) :=
  ae_tendsto_ball_average_of_summable_densities hg hV hent
    (fun n ↦ integrable_thermalDensity hg hV (hθ n)) hδ_pos hδ_zero hsumm

end MicroscopicConvergence

/-! ### Remark 3.7: Asymptotics of `L_θ` and quantitative exponential tail bounds -/

section QualitativeBehavior

variable {d : ℕ}

private lemma potentialField_nonneg {g : Space d → ℝ} (hg : IsWeaklyInteracting g)
    (μ : Measure (Space d)) (x : Space d) : 0 ≤ potentialField g μ x := by
  rw [potentialField_def]
  exact integral_nonneg fun y ↦ hg.nonneg (x - y)

private lemma potentialField_le_zero {g : Space d → ℝ} (hg : IsWeaklyInteracting g)
    (μ : Measure (Space d)) [IsProbabilityMeasure μ] (x : Space d) :
    potentialField g μ x ≤ g 0 := by
  rw [potentialField_def]
  have hint : Integrable (fun y : Space d ↦ g (x - y)) μ :=
    Integrable.of_bound
      (hg.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      (g 0) (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hg.nonneg _)]; exact hg.le_zero _)
  calc ∫ y : Space d, g (x - y) ∂μ
      ≤ ∫ _ : Space d, g 0 ∂μ :=
        integral_mono hint (integrable_const _) fun y ↦ hg.le_zero (x - y)
    _ = g 0 := by simp

private lemma integrable_exp_thermal_exponent {g V : Space d → ℝ} {α₀ : ℝ}
    (hg : IsWeaklyInteracting g) (hV : IsAdmissiblePotential V α₀)
    {θ : ℝ} (hθ : α₀ < θ) :
    Integrable
      (fun x : Space d ↦
        Real.exp (-θ * (2 * potentialField g (thermalEquilibriumMeasure hg hV hθ) x + V x)))
      volume := by
  have hint := (integrable_thermalDensity hg hV hθ).const_mul (thermalNormalization hg hV hθ)
  refine hint.congr (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [thermalDensity_def, ← mul_assoc, mul_inv_cancel₀ (thermalNormalization_pos hg hV hθ).ne',
    one_mul]

/-- **Remark 3.7 (`\label{rem:qual}`, equation `(3.44)`)**: under `ent[μ_V] < ∞`,
`-θ_n⁻¹ log L_{θ_n} → 2 c_∞` as `θ_n → ∞` (`α₀ < θ_n`). -/
theorem tendsto_neg_log_thermalNormalization {g V : Space d → ℝ} {α₀ : ℝ}
    (hg : IsWeaklyInteracting g) (hV : IsAdmissiblePotential V α₀)
    (hent : boltzmannEntropy (equilibriumMeasure hg hV : Measure (Space d)) < ⊤)
    {θ : ℕ → ℝ} (hθ : ∀ n, α₀ < θ n) (hθ_top : Tendsto θ atTop atTop) :
    Tendsto (fun n ↦ -(θ n)⁻¹ * Real.log (thermalNormalization hg hV (hθ n)))
      atTop (𝓝 (2 * equilibriumConstant hg hV)) := by
  let μV := equilibriumMeasure hg hV
  let μθ : ℕ → ProbabilityMeasure (Space d) := fun n ↦ thermalEquilibriumMeasure hg hV (hθ n)
  let c_inf : ℝ := equilibriumConstant hg hV
  let E₀ : Set (Space d) := {x : Space d | 2 * potentialField g μV x + V x = 2 * c_inf}
  have hpotV_meas : Measurable (potentialField g μV) := by
    have hcont : Continuous (potentialField g μV) := by
      refine continuous_of_dominated (bound := fun _ ↦ g 0)
        (fun x ↦ (hg.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
        (fun x ↦ ae_of_all _ fun y ↦ ?_) (integrable_const (g 0))
        (ae_of_all _ fun y ↦ hg.continuous.comp (continuous_id.sub continuous_const))
      rw [Real.norm_eq_abs, abs_of_nonneg (hg.nonneg _)]; exact hg.le_zero _
    exact hcont.measurable
  have hE₀_meas : MeasurableSet E₀ :=
    measurableSet_eq_fun ((measurable_const.mul hpotV_meas).add hV.lsc.measurable) measurable_const
  have hμV_E₀_compl : (μV : Measure (Space d)) E₀ᶜ = 0 := by
    have hae := equilibrium_euler_lagrange_ae_eq hg hV
    rw [ae_iff] at hae
    refine le_antisymm ?_ bot_le
    refine le_trans (measure_mono fun x hx ↦ ?_) hae.le
    simp only [E₀, mem_compl_iff, mem_ofPred_eq, c_inf] at hx ⊢
    intro h'
    apply hx
    linarith
  have hμV_E₀_ne : (μV : Measure (Space d)) E₀ ≠ 0 := by
    have huniv : (μV : Measure (Space d)) Set.univ = 1 := measure_univ
    rw [← measure_add_measure_compl hE₀_meas, hμV_E₀_compl, add_zero] at huniv
    simp [huniv]
  have hvol_E₀_ne : volume E₀ ≠ 0 := fun h0 ↦
    hμV_E₀_ne (((boltzmannEntropy_lt_top_iff _).mp hent).1 h0)
  have hunion : E₀ = ⋃ R : ℕ, (E₀ ∩ Metric.closedBall (0 : Space d) (R + 1 : ℝ)) := by
    ext x
    simp only [mem_iUnion, mem_inter_iff, Metric.mem_closedBall, dist_zero_right]
    refine ⟨fun hx ↦ ?_, fun ⟨_, hx, _⟩ ↦ hx⟩
    obtain ⟨R, hR⟩ := exists_nat_gt ‖x‖
    exact ⟨R, hx, by linarith⟩
  have hex_R : ∃ R : ℕ, volume (E₀ ∩ Metric.closedBall (0 : Space d) (R + 1 : ℝ)) ≠ 0 := by
    by_contra! hall
    apply hvol_E₀_ne
    rw [hunion]
    exact measure_iUnion_null hall
  obtain ⟨R, hR_ne⟩ := hex_R
  let S₀ : Set (Space d) := E₀ ∩ Metric.closedBall (0 : Space d) (R + 1 : ℝ)
  have hS₀_meas : MeasurableSet S₀ := hE₀_meas.inter measurableSet_closedBall
  have hS₀_pos : 0 < volume S₀ := pos_iff_ne_zero.mpr hR_ne
  have hS₀_lt_top : volume S₀ < ⊤ :=
    (measure_mono Set.inter_subset_right).trans_lt measure_closedBall_lt_top
  have hS₀_real_pos : 0 < volume.real S₀ := ENNReal.toReal_pos hR_ne hS₀_lt_top.ne
  let C₀ : ℝ := ∫ x : Space d, Real.exp (-α₀ * V x) ∂volume
  have hC₀_pos : 0 < C₀ := by
    have _ : IsFiniteMeasure (refExpMeasure V α₀) := isFiniteMeasure_refExpMeasure hV
    have h1 : (refExpMeasure V α₀ Set.univ).toReal = C₀ := by
      rw [refExpMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal hV.exp_integrable
          (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ (Real.exp_pos _).le)]
    rw [← h1]
    exact refExpMeasure_univ_pos hV
  have hunif := tendsto_potentialField_thermal_uniform hg hV hent hθ hθ_top
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  have hev_unif : ∀ᶠ n in atTop,
      sSup
        (Set.range fun x : Space d ↦
          |potentialField g (μθ n) x - potentialField g μV x|) < ε / 4 :=
    hunif.eventually_lt_const (by linarith)
  have hev_lo : ∀ᶠ n in atTop,
      2 * c_inf - ε <
        ((θ n - α₀) / θ n) * (2 * c_inf - ε / 2) - (θ n)⁻¹ * Real.log C₀ := by
    have hlim : Tendsto (fun n ↦
        ((θ n - α₀) / θ n) * (2 * c_inf - ε / 2) - (θ n)⁻¹ * Real.log C₀)
        atTop (𝓝 (2 * c_inf - ε / 2)) := by
      have h1 : Tendsto (fun n ↦ (θ n - α₀) / θ n) atTop (𝓝 1) := by
        have hrew : ∀ᶠ n in atTop, (θ n - α₀) / θ n = 1 - α₀ * (θ n)⁻¹ := by
          filter_upwards [hθ_top.eventually_gt_atTop 0] with n hn
          field_simp [hn.ne']
        refine Tendsto.congr' (hrew.mono fun _ h ↦ h.symm) ?_
        simpa using tendsto_const_nhds.sub
          ((tendsto_inv_atTop_zero.comp hθ_top).const_mul α₀)
      have h2 : Tendsto (fun n ↦ (θ n)⁻¹ * Real.log C₀) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.comp hθ_top).mul_const (Real.log C₀)
      simpa using (h1.mul_const (2 * c_inf - ε / 2)).sub h2
    exact hlim.eventually (eventually_gt_nhds (by linarith))
  have hev_hi : ∀ᶠ n in atTop,
      (2 * c_inf + ε / 2) - (θ n)⁻¹ * Real.log (volume.real S₀) < 2 * c_inf + ε := by
    have hlim : Tendsto (fun n ↦
        (2 * c_inf + ε / 2) - (θ n)⁻¹ * Real.log (volume.real S₀))
        atTop (𝓝 (2 * c_inf + ε / 2)) := by
      have h2 : Tendsto (fun n ↦ (θ n)⁻¹ * Real.log (volume.real S₀)) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.comp hθ_top).mul_const (Real.log (volume.real S₀))
      simpa using tendsto_const_nhds.sub h2
    exact hlim.eventually (eventually_lt_nhds (by linarith))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hev_unif.and (hev_lo.and hev_hi))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hunif_n, hlo_n, hhi_n⟩ := hN n hn
  have hθn_pos : 0 < θ n := lt_trans hV.alpha_pos (hθ n)
  have hL_pos : 0 < thermalNormalization hg hV (hθ n) := thermalNormalization_pos hg hV (hθ n)
  have hdiff_pt : ∀ x : Space d,
      |potentialField g (μθ n) x - potentialField g μV x| ≤ ε / 4 := by
    intro x
    have hbdd : BddAbove
        (Set.range fun y : Space d ↦ |potentialField g (μθ n) y - potentialField g μV y|) := by
      refine ⟨2 * g 0, ?_⟩
      rintro _ ⟨y, rfl⟩
      calc |potentialField g (μθ n) y - potentialField g μV y|
          ≤ |potentialField g (μθ n) y| + |potentialField g μV y| := abs_sub _ _
        _ = potentialField g (μθ n) y + potentialField g μV y := by
            rw [abs_of_nonneg (potentialField_nonneg hg _ y),
              abs_of_nonneg (potentialField_nonneg hg _ y)]
        _ ≤ g 0 + g 0 :=
            add_le_add (potentialField_le_zero hg _ y) (potentialField_le_zero hg _ y)
        _ = 2 * g 0 := by ring
    exact (le_csSup hbdd ⟨x, rfl⟩).trans hunif_n.le
  have hL_upper : thermalNormalization hg hV (hθ n) ≤
      Real.exp (-(θ n - α₀) * (2 * c_inf - ε / 2)) * C₀ := by
    rw [thermalNormalization_def]
    rw [← integral_const_mul]
    refine integral_mono (integrable_exp_thermal_exponent hg hV (hθ n))
      (hV.exp_integrable.const_mul _) fun x ↦ ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hel : 2 * c_inf ≤ 2 * potentialField g μV x + V x := by
      have := equilibrium_euler_lagrange_ge hg hV x
      dsimp only [c_inf]; linarith
    have h_hx : potentialField g μV x - ε / 4 ≤ potentialField g (μθ n) x := by
      linarith [neg_abs_le (potentialField g (μθ n) x - potentialField g μV x), hdiff_pt x]
    have h_pot_ge : 2 * c_inf - ε / 2 ≤ 2 * potentialField g (μθ n) x + V x := by linarith
    have h_a_nonneg : 0 ≤ α₀ * (2 * potentialField g (μθ n) x) :=
      mul_nonneg hV.alpha_pos.le (mul_nonneg (by norm_num) (potentialField_nonneg hg _ x))
    nlinarith [sub_nonneg.mpr (hθ n).le]
  have hL_lower : volume.real S₀ * Real.exp (-θ n * (2 * c_inf + ε / 2)) ≤
      thermalNormalization hg hV (hθ n) := by
    have hset_le : volume.real S₀ * Real.exp (-θ n * (2 * c_inf + ε / 2)) ≤
        ∫ x in S₀,
          Real.exp (-θ n * (2 * potentialField g (μθ n) x + V x)) ∂volume := by
      have hconst : volume.real S₀ * Real.exp (-θ n * (2 * c_inf + ε / 2)) =
          ∫ _ in S₀, Real.exp (-θ n * (2 * c_inf + ε / 2)) ∂volume := by
        rw [setIntegral_const, smul_eq_mul]
      rw [hconst]
      refine setIntegral_mono_on (integrableOn_const hS₀_lt_top.ne)
        (integrable_exp_thermal_exponent hg hV (hθ n)).integrableOn hS₀_meas fun x hx ↦ ?_
      refine Real.exp_le_exp.mpr ?_
      have hx_eq : 2 * potentialField g μV x + V x = 2 * c_inf := hx.1
      have h_hx : potentialField g (μθ n) x ≤ potentialField g μV x + ε / 4 := by
        linarith [le_abs_self (potentialField g (μθ n) x - potentialField g μV x), hdiff_pt x]
      have h_pot_le : 2 * potentialField g (μθ n) x + V x ≤ 2 * c_inf + ε / 2 := by linarith
      nlinarith
    refine hset_le.trans ?_
    rw [thermalNormalization_def]
    exact setIntegral_le_integral (integrable_exp_thermal_exponent hg hV (hθ n))
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
  have hlog_upper := Real.log_le_log hL_pos hL_upper
  rw [Real.log_mul (Real.exp_pos _).ne' hC₀_pos.ne', Real.log_exp] at hlog_upper
  have hlog_lower := Real.log_le_log
    (mul_pos hS₀_real_pos (Real.exp_pos _)) hL_lower
  rw [Real.log_mul hS₀_real_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog_lower
  have hinv_pos : 0 < (θ n)⁻¹ := inv_pos.mpr hθn_pos
  have h_est1 : ((θ n - α₀) / θ n) * (2 * c_inf - ε / 2) - (θ n)⁻¹ * Real.log C₀ ≤
      -(θ n)⁻¹ * Real.log (thermalNormalization hg hV (hθ n)) := by
    have hmul := mul_le_mul_of_nonneg_left hlog_upper hinv_pos.le
    have hcancel : (θ n)⁻¹ * (-(θ n - α₀) * (2 * c_inf - ε / 2)) =
        -((θ n - α₀) / θ n) * (2 * c_inf - ε / 2) := by
      field_simp [hθn_pos.ne']
    linarith
  have h_est2 : -(θ n)⁻¹ * Real.log (thermalNormalization hg hV (hθ n)) ≤
      (2 * c_inf + ε / 2) - (θ n)⁻¹ * Real.log (volume.real S₀) := by
    have hmul := mul_le_mul_of_nonneg_left hlog_lower hinv_pos.le
    have hcancel : (θ n)⁻¹ * (-θ n * (2 * c_inf + ε / 2)) = -(2 * c_inf + ε / 2) := by
      field_simp [hθn_pos.ne']
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **Remark 3.7 (`\label{rem:qual}`, equations `(3.45)`–`(3.47)`)**: under `ent[μ_V] < ∞`,
there exists `c : ℝ → ℝ` with `c θ → c_∞` as `θ → ∞` such that for all `α₀ < θ ≤ θ'` and
`x : Space d`,
`μ_{θ'}(x) ≤ exp(-θ' (2 h^{μ_V}(x) + V(x) - 2 c(θ)))`. -/
theorem thermalDensity_le_exp_bound {g V : Space d → ℝ} {α₀ : ℝ}
    (hg : IsWeaklyInteracting g) (hV : IsAdmissiblePotential V α₀)
    (hent : boltzmannEntropy (equilibriumMeasure hg hV : Measure (Space d)) < ⊤) :
    ∃ c : ℝ → ℝ,
      Tendsto c atTop (𝓝 (equilibriumConstant hg hV)) ∧
      ∀ {θ θ' : ℝ}, α₀ < θ → ∀ (hθ' : α₀ < θ'), θ ≤ θ' → ∀ x : Space d,
        thermalDensity hg hV hθ' x ≤
          Real.exp (-θ' * (2 * potentialField g (equilibriumMeasure hg hV) x + V x - 2 * c θ)) := by
  let μV := equilibriumMeasure hg hV
  let c_inf : ℝ := equilibriumConstant hg hV
  let err : ∀ (t : ℝ), α₀ < t → ℝ := fun t ht ↦
    -(2 * t)⁻¹ * Real.log (thermalNormalization hg hV ht) +
      sSup
        (Set.range fun x : Space d ↦
          |potentialField g μV x - potentialField g (thermalEquilibriumMeasure hg hV ht) x|)
  have herr_seq : ∀ {t : ℕ → ℝ} (ht : ∀ n, α₀ < t n), Tendsto t atTop atTop →
      Tendsto (fun n ↦ err (t n) (ht n)) atTop (𝓝 c_inf) := by
    intro t ht ht_top
    have h1 := (tendsto_neg_log_thermalNormalization hg hV hent ht ht_top).const_mul (2 : ℝ)⁻¹
    have h1_rew : (fun n ↦ (2 : ℝ)⁻¹ * (-(t n)⁻¹ * Real.log (thermalNormalization hg hV (ht n)))) =
        fun n ↦ -(2 * t n)⁻¹ * Real.log (thermalNormalization hg hV (ht n)) := by
      ext n; ring
    rw [h1_rew, show (2 : ℝ)⁻¹ * (2 * c_inf) = c_inf by ring] at h1
    have h2 := tendsto_potentialField_thermal_uniform hg hV hent ht ht_top
    have h2' :
        Tendsto
          (fun n ↦
            sSup
              (Set.range fun x : Space d ↦
                |potentialField g μV x -
                  potentialField g (thermalEquilibriumMeasure hg hV (ht n)) x|))
          atTop (𝓝 0) := by
      convert h2 using 4
      ext x
      exact abs_sub_comm (potentialField g μV x) _
    simpa [err] using h1.add h2'
  have hex_T₀ : ∃ T₀ : ℝ, max 1 (α₀ + 1) ≤ T₀ ∧
      ∀ (t : ℝ) (ht : α₀ < t), T₀ ≤ t → |err t ht - c_inf| ≤ 1 := by
    by_contra! hno
    have hex_seq : ∀ n : ℕ, ∃ (t : ℝ) (ht : α₀ < t),
        max (max 1 (α₀ + 1)) (n + 1 : ℝ) ≤ t ∧ 1 < |err t ht - c_inf| := by
      intro n
      obtain ⟨t, ht, hge, hgt⟩ := hno (max (max 1 (α₀ + 1)) (n + 1 : ℝ)) (le_max_left _ _)
      exact ⟨t, ht, hge, hgt⟩
    choose t ht hge hgt using hex_seq
    have ht_top : Tendsto t atTop atTop :=
      tendsto_atTop_mono (fun n ↦ (le_max_right _ _).trans (hge n))
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hlim := herr_seq ht ht_top
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim 1 one_pos
    have hN_lt := hN N le_rfl
    rw [Real.dist_eq] at hN_lt
    linarith [hgt N]
  obtain ⟨T₀, hT₀_ge, hT₀_bnd⟩ := hex_T₀
  have hT₀_pos : 0 < T₀ := lt_of_lt_of_le zero_lt_one ((le_max_left 1 (α₀ + 1)).trans hT₀_ge)
  let M_low : ℝ := Real.exp (-2 * T₀ * g 0) * ∫ x : Space d, Real.exp (-T₀ * V x) ∂volume
  have hint_T₀ : Integrable (fun x : Space d ↦ Real.exp (-T₀ * V x)) volume := by
    refine hV.exp_integrable.mono'
      ((measurable_const.mul hV.lsc.measurable).exp.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.mpr ?_
    nlinarith [hV.nonneg x, (le_max_right 1 (α₀ + 1)).trans hT₀_ge]
  have hM_low_pos : 0 < M_low := by
    refine mul_pos (Real.exp_pos _) ?_
    have hV_T₀ : IsAdmissiblePotential V T₀ :=
      { lsc := hV.lsc
        nonneg := hV.nonneg
        coercive := hV.coercive
        alpha_pos := hT₀_pos
        exp_integrable := hint_T₀
        bddAbove_compact := hV.bddAbove_compact }
    have _ : IsFiniteMeasure (refExpMeasure V T₀) := isFiniteMeasure_refExpMeasure hV_T₀
    have h1 : (refExpMeasure V T₀ Set.univ).toReal =
        ∫ x : Space d, Real.exp (-T₀ * V x) ∂volume := by
      rw [refExpMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal hint_T₀ (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ (Real.exp_pos _).le)]
    rw [← h1]
    exact refExpMeasure_univ_pos hV_T₀
  have hL_ge_M : ∀ (t : ℝ) (ht : α₀ < t), t ≤ T₀ → M_low ≤ thermalNormalization hg hV ht := by
    intro t ht ht_le
    have ht_pos : 0 < t := lt_trans hV.alpha_pos ht
    rw [thermalNormalization_def]
    have hrew : M_low = ∫ x : Space d, Real.exp (-T₀ * (2 * g 0 + V x)) ∂volume := by
      dsimp only [M_low]
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [← Real.exp_add]
      congr 1; ring
    have hint_M : Integrable (fun x : Space d ↦ Real.exp (-T₀ * (2 * g 0 + V x))) volume := by
      refine (hint_T₀.const_mul (Real.exp (-2 * T₀ * g 0))).congr (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [← Real.exp_add]
      congr 1; ring
    rw [hrew]
    refine integral_mono hint_M (integrable_exp_thermal_exponent hg hV ht)
      fun x ↦ Real.exp_le_exp.mpr ?_
    have hpot : 0 ≤ 2 * potentialField g (thermalEquilibriumMeasure hg hV ht) x + V x :=
      add_nonneg (mul_nonneg (by norm_num) (potentialField_nonneg hg _ x)) (hV.nonneg x)
    have hpot_hi : 2 * potentialField g (thermalEquilibriumMeasure hg hV ht) x + V x ≤
        2 * g 0 + V x := by
      linarith [potentialField_le_zero hg (thermalEquilibriumMeasure hg hV ht) x]
    nlinarith
  let tailSet : ℝ → Set ℝ := fun θ ↦
    {y : ℝ | ∃ (t : ℝ) (ht : α₀ < t), θ ≤ t ∧ y = err t ht}
  have htail_ne : ∀ {θ : ℝ} (hθ : α₀ < θ), (tailSet θ).Nonempty := by
    intro θ hθ
    exact ⟨err θ hθ, θ, hθ, le_rfl, rfl⟩
  have htail_bdd : ∀ {θ : ℝ} (hθ : α₀ < θ), BddAbove (tailSet θ) := by
    intro θ hθ
    have hθ_pos : 0 < θ := lt_trans hV.alpha_pos hθ
    refine ⟨max (c_inf + 1) ((2 * θ)⁻¹ * |Real.log M_low| + g 0), ?_⟩
    rintro _ ⟨t, ht, hθ_le, rfl⟩
    have ht_pos : 0 < t := lt_trans hV.alpha_pos ht
    by_cases htT₀ : T₀ ≤ t
    · exact le_trans (by linarith [le_abs_self (err t ht - c_inf), hT₀_bnd t ht htT₀])
        (le_max_left _ _)
    · push Not at htT₀
      refine le_trans ?_ (le_max_right _ _)
      have hL_ge := hL_ge_M t ht htT₀.le
      have hlog_ge := Real.log_le_log hM_low_pos hL_ge
      have hterm1 : -(2 * t)⁻¹ * Real.log (thermalNormalization hg hV ht) ≤
          (2 * θ)⁻¹ * |Real.log M_low| := by
        have h1 : -(2 * t)⁻¹ * Real.log (thermalNormalization hg hV ht) ≤
            (2 * t)⁻¹ * (-Real.log M_low) := by
          have := mul_le_mul_of_nonneg_left hlog_ge
            (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 * t))
          linarith
        have h2 : (2 * t)⁻¹ * (-Real.log M_low) ≤ (2 * t)⁻¹ * |Real.log M_low| :=
          mul_le_mul_of_nonneg_left (neg_le_abs _) (inv_nonneg.mpr (by positivity))
        have h3 : (2 * t)⁻¹ * |Real.log M_low| ≤ (2 * θ)⁻¹ * |Real.log M_low| := by
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          exact inv_anti₀ (by positivity) (by linarith)
        linarith
      have hterm2 :
          sSup
            (Set.range fun x : Space d ↦
              |potentialField g μV x - potentialField g (thermalEquilibriumMeasure hg hV ht) x|) ≤
          g 0 := by
        refine csSup_le (Set.range_nonempty _) ?_
        rintro _ ⟨x, rfl⟩
        rw [abs_le]
        constructor <;>
          linarith [potentialField_nonneg hg μV x, potentialField_le_zero hg μV x,
            potentialField_nonneg hg (thermalEquilibriumMeasure hg hV ht) x,
            potentialField_le_zero hg (thermalEquilibriumMeasure hg hV ht) x]
      dsimp only [err]
      linarith
  let c : ℝ → ℝ := fun θ ↦ if hθ : α₀ < θ then sSup (tailSet θ) else c_inf
  refine ⟨c, ?_, ?_⟩
  · refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    have hex_Θ : ∃ Θ : ℝ, α₀ + 1 ≤ Θ ∧
        ∀ (t : ℝ) (ht : α₀ < t), Θ ≤ t → |err t ht - c_inf| ≤ ε / 2 := by
      by_contra! hno
      have hex_seq : ∀ n : ℕ, ∃ (t : ℝ) (ht : α₀ < t),
          max (α₀ + 1) (n + 1 : ℝ) ≤ t ∧ ε / 2 < |err t ht - c_inf| := by
        intro n
        obtain ⟨t, ht, hge, hgt⟩ := hno (max (α₀ + 1) (n + 1 : ℝ)) (le_max_left _ _)
        exact ⟨t, ht, hge, hgt⟩
      choose t ht hge hgt using hex_seq
      have ht_top : Tendsto t atTop atTop :=
        tendsto_atTop_mono (fun n ↦ (le_max_right _ _).trans (hge n))
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hlim := herr_seq ht ht_top
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (ε / 2) (half_pos hε)
      have hN_lt := hN N le_rfl
      rw [Real.dist_eq] at hN_lt
      linarith [hgt N]
    obtain ⟨Θ, hΘ_ge1, hΘ_bnd⟩ := hex_Θ
    refine ⟨Θ, fun θ hθ_ge ↦ ?_⟩
    have hθ : α₀ < θ := lt_of_lt_of_le (by linarith) (hΘ_ge1.trans hθ_ge)
    have hc_eq : c θ = sSup (tailSet θ) := by simp only [c, hθ, ↓reduceDIte]
    rw [Real.dist_eq, hc_eq, abs_lt]
    constructor
    · have hle_sup : err θ hθ ≤ sSup (tailSet θ) :=
        le_csSup (htail_bdd hθ) ⟨θ, hθ, le_rfl, rfl⟩
      have hbnd := hΘ_bnd θ hθ hθ_ge
      linarith [neg_abs_le (err θ hθ - c_inf)]
    · have hsup_le : sSup (tailSet θ) ≤ c_inf + ε / 2 := by
        refine csSup_le (htail_ne hθ) ?_
        rintro _ ⟨t, ht, hθ_le, rfl⟩
        have hbnd := hΘ_bnd t ht (hθ_ge.trans hθ_le)
        linarith [le_abs_self (err t ht - c_inf)]
      linarith
  · intro θ θ' hθ hθ' hle x
    have hθ'_pos : 0 < θ' := lt_trans hV.alpha_pos hθ'
    rw [thermalDensity_def]
    have hL'_pos : 0 < thermalNormalization hg hV hθ' := thermalNormalization_pos hg hV hθ'
    have hrew_lhs :
        (thermalNormalization hg hV hθ')⁻¹ *
          Real.exp (-θ' * (2 * potentialField g (thermalEquilibriumMeasure hg hV hθ') x + V x)) =
        Real.exp (-θ' * (2 * potentialField g (thermalEquilibriumMeasure hg hV hθ') x + V x +
          θ'⁻¹ * Real.log (thermalNormalization hg hV hθ'))) := by
      have hinv : (thermalNormalization hg hV hθ')⁻¹ =
          Real.exp (-Real.log (thermalNormalization hg hV hθ')) := by
        rw [Real.exp_neg, Real.exp_log hL'_pos]
      rw [hinv, ← Real.exp_add]
      congr 1
      field_simp [hθ'_pos.ne']; ring
    rw [hrew_lhs]
    refine Real.exp_le_exp.mpr ?_
    have herr_le_c : err θ' hθ' ≤ c θ := by
      have hc_eq : c θ = sSup (tailSet θ) := by simp only [c, hθ, ↓reduceDIte]
      rw [hc_eq]
      exact le_csSup (htail_bdd hθ) ⟨θ', hθ', hle, rfl⟩
    have hsup_bdd : BddAbove
        (Set.range fun y : Space d ↦
          |potentialField g μV y - potentialField g (thermalEquilibriumMeasure hg hV hθ') y|) := by
      refine ⟨2 * g 0, ?_⟩
      rintro _ ⟨y, rfl⟩
      rw [abs_le]
      constructor <;>
        linarith [potentialField_nonneg hg μV y, potentialField_le_zero hg μV y,
          potentialField_nonneg hg (thermalEquilibriumMeasure hg hV hθ') y,
          potentialField_le_zero hg (thermalEquilibriumMeasure hg hV hθ') y]
    have hdiff_le :
        potentialField g μV x - potentialField g (thermalEquilibriumMeasure hg hV hθ') x ≤
        sSup
          (Set.range fun y : Space d ↦
            |potentialField g μV y - potentialField g (thermalEquilibriumMeasure hg hV hθ') y|) :=
      (le_abs_self _).trans (le_csSup hsup_bdd ⟨x, rfl⟩)
    have h_two_err :
        2 * err θ' hθ' =
          -(θ')⁻¹ * Real.log (thermalNormalization hg hV hθ') +
            2 * sSup
              (Set.range fun y : Space d ↦
                |potentialField g μV y -
                  potentialField g (thermalEquilibriumMeasure hg hV hθ') y|) := by
      dsimp only [err]
      field_simp [hθ'_pos.ne']
    nlinarith

end QualitativeBehavior

end Papers.arxiv_2405_02625
