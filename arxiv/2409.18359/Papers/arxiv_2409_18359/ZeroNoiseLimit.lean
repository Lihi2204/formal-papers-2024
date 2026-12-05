module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Molinaro, Samuel Lanthaler, Bogdan
   Raonić, Tobias Rohner, Victor Armegioiu, Stephan Simonis, Dana Grund, Yannick Ramic, Zhong Yi
   Wan, Fei Sha, Siddhartha Mishra, Leonardo Zepeda-Núñez, "Generative AI for fast and accurate
   statistical computation of fluids", arXiv:2409.18359 (v1), https://arxiv.org/abs/2409.18359.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_18359.OptimalDenoiser

/-!
# Zero-Noise Limit of the Optimal Denoiser (`prop:1`)

Zero-noise convergence of the Gaussian posterior optimal denoiser $D_{\mathrm{opt}}(w; \sigma)$
to the unique closest point $w^\ast$ in the support of a finite Borel measure $\nu$, proved with
no bounded-support, compact-support, or moment assumptions.

## Main declarations

* `Papers.arxiv_2409_18359.gaussianWeight_neg`, `Papers.arxiv_2409_18359.partitionFun_neg`,
  `Papers.arxiv_2409_18359.posteriorMeasure_neg`, `Papers.arxiv_2409_18359.optimalDenoiser_neg`,
  `Papers.arxiv_2409_18359.condOptimalDenoiser_neg`: sign symmetry in $\sigma$.
* `Papers.arxiv_2409_18359.tendsto_optimalDenoiser_zero_noise`,
  `Papers.arxiv_2409_18359.tendsto_optimalDenoiser_zero_noise_nhdsNE`: one-sided ($\sigma \to
  0^+$) and punctured ($\sigma \to 0, \sigma \ne 0$) zero-noise convergence under local separation.
* `Papers.arxiv_2409_18359.tendsto_optimalDenoiser_zero_noise_of_isCompact_unique_closest`,
  `Papers.arxiv_2409_18359.tendsto_optimalDenoiser_zero_noise_of_isCompact_unique_closest_nhdsNE`:
  compact-support corollaries valid in arbitrary separable Hilbert spaces without `[ProperSpace E]`.
* `Papers.arxiv_2409_18359.tendsto_optimalDenoiser_zero_noise_of_isClosed_unique_closest`,
  `Papers.arxiv_2409_18359.tendsto_optimalDenoiser_zero_noise_of_isClosed_unique_closest_nhdsNE`,
  `Papers.arxiv_2409_18359.tendsto_condOptimalDenoiser_zero_noise`: full SI Proposition `prop:1`
  for closed-support finite measures and conditional optimal denoisers.

## Source correspondence

Corresponds to `Arxiv2/06SL.tex` (`arXiv:2409.18359v1`),
SI Section 2.4.1 (`prop:1`, lines 1448–1457, proof lines 1517–1584).
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2409_18359

section SignSymmetry

variable {E : Type*} [NormedAddCommGroup E]

/-- Sign symmetry of the Gaussian weight in $\sigma$. -/
theorem gaussianWeight_neg (σ : ℝ) (u w : E) :
    gaussianWeight (-σ) u w = gaussianWeight σ u w := by simp only [gaussianWeight_def, neg_sq]
/-- Sign symmetry of the Gaussian partition function in $\sigma$. -/
theorem partitionFun_neg [MeasurableSpace E] (ν : Measure E) (σ : ℝ) (w : E) :
    partitionFun ν (-σ) w = partitionFun ν σ w := by
  simp only [partitionFun_def, gaussianWeight_neg]
/-- Sign symmetry of the Gaussian posterior measure in $\sigma$. -/
theorem posteriorMeasure_neg [MeasurableSpace E] (ν : Measure E) (σ : ℝ) (w : E) :
    posteriorMeasure ν (-σ) w = posteriorMeasure ν σ w := by
  simp only [posteriorMeasure_def, partitionFun_neg, gaussianWeight_neg]

/-- Sign symmetry of the optimal denoiser in $\sigma$. -/
theorem optimalDenoiser_neg [MeasurableSpace E] [NormedSpace ℝ E]
    (ν : Measure E) (σ : ℝ) (w : E) :
    optimalDenoiser ν (-σ) w = optimalDenoiser ν σ w := by
  simp only [optimalDenoiser_def, posteriorMeasure_neg]

/-- Sign symmetry of the conditional optimal denoiser in $\sigma$. -/
theorem condOptimalDenoiser_neg {X : Type*} [MeasurableSpace E] [NormedSpace ℝ E]
    (P : X → Measure E) (σ : ℝ) (w : E) (ubar : X) :
    condOptimalDenoiser P (-σ) w ubar = condOptimalDenoiser P σ w ubar :=
  optimalDenoiser_neg (P ubar) σ w

private lemma optimalDenoiser_abs [MeasurableSpace E] [NormedSpace ℝ E]
    (ν : Measure E) (σ : ℝ) (w : E) :
    optimalDenoiser ν |σ| w = optimalDenoiser ν σ w := by
  rcases le_total 0 σ with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, optimalDenoiser_neg]

private lemma tendsto_optimalDenoiser_nhdsNE_of_nhdsGT [MeasurableSpace E] [NormedSpace ℝ E]
    {ν : Measure E} {w w_star : E}
    (h : Tendsto (fun σ : ℝ ↦ optimalDenoiser ν σ w) (𝓝[>] 0) (𝓝 w_star)) :
    Tendsto (fun σ : ℝ ↦ optimalDenoiser ν σ w) (𝓝[≠] 0) (𝓝 w_star) := by
  have habs : Tendsto (fun σ : ℝ ↦ |σ|) (𝓝[≠] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
      (eventually_of_mem self_mem_nhdsWithin fun σ (hσ : σ ≠ 0) ↦ abs_pos.mpr hσ)
  simpa only [Function.comp_def, optimalDenoiser_abs] using h.comp habs
end SignSymmetry
section ZeroNoiseLimit

/-- Helper limit: for any $c > 0$, $\lim_{\sigma \to 0^+} \exp(-c / (2\sigma^2)) = 0$. -/
private lemma tendsto_exp_neg_div_two_sq_nhdsGT_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun σ : ℝ ↦ Real.exp (-c / (2 * σ ^ 2))) (𝓝[>] 0) (𝓝 0) := by
  have hsq : Tendsto (fun σ : ℝ ↦ σ ^ 2) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
      (eventually_of_mem self_mem_nhdsWithin fun _ (h : 0 < _) ↦ sq_pos_of_pos h)
  simp_rw [show ∀ σ : ℝ, -c / (2 * σ ^ 2) = -((c / 2) * (σ ^ 2)⁻¹) from fun σ ↦ by ring]
  exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    ((Tendsto.const_mul_atTop (half_pos hc) tendsto_inv_nhdsGT_zero).comp hsq))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E] [SecondCountableTopology E] [CompleteSpace E]

/-- **Zero-noise convergence of the optimal denoiser to the unique closest point in the support**:
if $\nu$ is any finite measure (with no bounded-support or moment assumption) and $w \in E$ has a
unique closest point $w^\ast$ in the support of $\nu$ (so $\nu(B_r(w^\ast)) > 0$ for all $r > 0$,
and for every $\delta > 0$ there exists $\eta > 0$ such that
$\nu(\{u \mid \|u - w\| < \|w^\ast - w\| + \eta\} \setminus B_\delta(w^\ast)) = 0$), then
$$\lim_{\sigma \to 0^+} D_{\mathrm{opt}}(w; \sigma) = w^\ast.$$ -/
theorem tendsto_optimalDenoiser_zero_noise {ν : Measure E} [IsFiniteMeasure ν] {w w_star : E}
    (hball_pos : ∀ r : ℝ, 0 < r → 0 < ν (Metric.ball w_star r))
    (hclosest : ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧
      ∀ᵐ u ∂ν, ‖u - w‖ < ‖w_star - w‖ + η → ‖u - w_star‖ < δ) :
    Tendsto (fun σ : ℝ ↦ optimalDenoiser ν σ w) (𝓝[>] 0) (𝓝 w_star) := by
  have : NeZero ν := ⟨fun h0 ↦ by have := hball_pos 1 zero_lt_one; simp [h0] at this⟩
  let r : ℝ := ‖w_star - w‖
  have hnorm_gw : ∀ (σ : ℝ), 0 < σ → ∀ u : E, ‖u - w‖ * gaussianWeight σ u w ≤ σ := fun σ hσ u ↦ by
    set t : ℝ := ‖u - w‖ / σ
    have ht_le : t ≤ Real.exp (t ^ 2 / 2) := by
      linarith [sq_nonneg (t - 1), Real.add_one_le_exp (t ^ 2 / 2)]
    have hmul_le : t * Real.exp (-(t ^ 2 / 2)) ≤ 1 := by
      calc t * Real.exp (-(t ^ 2 / 2))
          ≤ Real.exp (t ^ 2 / 2) * Real.exp (-(t ^ 2 / 2)) :=
            mul_le_mul_of_nonneg_right ht_le (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hgw : gaussianWeight σ u w = Real.exp (-(t ^ 2 / 2)) := by
      rw [gaussianWeight_def]; congr 1; dsimp only [t]; field_simp
    rw [hgw, show ‖u - w‖ = σ * t by dsimp only [t]; field_simp, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hmul_le hσ.le).trans_eq (mul_one σ)
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨η, hη, hη_ae⟩ := hclosest (ε / 2) (half_pos hε)
  let B : Set E := Metric.ball w_star (η / 2)
  have hB_meas : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hB_pos : 0 < ν.real B :=
    ENNReal.toReal_pos (hball_pos (η / 2) (half_pos hη)).ne' (measure_ne_top ν B)
  have hZ_lower : ∀ σ : ℝ, 0 < σ →
      ν.real B * Real.exp (-(r + η / 2) ^ 2 / (2 * σ ^ 2)) ≤ partitionFun ν σ w := fun σ _ ↦ by
    let c₀ : ℝ := Real.exp (-(r + η / 2) ^ 2 / (2 * σ ^ 2))
    have hle : ∀ u ∈ B, c₀ ≤ gaussianWeight σ u w := fun u huB ↦ by
      have hu_dist : ‖u - w_star‖ < η / 2 := by simpa [B, Metric.mem_ball, dist_eq_norm] using huB
      have hu_w : ‖u - w‖ ≤ r + η / 2 :=
        (norm_sub_le_norm_sub_add_norm_sub u w_star w).trans (by linarith)
      rw [gaussianWeight_def]
      exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
        (neg_le_neg (pow_le_pow_left₀ (norm_nonneg _) hu_w 2)) (by positivity))
    have hset : ν.real B * c₀ ≤ ∫ u in B, gaussianWeight σ u w ∂ν := by
      simpa [setIntegral_const, smul_eq_mul] using setIntegral_mono_on
        (integrable_const c₀).integrableOn (integrable_gaussianWeight ν σ w).integrableOn
        hB_meas hle
    exact hset.trans ((setIntegral_le_integral (integrable_gaussianWeight ν σ w)
      (ae_of_all _ fun u ↦ gaussianWeight_nonneg σ u w)).trans_eq (partitionFun_def ν σ w).symm)
  let c : ℝ := (r + η) ^ 2 - (r + η / 2) ^ 2
  have hc_pos : 0 < c := by
    have : c = r * η + (3 / 4) * η ^ 2 := by dsimp only [c]; ring
    have hr : 0 ≤ r := norm_nonneg _; rw [this]; positivity
  have h_bound : ∀ σ : ℝ, 0 < σ → σ ≤ 1 →
      dist (optimalDenoiser ν σ w) w_star ≤
        ε / 2 + ((16 / η) * ν.real Set.univ / ν.real B) *
          Real.exp (-(c / 2) / (2 * σ ^ 2)) := by
    intro σ hσ hσ1
    have hZ : 0 < partitionFun ν σ w := partitionFun_pos ν σ w
    have hint_u : Integrable (fun u : E ↦ gaussianWeight σ u w • u) ν :=
      Integrable.of_bound ((continuous_gaussianWeight_left σ w).smul continuous_id
        ).aestronglyMeasurable (σ + ‖w‖) (ae_of_all _ fun u ↦ by
        rw [norm_smul, Real.norm_of_nonneg (gaussianWeight_nonneg σ u w)]
        have htri : ‖u‖ ≤ ‖u - w‖ + ‖w‖ := by simpa using norm_add_le (u - w) w
        have h1 := hnorm_gw σ hσ u
        have h2 := mul_le_mul_of_nonneg_left (gaussianWeight_le_one σ u w) (norm_nonneg w)
        nlinarith [gaussianWeight_nonneg σ u w])
    have hdiff : optimalDenoiser ν σ w - w_star =
        (partitionFun ν σ w)⁻¹ • ∫ u, gaussianWeight σ u w • (u - w_star) ∂ν := by
      rw [optimalDenoiser_eq_inv_partitionFun_smul]
      have hsub : ∫ u, gaussianWeight σ u w • (u - w_star) ∂ν =
          (∫ u, gaussianWeight σ u w • u ∂ν) - partitionFun ν σ w • w_star := by
        simp_rw [smul_sub]
        rw [integral_sub hint_u ((integrable_gaussianWeight ν σ w).smul_const w_star),
          integral_smul_const, partitionFun_def]
      rw [hsub, smul_sub, smul_smul, inv_mul_cancel₀ hZ.ne', one_smul]
    have hnorm_diff : dist (optimalDenoiser ν σ w) w_star ≤
        (partitionFun ν σ w)⁻¹ * ∫ u, gaussianWeight σ u w * ‖u - w_star‖ ∂ν := by
      rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hZ.le)]
      refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans_eq
        (integral_congr_ae (ae_of_all _ fun u ↦ by
          dsimp only; rw [norm_smul, Real.norm_of_nonneg (gaussianWeight_nonneg σ u w)])))
        (inv_nonneg.mpr hZ.le)
    let tailC : ℝ := (16 / η) * Real.exp (-(c / 2) / (2 * σ ^ 2)) *
      Real.exp (-(r + η / 2) ^ 2 / (2 * σ ^ 2))
    have hpt_ae : ∀ᵐ u ∂ν, gaussianWeight σ u w * ‖u - w_star‖ ≤
        (ε / 2) * gaussianWeight σ u w + tailC := by
      filter_upwards [hη_ae] with u hu_close
      by_cases hlt : ‖u - w‖ < r + η
      · have h1 : gaussianWeight σ u w * ‖u - w_star‖ ≤ (ε / 2) * gaussianWeight σ u w := by
          nlinarith [(hu_close hlt).le, gaussianWeight_nonneg σ u w]
        have : 0 ≤ tailC := by positivity
        linarith
      · push Not at hlt
        set d : ℝ := ‖u - w‖
        have hr_nn : 0 ≤ r := norm_nonneg _
        have hd_diff : c / 2 + (η / 4) * d ≤ d ^ 2 - (r + η / 2) ^ 2 := by
          have h1 : c ≤ d ^ 2 - (r + η / 2) ^ 2 := by dsimp only [c]; nlinarith
          have h2 : (η / 2) * d ≤ d ^ 2 - (r + η / 2) ^ 2 := by nlinarith
          linarith
        have hσ2_le : σ ^ 2 ≤ 1 := by nlinarith
        have hdiv_ge : η * d / 8 ≤ (η / 4 * d) / (2 * σ ^ 2) := by
          rw [le_div_iff₀ (by positivity)]
          have hηd : 0 ≤ η * d := mul_nonneg hη.le (norm_nonneg _)
          nlinarith
        have hexp_split : Real.exp (-(d ^ 2 - (r + η / 2) ^ 2) / (2 * σ ^ 2)) ≤
            Real.exp (-(c / 2) / (2 * σ ^ 2)) * Real.exp (-(η * d / 8)) := by
          rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
          have h1 : -(d ^ 2 - (r + η / 2) ^ 2) / (2 * σ ^ 2) ≤
              -(c / 2 + (η / 4) * d) / (2 * σ ^ 2) :=
            div_le_div_of_nonneg_right (neg_le_neg hd_diff) (by positivity)
          linarith [show -(c / 2 + (η / 4) * d) / (2 * σ ^ 2) =
            -(c / 2) / (2 * σ ^ 2) - (η / 4 * d) / (2 * σ ^ 2) by ring]
        have hte : (η * d / 8) * Real.exp (-(η * d / 8)) ≤ 1 := by
          have h1 : η * d / 8 ≤ Real.exp (η * d / 8) := by
            linarith [Real.add_one_le_exp (η * d / 8)]
          calc (η * d / 8) * Real.exp (-(η * d / 8))
              ≤ Real.exp (η * d / 8) * Real.exp (-(η * d / 8)) :=
                mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
            _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        have h2d_le : (2 * d) * Real.exp (-(η * d / 8)) ≤ 16 / η := by
          rw [show (2 * d) * Real.exp (-(η * d / 8)) =
            (16 / η) * ((η * d / 8) * Real.exp (-(η * d / 8))) by field_simp; ring]
          exact (mul_le_mul_of_nonneg_left hte (by positivity)).trans_eq (mul_one _)
        have hu_ws : ‖u - w_star‖ ≤ 2 * d := by
          have htri : ‖u - w_star‖ ≤ d + r := by
            simpa [d, r, norm_sub_rev] using norm_sub_le_norm_sub_add_norm_sub u w w_star
          linarith
        have hgw_eq : gaussianWeight σ u w =
            Real.exp (-(r + η / 2) ^ 2 / (2 * σ ^ 2)) *
              Real.exp (-(d ^ 2 - (r + η / 2) ^ 2) / (2 * σ ^ 2)) := by
          rw [gaussianWeight_def, ← Real.exp_add]; congr 1; ring
        have htail : gaussianWeight σ u w * ‖u - w_star‖ ≤ tailC := by
          rw [hgw_eq]
          calc Real.exp (-(r + η / 2) ^ 2 / (2 * σ ^ 2)) *
                Real.exp (-(d ^ 2 - (r + η / 2) ^ 2) / (2 * σ ^ 2)) * ‖u - w_star‖
              ≤ Real.exp (-(r + η / 2) ^ 2 / (2 * σ ^ 2)) *
                (Real.exp (-(c / 2) / (2 * σ ^ 2)) * Real.exp (-(η * d / 8))) * (2 * d) := by
                gcongr
            _ = Real.exp (-(r + η / 2) ^ 2 / (2 * σ ^ 2)) *
                Real.exp (-(c / 2) / (2 * σ ^ 2)) * ((2 * d) * Real.exp (-(η * d / 8))) := by ring
            _ ≤ Real.exp (-(r + η / 2) ^ 2 / (2 * σ ^ 2)) *
                Real.exp (-(c / 2) / (2 * σ ^ 2)) * (16 / η) := by gcongr
            _ = tailC := by dsimp only [tailC]; ring
        linarith [mul_nonneg (half_pos hε).le (gaussianWeight_nonneg σ u w)]
    have hint_lhs : Integrable (fun u ↦ gaussianWeight σ u w * ‖u - w_star‖) ν :=
      Integrable.of_bound
        ((continuous_gaussianWeight_left σ w).mul (by fun_prop)).aestronglyMeasurable (σ + r)
        (ae_of_all _ fun u ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (gaussianWeight_nonneg σ u w) (norm_nonneg _))]
          have htri : ‖u - w_star‖ ≤ ‖u - w‖ + r := by
            simpa [r, norm_sub_rev] using norm_sub_le_norm_sub_add_norm_sub u w w_star
          have h1 := hnorm_gw σ hσ u
          have h2 := mul_le_mul_of_nonneg_left
            (gaussianWeight_le_one σ u w) (norm_nonneg (w_star - w))
          nlinarith [gaussianWeight_nonneg σ u w])
    have hint_le := integral_mono_ae hint_lhs
      (((integrable_gaussianWeight ν σ w).const_mul (ε / 2)).add (integrable_const tailC)) hpt_ae
    change _ ≤ ∫ u, (ε / 2 * gaussianWeight σ u w + tailC) ∂ν at hint_le
    rw [integral_add ((integrable_gaussianWeight ν σ w).const_mul (ε / 2)) (integrable_const _),
      integral_const_mul, integral_const, ← partitionFun_def, smul_eq_mul] at hint_le
    have hstep1 := mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hZ.le)
    rw [mul_add, mul_comm (ε / 2), ← mul_assoc, inv_mul_cancel₀ hZ.ne', one_mul] at hstep1
    have hstep2 : (partitionFun ν σ w)⁻¹ * (ν.real Set.univ * tailC) ≤
        ((16 / η) * ν.real Set.univ / ν.real B) * Real.exp (-(c / 2) / (2 * σ ^ 2)) := by
      refine (mul_le_mul_of_nonneg_right
        (inv_anti₀ (mul_pos hB_pos (Real.exp_pos _)) (hZ_lower σ hσ)) (by positivity)).trans_eq ?_
      dsimp only [tailC]
      have hne : Real.exp (-(r + η / 2) ^ 2 / (2 * σ ^ 2)) ≠ 0 := (Real.exp_pos _).ne'
      rw [mul_inv, div_eq_mul_inv _ (ν.real B)]; field_simp
    linarith
  have hlim := (tendsto_exp_neg_div_two_sq_nhdsGT_zero (half_pos hc_pos)).const_mul
    ((16 / η) * ν.real Set.univ / ν.real B)
  rw [mul_zero] at hlim
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one, (tendsto_order.mp hlim).2 (ε / 2) (half_pos hε)]
    with σ hσ_mem hlt
  linarith [h_bound σ hσ_mem.1 hσ_mem.2.le]

/-- **Compact-support zero-noise convergence of the optimal denoiser** (valid in arbitrary
separable Hilbert spaces without `[ProperSpace E]`): if $\nu$ is a finite measure supported on a
compact set $K \subseteq E$ ($\forall^{\mathrm{ae}} u \ \partial\nu,\ u \in K$), $w^\ast$ satisfies
$\nu(B_r(w^\ast)) > 0$ for all $r > 0$, and $w^\ast$ is the unique closest point in $K$ to $w$, then
$\lim_{\sigma \to 0^+} D_{\mathrm{opt}}(w; \sigma) = w^\ast$. -/
theorem tendsto_optimalDenoiser_zero_noise_of_isCompact_unique_closest
    {ν : Measure E} [IsFiniteMeasure ν] {K : Set E} (hK : IsCompact K)
    (hsuppK : ∀ᵐ u ∂ν, u ∈ K) {w w_star : E}
    (hball_pos : ∀ r : ℝ, 0 < r → 0 < ν (Metric.ball w_star r))
    (huniq : ∀ u ∈ K, u ≠ w_star → ‖w_star - w‖ < ‖u - w‖) :
    Tendsto (fun σ : ℝ ↦ optimalDenoiser ν σ w) (𝓝[>] 0) (𝓝 w_star) := by
  refine tendsto_optimalDenoiser_zero_noise hball_pos fun δ hδ ↦ ?_
  let K' : Set E := K \ Metric.ball w_star δ
  rcases K'.eq_empty_or_nonempty with h_emp | h_ne
  · exact ⟨1, zero_lt_one, hsuppK.mono fun u huK _ ↦ by_contra fun hnot ↦
      Set.eq_empty_iff_forall_notMem.mp h_emp u
        ⟨huK, by simpa [Metric.mem_ball, dist_eq_norm] using hnot⟩⟩
  · obtain ⟨u₀, hu₀K', hu₀_min⟩ :=
      (hK.diff Metric.isOpen_ball).exists_isMinOn h_ne (by fun_prop :
        ContinuousOn (fun u : E ↦ ‖u - w‖ - ‖w_star - w‖) K')
    have hu₀_ne : u₀ ≠ w_star := fun heq ↦ hu₀K'.2 (by simp [heq, Metric.mem_ball, hδ])
    refine ⟨‖u₀ - w‖ - ‖w_star - w‖, sub_pos.mpr (huniq u₀ hu₀K'.1 hu₀_ne),
      hsuppK.mono fun u huK hlt ↦ by_contra fun hnot ↦ ?_⟩
    have hle : ‖u₀ - w‖ - ‖w_star - w‖ ≤ ‖u - w‖ - ‖w_star - w‖ :=
      hu₀_min ⟨huK, by simpa [Metric.mem_ball, dist_eq_norm] using hnot⟩
    linarith

/-- **SI Proposition `prop:1` (general closed-support zero-noise convergence in proper Hilbert
spaces, including all finite-dimensional $\mathbb{R}^d$)**: if $\nu$ is any finite measure supported
a.e. on an arbitrary closed set $K \subseteq E$ (with no compact-support, bounded-support, or
moment assumption), $w^\ast$ satisfies $\nu(B_r(w^\ast)) > 0$ for all $r > 0$, and $w^\ast$ is the
unique closest point in $K$ to $w$, then
$\lim_{\sigma \to 0^+} D_{\mathrm{opt}}(w; \sigma) = w^\ast$. -/
theorem tendsto_optimalDenoiser_zero_noise_of_isClosed_unique_closest [ProperSpace E]
    {ν : Measure E} [IsFiniteMeasure ν] {K : Set E} (hK : IsClosed K)
    (hsuppK : ∀ᵐ u ∂ν, u ∈ K) {w w_star : E}
    (hball_pos : ∀ r : ℝ, 0 < r → 0 < ν (Metric.ball w_star r))
    (huniq : ∀ u ∈ K, u ≠ w_star → ‖w_star - w‖ < ‖u - w‖) :
    Tendsto (fun σ : ℝ ↦ optimalDenoiser ν σ w) (𝓝[>] 0) (𝓝 w_star) := by
  refine tendsto_optimalDenoiser_zero_noise hball_pos fun δ hδ ↦ ?_
  let K' : Set E := (K \ Metric.ball w_star δ) ∩ Metric.closedBall w (‖w_star - w‖ + 1)
  rcases K'.eq_empty_or_nonempty with h_emp | h_ne
  · exact ⟨1, zero_lt_one, hsuppK.mono fun u huK hlt ↦ by_contra fun hnot ↦
      Set.eq_empty_iff_forall_notMem.mp h_emp u
        ⟨⟨huK, by simpa [Metric.mem_ball, dist_eq_norm] using hnot⟩,
          by simpa [Metric.mem_closedBall, dist_eq_norm] using hlt.le⟩⟩
  · have hK'_compact : IsCompact K' :=
      (isCompact_closedBall w (‖w_star - w‖ + 1)).inter_left (hK.sdiff Metric.isOpen_ball)
    obtain ⟨u₀, hu₀K', hu₀_min⟩ := hK'_compact.exists_isMinOn h_ne
      (by fun_prop : ContinuousOn (fun u : E ↦ ‖u - w‖ - ‖w_star - w‖) K')
    have hu₀_ne : u₀ ≠ w_star := fun heq ↦ hu₀K'.1.2 (by simp [heq, Metric.mem_ball, hδ])
    refine ⟨min (‖u₀ - w‖ - ‖w_star - w‖) 1,
      lt_min (sub_pos.mpr (huniq u₀ hu₀K'.1.1 hu₀_ne)) zero_lt_one,
      hsuppK.mono fun u huK hlt ↦ by_contra fun hnot ↦ ?_⟩
    have hu_cb : u ∈ Metric.closedBall w (‖w_star - w‖ + 1) := by
      have h1 : ‖u - w‖ ≤ ‖w_star - w‖ + 1 :=
        hlt.le.trans (by linarith [min_le_right (‖u₀ - w‖ - ‖w_star - w‖) 1])
      simpa [Metric.mem_closedBall, dist_eq_norm] using h1
    have hle : ‖u₀ - w‖ - ‖w_star - w‖ ≤ ‖u - w‖ - ‖w_star - w‖ :=
      hu₀_min ⟨⟨huK, by simpa [Metric.mem_ball, dist_eq_norm] using hnot⟩, hu_cb⟩
    linarith [min_le_left (‖u₀ - w‖ - ‖w_star - w‖) 1]

/-- Two-sided punctured zero-noise convergence ($\sigma \to 0$, $\sigma \ne 0$) of the optimal
denoiser to the unique closest point in the support of $\nu$. -/
theorem tendsto_optimalDenoiser_zero_noise_nhdsNE {ν : Measure E} [IsFiniteMeasure ν]
    {w w_star : E} (hball_pos : ∀ r : ℝ, 0 < r → 0 < ν (Metric.ball w_star r))
    (hclosest : ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧
      ∀ᵐ u ∂ν, ‖u - w‖ < ‖w_star - w‖ + η → ‖u - w_star‖ < δ) :
    Tendsto (fun σ : ℝ ↦ optimalDenoiser ν σ w) (𝓝[≠] 0) (𝓝 w_star) :=
  tendsto_optimalDenoiser_nhdsNE_of_nhdsGT (tendsto_optimalDenoiser_zero_noise hball_pos hclosest)

/-- Two-sided punctured zero-noise convergence ($\sigma \to 0$, $\sigma \ne 0$) for compactly
supported finite measures. -/
theorem tendsto_optimalDenoiser_zero_noise_of_isCompact_unique_closest_nhdsNE
    {ν : Measure E} [IsFiniteMeasure ν] {K : Set E} (hK : IsCompact K)
    (hsuppK : ∀ᵐ u ∂ν, u ∈ K) {w w_star : E}
    (hball_pos : ∀ r : ℝ, 0 < r → 0 < ν (Metric.ball w_star r))
    (huniq : ∀ u ∈ K, u ≠ w_star → ‖w_star - w‖ < ‖u - w‖) :
    Tendsto (fun σ : ℝ ↦ optimalDenoiser ν σ w) (𝓝[≠] 0) (𝓝 w_star) :=
  tendsto_optimalDenoiser_nhdsNE_of_nhdsGT
    (tendsto_optimalDenoiser_zero_noise_of_isCompact_unique_closest hK hsuppK hball_pos huniq)

/-- Two-sided punctured zero-noise convergence ($\sigma \to 0$, $\sigma \ne 0$) for closed-support
finite measures in proper Hilbert spaces. -/
theorem tendsto_optimalDenoiser_zero_noise_of_isClosed_unique_closest_nhdsNE [ProperSpace E]
    {ν : Measure E} [IsFiniteMeasure ν] {K : Set E} (hK : IsClosed K)
    (hsuppK : ∀ᵐ u ∂ν, u ∈ K) {w w_star : E}
    (hball_pos : ∀ r : ℝ, 0 < r → 0 < ν (Metric.ball w_star r))
    (huniq : ∀ u ∈ K, u ≠ w_star → ‖w_star - w‖ < ‖u - w‖) :
    Tendsto (fun σ : ℝ ↦ optimalDenoiser ν σ w) (𝓝[≠] 0) (𝓝 w_star) :=
  tendsto_optimalDenoiser_nhdsNE_of_nhdsGT
    (tendsto_optimalDenoiser_zero_noise_of_isClosed_unique_closest hK hsuppK hball_pos huniq)

/-- One-sided zero-noise convergence ($\sigma \to 0^+$) of the conditional optimal denoiser
$D_{\mathrm{opt}}(w; \bar{u}, \sigma)$ to the unique closest point $w^\ast$ in the support of
$P(\cdot \mid \bar{u})$. -/
theorem tendsto_condOptimalDenoiser_zero_noise {X : Type*} (P : X → Measure E) (ubar : X)
    [IsFiniteMeasure (P ubar)] {w w_star : E}
    (hball_pos : ∀ r : ℝ, 0 < r → 0 < P ubar (Metric.ball w_star r))
    (hclosest : ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧
      ∀ᵐ u ∂P ubar, ‖u - w‖ < ‖w_star - w‖ + η → ‖u - w_star‖ < δ) :
    Tendsto (fun σ : ℝ ↦ condOptimalDenoiser P σ w ubar) (𝓝[>] 0) (𝓝 w_star) :=
  tendsto_optimalDenoiser_zero_noise hball_pos hclosest

/-- Two-sided punctured zero-noise convergence ($\sigma \to 0$, $\sigma \ne 0$) of the conditional
optimal denoiser $D_{\mathrm{opt}}(w; \bar{u}, \sigma)$ to $w^\ast$. -/
theorem tendsto_condOptimalDenoiser_zero_noise_nhdsNE {X : Type*} (P : X → Measure E) (ubar : X)
    [IsFiniteMeasure (P ubar)] {w w_star : E}
    (hball_pos : ∀ r : ℝ, 0 < r → 0 < P ubar (Metric.ball w_star r))
    (hclosest : ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧
      ∀ᵐ u ∂P ubar, ‖u - w‖ < ‖w_star - w‖ + η → ‖u - w_star‖ < δ) :
    Tendsto (fun σ : ℝ ↦ condOptimalDenoiser P σ w ubar) (𝓝[≠] 0) (𝓝 w_star) :=
  tendsto_optimalDenoiser_zero_noise_nhdsNE hball_pos hclosest

/-- Compact-support conditional zero-noise convergence ($\sigma \to 0^+$) of
`condOptimalDenoiser P σ w ubar`. -/
theorem tendsto_condOptimalDenoiser_zero_noise_of_isCompact_unique_closest {X : Type*}
    (P : X → Measure E) (ubar : X) [IsFiniteMeasure (P ubar)] {K : Set E} (hK : IsCompact K)
    (hsuppK : ∀ᵐ u ∂P ubar, u ∈ K) {w w_star : E}
    (hball_pos : ∀ r : ℝ, 0 < r → 0 < P ubar (Metric.ball w_star r))
    (huniq : ∀ u ∈ K, u ≠ w_star → ‖w_star - w‖ < ‖u - w‖) :
    Tendsto (fun σ : ℝ ↦ condOptimalDenoiser P σ w ubar) (𝓝[>] 0) (𝓝 w_star) :=
  tendsto_optimalDenoiser_zero_noise_of_isCompact_unique_closest hK hsuppK hball_pos huniq

/-- Two-sided punctured compact-support conditional zero-noise convergence ($\sigma \to 0$,
$\sigma \ne 0$) of `condOptimalDenoiser P σ w ubar`. -/
theorem tendsto_condOptimalDenoiser_zero_noise_of_isCompact_unique_closest_nhdsNE {X : Type*}
    (P : X → Measure E) (ubar : X) [IsFiniteMeasure (P ubar)] {K : Set E} (hK : IsCompact K)
    (hsuppK : ∀ᵐ u ∂P ubar, u ∈ K) {w w_star : E}
    (hball_pos : ∀ r : ℝ, 0 < r → 0 < P ubar (Metric.ball w_star r))
    (huniq : ∀ u ∈ K, u ≠ w_star → ‖w_star - w‖ < ‖u - w‖) :
    Tendsto (fun σ : ℝ ↦ condOptimalDenoiser P σ w ubar) (𝓝[≠] 0) (𝓝 w_star) :=
  tendsto_optimalDenoiser_zero_noise_of_isCompact_unique_closest_nhdsNE hK hsuppK hball_pos huniq

/-- Closed-support conditional zero-noise convergence ($\sigma \to 0^+$) of
`condOptimalDenoiser P σ w ubar` in proper Hilbert spaces. -/
theorem tendsto_condOptimalDenoiser_zero_noise_of_isClosed_unique_closest {X : Type*}
    [ProperSpace E] (P : X → Measure E) (ubar : X) [IsFiniteMeasure (P ubar)] {K : Set E}
    (hK : IsClosed K) (hsuppK : ∀ᵐ u ∂P ubar, u ∈ K) {w w_star : E}
    (hball_pos : ∀ r : ℝ, 0 < r → 0 < P ubar (Metric.ball w_star r))
    (huniq : ∀ u ∈ K, u ≠ w_star → ‖w_star - w‖ < ‖u - w‖) :
    Tendsto (fun σ : ℝ ↦ condOptimalDenoiser P σ w ubar) (𝓝[>] 0) (𝓝 w_star) :=
  tendsto_optimalDenoiser_zero_noise_of_isClosed_unique_closest hK hsuppK hball_pos huniq

/-- Two-sided punctured closed-support conditional zero-noise convergence ($\sigma \to 0$,
$\sigma \ne 0$) of `condOptimalDenoiser P σ w ubar` in proper Hilbert spaces (`prop:1`). -/
theorem tendsto_condOptimalDenoiser_zero_noise_of_isClosed_unique_closest_nhdsNE {X : Type*}
    [ProperSpace E] (P : X → Measure E) (ubar : X) [IsFiniteMeasure (P ubar)] {K : Set E}
    (hK : IsClosed K) (hsuppK : ∀ᵐ u ∂P ubar, u ∈ K) {w w_star : E}
    (hball_pos : ∀ r : ℝ, 0 < r → 0 < P ubar (Metric.ball w_star r))
    (huniq : ∀ u ∈ K, u ≠ w_star → ‖w_star - w‖ < ‖u - w‖) :
    Tendsto (fun σ : ℝ ↦ condOptimalDenoiser P σ w ubar) (𝓝[≠] 0) (𝓝 w_star) :=
  tendsto_optimalDenoiser_zero_noise_of_isClosed_unique_closest_nhdsNE hK hsuppK hball_pos huniq

end ZeroNoiseLimit

end Papers.arxiv_2409_18359
