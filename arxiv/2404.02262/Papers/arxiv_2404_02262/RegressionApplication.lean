module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ghurumuruhan Ganesan, "Classification and Regression Error Bounds for Inhomogenous Data With
Applications to Wireless Networks", arXiv:2404.02262 (v1), https://arxiv.org/abs/2404.02262.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2404_02262.RegressionTheorem

import Mathlib.MeasureTheory.Group.Integral

/-!
# Wireless Network Path-Loss Regression and Inhomogeneous Witness (`arXiv:2404.02262v1`)

This module applies universal $k$-nearest neighbour ($k$-NN) regression consistency (Theorem 2.1)
to wireless network path-loss prediction and constructs an explicit pairwise-distinct
inhomogeneous probability density sequence (Section 4) from Ghurumuruhan Ganesan, *Classification
and Regression Error Bounds for Inhomogenous Data With Applications to Wireless Networks*
(`arXiv:2404.02262v1`).

## Main declarations

- `wirelessPathLossProfile`, `abs_wirelessPathLossProfile_le`,
  `uniformContinuous_wirelessPathLossProfile`, `tendsto_regAvgMSE_wirelessPathLossProfile`:
  regularized wireless path-loss profile `(‖x‖ ^ 2 + r₀ ^ 2) ^ (-δ / 2)` and Cesàro average MSE
  convergence to `0` for `δ > 2` and `r₀ > 0`.
- `tentKernel`, `tentProbDensity`, `inhomTentDensitySeq`, `inhomTentDensitySeq_ne_of_ne`,
  `hasUniformCesaroConvergence_inhomTentDensitySeq`,
  `exists_inhomogeneous_wireless_regression_witness`, `rademacherNoise`,
  `isBoundedZeroMeanNoise_rademacherNoise`, `exists_inhomogeneous_noisy_regression_witness`:
  normalized radial tent density, pairwise distinct inhomogeneous density sequence, symmetric
  Rademacher noise, and complete noiseless and positive-variance noisy non-vacuity witnesses.

## Source correspondence

- `main.tex` (`arXiv:2404.02262v1`):
  - Section 4, wireless network regression (lines 426–435):
    `wirelessPathLossProfile`, `tendsto_regAvgMSE_wirelessPathLossProfile`, `tentKernel`,
    `tentProbDensity`, `inhomTentDensitySeq`, `exists_inhomogeneous_wireless_regression_witness`,
    `rademacherNoise`, `exists_inhomogeneous_noisy_regression_witness`.

## Formalization notes

- Section 4 writes the wireless path-loss function as `1 / x^δ`, which has a singularity at the
  origin; `wirelessPathLossProfile` regularizes it to `(‖x‖ ^ 2 + r₀ ^ 2) ^ (-δ / 2)`.
- See `README.md#formalization-notes` for full details.
-/

public section

namespace Papers.arxiv_2404_02262

open Filter MeasureTheory Metric ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology

local notation "Euc " d:max => EuclideanSpace ℝ (Fin d)

section WirelessApplications

/-- Regularized wireless path-loss regression function
`h(x) = (‖x‖ ^ 2 + r₀ ^ 2) ^ (-δ / 2)` on `Euc d`. -/
@[nolint defsWithUnderscore]
noncomputable def wirelessPathLossProfile {d : ℕ} (r₀ δ : ℝ) (x : Euc d) : ℝ :=
  (‖x‖ ^ 2 + r₀ ^ 2) ^ (-δ / 2)

/-- Function-level definitional expansion of `wirelessPathLossProfile`. -/
theorem wirelessPathLossProfile_def {d : ℕ} (r₀ δ : ℝ) :
    wirelessPathLossProfile (d := d) r₀ δ =
      fun x : Euc d ↦ (‖x‖ ^ 2 + r₀ ^ 2) ^ (-δ / 2) := by rfl

/-- Pointwise evaluation of `wirelessPathLossProfile r₀ δ x`. -/
@[simp, grind =]
theorem wirelessPathLossProfile_apply {d : ℕ} (r₀ δ : ℝ) (x : Euc d) :
    wirelessPathLossProfile r₀ δ x = (‖x‖ ^ 2 + r₀ ^ 2) ^ (-δ / 2) := by rfl

/-- Global amplitude bound `|wirelessPathLossProfile r₀ δ x| ≤ (r₀ ^ 2) ^ (-δ / 2)`. -/
theorem abs_wirelessPathLossProfile_le {d : ℕ} {r₀ δ : ℝ} (hr₀ : 0 < r₀) (hδ : 0 ≤ δ)
    (x : Euc d) :
    |wirelessPathLossProfile r₀ δ x| ≤ (r₀ ^ 2) ^ (-δ / 2) := by
  rw [wirelessPathLossProfile_apply, abs_of_pos (Real.rpow_pos_of_pos (by positivity) _)]
  exact Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hr₀)
    (le_add_of_nonneg_left (sq_nonneg ‖x‖)) (by linarith)

/-- Uniform continuity of `wirelessPathLossProfile r₀ δ` on `Euc d` when `r₀ > 0` and `δ > 0`. -/
theorem uniformContinuous_wirelessPathLossProfile {d : ℕ} {r₀ δ : ℝ} (hr₀ : 0 < r₀) (hδ : 0 < δ) :
    UniformContinuous (wirelessPathLossProfile (d := d) r₀ δ) := by
  have hcont : Continuous (wirelessPathLossProfile (d := d) r₀ δ) :=
    Continuous.rpow ((continuous_norm.pow 2).add continuous_const) continuous_const
      fun _ ↦ Or.inl (by positivity)
  refine hcont.uniformContinuous_of_tendsto_cocompact (x := 0) ?_
  have hnorm_top : Tendsto (fun x : Euc d ↦ ‖x‖ ^ 2 + r₀ ^ 2) (cocompact (Euc d)) atTop :=
    tendsto_atTop_add_const_right _ (r₀ ^ 2)
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_norm_cocompact_atTop)
  have hinv_zero : Tendsto (fun t : ℝ ↦ (t ^ (δ / 2))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop (half_pos hδ))
  refine (hinv_zero.comp hnorm_top).congr fun x ↦ ?_
  dsimp [wirelessPathLossProfile]
  rw [neg_div, Real.rpow_neg (by positivity)]

/-- **Wireless network path-loss regression consistency**: in dimension `d > 0`, for path-loss
exponent `δ > 2`, regularization radius `r₀ > 0`, and noiseless observations (`Measure.dirac 0`),
the Cesàro average MSE of `knnUniversalRegressor d canonicalKnnCount` on
`wirelessPathLossProfile r₀ δ` converges to `0`. -/
theorem tendsto_regAvgMSE_wirelessPathLossProfile {d : ℕ} (hd : 0 < d) {f : ℕ → Euc d → ℝ}
    {fLim : Euc d → ℝ} {r₀ δ : ℝ} (hr₀ : 0 < r₀) (hδ : 2 < δ)
    (hf : ∀ i, IsProbDensityOn volume (f i)) (hfLim : IsProbDensityOn volume fLim)
    (hfLim_uc : UniformContinuous fLim) (h_cesaro : HasUniformCesaroConvergence f fLim) :
    Tendsto (regAvgMSE (knnUniversalRegressor d canonicalKnnCount) f
      (wirelessPathLossProfile r₀ δ) (fun _ ↦ Measure.dirac 0)) atTop (𝓝 0) :=
  tendsto_regAvgMSE_knnUniversalRegressor (C := 0) hd hf hfLim hfLim_uc h_cesaro
    (uniformContinuous_wirelessPathLossProfile hr₀ (by linarith))
    (abs_wirelessPathLossProfile_le hr₀ (by linarith : 0 ≤ δ)) (fun _ ↦
      isBoundedZeroMeanNoise_iff.mpr ⟨Measure.dirac.isProbabilityMeasure,
        (ae_dirac_iff (isClosed_le continuous_abs continuous_const).measurableSet).mpr (by simp),
        by simp, by simp⟩)

/-- Unnormalized radial tent kernel `x ↦ max 0 (1 - ‖x‖)` on `Euc d`. -/
@[nolint defsWithUnderscore]
noncomputable def tentKernel (d : ℕ) (x : Euc d) : ℝ := max 0 (1 - ‖x‖)

/-- Function-level definitional expansion of `tentKernel`. -/
theorem tentKernel_def (d : ℕ) : tentKernel d = fun x : Euc d ↦ max 0 (1 - ‖x‖) := by rfl

/-- Pointwise evaluation of `tentKernel d x`. -/
@[simp, grind =]
theorem tentKernel_apply (d : ℕ) (x : Euc d) : tentKernel d x = max 0 (1 - ‖x‖) := by rfl

/-- Uniform continuity of `tentKernel d`. -/
theorem uniformContinuous_tentKernel (d : ℕ) : UniformContinuous (tentKernel d) := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  refine ⟨ε, hε, fun x y hxy ↦ ?_⟩
  rw [Real.dist_eq, tentKernel_apply, tentKernel_apply]
  have h1 : |max 0 (1 - ‖x‖) - max 0 (1 - ‖y‖)| ≤ |(1 - ‖x‖) - (1 - ‖y‖)| := by
    have ha := le_abs_self ((1 - ‖x‖) - (1 - ‖y‖))
    have hb := neg_le_abs ((1 - ‖x‖) - (1 - ‖y‖))
    rcases max_cases 0 (1 - ‖x‖) with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ <;>
      rcases max_cases 0 (1 - ‖y‖) with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩ <;>
      rw [hx1, hy1, abs_le] <;> constructor <;> linarith
  have h2 : |(1 - ‖x‖) - (1 - ‖y‖)| ≤ dist x y := by
    have hsub : (1 - ‖x‖) - (1 - ‖y‖) = ‖y‖ - ‖x‖ := by ring
    rw [hsub, abs_sub_comm, dist_eq_norm]
    exact abs_norm_sub_norm_le x y
  exact (h1.trans h2).trans_lt hxy

/-- Lebesgue integrability of `tentKernel d`. -/
theorem integrable_tentKernel (d : ℕ) : Integrable (tentKernel d) volume := by
  have hball_int : Integrable ((closedBall (0 : Euc d) 1).indicator (fun _ ↦ (1 : ℝ))) volume :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const measure_closedBall_lt_top.ne)
  refine hball_int.mono' (uniformContinuous_tentKernel d).continuous.aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  have hnn : 0 ≤ tentKernel d x := le_max_left 0 (1 - ‖x‖)
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  by_cases hx : x ∈ closedBall (0 : Euc d) 1
  · rw [indicator_of_mem hx]
    exact max_le zero_le_one (sub_le_self 1 (norm_nonneg x))
  · have hgt : 1 < ‖x‖ := by simpa [mem_closedBall, dist_zero_right] using hx
    have h0 : tentKernel d x = 0 := max_eq_left (by linarith)
    rw [indicator_of_notMem hx, h0]

/-- Strict positivity of `∫ x, tentKernel d x`. -/
theorem integral_tentKernel_pos (d : ℕ) : 0 < ∫ x, tentKernel d x := by
  let B := closedBall (0 : Euc d) (1 / 2)
  have hB_meas : MeasurableSet B := measurableSet_closedBall
  have hlow_int : Integrable (B.indicator (fun _ ↦ (1 / 2 : ℝ))) volume :=
    (integrable_indicator_iff hB_meas).mpr (integrableOn_const measure_closedBall_lt_top.ne)
  have hle : ∫ x, B.indicator (fun _ ↦ (1 / 2 : ℝ)) x ≤ ∫ x, tentKernel d x := by
    refine integral_mono hlow_int (integrable_tentKernel d) fun x ↦ ?_
    by_cases hx : x ∈ B
    · have hnorm : ‖x‖ ≤ 1 / 2 := by simpa [B, mem_closedBall, dist_zero_right] using hx
      rw [indicator_of_mem hx, tentKernel_apply]
      exact le_trans (by linarith) (le_max_right 0 (1 - ‖x‖))
    · rw [indicator_of_notMem hx]
      exact le_max_left 0 _
  have hpos : 0 < ∫ x, B.indicator (fun _ ↦ (1 / 2 : ℝ)) x := by
    rw [integral_indicator hB_meas, setIntegral_const, smul_eq_mul,
      volume_real_closedBall 0 (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hπ : 0 < unitBallVolume d := unitBallVolume_pos d
    positivity
  exact hpos.trans_le hle

/-- Normalized radial tent probability density
`tentProbDensity d x = (∫ y, tentKernel d y)⁻¹ * tentKernel d x` on `Euc d`. -/
@[nolint defsWithUnderscore]
noncomputable def tentProbDensity (d : ℕ) (x : Euc d) : ℝ :=
  (∫ y, tentKernel d y)⁻¹ * tentKernel d x

/-- Function-level definitional expansion of `tentProbDensity`. -/
theorem tentProbDensity_def (d : ℕ) :
    tentProbDensity d = fun x ↦ (∫ y, tentKernel d y)⁻¹ * tentKernel d x := by rfl

/-- Pointwise evaluation of `tentProbDensity d x`. -/
@[simp, grind =]
theorem tentProbDensity_apply (d : ℕ) (x : Euc d) :
    tentProbDensity d x = (∫ y, tentKernel d y)⁻¹ * tentKernel d x := by rfl

/-- `tentProbDensity d` is a genuine Lebesgue probability density on `Euc d`. -/
theorem isProbDensityOn_tentProbDensity (d : ℕ) : IsProbDensityOn volume (tentProbDensity d) := by
  have hZ : 0 < ∫ y, tentKernel d y := integral_tentKernel_pos d
  rw [isProbDensityOn_iff]
  refine ⟨((uniformContinuous_tentKernel d).continuous.measurable.const_mul _),
    fun x ↦ mul_nonneg (inv_nonneg.mpr hZ.le) (le_max_left 0 (1 - ‖x‖)),
    (integrable_tentKernel d).const_mul _, ?_⟩
  rw [tentProbDensity_def, integral_const_mul, inv_mul_cancel₀ hZ.ne']

/-- `tentProbDensity d` is uniformly continuous on `Euc d`. -/
theorem uniformContinuous_tentProbDensity (d : ℕ) : UniformContinuous (tentProbDensity d) :=
  (uniformContinuous_tentKernel d).const_smul (∫ y, tentKernel d y)⁻¹

/-- Explicit genuinely inhomogeneous sequence of probability densities
`f_i(x) = (1 - (i + 2)⁻¹) * tentProbDensity d x + (i + 2)⁻¹ * tentProbDensity d (x - v)`. -/
@[nolint defsWithUnderscore]
noncomputable def inhomTentDensitySeq (d : ℕ) (i : ℕ) (x : Euc d) : ℝ :=
  (1 - ((i : ℝ) + 2)⁻¹) * tentProbDensity d x +
    ((i : ℝ) + 2)⁻¹ * tentProbDensity d (x - WithLp.toLp 2 (fun _ : Fin d ↦ (2 : ℝ)))

/-- Function-level definitional expansion of `inhomTentDensitySeq`. -/
theorem inhomTentDensitySeq_def (d : ℕ) (i : ℕ) :
    inhomTentDensitySeq d i = fun x ↦
      (1 - ((i : ℝ) + 2)⁻¹) * tentProbDensity d x +
        ((i : ℝ) + 2)⁻¹ * tentProbDensity d (x - WithLp.toLp 2 (fun _ : Fin d ↦ (2 : ℝ))) := by
  rfl

/-- Pointwise evaluation of `inhomTentDensitySeq d i x`. -/
@[simp, grind =]
theorem inhomTentDensitySeq_apply (d : ℕ) (i : ℕ) (x : Euc d) :
    inhomTentDensitySeq d i x =
      (1 - ((i : ℝ) + 2)⁻¹) * tentProbDensity d x +
        ((i : ℝ) + 2)⁻¹ * tentProbDensity d (x - WithLp.toLp 2 (fun _ : Fin d ↦ (2 : ℝ))) := by
  rfl

/-- Every density `inhomTentDensitySeq d i` is a genuine Lebesgue probability density on
`Euc d`. -/
theorem isProbDensityOn_inhomTentDensitySeq (d : ℕ) (i : ℕ) :
    IsProbDensityOn volume (inhomTentDensitySeq d i) := by
  let v : Euc d := WithLp.toLp 2 (fun _ : Fin d ↦ (2 : ℝ))
  let α : ℝ := ((i : ℝ) + 2)⁻¹
  have hα_pos : 0 < α := by positivity
  have hα_le : α ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) i])
  have h1α_nn : 0 ≤ 1 - α := sub_nonneg.mpr hα_le
  have hρ0 := isProbDensityOn_tentProbDensity d
  have hρ1_meas : Measurable (fun x ↦ tentProbDensity d (x - v)) :=
    hρ0.measurable.comp (measurable_id.sub measurable_const)
  have hρ1_int : Integrable (fun x ↦ tentProbDensity d (x - v)) volume :=
    hρ0.integrable.comp_sub_right v
  have hρ1_one : ∫ x, tentProbDensity d (x - v) = 1 := by
    rw [integral_sub_right_eq_self (tentProbDensity d) v, hρ0.integral_eq_one]
  rw [isProbDensityOn_iff]
  refine ⟨(hρ0.measurable.const_mul (1 - α)).add (hρ1_meas.const_mul α),
    fun x ↦ add_nonneg (mul_nonneg h1α_nn (hρ0.nonneg x)) (mul_nonneg hα_pos.le (hρ0.nonneg _)),
    (hρ0.integrable.const_mul (1 - α)).add (hρ1_int.const_mul α), ?_⟩
  rw [inhomTentDensitySeq_def, integral_add (hρ0.integrable.const_mul (1 - α))
    (hρ1_int.const_mul α), integral_const_mul, integral_const_mul, hρ0.integral_eq_one, hρ1_one]
  ring

/-- In dimension `d > 0`, the densities `inhomTentDensitySeq d i` are pairwise distinct across
`i : ℕ`. -/
theorem inhomTentDensitySeq_ne_of_ne {d : ℕ} (hd : 0 < d) {i j : ℕ} (hij : i ≠ j) :
    inhomTentDensitySeq d i ≠ inhomTentDensitySeq d j := by
  intro hEq
  have h0 := congrFun hEq 0
  simp only [inhomTentDensitySeq_apply, zero_sub] at h0
  let v : Euc d := WithLp.toLp 2 (fun _ : Fin d ↦ (2 : ℝ))
  have hv_norm : 2 ≤ ‖-v‖ := by
    rw [norm_neg]
    simpa [v] using PiLp.norm_apply_le (p := 2) v ⟨0, hd⟩
  have hρv0 : tentProbDensity d (-v) = 0 := by
    rw [tentProbDensity_apply, tentKernel_apply, max_eq_left (by linarith), mul_zero]
  have hρ0_pos : 0 < tentProbDensity d 0 := by
    rw [tentProbDensity_apply, tentKernel_apply, norm_zero, sub_zero, max_eq_right zero_le_one,
      mul_one]
    exact inv_pos.mpr (integral_tentKernel_pos d)
  rw [hρv0, mul_zero, add_zero, mul_zero, add_zero] at h0
  have hinv_eq : ((i : ℝ) + 2)⁻¹ = ((j : ℝ) + 2)⁻¹ := by
    have hmul := mul_right_cancel₀ hρ0_pos.ne' h0
    linarith
  have hcast_eq : (i : ℝ) + 2 = (j : ℝ) + 2 := inv_injective hinv_eq
  exact hij (Nat.cast_injective (by linarith : (i : ℝ) = (j : ℝ)))

/-- The inhomogeneous density sequence `inhomTentDensitySeq d` converges uniformly in Cesàro
mean to `tentProbDensity d`. -/
theorem hasUniformCesaroConvergence_inhomTentDensitySeq (d : ℕ) :
    HasUniformCesaroConvergence (inhomTentDensitySeq d) (tentProbDensity d) := by
  rw [hasUniformCesaroConvergence_iff]
  intro ε hε
  let v : Euc d := WithLp.toLp 2 (fun _ : Fin d ↦ (2 : ℝ))
  let α : ℕ → ℝ := fun i ↦ ((i : ℝ) + 2)⁻¹
  have hα_cesaro : Tendsto (inhomCesaroMean α) atTop (𝓝 0) :=
    tendsto_inhomCesaroMean_of_tendsto
      (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 2
        tendsto_natCast_atTop_atTop))
  have hZ : 0 < ∫ y, tentKernel d y := integral_tentKernel_pos d
  let M : ℝ := 2 * (∫ y, tentKernel d y)⁻¹ + 1
  have hM_pos : 0 < M := by positivity
  have habs_le : ∀ y, |tentProbDensity d y| ≤ (∫ z, tentKernel d z)⁻¹ := fun y ↦ by
    rw [abs_of_nonneg ((isProbDensityOn_tentProbDensity d).nonneg y), tentProbDensity_apply]
    exact mul_le_of_le_one_right (inv_nonneg.mpr hZ.le)
      (max_le zero_le_one (sub_le_self 1 (norm_nonneg y)))
  filter_upwards [(tendsto_order.mp hα_cesaro).2 (ε / M) (div_pos hε hM_pos),
    eventually_ne_atTop 0] with n hn_α hn0 x
  have hdiff : inhomCesaroMean (fun i ↦ inhomTentDensitySeq d i x) n - tentProbDensity d x =
      inhomCesaroMean α n * (tentProbDensity d (x - v) - tentProbDensity d x) := by
    have hpt : (fun i ↦ inhomTentDensitySeq d i x) = fun i ↦
        tentProbDensity d x + (tentProbDensity d (x - v) - tentProbDensity d x) * α i := by
      ext i
      dsimp [α, v]
      rw [inhomTentDensitySeq_apply]
      ring
    rw [hpt, inhomCesaroMean_add, inhomCesaroMean_const hn0, inhomCesaroMean_apply,
      inhomCesaroMean_apply, ← Finset.mul_sum]
    ring
  have hα_nn : 0 ≤ inhomCesaroMean α n :=
    inhomCesaroMean_nonneg fun i _ ↦ by dsimp [α]; positivity
  rw [hdiff, abs_mul, abs_of_nonneg hα_nn]
  have hbound : |tentProbDensity d (x - v) - tentProbDensity d x| ≤ M :=
    (abs_sub _ _).trans ((add_le_add (habs_le _) (habs_le x)).trans (by dsimp [M]; linarith))
  have h1 := mul_le_mul_of_nonneg_left hbound hα_nn
  have h2 := (mul_lt_mul_of_pos_right hn_α hM_pos).trans_eq (div_mul_cancel₀ ε hM_pos.ne')
  linarith

/-- **Complete non-vacuity and inhomogeneous wireless regression witness**: in every positive
dimension `d > 0`, for `r₀ > 0` and `δ > 2`, there exist pairwise-distinct inhomogeneous
Lebesgue probability densities `f_i` converging uniformly in Cesàro mean to a uniformly
continuous probability density `fLim` such that the Cesàro average MSE of
`knnUniversalRegressor d canonicalKnnCount` on `wirelessPathLossProfile r₀ δ` converges to `0`. -/
theorem exists_inhomogeneous_wireless_regression_witness {d : ℕ} (hd : 0 < d) {r₀ δ : ℝ}
    (hr₀ : 0 < r₀) (hδ : 2 < δ) :
    ∃ (f : ℕ → Euc d → ℝ) (fLim : Euc d → ℝ),
      (∀ i, IsProbDensityOn volume (f i)) ∧ (∀ i j, i ≠ j → f i ≠ f j) ∧
      IsProbDensityOn volume fLim ∧ UniformContinuous fLim ∧
      HasUniformCesaroConvergence f fLim ∧
      Tendsto (regAvgMSE (knnUniversalRegressor d canonicalKnnCount) f
        (wirelessPathLossProfile r₀ δ) (fun _ ↦ Measure.dirac 0)) atTop (𝓝 0) :=
  ⟨inhomTentDensitySeq d, tentProbDensity d, isProbDensityOn_inhomTentDensitySeq d,
    fun _ _ hij ↦ inhomTentDensitySeq_ne_of_ne hd hij, isProbDensityOn_tentProbDensity d,
    uniformContinuous_tentProbDensity d, hasUniformCesaroConvergence_inhomTentDensitySeq d,
    tendsto_regAvgMSE_wirelessPathLossProfile hd hr₀ hδ (isProbDensityOn_inhomTentDensitySeq d)
      (isProbDensityOn_tentProbDensity d) (uniformContinuous_tentProbDensity d)
      (hasUniformCesaroConvergence_inhomTentDensitySeq d)⟩

/-- Symmetric Rademacher noise measure `(1 / 2) δ_{-1} + (1 / 2) δ_{1}` on `ℝ`, having amplitude
bound `1`, mean `0`, and variance `1`. -/
@[nolint defsWithUnderscore]
noncomputable def rademacherNoise : Measure ℝ :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac (-1 : ℝ) + (2 : ℝ≥0∞)⁻¹ • Measure.dirac (1 : ℝ)

/-- Definitional expansion of `rademacherNoise`. -/
theorem rademacherNoise_def :
    rademacherNoise =
      (2 : ℝ≥0∞)⁻¹ • Measure.dirac (-1 : ℝ) + (2 : ℝ≥0∞)⁻¹ • Measure.dirac (1 : ℝ) := by rfl

/-- `rademacherNoise` is a bounded zero-mean probability measure with amplitude bound `1` and
strictly positive variance `1`. -/
theorem isBoundedZeroMeanNoise_rademacherNoise :
    IsBoundedZeroMeanNoise rademacherNoise 1 1 := by
  have hprob : IsProbabilityMeasure rademacherNoise := ⟨by
    rw [rademacherNoise_def, add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Measure.dirac_apply' _ MeasurableSet.univ]
    simp [ENNReal.inv_two_add_inv_two]⟩
  have hmeas_abs : MeasurableSet {w : ℝ | |w| ≤ 1} :=
    (isClosed_le continuous_abs continuous_const).measurableSet
  have hae : ∀ᵐ w ∂rademacherNoise, |w| ≤ 1 := by
    rw [rademacherNoise_def, ae_add_measure_iff]
    constructor <;>
    · refine Measure.ae_smul_measure ?_ _
      rw [ae_dirac_iff hmeas_abs]
      norm_num
  have hhalf_ne : (2 : ℝ≥0∞)⁻¹ ≠ ⊤ := by simp
  have hhalf_toReal : ((2 : ℝ≥0∞)⁻¹).toReal = (2 : ℝ)⁻¹ := by norm_num
  have hint_id : ∫ w, w ∂rademacherNoise = 0 := by
    rw [rademacherNoise_def, integral_add_measure
      (integrable_dirac (by norm_num) |>.smul_measure hhalf_ne)
      (integrable_dirac (by norm_num) |>.smul_measure hhalf_ne),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      smul_eq_mul, smul_eq_mul, hhalf_toReal]
    ring
  have hint_sq : ∫ w, w ^ 2 ∂rademacherNoise = 1 := by
    rw [rademacherNoise_def, integral_add_measure
      (integrable_dirac (by norm_num) |>.smul_measure hhalf_ne)
      (integrable_dirac (by norm_num) |>.smul_measure hhalf_ne),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      smul_eq_mul, smul_eq_mul, hhalf_toReal]
    norm_num
  exact isBoundedZeroMeanNoise_iff.mpr ⟨hprob, hae, hint_id, hint_sq⟩

/-- **Inhomogeneous noisy regression witness**: in every positive dimension `d > 0`, there exist
pairwise-distinct inhomogeneous probability densities `f_i` converging uniformly in Cesàro mean to
`fLim`, a non-constant bounded uniformly continuous regression function `h`
(`wirelessPathLossProfile 1 3`), and bounded zero-mean noise `ν` with strictly positive amplitude
`C = 1` and variance `σSq = 1` such that `regAvgMSE` of
`knnUniversalRegressor d canonicalKnnCount` converges to `1`. -/
theorem exists_inhomogeneous_noisy_regression_witness {d : ℕ} (hd : 0 < d) :
    ∃ (f : ℕ → Euc d → ℝ) (fLim h : Euc d → ℝ) (ν : ℕ → Measure ℝ) (M C σSq : ℝ),
      (∀ i, IsProbDensityOn volume (f i)) ∧ (∀ i j, i ≠ j → f i ≠ f j) ∧
      IsProbDensityOn volume fLim ∧ UniformContinuous fLim ∧
      HasUniformCesaroConvergence f fLim ∧ UniformContinuous h ∧ (∀ x, |h x| ≤ M) ∧
      (∃ x y, h x ≠ h y) ∧ 0 < C ∧ 0 < σSq ∧
      (∀ i, IsBoundedZeroMeanNoise (ν i) C σSq) ∧
      Tendsto (regAvgMSE (knnUniversalRegressor d canonicalKnnCount) f h ν) atTop (𝓝 σSq) := by
  refine ⟨inhomTentDensitySeq d, tentProbDensity d, wirelessPathLossProfile 1 3,
    fun _ ↦ rademacherNoise, ((1 : ℝ) ^ 2) ^ (-(3 : ℝ) / 2), 1, 1,
    isProbDensityOn_inhomTentDensitySeq d, fun _ _ hij ↦ inhomTentDensitySeq_ne_of_ne hd hij,
    isProbDensityOn_tentProbDensity d, uniformContinuous_tentProbDensity d,
    hasUniformCesaroConvergence_inhomTentDensitySeq d,
    uniformContinuous_wirelessPathLossProfile zero_lt_one (by norm_num),
    abs_wirelessPathLossProfile_le zero_lt_one (by norm_num), ?_, zero_lt_one, zero_lt_one,
    fun _ ↦ isBoundedZeroMeanNoise_rademacherNoise,
    tendsto_regAvgMSE_knnUniversalRegressor hd (isProbDensityOn_inhomTentDensitySeq d)
      (isProbDensityOn_tentProbDensity d) (uniformContinuous_tentProbDensity d)
      (hasUniformCesaroConvergence_inhomTentDensitySeq d)
      (uniformContinuous_wirelessPathLossProfile zero_lt_one (by norm_num))
      (abs_wirelessPathLossProfile_le zero_lt_one (by norm_num))
      (fun _ ↦ isBoundedZeroMeanNoise_rademacherNoise)⟩
  let y : Euc d := WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))
  have hy_norm : 1 ≤ ‖y‖ := by simpa [y] using PiLp.norm_apply_le (p := 2) y ⟨0, hd⟩
  refine ⟨0, y, ne_of_gt ?_⟩
  rw [wirelessPathLossProfile_apply, wirelessPathLossProfile_apply, norm_zero, zero_pow two_ne_zero,
    zero_add]
  exact Real.rpow_lt_rpow_of_neg (sq_pos_of_pos zero_lt_one) (by nlinarith) (by norm_num)

end WirelessApplications

end Papers.arxiv_2404_02262
