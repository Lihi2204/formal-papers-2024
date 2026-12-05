module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Wang, Alexandre H Thiery, "Normalizing
   flow regularization for photoacoustic tomography", arXiv:2409.16564,
   https://arxiv.org/abs/2409.16564, DOI: https://doi.org/10.1088/1361-6420/ad7d30. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_16564.WaveAndMapDefs
public import Papers.arxiv_2409_16564.GlowModel
public import Papers.arxiv_2409_16564.WellPosedness
import Papers.arxiv_2409_16564.WaveAndFlow
import Papers.arxiv_2409_16564.GlowWitnesses

/-!
# Wave Model and Regularizer Counterexamples for Source Statement Discrepancies

Self-contained counterexamples on canonical Euclidean and Glow carriers, proved under standard
Lean axioms, witnessing compiled-source statement discrepancies for the photoacoustic wave model
and normalizing-flow regularizer properties in Chao Wang and Alexandre H. Thiery's *Normalizing
flow regularization for photoacoustic tomography* (`arXiv:2409.16564`, `glow_3rd_clean.tex`).

## Main declarations

* `Papers.arxiv_2409_16564.counterexample_kirchhoff_speed_factor`: extraneous speed factor `c₀`
  in the spherical-mean formula (`sec:PAT.IP`, line 291), witnessed on a compactly supported `C³`
  initial pressure field solving `eq:wave`.
* `Papers.arxiv_2409_16564.counterexample_scaleShift_neg_regularizer`,
  `Papers.arxiv_2409_16564.counterexample_scaleShift_density_gt_one`: strictly negative values of
  a continuous coercive `NormalizingFlow.regularizer` and of `-log π_{θ⋆}` (`π_{θ⋆}(0) > 1`)
  (`as:noise-assumption`, line 658).
* `Papers.arxiv_2409_16564.counterexample_glow_no_minimizer`: unboundedness below and
  nonexistence of global minimizers for `tikhonovMapObj projFstCLM` with
  `GlowFlow.nonCoerciveExample` (`the:1`, lines 478–495).
* `Papers.arxiv_2409_16564.counterexample_monotonicity_L_neg_R`: non-monotonicity of the optimal
  value `λ ↦ ℒ(x_λ; λ, y)` with bijective forward operator `F = id` when `R` takes negative values
  (`the:monotonicity-of-R`, lines 578, 599).

## Source correspondence

* `sec:PAT.IP` (line 291), `the:1` (lines 478–495), `the:monotonicity-of-R` (lines 578, 599), and
  `as:noise-assumption` (line 658) of `glow_3rd_clean.tex` (`arXiv:2409.16564`).

## Formalization notes

Each theorem below formalizes one of the compiled-source statement discrepancies for the acoustic
wave formula and normalizing-flow regularizers on canonical carriers satisfying the standing
assumptions of the paper (`Papers/arxiv_2409_16564/README.md`, `## Formalization Notes`, Items
1–4).
-/

public section

namespace Papers.arxiv_2409_16564

open Filter InnerProductSpace Laplacian Metric Set
open scoped ContDiff Topology

/-! ### Private Helpers -/

private lemma norm_fin1 (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  rw [← sq_eq_sq₀ (norm_nonneg x) (abs_nonneg (x 0)),
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one, sq_abs]

/-! ### 1. Kirchhoff Wave Formula Speed Factor -/

private lemma hasDerivAt_max_zero_pow_succ_succ (k : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (max s 0) ^ (k + 2))
      (((k + 2 : ℕ) : ℝ) * (max t 0) ^ (k + 1)) t := by
  have hk2 : k + 2 ≠ 0 := by omega
  have hk1 : k + 1 ≠ 0 := by omega
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : ∀ᶠ s in 𝓝 t, (max s 0) ^ (k + 2) = 0 :=
      (eventually_lt_nhds ht).mono fun s hs ↦ by
        rw [max_eq_right hs.le, zero_pow hk2]
    rw [max_eq_right ht.le, zero_pow hk1, mul_zero]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [max_self, zero_pow hk1, mul_zero]
    refine hasDerivAt_iff_tendsto_slope.mpr ?_
    have hcont : Continuous (fun s : ℝ ↦ |s| ^ (k + 1)) := continuous_abs.pow (k + 1)
    have hnorm : Tendsto (fun s : ℝ ↦ |s| ^ (k + 1)) (𝓝[≠] 0) (𝓝 0) := by
      have h0 : |(0 : ℝ)| ^ (k + 1) = 0 := by rw [abs_zero, zero_pow hk1]
      simpa only [h0] using
        (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun s ↦ ?_) hnorm)
    by_cases hs : s = 0
    · simp [hs]
    · rw [slope_def_field, sub_zero, max_self, zero_pow hk2, sub_zero, Real.norm_eq_abs,
        abs_div]
      rcases le_total s 0 with hle | hge
      · rw [max_eq_right hle, zero_pow hk2, abs_zero, zero_div]
        positivity
      · rw [max_eq_left hge, pow_succ, abs_mul, abs_pow,
          mul_div_cancel_right₀ _ (abs_ne_zero.mpr hs)]
  · have hev : ∀ᶠ s in 𝓝 t, (max s 0) ^ (k + 2) = s ^ (k + 2) :=
      (eventually_gt_nhds ht).mono fun s hs ↦ by rw [max_eq_left hs.le]
    rw [max_eq_left ht.le]
    exact (hasDerivAt_pow (k + 2) t).congr_of_eventuallyEq hev

private lemma contDiff_max_zero_four : ContDiff ℝ 3 (fun s : ℝ ↦ (max s 0) ^ 4) := by
  have hc1 : ContDiff ℝ 1 (fun s : ℝ ↦ (max s 0) ^ 2) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun t ↦ (hasDerivAt_max_zero_pow_succ_succ 0 t).differentiableAt, ?_⟩
    have hd : deriv (fun s : ℝ ↦ (max s 0) ^ 2) = fun t : ℝ ↦ 2 * max t 0 := funext fun t ↦ by
      simpa using (hasDerivAt_max_zero_pow_succ_succ 0 t).deriv
    rw [hd]
    exact continuous_const.mul (continuous_id.max continuous_const)
  have hc2 : ContDiff ℝ 2 (fun s : ℝ ↦ (max s 0) ^ 3) := by
    rw [show (2 : ℕ∞ω) = (1 : ℕ) + 1 by norm_num, contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (hasDerivAt_max_zero_pow_succ_succ 1 t).differentiableAt, by simp, ?_⟩
    have hd : deriv (fun s : ℝ ↦ (max s 0) ^ 3) = fun t : ℝ ↦ 3 * (max t 0) ^ 2 :=
      funext fun t ↦ by simpa using (hasDerivAt_max_zero_pow_succ_succ 1 t).deriv
    rw [hd]
    exact contDiff_const.mul hc1
  rw [show (3 : ℕ∞ω) = (2 : ℕ) + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_max_zero_pow_succ_succ 2 t).differentiableAt, by simp, ?_⟩
  have hd : deriv (fun s : ℝ ↦ (max s 0) ^ 4) = fun t : ℝ ↦ 4 * (max t 0) ^ 3 :=
    funext fun t ↦ by simpa using (hasDerivAt_max_zero_pow_succ_succ 2 t).deriv
  rw [hd]
  exact contDiff_const.mul hc2

/-- For the compactly supported `C³` initial pressure `p₀ y = (max (1 - ‖y‖ ^ 2) 0) ^ 4`
supported inside `Ω = ball 0 1` (so `kirchhoffPressure p₀ c₀` solves the classical 3D wave Cauchy
problem `eq:wave`), with acoustic speed `c₀ = 2` at `r = 0`, differentiating
`(c₀ * s) * sphericalMean p₀ (c₀ * s) r` yields `2 ≠ 1 = p₀ r` at `t = 0` and
`23625 / 32768 ≠ 23625 / 65536 = kirchhoffPressure p₀ c₀ r (1 / 8)` at positive time `t = 1 / 8`.
-/
theorem counterexample_kirchhoff_speed_factor :
    let Ω : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 1
    let p₀ : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ (max (1 - ‖y‖ ^ 2) 0) ^ 4
    let c₀ : ℝ := 2
    let r : EuclideanSpace ℝ (Fin 3) := 0
    ContDiff ℝ 3 p₀ ∧ HasCompactSupport p₀ ∧ (∀ y ∉ Ω, p₀ y = 0) ∧
      (∀ x t, deriv (deriv (fun s ↦ kirchhoffPressure p₀ c₀ x s)) t -
        c₀ ^ 2 * Δ (fun z ↦ kirchhoffPressure p₀ c₀ z t) x = 0) ∧
      (∀ x, kirchhoffPressure p₀ c₀ x 0 = p₀ x) ∧
      (∀ x, deriv (fun s ↦ kirchhoffPressure p₀ c₀ x s) 0 = 0) ∧
      deriv (fun s ↦ (c₀ * s) * TauCeti.sphericalMean p₀ (c₀ * s) r) 0 = 2 ∧
      kirchhoffPressure p₀ c₀ r 0 = 1 ∧
      p₀ r = 1 ∧
      deriv (fun s ↦ (c₀ * s) * TauCeti.sphericalMean p₀ (c₀ * s) r) 0 ≠ p₀ r ∧
      kirchhoffPressure p₀ c₀ r (1 / 8) = 23625 / 65536 ∧
      deriv (fun s ↦ (c₀ * s) * TauCeti.sphericalMean p₀ (c₀ * s) r) (1 / 8) = 23625 / 32768 ∧
      deriv (fun s ↦ (c₀ * s) * TauCeti.sphericalMean p₀ (c₀ * s) r) (1 / 8) ≠
        kirchhoffPressure p₀ c₀ r (1 / 8) := by
  intro Ω p₀ c₀ r
  have hp₀3 : ContDiff ℝ 3 p₀ :=
    contDiff_max_zero_four.comp (contDiff_const.sub (contDiff_id.norm_sq ℝ))
  have hp₀2 : ContDiff ℝ 2 p₀ := hp₀3.of_le (by norm_num)
  have hp₀ : ContDiff ℝ 1 p₀ := hp₀3.of_le (by norm_num)
  have hout : ∀ y ∉ Ω, p₀ y = 0 := fun y hy ↦ by
    have hnorm : 1 ≤ ‖y‖ := by simpa [Ω, Metric.mem_ball, dist_zero_right] using hy
    have hsq : 1 ≤ ‖y‖ ^ 2 := by nlinarith
    have hle : 1 - ‖y‖ ^ 2 ≤ 0 := sub_nonpos.mpr hsq
    change (max (1 - ‖y‖ ^ 2) 0) ^ 4 = 0
    rw [max_eq_right hle, zero_pow (by norm_num)]
  have hsupp : HasCompactSupport p₀ := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) ?_
    intro y hy
    by_contra hnot
    exact hy (hout y fun hb ↦ hnot (Metric.ball_subset_closedBall hb))
  have hp0r : p₀ r = 1 := by simp [p₀, r]
  have hkir0 : kirchhoffPressure p₀ c₀ r 0 = 1 := by
    rw [kirchhoffPressure_zero hp₀ c₀ r, hp0r]
  have hder0 : deriv (fun s ↦ (c₀ * s) * TauCeti.sphericalMean p₀ (c₀ * s) r) 0 = 2 := by
    rw [deriv_mul_speed_mul_sphericalMean_eq hp₀ c₀ r 0, hkir0]
    norm_num [c₀]
  have hsph : ∀ R : ℝ, TauCeti.sphericalMean p₀ R r = (max (1 - R ^ 2) 0) ^ 4 := fun R ↦ by
    have hfun : (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ p₀ (r + R • (θ : _))) =
        fun _ ↦ (max (1 - R ^ 2) 0) ^ 4 := funext fun θ ↦ by
      have hnorm : ‖r + R • (θ : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = R ^ 2 := by
        rw [show r + R • (θ : EuclideanSpace ℝ (Fin 3)) = R • (θ : _) by simp [r],
          norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_eq_abs, sq_abs]
      change (max (1 - ‖r + R • (θ : _)‖ ^ 2) 0) ^ 4 = (max (1 - R ^ 2) 0) ^ 4
      rw [hnorm]
    have havg := TauCeti.sphericalMean_const ((max (1 - R ^ 2) 0) ^ 4) R r
    rw [TauCeti.sphericalMean_def] at havg
    rw [TauCeti.sphericalMean_def, hfun]
    exact havg
  have hkir8 : kirchhoffPressure p₀ c₀ r (1 / 8) = 23625 / 65536 := by
    rw [← deriv_mul_sphericalMean_eq_kirchhoffPressure hp₀ c₀ r (1 / 8)]
    have hpoly : ∀ᶠ s in 𝓝 (1 / 8 : ℝ),
        s * TauCeti.sphericalMean p₀ (c₀ * s) r = s * (1 - 4 * s ^ 2) ^ 4 := by
      filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)
        (by norm_num : (1 / 8 : ℝ) < 1 / 4)] with s hs
      rw [hsph (c₀ * s)]
      have hc0 : c₀ = 2 := rfl
      have hsq : (c₀ * s) ^ 2 < 1 := by
        rw [hc0]
        nlinarith [hs.1, hs.2]
      rw [max_eq_left (by linarith), hc0]
      ring_nf
    have hhd : HasDerivAt (fun s : ℝ ↦ s * (1 - 4 * s ^ 2) ^ 4) (23625 / 65536) (1 / 8) := by
      have hbase : HasDerivAt (fun s : ℝ ↦ s * (1 - 4 * s ^ 2) ^ 4)
          (1 * (1 - 4 * (1 / 8 : ℝ) ^ 2) ^ 4 +
            (1 / 8 : ℝ) * (4 * (1 - 4 * (1 / 8 : ℝ) ^ 2) ^ 3 * (0 - 4 * (2 * (1 / 8 : ℝ) ^ 1))))
          (1 / 8) :=
        (hasDerivAt_id' (1 / 8 : ℝ)).mul
          (((hasDerivAt_const (1 / 8 : ℝ) 1).sub
            (((hasDerivAt_pow 2 (1 / 8 : ℝ)).const_mul 4))).pow 4)
      convert hbase using 1
      norm_num
    exact (hhd.congr_of_eventuallyEq hpoly).deriv
  have hder8 :
      deriv (fun s ↦ (c₀ * s) * TauCeti.sphericalMean p₀ (c₀ * s) r) (1 / 8) = 23625 / 32768 := by
    rw [deriv_mul_speed_mul_sphericalMean_eq hp₀ c₀ r (1 / 8), hkir8]
    norm_num [c₀]
  refine ⟨hp₀3, hsupp, hout,
    fun x t ↦ kirchhoffPressure_waveEq hp₀3 c₀ x t,
    fun x ↦ kirchhoffPressure_zero hp₀ c₀ x,
    fun x ↦ deriv_kirchhoffPressure_zero hp₀2 c₀ x,
    hder0, hkir0, hp0r, ?_, hkir8, hder8, ?_⟩
  · rw [hder0, hp0r]
    norm_num
  · rw [hkir8, hder8]
    norm_num

/-! ### 2. Negative Values of Normalizing-Flow Regularizers -/

/-- `NormalizingFlow.scaleShift` with scale `2` and shift `0` on `ℝ¹` defines a continuous,
coercive normalizing-flow regularizer that takes the strictly negative value `-Real.log 2` at `0`.
-/
theorem counterexample_scaleShift_neg_regularizer :
    let N := NormalizingFlow.scaleShift (by norm_num : (2 : ℝ) ≠ 0)
      (0 : EuclideanSpace ℝ (Fin 1))
    Continuous N.regularizer ∧ IsCoercive N.regularizer ∧
      N.regularizer 0 = -Real.log 2 ∧ N.regularizer 0 < 0 ∧ ¬ ∀ x, 0 ≤ N.regularizer x := by
  intro N
  have hform : ∀ x : EuclideanSpace ℝ (Fin 1), N.regularizer x = 2 * ‖x‖ ^ 2 - Real.log 2 := by
    intro x
    rw [NormalizingFlow.regularizer_scaleShift (by norm_num : (2 : ℝ) ≠ 0) 0 x, add_zero,
      norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_pow, Nat.cast_one, one_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring
  have hcont : Continuous N.regularizer := by
    have heq : N.regularizer = fun x ↦ 2 * ‖x‖ ^ 2 - Real.log 2 := funext hform
    rw [heq]
    fun_prop
  have hcoerc : IsCoercive N.regularizer := by
    rw [isCoercive_iff]
    have ht : Tendsto (fun r : ℝ ↦ 2 * r ^ 2 - Real.log 2) atTop atTop :=
      ((tendsto_pow_atTop two_ne_zero).const_mul_atTop (by norm_num)).atTop_add
        tendsto_const_nhds
    have hcomp : Tendsto (fun x : EuclideanSpace ℝ (Fin 1) ↦ 2 * ‖x‖ ^ 2 - Real.log 2)
        (cocompact (EuclideanSpace ℝ (Fin 1))) atTop :=
      ht.comp tendsto_norm_cocompact_atTop
    simpa only [← hform] using hcomp
  have h0 : N.regularizer 0 = -Real.log 2 := by
    rw [hform 0, norm_zero, zero_pow two_ne_zero, mul_zero, zero_sub]
  have hneg : N.regularizer 0 < 0 := by
    rw [h0]
    exact neg_lt_zero.mpr (Real.log_pos (by norm_num))
  exact ⟨hcont, hcoerc, h0, hneg, fun h ↦ absurd (h 0) (not_le.mpr hneg)⟩

/-- `NormalizingFlow.scaleShift` with scale `4` and shift `0` on `ℝ¹` yields both a probability
density exceeding `1` at `0` (`π_θ(0) > 1`), strictly negative exact negative log-density
`-log π_θ(0) < 0`, and strictly negative `N.regularizer 0 = -Real.log 4 < 0`
(`glow_3rd_clean.tex:658`). -/
theorem counterexample_scaleShift_density_gt_one :
    let N := NormalizingFlow.scaleShift (by norm_num : (4 : ℝ) ≠ 0)
      (0 : EuclideanSpace ℝ (Fin 1))
    Continuous N.regularizer ∧ IsCoercive N.regularizer ∧
      N.regularizer 0 = -Real.log 4 ∧ N.regularizer 0 < 0 ∧
      1 < N.pushforwardDensity (stdGaussianDensity 1) 0 ∧
      -Real.log (N.pushforwardDensity (stdGaussianDensity 1) 0) < 0 := by
  intro N
  have hform : ∀ x : EuclideanSpace ℝ (Fin 1), N.regularizer x = 8 * ‖x‖ ^ 2 - Real.log 4 := by
    intro x
    rw [NormalizingFlow.regularizer_scaleShift (by norm_num : (4 : ℝ) ≠ 0) 0 x, add_zero,
      norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), mul_pow, Nat.cast_one, one_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    ring
  have hcoerc : IsCoercive N.regularizer := by
    rw [isCoercive_iff]
    have ht : Tendsto (fun r : ℝ ↦ 8 * r ^ 2 - Real.log 4) atTop atTop :=
      ((tendsto_pow_atTop two_ne_zero).const_mul_atTop (by norm_num)).atTop_add
        tendsto_const_nhds
    have hcomp : Tendsto (fun x : EuclideanSpace ℝ (Fin 1) ↦ 8 * ‖x‖ ^ 2 - Real.log 4)
        (cocompact (EuclideanSpace ℝ (Fin 1))) atTop :=
      ht.comp tendsto_norm_cocompact_atTop
    simpa only [← hform] using hcomp
  have hR0 : N.regularizer 0 = -Real.log 4 := by
    rw [hform 0, norm_zero, zero_pow two_ne_zero, mul_zero, zero_sub]
  have hRneg : N.regularizer 0 < 0 := by
    rw [hR0]
    exact neg_lt_zero.mpr (Real.log_pos (by norm_num))
  have hdens_gt : 1 < N.pushforwardDensity (stdGaussianDensity 1) 0 := by
    rw [NormalizingFlow.pushforwardDensity_def, NormalizingFlow.scaleShift_apply,
      NormalizingFlow.det_fderiv_scaleShift (by norm_num : (4 : ℝ) ≠ 0) 0 0,
      stdGaussianDensity_def]
    simp only [smul_zero, add_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, neg_zero, zero_div, Real.exp_zero, mul_one, pow_one, Nat.cast_one]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    have hsqrt_lt : (2 * Real.pi) ^ ((1 : ℝ) / 2) < 4 := by
      rw [← Real.sqrt_eq_rpow]
      exact (Real.sqrt_lt' (by norm_num)).mpr (by linarith [Real.pi_le_four])
    have hrpow_inv : (2 * Real.pi) ^ (-(1 : ℝ) / 2) = ((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ := by
      rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg h2pi_pos.le]
    have hpos_half : 0 < (2 * Real.pi) ^ ((1 : ℝ) / 2) := by positivity
    rw [hrpow_inv, inv_mul_eq_div, one_lt_div hpos_half]
    exact hsqrt_lt
  exact ⟨N.continuous_regularizer, hcoerc, hR0, hRneg, hdens_gt,
    neg_lt_zero.mpr (Real.log_pos hdens_gt)⟩

/-! ### 3. Unboundedness Below of ReLU Glow Objectives -/

/-- Pairing the two-step ReLU flow `GlowFlow.nonCoerciveExample` with the linear projection
`projFstCLM` produces a regularized MAP objective that is unbounded below and admits no global
minimizer for every `lam > 0` and `y : EuclideanSpace ℝ (Fin 1)`. -/
theorem counterexample_glow_no_minimizer {lam : ℝ} (hlam : 0 < lam)
    (y : EuclideanSpace ℝ (Fin 1)) :
    let R := GlowFlow.nonCoerciveExample.regularizer NeuralNetwork.continuous_relu
    ¬ BddBelow (Set.range (tikhonovMapObj projFstCLM R lam y)) ∧
      ¬ ∃ x : EuclideanSpace ℝ (Fin 2),
        IsMinOn (tikhonovMapObj projFstCLM R lam y) Set.univ x := by
  intro R
  let ray : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
    WithLp.toLp 2 ![Real.log t * Real.exp (-t), t]
  have hray_bound : ∀ t : ℝ, 1 ≤ t →
      tikhonovMapObj projFstCLM R lam y (ray t) ≤
        (1 / 2 : ℝ) * (|y 0| + 1) ^ 2 + lam * R (ray t) := fun t ht ↦ by
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
    have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg ht
    have hlog_le : Real.log t ≤ t := (Real.log_le_sub_one_of_pos ht0).trans (by linarith)
    have hexp_ge : t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
    have hexp_pos : 0 < Real.exp t := Real.exp_pos t
    have hcoord_nn : 0 ≤ Real.log t * Real.exp (-t) :=
      mul_nonneg hlog_nn (Real.exp_nonneg _)
    have hcoord_le : Real.log t * Real.exp (-t) ≤ 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one hexp_pos]
      exact hlog_le.trans hexp_ge
    have hnorm : ‖y - projFstCLM (ray t)‖ ≤ |y 0| + 1 := by
      rw [norm_fin1, PiLp.sub_apply, projFstCLM_apply]
      have hr0 : (WithLp.toLp 2 ![(ray t) 0] : EuclideanSpace ℝ (Fin 1)) 0 =
          Real.log t * Real.exp (-t) := rfl
      rw [hr0]
      have habs : |Real.log t * Real.exp (-t)| ≤ 1 := abs_le.mpr ⟨by linarith, hcoord_le⟩
      exact (abs_sub (y 0) _).trans (by linarith)
    have hsq : ‖y - projFstCLM (ray t)‖ ^ 2 ≤ (|y 0| + 1) ^ 2 := by
      nlinarith [norm_nonneg (y - projFstCLM (ray t))]
    rw [tikhonovMapObj_apply]
    linarith
  have htend : Tendsto (fun t ↦ tikhonovMapObj projFstCLM R lam y (ray t)) atTop atBot := by
    have hupper : Tendsto (fun t ↦ (1 / 2 : ℝ) * (|y 0| + 1) ^ 2 + lam * R (ray t))
        atTop atBot := by
      have hmul : Tendsto (fun t ↦ lam * R (ray t)) atTop atBot :=
        GlowFlow.tendsto_nonCoerciveExample_regularizer_ray.const_mul_atBot hlam
      exact tendsto_const_nhds.add_atBot hmul
    exact tendsto_atBot_mono' _ (eventually_ge_atTop (1 : ℝ) |>.mono hray_bound) hupper
  have hnot_bdd : ¬ BddBelow (Set.range (tikhonovMapObj projFstCLM R lam y)) := by
    rintro ⟨m, hm⟩
    obtain ⟨t, ht⟩ := (htend.eventually (eventually_lt_atBot m)).exists
    exact absurd (hm (Set.mem_range_self (ray t))) (not_le.mpr ht)
  refine ⟨hnot_bdd, fun ⟨x, hx⟩ ↦ hnot_bdd ⟨tikhonovMapObj projFstCLM R lam y x, ?_⟩⟩
  rintro _ ⟨z, rfl⟩
  exact hx (mem_univ z)

/-! ### 4. Non-Monotonicity of the Optimal Regularized Objective Value -/

/-- With `R` the continuous, coercive regularizer of `NormalizingFlow.scaleShift` (`c = 2`),
`F = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))`, and `y = 0`, `F` is bijective and `0`
minimizes `tikhonovMapObj F R lam 0` for both `lam = 1` and `lam = 2`, yet
`tikhonovMapObj F R 2 0 0 < tikhonovMapObj F R 1 0 0`. -/
theorem counterexample_monotonicity_L_neg_R :
    let R := (NormalizingFlow.scaleShift (by norm_num : (2 : ℝ) ≠ 0)
      (0 : EuclideanSpace ℝ (Fin 1))).regularizer
    let F := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
    Function.Bijective F ∧ Continuous R ∧ IsCoercive R ∧
      IsMinOn (tikhonovMapObj F R 1 0) Set.univ 0 ∧
      IsMinOn (tikhonovMapObj F R 2 0) Set.univ 0 ∧
      tikhonovMapObj F R 2 0 0 < tikhonovMapObj F R 1 0 0 := by
  intro R F
  have hbij : Function.Bijective F := ⟨fun _ _ h ↦ h, fun x ↦ ⟨x, rfl⟩⟩
  have hneg := counterexample_scaleShift_neg_regularizer
  have hR_le : ∀ x : EuclideanSpace ℝ (Fin 1), R 0 ≤ R x := fun x ↦ by
    dsimp only [R]
    rw [NormalizingFlow.regularizer_scaleShift (by norm_num : (2 : ℝ) ≠ 0) 0 x,
      NormalizingFlow.regularizer_scaleShift (by norm_num : (2 : ℝ) ≠ 0) 0 0]
    simp only [smul_zero, add_zero, norm_zero, zero_pow two_ne_zero, mul_zero, zero_sub]
    have hnn : 0 ≤ (1 / 2 : ℝ) * ‖(2 : ℝ) • x‖ ^ 2 := by positivity
    linarith
  have hmin_of_pos : ∀ {lam : ℝ}, 0 < lam → IsMinOn (tikhonovMapObj F R lam 0) Set.univ 0 := by
    intro lam hlam z _
    change tikhonovMapObj F R lam 0 0 ≤ tikhonovMapObj F R lam 0 z
    rw [tikhonovMapObj_apply, tikhonovMapObj_apply, map_zero, sub_self, norm_zero,
      zero_pow two_ne_zero, mul_zero, zero_add]
    have hmisfit : 0 ≤ (1 / 2 : ℝ) * ‖(0 : EuclideanSpace ℝ (Fin 1)) - F z‖ ^ 2 := by positivity
    have hreg : lam * R 0 ≤ lam * R z := mul_le_mul_of_nonneg_left (hR_le z) hlam.le
    linarith
  have hlt : tikhonovMapObj F R 2 0 0 < tikhonovMapObj F R 1 0 0 := by
    rw [tikhonovMapObj_apply, tikhonovMapObj_apply, map_zero, sub_self, norm_zero,
      zero_pow two_ne_zero, mul_zero, zero_add, zero_add]
    linarith [hneg.2.2.2.1]
  exact ⟨hbij, hneg.1, hneg.2.1, hmin_of_pos one_pos, hmin_of_pos (by norm_num), hlt⟩

end Papers.arxiv_2409_16564
