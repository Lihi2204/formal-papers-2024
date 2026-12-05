module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaoru Yoneda, Tsuyoshi Yoneda, "A
   sufficient condition for local limit theorem", arXiv:2412.15648,
   https://arxiv.org/abs/2412.15648. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Papers.arxiv_2412_15648.Convolution

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import TauCeti.Probability.Density

/-!
# Analytic Fourier Estimates for the Local Limit Theorem

Formalizes the analytic estimates of Section 2 in Yoneda–Yoneda, *A sufficient condition for local
limit theorem* (`arXiv:2412.15648`): positivity of the variance `γ`, `C^2` Taylor expansion of the
characteristic function at the origin, strict decrease of `(1 - s)^(1 / s)` on `(0, 1)`, strict
unit-circle contraction `‖φ(t)‖ < 1` for `t ≠ 0`, pointwise convergence of `(φ(h_N * y))^N`, and
construction of an `L¹(ℝ)` dominating envelope `M` from the high-frequency polynomial decay bound.

## Main declarations

* `Papers.arxiv_2412_15648.second_moment_pos`: positivity of `γ = ∫ x^2 ρ(x) dx` for any
  nonnegative unit-mass integrable density `ρ`.
* `Papers.arxiv_2412_15648.contDiff_two_charFun`,
  `Papers.arxiv_2412_15648.charFun_isLittleO_two`, and
  `Papers.arxiv_2412_15648.exists_norm_sq_charFun_le_one_sub`: `C^2` regularity, second-order
  Taylor expansion at `0`, and quadratic upper bound `‖φ(t)‖^2 ≤ 1 - γ_- t^2` near `0`.
* `Papers.arxiv_2412_15648.strictAntiOn_one_sub_rpow_inv` and
  `Papers.arxiv_2412_15648.norm_charFun_rpow_le_exp`: monotonicity of `(1 - s)^(1 / s)` and the
  exponential bound `‖φ(t)‖^(1 / t^2) ≤ exp (-γ_- / 2) < 1`.
* `Papers.arxiv_2412_15648.norm_charFun_lt_one_of_ne_zero`: strict contraction `‖φ(t)‖ < 1`
  for every nonzero frequency `t ≠ 0`.
* `Papers.arxiv_2412_15648.tendsto_charFun_scaledIterConv`: pointwise convergence of
  `charFun (Φ_N) y` to `exp (-σ * γ * y^2 / 2)`.
* `Papers.arxiv_2412_15648.freqEnvelope`, `Papers.arxiv_2412_15648.strictMonoOn_freqEnvelope`,
  `Papers.arxiv_2412_15648.tendsto_freqEnvelope_atTop`, and
  `Papers.arxiv_2412_15648.exists_dominating_L1_bound`: high-frequency envelope analysis and
  construction of the uniform `L¹(ℝ)` majorant `M` for `N ≥ σ`.

## Source correspondence

* `main.tex` lines 300–369 (`\eqref{integrable condition}`, and `\eqref{frequency condition}`)
* `main.tex` lines 403–513 (`\eqref{1}`, `\eqref{2}`, and the
  dominating function `M`)

## Formalization Notes

* `main.tex`:471 omits `C` inside `log(t/C)`; the true critical point of the corrected envelope
  `((C / t^(1/σ_-)))^(1/t^2)` is `t_* = exp(1/2 + σ_- log C) = C^σ_- √e`, not `√e`.
* `main.tex`:488 writes `≤ exp (-γ_- / 2)` on `[0, y₀]`; at `y = 0` the bound is `≤ 1`.
* `main.tex`:497 writes `C y^{-(1_+)}`; the exact power is `C^σ y^{-σ/σ_-}`.
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter Asymptotics
open scoped Topology ENNReal

namespace Papers.arxiv_2412_15648

section MomentAndTaylor

/-- If `ρ ≥ 0` is integrable and `x ↦ x^2 * ρ x` is integrable, then `x ↦ x * ρ x` is also
integrable. -/
theorem integrable_mul_of_integrable_sq_mul {ρ : ℝ → ℝ} (hρ_int : Integrable ρ)
    (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ_var : Integrable fun x ↦ x ^ 2 * ρ x) :
    Integrable fun x ↦ x * ρ x := by
  refine (hρ_int.add hρ_var).mono' ?_ (.of_forall fun x ↦ ?_)
  · exact (measurable_id.aemeasurable.mul
      hρ_int.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hρ_nn x), Pi.add_apply]
    have hx : |x| ≤ 1 + x ^ 2 := by
      cases abs_cases x with
      | inl h => rw [h.1]; nlinarith
      | inr h => rw [h.1]; nlinarith
    nlinarith [hρ_nn x]

/-- Any nonnegative density of integral `1` and finite second moment has strictly positive second
moment `γ = ∫ x, x^2 * ρ x > 0`. -/
theorem second_moment_pos {ρ : ℝ → ℝ} (hρ_nn : ∀ x, 0 ≤ ρ x)
    (hρ_mass : ∫ x, ρ x = 1) (hρ_var : Integrable fun x ↦ x ^ 2 * ρ x) :
    0 < ∫ x, x ^ 2 * ρ x := by
  have hnn : 0 ≤ ∫ x, x ^ 2 * ρ x :=
    integral_nonneg fun x ↦ mul_nonneg (sq_nonneg x) (hρ_nn x)
  refine lt_of_le_of_ne hnn (fun hzero ↦ ?_)
  have hae : (fun x ↦ x ^ 2 * ρ x) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x ↦ mul_nonneg (sq_nonneg x) (hρ_nn x)) hρ_var).mp
      hzero.symm
  have hne : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
    rw [ae_iff, show {x : ℝ | ¬ x ≠ 0} = {(0 : ℝ)} by ext x; simp]
    exact measure_singleton (0 : ℝ)
  have hρ0 : ρ =ᵐ[volume] 0 := by
    filter_upwards [hae, hne] with x hx hx0
    have hmul : x ^ 2 * ρ x = 0 := hx
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hx0)
  have h0 : ∫ x, ρ x = 0 := by rw [integral_congr_ae hρ0]; simp
  linarith

/-- The measure `volume.withDensity (ENNReal.ofReal ∘ ρ)` is a probability measure whenever
`ρ ≥ 0` is integrable with `∫ ρ = 1`. -/
theorem isProbabilityMeasure_withDensity_ofReal {ρ : ℝ → ℝ} (hρ_int : Integrable ρ)
    (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ_mass : ∫ x, ρ x = 1) :
    IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)) :=
  ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hρ_int (.of_forall hρ_nn), hρ_mass, ENNReal.ofReal_one]⟩

private theorem memLp_two_withDensity_ofReal {ρ : ℝ → ℝ} (hρ_int : Integrable ρ)
    (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ_var : Integrable fun x ↦ x ^ 2 * ρ x) :
    MemLp (id : ℝ → ℝ) 2 (volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)) := by
  refine (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr ?_
  rw [TauCeti.Probability.integrable_withDensity_ofReal_iff
    hρ_int.aestronglyMeasurable.aemeasurable (.of_forall hρ_nn)]
  simpa [smul_eq_mul, mul_comm] using hρ_var

/-- For a nonnegative integrable density `ρ` of mass `1` and finite second moment, the
characteristic function is twice continuously differentiable on `ℝ` (`\hat\rho ∈ C^2(ℝ)`). -/
theorem contDiff_two_charFun {ρ : ℝ → ℝ} (hρ_int : Integrable ρ) (hρ_nn : ∀ x, 0 ≤ ρ x)
    (hρ_mass : ∫ x, ρ x = 1) (hρ_var : Integrable fun x ↦ x ^ 2 * ρ x) :
    ContDiff ℝ 2 (charFun (volume.withDensity fun x ↦ ENNReal.ofReal (ρ x))) := by
  have : IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)) :=
    isProbabilityMeasure_withDensity_ofReal hρ_int hρ_nn hρ_mass
  exact contDiff_charFun (memLp_two_withDensity_ofReal hρ_int hρ_nn hρ_var)

/-- Second-order Taylor expansion of `charFun μ` at `0` for a centered density `ρ` with finite
second moment `γ = ∫ x, x^2 * ρ x`. -/
theorem charFun_isLittleO_two {ρ : ℝ → ℝ} (hρ_int : Integrable ρ) (hρ_nn : ∀ x, 0 ≤ ρ x)
    (hρ_mass : ∫ x, ρ x = 1) (hρ_mean : ∫ x, x * ρ x = 0)
    (hρ_var : Integrable fun x ↦ x ^ 2 * ρ x) :
    (fun t : ℝ ↦ charFun (volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)) t -
        (1 - ((∫ x, x ^ 2 * ρ x : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2)) =o[𝓝 0]
      (fun t : ℝ ↦ t ^ 2) := by
  let μ := volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)
  have : IsProbabilityMeasure μ := isProbabilityMeasure_withDensity_ofReal hρ_int hρ_nn hρ_mass
  have hmem : MemLp (id : ℝ → ℝ) 2 μ := memLp_two_withDensity_ofReal hρ_int hρ_nn hρ_var
  have hcont : ContDiff ℝ 2 (charFun μ) :=
    contDiff_two_charFun hρ_int hρ_nn hρ_mass hρ_var
  have hm1 : ∫ x, x ^ 1 ∂μ = 0 := by
    simp only [pow_one]
    rw [TauCeti.Probability.integral_withDensity_ofReal
      hρ_int.aestronglyMeasurable.aemeasurable (.of_forall hρ_nn)]
    simpa [smul_eq_mul, mul_comm] using hρ_mean
  have hm2 : ∫ x, x ^ 2 ∂μ = ∫ x, x ^ 2 * ρ x := by
    rw [TauCeti.Probability.integral_withDensity_ofReal
      hρ_int.aestronglyMeasurable.aemeasurable (.of_forall hρ_nn)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp [smul_eq_mul, mul_comm]
  have htay : ∀ t : ℝ, taylorWithinEval (charFun μ) 2 univ 0 t =
      1 - ((∫ x, x ^ 2 * ρ x : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2 := by
    intro t
    rw [taylorWithinEval_charFun_zero hmem t, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one,
      Nat.factorial_one, pow_one, one_mul, Nat.factorial_two, Nat.cast_ofNat]
    have hc0 : ((∫ x : ℝ, (1 : ℝ) ∂μ : ℝ) : ℂ) = 1 := by simp
    have hc1 : ((∫ x : ℝ, x ∂μ : ℝ) : ℂ) = 0 := by norm_cast; simpa using hm1
    have hc2 : ((∫ x : ℝ, x ^ 2 ∂μ : ℝ) : ℂ) = ((∫ x, x ^ 2 * ρ x : ℝ) : ℂ) := by norm_cast
    rw [hc0, hc1, hc2]
    ring_nf
    simp [Complex.I_sq]
    ring
  have hlo := taylor_isLittleO_univ hcont (x₀ := (0 : ℝ)) (n := 2)
  simp_rw [sub_zero, htay] at hlo
  simpa [norm_pow] using hlo

/-- Near `t = 0`, for any `0 < γ_ < γ`, there exists `T₀ > 0` with `γ_ * T₀^2 < 1` such that
`‖charFun μ t‖^2 ≤ 1 - γ_ * t^2` for all `|t| < T₀`. -/
theorem exists_norm_sq_charFun_le_one_sub {ρ : ℝ → ℝ} (hρ_int : Integrable ρ)
    (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ_mass : ∫ x, ρ x = 1) (hρ_mean : ∫ x, x * ρ x = 0)
    (hρ_var : Integrable fun x ↦ x ^ 2 * ρ x) {γ_ : ℝ} (hγ_pos : 0 < γ_)
    (hγ_lt : γ_ < ∫ x, x ^ 2 * ρ x) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ γ_ * T₀ ^ 2 < 1 ∧
      ∀ t : ℝ, |t| < T₀ →
        ‖charFun (volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)) t‖ ^ 2 ≤ 1 - γ_ * t ^ 2 := by
  set γ := ∫ x, x ^ 2 * ρ x
  have hγ : 0 < γ := second_moment_pos hρ_nn hρ_mass hρ_var
  have hlo := charFun_isLittleO_two hρ_int hρ_nn hρ_mass hρ_mean hρ_var
  set δ := (γ - γ_) / 4
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨r, hr_pos, hr_bd⟩ := Metric.eventually_nhds_iff.mp (hlo.bound hδ)
  let a := (γ + γ_) / 4
  have ha_pos : 0 < a := by dsimp [a]; linarith
  let T₀ := min r (min (Real.sqrt (2 / γ)) (min (Real.sqrt (1 / (2 * γ_)))
    (Real.sqrt ((γ - γ_) / (2 * (a ^ 2 + 1))))))
  have hT₀ : 0 < T₀ := by
    refine lt_min hr_pos (lt_min (Real.sqrt_pos.mpr (by positivity))
      (lt_min (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by positivity))))
  refine ⟨T₀, hT₀, ?_, fun t ht ↦ ?_⟩
  · have hlt : T₀ ^ 2 ≤ 1 / (2 * γ_) := by
      have h1 : T₀ ≤ Real.sqrt (1 / (2 * γ_)) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      calc T₀ ^ 2 ≤ (Real.sqrt (1 / (2 * γ_))) ^ 2 := pow_le_pow_left₀ hT₀.le h1 2
        _ = 1 / (2 * γ_) := Real.sq_sqrt (by positivity)
    have hmul : γ_ * T₀ ^ 2 ≤ γ_ * (1 / (2 * γ_)) := mul_le_mul_of_nonneg_left hlt hγ_pos.le
    have hhalf : γ_ * (1 / (2 * γ_)) = 1 / 2 := by field_simp [hγ_pos.ne']
    linarith
  · have htr : dist t 0 < r := by
      rw [Real.dist_eq, sub_zero]
      exact ht.trans_le (min_le_left _ _)
    have hrem : ‖charFun (volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)) t -
        (1 - (γ : ℂ) * (t : ℂ) ^ 2 / 2)‖ ≤ δ * t ^ 2 := by
      have hb := hr_bd htr
      simpa [γ, Real.norm_eq_abs, sq_abs] using hb
    have ht_sq_le_1 : t ^ 2 < 2 / γ := by
      have h1 : |t| < Real.sqrt (2 / γ) :=
        ht.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      calc t ^ 2 = |t| ^ 2 := (sq_abs t).symm
        _ < (Real.sqrt (2 / γ)) ^ 2 := pow_lt_pow_left₀ h1 (abs_nonneg t) (by norm_num)
        _ = 2 / γ := Real.sq_sqrt (by positivity)
    have hquad_nn : 0 ≤ 1 - γ * t ^ 2 / 2 := by
      have := mul_lt_mul_of_pos_left ht_sq_le_1 hγ
      rw [mul_div_cancel₀ _ hγ.ne'] at this
      linarith
    have hnorm_main : ‖(1 - (γ : ℂ) * (t : ℂ) ^ 2 / 2)‖ = 1 - γ * t ^ 2 / 2 := by
      have heq : (1 - (γ : ℂ) * (t : ℂ) ^ 2 / 2) = ((1 - γ * t ^ 2 / 2 : ℝ) : ℂ) := by
        push_cast; ring
      rw [heq, Complex.norm_real, Real.norm_of_nonneg hquad_nn]
    have hnorm_le : ‖charFun (volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)) t‖ ≤
        1 - a * t ^ 2 := by
      calc ‖charFun (volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)) t‖
          ≤ ‖1 - (γ : ℂ) * (t : ℂ) ^ 2 / 2‖ +
              ‖charFun (volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)) t -
                (1 - (γ : ℂ) * (t : ℂ) ^ 2 / 2)‖ := norm_le_norm_add_norm_sub' _ _
        _ ≤ (1 - γ * t ^ 2 / 2) + δ * t ^ 2 := add_le_add (le_of_eq hnorm_main) hrem
        _ = 1 - a * t ^ 2 := by dsimp [a, δ]; ring
    have ha_sq : a ^ 2 * t ^ 2 ≤ (γ - γ_) / 2 := by
      have h1 : |t| < Real.sqrt ((γ - γ_) / (2 * (a ^ 2 + 1))) :=
        ht.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      have h2 : t ^ 2 ≤ (γ - γ_) / (2 * (a ^ 2 + 1)) := by
        calc t ^ 2 = |t| ^ 2 := (sq_abs t).symm
          _ ≤ (Real.sqrt ((γ - γ_) / (2 * (a ^ 2 + 1)))) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg t) h1.le 2
          _ = (γ - γ_) / (2 * (a ^ 2 + 1)) := Real.sq_sqrt (by positivity)
      calc a ^ 2 * t ^ 2 ≤ a ^ 2 * ((γ - γ_) / (2 * (a ^ 2 + 1))) :=
            mul_le_mul_of_nonneg_left h2 (sq_nonneg a)
        _ ≤ (a ^ 2 + 1) * ((γ - γ_) / (2 * (a ^ 2 + 1))) := by
            gcongr; linarith
        _ = (γ - γ_) / 2 := by field_simp
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    calc ‖charFun (volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)) t‖ ^ 2
        ≤ (1 - a * t ^ 2) ^ 2 := hsq
      _ = 1 - 2 * a * t ^ 2 + (a ^ 2 * t ^ 2) * t ^ 2 := by ring
      _ ≤ 1 - 2 * a * t ^ 2 + ((γ - γ_) / 2) * t ^ 2 := by
          gcongr
      _ = 1 - γ_ * t ^ 2 := by dsimp [a]; ring

end MomentAndTaylor

section RemarkTwo

/-- On `(0, 1)`, the derivative of `s ↦ s⁻¹ * Real.log (1 - s)` is
`-s⁻¹ * ((1 - s)⁻¹ + s⁻¹ * Real.log (1 - s)) < 0`. -/
theorem hasDerivAt_inv_mul_log_one_sub {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    HasDerivAt (fun x : ℝ ↦ x⁻¹ * Real.log (1 - x))
      (-s⁻¹ * ((1 - s)⁻¹ + s⁻¹ * Real.log (1 - s))) s := by
  have hinv : HasDerivAt (fun x : ℝ ↦ x⁻¹) (-(s ^ 2)⁻¹) s := hasDerivAt_inv hs0.ne'
  have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) ((1 - s)⁻¹ * (-1)) s := by
    have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) s := (hasDerivAt_id s).const_sub 1
    exact (Real.hasDerivAt_log (sub_pos.mpr hs1).ne').comp s hsub
  convert hinv.mul hlog using 1
  field_simp [hs0.ne', (sub_pos.mpr hs1).ne']
  ring

private theorem inv_one_sub_add_inv_log_pos {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    0 < (1 - s)⁻¹ + s⁻¹ * Real.log (1 - s) := by
  let g : ℝ → ℝ := fun x ↦ x + (1 - x) * Real.log (1 - x)
  have hg_cont : ContinuousOn g (Icc 0 s) := by
    refine continuousOn_id.add (ContinuousOn.mul (continuousOn_const.sub continuousOn_id) ?_)
    exact Real.continuousOn_log.comp (continuousOn_const.sub continuousOn_id)
      fun x hx ↦ (sub_pos.mpr (hx.2.trans_lt hs1)).ne'
  have hg_deriv : ∀ x ∈ interior (Icc 0 s),
      HasDerivWithinAt g (-Real.log (1 - x)) (interior (Icc 0 s)) x := by
    intro x hx
    rw [interior_Icc] at hx
    have hx1 : 0 < 1 - x := sub_pos.mpr (hx.2.trans hs1)
    have h1 : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := (hasDerivAt_id x).const_sub 1
    have h2 : HasDerivAt (fun y : ℝ ↦ Real.log (1 - y)) ((1 - x)⁻¹ * (-1)) x :=
      (Real.hasDerivAt_log hx1.ne').comp x h1
    have h3 : HasDerivAt g (1 + ((-1) * Real.log (1 - x) + (1 - x) * ((1 - x)⁻¹ * (-1)))) x :=
      (hasDerivAt_id x).add (h1.mul h2)
    have hval : 1 + ((-1) * Real.log (1 - x) + (1 - x) * ((1 - x)⁻¹ * (-1))) =
        -Real.log (1 - x) := by
      field_simp [hx1.ne']
      ring
    rw [hval] at h3
    exact h3.hasDerivWithinAt
  have hg_mono : StrictMonoOn g (Icc 0 s) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 s) hg_cont hg_deriv fun x hx ↦ ?_
    rw [interior_Icc] at hx
    have hx1_pos : 0 < 1 - x := sub_pos.mpr (hx.2.trans hs1)
    have hx1_lt : 1 - x < 1 := by linarith [hx.1]
    exact neg_pos.mpr (Real.log_neg hx1_pos hx1_lt)
  have hg0 : g 0 = 0 := by simp [g]
  have hgs : 0 < g s := by
    rw [← hg0]
    exact hg_mono ⟨le_rfl, hs0.le⟩ ⟨hs0.le, le_rfl⟩ hs0
  have h1s : 0 < 1 - s := sub_pos.mpr hs1
  have heq : (1 - s)⁻¹ + s⁻¹ * Real.log (1 - s) = g s / (s * (1 - s)) := by
    dsimp [g]
    field_simp [hs0.ne', h1s.ne']
  rw [heq]
  exact div_pos hgs (mul_pos hs0 h1s)

/-- The function `s ↦ (1 - s)^(1 / s)` is strictly decreasing on `(0, 1)`. -/
theorem strictAntiOn_one_sub_rpow_inv :
    StrictAntiOn (fun s : ℝ ↦ (1 - s) ^ s⁻¹) (Ioo 0 1) := by
  have hmono : StrictAntiOn (fun s : ℝ ↦ s⁻¹ * Real.log (1 - s)) (Ioo 0 1) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioo 0 1)
      (f' := fun s ↦ -s⁻¹ * ((1 - s)⁻¹ + s⁻¹ * Real.log (1 - s))) ?_ ?_ ?_
    · refine ContinuousOn.mul ?_ ?_
      · exact continuousOn_inv₀.mono fun x hx ↦ hx.1.ne'
      · exact Real.continuousOn_log.comp (continuousOn_const.sub continuousOn_id)
          fun x hx ↦ (sub_pos.mpr hx.2).ne'
    · intro x hx
      rw [interior_Ioo] at hx
      exact (hasDerivAt_inv_mul_log_one_sub hx.1 hx.2).hasDerivWithinAt
    · intro x hx
      rw [interior_Ioo] at hx
      have hpos := inv_one_sub_add_inv_log_pos hx.1 hx.2
      exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (inv_pos.mpr hx.1)) hpos
  intro a ha b hb hab
  have ha_pos : 0 < 1 - a := sub_pos.mpr ha.2
  have hb_pos : 0 < 1 - b := sub_pos.mpr hb.2
  dsimp only
  rw [Real.rpow_def_of_pos ha_pos, Real.rpow_def_of_pos hb_pos, Real.exp_lt_exp]
  simpa only [mul_comm (Real.log _)] using hmono ha hb hab

/-- For every `s ∈ (0, 1)`, `(1 - s)^(1 / s) < exp (-1)`. -/
theorem one_sub_rpow_inv_lt_exp_neg_one {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    (1 - s) ^ s⁻¹ < Real.exp (-1) := by
  have h1s : 0 < 1 - s := sub_pos.mpr hs1
  have hne : 1 - s ≠ 1 := by linarith
  have hlog : Real.log (1 - s) < -s := by
    have := Real.log_lt_sub_one_of_pos h1s hne
    linarith
  rw [Real.rpow_def_of_pos h1s, Real.exp_lt_exp]
  calc Real.log (1 - s) * s⁻¹ < (-s) * s⁻¹ := mul_lt_mul_of_pos_right hlog (inv_pos.mpr hs0)
    _ = -1 := by field_simp [hs0.ne']

private theorem rpow_inv_le_exp_of_norm_sq {z : ℂ} {t γ_ : ℝ} (hγ : 0 < γ_) (ht : t ≠ 0)
    (hprod : γ_ * t ^ 2 < 1) (hz : ‖z‖ ^ 2 ≤ 1 - γ_ * t ^ 2) :
    ‖z‖ ^ (t ^ 2)⁻¹ ≤ Real.exp (-γ_ / 2) ∧ Real.exp (-γ_ / 2) < 1 := by
  have ht2 : 0 < t ^ 2 := sq_pos_iff.mpr ht
  have hs0 : 0 < γ_ * t ^ 2 := mul_pos hγ ht2
  have h1s : 0 < 1 - γ_ * t ^ 2 := sub_pos.mpr hprod
  have hpow : ‖z‖ ^ (t ^ 2)⁻¹ = (‖z‖ ^ 2) ^ (2 * t ^ 2)⁻¹ := by
    rw [← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul (norm_nonneg z)]
    congr 1
    norm_num
    field_simp
  have hle : ‖z‖ ^ (t ^ 2)⁻¹ ≤ ((1 - γ_ * t ^ 2) ^ (γ_ * t ^ 2)⁻¹) ^ (γ_ / 2) := by
    rw [hpow]
    have h1 : (‖z‖ ^ 2) ^ (2 * t ^ 2)⁻¹ ≤ (1 - γ_ * t ^ 2) ^ (2 * t ^ 2)⁻¹ :=
      Real.rpow_le_rpow (sq_nonneg _) hz (by positivity)
    refine h1.trans_eq ?_
    rw [← Real.rpow_mul h1s.le]
    congr 1
    field_simp [hγ.ne', ht2.ne']
  have hlt1 : (1 - γ_ * t ^ 2) ^ (γ_ * t ^ 2)⁻¹ < Real.exp (-1) :=
    one_sub_rpow_inv_lt_exp_neg_one hs0 hprod
  have h2 : ((1 - γ_ * t ^ 2) ^ (γ_ * t ^ 2)⁻¹) ^ (γ_ / 2) ≤ (Real.exp (-1)) ^ (γ_ / 2) :=
    Real.rpow_le_rpow (Real.rpow_nonneg h1s.le _) hlt1.le (by positivity)
  have hexp : (Real.exp (-1)) ^ (γ_ / 2) = Real.exp (-γ_ / 2) := by
    rw [← Real.exp_mul]
    congr 1
    ring
  refine ⟨hle.trans (h2.trans_eq hexp), ?_⟩
  rw [Real.exp_lt_one_iff]
  linarith

/-- Near `t = 0`, for any `0 < γ_ < γ`, there exists `T₀ > 0` such that
`‖charFun μ t‖^(1 / t^2) ≤ exp (-γ_ / 2) < 1` for all `0 < |t| < T₀` (covering `\eqref{max-value}`
in `main.tex`). -/
theorem norm_charFun_rpow_le_exp {ρ : ℝ → ℝ} (hρ_int : Integrable ρ) (hρ_nn : ∀ x, 0 ≤ ρ x)
    (hρ_mass : ∫ x, ρ x = 1) (hρ_mean : ∫ x, x * ρ x = 0)
    (hρ_var : Integrable fun x ↦ x ^ 2 * ρ x) {γ_ : ℝ} (hγ_pos : 0 < γ_)
    (hγ_lt : γ_ < ∫ x, x ^ 2 * ρ x) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ t : ℝ, t ≠ 0 → |t| < T₀ →
      ‖charFun (volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)) t‖ ^ (t ^ 2)⁻¹ ≤
        Real.exp (-γ_ / 2) ∧ Real.exp (-γ_ / 2) < 1 := by
  obtain ⟨T₀, hT₀, _hγT₀, hsmall⟩ :=
    exists_norm_sq_charFun_le_one_sub hρ_int hρ_nn hρ_mass hρ_mean hρ_var hγ_pos hγ_lt
  refine ⟨T₀, hT₀, fun t ht hlt ↦ ?_⟩
  have hprod : γ_ * t ^ 2 < 1 := by
    have : t ^ 2 < T₀ ^ 2 := by
      calc t ^ 2 = |t| ^ 2 := (sq_abs t).symm
        _ < T₀ ^ 2 := pow_lt_pow_left₀ hlt (abs_nonneg t) (by norm_num)
    nlinarith [mul_lt_mul_of_pos_left this hγ_pos]
  exact rpow_inv_le_exp_of_norm_sq hγ_pos ht hprod (hsmall t hlt)

end RemarkTwo

section ContractionAndPointwise

/-- For any nonnegative integrable density `ρ` of mass `1`, its characteristic function satisfies
`‖charFun μ t‖ < 1` at every nonzero frequency `t ≠ 0`. -/
theorem norm_charFun_lt_one_of_ne_zero {ρ : ℝ → ℝ} (hρ_int : Integrable ρ)
    (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ_mass : ∫ x, ρ x = 1) {t : ℝ} (ht : t ≠ 0) :
    ‖charFun (volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)) t‖ < 1 := by
  let μ := volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)
  have : IsProbabilityMeasure μ := isProbabilityMeasure_withDensity_ofReal hρ_int hρ_nn hρ_mass
  refine lt_of_le_of_ne (norm_charFun_le_one t) (fun heq ↦ ?_)
  set z := charFun μ t
  have hz_norm : ‖z‖ = 1 := heq
  have hz_mul : star z * z = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz_norm]
    simp
  have hz_int : ∫ x : ℝ, (1 - (star z * Complex.exp (t * x * Complex.I)).re) * ρ x = 0 := by
    have h1 : ∫ x : ℝ, (star z * Complex.exp (t * x * Complex.I)).re * ρ x = 1 := by
      have hlin : ∫ x : ℝ, star z * (Complex.exp (t * x * Complex.I) * (ρ x : ℂ)) = 1 := by
        rw [integral_const_mul, ← charFun_withDensity_ofReal hρ_int hρ_nn t]
        exact hz_mul
      have hre := congrArg Complex.re hlin
      simp only [Complex.one_re] at hre
      have hint_c :
          Integrable fun x : ℝ ↦ star z * (Complex.exp (t * x * Complex.I) * (ρ x : ℂ)) := by
        refine Integrable.const_mul ?_ (star z)
        refine hρ_int.ofReal.mono' ?_ (.of_forall fun x ↦ ?_)
        · exact (Continuous.aestronglyMeasurable (by fun_prop)).mul
            (Complex.continuous_ofReal.comp_aestronglyMeasurable hρ_int.aestronglyMeasurable)
        · simp [Complex.norm_exp, abs_of_nonneg (hρ_nn x)]
      have hre_int : (∫ x : ℝ, star z * (Complex.exp (t * x * Complex.I) * (ρ x : ℂ))).re =
          ∫ x : ℝ, (star z * (Complex.exp (t * x * Complex.I) * (ρ x : ℂ))).re :=
        (Complex.reCLM.integral_comp_comm hint_c).symm
      rw [hre_int] at hre
      rw [← hre]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      rw [← mul_assoc]
      simp [Complex.mul_re]
    have hint_diff : Integrable fun x : ℝ ↦
        (star z * Complex.exp (t * x * Complex.I)).re * ρ x := by
      refine hρ_int.mono' ?_ (.of_forall fun x ↦ ?_)
      · exact (Continuous.aestronglyMeasurable (by fun_prop)).mul hρ_int.aestronglyMeasurable
      · rw [norm_mul]
        have hle : ‖(star z * Complex.exp (t * x * Complex.I)).re‖ ≤ 1 := by
          calc ‖(star z * Complex.exp (t * x * Complex.I)).re‖
              ≤ ‖star z * Complex.exp (t * x * Complex.I)‖ := Complex.abs_re_le_norm _
            _ = ‖star z‖ * ‖Complex.exp (t * x * Complex.I)‖ := norm_mul _ _
            _ = 1 := by
                have hexp : ‖Complex.exp (t * x * Complex.I)‖ = 1 := by
                  rw [Complex.norm_exp]; simp
                rw [norm_star, hz_norm, hexp, mul_one]
        simpa [Real.norm_eq_abs, abs_of_nonneg (hρ_nn x)] using
          mul_le_mul_of_nonneg_right hle (hρ_nn x)
    have hsub : (fun x : ℝ ↦ (1 - (star z * Complex.exp (t * x * Complex.I)).re) * ρ x) =
        fun x ↦ ρ x - (star z * Complex.exp (t * x * Complex.I)).re * ρ x := by
      ext x; ring
    rw [hsub, integral_sub hρ_int hint_diff, hρ_mass, h1, sub_self]
  have hnn : ∀ x : ℝ, 0 ≤ (1 - (star z * Complex.exp (t * x * Complex.I)).re) * ρ x := by
    intro x
    refine mul_nonneg (sub_nonneg.mpr ?_) (hρ_nn x)
    calc (star z * Complex.exp (t * x * Complex.I)).re
        ≤ ‖star z * Complex.exp (t * x * Complex.I)‖ := Complex.re_le_norm _
      _ = 1 := by
          have hexp : ‖Complex.exp (t * x * Complex.I)‖ = 1 := by
            rw [Complex.norm_exp]; simp
          rw [norm_mul, norm_star, hz_norm, hexp, mul_one]
  have hint_prod : Integrable fun x : ℝ ↦
      (1 - (star z * Complex.exp (t * x * Complex.I)).re) * ρ x := by
    refine (hρ_int.const_mul 2).mono' ?_ (.of_forall fun x ↦ ?_)
    · exact ((Continuous.aestronglyMeasurable (by fun_prop)).mul hρ_int.aestronglyMeasurable)
    · rw [Real.norm_of_nonneg (hnn x)]
      have hbd : 1 - (star z * Complex.exp (t * x * Complex.I)).re ≤ 2 := by
        have : -1 ≤ (star z * Complex.exp (t * x * Complex.I)).re := by
          have hle := Complex.abs_re_le_norm (star z * Complex.exp (t * x * Complex.I))
          have h1 : ‖star z * Complex.exp (t * x * Complex.I)‖ = 1 := by
            have hexp : ‖Complex.exp (t * x * Complex.I)‖ = 1 := by
              rw [Complex.norm_exp]; simp
            rw [norm_mul, norm_star, hz_norm, hexp, mul_one]
          linarith [neg_abs_le (star z * Complex.exp (t * x * Complex.I)).re]
        linarith
      exact mul_le_mul_of_nonneg_right hbd (hρ_nn x)
  have hae := (integral_eq_zero_iff_of_nonneg hnn hint_prod).mp hz_int
  have hcount : ({x : ℝ | (star z * Complex.exp (t * x * Complex.I)).re = 1}).Countable := by
    have hsub : {x : ℝ | (star z * Complex.exp (t * x * Complex.I)).re = 1} ⊆
        {x : ℝ | Complex.exp (t * x * Complex.I) = z} := by
      intro x hx
      have hnorm : ‖star z * Complex.exp (t * x * Complex.I)‖ = 1 := by
        have hexp : ‖Complex.exp (t * x * Complex.I)‖ = 1 := by
          rw [Complex.norm_exp]; simp
        rw [norm_mul, norm_star, hz_norm, hexp, mul_one]
      have him : (star z * Complex.exp (t * x * Complex.I)).im = 0 := by
        have hsq := Complex.normSq_eq_norm_sq (star z * Complex.exp (t * x * Complex.I))
        rw [Complex.normSq_apply, hx, hnorm] at hsq
        nlinarith
      have h1 : star z * Complex.exp (t * x * Complex.I) = 1 := Complex.ext hx him
      calc Complex.exp (t * x * Complex.I) = z * (star z * Complex.exp (t * x * Complex.I)) := by
            rw [← mul_assoc, mul_comm z (star z), hz_mul, one_mul]
        _ = z * 1 := by rw [h1]
        _ = z := mul_one z
    refine Set.Countable.mono hsub ?_
    by_cases hne : ∃ x₀ : ℝ, Complex.exp (t * x₀ * Complex.I) = z
    · obtain ⟨x₀, hx₀⟩ := hne
      have hset : {x : ℝ | Complex.exp (t * x * Complex.I) = z} ⊆
          Set.range fun k : ℤ ↦ x₀ + (k : ℝ) * (2 * Real.pi / t) := by
        intro x hx
        simp only [Set.mem_ofPred_eq] at hx
        rw [← hx₀, Complex.exp_eq_exp_iff_exists_int] at hx
        obtain ⟨k, hk⟩ := hx
        refine ⟨k, ?_⟩
        have hre := congrArg Complex.im hk
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_im,
          Complex.I_re, mul_zero, add_zero, zero_mul, mul_one, Complex.add_im,
          Complex.intCast_im, zero_add] at hre
        have hpi : (t : ℝ) * x = t * x₀ + (k : ℝ) * (2 * Real.pi) := by
          simpa [mul_assoc] using hre
        have hx' : x = x₀ + (k : ℝ) * (2 * Real.pi / t) := by
          field_simp [ht]
          linarith
        exact hx'.symm
      exact (Set.countable_range _).mono hset
    · push Not at hne
      rw [show {x : ℝ | Complex.exp (t * x * Complex.I) = z} = ∅ by ext x; simp [hne x]]
      exact Set.countable_empty
  have hnot : ∀ᵐ x : ℝ ∂volume, (star z * Complex.exp (t * x * Complex.I)).re ≠ 1 := by
    rw [ae_iff, show {x : ℝ | ¬ (star z * Complex.exp (t * x * Complex.I)).re ≠ 1} =
        {x : ℝ | (star z * Complex.exp (t * x * Complex.I)).re = 1} by ext x; simp]
    exact hcount.measure_zero volume
  have hρ0 : ρ =ᵐ[volume] 0 := by
    filter_upwards [hae, hnot] with x hx hx1
    have hmul : (1 - (star z * Complex.exp (t * x * Complex.I)).re) * ρ x = 0 := hx
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hx1.symm)
  have h0 : ∫ x, ρ x = 0 := by rw [integral_congr_ae hρ0]; simp
  linarith

/-- On any compact interval `[a, b]` with `0 < a ≤ b`, `‖charFun μ t‖^(1/t^2)` is uniformly
bounded away from `1`. -/
theorem exists_eta_lt_one_on_Icc {ρ : ℝ → ℝ} (hρ_int : Integrable ρ) (hρ_nn : ∀ x, 0 ≤ ρ x)
    (hρ_mass : ∫ x, ρ x = 1) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ η : ℝ, 0 ≤ η ∧ η < 1 ∧ ∀ t ∈ Icc a b,
      ‖charFun (volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)) t‖ ^ (t ^ 2)⁻¹ ≤ η := by
  let μ := volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)
  have : IsProbabilityMeasure μ := isProbabilityMeasure_withDensity_ofReal hρ_int hρ_nn hρ_mass
  have hne : (Icc a b).Nonempty := ⟨a, left_mem_Icc.mpr hab⟩
  have hcont : ContinuousOn (fun t : ℝ ↦ ‖charFun μ t‖) (Icc a b) :=
    continuous_charFun.norm.continuousOn
  obtain ⟨t₀, ht₀_mem, ht₀_max⟩ := isCompact_Icc.exists_isMaxOn hne hcont
  have hm_lt : ‖charFun μ t₀‖ < 1 :=
    norm_charFun_lt_one_of_ne_zero hρ_int hρ_nn hρ_mass (ha.trans_le ht₀_mem.1).ne'
  have hb2 : 0 < (b ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos (ha.trans_le hab))
  refine ⟨‖charFun μ t₀‖ ^ (b ^ 2)⁻¹, Real.rpow_nonneg (norm_nonneg _) _, ?_, fun t ht ↦ ?_⟩
  · exact Real.rpow_lt_one (norm_nonneg _) hm_lt hb2
  · have ht2 : (b ^ 2)⁻¹ ≤ (t ^ 2)⁻¹ :=
      inv_anti₀ (sq_pos_of_pos (ha.trans_le ht.1)) (pow_le_pow_left₀ (ha.trans_le ht.1).le ht.2 2)
    have h1 : ‖charFun μ t‖ ^ (t ^ 2)⁻¹ ≤ ‖charFun μ t₀‖ ^ (t ^ 2)⁻¹ :=
      Real.rpow_le_rpow (norm_nonneg _) (ht₀_max ht) (by positivity)
    have h2 : ‖charFun μ t₀‖ ^ (t ^ 2)⁻¹ ≤ ‖charFun μ t₀‖ ^ (b ^ 2)⁻¹ :=
      Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) hm_lt.le hb2.le ht2
    exact h1.trans h2

/-- Pointwise convergence of the characteristic function of `Φ_N`: for every `y : ℝ`,
`charFun (Φ_N) y → exp (-σ * γ * y^2 / 2)` as `N → ∞`. -/
theorem tendsto_charFun_scaledIterConv {ρ : ℝ → ℝ} (hρ_int : Integrable ρ)
    (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ_mass : ∫ x, ρ x = 1) (hρ_mean : ∫ x, x * ρ x = 0)
    (hρ_var : Integrable fun x ↦ x ^ 2 * ρ x) {σ : ℕ} (hσ : 1 ≤ σ) (y : ℝ) :
    Tendsto (fun N : ℕ ↦
        charFun (volume.withDensity fun x ↦ ENNReal.ofReal (scaledIterConv ρ σ N x)) y)
      atTop
      (𝓝 (Complex.exp (-((σ : ℂ) * ((∫ x, x ^ 2 * ρ x : ℝ) : ℂ) * (y : ℂ) ^ 2 / 2)))) := by
  by_cases hy : y = 0
  · subst hy
    simp only [Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, zero_div, neg_zero, Complex.exp_zero]
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [charFun_scaledIterConv hρ_int hρ_nn hσ hN 0, mul_zero, charFun_zero]
    have := isProbabilityMeasure_withDensity_ofReal hρ_int hρ_nn hρ_mass
    simp
  · set γ := ∫ x, x ^ 2 * ρ x
    have hlo := charFun_isLittleO_two hρ_int hρ_nn hρ_mass hρ_mean hρ_var
    have hstep_tend : Tendsto (fun N : ℕ ↦ stepScale σ N * y) atTop (𝓝 0) := by
      have h0 : Tendsto (fun N : ℕ ↦ Real.sqrt ((σ : ℝ) / (N : ℝ))) atTop (𝓝 (Real.sqrt 0)) :=
        Real.continuous_sqrt.continuousAt.tendsto.comp
          (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      simpa [stepScale_def, Real.sqrt_zero] using h0.mul_const y
    have hcomp := hlo.comp_tendsto hstep_tend
    have heq_main : (fun N : ℕ ↦ 1 - (γ : ℂ) * ((stepScale σ N * y : ℝ) : ℂ) ^ 2 / 2) =ᶠ[atTop]
        fun N : ℕ ↦ 1 + (-((σ : ℂ) * (γ : ℂ) * (y : ℂ) ^ 2 / 2)) / (N : ℂ) := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hsq : (stepScale σ N * y) ^ 2 = (σ : ℝ) * y ^ 2 / (N : ℝ) := by
        rw [mul_pow, stepScale_sq]; ring
      have hsqc : ((stepScale σ N * y : ℝ) : ℂ) ^ 2 = (σ : ℂ) * (y : ℂ) ^ 2 / (N : ℂ) := by
        exact_mod_cast hsq
      rw [hsqc]
      ring
    have hbigO : (fun N : ℕ ↦ ((stepScale σ N * y) ^ 2 : ℝ)) =O[atTop]
        fun N : ℕ ↦ (1 : ℂ) / (N : ℂ) := by
      refine Asymptotics.isBigO_iff.mpr ⟨(σ : ℝ) * y ^ 2 + 1, ?_⟩
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
      have hsq : (stepScale σ N * y) ^ 2 = (σ : ℝ) * y ^ 2 / (N : ℝ) := by
        rw [mul_pow, stepScale_sq]; ring
      rw [Real.norm_of_nonneg (sq_nonneg _), hsq, one_div, norm_inv, Complex.norm_natCast,
        div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hN_pos.le)
      linarith
    have hlo_N : (fun N : ℕ ↦
        charFun (volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)) (stepScale σ N * y) -
          (1 + (-((σ : ℂ) * (γ : ℂ) * (y : ℂ) ^ 2 / 2)) / (N : ℂ))) =o[atTop]
        fun N : ℕ ↦ (1 : ℂ) / (N : ℂ) := by
      refine (hcomp.trans_isBigO hbigO).congr' ?_ (.of_forall fun _ ↦ rfl)
      filter_upwards [heq_main] with N hN
      dsimp only [Function.comp_apply, γ] at *
      rw [← hN]
    have hpow := Complex.tendsto_pow_exp_of_isLittleO_sub_add_div
      (-((σ : ℂ) * (γ : ℂ) * (y : ℂ) ^ 2 / 2)) hlo_N
    refine hpow.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact (charFun_scaledIterConv hρ_int hρ_nn hσ hN y).symm

end ContractionAndPointwise

section DominatingEnvelope

/-- The high-frequency power-envelope `ζ̃(t) = exp ((log C - σ_-⁻¹ log t) / t^2)`. -/
noncomputable def freqEnvelope (C σ_ t : ℝ) : ℝ :=
  Real.exp ((Real.log C - σ_⁻¹ * Real.log t) / t ^ 2)

theorem freqEnvelope_def (C σ_ t : ℝ) :
    freqEnvelope C σ_ t = Real.exp ((Real.log C - σ_⁻¹ * Real.log t) / t ^ 2) := by
  rw [freqEnvelope]

theorem freqEnvelope_pos (C σ_ t : ℝ) : 0 < freqEnvelope C σ_ t := by
  rw [freqEnvelope_def]
  exact Real.exp_pos _

/-- If `C > 0`, `σ_- > 0`, and `t > C^σ_-`, then `freqEnvelope C σ_ t < 1`. -/
theorem freqEnvelope_lt_one {C σ_ t : ℝ} (hC : 0 < C) (hσ_ : 0 < σ_) (ht : C ^ σ_ < t) :
    freqEnvelope C σ_ t < 1 := by
  rw [freqEnvelope_def, Real.exp_lt_one_iff]
  have hCpow : 0 < C ^ σ_ := Real.rpow_pos_of_pos hC σ_
  have ht0 : 0 < t := hCpow.trans ht
  have hlog : Real.log C < σ_⁻¹ * Real.log t := by
    have hlt := Real.log_lt_log hCpow ht
    rw [Real.log_rpow hC] at hlt
    exact (lt_inv_mul_iff₀ hσ_).mpr hlt
  exact div_neg_of_neg_of_pos (sub_neg.mpr hlog) (sq_pos_of_pos ht0)

/-- The high-frequency envelope `freqEnvelope C σ_` is strictly increasing on
`[exp (1/2 + σ_- log C), ∞)`. -/
theorem strictMonoOn_freqEnvelope {C σ_ : ℝ} (hσ_ : 0 < σ_) :
    StrictMonoOn (freqEnvelope C σ_) (Ici (Real.exp (1 / 2 + σ_ * Real.log C))) := by
  let tStar := Real.exp (1 / 2 + σ_ * Real.log C)
  have htStar : 0 < tStar := Real.exp_pos _
  let ψ : ℝ → ℝ := fun t ↦ (Real.log C - σ_⁻¹ * Real.log t) / t ^ 2
  let ψ' : ℝ → ℝ :=
    fun t ↦ (-(σ_⁻¹ * t⁻¹) * t ^ 2 - (Real.log C - σ_⁻¹ * Real.log t) * (2 * t)) / (t ^ 2) ^ 2
  have hψ_mono : StrictMonoOn ψ (Ici tStar) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici tStar) (f' := ψ') ?_ ?_ ?_
    · refine ContinuousOn.div ?_ (continuousOn_pow 2) fun x hx ↦ ?_
      · refine continuousOn_const.sub (continuousOn_const.mul ?_)
        exact Real.continuousOn_log.mono fun y hy ↦ (htStar.trans_le hy).ne'
      · exact (sq_pos_of_pos (htStar.trans_le hx)).ne'
    · intro x hx
      rw [interior_Ici] at hx
      have hx0 : 0 < x := htStar.trans hx
      have hnum : HasDerivAt (fun t ↦ Real.log C - σ_⁻¹ * Real.log t) (-(σ_⁻¹ * x⁻¹)) x := by
        simpa only [Pi.sub_def, zero_sub] using (hasDerivAt_const x (Real.log C)).sub
          ((Real.hasDerivAt_log hx0.ne').const_mul σ_⁻¹)
      have hden : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      have hdiv := hnum.div hden (sq_pos_of_pos hx0).ne'
      exact hdiv.hasDerivWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx0 : 0 < x := htStar.trans hx
      have hlog : 1 / 2 + σ_ * Real.log C < Real.log x := by
        simpa [tStar, Real.log_exp] using Real.log_lt_log htStar hx
      have hnum_pos : 0 < -(σ_⁻¹ * x⁻¹) * x ^ 2 -
          (Real.log C - σ_⁻¹ * Real.log x) * (2 * x) := by
        have hcalc : -(σ_⁻¹ * x⁻¹) * x ^ 2 - (Real.log C - σ_⁻¹ * Real.log x) * (2 * x) =
            x * σ_⁻¹ * (2 * Real.log x - 1 - 2 * σ_ * Real.log C) := by
          field_simp [hx0.ne', hσ_.ne']
          ring
        rw [hcalc]
        refine mul_pos (mul_pos hx0 (inv_pos.mpr hσ_)) ?_
        linarith
      exact div_pos hnum_pos (pow_pos (sq_pos_of_pos hx0) 2)
  intro a ha b hb hab
  rw [freqEnvelope_def, freqEnvelope_def, Real.exp_lt_exp]
  exact hψ_mono ha hb hab

/-- As `t → ∞`, `freqEnvelope C σ_ t → 1`. -/
theorem tendsto_freqEnvelope_atTop (C σ_ : ℝ) :
    Tendsto (freqEnvelope C σ_) atTop (𝓝 1) := by
  have h1 : Tendsto (fun t : ℝ ↦ Real.log C / t ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num)).comp tendsto_id)
  have h2 : Tendsto (fun t : ℝ ↦ Real.log t / t ^ 2) atTop (𝓝 0) := by
    have hlo := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 2 by norm_num)).tendsto_div_nhds_zero
    refine hlo.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    rw [Real.rpow_two]
  have h3 : Tendsto (fun t : ℝ ↦ (Real.log C - σ_⁻¹ * Real.log t) / t ^ 2) atTop (𝓝 0) := by
    have heq : (fun t : ℝ ↦ (Real.log C - σ_⁻¹ * Real.log t) / t ^ 2) =
        fun t ↦ Real.log C / t ^ 2 - σ_⁻¹ * (Real.log t / t ^ 2) := by
      ext t; ring
    rw [heq]
    simpa using h1.sub (h2.const_mul σ_⁻¹)
  simpa [Real.exp_zero] using
    ((Real.continuous_exp.tendsto 0).comp h3).congr fun t ↦ (freqEnvelope_def C σ_ t).symm

/-- Construction of an explicit `L¹(ℝ)` majorant `M` dominating `‖charFun (Φ_N) y‖` uniformly for
all `N ≥ σ` and `y ∈ ℝ` (covering `\eqref{2}` in `main.tex`). -/
theorem exists_dominating_L1_bound {σ : ℕ} (hσ : 1 ≤ σ) {ρ : ℝ → ℝ} (hρ_int : Integrable ρ)
    (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ_mass : ∫ x, ρ x = 1) (hρ_mean : ∫ x, x * ρ x = 0)
    (hρ_var : Integrable fun x ↦ x ^ 2 * ρ x) {σ_ : ℝ} (hσ_pos : 0 < σ_)
    (hσ_lt : σ_ < σ) {T C : ℝ} (hT : 0 < T)
    (hfreq : ∀ t, T < t →
      ‖charFun (volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)) (-t)‖ ≤ C / t ^ (1 / σ_)) :
    ∃ M : ℝ → ℝ, Integrable M ∧
      ∀ N : ℕ, σ ≤ N → ∀ y : ℝ,
        ‖charFun (volume.withDensity fun x ↦ ENNReal.ofReal (scaledIterConv ρ σ N x)) y‖ ≤ M y := by
  let μ := volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)
  have : IsProbabilityMeasure μ := isProbabilityMeasure_withDensity_ofReal hρ_int hρ_nn hρ_mass
  set γ := ∫ x, x ^ 2 * ρ x
  have hγ : 0 < γ := second_moment_pos hρ_nn hρ_mass hρ_var
  set γ_ := γ / 2
  have hγ_pos : 0 < γ_ := half_pos hγ
  have hγ_lt : γ_ < γ := half_lt_self hγ
  obtain ⟨T₀, hT₀_pos, hγT₀, hsmall⟩ :=
    exists_norm_sq_charFun_le_one_sub hρ_int hρ_nn hρ_mass hρ_mean hρ_var hγ_pos hγ_lt
  set C' := max C 1
  have hC' : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hfreq' : ∀ t : ℝ, T < t → ‖charFun μ t‖ ≤ C' / t ^ (1 / σ_) := by
    intro t ht
    have hneg : ‖charFun μ t‖ = ‖charFun μ (-t)‖ := by
      rw [charFun_neg, Complex.norm_conj]
    rw [hneg]
    exact (hfreq t ht).trans (div_le_div_of_nonneg_right (le_max_left C 1)
      (Real.rpow_nonneg (hT.trans ht).le _))
  let tStar := Real.exp (1 / 2 + σ_ * Real.log C')
  set T₂ := max T (max (C' ^ σ_ + 1) (max tStar T₀))
  have hT₂_pos : 0 < T₂ := hT.trans_le (le_max_left _ _)
  have hT₀_le_T₂ : T₀ ≤ T₂ :=
    (le_max_right tStar T₀).trans ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨η₁, hη₁_nn, hη₁_lt, hIcc_bd⟩ :=
    exists_eta_lt_one_on_Icc hρ_int hρ_nn hρ_mass hT₀_pos hT₀_le_T₂
  set η := max (Real.exp (-γ_ / 2)) η₁
  have hη_pos : 0 < η := lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)
  have hη_lt : η < 1 := max_lt (Real.exp_lt_one_iff.mpr (by linarith)) hη₁_lt
  have hsmall_bd : ∀ t : ℝ, 0 < t → t ≤ T₂ → ‖charFun μ t‖ ^ (t ^ 2)⁻¹ ≤ η := by
    intro t ht0 htT₂
    by_cases ht_small : t < T₀
    · have hprod : γ_ * t ^ 2 < 1 := by
        have : t ^ 2 < T₀ ^ 2 := pow_lt_pow_left₀ ht_small ht0.le (by norm_num)
        nlinarith [mul_lt_mul_of_pos_left this hγ_pos]
      have habs : |t| < T₀ := by rwa [abs_of_pos ht0]
      exact (rpow_inv_le_exp_of_norm_sq hγ_pos ht0.ne' hprod (hsmall t habs)).1.trans
        (le_max_left _ _)
    · push Not at ht_small
      exact (hIcc_bd t ⟨ht_small, htT₂⟩).trans (le_max_right _ _)
  have hev := (tendsto_freqEnvelope_atTop C' σ_).eventually (lt_mem_nhds hη_lt)
  rw [eventually_atTop] at hev
  obtain ⟨y₁, hy₁⟩ := hev
  set y₀ := max T₂ y₁
  have hy₀_pos : 0 < y₀ := hT₂_pos.trans_le (le_max_left _ _)
  have hy₀_T₂ : T₂ ≤ y₀ := le_max_left _ _
  have hη_le_y₀ : η ≤ freqEnvelope C' σ_ y₀ := (hy₁ y₀ (le_max_right _ _)).le
  have htStar_le_T₂ : tStar ≤ T₂ :=
    (le_max_left tStar T₀).trans ((le_max_right _ _).trans (le_max_right _ _))
  have ht_env : ∀ t : ℝ, T₂ < t → ‖charFun μ t‖ ^ (t ^ 2)⁻¹ ≤ freqEnvelope C' σ_ t := by
    intro t htT₂
    have htT : T < t := (le_max_left _ _).trans_lt htT₂
    have ht0 : 0 < t := hT.trans htT
    have hbd := hfreq' t htT
    have hpow : (C' / t ^ (1 / σ_)) ^ (t ^ 2)⁻¹ = freqEnvelope C' σ_ t := by
      rw [freqEnvelope_def, Real.rpow_def_of_pos (div_pos hC' (Real.rpow_pos_of_pos ht0 _)),
        Real.log_div hC'.ne' (Real.rpow_pos_of_pos ht0 _).ne', Real.log_rpow ht0, one_div]
      congr 1
    rw [← hpow]
    exact Real.rpow_le_rpow (norm_nonneg _) hbd (by positivity)
  let M : ℝ → ℝ := fun y ↦ if |y| ≤ y₀ then 1 else C' ^ (σ : ℝ) * |y| ^ (-((σ : ℝ) / σ_))
  refine ⟨M, ?_, ?_⟩
  · have h_ioi : IntegrableOn (fun y : ℝ ↦ C' ^ (σ : ℝ) * y ^ (-((σ : ℝ) / σ_))) (Ioi y₀) := by
      refine (integrableOn_Ioi_rpow_of_lt ?_ hy₀_pos).const_mul _
      rw [neg_lt_neg_iff]
      exact (one_lt_div hσ_pos).mpr hσ_lt
    have h_abs : Integrable (fun y : ℝ ↦
        (Ioi y₀).indicator (fun t ↦ C' ^ (σ : ℝ) * t ^ (-((σ : ℝ) / σ_))) |y|) := by
      have hpos_int : Integrable (fun y : ℝ ↦
          (Ioi y₀).indicator (fun t ↦ C' ^ (σ : ℝ) * t ^ (-((σ : ℝ) / σ_))) y) :=
        (integrable_indicator_iff measurableSet_Ioi).mpr h_ioi
      have hneg_int : Integrable (fun y : ℝ ↦
          (Ioi y₀).indicator (fun t ↦ C' ^ (σ : ℝ) * t ^ (-((σ : ℝ) / σ_))) (-y)) :=
        hpos_int.comp_neg
      refine (hpos_int.add hneg_int).mono' ?_ (.of_forall fun y ↦ ?_)
      · refine Measurable.aestronglyMeasurable ?_
        exact ((measurable_const.mul (measurable_id.pow_const _)).indicator
          measurableSet_Ioi).comp continuous_abs.measurable
      · have hnn_ind : ∀ z : ℝ,
            0 ≤ (Ioi y₀).indicator (fun t ↦ C' ^ (σ : ℝ) * t ^ (-((σ : ℝ) / σ_))) z := by
          intro z
          by_cases hz : z ∈ Ioi y₀
          · rw [indicator_of_mem hz]
            exact mul_nonneg (Real.rpow_nonneg hC'.le _) (Real.rpow_nonneg (hy₀_pos.trans hz).le _)
          · rw [indicator_of_notMem hz]
        rw [Real.norm_of_nonneg (hnn_ind |y|), Pi.add_apply]
        rcases le_total 0 y with hy | hy
        · rw [abs_of_nonneg hy]
          linarith [hnn_ind (-y)]
        · rw [abs_of_nonpos hy]
          linarith [hnn_ind y]
    have h_icc : Integrable ((Icc (-y₀) y₀).indicator fun _ : ℝ ↦ (1 : ℝ)) :=
      (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp))
    refine (h_icc.add h_abs).congr (.of_forall fun y ↦ ?_)
    dsimp only [M, Pi.add_apply]
    by_cases hy : |y| ≤ y₀
    · have hy_mem : y ∈ Icc (-y₀) y₀ := abs_le.mp hy
      have hy_nmem : |y| ∉ Ioi y₀ := not_lt.mpr hy
      rw [indicator_of_mem hy_mem, indicator_of_notMem hy_nmem, add_zero]
      simp only [hy, ↓reduceIte]
    · have hy_gt : y₀ < |y| := not_le.mp hy
      have hy_nmem : y ∉ Icc (-y₀) y₀ := fun h ↦ hy (abs_le.mpr h)
      rw [indicator_of_notMem hy_nmem, indicator_of_mem hy_gt, zero_add]
      simp only [hy, ↓reduceIte]
  · intro N hN y
    have hN1 : 1 ≤ N := hσ.trans hN
    rw [charFun_scaledIterConv hρ_int hρ_nn hσ hN1 y]
    have hsymm : ‖charFun μ (stepScale σ N * y)‖ = ‖charFun μ (stepScale σ N * |y|)‖ := by
      rcases le_total 0 y with hy | hy
      · rw [abs_of_nonneg hy]
      · rw [abs_of_nonpos hy, mul_neg, charFun_neg, Complex.norm_conj]
    rw [norm_pow, hsymm]
    by_cases hy0 : y = 0
    · subst hy0
      simp only [abs_zero, mul_zero, charFun_zero, M, hy₀_pos.le, ↓reduceIte]
      simp
    · have hy_pos : 0 < |y| := abs_pos.mpr hy0
      set t := stepScale σ N * |y|
      have hpos : 0 < stepScale σ N := stepScale_pos hσ hN1
      have ht_pos : 0 < t := mul_pos hpos hy_pos
      have ht_le : t ≤ |y| := by
        have hstep_le : stepScale σ N ≤ 1 := by
          rw [stepScale_def]
          refine Real.sqrt_le_one.mpr ?_
          exact (div_le_one (Nat.cast_pos.mpr hN1)).mpr (Nat.cast_le.mpr hN)
        exact mul_le_of_le_one_left hy_pos.le hstep_le
      have hpow_N : ‖charFun μ t‖ ^ N = (‖charFun μ t‖ ^ (t ^ 2)⁻¹) ^ ((σ : ℝ) * |y| ^ 2) := by
        have hN_eq : (N : ℝ) = (t ^ 2)⁻¹ * ((σ : ℝ) * |y| ^ 2) := by
          have ht_sq : t ^ 2 = (σ : ℝ) / (N : ℝ) * |y| ^ 2 := by
            dsimp [t]; rw [mul_pow, stepScale_sq]
          rw [ht_sq]
          field_simp [hσ, (Nat.cast_pos.mpr hN1).ne', hy_pos.ne']
        rw [← Real.rpow_natCast ‖charFun μ t‖ N, hN_eq, Real.rpow_mul (norm_nonneg _)]
      rw [hpow_N]
      by_cases hy_bd : |y| ≤ y₀
      · simp only [M, hy_bd, ↓reduceIte]
        have hbase_le_one : ‖charFun μ t‖ ^ (t ^ 2)⁻¹ ≤ 1 := by
          by_cases htT₂ : t ≤ T₂
          · exact (hsmall_bd t ht_pos htT₂).trans hη_lt.le
          · push Not at htT₂
            have hCpow_lt : C' ^ σ_ < t := by
              have h1 : C' ^ σ_ + 1 ≤ T₂ := (le_max_left _ _).trans (le_max_right _ _)
              linarith
            exact (ht_env t htT₂).trans (freqEnvelope_lt_one hC' hσ_pos hCpow_lt).le
        exact Real.rpow_le_one (Real.rpow_nonneg (norm_nonneg _) _) hbase_le_one (by positivity)
      · push Not at hy_bd
        simp only [M, not_le.mpr hy_bd, ↓reduceIte]
        have hbase_le_env : ‖charFun μ t‖ ^ (t ^ 2)⁻¹ ≤ freqEnvelope C' σ_ |y| := by
          by_cases htT₂ : t ≤ T₂
          · exact (hsmall_bd t ht_pos htT₂).trans (hη_le_y₀.trans
              (strictMonoOn_freqEnvelope hσ_pos (htStar_le_T₂.trans hy₀_T₂)
                (htStar_le_T₂.trans (hy₀_T₂.trans hy_bd.le)) hy_bd).le)
          · push Not at htT₂
            exact (ht_env t htT₂).trans
              ((strictMonoOn_freqEnvelope hσ_pos).monotoneOn
                (htStar_le_T₂.trans htT₂.le)
                (htStar_le_T₂.trans (hy₀_T₂.trans hy_bd.le)) ht_le)
        have h1 : (‖charFun μ t‖ ^ (t ^ 2)⁻¹) ^ ((σ : ℝ) * |y| ^ 2) ≤
            (freqEnvelope C' σ_ |y|) ^ ((σ : ℝ) * |y| ^ 2) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hbase_le_env (by positivity)
        refine h1.trans_eq ?_
        rw [freqEnvelope_def, ← Real.exp_mul]
        have harg : (Real.log C' - σ_⁻¹ * Real.log |y|) / |y| ^ 2 * ((σ : ℝ) * |y| ^ 2) =
            (σ : ℝ) * Real.log C' + (-((σ : ℝ) / σ_)) * Real.log |y| := by
          field_simp [hy_pos.ne', hσ_pos.ne']
          ring
        rw [harg, Real.exp_add, Real.rpow_def_of_pos hC', Real.rpow_def_of_pos hy_pos,
          mul_comm (Real.log C') (σ : ℝ), mul_comm (Real.log |y|) (-((σ : ℝ) / σ_))]

end DominatingEnvelope

end Papers.arxiv_2412_15648
