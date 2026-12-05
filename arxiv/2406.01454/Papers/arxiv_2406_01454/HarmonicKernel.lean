module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ariel Edery, "Two types of series
   expansions valid at strong coupling", arXiv:2406.01454 (v1),
   https://arxiv.org/abs/2406.01454, DOI: https://doi.org/10.1007/JHEP09(2024)063. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_01454.TridiagonalMatrix
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Papers.arxiv_2406_01454.BasicIntegral
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Harmonic and Forced Harmonic Oscillator Propagators, Continuum Limits, and Wick Rotation

This module formalizes Sections 3.1.1, 3.1.2, and 4 of Ariel Edery, *Two types of series
expansions valid at strong coupling* (`arXiv:2406.01454v1`), under standard Lean axioms:

1. Complex exponential limits and Minkowski Chebyshev determinant continuum limits for
   `P_N = 2 - ω² (T / N)²`, yielding the exact harmonic oscillator propagator `K_H`.
2. Continuum limits for the forced harmonic oscillator single and double sums (including
   vanishing of the diagonal double-count), yielding `K_FH` and its `J = 0` reduction to `K_H`.
3. Discretized `(N - 1)`-dimensional Euclidean path integral `discretizedEuclideanForcedKernel`,
   its exact Gaussian evaluation via `integral_exp_neg_half_quadForm_add`, hyperbolic Chebyshev
   continuum limits for `P_{E,N} = 2 + ω² (𝒯 / N)²`, convergence to `K_{FH_E}`, its `J = 0`
   reduction to `K_{H_E}`, and the exact Wick rotation identity `t = -i τ`.
-/

public section

namespace Papers.arxiv_2406_01454

open Filter MeasureTheory Set Topology
open scoped BigOperators Matrix RealInnerProductSpace

/-! ### Part 1: Complex Exponential Limits and Minkowski Harmonic Propagator -/

private lemma tendsto_one_sub_div_pow_exp (z : ℂ) :
    Tendsto (fun N : ℕ ↦ (1 - z / (N : ℂ)) ^ N) atTop (𝓝 (Complex.exp (-z))) :=
  (Complex.tendsto_one_add_div_pow_exp (-z)).congr fun _ ↦ by congr 1; ring

/-- Complex exponential limit `((1 + i ω T / N)^N - (1 - i ω T / N)^N) / (2 i ω) → sin(ω T) / ω`. -/
theorem tendsto_complex_exp_sin {ω : ℝ} (hω : ω ≠ 0) (T : ℝ) :
    Tendsto (fun N : ℕ ↦ ((1 + Complex.I * (ω : ℂ) * (T : ℂ) / (N : ℂ)) ^ N -
        (1 - Complex.I * (ω : ℂ) * (T : ℂ) / (N : ℂ)) ^ N) / (2 * Complex.I * (ω : ℂ)))
      atTop (𝓝 ((Real.sin (ω * T) / ω : ℝ) : ℂ)) := by
  set z : ℂ := Complex.I * (ω : ℂ) * (T : ℂ)
  have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  rw [← show (Complex.exp z - Complex.exp (-z)) / (2 * Complex.I * (ω : ℂ)) =
      ((Real.sin (ω * T) / ω : ℝ) : ℂ) by
    rw [Complex.ofReal_div, Complex.ofReal_sin, Complex.ofReal_mul, Complex.sin,
      show -((ω : ℂ) * (T : ℂ)) * Complex.I = -z by dsimp [z]; ring,
      show (ω : ℂ) * (T : ℂ) * Complex.I = z by dsimp [z]; ring]
    field_simp [hωc, Complex.I_ne_zero]; ring_nf; simp [Complex.I_sq]; ring]
  exact ((Complex.tendsto_one_add_div_pow_exp z).sub (tendsto_one_sub_div_pow_exp z)).div_const _

/-- Complex exponential limit `(1/2) ((1 + i ω T / N)^N + (1 - i ω T / N)^N) → cos(ω T)`. -/
theorem tendsto_complex_exp_cos (ω T : ℝ) :
    Tendsto (fun N : ℕ ↦ (1 / 2 : ℂ) * ((1 + Complex.I * (ω : ℂ) * (T : ℂ) / (N : ℂ)) ^ N +
        (1 - Complex.I * (ω : ℂ) * (T : ℂ) / (N : ℂ)) ^ N))
      atTop (𝓝 ((Real.cos (ω * T) : ℝ) : ℂ)) := by
  set z : ℂ := Complex.I * (ω : ℂ) * (T : ℂ)
  rw [← show (1 / 2 : ℂ) * (Complex.exp z + Complex.exp (-z)) = ((Real.cos (ω * T) : ℝ) : ℂ) by
    rw [Complex.ofReal_cos, Complex.ofReal_mul, Complex.cos,
      show (ω : ℂ) * (T : ℂ) * Complex.I = z by dsimp [z]; ring,
      show -((ω : ℂ) * (T : ℂ)) * Complex.I = -z by dsimp [z]; ring]; ring]
  exact ((Complex.tendsto_one_add_div_pow_exp z).add (tendsto_one_sub_div_pow_exp z)).const_mul _

private lemma exists_nonneg_bound_on_Icc {a b : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc a b, |f t| ≤ M := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  exact ⟨max C 0, le_max_right _ _, fun t ht ↦
    le_trans (by simpa [Real.norm_eq_abs] using hC t ht) (le_max_left _ _)⟩

private lemma tendsto_div_of_hasDerivAt_zero {α : ℝ → ℝ} (h0 : α 0 = 0) (hd : HasDerivAt α 1 0) :
    Tendsto (fun t : ℝ ↦ α t / t) (𝓝[≠] (0 : ℝ)) (𝓝 1) :=
  (hasDerivAt_iff_tendsto_slope_zero.mp hd).congr'
    (Filter.Eventually.of_forall fun _ ↦ by simp [h0, smul_eq_mul, div_eq_inv_mul])

private lemma tendsto_arcsin_div_atZero :
    Tendsto (fun t : ℝ ↦ Real.arcsin t / t) (𝓝[≠] (0 : ℝ)) (𝓝 1) :=
  tendsto_div_of_hasDerivAt_zero Real.arcsin_zero (by
    simpa using Real.hasDerivAt_arcsin (x := (0 : ℝ)) (by norm_num) (by norm_num))

private lemma tendsto_arsinh_div_atZero :
    Tendsto (fun t : ℝ ↦ Real.arsinh t / t) (𝓝[≠] (0 : ℝ)) (𝓝 1) :=
  tendsto_div_of_hasDerivAt_zero Real.arsinh_zero (by simpa using Real.hasDerivAt_arsinh (0 : ℝ))

private lemma tendsto_const_div_two_mul_nat_nhdsNE {c : ℝ} (hc : 0 < c) :
    Tendsto (fun N : ℕ ↦ c / (2 * (N : ℝ))) atTop (𝓝[≠] (0 : ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)), ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  exact (by positivity : 0 < c / (2 * (N : ℝ))).ne'

private lemma tendsto_nat_mul_two_angle {ω T : ℝ} (hω : 0 < ω) (hT : 0 < T) {α : ℝ → ℝ}
    (hα : Tendsto (fun t : ℝ ↦ α t / t) (𝓝[≠] (0 : ℝ)) (𝓝 1)) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) * (2 * α (ω * T / (2 * (N : ℝ))))) atTop (𝓝 (ω * T)) := by
  have hmul := (hα.comp (tendsto_const_div_two_mul_nat_nhdsNE (mul_pos hω hT))).const_mul (ω * T)
  rw [mul_one] at hmul; refine hmul.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  simp only [Function.comp_apply]; field_simp [hNpos.ne', hω.ne', hT.ne']

/-- Unified uniform convergence of `(T / N) * chebyshevDet k (P N)` to `s_fn (ω k T / N) / ω`,
shared by both the Minkowski (`sin`, `arcsin`) and Euclidean (`sinh`, `arsinh`) regimes. -/
private lemma chebyshev_uniform_of_angle {ω T : ℝ} (hω : 0 < ω) (hT : 0 < T)
    {P : ℕ → ℝ} {s_fn α c_fn : ℝ → ℝ} (hs_cont : Continuous s_fn)
    (hα : Tendsto (fun t : ℝ ↦ α t / t) (𝓝[≠] (0 : ℝ)) (𝓝 1))
    (hc_lim : Tendsto (fun N : ℕ ↦ c_fn (ω * T / (2 * (N : ℝ)))) atTop (𝓝 1))
    (hform : ∀ᶠ N : ℕ in atTop, ∀ k : ℕ, (T / (N : ℝ)) * chebyshevDet k (P N) =
      s_fn ((k : ℝ) * (2 * α (ω * T / (2 * (N : ℝ))))) / (ω * c_fn (ω * T / (2 * (N : ℝ))))) :
    ∀ η > 0, ∀ᶠ N : ℕ in atTop, ∀ k : ℕ, k ≤ N →
      |(T / (N : ℝ)) * chebyshevDet k (P N) - s_fn (ω * ((k : ℝ) * (T / (N : ℝ)))) / ω| ≤ η := by
  intro η hη; set u : ℕ → ℝ := fun N ↦ ω * T / (2 * (N : ℝ))
  have hratio := hα.comp (tendsto_const_div_two_mul_nat_nhdsNE (mul_pos hω hT))
  have hinv_diff : Tendsto (fun N : ℕ ↦ |1 / (ω * c_fn (u N)) - 1 / ω|) atTop (𝓝 0) := by
    simpa [mul_one, sub_self] using
      (((tendsto_const_nhds (x := (1 : ℝ))).div (hc_lim.const_mul ω) (by positivity)).sub
        (tendsto_const_nhds (x := 1 / ω))).abs
  obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (hs_cont.continuousOn (s := Icc 0 (2 * ω * T)))) (η * ω / 2) (by positivity)
  obtain ⟨S0, hS0, hS⟩ := exists_nonneg_bound_on_Icc (hs_cont.continuousOn (s := Icc 0 (2 * ω * T)))
  set S : ℝ := S0 + 1; have hSpos : 0 < S := by positivity
  filter_upwards [Filter.eventually_ge_atTop 1, hform,
    hratio.eventually (Metric.ball_mem_nhds 1 (by positivity : 0 < min 1 (δ / (ω * T)))),
    hinv_diff.eventually (Iio_mem_nhds (by positivity : 0 < η / (2 * S)))]
    with N hN hformN hrat_lt hinv_lt k hk
  rw [hformN k]; have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  set θ : ℝ := 2 * α (u N); set t : ℝ := (k : ℝ) * (T / (N : ℝ))
  have ht_le : t ≤ T := by
    have hkR : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk
    dsimp only [t]; rw [mul_div_assoc', div_le_iff₀ hNpos]; nlinarith
  have hrat_bd : |α (u N) / u N - 1| < min 1 (δ / (ω * T)) := by
    simpa [Metric.mem_ball, Real.dist_eq] using hrat_lt
  have hrat_bds := abs_lt.mp (lt_of_lt_of_le hrat_bd (min_le_left _ _))
  have hkθ : (k : ℝ) * θ = ω * t * (α (u N) / u N) := by
    dsimp only [θ, t, u]; field_simp [hNpos.ne', hω.ne', hT.ne']
  have hkθ_mem : (k : ℝ) * θ ∈ Icc 0 (2 * ω * T) := by
    rw [hkθ]; exact ⟨mul_nonneg (by positivity) (by linarith [hrat_bds.1]),
      by nlinarith [show 0 ≤ ω * t by positivity, hrat_bds.2]⟩
  have hdist : |(k : ℝ) * θ - ω * t| < δ := by
    rw [show (k : ℝ) * θ - ω * t = ω * t * (α (u N) / u N - 1) by rw [hkθ]; ring,
      abs_mul, abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_right (by gcongr : ω * t ≤ ω * T) (abs_nonneg _)).trans_lt
      ((mul_lt_mul_of_pos_left (lt_of_lt_of_le hrat_bd (min_le_right _ _)) (by positivity)).trans_eq
        (by field_simp [hω.ne', hT.ne']))
  have hs_sub : |s_fn ((k : ℝ) * θ) - s_fn (ω * t)| < η * ω / 2 := by
    simpa [Real.dist_eq] using
      hδ _ hkθ_mem _ ⟨by positivity, by nlinarith⟩ (by rwa [Real.dist_eq])
  have h2 : |(s_fn ((k : ℝ) * θ) - s_fn (ω * t)) / ω| ≤ η / 2 := by
    rw [abs_div, abs_of_pos hω, div_le_iff₀ hω]; linarith
  have h1 : |s_fn ((k : ℝ) * θ) * (1 / (ω * c_fn (u N)) - 1 / ω)| ≤ η / 2 := by
    rw [abs_mul]; exact (mul_le_mul (by linarith [hS _ hkθ_mem]) hinv_lt.le (abs_nonneg _)
      hSpos.le).trans_eq (by field_simp [hSpos.ne'])
  rw [show s_fn ((k : ℝ) * θ) / (ω * c_fn (u N)) - s_fn (ω * t) / ω =
      s_fn ((k : ℝ) * θ) * (1 / (ω * c_fn (u N)) - 1 / ω) +
        (s_fn ((k : ℝ) * θ) - s_fn (ω * t)) / ω by ring]
  linarith [abs_add_le (s_fn ((k : ℝ) * θ) * (1 / (ω * c_fn (u N)) - 1 / ω))
    ((s_fn ((k : ℝ) * θ) - s_fn (ω * t)) / ω)]

private lemma tendsto_step_mul_of_uniform {ω T : ℝ} {P : ℕ → ℝ} {s_fn : ℝ → ℝ}
    (hunif : ∀ η > 0, ∀ᶠ N : ℕ in atTop, ∀ k ≤ N,
      |(T / (N : ℝ)) * chebyshevDet k (P N) - s_fn (ω * ((k : ℝ) * (T / (N : ℝ)))) / ω| ≤ η) :
    Tendsto (fun N : ℕ ↦ (T / (N : ℝ)) * chebyshevDet N (P N)) atTop (𝓝 (s_fn (ω * T) / ω)) := by
  rw [Metric.tendsto_atTop]; intro η hη
  obtain ⟨N₀, hN₀⟩ := (hunif (η / 2) (half_pos hη)).exists_forall_of_atTop
  refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hN
  have hbd := hN₀ N (le_trans (le_max_left _ _) hN) N le_rfl
  rw [show (N : ℝ) * (T / (N : ℝ)) = T by field_simp [hNpos.ne']] at hbd
  rw [Real.dist_eq]; linarith

private lemma minkowski_angle_identities {ω T : ℝ} (hω : 0 < ω) (hT : 0 < T)
    {N : ℕ} (hN : 1 ≤ N) (hu : ω * T / (2 * (N : ℝ)) < 1) :
    let u := ω * T / (2 * (N : ℝ)); let θ := 2 * Real.arcsin u
    2 * Real.cos θ = 2 - ω ^ 2 * (T / (N : ℝ)) ^ 2 ∧
      Real.sin θ = 2 * u * Real.sqrt (1 - u ^ 2) ∧
      1 - Real.cos θ = 2 * u ^ 2 ∧ 0 < Real.sqrt (1 - u ^ 2) := by
  intro u θ; have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hu_pos : 0 < u := by dsimp only [u]; positivity
  have hsin_a : Real.sin (Real.arcsin u) = u := Real.sin_arcsin (by linarith) hu.le
  have hcos_a : Real.cos (Real.arcsin u) = Real.sqrt (1 - u ^ 2) := Real.cos_arcsin u
  have hsq : 0 < 1 - u ^ 2 := by nlinarith
  refine ⟨?_, by dsimp only [θ]; rw [Real.sin_two_mul, hsin_a, hcos_a],
    by dsimp only [θ]; rw [Real.cos_two_mul', hsin_a, hcos_a, Real.sq_sqrt hsq.le]; ring,
    Real.sqrt_pos.mpr hsq⟩
  dsimp only [θ]; rw [Real.cos_two_mul', hsin_a, hcos_a, Real.sq_sqrt hsq.le]
  dsimp only [u]; field_simp [hNpos.ne']; ring

private lemma minkowski_chebyshev_uniform {ω T : ℝ} (hω : 0 < ω) (hT : 0 < T) :
    ∀ η > 0, ∀ᶠ N : ℕ in atTop, ∀ k : ℕ, k ≤ N →
      |(T / (N : ℝ)) * chebyshevDet k (2 - ω ^ 2 * (T / (N : ℝ)) ^ 2) -
        Real.sin (ω * ((k : ℝ) * (T / (N : ℝ)))) / ω| ≤ η := by
  have hu_zero := (tendsto_nhdsWithin_iff.mp (tendsto_const_div_two_mul_nat_nhdsNE
    (mul_pos hω hT))).1
  refine chebyshev_uniform_of_angle hω hT Real.continuous_sin tendsto_arcsin_div_atZero
    (c_fn := fun t ↦ Real.sqrt (1 - t ^ 2))
    (by simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub (hu_zero.pow 2)).sqrt) ?_
  filter_upwards [Filter.eventually_ge_atTop 1, hu_zero.eventually (Iio_mem_nhds one_pos)]
    with N hN hu_lt k
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  obtain ⟨hP, hsinθ, _, hsqrt_pos⟩ := minkowski_angle_identities hω hT hN hu_lt
  have hD := chebyshevDet_two_mul_cos k (2 * Real.arcsin (ω * T / (2 * (N : ℝ))))
  rw [hP] at hD; rw [eq_div_of_mul_eq (by rw [hsinθ]; positivity) hD, hsinθ]
  field_simp [hNpos.ne', hω.ne', hsqrt_pos.ne']

/-- Minkowski Chebyshev determinant continuum limit:
`(T / N) * chebyshevDet N (2 - ω² (T / N)²) → sin(ω T) / ω`. -/
theorem tendsto_step_mul_chebyshevDet_minkowski {ω T : ℝ} (hω : 0 < ω) (hT : 0 < T) :
    Tendsto (fun N : ℕ ↦ (T / (N : ℝ)) * chebyshevDet N (2 - ω ^ 2 * (T / (N : ℝ)) ^ 2))
      atTop (𝓝 (Real.sin (ω * T) / ω)) :=
  tendsto_step_mul_of_uniform (minkowski_chebyshev_uniform hω hT)

/-- Minkowski Chebyshev determinant difference limit:
`D(N) - D(N - 1) → cos(ω T)` for `P_N = 2 - ω² (T / N)²`. -/
theorem tendsto_chebyshevDet_sub_pred_minkowski {ω T : ℝ} (hω : 0 < ω) (hT : 0 < T) :
    Tendsto (fun N : ℕ ↦ chebyshevDet N (2 - ω ^ 2 * (T / (N : ℝ)) ^ 2) -
        chebyshevDet (N - 1) (2 - ω ^ 2 * (T / (N : ℝ)) ^ 2))
      atTop (𝓝 (Real.cos (ω * T))) := by
  set u : ℕ → ℝ := fun N ↦ ω * T / (2 * (N : ℝ))
  have hu_zero := (tendsto_nhdsWithin_iff.mp (tendsto_const_div_two_mul_nat_nhdsNE
    (mul_pos hω hT))).1
  have hNθ := tendsto_nat_mul_two_angle hω hT tendsto_arcsin_div_atZero
  have hsqrt : Tendsto (fun N : ℕ ↦ Real.sqrt (1 - (u N) ^ 2)) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub (hu_zero.pow 2)).sqrt
  have htarget : Tendsto (fun N : ℕ ↦ Real.cos ((N : ℝ) * (2 * Real.arcsin (u N))) +
      Real.sin ((N : ℝ) * (2 * Real.arcsin (u N))) * (u N / Real.sqrt (1 - (u N) ^ 2)))
      atTop (𝓝 (Real.cos (ω * T))) := by
    simpa using ((Real.continuous_cos.tendsto _).comp hNθ).add
      (((Real.continuous_sin.tendsto _).comp hNθ).mul (hu_zero.div hsqrt one_ne_zero))
  refine htarget.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1, hu_zero.eventually (Iio_mem_nhds one_pos)]
    with N hN hu_lt
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hu_pos : 0 < u N := by dsimp only [u]; positivity
  obtain ⟨hP, hsinθ, h1sub, hsqrt_pos⟩ := minkowski_angle_identities hω hT hN hu_lt
  set θ := 2 * Real.arcsin (u N); have hsinθ_pos : 0 < Real.sin θ := by rw [hsinθ]; positivity
  rw [← hP, eq_div_of_mul_eq hsinθ_pos.ne' (chebyshevDet_two_mul_cos N θ),
    eq_div_of_mul_eq hsinθ_pos.ne' (chebyshevDet_two_mul_cos (N - 1) θ),
    show ((N - 1 : ℕ) : ℝ) * θ = (N : ℝ) * θ - θ by rw [Nat.cast_sub hN, Nat.cast_one]; ring,
    Real.sin_sub, show Real.sin ((N : ℝ) * θ) / Real.sin θ -
      (Real.sin ((N : ℝ) * θ) * Real.cos θ - Real.cos ((N : ℝ) * θ) * Real.sin θ) / Real.sin θ =
      Real.cos ((N : ℝ) * θ) + Real.sin ((N : ℝ) * θ) * ((1 - Real.cos θ) / Real.sin θ) by
        field_simp [hsinθ_pos.ne']; ring, h1sub, hsinθ]
  congr 2; dsimp only [u]; field_simp [hu_pos.ne', hsqrt_pos.ne']

/-- Discretized complex exponent of the harmonic oscillator propagator at `N` time slices. -/
noncomputable def discreteHarmonicExponent (N : ℕ) (m ω ħ T x_a x_b : ℝ) : ℂ :=
  let ε := T / (N : ℝ); let P := 2 - ω ^ 2 * ε ^ 2
  (Complex.I * (m : ℂ) / (2 * (ħ : ℂ))) *
    (((x_a ^ 2 + x_b ^ 2) * (chebyshevDet N P - chebyshevDet (N - 1) P) /
        (chebyshevDet N P * ε) -
      2 * x_a * x_b / (chebyshevDet N P * ε) - ω ^ 2 * x_b ^ 2 * ε : ℝ) : ℂ)

/-- Definitional expansion of `discreteHarmonicExponent`. -/
theorem discreteHarmonicExponent_def (N : ℕ) (m ω ħ T x_a x_b : ℝ) :
    discreteHarmonicExponent N m ω ħ T x_a x_b =
      let ε := T / (N : ℝ); let P := 2 - ω ^ 2 * ε ^ 2
      (Complex.I * (m : ℂ) / (2 * (ħ : ℂ))) *
        (((x_a ^ 2 + x_b ^ 2) * (chebyshevDet N P - chebyshevDet (N - 1) P) /
            (chebyshevDet N P * ε) -
          2 * x_a * x_b / (chebyshevDet N P * ε) - ω ^ 2 * x_b ^ 2 * ε : ℝ) : ℂ) := by rfl

/-- Discretized complex propagator `K_H^{(N)}` of the harmonic oscillator at `N` time slices. -/
noncomputable def discreteHarmonicKernel (N : ℕ) (m ω ħ T x_a x_b : ℝ) : ℂ :=
  let ε := T / (N : ℝ); let P := 2 - ω ^ 2 * ε ^ 2
  ((m : ℂ) / (2 * (Real.pi : ℂ) * Complex.I * (ħ : ℂ) * ((ε * chebyshevDet N P : ℝ) : ℂ))) ^
      (1 / 2 : ℂ) * Complex.exp (discreteHarmonicExponent N m ω ħ T x_a x_b)

/-- Definitional expansion of `discreteHarmonicKernel`. -/
theorem discreteHarmonicKernel_def (N : ℕ) (m ω ħ T x_a x_b : ℝ) :
    discreteHarmonicKernel N m ω ħ T x_a x_b =
      let ε := T / (N : ℝ); let P := 2 - ω ^ 2 * ε ^ 2
      ((m : ℂ) / (2 * (Real.pi : ℂ) * Complex.I * (ħ : ℂ) * ((ε * chebyshevDet N P : ℝ) : ℂ))) ^
          (1 / 2 : ℂ) * Complex.exp (discreteHarmonicExponent N m ω ħ T x_a x_b) := by rfl

/-- Continuum complex exponent of the harmonic oscillator propagator `K_H`. -/
noncomputable def harmonicExponent (m ω ħ T x_a x_b : ℝ) : ℂ :=
  (Complex.I * (m : ℂ) * (ω : ℂ) / (2 * (ħ : ℂ) * (Real.sin (ω * T) : ℂ))) *
    (((x_a ^ 2 + x_b ^ 2) * Real.cos (ω * T) - 2 * x_a * x_b : ℝ) : ℂ)

/-- Definitional expansion of `harmonicExponent`. -/
theorem harmonicExponent_def (m ω ħ T x_a x_b : ℝ) :
    harmonicExponent m ω ħ T x_a x_b =
      (Complex.I * (m : ℂ) * (ω : ℂ) / (2 * (ħ : ℂ) * (Real.sin (ω * T) : ℂ))) *
        (((x_a ^ 2 + x_b ^ 2) * Real.cos (ω * T) - 2 * x_a * x_b : ℝ) : ℂ) := by rfl

/-- Continuum harmonic oscillator propagator `K_H` (Minkowski). -/
noncomputable def harmonicKernel (m ω ħ T x_a x_b : ℝ) : ℂ :=
  ((m : ℂ) * (ω : ℂ) / (2 * (Real.pi : ℂ) * Complex.I * (ħ : ℂ) * (Real.sin (ω * T) : ℂ))) ^
      (1 / 2 : ℂ) * Complex.exp (harmonicExponent m ω ħ T x_a x_b)

/-- Definitional expansion of `harmonicKernel`. -/
theorem harmonicKernel_def (m ω ħ T x_a x_b : ℝ) :
    harmonicKernel m ω ħ T x_a x_b =
      ((m : ℂ) * (ω : ℂ) / (2 * (Real.pi : ℂ) * Complex.I * (ħ : ℂ) * (Real.sin (ω * T) : ℂ))) ^
          (1 / 2 : ℂ) * Complex.exp (harmonicExponent m ω ħ T x_a x_b) := by rfl

/-- Continuum limit of the discrete harmonic oscillator exponent to `harmonicExponent`. -/
theorem tendsto_discreteHarmonicExponent {m ω ħ T : ℝ} (hω : 0 < ω) (hħ : 0 < ħ) (hT : 0 < T)
    (hsin : Real.sin (ω * T) ≠ 0) (x_a x_b : ℝ) :
    Tendsto (fun N : ℕ ↦ discreteHarmonicExponent N m ω ħ T x_a x_b)
      atTop (𝓝 (harmonicExponent m ω ħ T x_a x_b)) := by
  have hDε := (tendsto_step_mul_chebyshevDet_minkowski hω hT).congr fun _ ↦ mul_comm _ _
  have hsin_div : Real.sin (ω * T) / ω ≠ 0 := div_ne_zero hsin hω.ne'
  have hmul := ((Complex.continuous_ofReal.tendsto _).comp
    (((((tendsto_chebyshevDet_sub_pred_minkowski hω hT).const_mul (x_a ^ 2 + x_b ^ 2)).div
      hDε hsin_div).sub ((tendsto_const_nhds (x := 2 * x_a * x_b)).div hDε hsin_div)).sub
      (((tendsto_const_nhds (x := T)).div_atTop tendsto_natCast_atTop_atTop).const_mul
        (ω ^ 2 * x_b ^ 2)))).const_mul (Complex.I * (m : ℂ) / (2 * (ħ : ℂ)))
  rw [show (Complex.I * (m : ℂ) / (2 * (ħ : ℂ))) *
        (((x_a ^ 2 + x_b ^ 2) * Real.cos (ω * T) / (Real.sin (ω * T) / ω) -
            2 * x_a * x_b / (Real.sin (ω * T) / ω) - ω ^ 2 * x_b ^ 2 * 0 : ℝ) : ℂ) =
      harmonicExponent m ω ħ T x_a x_b by
    rw [harmonicExponent_def]
    have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω.ne'
    have hħc : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ.ne'
    have hsinc : (Real.sin (ω * T) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
    push_cast; field_simp [hωc, hħc, hsinc]; ring] at hmul
  exact hmul.congr fun N ↦ (discreteHarmonicExponent_def N m ω ħ T x_a x_b).symm

private lemma prefactor_mem_slitPlane {m ω ħ s : ℝ} (hm : 0 < m) (hω : 0 < ω) (hħ : 0 < ħ)
    (hs : s ≠ 0) :
    ((m : ℂ) * (ω : ℂ) / (2 * (Real.pi : ℂ) * Complex.I * (ħ : ℂ) * (s : ℂ))) ∈
      Complex.slitPlane := by
  rw [Complex.slitPlane_eq_union]; right
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hħc : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ.ne'
  have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  rw [Set.mem_ofPred_eq, show (m : ℂ) * (ω : ℂ) /
      (2 * (Real.pi : ℂ) * Complex.I * (ħ : ℂ) * (s : ℂ)) =
      -((m * ω / (2 * Real.pi * ħ * s) : ℝ) : ℂ) * Complex.I by
    push_cast; field_simp [hpi, hħc, hsc, Complex.I_ne_zero]; simp [Complex.I_sq]]
  simp only [Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, neg_ne_zero]
  exact div_ne_zero (mul_pos hm hω).ne'
    (mul_ne_zero (mul_ne_zero (by positivity : (0 : ℝ) < 2 * Real.pi).ne' hħ.ne') hs)

private lemma tendsto_minkowski_prefactor {m ω ħ T : ℝ} (hm : 0 < m) (hω : 0 < ω) (hħ : 0 < ħ)
    (hT : 0 < T) (hsin : Real.sin (ω * T) ≠ 0) :
    Tendsto (fun N : ℕ ↦ ((m : ℂ) / (2 * (Real.pi : ℂ) * Complex.I * (ħ : ℂ) *
          (((T / (N : ℝ)) * chebyshevDet N (2 - ω ^ 2 * (T / (N : ℝ)) ^ 2) : ℝ) : ℂ))) ^
        (1 / 2 : ℂ)) atTop
      (𝓝 (((m : ℂ) * (ω : ℂ) /
        (2 * (Real.pi : ℂ) * Complex.I * (ħ : ℂ) * (Real.sin (ω * T) : ℂ))) ^ (1 / 2 : ℂ))) := by
  have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hħc : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ.ne'
  have hsinc : (Real.sin (ω * T) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  have hden_ne : 2 * (Real.pi : ℂ) * Complex.I * (ħ : ℂ) *
      ((Real.sin (ω * T) / ω : ℝ) : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hpi)
      Complex.I_ne_zero) hħc) (Complex.ofReal_ne_zero.mpr (div_ne_zero hsin hω.ne'))
  have harg := (tendsto_const_nhds (x := (m : ℂ))).div (((Complex.continuous_ofReal.tendsto _).comp
    (tendsto_step_mul_chebyshevDet_minkowski hω hT)).const_mul
    (2 * (Real.pi : ℂ) * Complex.I * (ħ : ℂ))) hden_ne
  rw [show (m : ℂ) / (2 * (Real.pi : ℂ) * Complex.I * (ħ : ℂ) *
        ((Real.sin (ω * T) / ω : ℝ) : ℂ)) =
      (m : ℂ) * (ω : ℂ) / (2 * (Real.pi : ℂ) * Complex.I * (ħ : ℂ) * (Real.sin (ω * T) : ℂ)) by
    push_cast; field_simp [hωc, hpi, hħc, hsinc, Complex.I_ne_zero]] at harg
  exact (continuousAt_cpow_const (b := (1 / 2 : ℂ))
    (prefactor_mem_slitPlane hm hω hħ hsin)).tendsto.comp harg

/-- Continuum limit of the discrete harmonic oscillator propagator `K_H^{(N)}` to `K_H`. -/
theorem tendsto_discreteHarmonicKernel {m ω ħ T : ℝ} (hm : 0 < m) (hω : 0 < ω) (hħ : 0 < ħ)
    (hT : 0 < T) (hsin : Real.sin (ω * T) ≠ 0) (x_a x_b : ℝ) :
    Tendsto (fun N : ℕ ↦ discreteHarmonicKernel N m ω ħ T x_a x_b)
      atTop (𝓝 (harmonicKernel m ω ħ T x_a x_b)) :=
  ((tendsto_minkowski_prefactor hm hω hħ hT hsin).mul ((Complex.continuous_exp.tendsto _).comp
    (tendsto_discreteHarmonicExponent (m := m) hω hħ hT hsin x_a x_b))).congr fun N ↦
    (discreteHarmonicKernel_def N m ω ħ T x_a x_b).symm

/-! ### Shared Riemann-Sum and Perturbation Infrastructure -/

private lemma grid_point_mem_Icc {a b : ℝ} (hab : a < b) {N k : ℕ} (hN : 1 ≤ N) (hk : k ≤ N) :
    a + (k : ℝ) * ((b - a) / (N : ℝ)) ∈ Icc a b := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hkR : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk
  have hba : 0 < b - a := sub_pos.mpr hab
  refine ⟨by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (div_nonneg hba.le hNpos.le)], ?_⟩
  linarith [show (k : ℝ) * ((b - a) / (N : ℝ)) ≤ b - a by
    rw [mul_div_assoc', div_le_iff₀ hNpos]; nlinarith]

private lemma abs_riemannSum_sub_primitive_le {a b M δ : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hM : ∀ t ∈ Icc a b, |f t| ≤ M) {N m : ℕ} (hN : 1 ≤ N)
    (hm : m + 1 ≤ N) (hδ : 0 ≤ δ)
    (hmod : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |x - y| ≤ (b - a) / (N : ℝ) → |f x - f y| ≤ δ) :
    |∑ k ∈ Finset.range m, f (a + ((k : ℝ) + 1) * ((b - a) / (N : ℝ))) * ((b - a) / (N : ℝ)) -
        ∫ t in a..(a + ((m : ℝ) + 1) * ((b - a) / (N : ℝ))), f t| ≤
      (b - a) * δ + M * ((b - a) / (N : ℝ)) := by
  set ε : ℝ := (b - a) / (N : ℝ); set pts : ℕ → ℝ := fun k ↦ a + (k : ℝ) * ε
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hεpos : 0 < ε := div_pos (sub_pos.mpr hab) hNpos
  have hpt : ∀ k : ℕ, pts (k + 1) = a + ((k : ℝ) + 1) * ε := fun _ ↦ by
    dsimp only [pts]; push_cast; rfl
  have hmem : ∀ k ≤ N, pts k ∈ Icc a b := fun k hk ↦ grid_point_mem_Icc hab hN hk
  have hint_sub : ∀ k < m + 1, IntervalIntegrable f volume (pts k) (pts (k + 1)) := fun k hk ↦
    (hf.mono (by rw [Set.uIcc_of_le (by rw [hpt]; dsimp only [pts]; linarith)]; exact fun _ ht ↦
      ⟨le_trans (hmem k (by omega)).1 ht.1, le_trans ht.2 (hmem (k + 1) (by omega)).2⟩)
    ).intervalIntegrable
  have hsplit := intervalIntegral.sum_integral_adjacent_intervals (n := m) (f := f) (a := pts)
    fun k hk ↦ hint_sub k (by omega)
  rw [show pts 0 = a by simp [pts]] at hsplit
  have hmain : |∑ k ∈ Finset.range m, f (a + ((k : ℝ) + 1) * ε) * ε - ∫ t in a..pts m, f t| ≤
      (b - a) * δ := by
    rw [← hsplit, ← Finset.sum_sub_distrib]
    calc
      |∑ k ∈ Finset.range m, _| ≤ ∑ k ∈ Finset.range m, |_| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range m, δ * ε := Finset.sum_le_sum fun k hk ↦ by
            have hkm : k < m := Finset.mem_range.mp hk
            have hstep : pts (k + 1) - pts k = ε := by rw [hpt]; dsimp only [pts]; ring
            rw [← hpt k, show f (pts (k + 1)) * ε = ∫ _t in pts k..pts (k + 1), f (pts (k + 1)) by
              rw [intervalIntegral.integral_const, smul_eq_mul, hstep, mul_comm],
              ← intervalIntegral.integral_sub intervalIntegrable_const (hint_sub k (by omega))]
            have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := δ)
              (a := pts k) (b := pts (k + 1)) (f := fun t ↦ f (pts (k + 1)) - f t) fun t ht ↦ by
                rw [Set.uIoc_of_le (by linarith [hstep])] at ht
                have hlo := hmem k (by omega); have hhi := hmem (k + 1) (by omega)
                simpa [Real.norm_eq_abs] using hmod (pts (k + 1)) hhi t
                  ⟨le_trans hlo.1 ht.1.le, le_trans ht.2 hhi.2⟩
                  (by rw [abs_of_nonneg (by linarith [ht.2])]; linarith [ht.1, hstep])
            rwa [Real.norm_eq_abs, hstep, abs_of_pos hεpos] at hbd
      _ ≤ (b - a) * δ := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            have hmR : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : m ≤ N)
            nlinarith [show (m : ℝ) * ε ≤ b - a by
              dsimp only [ε]; rw [mul_div_assoc', div_le_iff₀ hNpos]; nlinarith]
  have hi1 : IntervalIntegrable f volume a (pts m) :=
    (hf.mono (by rw [Set.uIcc_of_le (hmem m (by omega)).1]; exact fun _ ht ↦
      ⟨ht.1, le_trans ht.2 (hmem m (by omega)).2⟩)).intervalIntegrable
  have htail : |∫ t in pts m..pts (m + 1), f t| ≤ M * ε := by
    have hstep : pts (m + 1) - pts m = ε := by rw [hpt]; dsimp only [pts]; ring
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (C := M)
      (a := pts m) (b := pts (m + 1)) (f := f) fun t ht ↦ by
        rw [Set.uIoc_of_le (by linarith [hstep])] at ht
        simpa [Real.norm_eq_abs] using
          hM t ⟨le_trans (hmem m (by omega)).1 ht.1.le, le_trans ht.2 (hmem (m + 1) hm).2⟩
    rwa [Real.norm_eq_abs, hstep, abs_of_pos hεpos] at hb
  rw [← hpt m, ← intervalIntegral.integral_add_adjacent_intervals hi1 (hint_sub m (by omega))]
  have htri := abs_sub_le (∑ k ∈ Finset.range m, f (a + ((k : ℝ) + 1) * ε) * ε)
    (∫ t in a..pts m, f t) ((∫ t in a..pts m, f t) + ∫ t in pts m..pts (m + 1), f t)
  rw [sub_add_cancel_left, abs_neg] at htri; linarith

private lemma tendsto_riemannSum_interior {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) :
    Tendsto (fun N : ℕ ↦ ∑ k : Fin (N - 1),
        f (a + ((k.val : ℝ) + 1) * ((b - a) / (N : ℝ))) * ((b - a) / (N : ℝ)))
      atTop (𝓝 (∫ t in a..b, f t)) := by
  rw [Metric.tendsto_atTop]; intro η hη
  have hba : 0 < b - a := sub_pos.mpr hab
  obtain ⟨M, _, hM⟩ := exists_nonneg_bound_on_Icc hf
  obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) (η / (3 * (b - a))) (by positivity)
  have hε0 : Tendsto (fun N : ℕ ↦ (b - a) / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨N₀, hN₀⟩ := ((Filter.eventually_ge_atTop 1).and ((hε0.eventually (Iio_mem_nhds hδpos)).and
    (hε0.eventually (Iio_mem_nhds (by positivity : 0 < η / (3 * (M + 1))))))).exists_forall_of_atTop
  refine ⟨N₀, fun N hN ↦ ?_⟩; obtain ⟨hN1, hε_lt_δ, hε_lt_M⟩ := hN₀ N hN
  set ε : ℝ := (b - a) / (N : ℝ); have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hεpos : 0 < ε := div_pos hba hNpos
  have hbd := abs_riemannSum_sub_primitive_le hab hf hM hN1 (by omega : N - 1 + 1 ≤ N)
    (by positivity) fun x hx y hy hxy ↦
      (hδ x hx y hy (by rw [Real.dist_eq]; exact lt_of_le_of_lt hxy hε_lt_δ)).le
  rw [show a + (((N - 1 : ℕ) : ℝ) + 1) * ε = b by
    rw [Nat.cast_sub hN1, Nat.cast_one, sub_add_cancel]
    dsimp only [ε]; field_simp [hNpos.ne']; ring] at hbd
  have h2 : M * ε ≤ η / 3 := (mul_le_mul (show M ≤ M + 1 by linarith) hε_lt_M.le hεpos.le
    (by positivity)).trans_eq (by field_simp [(by positivity : 0 < M + 1).ne'])
  rw [Real.dist_eq, Fin.sum_univ_eq_sum_range (fun k ↦ f (a + ((k : ℝ) + 1) * ε) * ε) (N - 1)]
  linarith [show (b - a) * (η / (3 * (b - a))) = η / 3 by field_simp [hba.ne']]

private lemma tendsto_sum_of_unif_approx {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) {F : ℕ → ℕ → ℝ}
    (hF : ∀ η > 0, ∀ᶠ N : ℕ in atTop, ∀ k : Fin (N - 1),
      |F N k.val - f (a + ((k.val : ℝ) + 1) * ((b - a) / (N : ℝ)))| ≤ η) :
    Tendsto (fun N : ℕ ↦ ∑ k : Fin (N - 1), F N k.val * ((b - a) / (N : ℝ)))
      atTop (𝓝 (∫ t in a..b, f t)) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hdiff : Tendsto (fun N : ℕ ↦ (∑ k : Fin (N - 1), F N k.val * ((b - a) / (N : ℝ))) -
      ∑ k : Fin (N - 1), f (a + ((k.val : ℝ) + 1) * ((b - a) / (N : ℝ))) * ((b - a) / (N : ℝ)))
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro η hη
    obtain ⟨N₀, hN₀⟩ := ((Filter.eventually_ge_atTop 1).and
      (hF (η / (2 * (b - a))) (by positivity))).exists_forall_of_atTop
    refine ⟨N₀, fun N hN ↦ ?_⟩; obtain ⟨hN1, hFN⟩ := hN₀ N hN
    set ε : ℝ := (b - a) / (N : ℝ); have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    have hεpos : 0 < ε := div_pos hba hNpos
    rw [Real.dist_eq, sub_zero, ← Finset.sum_sub_distrib]
    refine (calc
      |∑ k : Fin (N - 1), _| ≤ ∑ k : Fin (N - 1), |_| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin (N - 1), (η / (2 * (b - a))) * ε := Finset.sum_le_sum fun k _ ↦ by
            rw [← sub_mul, abs_mul, abs_of_pos hεpos]
            exact mul_le_mul_of_nonneg_right (hFN k) hεpos.le
      _ ≤ (N : ℝ) * ((η / (2 * (b - a))) * ε) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 1
            gcongr
      _ = η / 2 := by dsimp only [ε]; field_simp [hNpos.ne', hba.ne']).trans_lt (half_lt_self hη)
  simpa using hdiff.add (tendsto_riemannSum_interior hab hf)

private lemma unif_approx_bound {a b G : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hG : ∀ s ∈ Icc 0 (b - a), |g s| ≤ G) {u : ℕ → ℕ → ℝ} {N : ℕ} (hN1 : 1 ≤ N)
    {δ : ℝ} (hδ : δ ≤ 1) (hu : ∀ j ≤ N, |u N j - g ((j : ℝ) * ((b - a) / (N : ℝ)))| ≤ δ)
    {j : ℕ} (hj : j ≤ N) : |u N j| ≤ G + 1 := by
  have hmem := grid_point_mem_Icc hab hN1 hj
  have htri := abs_add_le (u N j - g ((j : ℝ) * ((b - a) / (N : ℝ))))
    (g ((j : ℝ) * ((b - a) / (N : ℝ))))
  rw [sub_add_cancel] at htri
  linarith [hu j hj, hG ((j : ℝ) * ((b - a) / (N : ℝ)))
    ⟨by linarith [hmem.1], by linarith [hmem.2]⟩]

private lemma tendsto_perturbed_linear {a b : ℝ} (hab : a < b) {h g φ : ℝ → ℝ}
    {idx : ℕ → ℕ → ℕ} (hh : ContinuousOn h (Icc a b)) (hg : ContinuousOn g (Icc 0 (b - a)))
    (hφ_cont : ContinuousOn φ (Icc a b)) (hφ_maps : MapsTo φ (Icc a b) (Icc 0 (b - a)))
    (hidx_le : ∀ N ≥ 1, ∀ k : Fin (N - 1), idx N k.val ≤ N)
    (hidx_eq : ∀ N ≥ 1, ∀ k : Fin (N - 1),
      φ (a + ((k.val : ℝ) + 1) * ((b - a) / (N : ℝ))) =
        ((idx N k.val : ℕ) : ℝ) * ((b - a) / (N : ℝ)))
    {u : ℕ → ℕ → ℝ}
    (hu : ∀ η > 0, ∀ᶠ N : ℕ in atTop, ∀ k ≤ N,
      |u N k - g ((k : ℝ) * ((b - a) / (N : ℝ)))| ≤ η) :
    Tendsto (fun N : ℕ ↦ let ε := (b - a) / (N : ℝ)
        ∑ k : Fin (N - 1), h (a + ((k.val : ℝ) + 1) * ε) * ε * u N (idx N k.val))
      atTop (𝓝 (∫ t in a..b, h t * g (φ t))) := by
  obtain ⟨M, _, hM⟩ := exists_nonneg_bound_on_Icc hh
  have hlim := tendsto_sum_of_unif_approx hab
    (show ContinuousOn (fun t ↦ h t * g (φ t)) (Icc a b) from hh.mul (hg.comp hφ_cont hφ_maps))
    (F := fun N k ↦ h (a + ((k : ℝ) + 1) * ((b - a) / (N : ℝ))) * u N (idx N k)) ?_
  · exact hlim.congr fun _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  · intro η hη
    filter_upwards [Filter.eventually_ge_atTop 1, hu (η / (M + 1)) (by positivity)] with N hN1 huN k
    set ε : ℝ := (b - a) / (N : ℝ); rw [hidx_eq N hN1 k, ← mul_sub, abs_mul]
    have hkmem : a + ((k.val : ℝ) + 1) * ε ∈ Icc a b := by
      simpa [Nat.cast_add, Nat.cast_one] using grid_point_mem_Icc hab hN1 (by omega : k.val + 1 ≤ N)
    exact (mul_le_mul (show |h (a + ((k.val : ℝ) + 1) * ε)| ≤ M + 1 by linarith [hM _ hkmem])
      (huN _ (hidx_le N hN1 k)) (abs_nonneg _) (by positivity)).trans_eq
      (by field_simp [(by positivity : 0 < M + 1).ne'])

private lemma tendsto_perturbed_linear_left {a b : ℝ} (hab : a < b) {h g : ℝ → ℝ}
    (hh : ContinuousOn h (Icc a b)) (hg : ContinuousOn g (Icc 0 (b - a))) {u : ℕ → ℕ → ℝ}
    (hu : ∀ η > 0, ∀ᶠ N : ℕ in atTop, ∀ k ≤ N,
      |u N k - g ((k : ℝ) * ((b - a) / (N : ℝ)))| ≤ η) :
    Tendsto (fun N : ℕ ↦ let ε := (b - a) / (N : ℝ)
        ∑ k : Fin (N - 1), h (a + ((k.val : ℝ) + 1) * ε) * ε * u N (k.val + 1))
      atTop (𝓝 (∫ t in a..b, h t * g (t - a))) :=
  tendsto_perturbed_linear (φ := fun t ↦ t - a) hab hh hg (by fun_prop)
    (fun _ ht ↦ ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 a⟩)
    (fun _ _ k ↦ by omega) (fun _ _ k ↦ by rw [add_sub_cancel_left]; push_cast; rfl) hu

private lemma tendsto_perturbed_linear_right {a b : ℝ} (hab : a < b) {h g : ℝ → ℝ}
    (hh : ContinuousOn h (Icc a b)) (hg : ContinuousOn g (Icc 0 (b - a))) {u : ℕ → ℕ → ℝ}
    (hu : ∀ η > 0, ∀ᶠ N : ℕ in atTop, ∀ k ≤ N,
      |u N k - g ((k : ℝ) * ((b - a) / (N : ℝ)))| ≤ η) :
    Tendsto (fun N : ℕ ↦ let ε := (b - a) / (N : ℝ)
        ∑ k : Fin (N - 1), h (a + ((k.val : ℝ) + 1) * ε) * ε * u N (N - 1 - k.val))
      atTop (𝓝 (∫ t in a..b, h t * g (b - t))) :=
  tendsto_perturbed_linear (φ := fun t ↦ b - t) hab hh hg (by fun_prop)
    (fun _ ht ↦ ⟨sub_nonneg.mpr ht.2, sub_le_sub_left ht.1 b⟩) (fun _ _ k ↦ by omega)
    (fun N hN1 k ↦ by
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
      rw [Nat.cast_sub (by omega : k.val ≤ N - 1), Nat.cast_sub hN1, Nat.cast_one]
      field_simp [hNpos.ne']; ring) hu

private lemma tendsto_perturbed_diag_zero {a b : ℝ} (hab : a < b) {h g : ℝ → ℝ}
    (hh : ContinuousOn h (Icc a b)) (hg : ContinuousOn g (Icc 0 (b - a))) {u : ℕ → ℕ → ℝ}
    (hu : ∀ η > 0, ∀ᶠ N : ℕ in atTop, ∀ k ≤ N,
      |u N k - g ((k : ℝ) * ((b - a) / (N : ℝ)))| ≤ η) :
    Tendsto (fun N : ℕ ↦ let ε := (b - a) / (N : ℝ)
        ∑ k : Fin (N - 1),
          (h (a + ((k.val : ℝ) + 1) * ε)) ^ 2 * ε ^ 2 * u N (N - 1 - k.val) * u N (k.val + 1))
      atTop (𝓝 0) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  obtain ⟨M, _, hM⟩ := exists_nonneg_bound_on_Icc hh
  obtain ⟨G, _, hG⟩ := exists_nonneg_bound_on_Icc hg
  refine squeeze_zero_norm' (a := fun N : ℕ ↦ M ^ 2 * (G + 1) ^ 2 * (b - a) ^ 2 / (N : ℝ)) ?_
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  filter_upwards [Filter.eventually_ge_atTop 1, hu 1 one_pos] with N hN1 hu1
  set ε : ℝ := (b - a) / (N : ℝ); have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hεpos : 0 < ε := div_pos hba hNpos; rw [Real.norm_eq_abs]; dsimp only
  calc
    |∑ k : Fin (N - 1), _| ≤ ∑ k : Fin (N - 1), |_| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin (N - 1), M ^ 2 * ε ^ 2 * (G + 1) * (G + 1) := Finset.sum_le_sum fun k _ ↦ by
          rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos hεpos]
          have hkmem : a + ((k.val : ℝ) + 1) * ε ∈ Icc a b := by
            simpa [Nat.cast_add, Nat.cast_one] using
              grid_point_mem_Icc hab hN1 (by omega : k.val + 1 ≤ N)
          have hh2 : |h (a + ((k.val : ℝ) + 1) * ε)| ^ 2 ≤ M ^ 2 := by
            nlinarith [hM _ hkmem, abs_nonneg (h (a + ((k.val : ℝ) + 1) * ε))]
          have h1 := unif_approx_bound hab hG hN1 le_rfl hu1 (j := N - 1 - k.val) (by omega)
          have h2 := unif_approx_bound hab hG hN1 le_rfl hu1 (j := k.val + 1) (by omega)
          gcongr
    _ ≤ (N : ℝ) * (M ^ 2 * ε ^ 2 * (G + 1) * (G + 1)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 1
          gcongr
    _ = M ^ 2 * (G + 1) ^ 2 * (b - a) ^ 2 / (N : ℝ) := by dsimp only [ε]; field_simp [hNpos.ne']

private lemma tendsto_perturbed_double_strict {a b : ℝ} (hab : a < b) {h g : ℝ → ℝ}
    (hh : ContinuousOn h (Icc a b)) (hg : ContinuousOn g (Icc 0 (b - a))) {u : ℕ → ℕ → ℝ}
    (hu : ∀ η > 0, ∀ᶠ N : ℕ in atTop, ∀ k ≤ N,
      |u N k - g ((k : ℝ) * ((b - a) / (N : ℝ)))| ≤ η) :
    Tendsto (fun N : ℕ ↦ let ε := (b - a) / (N : ℝ)
        ∑ l : Fin (N - 1), ∑ k ∈ Finset.univ.filter (· < l),
          h (a + ((l.val : ℝ) + 1) * ε) * h (a + ((k.val : ℝ) + 1) * ε) * ε ^ 2 *
            u N (N - 1 - l.val) * u N (k.val + 1))
      atTop (𝓝 (∫ t in a..b, h t * g (b - t) * (∫ s in a..t, h s * g (s - a)))) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  set p : ℝ → ℝ := fun t ↦ h t * g (b - t); set q : ℝ → ℝ := fun s ↦ h s * g (s - a)
  set Q : ℝ → ℝ := fun t ↦ ∫ s in a..t, q s
  have hp : ContinuousOn p (Icc a b) :=
    hh.mul (hg.comp (by fun_prop) fun _ ht ↦ ⟨sub_nonneg.mpr ht.2, sub_le_sub_left ht.1 b⟩)
  have hq : ContinuousOn q (Icc a b) :=
    hh.mul (hg.comp (by fun_prop) fun _ hs ↦ ⟨sub_nonneg.mpr hs.1, sub_le_sub_right hs.2 a⟩)
  have hQcont : ContinuousOn Q (Icc a b) := by
    simpa [Q, Set.uIcc_of_le hab.le] using intervalIntegral.continuousOn_primitive_interval
      (show IntegrableOn q (uIcc a b) volume by
        rw [Set.uIcc_of_le hab.le]; exact hq.integrableOn_Icc)
  obtain ⟨M, _, hM⟩ := exists_nonneg_bound_on_Icc hh
  obtain ⟨G, _, hG⟩ := exists_nonneg_bound_on_Icc hg
  obtain ⟨Mq, _, hMq⟩ := exists_nonneg_bound_on_Icc hq
  obtain ⟨MQ, _, hMQ⟩ := exists_nonneg_bound_on_Icc hQcont
  have hlim := tendsto_sum_of_unif_approx hab (hp.mul hQcont)
    (F := fun N l ↦ let ε := (b - a) / (N : ℝ)
      h (a + ((l : ℝ) + 1) * ε) * u N (N - 1 - l) *
        ∑ k ∈ Finset.range l, h (a + ((k : ℝ) + 1) * ε) * u N (k + 1) * ε) ?_
  · refine hlim.congr fun N ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    set ε : ℝ := (b - a) / (N : ℝ); dsimp only; rw [Finset.mul_sum, Finset.sum_mul]; symm
    exact Finset.sum_nbij (s := Finset.univ.filter (· < l)) (t := Finset.range l.val)
      (fun k ↦ k.val) (fun _ hk ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hk).2)
      (fun _ _ _ _ heq ↦ Fin.ext heq)
      (fun j hj ↦ ⟨⟨j, by have := Finset.mem_range.mp hj; omega⟩,
        Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩),
        rfl⟩) (fun _ _ ↦ by ring)
  · intro η hη
    set B : ℝ := (M + 1) * (G + 1) + (M + 1) * (MQ + 1); have hB : 0 < B := by positivity
    set δq : ℝ := η / (6 * B * (b - a))
    obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hq) δq (by positivity)
    have hε0 : Tendsto (fun N : ℕ ↦ (b - a) / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    set δu : ℝ := min 1 (min (η / (2 * B)) (η / (6 * B * (M + 1) * (b - a))))
    filter_upwards [Filter.eventually_ge_atTop 1,
      hu δu (lt_min one_pos (lt_min (by positivity) (by positivity))),
      hε0.eventually (Iio_mem_nhds hδpos),
      hε0.eventually (Iio_mem_nhds (by positivity : 0 < η / (6 * B * (Mq + 1))))]
      with N hN1 huN hε_δ hε_Mq l
    set ε : ℝ := (b - a) / (N : ℝ); have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    have hεpos : 0 < ε := div_pos hba hNpos; set t_l : ℝ := a + ((l.val : ℝ) + 1) * ε
    have hlmem : t_l ∈ Icc a b := by
      simpa [t_l, Nat.cast_add, Nat.cast_one] using
        grid_point_mem_Icc hab hN1 (by omega : l.val + 1 ≤ N)
    set S_u : ℝ := ∑ k ∈ Finset.range l.val, h (a + ((k : ℝ) + 1) * ε) * u N (k + 1) * ε
    set S_q : ℝ := ∑ k ∈ Finset.range l.val, q (a + ((k : ℝ) + 1) * ε) * ε
    have hSqQ : |S_q - Q t_l| ≤ (b - a) * δq + Mq * ε :=
      abs_riemannSum_sub_primitive_le hab hq hMq hN1 (by omega : l.val + 1 ≤ N) (by positivity)
        fun x hx y hy hxy ↦ (hδ x hx y hy (by rw [Real.dist_eq]; exact lt_of_le_of_lt hxy hε_δ)).le
    have hSuSq : |S_u - S_q| ≤ (M + 1) * (b - a) * δu := by
      dsimp only [S_u, S_q]; rw [← Finset.sum_sub_distrib]
      calc
        |∑ k ∈ Finset.range l.val, _| ≤ ∑ k ∈ Finset.range l.val, |_| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ Finset.range l.val, (M + 1) * δu * ε := Finset.sum_le_sum fun k hk ↦ by
              have hkl : k < l.val := Finset.mem_range.mp hk
              rw [show h (a + ((k : ℝ) + 1) * ε) * u N (k + 1) * ε -
                  q (a + ((k : ℝ) + 1) * ε) * ε =
                  h (a + ((k : ℝ) + 1) * ε) * (u N (k + 1) - g (((k + 1 : ℕ) : ℝ) * ε)) * ε by
                dsimp only [q]; rw [add_sub_cancel_left]; push_cast; ring,
                abs_mul, abs_mul, abs_of_pos hεpos]
              have hkmem : a + ((k : ℝ) + 1) * ε ∈ Icc a b := by
                simpa [Nat.cast_add, Nat.cast_one] using
                  grid_point_mem_Icc hab hN1 (by omega : k + 1 ≤ N)
              exact mul_le_mul_of_nonneg_right (mul_le_mul (by linarith [hM _ hkmem])
                (huN (k + 1) (by omega)) (abs_nonneg _) (by positivity)) hεpos.le
        _ ≤ (N : ℝ) * ((M + 1) * δu * ε) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              have : (l.val : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : l.val ≤ N)
              gcongr
        _ = (M + 1) * (b - a) * δu := by dsimp only [ε]; field_simp [hNpos.ne']
    have hSuQ : |S_u - Q t_l| ≤ η / (2 * B) := by
      have hd1 : (M + 1) * (b - a) * δu ≤ η / (6 * B) :=
        (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _))
          (by positivity)).trans_eq
          (by field_simp [hB.ne', hba.ne', (by positivity : 0 < M + 1).ne'])
      have hd2 : (b - a) * δq = η / (6 * B) := by dsimp only [δq]; field_simp [hB.ne', hba.ne']
      have hd3 : Mq * ε ≤ η / (6 * B) :=
        (mul_le_mul (show Mq ≤ Mq + 1 by linarith) hε_Mq.le hεpos.le (by positivity)).trans_eq
          (by field_simp [hB.ne', (by positivity : 0 < Mq + 1).ne'])
      linarith [abs_sub_le S_u S_q (Q t_l),
        show η / (6 * B) + η / (6 * B) + η / (6 * B) = η / (2 * B) by field_simp [hB.ne']; ring]
    change |h t_l * u N (N - 1 - l.val) * S_u - p t_l * Q t_l| ≤ η
    rw [show h t_l * u N (N - 1 - l.val) * S_u - p t_l * Q t_l =
        (h t_l * u N (N - 1 - l.val)) * (S_u - Q t_l) +
          (h t_l * Q t_l) * (u N (N - 1 - l.val) - g (b - t_l)) by dsimp only [p]; ring]
    have ht := abs_add_le ((h t_l * u N (N - 1 - l.val)) * (S_u - Q t_l))
      ((h t_l * Q t_l) * (u N (N - 1 - l.val) - g (b - t_l)))
    rw [abs_mul, abs_mul, abs_mul, abs_mul] at ht
    have hhl : |h t_l| ≤ M + 1 := by linarith [hM _ hlmem]
    have hdu : |u N (N - 1 - l.val) - g (b - t_l)| ≤ η / (2 * B) := by
      rw [show b - t_l = ((N - 1 - l.val : ℕ) : ℝ) * ε by
        rw [Nat.cast_sub (by omega : l.val ≤ N - 1), Nat.cast_sub hN1, Nat.cast_one]
        dsimp only [t_l, ε]; field_simp [hNpos.ne']; ring]
      exact (huN (N - 1 - l.val) (by omega)).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hA1 : |h t_l| * |u N (N - 1 - l.val)| * |S_u - Q t_l| ≤
        ((M + 1) * (G + 1)) * (η / (2 * B)) :=
      mul_le_mul (mul_le_mul hhl (unif_approx_bound hab hG hN1 (min_le_left _ _) huN (by omega))
        (abs_nonneg _) (by positivity)) hSuQ (abs_nonneg _) (by positivity)
    have hA2 : |h t_l| * |Q t_l| * |u N (N - 1 - l.val) - g (b - t_l)| ≤
        ((M + 1) * (MQ + 1)) * (η / (2 * B)) :=
      mul_le_mul (mul_le_mul hhl (show |Q t_l| ≤ MQ + 1 by linarith [hMQ _ hlmem])
        (abs_nonneg _) (by positivity)) hdu (abs_nonneg _) (by positivity)
    linarith [show ((M + 1) * (G + 1)) * (η / (2 * B)) + ((M + 1) * (MQ + 1)) * (η / (2 * B)) =
      η / 2 by rw [← add_mul]; change B * (η / (2 * B)) = η / 2; field_simp [hB.ne']]

private lemma forced_quadForm_scaled_eq {N : ℕ} (hN : 2 ≤ N) {P m ε : ℝ}
    (hD : chebyshevDet N P ≠ 0) (hm : m ≠ 0) (hε : ε ≠ 0) (x_a x_b : ℝ) (Jv : Fin (N - 1) → ℝ) :
    let F : Fin (N - 1) → ℝ := (2 * ε ^ 2 / m) • Jv + endpointLinearVec N x_a x_b
    (x_a ^ 2 + x_b ^ 2) / ε - dotProduct F ((tridiagActionMatrix (N - 1) P)⁻¹.mulVec F) / (4 * ε) =
      ((x_a ^ 2 + x_b ^ 2) * (chebyshevDet N P - chebyshevDet (N - 1) P) - 2 * x_a * x_b +
        (2 * x_a / m) * ∑ k : Fin (N - 1), Jv k * ε * (ε * chebyshevDet (N - 1 - k.val) P) +
        (2 * x_b / m) * ∑ k : Fin (N - 1), Jv k * ε * (ε * chebyshevDet (k.val + 1) P) -
        (1 / m ^ 2) * (2 * (∑ l : Fin (N - 1), ∑ k ∈ Finset.univ.filter (· < l), Jv l * Jv k *
            ε ^ 2 * (ε * chebyshevDet (N - 1 - l.val) P) * (ε * chebyshevDet (k.val + 1) P)) +
          ∑ l : Fin (N - 1), (Jv l) ^ 2 * ε ^ 2 * (ε * chebyshevDet (N - 1 - l.val) P) *
            (ε * chebyshevDet (l.val + 1) P))) / (ε * chebyshevDet N P) := by
  intro F; rw [forced_quadForm_exact hN hD m ε x_a x_b Jv]
  have hp1 : ∀ d : Fin (N - 1) → ℝ, ∑ k : Fin (N - 1), d k / chebyshevDet N P * Jv k =
      (∑ k : Fin (N - 1), Jv k * ε * (ε * d k)) / (ε ^ 2 * chebyshevDet N P) := fun _ ↦ by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by field_simp [hε, hD]
  have hp3 : ∑ l : Fin (N - 1), ∑ k ∈ Finset.univ.filter (· < l),
      chebyshevDet (N - 1 - l.val) P * chebyshevDet (k.val + 1) P / chebyshevDet N P * Jv l * Jv k =
      (∑ l : Fin (N - 1), ∑ k ∈ Finset.univ.filter (· < l), Jv l * Jv k * ε ^ 2 *
        (ε * chebyshevDet (N - 1 - l.val) P) * (ε * chebyshevDet (k.val + 1) P)) /
        (ε ^ 4 * chebyshevDet N P) := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by field_simp [hε, hD]
  have hp4 : ∑ l : Fin (N - 1),
      chebyshevDet (N - 1 - l.val) P * chebyshevDet (l.val + 1) P / chebyshevDet N P * (Jv l) ^ 2 =
      (∑ l : Fin (N - 1), (Jv l) ^ 2 * ε ^ 2 * (ε * chebyshevDet (N - 1 - l.val) P) *
        (ε * chebyshevDet (l.val + 1) P)) / (ε ^ 4 * chebyshevDet N P) := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by field_simp [hε, hD]
  rw [hp1 (fun k ↦ chebyshevDet (N - 1 - k.val) P), hp1 (fun k ↦ chebyshevDet (k.val + 1) P),
    hp3, hp4]; field_simp [hm, hε, hD]; ring

private lemma tendsto_forced_quadForm_limit {a b m ω : ℝ} (hab : a < b) (hm : 0 < m) (hω : 0 < ω)
    {P : ℕ → ℝ} {g : ℝ → ℝ} {c_lim s_lim : ℝ} (hs : s_lim ≠ 0) (σ : ℝ) (hσ2 : σ ^ 2 = 1)
    (hg : ContinuousOn g (Icc 0 (b - a))) {J : ℝ → ℝ} (hJ : ContinuousOn J (Icc a b))
    (hstep : Tendsto (fun N : ℕ ↦ ((b - a) / (N : ℝ)) * chebyshevDet N (P N))
      atTop (𝓝 (s_lim / ω)))
    (hdiff : Tendsto (fun N : ℕ ↦ chebyshevDet N (P N) - chebyshevDet (N - 1) (P N))
      atTop (𝓝 c_lim))
    (hunif : ∀ η > 0, ∀ᶠ N : ℕ in atTop, ∀ k ≤ N,
      |((b - a) / (N : ℝ)) * chebyshevDet k (P N) - g ((k : ℝ) * ((b - a) / (N : ℝ))) / ω| ≤ η)
    (x_a x_b : ℝ) :
    Tendsto (fun N : ℕ ↦
        let ε := (b - a) / (N : ℝ)
        let Jv : Fin (N - 1) → ℝ := fun k ↦ σ * J (a + ((k.val : ℝ) + 1) * ε)
        let F : Fin (N - 1) → ℝ := (2 * ε ^ 2 / m) • Jv + endpointLinearVec N x_a x_b
        (x_a ^ 2 + x_b ^ 2) / ε -
          dotProduct F ((tridiagActionMatrix (N - 1) (P N))⁻¹.mulVec F) / (4 * ε))
      atTop (𝓝 ((ω / s_lim) * ((x_a ^ 2 + x_b ^ 2) * c_lim - 2 * x_a * x_b +
        σ * (2 * x_a / (m * ω)) * (∫ t in a..b, J t * g (b - t)) +
        σ * (2 * x_b / (m * ω)) * (∫ t in a..b, J t * g (t - a)) -
        (2 / (m ^ 2 * ω ^ 2)) *
          (∫ t in a..b, J t * g (b - t) * (∫ s in a..t, J s * g (s - a)))))) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hJσ : ContinuousOn (fun t ↦ σ * J t) (Icc a b) := continuousOn_const.mul hJ
  have hgω : ContinuousOn (fun s ↦ g s / ω) (Icc 0 (b - a)) := hg.div_const ω
  have hR := tendsto_perturbed_linear_right hab hJσ hgω hunif
  have hL := tendsto_perturbed_linear_left hab hJσ hgω hunif
  have hDbl := tendsto_perturbed_double_strict hab hJσ hgω hunif
  have hDiag := tendsto_perturbed_diag_zero hab hJσ hgω hunif
  have hs_div : s_lim / ω ≠ 0 := div_ne_zero hs hω.ne'
  set I_R : ℝ := ∫ t in a..b, J t * g (b - t); set I_L : ℝ := ∫ t in a..b, J t * g (t - a)
  set I_D : ℝ := ∫ t in a..b, J t * g (b - t) * (∫ s in a..t, J s * g (s - a))
  have hscale : ∀ (u v : ℝ) (φ : ℝ → ℝ),
      ∫ t in u..v, (σ * J t) * (g (φ t) / ω) = (σ / ω) * (∫ t in u..v, J t * g (φ t)) :=
    fun _ _ _ ↦ by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  have hID : ∫ t in a..b, (σ * J t) * (g (b - t) / ω) *
      (∫ s in a..t, (σ * J s) * (g (s - a) / ω)) = (1 / ω ^ 2) * I_D := by
    rw [← intervalIntegral.integral_const_mul]; refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [hscale a t (fun s ↦ s - a)]
    linear_combination (J t * g (b - t) * (∫ s in a..t, J s * g (s - a))) / ω ^ 2 * hσ2
  rw [hscale a b (fun t ↦ b - t)] at hR; rw [hscale a b (fun t ↦ t - a)] at hL; rw [hID] at hDbl
  have hquot := ((((((hdiff.const_mul (x_a ^ 2 + x_b ^ 2)).sub
    (tendsto_const_nhds (x := 2 * x_a * x_b))).add (hR.const_mul (2 * x_a / m))).add
    (hL.const_mul (2 * x_b / m))).sub
      (((hDbl.const_mul 2).add hDiag).const_mul (1 / m ^ 2)))).div hstep hs_div
  rw [show ((x_a ^ 2 + x_b ^ 2) * c_lim - 2 * x_a * x_b + (2 * x_a / m) * (σ / ω * I_R) +
          (2 * x_b / m) * (σ / ω * I_L) - (1 / m ^ 2) * (2 * (1 / ω ^ 2 * I_D) + 0)) / (s_lim / ω) =
      (ω / s_lim) * ((x_a ^ 2 + x_b ^ 2) * c_lim - 2 * x_a * x_b +
        σ * (2 * x_a / (m * ω)) * I_R + σ * (2 * x_b / (m * ω)) * I_L -
        (2 / (m ^ 2 * ω ^ 2)) * I_D) by field_simp [hm.ne', hω.ne', hs]; ring] at hquot
  refine hquot.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2,
    hstep.eventually (isOpen_ne.mem_nhds hs_div)] with N hN hεDne
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  exact (forced_quadForm_scaled_eq hN (right_ne_zero_of_mul hεDne) hm.ne' (div_pos hba hNpos).ne'
    x_a x_b (fun k : Fin (N - 1) ↦ σ * J (a + ((k.val : ℝ) + 1) * ((b - a) / (N : ℝ))))).symm

/-! ### Part 2: Forced Harmonic Oscillator Continuum Limits (Minkowski) -/

private lemma integral_mul_div_eq_inv_mul (a b c : ℝ) (f g : ℝ → ℝ) :
    ∫ t in a..b, f t * (g t / c) = (1 / c) * ∫ t in a..b, f t * g t := by
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring

/-- First linear continuum limit for the forced harmonic oscillator:
`∑ J(t_k) ε (ε D(k + 1)) → (1 / ω) ∫ J(t) sin(ω (t - t_a)) dt`. -/
theorem tendsto_forced_linear_sum_left {t_a t_b ω : ℝ} (ht : t_a < t_b) (hω : 0 < ω) {J : ℝ → ℝ}
    (hJ : ContinuousOn J (Icc t_a t_b)) :
    Tendsto (fun N : ℕ ↦ let ε := (t_b - t_a) / (N : ℝ); let P := 2 - ω ^ 2 * ε ^ 2
        ∑ k : Fin (N - 1), J (t_a + ((k.val : ℝ) + 1) * ε) * ε * (ε * chebyshevDet (k.val + 1) P))
      atTop (𝓝 ((1 / ω) * ∫ t in t_a..t_b, J t * Real.sin (ω * (t - t_a)))) := by
  have hlim := tendsto_perturbed_linear_left ht hJ (g := fun s ↦ Real.sin (ω * s) / ω)
    (by fun_prop) (minkowski_chebyshev_uniform hω (sub_pos.mpr ht))
  rwa [integral_mul_div_eq_inv_mul] at hlim

/-- Second linear continuum limit for the forced harmonic oscillator:
`∑ J(t_k) ε (ε D(N - 1 - k)) → (1 / ω) ∫ J(t) sin(ω (t_b - t)) dt`. -/
theorem tendsto_forced_linear_sum_right {t_a t_b ω : ℝ} (ht : t_a < t_b) (hω : 0 < ω) {J : ℝ → ℝ}
    (hJ : ContinuousOn J (Icc t_a t_b)) :
    Tendsto (fun N : ℕ ↦ let ε := (t_b - t_a) / (N : ℝ); let P := 2 - ω ^ 2 * ε ^ 2
        ∑ k : Fin (N - 1),
          J (t_a + ((k.val : ℝ) + 1) * ε) * ε * (ε * chebyshevDet (N - 1 - k.val) P))
      atTop (𝓝 ((1 / ω) * ∫ t in t_a..t_b, J t * Real.sin (ω * (t_b - t)))) := by
  have hlim := tendsto_perturbed_linear_right ht hJ (g := fun s ↦ Real.sin (ω * s) / ω)
    (by fun_prop) (minkowski_chebyshev_uniform hω (sub_pos.mpr ht))
  rwa [integral_mul_div_eq_inv_mul] at hlim

/-- Vanishing of the diagonal double-count in the forced harmonic oscillator double sum. -/
theorem tendsto_forced_double_sum_diag_zero {t_a t_b ω : ℝ} (ht : t_a < t_b) (hω : 0 < ω)
    {J : ℝ → ℝ} (hJ : ContinuousOn J (Icc t_a t_b)) :
    Tendsto (fun N : ℕ ↦ let ε := (t_b - t_a) / (N : ℝ); let P := 2 - ω ^ 2 * ε ^ 2
        ∑ k : Fin (N - 1), (J (t_a + ((k.val : ℝ) + 1) * ε)) ^ 2 * ε ^ 2 *
          (ε * chebyshevDet (N - 1 - k.val) P) * (ε * chebyshevDet (k.val + 1) P))
      atTop (𝓝 0) :=
  tendsto_perturbed_diag_zero ht hJ (g := fun s ↦ Real.sin (ω * s) / ω)
    (by fun_prop) (minkowski_chebyshev_uniform hω (sub_pos.mpr ht))

/-- Strict lower-triangular double-sum continuum limit for the forced harmonic oscillator. -/
theorem tendsto_forced_double_sum {t_a t_b ω : ℝ} (ht : t_a < t_b) (hω : 0 < ω) {J : ℝ → ℝ}
    (hJ : ContinuousOn J (Icc t_a t_b)) :
    Tendsto (fun N : ℕ ↦ let ε := (t_b - t_a) / (N : ℝ); let P := 2 - ω ^ 2 * ε ^ 2
        ∑ l : Fin (N - 1), ∑ k ∈ Finset.univ.filter (· < l),
          J (t_a + ((l.val : ℝ) + 1) * ε) * J (t_a + ((k.val : ℝ) + 1) * ε) * ε ^ 2 *
            (ε * chebyshevDet (N - 1 - l.val) P) * (ε * chebyshevDet (k.val + 1) P))
      atTop (𝓝 ((1 / ω ^ 2) * ∫ t in t_a..t_b, J t * Real.sin (ω * (t_b - t)) *
        (∫ s in t_a..t, J s * Real.sin (ω * (s - t_a))))) := by
  have hlim := tendsto_perturbed_double_strict ht hJ (g := fun s ↦ Real.sin (ω * s) / ω)
    (by fun_prop) (minkowski_chebyshev_uniform hω (sub_pos.mpr ht))
  have heq : ∫ t in t_a..t_b, J t * (Real.sin (ω * (t_b - t)) / ω) *
        (∫ s in t_a..t, J s * (Real.sin (ω * (s - t_a)) / ω)) =
      (1 / ω ^ 2) * ∫ t in t_a..t_b, J t * Real.sin (ω * (t_b - t)) *
        (∫ s in t_a..t, J s * Real.sin (ω * (s - t_a))) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by rw [integral_mul_div_eq_inv_mul]; ring
  rwa [heq] at hlim

/-- Weak lower-triangular double-sum continuum limit (`k ≤ l`) for the forced harmonic
oscillator. -/
theorem tendsto_forced_double_sum_weak {t_a t_b ω : ℝ} (ht : t_a < t_b) (hω : 0 < ω) {J : ℝ → ℝ}
    (hJ : ContinuousOn J (Icc t_a t_b)) :
    Tendsto (fun N : ℕ ↦ let ε := (t_b - t_a) / (N : ℝ); let P := 2 - ω ^ 2 * ε ^ 2
        ∑ l : Fin (N - 1), ∑ k ∈ Finset.univ.filter (· ≤ l),
          J (t_a + ((l.val : ℝ) + 1) * ε) * J (t_a + ((k.val : ℝ) + 1) * ε) * ε ^ 2 *
            (ε * chebyshevDet (N - 1 - l.val) P) * (ε * chebyshevDet (k.val + 1) P))
      atTop (𝓝 ((1 / ω ^ 2) * ∫ t in t_a..t_b, J t * Real.sin (ω * (t_b - t)) *
        (∫ s in t_a..t, J s * Real.sin (ω * (s - t_a))))) := by
  have hsum := (tendsto_forced_double_sum ht hω hJ).add
    (tendsto_forced_double_sum_diag_zero ht hω hJ)
  rw [add_zero] at hsum; refine hsum.congr fun N ↦ ?_
  dsimp only; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hset : Finset.univ.filter (· ≤ l) = insert l (Finset.univ.filter (· < l)) := by
    ext k; simp [le_iff_lt_or_eq, or_comm]
  rw [hset, Finset.sum_insert (by simp), add_comm]; congr 1; ring

/-- Continuum complex exponent of the forced harmonic oscillator propagator `K_FH`. -/
noncomputable def forcedHarmonicExponent (m ω ħ t_a t_b x_a x_b : ℝ) (J : ℝ → ℝ) : ℂ :=
  let T := t_b - t_a
  (Complex.I * (m : ℂ) * (ω : ℂ) / (2 * (ħ : ℂ) * (Real.sin (ω * T) : ℂ))) *
    (((x_a ^ 2 + x_b ^ 2) * Real.cos (ω * T) - 2 * x_a * x_b +
        (2 * x_a / (m * ω)) * (∫ t in t_a..t_b, J t * Real.sin (ω * (t_b - t))) +
        (2 * x_b / (m * ω)) * (∫ t in t_a..t_b, J t * Real.sin (ω * (t - t_a))) -
        (2 / (m ^ 2 * ω ^ 2)) * (∫ t in t_a..t_b, J t * Real.sin (ω * (t_b - t)) *
          (∫ s in t_a..t, J s * Real.sin (ω * (s - t_a)))) : ℝ) : ℂ)

/-- Definitional expansion of `forcedHarmonicExponent`. -/
theorem forcedHarmonicExponent_def (m ω ħ t_a t_b x_a x_b : ℝ) (J : ℝ → ℝ) :
    forcedHarmonicExponent m ω ħ t_a t_b x_a x_b J =
      let T := t_b - t_a
      (Complex.I * (m : ℂ) * (ω : ℂ) / (2 * (ħ : ℂ) * (Real.sin (ω * T) : ℂ))) *
        (((x_a ^ 2 + x_b ^ 2) * Real.cos (ω * T) - 2 * x_a * x_b +
            (2 * x_a / (m * ω)) * (∫ t in t_a..t_b, J t * Real.sin (ω * (t_b - t))) +
            (2 * x_b / (m * ω)) * (∫ t in t_a..t_b, J t * Real.sin (ω * (t - t_a))) -
            (2 / (m ^ 2 * ω ^ 2)) * (∫ t in t_a..t_b, J t * Real.sin (ω * (t_b - t)) *
              (∫ s in t_a..t, J s * Real.sin (ω * (s - t_a)))) : ℝ) : ℂ) := by rfl

/-- Continuum propagator `K_FH` of the forced harmonic oscillator (Minkowski). -/
noncomputable def forcedHarmonicKernel (m ω ħ t_a t_b x_a x_b : ℝ) (J : ℝ → ℝ) : ℂ :=
  ((m : ℂ) * (ω : ℂ) /
      (2 * (Real.pi : ℂ) * Complex.I * (ħ : ℂ) * (Real.sin (ω * (t_b - t_a)) : ℂ))) ^ (1 / 2 : ℂ) *
    Complex.exp (forcedHarmonicExponent m ω ħ t_a t_b x_a x_b J)

/-- Definitional expansion of `forcedHarmonicKernel`. -/
theorem forcedHarmonicKernel_def (m ω ħ t_a t_b x_a x_b : ℝ) (J : ℝ → ℝ) :
    forcedHarmonicKernel m ω ħ t_a t_b x_a x_b J =
      ((m : ℂ) * (ω : ℂ) / (2 * (Real.pi : ℂ) * Complex.I * (ħ : ℂ) *
          (Real.sin (ω * (t_b - t_a)) : ℂ))) ^ (1 / 2 : ℂ) *
        Complex.exp (forcedHarmonicExponent m ω ħ t_a t_b x_a x_b J) := by rfl

/-- Discretized complex exponent of the forced harmonic oscillator propagator via
`Fᵀ A⁻¹ F` with `F = (2 ε² / m) • J + endpointLinearVec N x_a x_b`. -/
noncomputable def discreteForcedHarmonicExponent
    (N : ℕ) (m ω ħ t_a t_b x_a x_b : ℝ) (J : ℝ → ℝ) : ℂ :=
  let ε := (t_b - t_a) / (N : ℝ); let P := 2 - ω ^ 2 * ε ^ 2
  let F : Fin (N - 1) → ℝ :=
    (2 * ε ^ 2 / m) • (fun k : Fin (N - 1) ↦ J (t_a + ((k.val : ℝ) + 1) * ε)) +
      endpointLinearVec N x_a x_b
  ((m : ℂ) / (8 * Complex.I * (ħ : ℂ) * (ε : ℂ))) *
      ((dotProduct F ((tridiagActionMatrix (N - 1) P)⁻¹.mulVec F) : ℝ) : ℂ) +
    (Complex.I * (m : ℂ) / (2 * (ε : ℂ) * (ħ : ℂ))) *
      ((x_a ^ 2 + x_b ^ 2 - ω ^ 2 * x_b ^ 2 * ε ^ 2 : ℝ) : ℂ)

/-- Definitional expansion of `discreteForcedHarmonicExponent`. -/
theorem discreteForcedHarmonicExponent_def
    (N : ℕ) (m ω ħ t_a t_b x_a x_b : ℝ) (J : ℝ → ℝ) :
    discreteForcedHarmonicExponent N m ω ħ t_a t_b x_a x_b J =
      let ε := (t_b - t_a) / (N : ℝ); let P := 2 - ω ^ 2 * ε ^ 2
      let F : Fin (N - 1) → ℝ :=
        (2 * ε ^ 2 / m) • (fun k : Fin (N - 1) ↦ J (t_a + ((k.val : ℝ) + 1) * ε)) +
          endpointLinearVec N x_a x_b
      ((m : ℂ) / (8 * Complex.I * (ħ : ℂ) * (ε : ℂ))) *
          ((dotProduct F ((tridiagActionMatrix (N - 1) P)⁻¹.mulVec F) : ℝ) : ℂ) +
        (Complex.I * (m : ℂ) / (2 * (ε : ℂ) * (ħ : ℂ))) *
          ((x_a ^ 2 + x_b ^ 2 - ω ^ 2 * x_b ^ 2 * ε ^ 2 : ℝ) : ℂ) := by rfl

/-- Discretized propagator `K_FH^{(N)}` of the forced harmonic oscillator. -/
noncomputable def discreteForcedHarmonicKernel
    (N : ℕ) (m ω ħ t_a t_b x_a x_b : ℝ) (J : ℝ → ℝ) : ℂ :=
  let ε := (t_b - t_a) / (N : ℝ); let P := 2 - ω ^ 2 * ε ^ 2
  ((m : ℂ) / (2 * (Real.pi : ℂ) * Complex.I * (ħ : ℂ) * ((ε * chebyshevDet N P : ℝ) : ℂ))) ^
      (1 / 2 : ℂ) *
    Complex.exp (discreteForcedHarmonicExponent N m ω ħ t_a t_b x_a x_b J)

/-- Definitional expansion of `discreteForcedHarmonicKernel`. -/
theorem discreteForcedHarmonicKernel_def
    (N : ℕ) (m ω ħ t_a t_b x_a x_b : ℝ) (J : ℝ → ℝ) :
    discreteForcedHarmonicKernel N m ω ħ t_a t_b x_a x_b J =
      let ε := (t_b - t_a) / (N : ℝ); let P := 2 - ω ^ 2 * ε ^ 2
      ((m : ℂ) / (2 * (Real.pi : ℂ) * Complex.I * (ħ : ℂ) * ((ε * chebyshevDet N P : ℝ) : ℂ))) ^
          (1 / 2 : ℂ) *
        Complex.exp (discreteForcedHarmonicExponent N m ω ħ t_a t_b x_a x_b J) := by rfl

/-- Continuum limit of the exact discrete forced harmonic oscillator exponent to
`forcedHarmonicExponent`. -/
theorem tendsto_discreteForcedHarmonicExponent {m ω ħ t_a t_b : ℝ} (hm : 0 < m) (hω : 0 < ω)
    (hħ : 0 < ħ) (ht : t_a < t_b) (hsin : Real.sin (ω * (t_b - t_a)) ≠ 0) (x_a x_b : ℝ)
    {J : ℝ → ℝ} (hJ : ContinuousOn J (Icc t_a t_b)) :
    Tendsto (fun N : ℕ ↦ discreteForcedHarmonicExponent N m ω ħ t_a t_b x_a x_b J)
      atTop (𝓝 (forcedHarmonicExponent m ω ħ t_a t_b x_a x_b J)) := by
  have hT : 0 < t_b - t_a := sub_pos.mpr ht
  have hq := tendsto_forced_quadForm_limit ht hm hω (P := fun N ↦ 2 - ω ^ 2 * ((t_b - t_a) / N) ^ 2)
    (g := fun s ↦ Real.sin (ω * s)) hsin 1 (by norm_num) (by fun_prop) hJ
    (tendsto_step_mul_chebyshevDet_minkowski hω hT) (tendsto_chebyshevDet_sub_pred_minkowski hω hT)
    (minkowski_chebyshev_uniform hω hT) x_a x_b
  have hcoe := ((Complex.continuous_ofReal.tendsto _).comp (hq.sub
    (((tendsto_const_nhds (x := t_b - t_a)).div_atTop tendsto_natCast_atTop_atTop).const_mul
      (ω ^ 2 * x_b ^ 2)))).const_mul (Complex.I * (m : ℂ) / (2 * (ħ : ℂ)))
  have hħc : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ.ne'
  have hsinc : (Real.sin (ω * (t_b - t_a)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  rw [show (Complex.I * (m : ℂ) / (2 * (ħ : ℂ))) * ((((ω / Real.sin (ω * (t_b - t_a))) *
        ((x_a ^ 2 + x_b ^ 2) * Real.cos (ω * (t_b - t_a)) - 2 * x_a * x_b +
          1 * (2 * x_a / (m * ω)) * (∫ t in t_a..t_b, J t * Real.sin (ω * (t_b - t))) +
          1 * (2 * x_b / (m * ω)) * (∫ t in t_a..t_b, J t * Real.sin (ω * (t - t_a))) -
          (2 / (m ^ 2 * ω ^ 2)) * (∫ t in t_a..t_b, J t * Real.sin (ω * (t_b - t)) *
            (∫ s in t_a..t, J s * Real.sin (ω * (s - t_a)))))) - ω ^ 2 * x_b ^ 2 * 0 : ℝ) : ℂ) =
      forcedHarmonicExponent m ω ħ t_a t_b x_a x_b J by
    rw [forcedHarmonicExponent_def]; simp only [mul_zero, sub_zero, one_mul, Complex.ofReal_mul,
      Complex.ofReal_div]; field_simp [hħc, hsinc]] at hcoe
  refine hcoe.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  set ε : ℝ := (t_b - t_a) / (N : ℝ)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (div_pos hT hNpos).ne'
  rw [discreteForcedHarmonicExponent_def]; simp only [Function.comp_apply, one_mul]
  set F : Fin (N - 1) → ℝ :=
    (2 * ε ^ 2 / m) • (fun k : Fin (N - 1) ↦ J (t_a + ((k.val : ℝ) + 1) * ε)) +
      endpointLinearVec N x_a x_b
  set Qval : ℝ := dotProduct F ((tridiagActionMatrix (N - 1) (2 - ω ^ 2 * ε ^ 2))⁻¹.mulVec F)
  change (Complex.I * (m : ℂ) / (2 * (ħ : ℂ))) *
      (((x_a ^ 2 + x_b ^ 2) / ε - Qval / (4 * ε) - ω ^ 2 * x_b ^ 2 * ε : ℝ) : ℂ) =
    ((m : ℂ) / (8 * Complex.I * (ħ : ℂ) * (ε : ℂ))) * (Qval : ℂ) +
      (Complex.I * (m : ℂ) / (2 * (ε : ℂ) * (ħ : ℂ))) *
        ((x_a ^ 2 + x_b ^ 2 - ω ^ 2 * x_b ^ 2 * ε ^ 2 : ℝ) : ℂ)
  push_cast; field_simp [hħc, hεc, Complex.I_ne_zero]; ring_nf; simp [Complex.I_sq]

/-- Continuum limit of the discrete forced harmonic oscillator propagator `K_FH^{(N)}` to `K_FH`. -/
theorem tendsto_discreteForcedHarmonicKernel {m ω ħ t_a t_b : ℝ} (hm : 0 < m) (hω : 0 < ω)
    (hħ : 0 < ħ) (ht : t_a < t_b) (hsin : Real.sin (ω * (t_b - t_a)) ≠ 0) (x_a x_b : ℝ)
    {J : ℝ → ℝ} (hJ : ContinuousOn J (Icc t_a t_b)) :
    Tendsto (fun N : ℕ ↦ discreteForcedHarmonicKernel N m ω ħ t_a t_b x_a x_b J)
      atTop (𝓝 (forcedHarmonicKernel m ω ħ t_a t_b x_a x_b J)) :=
  ((tendsto_minkowski_prefactor hm hω hħ (sub_pos.mpr ht) hsin).mul
    ((Complex.continuous_exp.tendsto _).comp
      (tendsto_discreteForcedHarmonicExponent hm hω hħ ht hsin x_a x_b hJ))).congr fun N ↦
    (discreteForcedHarmonicKernel_def N m ω ħ t_a t_b x_a x_b J).symm

/-- Setting the external source `J = 0` reduces `forcedHarmonicKernel` to `harmonicKernel`. -/
theorem forcedHarmonicKernel_zero_source (m ω ħ t_a t_b x_a x_b : ℝ) :
    forcedHarmonicKernel m ω ħ t_a t_b x_a x_b 0 =
      harmonicKernel m ω ħ (t_b - t_a) x_a x_b := by
  simp [forcedHarmonicKernel_def, forcedHarmonicExponent_def, harmonicKernel_def,
    harmonicExponent_def]

/-! ### Part 3: Euclidean Path Integral, Continuum Limit, and Wick Rotation -/

/-- Continuum Euclidean harmonic oscillator propagator `K_{H_E}`. -/
noncomputable def euclideanHarmonicKernel (m ω ħ 𝒯 x_a x_b : ℝ) : ℝ :=
  Real.sqrt (m * ω / (2 * Real.pi * ħ * Real.sinh (ω * 𝒯))) *
    Real.exp ((-m * ω / (2 * ħ * Real.sinh (ω * 𝒯))) *
      ((x_a ^ 2 + x_b ^ 2) * Real.cosh (ω * 𝒯) - 2 * x_a * x_b))

/-- Definitional expansion of `euclideanHarmonicKernel`. -/
theorem euclideanHarmonicKernel_def (m ω ħ 𝒯 x_a x_b : ℝ) :
    euclideanHarmonicKernel m ω ħ 𝒯 x_a x_b =
      Real.sqrt (m * ω / (2 * Real.pi * ħ * Real.sinh (ω * 𝒯))) *
        Real.exp ((-m * ω / (2 * ħ * Real.sinh (ω * 𝒯))) *
          ((x_a ^ 2 + x_b ^ 2) * Real.cosh (ω * 𝒯) - 2 * x_a * x_b)) := by rfl

/-- Continuum Euclidean exponent of the forced harmonic oscillator propagator `K_{FH_E}`. -/
noncomputable def euclideanForcedExponent (m ω ħ τ_a τ_b x_a x_b : ℝ) (J : ℝ → ℝ) : ℝ :=
  let 𝒯 := τ_b - τ_a
  (-m * ω / (2 * ħ * Real.sinh (ω * 𝒯))) *
    ((x_a ^ 2 + x_b ^ 2) * Real.cosh (ω * 𝒯) - 2 * x_a * x_b -
      (2 * x_a / (m * ω)) * (∫ τ in τ_a..τ_b, J τ * Real.sinh (ω * (τ_b - τ))) -
      (2 * x_b / (m * ω)) * (∫ τ in τ_a..τ_b, J τ * Real.sinh (ω * (τ - τ_a))) -
      (2 / (m ^ 2 * ω ^ 2)) *
        (∫ τ in τ_a..τ_b, J τ * Real.sinh (ω * (τ_b - τ)) *
          (∫ σ in τ_a..τ, J σ * Real.sinh (ω * (σ - τ_a)))))

/-- Definitional expansion of `euclideanForcedExponent`. -/
theorem euclideanForcedExponent_def (m ω ħ τ_a τ_b x_a x_b : ℝ) (J : ℝ → ℝ) :
    euclideanForcedExponent m ω ħ τ_a τ_b x_a x_b J =
      let 𝒯 := τ_b - τ_a
      (-m * ω / (2 * ħ * Real.sinh (ω * 𝒯))) *
        ((x_a ^ 2 + x_b ^ 2) * Real.cosh (ω * 𝒯) - 2 * x_a * x_b -
          (2 * x_a / (m * ω)) * (∫ τ in τ_a..τ_b, J τ * Real.sinh (ω * (τ_b - τ))) -
          (2 * x_b / (m * ω)) * (∫ τ in τ_a..τ_b, J τ * Real.sinh (ω * (τ - τ_a))) -
          (2 / (m ^ 2 * ω ^ 2)) *
            (∫ τ in τ_a..τ_b, J τ * Real.sinh (ω * (τ_b - τ)) *
              (∫ σ in τ_a..τ, J σ * Real.sinh (ω * (σ - τ_a))))) := by rfl

/-- Continuum Euclidean forced harmonic oscillator propagator `K_{FH_E}`. -/
noncomputable def euclideanForcedHarmonicKernel (m ω ħ τ_a τ_b x_a x_b : ℝ) (J : ℝ → ℝ) : ℝ :=
  Real.sqrt (m * ω / (2 * Real.pi * ħ * Real.sinh (ω * (τ_b - τ_a)))) *
    Real.exp (euclideanForcedExponent m ω ħ τ_a τ_b x_a x_b J)

/-- Definitional expansion of `euclideanForcedHarmonicKernel`. -/
theorem euclideanForcedHarmonicKernel_def (m ω ħ τ_a τ_b x_a x_b : ℝ) (J : ℝ → ℝ) :
    euclideanForcedHarmonicKernel m ω ħ τ_a τ_b x_a x_b J =
      Real.sqrt (m * ω / (2 * Real.pi * ħ * Real.sinh (ω * (τ_b - τ_a)))) *
        Real.exp (euclideanForcedExponent m ω ħ τ_a τ_b x_a x_b J) := by rfl

/-- Setting `J = 0` reduces `euclideanForcedHarmonicKernel` to `euclideanHarmonicKernel`. -/
theorem euclideanForcedHarmonicKernel_zero_source (m ω ħ τ_a τ_b x_a x_b : ℝ) :
    euclideanForcedHarmonicKernel m ω ħ τ_a τ_b x_a x_b 0 =
      euclideanHarmonicKernel m ω ħ (τ_b - τ_a) x_a x_b := by
  simp [euclideanForcedHarmonicKernel_def, euclideanForcedExponent_def,
    euclideanHarmonicKernel_def]

/-- Discretized `(N - 1)`-dimensional Euclidean path integral for the forced harmonic
oscillator on `[τ_a, τ_b]` with step size `ε = (τ_b - τ_a) / N`. -/
noncomputable def discretizedEuclideanForcedKernel
    (N : ℕ) (m ω ħ τ_a τ_b x_a x_b : ℝ) (J : ℝ → ℝ) : ℝ :=
  let ε := (τ_b - τ_a) / (N : ℝ)
  (m / (2 * Real.pi * ħ * ε)) ^ ((N : ℝ) / 2) *
    Real.exp (-(m / (2 * ε * ħ)) * (x_a ^ 2 + x_b ^ 2 + ω ^ 2 * x_b ^ 2 * ε ^ 2)) *
    ∫ x : Fin (N - 1) → ℝ,
      Real.exp (-(m / (2 * ε * ħ)) *
        (x ⬝ᵥ tridiagActionMatrix (N - 1) (2 + ω ^ 2 * ε ^ 2) *ᵥ x +
          endpointLinearVec N x_a x_b ⬝ᵥ x) +
        (ε / ħ) * ∑ k : Fin (N - 1), J (τ_a + ((k.val : ℝ) + 1) * ε) * x k)

/-- Definitional expansion of `discretizedEuclideanForcedKernel`. -/
theorem discretizedEuclideanForcedKernel_def
    (N : ℕ) (m ω ħ τ_a τ_b x_a x_b : ℝ) (J : ℝ → ℝ) :
    discretizedEuclideanForcedKernel N m ω ħ τ_a τ_b x_a x_b J =
      let ε := (τ_b - τ_a) / (N : ℝ)
      (m / (2 * Real.pi * ħ * ε)) ^ ((N : ℝ) / 2) *
        Real.exp (-(m / (2 * ε * ħ)) * (x_a ^ 2 + x_b ^ 2 + ω ^ 2 * x_b ^ 2 * ε ^ 2)) *
        ∫ x : Fin (N - 1) → ℝ,
          Real.exp (-(m / (2 * ε * ħ)) *
            (x ⬝ᵥ tridiagActionMatrix (N - 1) (2 + ω ^ 2 * ε ^ 2) *ᵥ x +
              endpointLinearVec N x_a x_b ⬝ᵥ x) +
            (ε / ħ) * ∑ k : Fin (N - 1), J (τ_a + ((k.val : ℝ) + 1) * ε) * x k) := by rfl

private lemma inner_toEuclideanLin_eq_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (x y : EuclideanSpace ℝ ι) :
    inner ℝ x (M.toEuclideanLin y) = dotProduct x.ofLp (M.mulVec y.ofLp) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma discretizedEuclideanForcedKernel_quadForm_eq {N : ℕ} (hN : 2 ≤ N)
    {m ħ τ_a τ_b : ℝ} (hm : 0 < m) (hħ : 0 < ħ) (hτ : τ_a < τ_b)
    (ω x_a x_b : ℝ) (J : ℝ → ℝ) :
    let ε := (τ_b - τ_a) / (N : ℝ); let P := 2 + ω ^ 2 * ε ^ 2
    let Jv : Fin (N - 1) → ℝ := fun k ↦ -J (τ_a + ((k.val : ℝ) + 1) * ε)
    let F : Fin (N - 1) → ℝ := (2 * ε ^ 2 / m) • Jv + endpointLinearVec N x_a x_b
    discretizedEuclideanForcedKernel N m ω ħ τ_a τ_b x_a x_b J =
      Real.sqrt (m / (2 * Real.pi * ħ * (ε * chebyshevDet N P))) *
        Real.exp (-(m / (2 * ħ)) * ((x_a ^ 2 + x_b ^ 2) / ε -
          dotProduct F ((tridiagActionMatrix (N - 1) P)⁻¹.mulVec F) / (4 * ε) +
          ω ^ 2 * x_b ^ 2 * ε)) := by
  intro ε P Jv F
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hεpos : 0 < ε := div_pos (sub_pos.mpr hτ) hNpos
  have hP2 : 2 ≤ P := by dsimp only [P]; nlinarith
  set c : ℝ := m / (ε * ħ); have hcpos : 0 < c := by positivity
  set A : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ := tridiagActionMatrix (N - 1) P
  set B : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ := c • A
  have hA : A.PosDef := posDef_tridiagActionMatrix_of_two_le hN hP2
  have hB : B.PosDef := by
    have hA' := Matrix.posDef_iff_dotProduct_mulVec.mp hA
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by change (c • A)ᴴ = c • A; rw [Matrix.conjTranspose_smul, star_trivial, hA'.1],
      fun x hx ↦ ?_⟩
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]; exact mul_pos hcpos (hA'.2 hx)
  have hDpos : 0 < chebyshevDet N P := chebyshevDet_pos_of_two_le (by omega) hP2
  have hBinv : B⁻¹ = c⁻¹ • A⁻¹ := Matrix.inv_eq_right_inv (by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hcpos.ne', one_smul,
      Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA.det_pos.ne')])
  set b_vec : Fin (N - 1) → ℝ := -(m / (2 * ε * ħ)) • F
  set b : EuclideanSpace ℝ (Fin (N - 1)) := WithLp.toLp 2 b_vec
  have hint_eq :
      (∫ x : Fin (N - 1) → ℝ,
          Real.exp (-(m / (2 * ε * ħ)) * (x ⬝ᵥ A *ᵥ x + endpointLinearVec N x_a x_b ⬝ᵥ x) +
            (ε / ħ) * ∑ k : Fin (N - 1), J (τ_a + ((k.val : ℝ) + 1) * ε) * x k)) =
        ∫ x : EuclideanSpace ℝ (Fin (N - 1)),
          Real.exp (-(1 / 2) * inner ℝ x (B.toEuclideanLin x) + inner ℝ b x) := by
    rw [← (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
      (ι := Fin (N - 1))).integral_comp']
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only; congr 1
    have hof : (MeasurableEquiv.toLp 2 (Fin (N - 1) → ℝ)).symm x = x.ofLp := rfl
    rw [hof, inner_toEuclideanLin_eq_dotProduct, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      show inner ℝ b x = -(m / (2 * ε * ħ)) * dotProduct (endpointLinearVec N x_a x_b) x.ofLp +
          (ε / ħ) * ∑ k : Fin (N - 1), J (τ_a + ((k.val : ℝ) + 1) * ε) * x.ofLp k by
        simp only [b, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct,
          Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [b_vec, F, Jv, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
        field_simp [hm.ne', hεpos.ne', hħ.ne']; ring]
    dsimp only [c]; field_simp [hεpos.ne', hħ.ne']; ring
  rw [discretizedEuclideanForcedKernel_def]; dsimp only
  rw [hint_eq, integral_exp_neg_half_quadForm_add hB b, Fintype.card_fin,
    Matrix.det_smul, Fintype.card_fin, det_tridiagActionMatrix N (by omega) P,
    show (1 / 2) * inner ℝ b (B⁻¹.toEuclideanLin b) =
        (m / (8 * ε * ħ)) * dotProduct F (A⁻¹.mulVec F) by
      rw [inner_toEuclideanLin_eq_dotProduct, hBinv]
      simp only [b, b_vec, Matrix.mulVec_smul, Matrix.smul_mulVec, dotProduct_smul, smul_dotProduct,
        smul_eq_mul]; dsimp only [c]; field_simp [hm.ne', hεpos.ne', hħ.ne']; ring,
    mul_mul_mul_comm, ← Real.exp_add]
  congr 1
  · set a : ℝ := m / (2 * Real.pi * ħ * ε); have ha : 0 < a := by positivity
    rw [show a ^ ((N : ℝ) / 2) = Real.sqrt (a ^ N) by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ha.le, mul_one_div],
      ← Real.sqrt_mul (by positivity)]
    congr 1
    have hN1 : a ^ N = a ^ (N - 1) * a := by
      conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ]
    rw [show a ^ N * ((2 * Real.pi) ^ (N - 1) / (c ^ (N - 1) * chebyshevDet N P)) =
        ((a * (2 * Real.pi)) ^ (N - 1) * a) / (c ^ (N - 1) * chebyshevDet N P) by
      rw [hN1, mul_pow]; ring, show a * (2 * Real.pi) = c by
      dsimp only [a, c]; field_simp [Real.pi_pos.ne', hħ.ne', hεpos.ne']]
    dsimp only [a]; field_simp [Real.pi_pos.ne', hħ.ne', hεpos.ne', hDpos.ne', hcpos.ne']
  · congr 1; rw [show (τ_b - τ_a) / (N : ℝ) = ε from rfl]
    clear_value ε F A; field_simp [hεpos.ne', hħ.ne']; ring

/-- Exact closed-form evaluation of the `(N - 1)`-dimensional discretized Euclidean forced
harmonic oscillator path integral via `integral_exp_neg_half_quadForm_add`,
`posDef_tridiagActionMatrix_of_two_le`, `det_tridiagActionMatrix`, and `forced_quadForm_exact`. -/
theorem discretizedEuclideanForcedKernel_eq {N : ℕ} (hN : 2 ≤ N)
    {m ω ħ τ_a τ_b : ℝ} (hm : 0 < m) (hω : 0 < ω) (hħ : 0 < ħ) (hτ : τ_a < τ_b)
    (x_a x_b : ℝ) (J : ℝ → ℝ) :
    let ε := (τ_b - τ_a) / (N : ℝ); let P := 2 + ω ^ 2 * ε ^ 2
    let Jv : Fin (N - 1) → ℝ := fun k ↦ J (τ_a + ((k.val : ℝ) + 1) * ε)
    discretizedEuclideanForcedKernel N m ω ħ τ_a τ_b x_a x_b J =
      Real.sqrt (m / (2 * Real.pi * ħ * (ε * chebyshevDet N P))) *
        Real.exp (-(m / (2 * ħ)) *
          (((x_a ^ 2 + x_b ^ 2) * (chebyshevDet N P - chebyshevDet (N - 1) P) - 2 * x_a * x_b -
            (2 * x_a / m) * ∑ k : Fin (N - 1), Jv k * ε * (ε * chebyshevDet (N - 1 - k.val) P) -
            (2 * x_b / m) * ∑ k : Fin (N - 1), Jv k * ε * (ε * chebyshevDet (k.val + 1) P) -
            (1 / m ^ 2) *
              (2 * (∑ l : Fin (N - 1), ∑ k ∈ Finset.univ.filter (· < l), Jv l * Jv k * ε ^ 2 *
                  (ε * chebyshevDet (N - 1 - l.val) P) * (ε * chebyshevDet (k.val + 1) P)) +
                ∑ l : Fin (N - 1), (Jv l) ^ 2 * ε ^ 2 * (ε * chebyshevDet (N - 1 - l.val) P) *
                  (ε * chebyshevDet (l.val + 1) P))) / (ε * chebyshevDet N P) +
            ω ^ 2 * x_b ^ 2 * ε)) := by
  intro ε P Jv
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hεpos : 0 < ε := div_pos (sub_pos.mpr hτ) hNpos
  have hPgt : 2 < P := by dsimp only [P]; linarith [mul_pos (pow_pos hω 2) (pow_pos hεpos 2)]
  have hDpos : 0 < chebyshevDet N P := chebyshevDet_pos_of_two_le (by omega) hPgt.le
  rw [discretizedEuclideanForcedKernel_quadForm_eq hN hm hħ hτ ω x_a x_b J,
    forced_quadForm_scaled_eq hN hDpos.ne' hm.ne' hεpos.ne' x_a x_b (fun k ↦ -Jv k)]
  congr 4; simp only [neg_mul, mul_neg, neg_neg, neg_sq, Finset.sum_neg_distrib]; ring

private lemma euclidean_angle_identities {ω 𝒯 : ℝ} {N : ℕ} (hN : 1 ≤ N) :
    let u := ω * 𝒯 / (2 * (N : ℝ)); let φ := 2 * Real.arsinh u
    2 * Real.cosh φ = 2 + ω ^ 2 * (𝒯 / (N : ℝ)) ^ 2 ∧
      Real.sinh φ = 2 * u * Real.cosh (Real.arsinh u) ∧ Real.cosh φ - 1 = 2 * u ^ 2 := by
  intro u φ; have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  refine ⟨?_, by dsimp only [φ]; rw [Real.sinh_two_mul, Real.sinh_arsinh],
    by dsimp only [φ]; rw [Real.cosh_two_mul, Real.cosh_sq', Real.sinh_arsinh]; ring⟩
  dsimp only [φ]; rw [Real.cosh_two_mul, Real.cosh_sq', Real.sinh_arsinh]
  dsimp only [u]; field_simp [hNpos.ne']; ring

private lemma tendsto_cosh_arsinh_div {c : ℝ} (hc : 0 < c) :
    Tendsto (fun N : ℕ ↦ Real.cosh (Real.arsinh (c / (2 * (N : ℝ))))) atTop (𝓝 1) := by
  have h := ((Real.continuous_cosh.comp Real.continuous_arsinh).tendsto 0).comp
    (tendsto_nhdsWithin_iff.mp (tendsto_const_div_two_mul_nat_nhdsNE hc)).1
  rw [Function.comp_apply, Real.arsinh_zero, Real.cosh_zero] at h; exact h

private lemma euclidean_chebyshev_uniform {ω 𝒯 : ℝ} (hω : 0 < ω) (h𝒯 : 0 < 𝒯) :
    ∀ η > 0, ∀ᶠ N : ℕ in atTop, ∀ k : ℕ, k ≤ N →
      |(𝒯 / (N : ℝ)) * chebyshevDet k (2 + ω ^ 2 * (𝒯 / (N : ℝ)) ^ 2) -
        Real.sinh (ω * ((k : ℝ) * (𝒯 / (N : ℝ)))) / ω| ≤ η := by
  refine chebyshev_uniform_of_angle hω h𝒯 Real.continuous_sinh tendsto_arsinh_div_atZero
    (c_fn := fun t ↦ Real.cosh (Real.arsinh t)) (tendsto_cosh_arsinh_div (mul_pos hω h𝒯)) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN k
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  obtain ⟨hP, hsinhφ, _⟩ := euclidean_angle_identities (ω := ω) (𝒯 := 𝒯) hN
  have hcosh_pos := Real.cosh_pos (Real.arsinh (ω * 𝒯 / (2 * (N : ℝ))))
  have hD := chebyshevDet_two_mul_cosh k (2 * Real.arsinh (ω * 𝒯 / (2 * (N : ℝ))))
  rw [hP] at hD; rw [eq_div_of_mul_eq (by rw [hsinhφ]; positivity) hD, hsinhφ]
  field_simp [hNpos.ne', hω.ne', hcosh_pos.ne']

/-- Euclidean Chebyshev determinant continuum limit:
`(𝒯 / N) * chebyshevDet N (2 + ω² (𝒯 / N)²) → sinh(ω 𝒯) / ω`. -/
theorem tendsto_step_mul_chebyshevDet_euclidean {ω 𝒯 : ℝ} (hω : 0 < ω) (h𝒯 : 0 < 𝒯) :
    Tendsto (fun N : ℕ ↦ (𝒯 / (N : ℝ)) * chebyshevDet N (2 + ω ^ 2 * (𝒯 / (N : ℝ)) ^ 2))
      atTop (𝓝 (Real.sinh (ω * 𝒯) / ω)) :=
  tendsto_step_mul_of_uniform (euclidean_chebyshev_uniform hω h𝒯)

/-- Euclidean Chebyshev determinant difference limit:
`D(N) - D(N - 1) → cosh(ω 𝒯)` for `P_{E,N} = 2 + ω² (𝒯 / N)²`. -/
theorem tendsto_chebyshevDet_sub_pred_euclidean {ω 𝒯 : ℝ} (hω : 0 < ω) (h𝒯 : 0 < 𝒯) :
    Tendsto (fun N : ℕ ↦ chebyshevDet N (2 + ω ^ 2 * (𝒯 / (N : ℝ)) ^ 2) -
        chebyshevDet (N - 1) (2 + ω ^ 2 * (𝒯 / (N : ℝ)) ^ 2))
      atTop (𝓝 (Real.cosh (ω * 𝒯))) := by
  set u : ℕ → ℝ := fun N ↦ ω * 𝒯 / (2 * (N : ℝ))
  have hu_zero := (tendsto_nhdsWithin_iff.mp (tendsto_const_div_two_mul_nat_nhdsNE
    (mul_pos hω h𝒯))).1
  have hNφ := tendsto_nat_mul_two_angle hω h𝒯 tendsto_arsinh_div_atZero
  have htarget : Tendsto (fun N : ℕ ↦ Real.cosh ((N : ℝ) * (2 * Real.arsinh (u N))) -
      Real.sinh ((N : ℝ) * (2 * Real.arsinh (u N))) * (u N / Real.cosh (Real.arsinh (u N))))
      atTop (𝓝 (Real.cosh (ω * 𝒯))) := by
    simpa using ((Real.continuous_cosh.tendsto _).comp hNφ).sub
      (((Real.continuous_sinh.tendsto _).comp hNφ).mul
        (hu_zero.div (tendsto_cosh_arsinh_div (mul_pos hω h𝒯)) one_ne_zero))
  refine htarget.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hu_pos : 0 < u N := by dsimp only [u]; positivity
  obtain ⟨hP, hsinhφ, hsub1⟩ := euclidean_angle_identities (ω := ω) (𝒯 := 𝒯) hN
  set φ := 2 * Real.arsinh (u N)
  have hcosh_pos := Real.cosh_pos (Real.arsinh (u N))
  have hsinhφ_pos : 0 < Real.sinh φ := by rw [hsinhφ]; positivity
  rw [← hP, eq_div_of_mul_eq hsinhφ_pos.ne' (chebyshevDet_two_mul_cosh N φ),
    eq_div_of_mul_eq hsinhφ_pos.ne' (chebyshevDet_two_mul_cosh (N - 1) φ),
    show ((N - 1 : ℕ) : ℝ) * φ = (N : ℝ) * φ - φ by rw [Nat.cast_sub hN, Nat.cast_one]; ring,
    Real.sinh_sub, show Real.sinh ((N : ℝ) * φ) / Real.sinh φ -
      (Real.sinh ((N : ℝ) * φ) * Real.cosh φ - Real.cosh ((N : ℝ) * φ) * Real.sinh φ) /
        Real.sinh φ = Real.cosh ((N : ℝ) * φ) -
      Real.sinh ((N : ℝ) * φ) * ((Real.cosh φ - 1) / Real.sinh φ) by
        field_simp [hsinhφ_pos.ne']; ring, hsub1, hsinhφ]
  congr 2; dsimp only [u]; field_simp [hu_pos.ne', hcosh_pos.ne']

/-- Continuum limit of the `(N - 1)`-dimensional discretized Euclidean forced harmonic oscillator
path integral `discretizedEuclideanForcedKernel` to `euclideanForcedHarmonicKernel`. -/
theorem tendsto_discretizedEuclideanForcedKernel {m ω ħ τ_a τ_b : ℝ} (hm : 0 < m) (hω : 0 < ω)
    (hħ : 0 < ħ) (hτ : τ_a < τ_b) (x_a x_b : ℝ) {J : ℝ → ℝ}
    (hJ : ContinuousOn J (Icc τ_a τ_b)) :
    Tendsto (fun N : ℕ ↦ discretizedEuclideanForcedKernel N m ω ħ τ_a τ_b x_a x_b J)
      atTop (𝓝 (euclideanForcedHarmonicKernel m ω ħ τ_a τ_b x_a x_b J)) := by
  have h𝒯 : 0 < τ_b - τ_a := sub_pos.mpr hτ
  have hsinh_pos : 0 < Real.sinh (ω * (τ_b - τ_a)) := Real.sinh_pos_iff.mpr (mul_pos hω h𝒯)
  have hstep := tendsto_step_mul_chebyshevDet_euclidean hω h𝒯
  have hpref := ((tendsto_const_nhds (x := m)).div (hstep.const_mul (2 * Real.pi * ħ))
    (mul_ne_zero (by positivity) (div_ne_zero hsinh_pos.ne' hω.ne'))).sqrt
  rw [show m / (2 * Real.pi * ħ * (Real.sinh (ω * (τ_b - τ_a)) / ω)) =
    m * ω / (2 * Real.pi * ħ * Real.sinh (ω * (τ_b - τ_a))) by
      field_simp [Real.pi_pos.ne', hħ.ne', hω.ne', hsinh_pos.ne']] at hpref
  have hexp_arg := ((tendsto_forced_quadForm_limit hτ hm hω
      (P := fun N ↦ 2 + ω ^ 2 * ((τ_b - τ_a) / N) ^ 2) (g := fun s ↦ Real.sinh (ω * s))
      hsinh_pos.ne' (-1) (by norm_num) (by fun_prop) hJ hstep
      (tendsto_chebyshevDet_sub_pred_euclidean hω h𝒯) (euclidean_chebyshev_uniform hω h𝒯) x_a x_b
    ).add (((tendsto_const_nhds (x := τ_b - τ_a)).div_atTop tendsto_natCast_atTop_atTop).const_mul
      (ω ^ 2 * x_b ^ 2))).const_mul (-(m / (2 * ħ)))
  rw [show -(m / (2 * ħ)) * ((ω / Real.sinh (ω * (τ_b - τ_a))) *
          ((x_a ^ 2 + x_b ^ 2) * Real.cosh (ω * (τ_b - τ_a)) - 2 * x_a * x_b +
            (-1) * (2 * x_a / (m * ω)) * (∫ τ in τ_a..τ_b, J τ * Real.sinh (ω * (τ_b - τ))) +
            (-1) * (2 * x_b / (m * ω)) * (∫ τ in τ_a..τ_b, J τ * Real.sinh (ω * (τ - τ_a))) -
            (2 / (m ^ 2 * ω ^ 2)) * (∫ τ in τ_a..τ_b, J τ * Real.sinh (ω * (τ_b - τ)) *
              (∫ σ in τ_a..τ, J σ * Real.sinh (ω * (σ - τ_a))))) + ω ^ 2 * x_b ^ 2 * 0) =
        euclideanForcedExponent m ω ħ τ_a τ_b x_a x_b J by
    rw [euclideanForcedExponent_def]; field_simp [hħ.ne', hsinh_pos.ne']; ring] at hexp_arg
  refine (hpref.mul ((Real.continuous_exp.tendsto _).comp hexp_arg)).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with N hN
  simpa [Function.comp_apply, neg_one_mul] using
    (discretizedEuclideanForcedKernel_quadForm_eq hN hm hħ hτ ω x_a x_b J).symm

/-- Analytic continuation of the forced harmonic oscillator exponent along the complex time ray
`t(u) = α * u` (`T_c = α * (u_b - u_a)`, `dt = α du`). -/
noncomputable def forcedHarmonicExponentComplex
    (α : ℂ) (m ω ħ u_a u_b x_a x_b : ℝ) (J : ℝ → ℝ) : ℂ :=
  let T_c : ℂ := α * ((u_b - u_a : ℝ) : ℂ)
  (Complex.I * (m : ℂ) * (ω : ℂ) / (2 * (ħ : ℂ) * Complex.sin ((ω : ℂ) * T_c))) *
    ((((x_a ^ 2 + x_b ^ 2 : ℝ) : ℂ) * Complex.cos ((ω : ℂ) * T_c) - ((2 * x_a * x_b : ℝ) : ℂ)) +
      ((2 * x_a / (m * ω) : ℝ) : ℂ) *
        (∫ u in u_a..u_b, (J u : ℂ) * Complex.sin ((ω : ℂ) * (α * ((u_b - u : ℝ) : ℂ))) * α) +
      ((2 * x_b / (m * ω) : ℝ) : ℂ) *
        (∫ u in u_a..u_b, (J u : ℂ) * Complex.sin ((ω : ℂ) * (α * ((u - u_a : ℝ) : ℂ))) * α) -
      ((2 / (m ^ 2 * ω ^ 2) : ℝ) : ℂ) * (∫ u in u_a..u_b,
        (J u : ℂ) * Complex.sin ((ω : ℂ) * (α * ((u_b - u : ℝ) : ℂ))) *
        (∫ v in u_a..u, (J v : ℂ) * Complex.sin ((ω : ℂ) * (α * ((v - u_a : ℝ) : ℂ))) * α) * α))

/-- Definitional expansion of `forcedHarmonicExponentComplex`. -/
theorem forcedHarmonicExponentComplex_def (α : ℂ) (m ω ħ u_a u_b x_a x_b : ℝ) (J : ℝ → ℝ) :
    forcedHarmonicExponentComplex α m ω ħ u_a u_b x_a x_b J =
      let T_c : ℂ := α * ((u_b - u_a : ℝ) : ℂ)
      (Complex.I * (m : ℂ) * (ω : ℂ) / (2 * (ħ : ℂ) * Complex.sin ((ω : ℂ) * T_c))) *
        ((((x_a ^ 2 + x_b ^ 2 : ℝ) : ℂ) * Complex.cos ((ω : ℂ) * T_c) -
          ((2 * x_a * x_b : ℝ) : ℂ)) + ((2 * x_a / (m * ω) : ℝ) : ℂ) *
          (∫ u in u_a..u_b, (J u : ℂ) * Complex.sin ((ω : ℂ) * (α * ((u_b - u : ℝ) : ℂ))) * α) +
          ((2 * x_b / (m * ω) : ℝ) : ℂ) *
          (∫ u in u_a..u_b, (J u : ℂ) * Complex.sin ((ω : ℂ) * (α * ((u - u_a : ℝ) : ℂ))) * α) -
          ((2 / (m ^ 2 * ω ^ 2) : ℝ) : ℂ) * (∫ u in u_a..u_b, (J u : ℂ) * Complex.sin ((ω : ℂ) *
            (α * ((u_b - u : ℝ) : ℂ))) * (∫ v in u_a..u, (J v : ℂ) * Complex.sin ((ω : ℂ) *
              (α * ((v - u_a : ℝ) : ℂ))) * α) * α)) := by rfl

/-- Analytic continuation of the forced harmonic oscillator propagator `K_FH` along the complex
time ray `t(u) = α * u` (`T_c = α * (u_b - u_a)`). -/
noncomputable def forcedHarmonicKernelComplex
    (α : ℂ) (m ω ħ u_a u_b x_a x_b : ℝ) (J : ℝ → ℝ) : ℂ :=
  let T_c : ℂ := α * ((u_b - u_a : ℝ) : ℂ)
  ((m : ℂ) * (ω : ℂ) /
      (2 * (Real.pi : ℂ) * Complex.I * (ħ : ℂ) * Complex.sin ((ω : ℂ) * T_c))) ^ (1 / 2 : ℂ) *
    Complex.exp (forcedHarmonicExponentComplex α m ω ħ u_a u_b x_a x_b J)

/-- Definitional expansion of `forcedHarmonicKernelComplex`. -/
theorem forcedHarmonicKernelComplex_def (α : ℂ) (m ω ħ u_a u_b x_a x_b : ℝ) (J : ℝ → ℝ) :
    forcedHarmonicKernelComplex α m ω ħ u_a u_b x_a x_b J =
      let T_c : ℂ := α * ((u_b - u_a : ℝ) : ℂ)
      ((m : ℂ) * (ω : ℂ) /
          (2 * (Real.pi : ℂ) * Complex.I * (ħ : ℂ) * Complex.sin ((ω : ℂ) * T_c))) ^ (1 / 2 : ℂ) *
        Complex.exp (forcedHarmonicExponentComplex α m ω ħ u_a u_b x_a x_b J) := by rfl

private lemma intervalIntegral_ofReal_complex (a b : ℝ) (f : ℝ → ℝ) :
    (∫ u in a..b, (f u : ℂ)) = ((∫ u in a..b, f u : ℝ) : ℂ) := by
  simpa [Complex.ofRealLI_apply] using
    Complex.ofRealLI.intervalIntegral_comp_comm (a := a) (b := b) f

/-- Evaluating `forcedHarmonicKernelComplex` at `α = 1` recovers `forcedHarmonicKernel`. -/
theorem forcedHarmonicKernelComplex_one (m ω ħ t_a t_b x_a x_b : ℝ) (J : ℝ → ℝ) :
    forcedHarmonicKernelComplex 1 m ω ħ t_a t_b x_a x_b J =
      forcedHarmonicKernel m ω ħ t_a t_b x_a x_b J := by
  rw [forcedHarmonicKernelComplex_def, forcedHarmonicKernel_def, forcedHarmonicExponentComplex_def,
    forcedHarmonicExponent_def]; dsimp only
  simp_rw [one_mul, mul_one, ← Complex.ofReal_mul, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
    ← Complex.ofReal_mul, intervalIntegral_ofReal_complex, ← Complex.ofReal_mul,
    intervalIntegral_ofReal_complex]; push_cast; rfl

/-- Exact Wick rotation identity: substituting `t = -i τ` (`α = -Complex.I`, `T_c = -i 𝒯`,
`sin(-i ω 𝒯) = -i sinh(ω 𝒯)`, `cos(-i ω 𝒯) = cosh(ω 𝒯)`, `dt = -i dτ`) into the analytic
continuation `forcedHarmonicKernelComplex` reproduces `(euclideanForcedHarmonicKernel ... : ℂ)`. -/
theorem wickRotation_forcedHarmonicKernel {m ω ħ τ_a τ_b : ℝ} (hm : 0 < m) (hω : 0 < ω)
    (hħ : 0 < ħ) (hτ : τ_a < τ_b) (x_a x_b : ℝ) (J : ℝ → ℝ) :
    forcedHarmonicKernelComplex (-Complex.I) m ω ħ τ_a τ_b x_a x_b J =
      (euclideanForcedHarmonicKernel m ω ħ τ_a τ_b x_a x_b J : ℂ) := by
  have hsinh_pos : 0 < Real.sinh (ω * (τ_b - τ_a)) :=
    Real.sinh_pos_iff.mpr (mul_pos hω (sub_pos.mpr hτ))
  have hsin : ∀ s : ℝ, Complex.sin ((ω : ℂ) * (-Complex.I * (s : ℂ))) =
      -Complex.I * (Real.sinh (ω * s) : ℂ) := fun s ↦ by
    rw [show (ω : ℂ) * (-Complex.I * (s : ℂ)) = -(((ω * s : ℝ) : ℂ) * Complex.I) by
      push_cast; ring, Complex.sin_neg, Complex.sin_mul_I, Complex.ofReal_sinh]; ring
  have hsinI : ∀ s : ℝ, Complex.sin ((ω : ℂ) * (-Complex.I * (s : ℂ))) * (-Complex.I) =
      -(Real.sinh (ω * s) : ℂ) := fun s ↦ by rw [hsin]; ring_nf; simp [Complex.I_sq]
  have hcos : Complex.cos ((ω : ℂ) * (-Complex.I * ((τ_b - τ_a : ℝ) : ℂ))) =
      (Real.cosh (ω * (τ_b - τ_a)) : ℂ) := by
    rw [show (ω : ℂ) * (-Complex.I * ((τ_b - τ_a : ℝ) : ℂ)) =
      -(((ω * (τ_b - τ_a) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.cos_neg, Complex.cos_mul_I, Complex.ofReal_cosh]
  have hI_single : ∀ (a b : ℝ) (φ : ℝ → ℝ),
      (∫ u in a..b, (J u : ℂ) * Complex.sin ((ω : ℂ) * (-Complex.I * (φ u : ℂ))) * (-Complex.I)) =
        -((∫ u in a..b, J u * Real.sinh (ω * φ u) : ℝ) : ℂ) := fun a b φ ↦ by
    simp_rw [mul_assoc, hsinI, mul_neg, ← Complex.ofReal_mul, intervalIntegral.integral_neg,
      intervalIntegral_ofReal_complex]
  have hI3 : (∫ u in τ_a..τ_b, (J u : ℂ) * Complex.sin ((ω : ℂ) * (-Complex.I *
        ((τ_b - u : ℝ) : ℂ))) * (∫ v in τ_a..u, (J v : ℂ) * Complex.sin ((ω : ℂ) *
          (-Complex.I * ((v - τ_a : ℝ) : ℂ))) * (-Complex.I)) * (-Complex.I)) =
      ((∫ u in τ_a..τ_b, J u * Real.sinh (ω * (τ_b - u)) *
        (∫ v in τ_a..u, J v * Real.sinh (ω * (v - τ_a))) : ℝ) : ℂ) := by
    simp_rw [hI_single τ_a _ (fun v ↦ v - τ_a)]; rw [← intervalIntegral_ofReal_complex]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [hsin]; set su : ℝ := Real.sinh (ω * (τ_b - u))
    set iv : ℝ := ∫ v in τ_a..u, J v * Real.sinh (ω * (v - τ_a))
    push_cast; ring_nf; simp [Complex.I_sq]
  have hħc : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hshc : (Real.sinh (ω * (τ_b - τ_a)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsinh_pos.ne'
  have hexp : forcedHarmonicExponentComplex (-Complex.I) m ω ħ τ_a τ_b x_a x_b J =
      (euclideanForcedExponent m ω ħ τ_a τ_b x_a x_b J : ℂ) := by
    rw [forcedHarmonicExponentComplex_def, euclideanForcedExponent_def]; dsimp only
    rw [hsin, hcos, hI_single τ_a τ_b (fun u ↦ τ_b - u), hI_single τ_a τ_b (fun u ↦ u - τ_a), hI3]
    push_cast; field_simp [hħc, hshc, Complex.I_ne_zero]; ring
  set r : ℝ := m * ω / (2 * Real.pi * ħ * Real.sinh (ω * (τ_b - τ_a)))
  have hpref : ((m : ℂ) * (ω : ℂ) / (2 * (Real.pi : ℂ) * Complex.I * (ħ : ℂ) *
      Complex.sin ((ω : ℂ) * (-Complex.I * ((τ_b - τ_a : ℝ) : ℂ))))) ^ (1 / 2 : ℂ) =
      (Real.sqrt r : ℂ) := by
    rw [show (m : ℂ) * (ω : ℂ) / (2 * (Real.pi : ℂ) * Complex.I * (ħ : ℂ) *
        Complex.sin ((ω : ℂ) * (-Complex.I * ((τ_b - τ_a : ℝ) : ℂ)))) = (r : ℂ) by
      rw [hsin]; dsimp only [r]; push_cast
      field_simp [hpi, hħc, hshc, Complex.I_ne_zero]; ring_nf; simp [Complex.I_sq],
      Real.sqrt_eq_rpow, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (by positivity : 0 ≤ r) (1 / 2 : ℝ)]
  rw [forcedHarmonicKernelComplex_def, euclideanForcedHarmonicKernel_def]; dsimp only
  rw [hpref, hexp, Complex.ofReal_mul, Complex.ofReal_exp]

/-- Wick rotation for the unforced harmonic oscillator (`J = 0`). -/
theorem wickRotation_harmonicKernel {m ω ħ τ_a τ_b : ℝ} (hm : 0 < m) (hω : 0 < ω)
    (hħ : 0 < ħ) (hτ : τ_a < τ_b) (x_a x_b : ℝ) :
    forcedHarmonicKernelComplex (-Complex.I) m ω ħ τ_a τ_b x_a x_b 0 =
      (euclideanHarmonicKernel m ω ħ (τ_b - τ_a) x_a x_b : ℂ) := by
  rw [wickRotation_forcedHarmonicKernel hm hω hħ hτ x_a x_b 0,
    euclideanForcedHarmonicKernel_zero_source]

end Papers.arxiv_2406_01454
