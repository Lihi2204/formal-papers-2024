module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nadhir Ben Rached, Håkon Hoel, and Johannes Vincent Meo, "A Fast and Accurate Numerical Method for
the Left Tail of Sums of Independent Random Variables", arXiv:2405.01465 (v1),
https://arxiv.org/abs/2405.01465. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2405_01465.NumericalExperiments
public import Papers.arxiv_2405_01465.QuadratureConvergence
public import Papers.arxiv_2405_01465.SmoothDistributions
public import TauCeti.Probability.Distributions.ChiSquared.Basic
import Mathlib.Probability.Independence.Basic

/-!
# Theorem 1 Quadrature Convergence Instantiations and Joint Non-Vacuity Witnesses

This module formalizes the Section 4.2, Section 4.3, and Section 4.4 instantiations of Theorem 1
(`errorEstimate_explicit`, `errorEstimate_trapezoidWeight`, `errorEstimate_simpsonWeight`,
`errorEstimate_booleWeight`) for the Log-Normal, zero-location Lévy, $\chi^2(6)$, and Nakagami-$m$
probability density functions, together with unconditional joint non-vacuity witnesses for
`errorEstimate_explicit` and `measure_sum_lt_eq_failureProb`, from Ben Rached, Hoel, and Meo
(arXiv:2405.01465v1), using only standard Lean axioms.

## Main declarations

- `Papers.arxiv_2405_01465.exists_errorEstimate_witness`:
  Unconditional joint non-vacuity witness for `errorEstimate_explicit` (`p = 1`, `d = 1`, `γ = 1`,
  `f(x) = x²`, `n = 2`, `N = 4`) with `0 < failureProb f n γ`.
- `Papers.arxiv_2405_01465.exists_measure_sum_lt_eq_failureProb_witness`:
  Unconditional joint non-vacuity witness for `measure_sum_lt_eq_failureProb` (`n = 2`, `γ = 1`)
  on the product space of `TauCeti.Probability.chiSquaredMeasure 2`.
- `Papers.arxiv_2405_01465.logNormalPDFReal_mem_c0Space`,
  `Papers.arxiv_2405_01465.logNormalPDFReal_errorEstimate_trapezoid`,
  `Papers.arxiv_2405_01465.logNormalPDFReal_errorEstimate_simpson`,
  `Papers.arxiv_2405_01465.logNormalPDFReal_errorEstimate_boole`:
  Section 4.3 Log-Normal membership in $C_0^{2p}([0, \gamma])$ for all $p \ge 1$ and $O(N^{-2})$,
  $O(N^{-4})$, and $O(N^{-6})$ convergence rates under trapezoidal, Simpson, and Boole rules.
- `Papers.arxiv_2405_01465.levyPDFReal_mem_c0Space`,
  `Papers.arxiv_2405_01465.levyPDFReal_errorEstimate_boole`:
  Section 4.2 zero-location Lévy membership in $C_0^{2p}([0, \gamma])$ for all $p \ge 1$ and
  $O(N^{-6})$ Boole convergence rate.
- `Papers.arxiv_2405_01465.chiSquaredPDFReal_six_mem_c0Space`,
  `Papers.arxiv_2405_01465.chiSquaredPDFReal_six_errorEstimate_trapezoid`:
  Section 4.2 $\chi^2(6)$ membership in $C_0^{2}([0, \gamma])$ and $O(N^{-2})$ convergence rate.
- `Papers.arxiv_2405_01465.nakagamiSmoothPDF_mem_c0Space`,
  `Papers.arxiv_2405_01465.nakagamiSmoothPDF_two_errorEstimate_trapezoid`,
  `Papers.arxiv_2405_01465.nakagamiSmoothPDF_three_errorEstimate_simpson`,
  `Papers.arxiv_2405_01465.nakagamiSmoothPDF_four_errorEstimate_boole`:
  Section 4.4 Nakagami-$m$ membership in $C_0^{2p}([0, \gamma])$ for $2p \le 2m - 1$ and
  $O(N^{-2})$, $O(N^{-4})$, and $O(N^{-6})$ convergence rates for $m = 2, 3, 4$.

## Source correspondence

- Equation (1) (`\eqref{eq:nConv}`, lines 155–162) and Theorem 1 (`\label{thm:errorEstimate}`,
  lines 408–436): `exists_errorEstimate_witness`, `exists_measure_sum_lt_eq_failureProb_witness`.
- Section 4.2 (`\label{sec:estKnownDistr}`, lines 897–899): `levyPDFReal_mem_c0Space`,
  `levyPDFReal_errorEstimate_boole`, `chiSquaredPDFReal_six_mem_c0Space`,
  `chiSquaredPDFReal_six_errorEstimate_trapezoid`.
- Section 4.3 (`\label{sec:Lognormal}`, line 932): `logNormalPDFReal_mem_c0Space`,
  `logNormalPDFReal_errorEstimate_trapezoid`, `logNormalPDFReal_errorEstimate_simpson`,
  `logNormalPDFReal_errorEstimate_boole`.
- Section 4.4 (`\label{sec:estUnknownDistr}`, line 978): `nakagamiSmoothPDF_mem_c0Space`,
  `nakagamiSmoothPDF_two_errorEstimate_trapezoid`,
  `nakagamiSmoothPDF_three_errorEstimate_simpson`, `nakagamiSmoothPDF_four_errorEstimate_boole`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_01465

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### 1. Unconditional Joint Non-Vacuity Witnesses -/

/-- Unconditional joint non-vacuity witness for `errorEstimate_explicit` with `p = 1`, `d = 1`,
`γ = 1`, `f(x) = x²`, `n = 2`, and `N = 4`, establishing all hypotheses simultaneously together
with `0 < failureProb f n γ` and the Theorem 1 bound. -/
theorem exists_errorEstimate_witness :
    ∃ (p d : ℕ) (γ : ℝ) (f : ℝ → ℝ) (n N : ℕ),
      1 ≤ p ∧ 1 ≤ d ∧ closedNewtonCotesOrder d ≤ 2 * p ∧ 0 < γ ∧
      (∀ l : Fin (d + 1), 0 ≤ (Quadrature.closedNewtonCotesRule d).weights l) ∧
      f ∈ c0Space p γ ∧ (∀ x ∈ Set.Icc 0 γ, 0 ≤ f x) ∧
      2 ≤ n ∧ 1 ≤ N ∧ d ∣ N ∧ 0 < failureProb f n γ ∧
      |approxFailureProb (compositeClosedNewtonCotesWeight d γ N) (meshStep γ N)
          (sampleOnMesh f γ N) n N -
        failureProb f n γ| ≤
        γ * trapezoidalConvC1 p γ * convErrorC2Bar f p γ N n *
          (N : ℝ) ^ (-(2 * p : ℤ)) +
        closedNewtonCotesErrorConst d γ *
          maxIteratedCausalConvDeriv f (closedNewtonCotesOrder d) n γ *
          (N : ℝ) ^ (-(closedNewtonCotesOrder d : ℤ)) := by
  let f : ℝ → ℝ := fun x ↦ x ^ 2
  have hf_cd : ContDiff ℝ (2 * (1 : ℕ)) f := by
    dsimp [f]
    fun_prop
  have hf : f ∈ c0Space 1 1 := by
    refine mem_c0Space_of_contDiff zero_lt_one hf_cd fun k hk ↦ ?_
    have hk' : k = 0 ∨ k = 1 := by omega
    rcases hk' with rfl | rfl
    · simp [f]
    · rw [iteratedDeriv_one]
      have hd : HasDerivAt f (2 * (0 : ℝ)) 0 := by
        simpa [f] using hasDerivAt_pow 2 (0 : ℝ)
      rw [hd.deriv]
      ring
  have hf_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x := fun x _ ↦ sq_nonneg x
  have hord : closedNewtonCotesOrder 1 ≤ 2 * 1 := by
    rw [closedNewtonCotesOrder_one]
  have hconv_cont : Continuous (iteratedCausalConv f 2) :=
    continuous_iteratedCausalConv (by dsimp [f]; fun_prop) 2
  have hconv_half_pos : 0 < iteratedCausalConv f 2 (1 / 2) := by
    rw [iteratedCausalConv_two, causalConv_apply]
    refine intervalIntegral.integral_pos (by norm_num : (0 : ℝ) < 1 / 2)
      (by dsimp [f]; fun_prop : Continuous (fun y : ℝ ↦ f y * f (1 / 2 - y))).continuousOn
      (fun y _ ↦ by dsimp [f]; positivity) ?_
    exact ⟨1 / 4, ⟨by norm_num, by norm_num⟩, by dsimp [f]; norm_num⟩
  have hfail_pos : 0 < failureProb f 2 1 := by
    rw [failureProb_apply]
    refine intervalIntegral.integral_pos zero_lt_one hconv_cont.continuousOn
      (fun x hx ↦ iteratedCausalConv_nonneg hf_nonneg 2 ⟨hx.1.le, hx.2⟩) ?_
    exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, hconv_half_pos⟩
  exact ⟨1, 1, 1, f, 2, 4, le_rfl, le_rfl, hord, zero_lt_one,
    closedNewtonCotesRule_weights_nonneg_one, hf, hf_nonneg, le_rfl, by decide, one_dvd 4,
    hfail_pos,
    errorEstimate_explicit (d := 1) le_rfl le_rfl hord zero_lt_one
      closedNewtonCotesRule_weights_nonneg_one hf hf_nonneg le_rfl (by decide) (one_dvd 4)⟩

/-- Unconditional joint non-vacuity witness for `measure_sum_lt_eq_failureProb` with `n = 2`,
`γ = 1`, and the product measure of `TauCeti.Probability.chiSquaredMeasure 2` on `Fin 2 → ℝ`. -/
theorem exists_measure_sum_lt_eq_failureProb_witness :
    let P : Measure (Fin 2 → ℝ) :=
      Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.chiSquaredMeasure 2
    P {ω : Fin 2 → ℝ | ∑ i : Fin 2, ω i < 1} =
      ENNReal.ofReal (failureProb (TauCeti.Probability.chiSquaredPDFReal 2) 2 1) ∧
      0 < failureProb (TauCeti.Probability.chiSquaredPDFReal 2) 2 1 := by
  intro P
  let μ₀ : Measure ℝ := TauCeti.Probability.chiSquaredMeasure 2
  let f : ℝ → ℝ := TauCeti.Probability.chiSquaredPDFReal 2
  have hμ₀_prob : IsProbabilityMeasure μ₀ :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (by norm_num)
  have hf_meas : Measurable f := TauCeti.Probability.measurable_chiSquaredPDFReal 2
  have hf_nonneg : ∀ x, 0 ≤ f x := TauCeti.Probability.chiSquaredPDFReal_nonneg (by norm_num)
  have hf_supp : ∀ x < 0, f x = 0 := fun x hx ↦ TauCeti.Probability.chiSquaredPDFReal_of_neg hx
  have hμ₀_dens : μ₀ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) := by
    rw [show μ₀ = TauCeti.Probability.chiSquaredMeasure 2 from rfl,
      TauCeti.Probability.chiSquaredMeasure_eq_withDensity (k := 2) (by norm_num)]
    congr 1
    ext x
    exact TauCeti.Probability.chiSquaredPDF_eq_ofReal 2 x
  have hlint_one : (∫⁻ x : ℝ, ENNReal.ofReal (f x)) = 1 := by
    have h1 : μ₀ Set.univ = 1 := measure_univ
    rw [hμ₀_dens, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
    exact h1
  have hf_int : Integrable f volume :=
    ⟨hf_meas.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hf_nonneg)).mpr
        (by rw [hlint_one]; exact ENNReal.one_lt_top)⟩
  have hf_one : ∫ x, f x = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hf_nonneg)
      hf_meas.aestronglyMeasurable, hlint_one, ENNReal.toReal_one]
  have hindep : iIndepFun (fun (i : Fin 2) (ω : Fin 2 → ℝ) ↦ ω i) P :=
    iIndepFun_pi (μ := fun _ : Fin 2 ↦ μ₀) (X := fun _ (x : ℝ) ↦ x) fun _ ↦ aemeasurable_id
  have hlaw : ∀ i : Fin 2,
      HasLaw (fun ω : Fin 2 → ℝ ↦ ω i) (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) P := by
    intro i
    rw [← hμ₀_dens]
    exact ⟨(measurePreserving_eval (fun _ : Fin 2 ↦ μ₀) i).aemeasurable,
      (measurePreserving_eval (fun _ : Fin 2 ↦ μ₀) i).map_eq⟩
  have heq := measure_sum_lt_eq_failureProb (n := 2) (by decide) (γ := 1) zero_le_one
    hf_meas hf_nonneg hf_supp hf_int hf_one hindep hlaw
  let g : ℝ → ℝ := fun x ↦ (1 / 2) * Real.exp (-x / 2)
  have heq_gf : Set.EqOn g f (Set.Icc 0 1) := fun x hx ↦
    (chiSquaredPDFReal_two_of_nonneg hx.1).symm
  have hg_cont : Continuous g := by
    dsimp [g]
    fun_prop
  have hconv_cont : ContinuousOn (iteratedCausalConv f 2) (Set.Icc 0 1) :=
    (continuous_iteratedCausalConv hg_cont 2).continuousOn.congr
      (iteratedCausalConv_eqOn_Icc_of_eqOn heq_gf 2).symm
  have hconv_half_pos : 0 < iteratedCausalConv f 2 (1 / 2) := by
    rw [iteratedCausalConv_two, causalConv_apply]
    have hprod_cont : ContinuousOn (fun y : ℝ ↦ f y * f (1 / 2 - y)) (Set.Icc 0 (1 / 2)) := by
      refine (by dsimp [g]; fun_prop :
        Continuous (fun y : ℝ ↦ g y * g (1 / 2 - y))).continuousOn.congr ?_
      intro y hy
      dsimp only
      rw [heq_gf ⟨hy.1, by linarith [hy.2]⟩,
        heq_gf ⟨by linarith [hy.2], by linarith [hy.1]⟩]
    refine intervalIntegral.integral_pos (by norm_num : (0 : ℝ) < 1 / 2) hprod_cont
      (fun y _ ↦ mul_nonneg (hf_nonneg y) (hf_nonneg _)) ?_
    refine ⟨1 / 4, ⟨by norm_num, by norm_num⟩, ?_⟩
    have hf14 : 0 < f (1 / 4) := by
      dsimp [f]
      rw [chiSquaredPDFReal_two_of_nonneg (by norm_num)]
      positivity
    have hsub : (1 / 2 : ℝ) - 1 / 4 = 1 / 4 := by norm_num
    rw [hsub]
    exact mul_pos hf14 hf14
  have hfail_pos : 0 < failureProb f 2 1 := by
    rw [failureProb_apply]
    refine intervalIntegral.integral_pos zero_lt_one hconv_cont
      (fun x hx ↦ iteratedCausalConv_nonneg (fun y _ ↦ hf_nonneg y) 2 ⟨hx.1.le, hx.2⟩) ?_
    exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, hconv_half_pos⟩
  exact ⟨heq, hfail_pos⟩

/-! ### 2. Section 4.3 Log-Normal Convergence Instantiations -/

/-- Section 4.3 (line 932): for `v > 0`, `γ > 0`, and every `p : ℕ` (in particular all `p ≥ 1`),
the Log-Normal density `TauCeti.Probability.logNormalPDFReal μ v` belongs to
$C_0^{2p}([0, \gamma])$. -/
theorem logNormalPDFReal_mem_c0Space (p : ℕ) {μ : ℝ} {v : ℝ≥0} (hv : 0 < v)
    {γ : ℝ} (hγ : 0 < γ) :
    TauCeti.Probability.logNormalPDFReal μ v ∈ c0Space p γ :=
  mem_c0Space_of_contDiff hγ
    ((contDiff_logNormalPDFReal_top hv).of_le (WithTop.coe_le_coe.mpr le_top))
    fun _ _ ↦ iteratedDeriv_logNormalPDFReal_zero hv _

/-- Section 4.3 (line 932): composite trapezoidal rule ($d = 1$) $O(N^{-2})$ convergence rate for
the Log-Normal density `TauCeti.Probability.logNormalPDFReal μ v` with `v > 0`. -/
theorem logNormalPDFReal_errorEstimate_trapezoid {μ : ℝ} {v : ℝ≥0} (hv : 0 < v)
    {γ : ℝ} (hγ : 0 < γ) {n N : ℕ} (hn : 2 ≤ n) (hN : 1 ≤ N) :
    |approxFailureProb (trapezoidWeight (meshStep γ N) N) (meshStep γ N)
        (sampleOnMesh (TauCeti.Probability.logNormalPDFReal μ v) γ N) n N -
      failureProb (TauCeti.Probability.logNormalPDFReal μ v) n γ| ≤
      γ * trapezoidalConvC1 1 γ *
        convErrorC2Bar (TauCeti.Probability.logNormalPDFReal μ v) 1 γ N n *
        (N : ℝ) ^ (-2 : ℤ) +
      closedNewtonCotesErrorConst 1 γ *
        maxIteratedCausalConvDeriv (TauCeti.Probability.logNormalPDFReal μ v) 2 n γ *
        (N : ℝ) ^ (-2 : ℤ) :=
  errorEstimate_trapezoidWeight (p := 1) le_rfl hγ (logNormalPDFReal_mem_c0Space 1 hv hγ)
    (fun x _ ↦ TauCeti.Probability.logNormalPDFReal_nonneg μ v x) hn hN

/-- Section 4.3 (line 932): composite Simpson's rule ($d = 2$, $2 \mid N$) $O(N^{-4})$ convergence
rate for the Log-Normal density `TauCeti.Probability.logNormalPDFReal μ v` with `v > 0`. -/
theorem logNormalPDFReal_errorEstimate_simpson {μ : ℝ} {v : ℝ≥0} (hv : 0 < v)
    {γ : ℝ} (hγ : 0 < γ) {n N : ℕ} (hn : 2 ≤ n) (hN : 1 ≤ N) (h2 : 2 ∣ N) :
    |approxFailureProb (simpsonWeight (meshStep γ N) N) (meshStep γ N)
        (sampleOnMesh (TauCeti.Probability.logNormalPDFReal μ v) γ N) n N -
      failureProb (TauCeti.Probability.logNormalPDFReal μ v) n γ| ≤
      γ * trapezoidalConvC1 2 γ *
        convErrorC2Bar (TauCeti.Probability.logNormalPDFReal μ v) 2 γ N n *
        (N : ℝ) ^ (-4 : ℤ) +
      closedNewtonCotesErrorConst 2 γ *
        maxIteratedCausalConvDeriv (TauCeti.Probability.logNormalPDFReal μ v) 4 n γ *
        (N : ℝ) ^ (-4 : ℤ) :=
  errorEstimate_simpsonWeight (p := 2) le_rfl hγ (logNormalPDFReal_mem_c0Space 2 hv hγ)
    (fun x _ ↦ TauCeti.Probability.logNormalPDFReal_nonneg μ v x) hn hN h2

/-- Section 4.3 (line 932): composite Boole's rule ($d = 4$, $4 \mid N$) $O(N^{-6})$ convergence
rate for the Log-Normal density `TauCeti.Probability.logNormalPDFReal μ v` with `v > 0`. -/
theorem logNormalPDFReal_errorEstimate_boole {μ : ℝ} {v : ℝ≥0} (hv : 0 < v)
    {γ : ℝ} (hγ : 0 < γ) {n N : ℕ} (hn : 2 ≤ n) (hN : 1 ≤ N) (h4 : 4 ∣ N) :
    |approxFailureProb (booleWeight (meshStep γ N) N) (meshStep γ N)
        (sampleOnMesh (TauCeti.Probability.logNormalPDFReal μ v) γ N) n N -
      failureProb (TauCeti.Probability.logNormalPDFReal μ v) n γ| ≤
      γ * trapezoidalConvC1 3 γ *
        convErrorC2Bar (TauCeti.Probability.logNormalPDFReal μ v) 3 γ N n *
        (N : ℝ) ^ (-6 : ℤ) +
      closedNewtonCotesErrorConst 4 γ *
        maxIteratedCausalConvDeriv (TauCeti.Probability.logNormalPDFReal μ v) 6 n γ *
        (N : ℝ) ^ (-6 : ℤ) :=
  errorEstimate_booleWeight (p := 3) le_rfl hγ (logNormalPDFReal_mem_c0Space 3 hv hγ)
    (fun x _ ↦ TauCeti.Probability.logNormalPDFReal_nonneg μ v x) hn hN h4

/-! ### 3. Section 4.2 Lévy and Chi-Squared (`df = 6`) Convergence Instantiations -/

/-- Section 4.2 (line 899): for `c > 0`, `γ > 0`, and every `p : ℕ` (in particular all `p ≥ 1`),
the zero-location Lévy density `TauCeti.Probability.levyPDFReal 0 c` belongs to
$C_0^{2p}([0, \gamma])$. -/
theorem levyPDFReal_mem_c0Space (p : ℕ) {c : ℝ} (hc : 0 < c) {γ : ℝ} (hγ : 0 < γ) :
    TauCeti.Probability.levyPDFReal 0 c ∈ c0Space p γ :=
  mem_c0Space_of_contDiff hγ
    ((contDiff_levyPDFReal_top hc).of_le (WithTop.coe_le_coe.mpr le_top))
    fun _ _ ↦ iteratedDeriv_levyPDFReal_zero hc _

/-- Section 4.2 (line 899): composite Boole's rule ($d = 4$, $4 \mid N$) $O(N^{-6})$ convergence
rate for the zero-location Lévy density `TauCeti.Probability.levyPDFReal 0 c` with `c > 0`. -/
theorem levyPDFReal_errorEstimate_boole {c : ℝ} (hc : 0 < c) {γ : ℝ} (hγ : 0 < γ)
    {n N : ℕ} (hn : 2 ≤ n) (hN : 1 ≤ N) (h4 : 4 ∣ N) :
    |approxFailureProb (booleWeight (meshStep γ N) N) (meshStep γ N)
        (sampleOnMesh (TauCeti.Probability.levyPDFReal 0 c) γ N) n N -
      failureProb (TauCeti.Probability.levyPDFReal 0 c) n γ| ≤
      γ * trapezoidalConvC1 3 γ *
        convErrorC2Bar (TauCeti.Probability.levyPDFReal 0 c) 3 γ N n *
        (N : ℝ) ^ (-6 : ℤ) +
      closedNewtonCotesErrorConst 4 γ *
        maxIteratedCausalConvDeriv (TauCeti.Probability.levyPDFReal 0 c) 6 n γ *
        (N : ℝ) ^ (-6 : ℤ) :=
  errorEstimate_booleWeight (p := 3) le_rfl hγ (levyPDFReal_mem_c0Space 3 hc hγ)
    (fun x _ ↦ TauCeti.Probability.levyPDFReal_nonneg 0 c x) hn hN h4

/-- Section 4.2 (`df = 6`, line 897): for `γ > 0`, the $\chi^2(6)$ probability density function
`TauCeti.Probability.chiSquaredPDFReal 6` belongs to $C_0^{2}([0, \gamma])$ (`p = 1`). -/
theorem chiSquaredPDFReal_six_mem_c0Space {γ : ℝ} (hγ : 0 < γ) :
    TauCeti.Probability.chiSquaredPDFReal 6 ∈ c0Space 1 γ := by
  let g : ℝ → ℝ := fun x ↦ (1 / 16) * x ^ 2 * Real.exp (-x / 2)
  have hg_cd : ContDiff ℝ (2 * (1 : ℕ)) g := by
    dsimp [g]
    fun_prop
  have heq : Set.EqOn g (TauCeti.Probability.chiSquaredPDFReal 6) (Set.Icc 0 γ) := by
    intro x hx
    rcases hx.1.eq_or_lt with rfl | hx_pos
    · rw [TauCeti.Probability.chiSquaredPDFReal_of_nonneg le_rfl]
      have h1 : (6 : ℝ) / 2 - 1 = 2 := by norm_num
      rw [h1, Real.zero_rpow two_ne_zero]
      simp [g]
    · exact (chiSquaredPDFReal_six_of_pos hx_pos).symm
  rw [mem_c0Space_iff]
  refine ⟨hg_cd.contDiffOn.congr heq.symm, fun k hk ↦ ?_⟩
  rw [← iteratedDeriv_eq_iteratedDerivWithin_Icc hγ hg_cd heq hk.le
    (Set.left_mem_Icc.mpr hγ.le)]
  have hk' : k = 0 ∨ k = 1 := by omega
  rcases hk' with rfl | rfl
  · simp [g]
  · rw [iteratedDeriv_one]
    have hd1 : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * (0 : ℝ)) 0 := by
      simpa using hasDerivAt_pow 2 (0 : ℝ)
    have hd2 : HasDerivAt (fun y : ℝ ↦ Real.exp (-y / 2)) (-(1 / 2 : ℝ) * Real.exp (-0 / 2)) 0 := by
      have hlin : HasDerivAt (fun y : ℝ ↦ -y / 2) (-(1 / 2 : ℝ)) 0 := by
        simpa [neg_div] using (hasDerivAt_id (0 : ℝ)).neg.div_const (2 : ℝ)
      exact hlin.exp.congr_deriv (by ring)
    have hd : HasDerivAt (fun y : ℝ ↦ (1 / 16 : ℝ) * (y ^ 2 * Real.exp (-y / 2))) 0 0 :=
      ((hd1.mul hd2).const_mul (1 / 16 : ℝ)).congr_deriv (by norm_num)
    have hgeq : (fun y : ℝ ↦ (1 / 16 : ℝ) * (y ^ 2 * Real.exp (-y / 2))) = g := by
      ext y
      dsimp [g]
      ring
    rw [← hgeq, hd.deriv]

/-- Section 4.2 (`df = 6`, line 897): composite trapezoidal rule ($d = 1$) $O(N^{-2})$ convergence
rate for the $\chi^2(6)$ density `TauCeti.Probability.chiSquaredPDFReal 6`. -/
theorem chiSquaredPDFReal_six_errorEstimate_trapezoid {γ : ℝ} (hγ : 0 < γ)
    {n N : ℕ} (hn : 2 ≤ n) (hN : 1 ≤ N) :
    |approxFailureProb (trapezoidWeight (meshStep γ N) N) (meshStep γ N)
        (sampleOnMesh (TauCeti.Probability.chiSquaredPDFReal 6) γ N) n N -
      failureProb (TauCeti.Probability.chiSquaredPDFReal 6) n γ| ≤
      γ * trapezoidalConvC1 1 γ *
        convErrorC2Bar (TauCeti.Probability.chiSquaredPDFReal 6) 1 γ N n *
        (N : ℝ) ^ (-2 : ℤ) +
      closedNewtonCotesErrorConst 1 γ *
        maxIteratedCausalConvDeriv (TauCeti.Probability.chiSquaredPDFReal 6) 2 n γ *
        (N : ℝ) ^ (-2 : ℤ) :=
  errorEstimate_trapezoidWeight (p := 1) le_rfl hγ (chiSquaredPDFReal_six_mem_c0Space hγ)
    (fun x _ ↦ TauCeti.Probability.chiSquaredPDFReal_nonneg (by norm_num) x) hn hN

/-! ### 4. Section 4.4 Nakagami-$m$ Convergence Instantiations -/

/-- Section 4.4 (line 978): for integer shape `m` and order `p` satisfying `2 * p ≤ 2 * m - 1`,
and any `γ > 0`, the smooth Nakagami-$m$ density `nakagamiSmoothPDF m Ω` belongs to
$C_0^{2p}([0, \gamma])$. -/
theorem nakagamiSmoothPDF_mem_c0Space {m p : ℕ} (hpm : 2 * p ≤ 2 * m - 1)
    (Ω : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    nakagamiSmoothPDF m Ω ∈ c0Space p γ :=
  mem_c0Space_of_contDiff hγ ((contDiff_nakagamiSmoothPDF m Ω).of_le le_top)
    fun _ hk ↦ iteratedDeriv_nakagamiSmoothPDF_zero_of_lt (lt_of_lt_of_le hk hpm) Ω

/-- Non-negativity of `nakagamiSmoothPDF m Ω` on `[0, ∞)` when `Ω > 0`. -/
private theorem nakagamiSmoothPDF_nonneg_of_nonneg {m : ℕ} {Ω x : ℝ}
    (hΩ : 0 < Ω) (hx : 0 ≤ x) : 0 ≤ nakagamiSmoothPDF m Ω x := by
  rw [nakagamiSmoothPDF_def]
  positivity

/-- Section 4.4 (`m = 2`, line 978): composite trapezoidal rule ($d = 1$) $O(N^{-2})$ convergence
rate for the Nakagami-$2$ density `nakagamiSmoothPDF 2 Ω` (`Ω > 0`). -/
theorem nakagamiSmoothPDF_two_errorEstimate_trapezoid {Ω : ℝ} (hΩ : 0 < Ω)
    {γ : ℝ} (hγ : 0 < γ) {n N : ℕ} (hn : 2 ≤ n) (hN : 1 ≤ N) :
    |approxFailureProb (trapezoidWeight (meshStep γ N) N) (meshStep γ N)
        (sampleOnMesh (nakagamiSmoothPDF 2 Ω) γ N) n N -
      failureProb (nakagamiSmoothPDF 2 Ω) n γ| ≤
      γ * trapezoidalConvC1 1 γ *
        convErrorC2Bar (nakagamiSmoothPDF 2 Ω) 1 γ N n *
        (N : ℝ) ^ (-2 : ℤ) +
      closedNewtonCotesErrorConst 1 γ *
        maxIteratedCausalConvDeriv (nakagamiSmoothPDF 2 Ω) 2 n γ *
        (N : ℝ) ^ (-2 : ℤ) :=
  errorEstimate_trapezoidWeight (p := 1) le_rfl hγ
    (nakagamiSmoothPDF_mem_c0Space (m := 2) (p := 1) (by decide) Ω hγ)
    (fun _ hx ↦ nakagamiSmoothPDF_nonneg_of_nonneg hΩ hx.1) hn hN

/-- Section 4.4 (`m = 3`, line 978): composite Simpson's rule ($d = 2$, $2 \mid N$) $O(N^{-4})$
convergence rate for the Nakagami-$3$ density `nakagamiSmoothPDF 3 Ω` (`Ω > 0`). -/
theorem nakagamiSmoothPDF_three_errorEstimate_simpson {Ω : ℝ} (hΩ : 0 < Ω)
    {γ : ℝ} (hγ : 0 < γ) {n N : ℕ} (hn : 2 ≤ n) (hN : 1 ≤ N) (h2 : 2 ∣ N) :
    |approxFailureProb (simpsonWeight (meshStep γ N) N) (meshStep γ N)
        (sampleOnMesh (nakagamiSmoothPDF 3 Ω) γ N) n N -
      failureProb (nakagamiSmoothPDF 3 Ω) n γ| ≤
      γ * trapezoidalConvC1 2 γ *
        convErrorC2Bar (nakagamiSmoothPDF 3 Ω) 2 γ N n *
        (N : ℝ) ^ (-4 : ℤ) +
      closedNewtonCotesErrorConst 2 γ *
        maxIteratedCausalConvDeriv (nakagamiSmoothPDF 3 Ω) 4 n γ *
        (N : ℝ) ^ (-4 : ℤ) :=
  errorEstimate_simpsonWeight (p := 2) le_rfl hγ
    (nakagamiSmoothPDF_mem_c0Space (m := 3) (p := 2) (by decide) Ω hγ)
    (fun _ hx ↦ nakagamiSmoothPDF_nonneg_of_nonneg hΩ hx.1) hn hN h2

/-- Section 4.4 (`m = 4`, line 978): composite Boole's rule ($d = 4$, $4 \mid N$) $O(N^{-6})$
convergence rate for the Nakagami-$4$ density `nakagamiSmoothPDF 4 Ω` (`Ω > 0`). -/
theorem nakagamiSmoothPDF_four_errorEstimate_boole {Ω : ℝ} (hΩ : 0 < Ω)
    {γ : ℝ} (hγ : 0 < γ) {n N : ℕ} (hn : 2 ≤ n) (hN : 1 ≤ N) (h4 : 4 ∣ N) :
    |approxFailureProb (booleWeight (meshStep γ N) N) (meshStep γ N)
        (sampleOnMesh (nakagamiSmoothPDF 4 Ω) γ N) n N -
      failureProb (nakagamiSmoothPDF 4 Ω) n γ| ≤
      γ * trapezoidalConvC1 3 γ *
        convErrorC2Bar (nakagamiSmoothPDF 4 Ω) 3 γ N n *
        (N : ℝ) ^ (-6 : ℤ) +
      closedNewtonCotesErrorConst 4 γ *
        maxIteratedCausalConvDeriv (nakagamiSmoothPDF 4 Ω) 6 n γ *
        (N : ℝ) ^ (-6 : ℤ) :=
  errorEstimate_booleWeight (p := 3) le_rfl hγ
    (nakagamiSmoothPDF_mem_c0Space (m := 4) (p := 3) (by decide) Ω hγ)
    (fun _ hx ↦ nakagamiSmoothPDF_nonneg_of_nonneg hΩ hx.1) hn hN h4

end Papers.arxiv_2405_01465
