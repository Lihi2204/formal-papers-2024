module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petar Melentijević, "Best constants in
   reverse Riesz-type inequalities for analytic and co-analytic projections", arXiv:2408.02453,
   https://arxiv.org/abs/2408.02453, DOI: https://doi.org/10.1016/j.jmaa.2025.129336. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_02453.Defs

import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Boundary Cayley-Power Hardy Test Family and Asymptotic Reverse Riesz Lower Bound

This module constructs the Section 2 family of nearly-extremal boundary test functions on
`AddCircle T` (`[Fact (0 < T)]`, normalized Haar measure `haarAddCircle`) and establishes the
asymptotic ratio limit and two-parameter lower bound on `bestReverseRieszConst` under standard Lean
axioms:

1. **Boundary Cayley-power Hardy family `g_γ`**:
   `hardyCayleyBoundary` and its `Lp` bundling `hardyCayleyTest` representing the radial boundary
   value of `((1 + z) / (1 - z)) ^ (2 * γ / π)` for `1 < p` and `γ ∈ (0, π / (2 * p))`, together
   with `hardyCayleyTest ∈ circleHardySubspace hp.le`,
   `fourierCoeff (hardyCayleyTest T p γ) 0 = 1`, and `L^p` norm divergence
   `‖hardyCayleyTest T p γ‖ → +∞` as `γ → (π / (2 * p))⁻`.
2. **Real-linear Riesz test family `f_γ = α Re g_γ + i β Im g_γ`**:
   `rieszTestFamily`, exact analytic and co-analytic projection formulas
   `circleRieszProj_rieszTestFamily` and `circleCoanalyticProj_rieszTestFamily`, and the exact
   `L^p` norm identity `norm_rieszTestFamily`.
3. **Asymptotic ratio limit and universal lower bound on `B_{p,s}`**:
   `tendsto_rieszProjPairNorm_div_norm_rieszTestFamily` and
   `div_rieszTestRatio_le_bestReverseRieszConst` for all `1 < p`, `0 < s`, and `α ≠ 0 ∨ β ≠ 0`.

## Main declarations

* **Cayley-power boundary Hardy family**:
  `hardyCayleyBoundary`, `hardyCayleyBoundary_def`, `memLp_hardyCayleyBoundary`,
  `hardyCayleyTest`, `hardyCayleyTest_def`, `coeFn_hardyCayleyTest`,
  `hardyCayleyTest_mem_circleHardySubspace`, `fourierCoeff_hardyCayleyTest_zero`,
  `tendsto_norm_hardyCayleyTest_atTop`.
* **Riesz test family and projections**:
  `rieszTestFamily`, `rieszTestFamily_def`, `coeFn_rieszTestFamily`,
  `circleRieszProj_rieszTestFamily`, `circleCoanalyticProj_rieszTestFamily`,
  `norm_rieszTestFamily`.
* **Asymptotic ratio limit and lower bound on `bestReverseRieszConst`**:
  `tendsto_rieszProjPairNorm_div_norm_rieszTestFamily`,
  `div_rieszTestRatio_le_bestReverseRieszConst`.

## Source correspondence

* `main.tex` (`arXiv:2408.02453v3`, Section 2, lines 124–152):
  * Lines 134–139: Cayley-power Hardy family $g_\gamma(z) = ((1 + z) / (1 - z))^{2\gamma/\pi}$ and
    test family $f_\gamma = \alpha \mathrm{Re}\, g_\gamma + i \beta \mathrm{Im}\, g_\gamma$
    — `hardyCayleyBoundary`, `hardyCayleyTest`, `rieszTestFamily`,
    `hardyCayleyTest_mem_circleHardySubspace`, `fourierCoeff_hardyCayleyTest_zero`,
    `circleRieszProj_rieszTestFamily`, `circleCoanalyticProj_rieszTestFamily`,
    `norm_rieszTestFamily`, `tendsto_norm_hardyCayleyTest_atTop`.
  * Lines 140–145: asymptotic projection-to-norm ratio limit as $\gamma \to (\pi / (2p))^-$ —
    `tendsto_rieszProjPairNorm_div_norm_rieszTestFamily`.
  * Lines 147–152: resulting lower estimate for $B_{p,s}$ across $(\alpha, \beta) \ne (0, 0)$ —
    `div_rieszTestRatio_le_bestReverseRieszConst`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_02453

open AddCircle Filter intervalIntegral MeasureTheory Metric Set
open scoped ComplexConjugate ENNReal NNReal Real Topology

/-! ### 1. Holomorphic Cayley-Power Function and Boundary Geometry -/

section CayleyGeometry

private def cayleyPower (γ : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (((2 * γ / Real.pi : ℝ) : ℂ) * Complex.log ((1 + z) / (1 - z)))

private lemma cayley_re (z : ℂ) :
    ((1 + z) / (1 - z)).re = (1 - Complex.normSq z) / Complex.normSq (1 - z) := by
  simp [Complex.div_re, Complex.normSq_apply]; ring

private lemma cayley_im (z : ℂ) :
    ((1 + z) / (1 - z)).im = 2 * z.im / Complex.normSq (1 - z) := by
  simp [Complex.div_im, Complex.normSq_apply]; ring

private lemma one_sub_ne_zero_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) : 1 - z ≠ 0 := by
  intro h; have hz1 : z = 1 := (sub_eq_zero.mp h).symm; simp [hz1] at hz

private lemma one_add_ne_zero_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) : 1 + z ≠ 0 := by
  intro h; have hz1 : z = -1 := eq_neg_of_add_eq_zero_right h; simp [hz1] at hz

private lemma cayley_mem_slitPlane_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) :
    (1 + z) / (1 - z) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]; left; rw [cayley_re]
  have hsq : Complex.normSq z < 1 := by rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
  exact div_pos (sub_pos.mpr hsq) (Complex.normSq_pos.mpr (one_sub_ne_zero_of_norm_lt_one hz))

private lemma cayley_im_ne_zero_of_unit {ζ : ℂ} (hζ : ‖ζ‖ = 1) (h1 : ζ ≠ 1) (h2 : ζ ≠ -1) :
    ζ.im ≠ 0 := by
  intro him
  have hsq : ζ.re ^ 2 = 1 := by
    have hnorm : Complex.normSq ζ = 1 := by simp [Complex.normSq_eq_norm_sq, hζ]
    rw [Complex.normSq_apply, him] at hnorm; linarith
  rcases sq_eq_one_iff.mp hsq with hre | hre
  · exact h1 (Complex.ext hre him)
  · exact h2 (Complex.ext (by simp [hre]) (by simp [him]))

private lemma cayley_mem_slitPlane_of_unit {ζ : ℂ} (hζ : ‖ζ‖ = 1) (h1 : ζ ≠ 1) (h2 : ζ ≠ -1) :
    (1 + ζ) / (1 - ζ) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]; right; rw [cayley_im]
  exact div_ne_zero (mul_ne_zero two_ne_zero (cayley_im_ne_zero_of_unit hζ h1 h2))
    (Complex.normSq_pos.mpr (sub_ne_zero.mpr h1.symm)).ne'

private lemma cayleyPower_zero (γ : ℝ) : cayleyPower γ 0 = 1 := by simp [cayleyPower]

private lemma differentiableAt_cayleyPower (γ : ℝ) {z : ℂ} (hz : ‖z‖ < 1) :
    DifferentiableAt ℂ (cayleyPower γ) z := by
  have hdiv : DifferentiableAt ℂ (fun w : ℂ ↦ (1 + w) / (1 - w)) z :=
    ((differentiableAt_const (1 : ℂ)).add differentiableAt_id).div
      ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id)
      (one_sub_ne_zero_of_norm_lt_one hz)
  exact Complex.differentiable_exp.differentiableAt.comp z
    ((differentiableAt_const _).mul (hdiv.clog (cayley_mem_slitPlane_of_norm_lt_one hz)))

private lemma differentiableOn_cayleyPower (γ : ℝ) :
    DifferentiableOn ℂ (cayleyPower γ) (Metric.ball 0 1) :=
  fun _ hz ↦ (differentiableAt_cayleyPower γ (by simpa using hz)).differentiableWithinAt

private lemma norm_cayleyPower_eq_rpow (γ : ℝ) {z : ℂ} (h1 : 1 + z ≠ 0) (h2 : 1 - z ≠ 0) :
    ‖cayleyPower γ z‖ = (‖1 + z‖ / ‖1 - z‖) ^ (2 * γ / Real.pi) := by
  have hpos : 0 < ‖(1 + z) / (1 - z)‖ := norm_pos_iff.mpr (div_ne_zero h1 h2)
  rw [cayleyPower, Complex.norm_exp]
  have hre : (((2 * γ / Real.pi : ℝ) : ℂ) * Complex.log ((1 + z) / (1 - z))).re =
      (2 * γ / Real.pi) * Real.log ‖(1 + z) / (1 - z)‖ := by simp [Complex.log_re]
  rw [hre, mul_comm, ← Real.rpow_def_of_pos hpos, norm_div]

private lemma cayleyPower_re_im_of_unit (γ : ℝ) {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    (h1 : ζ ≠ 1) (h2 : ζ ≠ -1) :
    (cayleyPower γ ζ).re = ‖cayleyPower γ ζ‖ * Real.cos γ ∧
      (cayleyPower γ ζ).im ^ 2 = ‖cayleyPower γ ζ‖ ^ 2 * Real.sin γ ^ 2 := by
  set w : ℂ := (1 + ζ) / (1 - ζ)
  have hre0 : w.re = 0 := by simp [w, cayley_re, Complex.normSq_eq_norm_sq, hζ]
  have hden : 0 < Complex.normSq (1 - ζ) := Complex.normSq_pos.mpr (sub_ne_zero.mpr h1.symm)
  set c : ℝ := 2 * γ / Real.pi
  set z : ℂ := (c : ℂ) * Complex.log w
  have hz_im : z.im = c * w.arg := by simp [z, Complex.log_im]
  have hnorm : ‖cayleyPower γ ζ‖ = Real.exp z.re := Complex.norm_exp z
  have hre_exp : (cayleyPower γ ζ).re = Real.exp z.re * Real.cos z.im := Complex.exp_re z
  have him_exp : (cayleyPower γ ζ).im = Real.exp z.re * Real.sin z.im := Complex.exp_im z
  rcases lt_or_gt_of_ne (cayley_im_ne_zero_of_unit hζ h1 h2) with him_neg | him_pos
  · have hw_im : w.im < 0 := by
      rw [cayley_im]; exact div_neg_of_neg_of_pos (by linarith) hden
    have harg : w.arg = -(Real.pi / 2) := Complex.arg_eq_neg_pi_div_two_iff.mpr ⟨hre0, hw_im⟩
    have hzim : z.im = -γ := by rw [hz_im, harg]; dsimp [c]; field_simp [Real.pi_ne_zero]
    rw [hre_exp, him_exp, hnorm, hzim, Real.cos_neg, Real.sin_neg]
    exact ⟨rfl, by ring⟩
  · have harg : w.arg = Real.pi / 2 :=
      Complex.arg_eq_pi_div_two_iff.mpr ⟨hre0, by rw [cayley_im]; exact div_pos (by linarith) hden⟩
    have hzim : z.im = γ := by rw [hz_im, harg]; dsimp [c]; field_simp [Real.pi_ne_zero]
    rw [hre_exp, him_exp, hnorm, hzim]
    exact ⟨rfl, by ring⟩

/-- Pointwise boundary value on `AddCircle T` of the Cayley-power function
`z ↦ ((1 + z) / (1 - z)) ^ (2 * γ / π)`, set to `0` at the two singular points
`fourier 1 x = ±1`. -/
def hardyCayleyBoundary {T : ℝ} (γ : ℝ) (x : AddCircle T) : ℂ :=
  if fourier 1 x = 1 ∨ fourier 1 x = -1 then 0
  else Complex.exp (((2 * γ / Real.pi : ℝ) : ℂ) *
    Complex.log ((1 + fourier 1 x) / (1 - fourier 1 x)))

/-- Definitional formula for `hardyCayleyBoundary`. -/
theorem hardyCayleyBoundary_def {T : ℝ} (γ : ℝ) (x : AddCircle T) :
    hardyCayleyBoundary γ x =
      if fourier 1 x = 1 ∨ fourier 1 x = -1 then 0
      else Complex.exp (((2 * γ / Real.pi : ℝ) : ℂ) *
        Complex.log ((1 + fourier 1 x) / (1 - fourier 1 x))) := by rfl

private lemma hardyCayleyBoundary_eq_ite {T : ℝ} (γ : ℝ) (x : AddCircle T) :
    hardyCayleyBoundary γ x =
      if fourier 1 x = 1 ∨ fourier 1 x = -1 then 0 else cayleyPower γ (fourier 1 x) := rfl

private lemma norm_realLinear_hardyCayleyBoundary {T : ℝ} (γ α β : ℝ) (x : AddCircle T) :
    ‖((α * (hardyCayleyBoundary γ x).re : ℝ) : ℂ) +
        ((β * (hardyCayleyBoundary γ x).im : ℝ) : ℂ) * Complex.I‖ =
      Real.sqrt (α ^ 2 * Real.cos γ ^ 2 + β ^ 2 * Real.sin γ ^ 2) *
        ‖hardyCayleyBoundary γ x‖ := by
  rw [hardyCayleyBoundary_eq_ite]; split_ifs with hpm
  · simp
  · push Not at hpm
    obtain ⟨hre, him2⟩ := cayleyPower_re_im_of_unit γ (by simp [fourier_apply]) hpm.1 hpm.2
    set z : ℂ := cayleyPower γ (fourier 1 x)
    set w : ℂ := ((α * z.re : ℝ) : ℂ) + ((β * z.im : ℝ) : ℂ) * Complex.I
    have hw_sq : ‖w‖ ^ 2 = (α ^ 2 * Real.cos γ ^ 2 + β ^ 2 * Real.sin γ ^ 2) * ‖z‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hwre : w.re = α * z.re := by simp [w]
      have hwim : w.im = β * z.im := by simp [w]
      rw [hwre, hwim, hre]
      calc α * (‖z‖ * Real.cos γ) * (α * (‖z‖ * Real.cos γ)) + β * z.im * (β * z.im)
          = α ^ 2 * Real.cos γ ^ 2 * ‖z‖ ^ 2 + β ^ 2 * z.im ^ 2 := by ring
        _ = (α ^ 2 * Real.cos γ ^ 2 + β ^ 2 * Real.sin γ ^ 2) * ‖z‖ ^ 2 := by rw [him2]; ring
    rw [← Real.sqrt_sq (norm_nonneg w), hw_sq, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (norm_nonneg z)]

private def cayleyDilate {T : ℝ} (γ r : ℝ) (x : AddCircle T) : ℂ :=
  cayleyPower γ ((r : ℂ) * fourier 1 x)

private lemma continuous_cayleyDilate {T : ℝ} (γ : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Continuous (cayleyDilate (T := T) γ r) :=
  (differentiableOn_cayleyPower γ).continuousOn.comp_continuous
    (continuous_const.mul (fourier 1).continuous) fun _ ↦ by
      simp [fourier_apply, abs_of_nonneg hr0, hr1]

private lemma norm_one_sub_mul_cexp_sq (r θ : ℝ) :
    ‖(1 : ℂ) - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2 =
      (1 - r) ^ 2 + 4 * r * Real.sin (θ / 2) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.exp_mul_I, Complex.normSq_apply]
  have hre : ((1 : ℂ) - (r : ℂ) * (Complex.cos θ + Complex.sin θ * Complex.I)).re =
      1 - r * Real.cos θ := by simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have him : ((1 : ℂ) - (r : ℂ) * (Complex.cos θ + Complex.sin θ * Complex.I)).im =
      -(r * Real.sin θ) := by simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [hre, him]
  have hcos : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
    have h1 := Real.cos_two_mul' (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h1
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  calc (1 - r * Real.cos θ) * (1 - r * Real.cos θ) + -(r * Real.sin θ) * -(r * Real.sin θ)
      = 1 - 2 * r * Real.cos θ + r ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
    _ = (1 - r) ^ 2 + 2 * r * (1 - Real.cos θ) := by rw [Real.sin_sq_add_cos_sq θ]; ring
    _ = (1 - r) ^ 2 + 4 * r * Real.sin (θ / 2) ^ 2 := by rw [hcos]; ring

end CayleyGeometry

/-! ### 2. Radial Dilates, Uniform `L^p` Majorant, and Boundary Hardy Membership -/

section HardyMembership

variable {T : ℝ} [hT : Fact (0 < T)]

private lemma fourierCoeff_cayleyDilate_neg_nat (γ : ℝ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (n : ℕ) :
    (r : ℂ) ^ n * fourierCoeff (cayleyDilate (T := T) γ r) (-(n : ℤ)) =
      (0 : ℂ) ^ n * cayleyPower γ 0 := by
  let H : ℂ → ℂ := fun z ↦ z ^ n * cayleyPower γ z
  have hdiffH : DifferentiableOn ℂ H (Metric.ball 0 1) :=
    (differentiableOn_pow n).mul (differentiableOn_cayleyPower γ)
  have hr_abs : |r| = r := abs_of_pos hr0
  have hcl_sub : closure (Metric.ball (0 : ℂ) |r|) ⊆ Metric.ball 0 1 :=
    closure_ball_subset_closedBall.trans (closedBall_subset_ball (by rw [hr_abs]; exact hr1))
  have hdc : DiffContOnCl ℂ H (Metric.ball 0 |r|) :=
    { differentiableOn := hdiffH.mono (ball_subset_ball (by rw [hr_abs]; exact hr1.le))
      continuousOn := hdiffH.continuousOn.mono hcl_sub }
  have havg : Real.circleAverage H 0 r = H 0 := hdc.circleAverage
  rw [Real.circleAverage_def] at havg
  have hsub : (2 * Real.pi / T) • ∫ t in (0 : ℝ)..T,
      H (circleMap 0 r ((2 * Real.pi / T) * t)) =
      ∫ θ in (0 : ℝ)..2 * Real.pi, H (circleMap 0 r θ) := by
    have hmul := intervalIntegral.smul_integral_comp_mul_left (a := (0 : ℝ)) (b := T)
      (fun θ ↦ H (circleMap 0 r θ)) (2 * Real.pi / T)
    simpa [div_mul_cancel₀ (2 * Real.pi) hT.out.ne'] using hmul
  have hfc := fourierCoeff_eq_intervalIntegral (cayleyDilate (T := T) γ r) (-(n : ℤ)) 0
  rw [zero_add] at hfc
  have hpoint (t : ℝ) :
      (r : ℂ) ^ n * (@fourier T (- -(n : ℤ)) t • cayleyDilate (T := T) γ r t) =
        H (circleMap 0 r ((2 * Real.pi / T) * t)) := by
    simp only [H, cayleyDilate, circleMap, zero_add, neg_neg, smul_eq_mul, fourier_coe_apply,
      mul_pow]
    have hexp : Complex.exp ((↑(2 * Real.pi / T * t) : ℂ) * Complex.I) ^ n =
        Complex.exp (2 * ↑Real.pi * Complex.I * ↑(n : ℤ) * ↑t / ↑T) := by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hexp1 : Complex.exp ((↑(2 * Real.pi / T * t) : ℂ) * Complex.I) =
        Complex.exp (2 * ↑Real.pi * Complex.I * ↑(1 : ℤ) * ↑t / ↑T) := by
      congr 1; push_cast; ring
    rw [hexp, hexp1]; ring
  have hint_eq :
      (r : ℂ) ^ n * ∫ t in (0 : ℝ)..T, @fourier T (- -(n : ℤ)) t • cayleyDilate (T := T) γ r t =
        ∫ t in (0 : ℝ)..T, H (circleMap 0 r ((2 * Real.pi / T) * t)) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ ↦ hpoint t
  calc (r : ℂ) ^ n * fourierCoeff (cayleyDilate (T := T) γ r) (-(n : ℤ))
      = ((1 / T : ℝ) : ℂ) * ((r : ℂ) ^ n *
          ∫ t in (0 : ℝ)..T, @fourier T (- -(n : ℤ)) t • cayleyDilate (T := T) γ r t) := by
        rw [hfc, Complex.real_smul]; ring
    _ = ((2 * Real.pi)⁻¹ : ℝ) • ∫ θ in (0 : ℝ)..2 * Real.pi, H (circleMap 0 r θ) := by
        rw [hint_eq, Complex.real_smul]
        have hsubC : ((2 * Real.pi / T : ℝ) : ℂ) *
            ∫ t in (0 : ℝ)..T, H (circleMap 0 r ((2 * Real.pi / T) * t)) =
            ∫ θ in (0 : ℝ)..2 * Real.pi, H (circleMap 0 r θ) := by
          simpa [Complex.real_smul] using hsub
        rw [← hsubC]; push_cast; field_simp [hT.out.ne', Real.pi_ne_zero]
    _ = H 0 := havg

private lemma fourierCoeff_cayleyDilate_zero (γ : ℝ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    fourierCoeff (cayleyDilate (T := T) γ r) 0 = 1 := by
  simpa [cayleyPower_zero] using fourierCoeff_cayleyDilate_neg_nat (T := T) γ hr0 hr1 0

private lemma fourierCoeff_cayleyDilate_of_neg (γ : ℝ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {k : ℤ} (hk : k < 0) :
    fourierCoeff (cayleyDilate (T := T) γ r) k = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = -((m + 1 : ℕ) : ℤ) := ⟨(-k - 1).toNat, by omega⟩
  have h := fourierCoeff_cayleyDilate_neg_nat (T := T) γ hr0 hr1 (m + 1)
  rw [zero_pow (Nat.succ_ne_zero m), zero_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hr0.ne'))

private lemma haarAddCircle_singleton (x : AddCircle T) :
    haarAddCircle ({x} : Set (AddCircle T)) = 0 := by
  have hvol : (volume : Measure (AddCircle T)) ({x} : Set (AddCircle T)) = 0 := by
    rw [← Metric.closedBall_zero, AddCircle.volume_closedBall, mul_zero,
      min_eq_right hT.out.le, ENNReal.ofReal_zero]
  rw [AddCircle.volume_eq_smul_haarAddCircle, smul_apply, smul_eq_mul, mul_eq_zero] at hvol
  exact hvol.resolve_left (ENNReal.ofReal_pos.mpr hT.out).ne'

private lemma ae_haarAddCircle_ne (a : AddCircle T) :
    ∀ᵐ x : AddCircle T ∂haarAddCircle, x ≠ a := by
  rw [ae_iff]; simp

private lemma ae_fourier_one_ne_pm_one :
    ∀ᵐ x : AddCircle T ∂haarAddCircle, fourier 1 x ≠ 1 ∧ fourier 1 x ≠ -1 := by
  let _ : MeasureTheory.NullSingletonClass (haarAddCircle (T := T)) := ⟨haarAddCircle_singleton⟩
  have hinj : Function.Injective (fourier 1 : AddCircle T → ℂ) := fun x y hxy ↦ by
    rw [fourier_one, fourier_one, Circle.coe_inj] at hxy
    exact AddCircle.injective_toCircle hT.out.ne' hxy
  have hfin : ({x : AddCircle T | fourier 1 x = 1 ∨ fourier 1 x = -1}).Finite := by
    change ((fourier 1 : AddCircle T → ℂ) ⁻¹' ({1, -1} : Set ℂ)).Finite
    exact (Set.finite_singleton (-1 : ℂ) |>.insert 1).preimage hinj.injOn
  rw [ae_iff]
  have hset : {x : AddCircle T | ¬ (fourier 1 x ≠ 1 ∧ fourier 1 x ≠ -1)} =
      {x : AddCircle T | fourier 1 x = 1 ∨ fourier 1 x = -1} := by
    ext x; simp only [Set.mem_ofPred_eq, not_and_or, not_not]
  rw [hset]
  exact hfin.countable.measure_zero _

private lemma dilateRadius_bounds (n : ℕ) :
    1 / 2 ≤ (1 - 1 / ((n : ℝ) + 2) : ℝ) ∧ (1 - 1 / ((n : ℝ) + 2) : ℝ) < 1 := by
  have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hle : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 :=
    one_div_le_one_div_of_le zero_lt_two (by linarith)
  exact ⟨by linarith, by linarith [one_div_pos.mpr hpos]⟩

private lemma tendsto_cayleyDilate_seq_ae (γ : ℝ) :
    ∀ᵐ x : AddCircle T ∂haarAddCircle,
      Tendsto (fun n : ℕ ↦ cayleyDilate γ (1 - 1 / ((n : ℝ) + 2)) x)
        atTop (𝓝 (hardyCayleyBoundary γ x)) := by
  filter_upwards [ae_fourier_one_ne_pm_one (T := T)] with x ⟨h1, h2⟩
  have hbd : hardyCayleyBoundary γ x = cayleyPower γ (fourier 1 x) := by
    rw [hardyCayleyBoundary_eq_ite]; split_ifs with hpm
    · exact ((not_or.mpr ⟨h1, h2⟩) hpm).elim
    · rfl
  rw [hbd]
  have hr : Tendsto (fun n : ℕ ↦ (1 - 1 / ((n : ℝ) + 2) : ℝ)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.sub hinv
  have hz : Tendsto (fun n : ℕ ↦ ((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) * fourier 1 x)
      atTop (𝓝 (fourier 1 x)) := by
    simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp hr).mul tendsto_const_nhds
  have hdiv : Tendsto (fun n : ℕ ↦
      (1 + ((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) * fourier 1 x) /
        (1 - ((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) * fourier 1 x))
      atTop (𝓝 ((1 + fourier 1 x) / (1 - fourier 1 x))) :=
    (tendsto_const_nhds.add hz).div (tendsto_const_nhds.sub hz) (sub_ne_zero.mpr h1.symm)
  exact Complex.continuous_exp.continuousAt.tendsto.comp
    (tendsto_const_nhds.mul (hdiv.clog
      (cayley_mem_slitPlane_of_unit (by simp [fourier_apply]) h1 h2)))

private lemma aestronglyMeasurable_hardyCayleyBoundary (γ : ℝ) :
    AEStronglyMeasurable (hardyCayleyBoundary (T := T) γ) haarAddCircle :=
  aestronglyMeasurable_of_tendsto_ae atTop
    (fun n ↦ (continuous_cayleyDilate γ (by linarith [(dilateRadius_bounds n).1])
      (dilateRadius_bounds n).2).aestronglyMeasurable)
    (tendsto_cayleyDilate_seq_ae (T := T) γ)

private lemma two_div_T_mul_min_le_sin {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    2 / T * min t (T - t) ≤ Real.sin (Real.pi * t / T) := by
  have hT_pos : 0 < T := hT.out
  have ht_pos : 0 < t := ht.1
  rcases le_or_gt t (T / 2) with hle | hgt
  · rw [min_eq_left (by linarith)]
    have hu0 : 0 ≤ Real.pi * t / T := div_nonneg (mul_nonneg Real.pi_pos.le ht_pos.le) hT_pos.le
    have hu1 : Real.pi * t / T ≤ Real.pi / 2 := by
      rw [div_le_div_iff₀ hT_pos zero_lt_two]; nlinarith [Real.pi_pos]
    have hsin := Real.mul_le_sin hu0 hu1
    rwa [show 2 / Real.pi * (Real.pi * t / T) = 2 / T * t by
      field_simp [Real.pi_ne_zero, hT_pos.ne']] at hsin
  · rw [min_eq_right (by linarith)]
    have hu0 : 0 ≤ Real.pi * (T - t) / T :=
      div_nonneg (mul_nonneg Real.pi_pos.le (by linarith [ht.2])) hT_pos.le
    have hu1 : Real.pi * (T - t) / T ≤ Real.pi / 2 := by
      rw [div_le_div_iff₀ hT_pos zero_lt_two]; nlinarith [Real.pi_pos]
    have hsin := Real.mul_le_sin hu0 hu1
    rw [show Real.pi * t / T = Real.pi - Real.pi * (T - t) / T by field_simp [hT_pos.ne']; ring,
      Real.sin_pi_sub]
    rwa [show 2 / Real.pi * (Real.pi * (T - t) / T) = 2 / T * (T - t) by
      field_simp [Real.pi_ne_zero, hT_pos.ne']] at hsin

private def cayleyMajorantReal (T γ t : ℝ) : ℝ :=
  T ^ (2 * γ / Real.pi) *
    (max t 0 ^ (-(2 * γ / Real.pi)) + max (T - t) 0 ^ (-(2 * γ / Real.pi)))

private lemma norm_cayleyPower_mul_fourier_le_majorant {γ : ℝ} (hγ0 : 0 < γ)
    {r : ℝ} (hr : r ∈ Set.Icc (1 / 2 : ℝ) 1) {t : ℝ} (ht : t ∈ Set.Ioo 0 T)
    (h1 : 1 + (r : ℂ) * fourier 1 (t : AddCircle T) ≠ 0)
    (h2 : 1 - (r : ℂ) * fourier 1 (t : AddCircle T) ≠ 0) :
    ‖cayleyPower γ ((r : ℂ) * fourier 1 (t : AddCircle T))‖ ≤ cayleyMajorantReal T γ t := by
  have hT_pos : 0 < T := hT.out
  have hβ : 0 < 2 * γ / Real.pi := by positivity
  set z : ℂ := (r : ℂ) * fourier 1 (t : AddCircle T)
  have hnum : ‖1 + z‖ ≤ 2 := by
    calc ‖1 + z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_add_le _ _
      _ = 1 + |r| := by simp [z, fourier_apply]
      _ ≤ 2 := by rw [abs_of_nonneg (by linarith [hr.1])]; linarith [hr.2]
  set θ : ℝ := 2 * Real.pi * t / T
  have hz_exp : z = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
    simp only [z, θ, fourier_coe_apply]; congr 2; push_cast; ring
  have hmin_pos : 0 < min t (T - t) := lt_min ht.1 (sub_pos.mpr ht.2)
  have hsin_pos : 0 < 2 / T * min t (T - t) := mul_pos (div_pos zero_lt_two hT_pos) hmin_pos
  have hsin_le : 2 / T * min t (T - t) ≤ Real.sin (θ / 2) := by
    rw [show θ / 2 = Real.pi * t / T by dsimp [θ]; ring]
    exact two_div_T_mul_min_le_sin ht
  have hden_sq : Real.sin (θ / 2) ^ 2 ≤ ‖1 - z‖ ^ 2 := by
    rw [hz_exp, norm_one_sub_mul_cexp_sq]
    nlinarith [hr.1, sq_nonneg (1 - r), sq_nonneg (Real.sin (θ / 2))]
  have hden : 2 / T * min t (T - t) ≤ ‖1 - z‖ := by
    refine hsin_le.trans ?_
    rw [← Real.sqrt_sq (hsin_pos.le.trans hsin_le), ← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt hden_sq
  have hquot : ‖1 + z‖ / ‖1 - z‖ ≤ T * (min t (T - t))⁻¹ :=
    (div_le_div₀ zero_le_two hnum hsin_pos hden).trans_eq (by field_simp [hT_pos.ne', hmin_pos.ne'])
  rw [norm_cayleyPower_eq_rpow γ h1 h2]
  calc (‖1 + z‖ / ‖1 - z‖) ^ (2 * γ / Real.pi)
      ≤ (T * (min t (T - t))⁻¹) ^ (2 * γ / Real.pi) :=
        Real.rpow_le_rpow (by positivity) hquot hβ.le
    _ = T ^ (2 * γ / Real.pi) * (min t (T - t)) ^ (-(2 * γ / Real.pi)) := by
        rw [Real.mul_rpow hT_pos.le (inv_nonneg.mpr hmin_pos.le),
          Real.inv_rpow hmin_pos.le, Real.rpow_neg hmin_pos.le]
    _ ≤ cayleyMajorantReal T γ t := by
        rw [cayleyMajorantReal, max_eq_left ht.1.le, max_eq_left (sub_pos.mpr ht.2).le]
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hT_pos.le _)
        rcases min_cases t (T - t) with ⟨hmin, -⟩ | ⟨hmin, -⟩
        · rw [hmin]; exact le_add_of_nonneg_right (Real.rpow_nonneg (sub_pos.mpr ht.2).le _)
        · rw [hmin]; exact le_add_of_nonneg_left (Real.rpow_nonneg ht.1.le _)

private lemma memLp_cayleyMajorant {p γ : ℝ} (hp : 1 < p)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) (Real.pi / (2 * p))) :
    MemLp (AddCircle.liftIoc T 0 (fun t ↦ (cayleyMajorantReal T γ t : ℂ)))
      (ENNReal.ofReal p) (haarAddCircle (T := T)) := by
  have hT_pos : 0 < T := hT.out
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hq0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hqtop : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  set β_exp : ℝ := 2 * γ / Real.pi
  have hβp_lt : β_exp * p < 1 := by
    have hlt := (lt_div_iff₀ (by positivity : 0 < 2 * p)).mp hγ.2
    rw [show β_exp * p = 2 * γ * p / Real.pi by dsimp [β_exp]; ring]
    exact (div_lt_one Real.pi_pos).mpr (by linarith)
  have hexp_gt : -1 < -(β_exp * p) := by linarith
  let u₁ : ℝ → ℂ := fun t ↦ ((max t 0 ^ (-β_exp) : ℝ) : ℂ)
  let u₂ : ℝ → ℂ := fun t ↦ ((max (T - t) 0 ^ (-β_exp) : ℝ) : ℂ)
  have hu₁_meas : AEStronglyMeasurable u₁ (volume.restrict (Ioc 0 (0 + T))) :=
    (Complex.continuous_ofReal.measurable.comp
      ((measurable_id.max measurable_const).pow_const (-β_exp))).aestronglyMeasurable
  have hu₂_meas : AEStronglyMeasurable u₂ (volume.restrict (Ioc 0 (0 + T))) :=
    (Complex.continuous_ofReal.measurable.comp
      (((measurable_const.sub measurable_id).max measurable_const).pow_const
        (-β_exp))).aestronglyMeasurable
  have hu₁_int : Integrable (fun t ↦ ‖u₁ t‖ ^ p) (volume.restrict (Ioc 0 (0 + T))) := by
    have h1 : IntervalIntegrable (fun t : ℝ ↦ t ^ (-(β_exp * p))) volume 0 (0 + T) :=
      intervalIntegral.intervalIntegrable_rpow' hexp_gt
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)] at h1
    refine h1.congr_fun (fun t ht ↦ ?_) measurableSet_Ioc
    dsimp only [u₁]
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (le_max_right _ _) _),
      max_eq_left ht.1.le, ← Real.rpow_mul ht.1.le, neg_mul]
  have hu₂_int : Integrable (fun t ↦ ‖u₂ t‖ ^ p) (volume.restrict (Ioc 0 (0 + T))) := by
    have h1 : IntervalIntegrable (fun t : ℝ ↦ (T - t) ^ (-(β_exp * p))) volume 0 (0 + T) := by
      rw [zero_add]
      simpa only [sub_self, sub_zero] using
        ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := T) hexp_gt).comp_sub_left T).symm
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)] at h1
    refine Integrable.congr h1 ?_
    have hae_ne : ∀ᵐ t : ℝ ∂volume, t ≠ T := by rw [ae_iff]; simp
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hae_ne] with t ht hne
    have hTt : 0 < T - t := sub_pos.mpr (lt_of_le_of_ne (by simpa using ht.2) hne)
    dsimp only [u₂]
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (le_max_right _ _) _),
      max_eq_left hTt.le, ← Real.rpow_mul hTt.le, neg_mul]
  have hu₁_lp : MemLp u₁ (ENNReal.ofReal p) (volume.restrict (Ioc 0 (0 + T))) := by
    rw [← memLp_norm_rpow_iff hu₁_meas hq0 hqtop, ENNReal.div_self hq0 hqtop,
      ENNReal.toReal_ofReal hp_pos.le, memLp_one_iff_integrable]; exact hu₁_int
  have hu₂_lp : MemLp u₂ (ENNReal.ofReal p) (volume.restrict (Ioc 0 (0 + T))) := by
    rw [← memLp_norm_rpow_iff hu₂_meas hq0 hqtop, ENNReal.div_self hq0 hqtop,
      ENNReal.toReal_ofReal hp_pos.le, memLp_one_iff_integrable]; exact hu₂_int
  have hsum_lp : MemLp (fun t ↦ (cayleyMajorantReal T γ t : ℂ))
      (ENNReal.ofReal p) (volume.restrict (Ioc 0 (0 + T))) :=
    ((hu₁_lp.add hu₂_lp).const_smul ((T ^ β_exp : ℝ) : ℂ)).ae_eq
      (Eventually.of_forall fun t ↦ by simp [cayleyMajorantReal, u₁, u₂, β_exp])
  exact memLp_haarAddCircle_iff.mpr hsum_lp.memLp_liftIoc

private lemma ae_exists_Ioo_coe_eq (γ : ℝ) :
    ∀ᵐ x : AddCircle T ∂haarAddCircle, ∃ t ∈ Set.Ioo 0 T,
      (t : AddCircle T) = x ∧
        AddCircle.liftIoc T 0 (fun u ↦ (cayleyMajorantReal T γ u : ℂ)) x =
          (cayleyMajorantReal T γ t : ℂ) := by
  filter_upwards [ae_haarAddCircle_ne (T := T) 0] with x hx0
  let t : ℝ := (AddCircle.equivIoc T 0 x : ℝ)
  have ht_mem : t ∈ Set.Ioc 0 (0 + T) := (AddCircle.equivIoc T 0 x).2
  have hcoe : (t : AddCircle T) = x := (AddCircle.equivIoc T 0).symm_apply_apply x
  have ht_ne : t ≠ T := fun hEq ↦ hx0 (by rw [← hcoe, hEq, AddCircle.coe_period])
  exact ⟨t, ⟨ht_mem.1, lt_of_le_of_ne (by simpa using ht_mem.2) ht_ne⟩, hcoe,
    by rw [← hcoe, AddCircle.liftIoc_coe_apply ht_mem]⟩

private lemma ae_norm_cayleyDilate_le_majorant {γ : ℝ} (hγ0 : 0 < γ)
    {r : ℝ} (hr : r ∈ Set.Icc (1 / 2 : ℝ) 1) (hr1 : r < 1) :
    ∀ᵐ x : AddCircle T ∂haarAddCircle,
      ‖cayleyDilate γ r x‖ ≤
        ‖AddCircle.liftIoc T 0 (fun t ↦ (cayleyMajorantReal T γ t : ℂ)) x‖ := by
  have hr_nn : 0 ≤ r := by linarith [hr.1]
  filter_upwards [ae_exists_Ioo_coe_eq (T := T) γ] with x ⟨t, ht_oo, hcoe, hlift⟩
  have hnorm_lt : ‖(r : ℂ) * fourier 1 (t : AddCircle T)‖ < 1 := by
    have hnorm_eq : ‖(r : ℂ) * fourier 1 (t : AddCircle T)‖ = r := by
      simp [fourier_apply, abs_of_nonneg hr_nn]
    rwa [hnorm_eq]
  have hle := norm_cayleyPower_mul_fourier_le_majorant (T := T) hγ0 hr ht_oo
    (one_add_ne_zero_of_norm_lt_one hnorm_lt) (one_sub_ne_zero_of_norm_lt_one hnorm_lt)
  rw [hlift, ← hcoe, Complex.norm_real, Real.norm_eq_abs]
  exact hle.trans (le_abs_self _)

private lemma ae_norm_hardyCayleyBoundary_le_majorant {γ : ℝ} (hγ0 : 0 < γ) :
    ∀ᵐ x : AddCircle T ∂haarAddCircle,
      ‖hardyCayleyBoundary γ x‖ ≤
        ‖AddCircle.liftIoc T 0 (fun t ↦ (cayleyMajorantReal T γ t : ℂ)) x‖ := by
  filter_upwards [ae_exists_Ioo_coe_eq (T := T) γ] with x ⟨t, ht_oo, hcoe, hlift⟩
  rw [hlift, ← hcoe, hardyCayleyBoundary_eq_ite]
  split_ifs with hpm
  · simp
  · push Not at hpm
    have h1 : 1 + ((1 : ℝ) : ℂ) * fourier 1 (t : AddCircle T) ≠ 0 := by
      simp only [Complex.ofReal_one, one_mul]
      exact fun h ↦ hpm.2 (eq_neg_of_add_eq_zero_right h)
    have h2 : 1 - ((1 : ℝ) : ℂ) * fourier 1 (t : AddCircle T) ≠ 0 := by
      simp only [Complex.ofReal_one, one_mul]; exact sub_ne_zero.mpr hpm.1.symm
    have hle := norm_cayleyPower_mul_fourier_le_majorant (T := T) hγ0
      ⟨by norm_num, le_rfl⟩ ht_oo h1 h2
    simp only [Complex.ofReal_one, one_mul] at hle
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hle.trans (le_abs_self _)

/-- For `1 < p` and `γ ∈ (0, π / (2 * p))`, the boundary Cayley-power function
`hardyCayleyBoundary γ` belongs to `MemLp · (ENNReal.ofReal p) haarAddCircle`. -/
theorem memLp_hardyCayleyBoundary {p γ : ℝ} (hp : 1 < p)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) (Real.pi / (2 * p))) :
    MemLp (hardyCayleyBoundary (T := T) γ) (ENNReal.ofReal p) (haarAddCircle (T := T)) :=
  (memLp_cayleyMajorant (T := T) hp hγ).of_le
    (aestronglyMeasurable_hardyCayleyBoundary (T := T) γ)
    (ae_norm_hardyCayleyBoundary_le_majorant (T := T) hγ.1)

end HardyMembership

/-! ### 3. Bundled `Lp` Hardy Test Family `g_γ` and Divergence as `γ → (π / (2 * p))⁻` -/

section HardyTest

/-- The bundled **boundary Cayley-power Hardy test function** `g_γ` in
`Lp ℂ (ENNReal.ofReal p) haarAddCircle` (`1 < p`, `γ ∈ (0, π / (2 * p))`), defaulting to `0`
outside that parameter range. -/
def hardyCayleyTest (T p γ : ℝ) [Fact (0 < T)] :
    Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T)) :=
  if h : 1 < p ∧ γ ∈ Set.Ioo (0 : ℝ) (Real.pi / (2 * p)) then
    (memLp_hardyCayleyBoundary (T := T) h.1 h.2).toLp (hardyCayleyBoundary γ)
  else 0

/-- Definitional formula for `hardyCayleyTest`. -/
theorem hardyCayleyTest_def (T p γ : ℝ) [Fact (0 < T)] :
    hardyCayleyTest T p γ =
      if h : 1 < p ∧ γ ∈ Set.Ioo (0 : ℝ) (Real.pi / (2 * p)) then
        (memLp_hardyCayleyBoundary (T := T) h.1 h.2).toLp (hardyCayleyBoundary γ)
      else 0 := by rfl

variable {T : ℝ} [hT : Fact (0 < T)]

/-- Almost-everywhere evaluation of `hardyCayleyTest T p γ` as `hardyCayleyBoundary γ` for `1 < p`
and `γ ∈ (0, π / (2 * p))`. -/
theorem coeFn_hardyCayleyTest {p γ : ℝ} (hp : 1 < p)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) (Real.pi / (2 * p))) :
    ⇑(hardyCayleyTest T p γ) =ᵐ[haarAddCircle] hardyCayleyBoundary (T := T) γ := by
  rw [hardyCayleyTest_def]; split_ifs with h
  · exact (memLp_hardyCayleyBoundary (T := T) hp hγ).coeFn_toLp
  · exact (h ⟨hp, hγ⟩).elim

private lemma tendsto_fourierCoeff_cayleyDilate_seq {p γ : ℝ} (hp : 1 < p)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) (Real.pi / (2 * p))) (k : ℤ) :
    Tendsto (fun n : ℕ ↦ fourierCoeff (cayleyDilate (T := T) γ (1 - 1 / ((n : ℝ) + 2))) k)
      atTop (𝓝 (fourierCoeff (hardyCayleyBoundary (T := T) γ) k)) := by
  simp only [fourierCoeff]
  let bound : AddCircle T → ℝ :=
    fun x ↦ ‖AddCircle.liftIoc T 0 (fun t ↦ (cayleyMajorantReal T γ t : ℂ)) x‖
  have hbound_int : Integrable bound (haarAddCircle (T := T)) :=
    ((memLp_cayleyMajorant (T := T) hp hγ).norm).integrable (ENNReal.one_le_ofReal.mpr hp.le)
  refine MeasureTheory.tendsto_integral_of_dominated_convergence bound
    (fun n ↦ ?_) hbound_int (fun n ↦ ?_) ?_
  · obtain ⟨hr_half, hr1⟩ := dilateRadius_bounds n
    exact ((fourier (-k)).continuous.smul
      (continuous_cayleyDilate γ (by linarith) hr1)).aestronglyMeasurable
  · obtain ⟨hr_half, hr1⟩ := dilateRadius_bounds n
    filter_upwards [ae_norm_cayleyDilate_le_majorant (T := T) hγ.1 ⟨hr_half, hr1.le⟩ hr1] with x hx
    simpa [fourier_apply] using hx
  · filter_upwards [tendsto_cayleyDilate_seq_ae (T := T) γ] with x hx
    exact tendsto_const_nhds.smul hx

/-- For `1 < p` and `γ ∈ (0, π / (2 * p))`, `hardyCayleyTest T p γ` belongs to the boundary Hardy
subspace `circleHardySubspace hp.le`. -/
theorem hardyCayleyTest_mem_circleHardySubspace {p γ : ℝ} (hp : 1 < p)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) (Real.pi / (2 * p))) :
    hardyCayleyTest T p γ ∈ circleHardySubspace hp.le := by
  rw [mem_circleHardySubspace_iff]
  intro k hk
  rw [congr_fun (fourierCoeff_congr_ae (coeFn_hardyCayleyTest (T := T) hp hγ)) k]
  have hzero (n : ℕ) :
      fourierCoeff (cayleyDilate (T := T) γ (1 - 1 / ((n : ℝ) + 2))) k = 0 := by
    obtain ⟨hr_half, hr1⟩ := dilateRadius_bounds n
    exact fourierCoeff_cayleyDilate_of_neg (T := T) γ (by linarith) hr1 hk
  exact tendsto_nhds_unique (tendsto_fourierCoeff_cayleyDilate_seq (T := T) hp hγ k)
    (by simpa only [hzero] using (tendsto_const_nhds (x := (0 : ℂ))))

/-- For `1 < p` and `γ ∈ (0, π / (2 * p))`, the zeroth Fourier coefficient of
`hardyCayleyTest T p γ` equals `1`. -/
theorem fourierCoeff_hardyCayleyTest_zero {p γ : ℝ} (hp : 1 < p)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) (Real.pi / (2 * p))) :
    fourierCoeff (hardyCayleyTest T p γ) 0 = 1 := by
  rw [congr_fun (fourierCoeff_congr_ae (coeFn_hardyCayleyTest (T := T) hp hγ)) 0]
  have hone (n : ℕ) :
      fourierCoeff (cayleyDilate (T := T) γ (1 - 1 / ((n : ℝ) + 2))) 0 = 1 := by
    obtain ⟨hr_half, hr1⟩ := dilateRadius_bounds n
    exact fourierCoeff_cayleyDilate_zero (T := T) γ (by linarith) hr1
  exact tendsto_nhds_unique (tendsto_fourierCoeff_cayleyDilate_seq (T := T) hp hγ 0)
    (by simpa only [hone] using (tendsto_const_nhds (x := (1 : ℂ))))

private lemma min_one_le_rpow_of_mem_Ioo {u α : ℝ} (hu : 0 < u) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    min 1 u ≤ u ^ α := by
  rcases le_or_gt 1 u with hu1 | hu1
  · exact (min_le_left 1 u).trans (Real.one_le_rpow hu1 hα.1.le)
  · exact (min_le_right 1 u).trans
      ((Real.rpow_one u).symm.le.trans (Real.rpow_le_rpow_of_exponent_ge hu hu1.le hα.2.le))

private lemma norm_hardyCayleyBoundary_rpow_ge_on_quarter {p γ t : ℝ} (hp : 1 < p)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) (Real.pi / (2 * p))) (ht : t ∈ Set.Ioo 0 (T / 4)) :
    min 1 (T / (2 * Real.pi)) * t ^ (-(2 * γ * p / Real.pi)) ≤
      ‖hardyCayleyBoundary (T := T) γ (t : AddCircle T)‖ ^ p := by
  have hT_pos : 0 < T := hT.out
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have ht_pos : 0 < t := ht.1
  set θ : ℝ := 2 * Real.pi * t / T
  have hθ_pos : 0 < θ := div_pos (mul_pos (mul_pos zero_lt_two Real.pi_pos) ht_pos) hT_pos
  have hθ_lt : θ < Real.pi / 2 := by
    dsimp [θ]; rw [div_lt_div_iff₀ hT_pos zero_lt_two]; nlinarith [Real.pi_pos, ht.2]
  set ζ : ℂ := fourier 1 (t : AddCircle T)
  have hζ_exp : ζ = Complex.exp ((θ : ℂ) * Complex.I) := by
    simp only [ζ, θ, fourier_coe_apply]; congr 1; push_cast; ring
  have hζ_im : 0 < ζ.im := by
    rw [hζ_exp, Complex.exp_mul_I]
    have him : (Complex.cos θ + Complex.sin θ * Complex.I).im = Real.sin θ := by
      simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [him]
    exact Real.sin_pos_of_pos_of_lt_pi hθ_pos (hθ_lt.trans (by linarith [Real.pi_pos]))
  have h1 : ζ ≠ 1 := fun hEq ↦ by rw [hEq] at hζ_im; simp at hζ_im
  have h2 : ζ ≠ -1 := fun hEq ↦ by rw [hEq] at hζ_im; simp at hζ_im
  have hnum_ge : 1 ≤ ‖1 + ζ‖ := by
    have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ_lt⟩
    have hsq : 1 ≤ ‖1 + ζ‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, hζ_exp, Complex.exp_mul_I, Complex.normSq_apply]
      have hre : ((1 : ℂ) + (Complex.cos θ + Complex.sin θ * Complex.I)).re = 1 + Real.cos θ := by
        simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
      have him : ((1 : ℂ) + (Complex.cos θ + Complex.sin θ * Complex.I)).im = Real.sin θ := by
        simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
      rw [hre, him]; nlinarith [sq_nonneg (Real.sin θ), sq_nonneg (Real.cos θ)]
    nlinarith [norm_nonneg (1 + ζ)]
  have hden_le : ‖1 - ζ‖ ≤ θ := by
    have hsq : ‖1 - ζ‖ ^ 2 ≤ θ ^ 2 := by
      have h1' := norm_one_sub_mul_cexp_sq 1 θ
      rw [Complex.ofReal_one, one_mul, sub_self, zero_pow two_ne_zero, zero_add, mul_one,
        ← hζ_exp] at h1'
      rw [h1']
      have hsin_le : Real.sin (θ / 2) ≤ θ / 2 := Real.sin_le (by positivity)
      have hsin_nn : 0 ≤ Real.sin (θ / 2) :=
        (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).le
      nlinarith
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hθ_pos.le]
    exact Real.sqrt_le_sqrt hsq
  have hquot_ge : T / (2 * Real.pi) * t⁻¹ ≤ ‖1 + ζ‖ / ‖1 - ζ‖ :=
    (show T / (2 * Real.pi) * t⁻¹ = 1 / θ by
      dsimp [θ]; field_simp [hT_pos.ne', Real.pi_ne_zero, ht_pos.ne']).le.trans
      (div_le_div₀ (norm_nonneg _) hnum_ge (norm_pos_iff.mpr (sub_ne_zero.mpr h1.symm)) hden_le)
  have hα_pos : 0 < 2 * γ * p / Real.pi :=
    div_pos (mul_pos (mul_pos zero_lt_two hγ.1) hp_pos) Real.pi_pos
  have hα_lt : 2 * γ * p / Real.pi < 1 :=
    (div_lt_one Real.pi_pos).mpr
      (by linarith [(lt_div_iff₀ (by positivity : 0 < 2 * p)).mp hγ.2])
  have hbd : hardyCayleyBoundary (T := T) γ (t : AddCircle T) = cayleyPower γ ζ := by
    rw [hardyCayleyBoundary_eq_ite]; split_ifs with hpm
    · exact ((not_or.mpr ⟨h1, h2⟩) hpm).elim
    · rfl
  rw [hbd, norm_cayleyPower_eq_rpow γ (fun h ↦ h2 (eq_neg_of_add_eq_zero_right h))
    (sub_ne_zero.mpr h1.symm), ← Real.rpow_mul (div_nonneg (norm_nonneg _) (norm_nonneg _)),
    show 2 * γ / Real.pi * p = 2 * γ * p / Real.pi by ring]
  have hT2pi_pos : 0 < T / (2 * Real.pi) := div_pos hT_pos (mul_pos zero_lt_two Real.pi_pos)
  calc min 1 (T / (2 * Real.pi)) * t ^ (-(2 * γ * p / Real.pi))
      ≤ (T / (2 * Real.pi)) ^ (2 * γ * p / Real.pi) * t ^ (-(2 * γ * p / Real.pi)) :=
        mul_le_mul_of_nonneg_right (min_one_le_rpow_of_mem_Ioo hT2pi_pos ⟨hα_pos, hα_lt⟩)
          (Real.rpow_nonneg ht_pos.le _)
    _ = (T / (2 * Real.pi) * t⁻¹) ^ (2 * γ * p / Real.pi) := by
        rw [Real.mul_rpow hT2pi_pos.le (inv_nonneg.mpr ht_pos.le),
          Real.inv_rpow ht_pos.le, Real.rpow_neg ht_pos.le]
    _ ≤ (‖1 + ζ‖ / ‖1 - ζ‖) ^ (2 * γ * p / Real.pi) :=
        Real.rpow_le_rpow (mul_nonneg hT2pi_pos.le (inv_nonneg.mpr ht_pos.le)) hquot_ge hα_pos.le

/-- **`L^p` norm divergence of `hardyCayleyTest`** (`1 < p`):
`‖hardyCayleyTest T p γ‖ → +∞` as `γ → (π / (2 * p))⁻`. -/
theorem tendsto_norm_hardyCayleyTest_atTop {p : ℝ} (hp : 1 < p) :
    Tendsto (fun γ ↦ ‖hardyCayleyTest T p γ‖) (𝓝[<] (Real.pi / (2 * p))) atTop := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
  have hT_pos : 0 < T := hT.out
  have hp_pos : 0 < p := zero_lt_one.trans hp
  set γ₀ : ℝ := Real.pi / (2 * p)
  have hγ₀_pos : 0 < γ₀ := by positivity
  set K₀ : ℝ := T⁻¹ * min 1 (T / (2 * Real.pi)) * min 1 (T / 4)
  have hK₀_pos : 0 < K₀ :=
    mul_pos (mul_pos (inv_pos.mpr hT_pos)
      (lt_min zero_lt_one (div_pos hT_pos (mul_pos zero_lt_two Real.pi_pos))))
      (lt_min zero_lt_one (by linarith))
  have hbase : Tendsto (fun γ ↦ K₀ * (1 - 2 * γ * p / Real.pi)⁻¹) (𝓝[<] γ₀) atTop := by
    have hcont : Continuous (fun γ : ℝ ↦ 1 - 2 * γ * p / Real.pi) := by fun_prop
    have hlin : Tendsto (fun γ : ℝ ↦ 1 - 2 * γ * p / Real.pi) (𝓝 γ₀) (𝓝 0) := by
      have h0 : 1 - 2 * γ₀ * p / Real.pi = 0 := by
        dsimp [γ₀]; field_simp [Real.pi_ne_zero, hp_pos.ne']; ring
      simpa only [h0] using hcont.tendsto γ₀
    have hnhds : Tendsto (fun γ : ℝ ↦ 1 - 2 * γ * p / Real.pi) (𝓝[<] γ₀) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hlin.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with γ hγ_lt
      have hlt := (lt_div_iff₀ (by positivity : 0 < 2 * p)).mp hγ_lt
      exact sub_pos.mpr ((div_lt_one Real.pi_pos).mpr (by linarith))
    exact Filter.Tendsto.const_mul_atTop hK₀_pos (tendsto_inv_nhdsGT_zero.comp hnhds)
  have hrpow_atTop : Tendsto (fun γ ↦ ‖hardyCayleyTest T p γ‖ ^ p) (𝓝[<] γ₀) atTop := by
    refine tendsto_atTop_mono' (𝓝[<] γ₀) ?_ hbase
    filter_upwards [Ioo_mem_nhdsLT hγ₀_pos] with γ hγ
    rw [norm_Lp_rpow_eq_integral hp_pos,
      integral_congr_ae ((coeFn_hardyCayleyTest (T := T) hp hγ).mono fun _ hx ↦
        congrArg (fun z : ℂ ↦ ‖z‖ ^ p) hx),
      AddCircle.integral_haarAddCircle, smul_eq_mul,
      ← AddCircle.intervalIntegral_preimage T 0, zero_add]
    set F : ℝ → ℝ := fun t ↦ ‖hardyCayleyBoundary (T := T) γ (t : AddCircle T)‖ ^ p
    have hF_int_circle : Integrable (fun x : AddCircle T ↦ ‖hardyCayleyBoundary γ x‖ ^ p)
        (volume : Measure (AddCircle T)) := by
      have hlp := memLp_haarAddCircle_iff.mp (memLp_hardyCayleyBoundary (T := T) hp hγ)
      have h := hlp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top
      rwa [ENNReal.toReal_ofReal hp_pos.le] at h
    have hF_ii : IntervalIntegrable F volume 0 T := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT_pos.le]
      have hmp := AddCircle.measurePreserving_mk T 0
      rw [zero_add] at hmp
      rw [← hmp.map_eq] at hF_int_circle
      exact (integrable_map_measure hF_int_circle.aestronglyMeasurable
        AddCircle.measurable_mk'.aemeasurable).mp hF_int_circle
    have hF_q1 : IntervalIntegrable F volume 0 (T / 4) :=
      hF_ii.mono_set
        (uIcc_subset_uIcc_left (by rw [uIcc_of_le hT_pos.le]; constructor <;> linarith))
    have hF_q2 : IntervalIntegrable F volume (T / 4) T :=
      hF_ii.mono_set
        (uIcc_subset_uIcc_right (by rw [uIcc_of_le hT_pos.le]; constructor <;> linarith))
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals hF_q1 hF_q2).symm
    have hrem_nn : 0 ≤ ∫ t in (T / 4)..T, F t :=
      intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ by positivity
    set α : ℝ := 2 * γ * p / Real.pi
    have hα_pos : 0 < α := div_pos (mul_pos (mul_pos zero_lt_two hγ.1) hp_pos) Real.pi_pos
    have hα_lt : α < 1 :=
      (div_lt_one Real.pi_pos).mpr
        (by linarith [(lt_div_iff₀ (by positivity : 0 < 2 * p)).mp hγ.2])
    have hg_ii : IntervalIntegrable
        (fun t : ℝ ↦ min 1 (T / (2 * Real.pi)) * t ^ (-α)) volume 0 (T / 4) :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -α)).const_mul _
    have hquarter_le :
        (∫ t in (0 : ℝ)..(T / 4), min 1 (T / (2 * Real.pi)) * t ^ (-α)) ≤
          ∫ t in (0 : ℝ)..(T / 4), F t := by
      rw [intervalIntegral.integral_of_le (by linarith),
        intervalIntegral.integral_of_le (by linarith)]
      refine setIntegral_mono_ae_restrict hg_ii.1 hF_q1.1 ?_
      have hae_ne : ∀ᵐ t : ℝ ∂volume, t ≠ T / 4 := by rw [ae_iff]; simp
      filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hae_ne] with t ht hne
      exact norm_hardyCayleyBoundary_rpow_ge_on_quarter (T := T) hp hγ
        ⟨ht.1, lt_of_le_of_ne ht.2 hne⟩
    have heval :
        ∫ t in (0 : ℝ)..(T / 4), min 1 (T / (2 * Real.pi)) * t ^ (-α) =
          min 1 (T / (2 * Real.pi)) * ((T / 4) ^ (1 - α) / (1 - α)) := by
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith : -1 < -α)),
        show -α + 1 = 1 - α by ring, Real.zero_rpow (by linarith : 1 - α ≠ 0), sub_zero]
    have hT4_ge : min 1 (T / 4) ≤ (T / 4) ^ (1 - α) :=
      min_one_le_rpow_of_mem_Ioo (by linarith) ⟨by linarith, by linarith⟩
    have hc1_nn : 0 ≤ min 1 (T / (2 * Real.pi)) :=
      le_min zero_le_one (div_nonneg hT_pos.le (mul_nonneg zero_le_two Real.pi_pos.le))
    have hlow : min 1 (T / (2 * Real.pi)) * min 1 (T / 4) * (1 - α)⁻¹ ≤ ∫ t in (0 : ℝ)..T, F t :=
      calc min 1 (T / (2 * Real.pi)) * min 1 (T / 4) * (1 - α)⁻¹
          ≤ min 1 (T / (2 * Real.pi)) * ((T / 4) ^ (1 - α) / (1 - α)) := by
            rw [div_eq_mul_inv ((T / 4) ^ (1 - α)), ← mul_assoc]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT4_ge hc1_nn)
              (inv_nonneg.mpr (by linarith))
        _ ≤ ∫ t in (0 : ℝ)..(T / 4), F t := heval ▸ hquarter_le
        _ ≤ ∫ t in (0 : ℝ)..T, F t := by linarith
    calc K₀ * (1 - α)⁻¹ = T⁻¹ * (min 1 (T / (2 * Real.pi)) * min 1 (T / 4) * (1 - α)⁻¹) := by
          dsimp [K₀]; ring
      _ ≤ T⁻¹ * ∫ t in (0 : ℝ)..T, F t :=
          mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr hT_pos.le)
  refine ((tendsto_rpow_atTop (one_div_pos.mpr hp_pos)).comp hrpow_atTop).congr'
    (Eventually.of_forall fun γ ↦ ?_)
  change (‖hardyCayleyTest T p γ‖ ^ p) ^ (1 / p) = ‖hardyCayleyTest T p γ‖
  rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one]

end HardyTest

/-! ### 4. Real-Linear Riesz Test Family `f_γ`, Projections, and Exact `L^p` Norm -/

section RieszTestFamily

/-- The **Riesz test-function family** `f_γ = α Re g_γ + i β Im g_γ` on `AddCircle T`,
realized in `Lp ℂ (ENNReal.ofReal p) haarAddCircle` via
`((α + β) / 2) • g_γ + ((α - β) / 2) • star g_γ`. -/
def rieszTestFamily (T p γ α β : ℝ) [Fact (0 < T)] :
    Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T)) :=
  (((α + β) / 2 : ℝ) : ℂ) • hardyCayleyTest T p γ +
    (((α - β) / 2 : ℝ) : ℂ) • star (hardyCayleyTest T p γ)

/-- Definitional formula for `rieszTestFamily`. -/
theorem rieszTestFamily_def (T p γ α β : ℝ) [Fact (0 < T)] :
    rieszTestFamily T p γ α β =
      (((α + β) / 2 : ℝ) : ℂ) • hardyCayleyTest T p γ +
        (((α - β) / 2 : ℝ) : ℂ) • star (hardyCayleyTest T p γ) := by rfl

variable {T : ℝ} [hT : Fact (0 < T)]

private lemma linearComb_conj_eq_re_im (α β : ℝ) (z : ℂ) :
    (((α + β) / 2 : ℝ) : ℂ) * z + (((α - β) / 2 : ℝ) : ℂ) * star z =
      ((α * z.re : ℝ) : ℂ) + ((β * z.im : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext <;> simp <;> ring

/-- Almost-everywhere evaluation `rieszTestFamily T p γ α β = α Re g_γ + i β Im g_γ` for `1 < p`
and `γ ∈ (0, π / (2 * p))`. -/
theorem coeFn_rieszTestFamily {p γ : ℝ} (hp : 1 < p)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) (Real.pi / (2 * p))) (α β : ℝ) :
    ⇑(rieszTestFamily T p γ α β) =ᵐ[haarAddCircle] fun x ↦
      ((α * (hardyCayleyBoundary γ x).re : ℝ) : ℂ) +
        ((β * (hardyCayleyBoundary γ x).im : ℝ) : ℂ) * Complex.I := by
  set g := hardyCayleyTest T p γ
  filter_upwards [Lp.coeFn_add ((((α + β) / 2 : ℝ) : ℂ) • g) ((((α - β) / 2 : ℝ) : ℂ) • star g),
    Lp.coeFn_smul (((α + β) / 2 : ℝ) : ℂ) g, Lp.coeFn_smul (((α - β) / 2 : ℝ) : ℂ) (star g),
    Lp.coeFn_star g, coeFn_hardyCayleyTest (T := T) hp hγ] with x hadd hsm1 hsm2 hstar hg
  rw [rieszTestFamily_def, hadd, Pi.add_apply, hsm1, hsm2, Pi.smul_apply, Pi.smul_apply,
    hstar, Pi.star_apply, hg, smul_eq_mul, smul_eq_mul, linearComb_conj_eq_re_im]

private lemma fourierCoeff_lp_star {q : ℝ≥0∞}
    (h : Lp ℂ q (haarAddCircle (T := T))) (k : ℤ) :
    fourierCoeff (⇑(star h)) k = star (fourierCoeff h (-k)) := by
  rw [congr_fun (fourierCoeff_congr_ae (Lp.coeFn_star h)) k]
  simp only [fourierCoeff, Pi.star_apply, Complex.star_def, smul_eq_mul, ← integral_conj]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by
    dsimp only; rw [map_mul, ← fourier_neg, neg_neg])

private lemma fourierCoeff_lp_sub_local {q : ℝ≥0∞} (hq : 1 ≤ q)
    (f g : Lp ℂ q (haarAddCircle (T := T))) (k : ℤ) :
    fourierCoeff (f - g) k = fourierCoeff f k - fourierCoeff g k := by
  rw [congr_fun (fourierCoeff_congr_ae (Lp.coeFn_sub f g)) k,
    show ⇑f - ⇑g = ⇑f + (-1 : ℂ) • ⇑g by ext; simp [sub_eq_add_neg],
    congr_fun (fourierCoeff.add ((Lp.memLp f).integrable hq)
      (((Lp.memLp g).integrable hq).smul (-1 : ℂ))) k,
    Pi.add_apply, fourierCoeff.const_smul, smul_eq_mul]
  ring

private lemma circleRieszProj_star_hardyCayleyTest {p γ : ℝ} (hp : 1 < p)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) (Real.pi / (2 * p))) :
    circleRieszProj (star (hardyCayleyTest T p γ)) =
      @fourierLp T hT (ENNReal.ofReal p) ⟨ENNReal.one_le_ofReal.mpr hp.le⟩ 0 := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
  set g := hardyCayleyTest T p γ
  set e₀ : Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T)) := fourierLp (ENNReal.ofReal p) 0
  have he₀_mem : e₀ ∈ circleHardySubspace hp.le := by
    rw [mem_circleHardySubspace_iff]; intro n hn
    rw [congr_fun (fourierCoeff_congr_ae (coeFn_fourierLp (ENNReal.ofReal p) 0)) n,
      fourierCoeff_fourier, Pi.single_eq_of_ne hn.ne]
  have hdiff_proj : circleRieszProj (star g - e₀) = 0 := by
    apply eq_of_forall_fourierCoeff_eq (ENNReal.one_le_ofReal.mpr hp.le) ENNReal.ofReal_ne_top
    intro k
    rw [fourierCoeff_circleRieszProj hp (star g - e₀) k,
      congr_fun (fourierCoeff_congr_ae (Lp.coeFn_zero ℂ _ (haarAddCircle (T := T)))) k,
      show fourierCoeff (0 : AddCircle T → ℂ) k = 0 by simp [fourierCoeff]]
    split_ifs with hk
    · rw [fourierCoeff_lp_sub_local (ENNReal.one_le_ofReal.mpr hp.le) (star g) e₀ k,
        fourierCoeff_lp_star g k,
        congr_fun (fourierCoeff_congr_ae (coeFn_fourierLp (ENNReal.ofReal p) 0)) k,
        fourierCoeff_fourier]
      rcases eq_or_lt_of_le hk with rfl | hk_pos
      · rw [neg_zero, fourierCoeff_hardyCayleyTest_zero (T := T) hp hγ]; simp
      · rw [(mem_circleHardySubspace_iff.mp
            (hardyCayleyTest_mem_circleHardySubspace (T := T) hp hγ)) (-k) (neg_lt_zero.mpr hk_pos),
          Pi.single_eq_of_ne hk_pos.ne']; simp
    · rfl
  rw [circleRieszProj_sub hp, (circleRieszProj_eq_self_iff hp e₀).mpr he₀_mem,
    sub_eq_zero] at hdiff_proj
  exact hdiff_proj

/-- **Analytic Riesz projection of `rieszTestFamily`** (`1 < p`, `γ ∈ (0, π / (2 * p))`):
`P_+ f_γ = ((α + β) / 2) • g_γ + ((α - β) / 2) • e_0`. -/
theorem circleRieszProj_rieszTestFamily {p γ : ℝ} (hp : 1 < p)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) (Real.pi / (2 * p))) (α β : ℝ) :
    circleRieszProj (rieszTestFamily T p γ α β) =
      (((α + β) / 2 : ℝ) : ℂ) • hardyCayleyTest T p γ +
        (((α - β) / 2 : ℝ) : ℂ) •
          @fourierLp T hT (ENNReal.ofReal p) ⟨ENNReal.one_le_ofReal.mpr hp.le⟩ 0 := by
  rw [rieszTestFamily_def, circleRieszProj_add hp, circleRieszProj_smul hp,
    circleRieszProj_smul hp,
    (circleRieszProj_eq_self_iff hp _).mpr (hardyCayleyTest_mem_circleHardySubspace hp hγ),
    circleRieszProj_star_hardyCayleyTest hp hγ]

/-- **Co-analytic projection of `rieszTestFamily`** (`1 < p`, `γ ∈ (0, π / (2 * p))`):
`P_- f_γ = ((α - β) / 2) • (star g_γ - e_0)`. -/
theorem circleCoanalyticProj_rieszTestFamily {p γ : ℝ} (hp : 1 < p)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) (Real.pi / (2 * p))) (α β : ℝ) :
    circleCoanalyticProj (rieszTestFamily T p γ α β) =
      (((α - β) / 2 : ℝ) : ℂ) •
        (star (hardyCayleyTest T p γ) -
          @fourierLp T hT (ENNReal.ofReal p) ⟨ENNReal.one_le_ofReal.mpr hp.le⟩ 0) := by
  rw [circleCoanalyticProj_def, circleRieszProj_rieszTestFamily hp hγ α β, rieszTestFamily_def]
  module

/-- **Exact `L^p` norm formula for `rieszTestFamily`**:
`‖rieszTestFamily T p γ α β‖ = √(α² cos² γ + β² sin² γ) * ‖hardyCayleyTest T p γ‖`. -/
theorem norm_rieszTestFamily (p γ α β : ℝ) :
    ‖rieszTestFamily T p γ α β‖ =
      Real.sqrt (α ^ 2 * Real.cos γ ^ 2 + β ^ 2 * Real.sin γ ^ 2) * ‖hardyCayleyTest T p γ‖ := by
  by_cases h : 1 < p ∧ γ ∈ Set.Ioo (0 : ℝ) (Real.pi / (2 * p))
  · rcases h with ⟨hp, hγ⟩
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
    set c : ℝ := Real.sqrt (α ^ 2 * Real.cos γ ^ 2 + β ^ 2 * Real.sin γ ^ 2)
    have hc_nn : 0 ≤ c := Real.sqrt_nonneg _
    have hae : (fun x ↦ ‖rieszTestFamily T p γ α β x‖) =ᵐ[haarAddCircle]
        fun x ↦ ‖((c : ℂ) • hardyCayleyTest T p γ) x‖ := by
      filter_upwards [coeFn_rieszTestFamily (T := T) hp hγ α β,
        coeFn_hardyCayleyTest (T := T) hp hγ,
        Lp.coeFn_smul (c : ℂ) (hardyCayleyTest T p γ)] with x hf hg hsm
      rw [hf, hsm, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hc_nn, hg]
      exact norm_realLinear_hardyCayleyBoundary γ α β x
    rw [Lp.norm_def,
      eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) hae,
      ← Lp.norm_def, norm_smul, Complex.norm_real, Real.norm_of_nonneg hc_nn]
  · have hg0 : hardyCayleyTest T p γ = 0 := by
      rw [hardyCayleyTest_def, dite_eq_right_iff]
      exact fun hp ↦ (h hp).elim
    have hstar0 : star (0 : Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T))) = 0 := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_star (0 : Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T))),
        Lp.coeFn_zero ℂ (ENNReal.ofReal p) (haarAddCircle (T := T))] with x h1 h2
      rw [h1, h2, Pi.star_apply, h2, Pi.zero_apply, star_zero]
    simp [rieszTestFamily_def, hg0, hstar0]

end RieszTestFamily

/-! ### 5. Asymptotic Ratio Limit and Lower Bound on `bestReverseRieszConst` -/

section RatioLimit

variable {T : ℝ} [hT : Fact (0 < T)]

private lemma abs_rpow_pair_sub_le_of_one_le {s u v u₀ v₀ M : ℝ} (hs : 1 ≤ s)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hu₀ : 0 ≤ u₀) (hv₀ : 0 ≤ v₀) (hM : 0 ≤ M)
    (hdu : |u - u₀| ≤ M) (hdv : |v - v₀| ≤ M) :
    |(u ^ s + v ^ s) ^ (1 / s) - (u₀ ^ s + v₀ ^ s) ^ (1 / s)| ≤ (2 : ℝ) ^ (1 / s) * M := by
  have hs_pos : 0 < s := zero_lt_one.trans_le hs
  let _ : Fact (1 ≤ ENNReal.ofReal s) := ⟨ENNReal.one_le_ofReal.mpr hs⟩
  let w : PiLp (ENNReal.ofReal s) (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp (ENNReal.ofReal s) ![u, v]
  let w₀ : PiLp (ENNReal.ofReal s) (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp (ENNReal.ofReal s) ![u₀, v₀]
  have hw_norm : ‖w‖ = (u ^ s + v ^ s) ^ (1 / s) := by
    rw [PiLp.norm_eq_sum (by simp [ENNReal.toReal_ofReal hs_pos.le, hs_pos])]
    simp [w, Fin.sum_univ_two, ENNReal.toReal_ofReal hs_pos.le, abs_of_nonneg hu, abs_of_nonneg hv]
  have hw₀_norm : ‖w₀‖ = (u₀ ^ s + v₀ ^ s) ^ (1 / s) := by
    rw [PiLp.norm_eq_sum (by simp [ENNReal.toReal_ofReal hs_pos.le, hs_pos])]
    simp [w₀, Fin.sum_univ_two, ENNReal.toReal_ofReal hs_pos.le,
      abs_of_nonneg hu₀, abs_of_nonneg hv₀]
  have hdiff_norm : ‖w - w₀‖ ≤ (2 : ℝ) ^ (1 / s) * M := by
    rw [PiLp.norm_eq_sum (by simp [ENNReal.toReal_ofReal hs_pos.le, hs_pos])]
    simp only [w, w₀, Fin.sum_univ_two, ENNReal.toReal_ofReal hs_pos.le, Real.norm_eq_abs,
      WithLp.ofLp_sub, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    have hsum : |u - u₀| ^ s + |v - v₀| ^ s ≤ 2 * M ^ s := by
      linarith [Real.rpow_le_rpow (abs_nonneg _) hdu hs_pos.le,
        Real.rpow_le_rpow (abs_nonneg _) hdv hs_pos.le]
    exact (Real.rpow_le_rpow (by positivity) hsum (by positivity)).trans_eq
      (by rw [Real.mul_rpow zero_le_two (by positivity), ← Real.rpow_mul hM,
        mul_one_div_cancel hs_pos.ne', Real.rpow_one])
  rw [← hw_norm, ← hw₀_norm]
  exact (abs_norm_sub_norm_le w w₀).trans hdiff_norm

private lemma add_rpow_le_rpow_add_rpow_of_le_one {s a b : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ s ≤ a ^ s + b ^ s := by
  have h : a + b ≤ (a ^ s + b ^ s) ^ (1 / s) := by
    simpa only [Real.rpow_one, div_one] using Real.rpow_add_rpow_le ha hb hs0 hs1
  have hrpow := Real.rpow_le_rpow (add_nonneg ha hb) h hs0.le
  rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hs0.ne', Real.rpow_one] at hrpow

private lemma abs_rpow_sub_rpow_le_of_le_one {s x y : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |x ^ s - y ^ s| ≤ |x - y| ^ s := by
  rw [abs_le]
  have h1 : x ^ s - y ^ s ≤ |x - y| ^ s := by
    have hrpow : x ^ s ≤ (y + |x - y|) ^ s :=
      Real.rpow_le_rpow hx (by linarith [le_abs_self (x - y)]) hs0.le
    linarith [add_rpow_le_rpow_add_rpow_of_le_one hs0 hs1 hy (abs_nonneg (x - y))]
  have h2 : y ^ s - x ^ s ≤ |x - y| ^ s := by
    have hrpow : y ^ s ≤ (x + |x - y|) ^ s :=
      Real.rpow_le_rpow hy (by rw [abs_sub_comm]; linarith [le_abs_self (y - x)]) hs0.le
    linarith [add_rpow_le_rpow_add_rpow_of_le_one hs0 hs1 hx (abs_nonneg (x - y))]
  exact ⟨by linarith, h1⟩

private lemma ae_proj_norm_diff_le {p γ : ℝ} (hp : 1 < p)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) (Real.pi / (2 * p))) (α β : ℝ) :
    ∀ᵐ x : AddCircle T ∂haarAddCircle,
      |‖circleRieszProj (rieszTestFamily T p γ α β) x‖ -
          |(α + β) / 2| * ‖hardyCayleyTest T p γ x‖| ≤ |(α - β) / 2| ∧
        |‖circleCoanalyticProj (rieszTestFamily T p γ α β) x‖ -
          |(α - β) / 2| * ‖hardyCayleyTest T p γ x‖| ≤ |(α - β) / 2| := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
  set g := hardyCayleyTest T p γ
  set e₀ : Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T)) := fourierLp (ENNReal.ofReal p) 0
  set a : ℝ := (α + β) / 2
  set b : ℝ := (α - β) / 2
  rw [circleRieszProj_rieszTestFamily (T := T) hp hγ α β,
    circleCoanalyticProj_rieszTestFamily (T := T) hp hγ α β]
  filter_upwards [Lp.coeFn_add ((a : ℂ) • g) ((b : ℂ) • e₀),
    Lp.coeFn_smul (a : ℂ) g, Lp.coeFn_smul (b : ℂ) e₀,
    Lp.coeFn_smul (b : ℂ) (star g - e₀), Lp.coeFn_sub (star g) e₀,
    Lp.coeFn_star g, coeFn_fourierLp (T := T) (ENNReal.ofReal p) 0] with
    x hadd hsm_a hsm_b hsm_co hsub hstar he₀
  have he₀_one : e₀ x = 1 := by rw [he₀, fourier_zero]
  refine ⟨?_, ?_⟩
  · rw [hadd, Pi.add_apply, hsm_a, hsm_b, Pi.smul_apply, Pi.smul_apply, he₀_one,
      smul_eq_mul, smul_eq_mul, mul_one, show |a| * ‖g x‖ = ‖(a : ℂ) * g x‖ by simp]
    exact (abs_norm_sub_norm_le ((a : ℂ) * g x + (b : ℂ)) ((a : ℂ) * g x)).trans (by simp)
  · rw [hsm_co, Pi.smul_apply, hsub, Pi.sub_apply, hstar, Pi.star_apply, he₀_one,
      smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, ← mul_sub,
      ← norm_star (g x), abs_mul, abs_of_nonneg (abs_nonneg b)]
    exact (mul_le_mul_of_nonneg_left
      (abs_norm_sub_norm_le (star (g x) - (1 : ℂ)) (star (g x))) (abs_nonneg b)).trans (by simp)

private lemma norm_Lp_le_of_ae_bound {q C : ℝ} (hq : 1 ≤ q) (hC : 0 ≤ C)
    {h : Lp ℝ (ENNReal.ofReal q) (haarAddCircle (T := T))}
    (hae : ∀ᵐ x ∂haarAddCircle, ‖h x‖ ≤ C) : ‖h‖ ≤ C := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have hele : eLpNorm h (ENNReal.ofReal q) haarAddCircle ≤
      eLpNorm (fun _ : AddCircle T ↦ C) (ENNReal.ofReal q) haarAddCircle :=
    eLpNorm_mono_ae (Lp.aestronglyMeasurable h)
      (hae.mono fun _ hx ↦ by rwa [Real.norm_of_nonneg hC])
  have hconst : eLpNorm (fun _ : AddCircle T ↦ C) (ENNReal.ofReal q) haarAddCircle =
      ENNReal.ofReal C := by
    rw [eLpNorm_const _ (ENNReal.ofReal_pos.mpr hq_pos).ne' (IsProbabilityMeasure.ne_zero _),
      measure_univ, ENNReal.one_rpow, mul_one, Real.eNorm_eq_ofReal hC]
  rw [Lp.norm_def, ← ENNReal.toReal_ofReal hC]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hele.trans_eq hconst)

private lemma tendsto_div_of_abs_sub_le {R G : ℝ → ℝ} {γ₀ L : ℝ} (C : ℝ) (hγ₀ : 0 < γ₀)
    (hG : Tendsto G (𝓝[<] γ₀) atTop)
    (hbound : ∀ γ ∈ Set.Ioo (0 : ℝ) γ₀, |R γ - L * G γ| ≤ C) :
    Tendsto (fun γ ↦ R γ / G γ) (𝓝[<] γ₀) (𝓝 L) := by
  have hdiff : Tendsto (fun γ ↦ R γ / G γ - L) (𝓝[<] γ₀) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (tendsto_const_nhds.div_atTop hG : Tendsto (fun γ ↦ C / G γ) (𝓝[<] γ₀) (𝓝 0))
    filter_upwards [Ioo_mem_nhdsLT hγ₀, hG.eventually_gt_atTop 0] with γ hγ hG_pos
    rw [Real.norm_eq_abs, show R γ / G γ - L = (R γ - L * G γ) / G γ by field_simp [hG_pos.ne'],
      abs_div, abs_of_pos hG_pos]
    exact div_le_div_of_nonneg_right (hbound γ hγ) hG_pos.le
  simpa using hdiff.add (tendsto_const_nhds (x := L))

private lemma rpow_pair_sum_pos {α β : ℝ} (s : ℝ) (hαβ : α ≠ 0 ∨ β ≠ 0) :
    0 < |α + β| ^ s + |α - β| ^ s := by
  have hab_ne : α + β ≠ 0 ∨ α - β ≠ 0 := by
    by_contra! h0
    rcases hαβ with hα | hβ
    · exact hα (by linarith)
    · exact hβ (by linarith)
  rcases hab_ne with h1 | h2
  · exact add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos (abs_pos.mpr h1) s) (by positivity)
  · exact add_pos_of_nonneg_of_pos (by positivity) (Real.rpow_pos_of_pos (abs_pos.mpr h2) s)

private lemma sqrt_cos_sin_pos {p α β : ℝ} (hp : 1 < p) (hαβ : α ≠ 0 ∨ β ≠ 0) :
    0 < Real.sqrt (α ^ 2 * Real.cos (Real.pi / (2 * p)) ^ 2 +
      β ^ 2 * Real.sin (Real.pi / (2 * p)) ^ 2) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  set γ₀ : ℝ := Real.pi / (2 * p)
  have hγ₀_pos : 0 < γ₀ := by positivity
  have hγ₀_lt : γ₀ < Real.pi / 2 := by
    dsimp [γ₀]
    rw [div_lt_div_iff₀ (by positivity : 0 < 2 * p) zero_lt_two]; nlinarith [Real.pi_pos]
  have hcos_pos : 0 < Real.cos γ₀ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hγ₀_lt⟩
  have hsin_pos : 0 < Real.sin γ₀ :=
    Real.sin_pos_of_pos_of_lt_pi hγ₀_pos (hγ₀_lt.trans (by linarith [Real.pi_pos]))
  refine Real.sqrt_pos.mpr ?_
  rcases hαβ with hα | hβ
  · exact add_pos_of_pos_of_nonneg
      (mul_pos (sq_pos_of_ne_zero hα) (sq_pos_of_pos hcos_pos)) (by positivity)
  · exact add_pos_of_nonneg_of_pos (by positivity)
      (mul_pos (sq_pos_of_ne_zero hβ) (sq_pos_of_pos hsin_pos))

private lemma tendsto_rieszProjPairNorm_div_norm_hardyCayleyTest {p s α β : ℝ}
    (hp : 1 < p) (hs : 0 < s) (hαβ : α ≠ 0 ∨ β ≠ 0) :
    Tendsto (fun γ ↦
        rieszProjPairNorm p s (rieszTestFamily T p γ α β) / ‖hardyCayleyTest T p γ‖)
      (𝓝[<] (Real.pi / (2 * p)))
      (𝓝 (((|α + β| ^ s + |α - β| ^ s) ^ (1 / s)) / 2)) := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
  have hp_pos : 0 < p := zero_lt_one.trans hp
  set γ₀ : ℝ := Real.pi / (2 * p)
  have hγ₀_pos : 0 < γ₀ := by positivity
  set a : ℝ := (α + β) / 2
  set b : ℝ := (α - β) / 2
  set K : ℝ := (|a| ^ s + |b| ^ s) ^ (1 / s)
  have hsum_pos := rpow_pair_sum_pos s hαβ
  have hKs_eq : |a| ^ s + |b| ^ s = (|α + β| ^ s + |α - β| ^ s) / (2 : ℝ) ^ s := by
    dsimp [a, b]
    have h2 : |(2 : ℝ)| = 2 := by norm_num
    rw [abs_div, abs_div, h2, Real.div_rpow (abs_nonneg _) zero_le_two,
      Real.div_rpow (abs_nonneg _) zero_le_two, add_div]
  have hKs_pos : 0 < |a| ^ s + |b| ^ s := by rw [hKs_eq]; positivity
  have hK_pos : 0 < K := Real.rpow_pos_of_pos hKs_pos _
  have hK_eq : K = (|α + β| ^ s + |α - β| ^ s) ^ (1 / s) / 2 := by
    dsimp [K]
    rw [hKs_eq, Real.div_rpow hsum_pos.le (by positivity), ← Real.rpow_mul zero_le_two,
      mul_one_div_cancel hs.ne', Real.rpow_one]
  rw [← hK_eq]
  have hg_div := tendsto_norm_hardyCayleyTest_atTop (T := T) hp
  rcases le_or_gt 1 s with hs1 | hs1
  · refine tendsto_div_of_abs_sub_le ((2 : ℝ) ^ (1 / s) * |b|) hγ₀_pos hg_div fun γ hγ ↦ ?_
    set f := rieszTestFamily T p γ α β
    set g := hardyCayleyTest T p γ
    have hW₁ := memLp_rieszProjPair hp hs f
    have hW₀ : MemLp (fun x ↦ K * ‖g x‖) (ENNReal.ofReal p) (haarAddCircle (T := T)) :=
      (Lp.memLp g).norm.const_mul K
    let L₁ := hW₁.toLp _
    let L₀ := hW₀.toLp _
    have hL₁_norm : ‖L₁‖ = rieszProjPairNorm p s f := by
      rw [rieszProjPairNorm_def, Lp.norm_def, eLpNorm_congr_ae hW₁.coeFn_toLp]
    have hL₀_norm : ‖L₀‖ = K * ‖g‖ := by
      rw [Lp.norm_def, eLpNorm_congr_ae hW₀.coeFn_toLp, toReal_eLpNorm,
        show (fun x ↦ K * ‖g x‖) = K • fun x ↦ ‖g x‖ from rfl,
        lpNorm_const_smul, Real.nnNorm_of_nonneg hK_pos.le, NNReal.coe_mk,
        ← toReal_eLpNorm, eLpNorm_norm _ (Lp.aestronglyMeasurable g), ← Lp.norm_def]
    rw [← hL₁_norm, ← hL₀_norm]
    refine (abs_norm_sub_norm_le L₁ L₀).trans
      (norm_Lp_le_of_ae_bound hp.le (by positivity : 0 ≤ (2 : ℝ) ^ (1 / s) * |b|) ?_)
    filter_upwards [Lp.coeFn_sub L₁ L₀, hW₁.coeFn_toLp, hW₀.coeFn_toLp,
      ae_proj_norm_diff_le (T := T) hp hγ α β] with x hsub h1 h0 ⟨hdu, hdv⟩
    rw [hsub, Pi.sub_apply, h1, h0, Real.norm_eq_abs,
      show K * ‖g x‖ = ((|a| * ‖g x‖) ^ s + (|b| * ‖g x‖) ^ s) ^ (1 / s) by
        rw [Real.mul_rpow (abs_nonneg a) (norm_nonneg _),
          Real.mul_rpow (abs_nonneg b) (norm_nonneg _), ← add_mul,
          Real.mul_rpow hKs_pos.le (by positivity),
          ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hs.ne', Real.rpow_one]]
    exact abs_rpow_pair_sub_le_of_one_le hs1 (norm_nonneg _) (norm_nonneg _)
      (by positivity) (by positivity) (abs_nonneg b) hdu hdv
  · set q : ℝ := p / s
    have hq_gt : 1 < q := (one_lt_div hs).mpr (hs1.trans hp)
    have hq_pos : 0 < q := zero_lt_one.trans hq_gt
    have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq_pos).ne'
    have hqtop : ENNReal.ofReal q ≠ ∞ := ENNReal.ofReal_ne_top
    let _ : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr hq_gt.le⟩
    have hKs_id : K ^ s = |a| ^ s + |b| ^ s := by
      dsimp [K]; rw [← Real.rpow_mul hKs_pos.le, one_div_mul_cancel hs.ne', Real.rpow_one]
    have hpow_tend : Tendsto (fun γ ↦
        rieszProjPairNorm p s (rieszTestFamily T p γ α β) ^ s / (‖hardyCayleyTest T p γ‖ ^ s))
        (𝓝[<] γ₀) (𝓝 (K ^ s)) := by
      refine tendsto_div_of_abs_sub_le (2 * |b| ^ s) hγ₀_pos
        ((tendsto_rpow_atTop hs).comp hg_div) fun γ hγ ↦ ?_
      set f := rieszTestFamily T p γ α β
      set g := hardyCayleyTest T p γ
      let Z₁ : AddCircle T → ℝ :=
        fun x ↦ ‖circleRieszProj f x‖ ^ s + ‖circleCoanalyticProj f x‖ ^ s
      let Z₀ : AddCircle T → ℝ := fun x ↦ K ^ s * ‖g x‖ ^ s
      have hZ₁_meas : AEStronglyMeasurable Z₁ haarAddCircle := by
        refine (((memLp_rieszProjPair hp hs f).aestronglyMeasurable.aemeasurable.pow_const
          s).aestronglyMeasurable).congr (Eventually.of_forall fun x ↦ ?_)
        dsimp only [Z₁]
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hs.ne', Real.rpow_one]
      have hZ₀_meas : AEStronglyMeasurable Z₀ haarAddCircle :=
        ((((Lp.memLp g).norm.aestronglyMeasurable.aemeasurable.pow_const s).const_mul
          (K ^ s))).aestronglyMeasurable
      have hZ₁_int : Integrable (fun x ↦ ‖Z₁ x‖ ^ q) haarAddCircle :=
        (integrable_rieszProjPair_rpow hp hs f).congr (Eventually.of_forall fun x ↦ by
          dsimp only [Z₁, q]; rw [Real.norm_of_nonneg (by positivity)])
      have hZ₀_int : Integrable (fun x ↦ ‖Z₀ x‖ ^ q) haarAddCircle := by
        have hg_int := (Lp.memLp g).integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp_pos).ne'
          ENNReal.ofReal_ne_top
        rw [ENNReal.toReal_ofReal hp_pos.le] at hg_int
        refine (hg_int.const_mul (K ^ p)).congr (Eventually.of_forall fun x ↦ ?_)
        dsimp only [Z₀, q]
        rw [Real.norm_of_nonneg (by positivity), Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul hK_pos.le, ← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ hs.ne']
      have hZ₁_lp : MemLp Z₁ (ENNReal.ofReal q) haarAddCircle := by
        rw [← memLp_norm_rpow_iff hZ₁_meas hq0 hqtop, ENNReal.div_self hq0 hqtop,
          ENNReal.toReal_ofReal hq_pos.le, memLp_one_iff_integrable]; exact hZ₁_int
      have hZ₀_lp : MemLp Z₀ (ENNReal.ofReal q) haarAddCircle := by
        rw [← memLp_norm_rpow_iff hZ₀_meas hq0 hqtop, ENNReal.div_self hq0 hqtop,
          ENNReal.toReal_ofReal hq_pos.le, memLp_one_iff_integrable]; exact hZ₀_int
      let L₁ := hZ₁_lp.toLp Z₁
      let L₀ := hZ₀_lp.toLp Z₀
      have hexp : p * q⁻¹ = s := by dsimp [q]; field_simp [hp_pos.ne', hs.ne']
      have hL₁_norm : ‖L₁‖ = rieszProjPairNorm p s f ^ s := by
        rw [Lp.norm_def, eLpNorm_congr_ae hZ₁_lp.coeFn_toLp, toReal_eLpNorm,
          lpNorm_eq_integral_norm_rpow_toReal hq0 hqtop hZ₁_meas, ENNReal.toReal_ofReal hq_pos.le]
        have hint_eq : ∫ x, ‖Z₁ x‖ ^ q ∂haarAddCircle = rieszProjPairNorm p s f ^ p := by
          rw [rieszProjPairNorm_rpow_eq_integral hp hs f]
          exact integral_congr_ae (Eventually.of_forall fun x ↦ by
            dsimp only [Z₁, q]; rw [Real.norm_of_nonneg (by positivity)])
        rw [hint_eq, ← Real.rpow_mul (rieszProjPairNorm_nonneg p s f), hexp]
      have hL₀_norm : ‖L₀‖ = K ^ s * ‖g‖ ^ s := by
        rw [Lp.norm_def, eLpNorm_congr_ae hZ₀_lp.coeFn_toLp, toReal_eLpNorm,
          lpNorm_eq_integral_norm_rpow_toReal hq0 hqtop hZ₀_meas, ENNReal.toReal_ofReal hq_pos.le]
        have hint_eq : ∫ x, ‖Z₀ x‖ ^ q ∂haarAddCircle = K ^ p * ‖g‖ ^ p := by
          rw [norm_Lp_rpow_eq_integral hp_pos g, ← MeasureTheory.integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          dsimp only [Z₀, q]
          rw [Real.norm_of_nonneg (by positivity), Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_mul hK_pos.le, ← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ hs.ne']
        have hKp_nn : 0 ≤ K ^ p := Real.rpow_nonneg hK_pos.le _
        have hgp_nn : 0 ≤ ‖g‖ ^ p := Real.rpow_nonneg (norm_nonneg g) _
        rw [hint_eq, Real.mul_rpow hKp_nn hgp_nn,
          ← Real.rpow_mul hK_pos.le, ← Real.rpow_mul (norm_nonneg g), hexp]
      rw [← hL₁_norm, ← hL₀_norm]
      refine (abs_norm_sub_norm_le L₁ L₀).trans
        (norm_Lp_le_of_ae_bound hq_gt.le (by positivity : 0 ≤ 2 * |b| ^ s) ?_)
      filter_upwards [Lp.coeFn_sub L₁ L₀, hZ₁_lp.coeFn_toLp, hZ₀_lp.coeFn_toLp,
        ae_proj_norm_diff_le (T := T) hp hγ α β] with x hsub h1 h0 ⟨hdu, hdv⟩
      rw [hsub, Pi.sub_apply, h1, h0, Real.norm_eq_abs]
      dsimp only [Z₁, Z₀]
      rw [hKs_id, add_mul, ← Real.mul_rpow (abs_nonneg a) (norm_nonneg _),
        ← Real.mul_rpow (abs_nonneg b) (norm_nonneg _)]
      have h1_le := (abs_rpow_sub_rpow_le_of_le_one hs hs1.le (norm_nonneg _) (by positivity)).trans
        (Real.rpow_le_rpow (abs_nonneg _) hdu hs.le)
      have h2_le := (abs_rpow_sub_rpow_le_of_le_one hs hs1.le (norm_nonneg _) (by positivity)).trans
        (Real.rpow_le_rpow (abs_nonneg _) hdv hs.le)
      have htri : |(‖circleRieszProj f x‖ ^ s + ‖circleCoanalyticProj f x‖ ^ s) -
          ((|a| * ‖g x‖) ^ s + (|b| * ‖g x‖) ^ s)| ≤
          |‖circleRieszProj f x‖ ^ s - (|a| * ‖g x‖) ^ s| +
            |‖circleCoanalyticProj f x‖ ^ s - (|b| * ‖g x‖) ^ s| := by
        rw [show (‖circleRieszProj f x‖ ^ s + ‖circleCoanalyticProj f x‖ ^ s) -
            ((|a| * ‖g x‖) ^ s + (|b| * ‖g x‖) ^ s) =
            (‖circleRieszProj f x‖ ^ s - (|a| * ‖g x‖) ^ s) +
              (‖circleCoanalyticProj f x‖ ^ s - (|b| * ‖g x‖) ^ s) by ring]
        exact abs_add_le _ _
      linarith
    have hrpow_cont := (Real.continuousAt_rpow_const (K ^ s) (1 / s)
      (Or.inl (Real.rpow_pos_of_pos hK_pos s).ne')).tendsto.comp hpow_tend
    rw [← Real.rpow_mul hK_pos.le, mul_one_div_cancel hs.ne', Real.rpow_one] at hrpow_cont
    refine hrpow_cont.congr' ?_
    filter_upwards [hg_div.eventually_gt_atTop 0] with γ hg_pos
    change (rieszProjPairNorm p s (rieszTestFamily T p γ α β) ^ s /
        ‖hardyCayleyTest T p γ‖ ^ s) ^ (1 / s) =
      rieszProjPairNorm p s (rieszTestFamily T p γ α β) / ‖hardyCayleyTest T p γ‖
    rw [← Real.div_rpow (rieszProjPairNorm_nonneg p s _) hg_pos.le s,
      ← Real.rpow_mul (div_nonneg (rieszProjPairNorm_nonneg p s _) hg_pos.le),
      mul_one_div_cancel hs.ne', Real.rpow_one]

/-- **Asymptotic projection-to-norm ratio limit** (`1 < p`, `0 < s`, `α ≠ 0 ∨ β ≠ 0`):
as `γ → (π / (2 * p))⁻`, `rieszProjPairNorm p s f_γ / ‖f_γ‖` converges to
`(|α + β|^s + |α - β|^s)^{1/s} / (2 √(α² cos²(π/(2p)) + β² sin²(π/(2p))))`. -/
theorem tendsto_rieszProjPairNorm_div_norm_rieszTestFamily {p s α β : ℝ}
    (hp : 1 < p) (hs : 0 < s) (hαβ : α ≠ 0 ∨ β ≠ 0) :
    Tendsto (fun γ ↦ rieszProjPairNorm p s (rieszTestFamily T p γ α β) /
        ‖rieszTestFamily T p γ α β‖)
      (𝓝[<] (Real.pi / (2 * p)))
      (𝓝 ((|α + β| ^ s + |α - β| ^ s) ^ (1 / s) /
        (2 * Real.sqrt (α ^ 2 * Real.cos (Real.pi / (2 * p)) ^ 2 +
          β ^ 2 * Real.sin (Real.pi / (2 * p)) ^ 2)))) := by
  have hS_cont : Continuous (fun γ : ℝ ↦
      Real.sqrt (α ^ 2 * Real.cos γ ^ 2 + β ^ 2 * Real.sin γ ^ 2)) := by fun_prop
  have hS_tend := (hS_cont.tendsto (Real.pi / (2 * p))).mono_left
    (nhdsWithin_le_nhds (s := Set.Iio (Real.pi / (2 * p))))
  have hdiv := (tendsto_rieszProjPairNorm_div_norm_hardyCayleyTest (T := T) hp hs hαβ).div
    hS_tend (sqrt_cos_sin_pos hp hαβ).ne'
  rw [div_div] at hdiv
  refine hdiv.congr fun γ ↦ ?_
  dsimp only [Pi.div_apply]
  rw [norm_rieszTestFamily, div_mul_eq_div_div_swap]

/-- **Universal two-parameter lower bound on `bestReverseRieszConst`** (`1 < p`, `0 < s`,
`α ≠ 0 ∨ β ≠ 0`). -/
theorem div_rieszTestRatio_le_bestReverseRieszConst {p s α β : ℝ}
    (hp : 1 < p) (hs : 0 < s) (hαβ : α ≠ 0 ∨ β ≠ 0) :
    2 * Real.sqrt (α ^ 2 * Real.cos (Real.pi / (2 * p)) ^ 2 +
        β ^ 2 * Real.sin (Real.pi / (2 * p)) ^ 2) /
      (|α + β| ^ s + |α - β| ^ s) ^ (1 / s) ≤
      bestReverseRieszConst T p s := by
  have hnum_pos : 0 < (|α + β| ^ s + |α - β| ^ s) ^ (1 / s) :=
    Real.rpow_pos_of_pos (rpow_pair_sum_pos s hαβ) _
  have hden_pos : 0 < 2 * Real.sqrt (α ^ 2 * Real.cos (Real.pi / (2 * p)) ^ 2 +
      β ^ 2 * Real.sin (Real.pi / (2 * p)) ^ 2) :=
    mul_pos zero_lt_two (sqrt_cos_sin_pos hp hαβ)
  have hlim_pos := div_pos hnum_pos hden_pos
  have htend := tendsto_rieszProjPairNorm_div_norm_rieszTestFamily (T := T) hp hs hαβ
  have hinv_tend : Tendsto
      (fun γ ↦ ‖rieszTestFamily T p γ α β‖ /
        rieszProjPairNorm p s (rieszTestFamily T p γ α β))
      (𝓝[<] (Real.pi / (2 * p)))
      (𝓝 (2 * Real.sqrt (α ^ 2 * Real.cos (Real.pi / (2 * p)) ^ 2 +
          β ^ 2 * Real.sin (Real.pi / (2 * p)) ^ 2) /
        (|α + β| ^ s + |α - β| ^ s) ^ (1 / s))) := by
    simpa only [inv_div] using htend.inv₀ hlim_pos.ne'
  refine le_of_tendsto hinv_tend ?_
  filter_upwards [htend.eventually (Ioi_mem_nhds hlim_pos)] with γ hγ_pos
  have hpair_ne : rieszProjPairNorm p s (rieszTestFamily T p γ α β) ≠ 0 := by
    intro h0; simp [h0] at hγ_pos
  exact div_le_bestReverseRieszConst hp hs hpair_ne

end RatioLimit

end Papers.arxiv_2408_02453
