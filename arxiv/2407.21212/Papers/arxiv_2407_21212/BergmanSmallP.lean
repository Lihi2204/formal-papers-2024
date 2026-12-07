module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Iván Jiménez and Dragan Vukotić, "Non-normable spaces of analytic functions",
arXiv:2407.21212 (v2), https://arxiv.org/abs/2407.21212v2. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2407_21212.Preliminaries

import Papers.arxiv_2407_21212.BergmanLargeP
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Bergman Space Counterexample for $0 < p < 1 / 2$ and Full Range $0 < p < 1$

Formalizes the elementary power inequality, the second Bergman
counterexample family (`0 < p < 1 / 2`, ), and the combined full-range
triangle-inequality failure (`0 < p < 1`) in Section 3.2 of
Iván Jiménez and Dragan Vukotić, *Non-normable spaces of analytic functions* (`arXiv:2407.21212v2`),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Elementary power inequality**:
  for `a, b > 0` and `q > 1`, `|a - b| ^ q ≤ |a ^ q - b ^ q|`.
* **Second Bergman family (`0 < p < 1 / 2`, )**:
  using the principal branch of the complex power on $\mathbb{D}$, the functions
  `f(z) = (1 + z) ^ (4 / p)` and `g(z) = -f(-z) = -(1 - z) ^ (4 / p)` belong to
  `Complex.DiskBergmanSpace p` with `f.quasiNorm ^ p = g.quasiNorm ^ p = 10 / 3` and
  `(f + g).quasiNorm ^ p ≥ 2 ^ 8 / (15 * π) > 2 ^ p * (10 / 3)`, whence
  `f.quasiNorm + g.quasiNorm < (f + g).quasiNorm` for all `0 < p < 1 / 2` (and in fact up to the
  exact threshold `p < log (128 / (25 * π)) / log 2`, which strictly exceeds `1 / 2`).
* **Full quasi-normed range (`0 < p < 1`)**:
  combining the `0 < p < 1 / 2` and `1 / 2 ≤ p < 1` families yields explicit pairs violating the
  triangle inequality in `Complex.DiskBergmanSpace p` for every `0 < p < 1`.

## Main declarations

* `Papers.arxiv_2407_21212.abs_rpow_sub_rpow_ge_of_nonneg`,
  `Papers.arxiv_2407_21212.abs_rpow_sub_rpow_ge`:
  elementary inequality `|a - b| ^ q ≤ |a ^ q - b ^ q|`.
* `Papers.arxiv_2407_21212.differentiableOn_bergmanSmallF`,
  `Papers.arxiv_2407_21212.memLp_bergmanSmallF`,
  `Papers.arxiv_2407_21212.bergmanSmallF`, `Papers.arxiv_2407_21212.bergmanSmallG`,
  `Papers.arxiv_2407_21212.quasiNorm_bergmanSmallG_eq`,
  `Papers.arxiv_2407_21212.bergmanSmallF_quasiNorm_rpow`,
  `Papers.arxiv_2407_21212.bergmanSmallG_quasiNorm_rpow`:
  second Bergman counterexample family and exact $A^2$-reduced quasi-norm formulas.
* `Papers.arxiv_2407_21212.integral_one_add_norm_sq_mul_abs_re`,
  `Papers.arxiv_2407_21212.bergmanSmallF_add_bergmanSmallG_quasiNorm_rpow_ge`,
  `Papers.arxiv_2407_21212.two_rpow_mul_ten_div_three_lt_iff`,
  `Papers.arxiv_2407_21212.one_half_lt_bergmanSmallThreshold`:
  polar-coordinate area integral `2 ^ 8 / (15 * π)`, lower bound on `(f + g).quasiNorm ^ p`, and
  exact threshold `p < log (128 / (25 * π)) / log 2` for `2 ^ p * (10 / 3) < 2 ^ 8 / (15 * π)`.
* `Papers.arxiv_2407_21212.bergman_small_p_triangle_inequality_fails`,
  `Papers.arxiv_2407_21212.bergman_small_p_triangle_inequality_fails_of_lt_threshold`:
  strict failure of the triangle inequality for `0 < p < 1 / 2` and up to
  the exact threshold.
* `Papers.arxiv_2407_21212.bergman_triangle_inequality_fails`:
  combined triangle-inequality failure in `Complex.DiskBergmanSpace p` for all `0 < p < 1`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2407.21212v2`, Section 3.2,
):
* :
  `Papers.arxiv_2407_21212.abs_rpow_sub_rpow_ge_of_nonneg`,
  `Papers.arxiv_2407_21212.abs_rpow_sub_rpow_ge`.
* :
  `Papers.arxiv_2407_21212.bergmanSmallF`, `Papers.arxiv_2407_21212.bergmanSmallG`,
  `Papers.arxiv_2407_21212.bergmanSmallF_quasiNorm_rpow`,
  `Papers.arxiv_2407_21212.integral_one_add_norm_sq_mul_abs_re`,
  `Papers.arxiv_2407_21212.bergmanSmallF_add_bergmanSmallG_quasiNorm_rpow_ge`,
  `Papers.arxiv_2407_21212.two_rpow_mul_ten_div_three_lt_iff`,
  `Papers.arxiv_2407_21212.one_half_lt_bergmanSmallThreshold`,
  `Papers.arxiv_2407_21212.bergman_small_p_triangle_inequality_fails`,
  `Papers.arxiv_2407_21212.bergman_small_p_triangle_inequality_fails_of_lt_threshold`.
*  (full range `0 < p < 1`):
  `Papers.arxiv_2407_21212.bergman_triangle_inequality_fails`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2407_21212

/-! ### Section 3.2: Elementary Power Inequality -/

section ElementaryInequality

private lemma rpow_sub_rpow_ge_of_le {u v q : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hq : 1 ≤ q) :
    (v - u) ^ q ≤ v ^ q - u ^ q := by
  rcases eq_or_lt_of_le (hu.trans huv) with hv0 | hv
  · have hu0 : u = 0 := le_antisymm (huv.trans_eq hv0.symm) hu
    have hq0 : q ≠ 0 := by linarith
    simp [← hv0, hu0, Real.zero_rpow hq0]
  · have hc0 : 0 ≤ v - u := sub_nonneg.mpr huv
    have hcv1 : v - u ≤ v := by linarith
    have h1 : ((v - u) / v) ^ q ≤ (v - u) / v :=
      Real.rpow_le_rpow_of_exponent_ge' (div_nonneg hc0 hv.le) ((div_le_one hv).mpr hcv1)
        zero_le_one hq |>.trans_eq (Real.rpow_one _)
    have h2 : (u / v) ^ q ≤ u / v :=
      Real.rpow_le_rpow_of_exponent_ge' (div_nonneg hu hv.le) ((div_le_one hv).mpr huv)
        zero_le_one hq |>.trans_eq (Real.rpow_one _)
    have hsum : ((v - u) / v) ^ q + (u / v) ^ q ≤ 1 := by
      calc
        ((v - u) / v) ^ q + (u / v) ^ q ≤ (v - u) / v + u / v := add_le_add h1 h2
        _ = v / v := by ring
        _ = 1 := div_self hv.ne'
    have hvq_pos : 0 < v ^ q := Real.rpow_pos_of_pos hv q
    have hmul := mul_le_mul_of_nonneg_right hsum hvq_pos.le
    rw [one_mul, add_mul, Real.div_rpow hc0 hv.le, Real.div_rpow hu hv.le,
      div_mul_cancel₀ _ hvq_pos.ne', div_mul_cancel₀ _ hvq_pos.ne'] at hmul
    linarith

/-- Nonnegative-exponent-`≥ 1` generalization of the elementary power inequality:
for `0 ≤ a`, `0 ≤ b`, and `1 ≤ q`, `|a - b| ^ q ≤ |a ^ q - b ^ q|`. -/
theorem abs_rpow_sub_rpow_ge_of_nonneg {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 1 ≤ q) :
    |a - b| ^ q ≤ |a ^ q - b ^ q| := by
  rcases le_total a b with hab | hba
  · have hp : a ^ q ≤ b ^ q := Real.rpow_le_rpow ha hab (by linarith)
    rw [abs_of_nonpos (sub_nonpos.mpr hab), neg_sub,
      abs_of_nonpos (sub_nonpos.mpr hp), neg_sub]
    exact rpow_sub_rpow_ge_of_le ha hab hq
  · have hp : b ^ q ≤ a ^ q := Real.rpow_le_rpow hb hba (by linarith)
    rw [abs_of_nonneg (sub_nonneg.mpr hba), abs_of_nonneg (sub_nonneg.mpr hp)]
    exact rpow_sub_rpow_ge_of_le hb hba hq

/-- Elementary power inequality: for `a, b > 0` and `q > 1`, `|a - b| ^ q ≤ |a ^ q - b ^ q|`. -/
theorem abs_rpow_sub_rpow_ge {a b q : ℝ} (ha : 0 < a) (hb : 0 < b) (hq : 1 < q) :
    |a - b| ^ q ≤ |a ^ q - b ^ q| :=
  abs_rpow_sub_rpow_ge_of_nonneg ha.le hb.le hq.le

end ElementaryInequality

/-! ### Section 3.2 (Second Family): Range $0 < p < 1 / 2$ -/

section SmallP

private lemma one_add_mem_slitPlane {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 1 + z ∈ slitPlane := by
  have hre : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  refine Or.inl ?_
  simp only [add_re, one_re]
  linarith [(abs_lt.mp (hre.trans_lt hz1)).1]

private lemma one_add_ne_zero {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 1 + z ≠ 0 :=
  slitPlane_ne_zero (one_add_mem_slitPlane hz)

private lemma one_sub_ne_zero {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 1 - z ≠ 0 := by
  intro h
  have hz1 : z = 1 := (sub_eq_zero.mp h).symm
  rw [hz1, mem_ball_zero_iff, norm_one] at hz
  exact lt_irrefl (1 : ℝ) hz

private lemma norm_one_add_le_two {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : ‖1 + z‖ ≤ 2 := by
  calc
    ‖1 + z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_add_le 1 z
    _ ≤ 1 + 1 := by simp [(mem_ball_zero_iff.mp hz).le]
    _ = 2 := by norm_num

/-- Holomorphicity of `z ↦ (1 + z) ^ (4 / p)` on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_bergmanSmallF (p : ℝ) :
    DifferentiableOn ℂ (fun z : ℂ ↦ (1 + z) ^ ((4 / p : ℝ) : ℂ)) (ball (0 : ℂ) 1) :=
  fun _ hz ↦
    ((differentiableAt_const (1 : ℂ)).add differentiableAt_id).cpow_const
      (one_add_mem_slitPlane hz) |>.differentiableWithinAt

/-- `L^p(diskAreaMeasure)` membership of `z ↦ (1 + z) ^ (4 / p)` for `0 < p`. -/
theorem memLp_bergmanSmallF {p : ℝ} (hp0 : 0 < p) :
    MemLp (fun z : ℂ ↦ (1 + z) ^ ((4 / p : ℝ) : ℂ)) (ENNReal.ofReal p) diskAreaMeasure := by
  have haesm : AEStronglyMeasurable (fun z : ℂ ↦ (1 + z) ^ ((4 / p : ℝ) : ℂ)) diskAreaMeasure :=
    aestronglyMeasurable_diskAreaMeasure_of_continuousOn
      (differentiableOn_bergmanSmallF p).continuousOn
  refine MemLp.of_bound haesm (2 ^ (4 / p)) ?_
  filter_upwards [ae_mem_ball_diskAreaMeasure] with z hz
  rw [Complex.norm_cpow_real]
  exact Real.rpow_le_rpow (norm_nonneg _) (norm_one_add_le_two hz) (by positivity)

/-- The second counterexample function `f(z) = (1 + z) ^ (4 / p)` in
`Complex.DiskBergmanSpace p` for `0 < p`. -/
def bergmanSmallF (p : ℝ) (hp0 : 0 < p) : DiskBergmanSpace p :=
  DiskBergmanSpace.mkOfDifferentiableOn p (fun z : ℂ ↦ (1 + z) ^ ((4 / p : ℝ) : ℂ))
    (differentiableOn_bergmanSmallF p) (memLp_bergmanSmallF hp0)

/-- Definitional expansion of `bergmanSmallF`. -/
theorem bergmanSmallF_def (p : ℝ) (hp0 : 0 < p) :
    bergmanSmallF p hp0 =
      DiskBergmanSpace.mkOfDifferentiableOn p (fun z : ℂ ↦ (1 + z) ^ ((4 / p : ℝ) : ℂ))
        (differentiableOn_bergmanSmallF p) (memLp_bergmanSmallF hp0) := by
  rfl

@[simp]
theorem bergmanSmallF_apply_of_mem (p : ℝ) (hp0 : 0 < p) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    bergmanSmallF p hp0 z = (1 + z) ^ ((4 / p : ℝ) : ℂ) := by
  rw [bergmanSmallF_def, DiskBergmanSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ hz]

/-- Outside `Metric.ball (0 : ℂ) 1`, `bergmanSmallF` vanishes. -/
theorem bergmanSmallF_apply_of_notMem (p : ℝ) (hp0 : 0 < p) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    bergmanSmallF p hp0 z = 0 := by
  rw [bergmanSmallF_def, DiskBergmanSpace.mkOfDifferentiableOn_apply_of_notMem _ _ _ _ hz]

/-- The companion counterexample function `g(z) = -f(-z) = -(1 - z) ^ (4 / p)` in
`Complex.DiskBergmanSpace p` for `0 < p`. -/
def bergmanSmallG (p : ℝ) (hp0 : 0 < p) : DiskBergmanSpace p :=
  -(compNegBergman p (bergmanSmallF p hp0))

/-- Definitional expansion of `bergmanSmallG`. -/
theorem bergmanSmallG_def (p : ℝ) (hp0 : 0 < p) :
    bergmanSmallG p hp0 = -(compNegBergman p (bergmanSmallF p hp0)) := by
  rfl

@[simp]
theorem bergmanSmallG_apply_of_mem (p : ℝ) (hp0 : 0 < p) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    bergmanSmallG p hp0 z = -((1 - z) ^ ((4 / p : ℝ) : ℂ)) := by
  have hneg : -z ∈ ball (0 : ℂ) 1 := by simpa [mem_ball_zero_iff, norm_neg] using hz
  rw [bergmanSmallG_def, DiskBergmanSpace.neg_apply, compNegBergman_apply_of_mem _ _ hz,
    bergmanSmallF_apply_of_mem _ _ hneg, ← sub_eq_add_neg]

/-- Outside `Metric.ball (0 : ℂ) 1`, `bergmanSmallG` vanishes. -/
theorem bergmanSmallG_apply_of_notMem (p : ℝ) (hp0 : 0 < p) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    bergmanSmallG p hp0 z = 0 :=
  (bergmanSmallG p hp0).apply_of_notMem hz

/-- The Bergman quasi-norm of `bergmanSmallG` coincides with that of `bergmanSmallF`. -/
@[simp]
theorem quasiNorm_bergmanSmallG_eq (p : ℝ) (hp0 : 0 < p) :
    (bergmanSmallG p hp0).quasiNorm = (bergmanSmallF p hp0).quasiNorm := by
  rw [bergmanSmallG_def, DiskBergmanSpace.quasiNorm_neg, quasiNorm_compNeg_bergman]

/-- Exact quasi-norm formula `(bergmanSmallF p hp0).quasiNorm ^ p = 10 / 3` obtained by reduction
to the $A^2(\mathbb{D})$ norm of `(1 + z) ^ 2 = 1 + 2 * z + z ^ 2`. -/
theorem bergmanSmallF_quasiNorm_rpow (p : ℝ) (hp0 : 0 < p) :
    (bergmanSmallF p hp0).quasiNorm ^ p = 10 / 3 := by
  let a : ℕ → ℂ := fun n ↦ if n = 0 then 1 else if n = 1 then 2 else if n = 2 then 1 else 0
  let P : DiskBergmanSpace 2 := ∑ n ∈ Finset.range 3, a n • DiskBergmanSpace.monomial 2 n
  have h2 : Fact (1 ≤ (2 : ℝ)) := ⟨by norm_num⟩
  have hP_norm : ‖P‖ ^ 2 = 10 / 3 := by
    rw [DiskBergmanSpace.norm_sum_smul_monomial_sq (Finset.range 3) a, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [a]
    norm_num
  have hP_val : ∀ z ∈ ball (0 : ℂ) 1, P z = (1 + z) ^ 2 := fun z hz ↦ by
    dsimp only [P]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [DiskBergmanSpace.add_apply, DiskBergmanSpace.smul_apply,
      DiskBergmanSpace.monomial_apply_of_mem _ _ hz, a]
    norm_num
    ring
  have hP_int : ‖P‖ ^ 2 = ∫ z : ℂ, ‖P z‖ ^ 2 ∂diskAreaMeasure := by
    simpa only [Real.rpow_two] using DiskBergmanSpace.norm_rpow_eq_integral P
  rw [DiskBergmanSpace.quasiNorm_rpow_eq_integral hp0 (bergmanSmallF p hp0)]
  have hcongr :
      ∫ z : ℂ, ‖bergmanSmallF p hp0 z‖ ^ p ∂diskAreaMeasure =
        ∫ z : ℂ, ‖P z‖ ^ 2 ∂diskAreaMeasure := by
    refine integral_congr_ae (ae_mem_ball_diskAreaMeasure.mono fun z hz ↦ ?_)
    dsimp only
    rw [bergmanSmallF_apply_of_mem p hp0 hz, hP_val z hz, Complex.norm_cpow_real,
      ← Real.rpow_mul (norm_nonneg _), div_mul_cancel₀ 4 hp0.ne',
      show (4 : ℝ) = (2 : ℕ) * (2 : ℕ) by norm_num, Real.rpow_mul (norm_nonneg _),
      Real.rpow_natCast, Real.rpow_natCast, norm_pow]
  rw [hcongr, ← hP_int, hP_norm]

/-- Exact quasi-norm formula `(bergmanSmallG p hp0).quasiNorm ^ p = 10 / 3`. -/
theorem bergmanSmallG_quasiNorm_rpow (p : ℝ) (hp0 : 0 < p) :
    (bergmanSmallG p hp0).quasiNorm ^ p = 10 / 3 := by
  rw [quasiNorm_bergmanSmallG_eq, bergmanSmallF_quasiNorm_rpow]

/-- Exact normalized area integral
`8 * ∫ z, (1 + ‖z‖ ^ 2) * |z.re| ∂diskAreaMeasure = 2 ^ 8 / (15 * Real.pi)`. -/
theorem integral_one_add_norm_sq_mul_abs_re :
    8 * ∫ z : ℂ, (1 + ‖z‖ ^ 2) * |z.re| ∂diskAreaMeasure = (2 ^ 8 : ℝ) / (15 * Real.pi) := by
  have hcont : Continuous fun z : ℂ ↦ (1 + ‖z‖ ^ 2) * |z.re| := by fun_prop
  have hint : Integrable (fun z : ℂ ↦ (1 + ‖z‖ ^ 2) * |z.re|) diskAreaMeasure :=
    integrable_diskAreaMeasure_iff.mpr <|
      (hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set
        ball_subset_closedBall
  have hcos : ∫ θ in (0 : ℝ)..(2 * Real.pi), |Real.cos θ| = 4 := by
    let f : ℝ → ℝ := fun θ ↦ |Real.cos θ|
    have hf_cont : Continuous f := Real.continuous_cos.abs
    have hf_int : ∀ a b : ℝ, IntervalIntegrable f volume a b :=
      fun a b ↦ hf_cont.intervalIntegrable a b
    have hf_per : Function.Periodic f Real.pi := fun θ ↦ by simp [f, Real.cos_add_pi]
    have hsplit : ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ = 2 * ∫ θ in (0 : ℝ)..Real.pi, f θ := by
      have hz := hf_per.intervalIntegral_add_zsmul_eq (2 : ℤ) 0 hf_int
      simpa only [zero_add, zsmul_eq_mul, Int.cast_ofNat] using hz
    have hshift : ∫ θ in (0 : ℝ)..Real.pi, f θ = ∫ θ in (-Real.pi / 2)..(Real.pi / 2), f θ := by
      have heq := hf_per.intervalIntegral_add_eq 0 (-Real.pi / 2)
      rw [zero_add, show -Real.pi / 2 + Real.pi = Real.pi / 2 by ring] at heq
      exact heq
    have hcongr : ∫ θ in (-Real.pi / 2)..(Real.pi / 2), f θ =
        ∫ θ in (-Real.pi / 2)..(Real.pi / 2), Real.cos θ := by
      refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
      rw [uIcc_of_le (by linarith [Real.pi_pos])] at hθ
      have hnonneg : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], hθ.2⟩
      exact abs_of_nonneg hnonneg
    rw [hsplit, hshift, hcongr, integral_cos, neg_div, Real.sin_neg, Real.sin_pi_div_two]
    norm_num
  have havg : ∀ r ∈ Ioo (0 : ℝ) 1,
      2 * r * Real.circleAverage (fun z : ℂ ↦ (1 + ‖z‖ ^ 2) * |z.re|) 0 r =
        (4 / Real.pi) * (r ^ 2 + r ^ 4) := fun r hr ↦ by
    have hpt : ∀ θ : ℝ,
        (1 + ‖circleMap 0 r θ‖ ^ 2) * |(circleMap 0 r θ).re| =
          ((1 + r ^ 2) * r) * |Real.cos θ| := fun θ ↦ by
      have hnorm : ‖circleMap 0 r θ‖ = r := by rw [norm_circleMap_zero, abs_of_pos hr.1]
      have hre : (circleMap 0 r θ).re = r * Real.cos θ := by
        simp [circleMap, Complex.exp_mul_I, Complex.cos_ofReal_re]
      rw [hnorm, hre, abs_mul, abs_of_pos hr.1]
      ring
    rw [Real.circleAverage_def, smul_eq_mul]
    simp_rw [hpt, intervalIntegral.integral_const_mul, hcos]
    field_simp [Real.pi_pos.ne']
  rw [integral_diskAreaMeasure_eq_integral_circleAverage_real hint,
    setIntegral_congr_fun measurableSet_Ioo havg, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((continuous_pow 2).intervalIntegrable 0 1)
      ((continuous_pow 4).intervalIntegrable 0 1),
    integral_pow, integral_pow]
  norm_num
  ring

/-- Polar lower bound
`(2 ^ 8 : ℝ) / (15 * Real.pi) ≤ (bergmanSmallF p hp0 + bergmanSmallG p hp0).quasiNorm ^ p`
for every `0 < p < 1`. -/
theorem bergmanSmallF_add_bergmanSmallG_quasiNorm_rpow_ge {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (2 ^ 8 : ℝ) / (15 * Real.pi) ≤
      (bergmanSmallF p hp0 + bergmanSmallG p hp0).quasiNorm ^ p := by
  have hcont : Continuous fun z : ℂ ↦ 8 * (1 + ‖z‖ ^ 2) * |z.re| := by fun_prop
  have hint : Integrable (fun z : ℂ ↦ 8 * (1 + ‖z‖ ^ 2) * |z.re|) diskAreaMeasure :=
    integrable_diskAreaMeasure_iff.mpr <|
      (hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set
        ball_subset_closedBall
  have hlow_eq :
      (2 ^ 8 : ℝ) / (15 * Real.pi) = ∫ z : ℂ, 8 * (1 + ‖z‖ ^ 2) * |z.re| ∂diskAreaMeasure := by
    rw [← integral_one_add_norm_sq_mul_abs_re, ← integral_const_mul]
    congr 1; funext z; ring
  have hpt : ∀ z ∈ ball (0 : ℂ) 1,
      8 * (1 + ‖z‖ ^ 2) * |z.re| ≤ ‖(bergmanSmallF p hp0 + bergmanSmallG p hp0) z‖ ^ p := by
    intro z hz
    have h1p_pos : 0 < ‖1 + z‖ ^ 4 := pow_pos (norm_pos_iff.mpr (one_add_ne_zero hz)) 4
    have h1m_pos : 0 < ‖1 - z‖ ^ 4 := pow_pos (norm_pos_iff.mpr (one_sub_ne_zero hz)) 4
    have h1p_rpow : ‖(1 + z) ^ ((4 / p : ℝ) : ℂ)‖ = (‖1 + z‖ ^ 4) ^ (1 / p) := by
      rw [Complex.norm_cpow_real, ← Real.rpow_natCast ‖1 + z‖ 4, ← Real.rpow_mul (norm_nonneg _),
        Nat.cast_ofNat, mul_one_div]
    have h1m_rpow : ‖(1 - z) ^ ((4 / p : ℝ) : ℂ)‖ = (‖1 - z‖ ^ 4) ^ (1 / p) := by
      rw [Complex.norm_cpow_real, ← Real.rpow_natCast ‖1 - z‖ 4, ← Real.rpow_mul (norm_nonneg _),
        Nat.cast_ofNat, mul_one_div]
    have hlem : |‖1 + z‖ ^ 4 - ‖1 - z‖ ^ 4| ^ (1 / p) ≤
        |(‖1 + z‖ ^ 4) ^ (1 / p) - (‖1 - z‖ ^ 4) ^ (1 / p)| :=
      abs_rpow_sub_rpow_ge h1p_pos h1m_pos ((one_lt_div hp0).mpr hp1)
    have hpow : |‖1 + z‖ ^ 4 - ‖1 - z‖ ^ 4| ≤
        |(‖1 + z‖ ^ 4) ^ (1 / p) - (‖1 - z‖ ^ 4) ^ (1 / p)| ^ p := by
      have hp_rpow := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) hlem hp0.le
      rwa [← Real.rpow_mul (abs_nonneg _), one_div_mul_cancel hp0.ne', Real.rpow_one] at hp_rpow
    have htri : |(‖1 + z‖ ^ 4) ^ (1 / p) - (‖1 - z‖ ^ 4) ^ (1 / p)| ≤
        ‖(bergmanSmallF p hp0 + bergmanSmallG p hp0) z‖ := by
      rw [DiskBergmanSpace.add_apply, bergmanSmallF_apply_of_mem p hp0 hz,
        bergmanSmallG_apply_of_mem p hp0 hz, ← sub_eq_add_neg, ← h1p_rpow, ← h1m_rpow]
      exact abs_norm_sub_norm_le _ _
    have htri_p : |(‖1 + z‖ ^ 4) ^ (1 / p) - (‖1 - z‖ ^ 4) ^ (1 / p)| ^ p ≤
        ‖(bergmanSmallF p hp0 + bergmanSmallG p hp0) z‖ ^ p :=
      Real.rpow_le_rpow (abs_nonneg _) htri hp0.le
    have halg : |‖1 + z‖ ^ 4 - ‖1 - z‖ ^ 4| = 8 * (1 + ‖z‖ ^ 2) * |z.re| := by
      have hsq_p : ‖1 + z‖ ^ 2 = 1 + ‖z‖ ^ 2 + 2 * z.re := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← Complex.normSq_eq_norm_sq,
          Complex.normSq_apply]
        simp only [add_re, add_im, one_re, one_im]
        ring
      have hsq_m : ‖1 - z‖ ^ 2 = 1 + ‖z‖ ^ 2 - 2 * z.re := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← Complex.normSq_eq_norm_sq,
          Complex.normSq_apply]
        simp only [sub_re, sub_im, one_re, one_im, zero_sub]
        ring
      have h4_eq : ‖1 + z‖ ^ 4 - ‖1 - z‖ ^ 4 = 8 * (1 + ‖z‖ ^ 2) * z.re := by
        calc
          ‖1 + z‖ ^ 4 - ‖1 - z‖ ^ 4 = (‖1 + z‖ ^ 2) ^ 2 - (‖1 - z‖ ^ 2) ^ 2 := by ring
          _ = (1 + ‖z‖ ^ 2 + 2 * z.re) ^ 2 - (1 + ‖z‖ ^ 2 - 2 * z.re) ^ 2 := by
            rw [hsq_p, hsq_m]
          _ = 8 * (1 + ‖z‖ ^ 2) * z.re := by ring
      rw [h4_eq, abs_mul, abs_of_pos (by positivity : 0 < 8 * (1 + ‖z‖ ^ 2))]
    rw [← halg]
    exact hpow.trans htri_p
  rw [hlow_eq, DiskBergmanSpace.quasiNorm_rpow_eq_integral hp0
    (bergmanSmallF p hp0 + bergmanSmallG p hp0)]
  refine integral_mono_ae hint
    (DiskBergmanSpace.integrable_norm_rpow_pos hp0 (bergmanSmallF p hp0 + bergmanSmallG p hp0)) ?_
  filter_upwards [ae_mem_ball_diskAreaMeasure] with z hz
  exact hpt z hz

/-- Exact exponent threshold for the numerical comparison `2 ^ p * (10 / 3) < 2 ^ 8 / (15 * π)`:
it holds if and only if `p < log (128 / (25 * π)) / log 2`. -/
theorem two_rpow_mul_ten_div_three_lt_iff {p : ℝ} :
    (2 : ℝ) ^ p * (10 / 3) < (2 ^ 8 : ℝ) / (15 * Real.pi) ↔
      p < Real.log (128 / (25 * Real.pi)) / Real.log 2 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hrhs_pos : 0 < 128 / (25 * Real.pi) := by positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlin :
      (2 : ℝ) ^ p * (10 / 3) < (2 ^ 8 : ℝ) / (15 * Real.pi) ↔
        (2 : ℝ) ^ p < 128 / (25 * Real.pi) := by
    rw [lt_div_iff₀ (by positivity : 0 < 15 * Real.pi),
      lt_div_iff₀ (by positivity : 0 < 25 * Real.pi)]
    constructor <;> intro h <;> linarith
  rw [hlin, ← Real.log_lt_log_iff (Real.rpow_pos_of_pos two_pos p) hrhs_pos,
    Real.log_rpow two_pos, ← lt_div_iff₀ hlog2_pos]

/-- The exact threshold `log (128 / (25 * π)) / log 2` strictly lies between `1 / 2` and `1`. -/
theorem one_half_lt_bergmanSmallThreshold :
    1 / 2 < Real.log (128 / (25 * Real.pi)) / Real.log 2 ∧
      Real.log (128 / (25 * Real.pi)) / Real.log 2 < 1 := by
  constructor
  · rw [← two_rpow_mul_ten_div_three_lt_iff]
    have hpow2 : (2 : ℝ) ^ (1 / 2 : ℝ) < 3 / 2 := by
      rw [← sq_lt_sq₀ (Real.rpow_nonneg two_pos.le _) (by norm_num),
        ← Real.rpow_natCast ((2 : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul two_pos.le]
      norm_num
    have h5_lt : (5 : ℝ) < (2 ^ 8 : ℝ) / (15 * Real.pi) := by
      have hpi : Real.pi < 3.15 := Real.pi_lt_d2
      rw [lt_div_iff₀ (by positivity : 0 < 15 * Real.pi)]
      linarith
    linarith
  · have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    rw [div_lt_one hlog2_pos]
    refine Real.log_lt_log (by positivity) ?_
    rw [div_lt_iff₀ (by positivity : 0 < 25 * Real.pi)]
    linarith [Real.pi_gt_three]

/-- For every `0 < p < log (128 / (25 * π)) / log 2` (a range strictly containing `(0, 1 / 2]`),
the functions `f(z) = (1 + z) ^ (4 / p)` and `g(z) = -f(-z)` in `Complex.DiskBergmanSpace p`
violate the triangle inequality: `f.quasiNorm + g.quasiNorm < (f + g).quasiNorm`. -/
theorem bergman_small_p_triangle_inequality_fails_of_lt_threshold {p : ℝ} (hp0 : 0 < p)
    (hp_lt : p < Real.log (128 / (25 * Real.pi)) / Real.log 2) :
    (bergmanSmallF p hp0).quasiNorm + (bergmanSmallG p hp0).quasiNorm <
      (bergmanSmallF p hp0 + bergmanSmallG p hp0).quasiNorm := by
  have hp1 : p < 1 := hp_lt.trans one_half_lt_bergmanSmallThreshold.2
  have hnum : (2 : ℝ) ^ p * (10 / 3) < (2 ^ 8 : ℝ) / (15 * Real.pi) :=
    two_rpow_mul_ten_div_three_lt_iff.mpr hp_lt
  have hsum_rpow :
      ((bergmanSmallF p hp0).quasiNorm + (bergmanSmallG p hp0).quasiNorm) ^ p <
        (bergmanSmallF p hp0 + bergmanSmallG p hp0).quasiNorm ^ p := by
    calc
      ((bergmanSmallF p hp0).quasiNorm + (bergmanSmallG p hp0).quasiNorm) ^ p
          = (2 * (bergmanSmallF p hp0).quasiNorm) ^ p := by rw [quasiNorm_bergmanSmallG_eq, two_mul]
      _ = 2 ^ p * (bergmanSmallF p hp0).quasiNorm ^ p :=
            Real.mul_rpow zero_le_two (DiskBergmanSpace.quasiNorm_nonneg _)
      _ = 2 ^ p * (10 / 3) := by rw [bergmanSmallF_quasiNorm_rpow]
      _ < (2 ^ 8 : ℝ) / (15 * Real.pi) := hnum
      _ ≤ (bergmanSmallF p hp0 + bergmanSmallG p hp0).quasiNorm ^ p :=
            bergmanSmallF_add_bergmanSmallG_quasiNorm_rpow_ge hp0 hp1
  exact (Real.rpow_lt_rpow_iff
    (add_nonneg (DiskBergmanSpace.quasiNorm_nonneg _) (DiskBergmanSpace.quasiNorm_nonneg _))
    (DiskBergmanSpace.quasiNorm_nonneg _) hp0).mp hsum_rpow

/-- For `0 < p < 1 / 2`, the functions `f(z) = (1 + z) ^ (4 / p)` and `g(z) = -f(-z)` in
`Complex.DiskBergmanSpace p` violate the triangle inequality:
`f.quasiNorm + g.quasiNorm < (f + g).quasiNorm`. -/
theorem bergman_small_p_triangle_inequality_fails {p : ℝ} (hp0 : 0 < p) (hp_hi : p < 1 / 2) :
    (bergmanSmallF p hp0).quasiNorm + (bergmanSmallG p hp0).quasiNorm <
      (bergmanSmallF p hp0 + bergmanSmallG p hp0).quasiNorm :=
  bergman_small_p_triangle_inequality_fails_of_lt_threshold hp0
    (hp_hi.trans one_half_lt_bergmanSmallThreshold.1)

end SmallP

/-! ### Combined Failure of the Triangle Inequality on $A^p(\mathbb{D})$ ($0 < p < 1$) -/

/-- For every `0 < p < 1`, the triangle inequality fails for `DiskBergmanSpace.quasiNorm`:
there exist `f g : DiskBergmanSpace p` with `f.quasiNorm + g.quasiNorm < (f + g).quasiNorm`. -/
theorem bergman_triangle_inequality_fails {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ f g : DiskBergmanSpace p, f.quasiNorm + g.quasiNorm < (f + g).quasiNorm := by
  rcases lt_or_ge p (1 / 2) with hp_small | hp_large
  · exact ⟨bergmanSmallF p hp0, bergmanSmallG p hp0,
      bergman_small_p_triangle_inequality_fails hp0 hp_small⟩
  · obtain ⟨ε, hε_le, hε_lo, hε_lt⟩ := exists_epsilon_bergman_large_p hp_large hp1
    exact ⟨_, _, bergman_large_p_triangle_inequality_fails hp_large hp1 hε_le hε_lo hε_lt⟩

end Papers.arxiv_2407_21212
