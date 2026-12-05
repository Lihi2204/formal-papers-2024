module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeny Spodarev, "A Fubini-type limit
   theorem for the integrated hyperuniform infinitely divisible moving averages",
   arXiv:2407.06806, https://arxiv.org/abs/2407.06806. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06806.ShotNoise

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Second-Order Moments, Covariance, and Sample Path/Box $L^1$ Bounds

Formalization of the second-order theory (`\eqref{eqNu2}`, `\eqref{eqCov}`), mean identities for
centered Lévy measures and antipersistent kernels (`∫ f = 0`), and the 1D and `d`-dimensional
sample path/box $L^1$ bounds (`main.tex` lines 215–216 and 288) for `arXiv:2407.06806`.

## Main declarations

* Second-order integrability and covariance (`\eqref{eqNu2}`, `\eqref{eqCov}`):
  `memLp_two_idMovingAverage`, `memLp_two_idMovingAverageReal`,
  `integral_idMovingAverage`, `integral_idMovingAverageReal`,
  `integral_idMovingAverage_of_integral_eq_zero`,
  `integral_idMovingAverageReal_of_integral_eq_zero`,
  `integral_idMovingAverage_of_integral_f_eq_zero`,
  `integral_idMovingAverageReal_of_integral_f_eq_zero`,
  `covariance_idMovingAverage`, `covariance_idMovingAverageReal`,
  `integral_mul_idMovingAverage_of_centered`, `integral_mul_idMovingAverageReal_of_centered`,
  `integral_mul_idMovingAverage_of_integral_f_eq_zero`,
  `integral_mul_idMovingAverageReal_of_integral_f_eq_zero`.
* 1D and `d`-dimensional sample path/box geometry and $L^1$ bounds:
  `integrable_samplePathIntegralReal`, `integral_abs_samplePathIntegralReal_le`,
  `measurableSet_shiftedBox`, `volume_shiftedBox`,
  `integrable_sampleBoxIntegral`, `integral_abs_sampleBoxIntegral_le`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2407_06806

/-! ### Second-order properties, mean, and covariance (`\eqref{eqNu2}`, `\eqref{eqCov}`) -/

section SecondOrderAndCovariance

private lemma tendsto_update_of_tendsto_nhdsWithin {f : ℝ → ℝ} {L : ℝ}
    (hf : Tendsto f (𝓝[≠] 0) (𝓝 L)) : Tendsto (Function.update f 0 L) (𝓝 0) (𝓝 L) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨δ, hδ0, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp hf ε hε
  refine eventually_nhds_iff.mpr ⟨Metric.ball 0 δ, fun y hy ↦ ?_, Metric.isOpen_ball,
    Metric.mem_ball_self hδ0⟩
  by_cases hy0 : y = 0
  · subst hy0; simp [hε]
  · simpa [Function.update_of_ne hy0] using hδ hy0 (Metric.mem_ball.mp hy)

private lemma tendsto_inv_add_one_mul_nhdsWithin_zero {a : ℝ} (ha : a ≠ 0) :
    Tendsto (fun n : ℕ ↦ ((1 : ℝ) / ((n : ℝ) + 1)) * a) atTop (𝓝[≠] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨by simpa using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const a,
    Eventually.of_forall fun _ ↦ mul_ne_zero (by positivity) ha⟩

private lemma tendsto_one_sub_cos_nhdsWithin :
    Tendsto (fun y : ℝ ↦ (1 - Real.cos y) / y ^ 2) (𝓝[≠] 0) (𝓝 (1 / 2)) := by
  have hcont : Tendsto (fun y : ℝ ↦ y / 2) (𝓝 0) (𝓝 0) := by
    simpa using ((continuous_id (X := ℝ)).div_const (2 : ℝ)).continuousAt (x := (0 : ℝ)).tendsto
  have hhalf : Tendsto (fun y : ℝ ↦ y / 2) (𝓝[≠] 0) (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨hcont.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun _ hy ↦ div_ne_zero hy two_ne_zero)⟩
  have hsin : Tendsto (fun y : ℝ ↦ Real.sin (y / 2) / (y / 2)) (𝓝[≠] 0) (𝓝 1) := by
    simpa [Function.comp_def, div_eq_inv_mul] using
      ((Real.hasDerivAt_sin 0).tendsto_slope_zero).comp hhalf
  refine (by simpa using (hsin.pow 2).const_mul (1 / 2 : ℝ) :
    Tendsto (fun y : ℝ ↦ (1 / 2) * (Real.sin (y / 2) / (y / 2)) ^ 2) (𝓝[≠] 0)
      (𝓝 (1 / 2))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : y ≠ 0)
  have hsin2 : 1 - Real.cos y = 2 * Real.sin (y / 2) ^ 2 := by
    have := Real.cos_two_mul (y / 2); rw [show 2 * (y / 2) = y by ring] at this
    linarith [Real.sin_sq_add_cos_sq (y / 2)]
  rw [hsin2]; field_simp [hy]

private lemma tendsto_one_sub_cos_div_sq (a : ℝ) :
    Tendsto (fun n : ℕ ↦ (1 - Real.cos (((1 : ℝ) / ((n : ℝ) + 1)) * a)) /
      ((1 : ℝ) / ((n : ℝ) + 1)) ^ 2) atTop (𝓝 (a ^ 2 / 2)) := by
  by_cases ha : a = 0
  · simp [ha]
  · refine (by simpa [one_div_mul_eq_div, div_eq_mul_inv, mul_comm] using
      (tendsto_one_sub_cos_nhdsWithin.comp
        (tendsto_inv_add_one_mul_nhdsWithin_zero ha)).mul_const (a ^ 2) :
      Tendsto (fun n : ℕ ↦ ((1 - Real.cos (((1 : ℝ) / ((n : ℝ) + 1)) * a)) /
        (((1 : ℝ) / ((n : ℝ) + 1)) * a) ^ 2) * a ^ 2) atTop (𝓝 (a ^ 2 / 2))).congr fun n ↦ ?_
    have hn : (1 : ℝ) / ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp [ha, hn]

private lemma one_sub_cos_div_sq_dom {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) {g : Y → ℝ}
    (hg : Measurable g) (n : ℕ) :
    let u : ℝ := (1 : ℝ) / ((n : ℝ) + 1)
    AEStronglyMeasurable (fun y ↦ (1 - Real.cos (u * g y)) / u ^ 2) μ ∧
      ∀ y, ‖(1 - Real.cos (u * g y)) / u ^ 2‖ ≤ g y ^ 2 / 2 := by
  intro u; have hu_pos : 0 < u := by dsimp [u]; positivity
  refine ⟨((measurable_const.sub (Real.continuous_cos.measurable.comp
      (measurable_const.mul hg))).div_const _).aestronglyMeasurable, fun y ↦ ?_⟩
  have hb := one_sub_cos_bounds (u * g y)
  rw [Real.norm_of_nonneg (div_nonneg hb.1 (sq_nonneg _)), div_le_iff₀ (sq_pos_of_pos hu_pos)]
  exact hb.2.trans_eq (by ring)

private lemma tendsto_integral_one_sub_cos_div_sq {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) {g : Y → ℝ} (hg : Measurable g) (hg2 : Integrable (fun y ↦ g y ^ 2) μ) :
    Tendsto (fun n : ℕ ↦ ∫ y, (1 - Real.cos (((1 : ℝ) / ((n : ℝ) + 1)) * g y)) /
      ((1 : ℝ) / ((n : ℝ) + 1)) ^ 2 ∂μ) atTop (𝓝 (∫ y, g y ^ 2 / 2 ∂μ)) :=
  tendsto_integral_of_dominated_convergence (fun y ↦ g y ^ 2 / 2)
    (fun n ↦ (one_sub_cos_div_sq_dom μ hg n).1) (hg2.div_const 2)
    (fun n ↦ ae_of_all _ (one_sub_cos_div_sq_dom μ hg n).2)
    (ae_of_all _ fun y ↦ tendsto_one_sub_cos_div_sq (g y))

private lemma abs_sin_mul_sub_le {u x : ℝ} (hu : 0 < u) :
    |Real.sin (u * x) - u * x| ≤ 2 * u * |x| := by
  have h1 := Real.abs_sin_le_abs (x := u * x); have h2 := abs_sub (Real.sin (u * x)) (u * x)
  rw [abs_mul, abs_of_pos hu] at h1 h2; linarith

private lemma memLp_two_and_integral_sq_poissonIntegral {L : Type*} [MeasurableSpace L]
    (ℓ : Measure L) [SigmaFinite ℓ] {k : L → ℝ} (hk : Measurable k) (hk1 : Integrable k ℓ)
    (hk2 : Integrable (fun x ↦ k x ^ 2) ℓ) :
    MemLp (poissonIntegral ℓ k) 2 ℓ.poissonLaw ∧
      ∫ θ, poissonIntegral ℓ k θ ^ 2 ∂ℓ.poissonLaw =
        (∫ x, k x ^ 2 ∂ℓ) + (∫ θ, poissonIntegral ℓ k θ ∂ℓ.poissonLaw) ^ 2 := by
  let P := ℓ.poissonLaw; let X := poissonIntegral ℓ k
  have hk_pi := isPoissonIntegrable_of_integrable hk hk1
  have hX_meas : Measurable X := measurable_poissonIntegral ℓ k
  have hle1 : MeasurableSet {y : L | |k y| ≤ 1} :=
    measurableSet_le (continuous_abs.measurable.comp hk) measurable_const
  have hgt1 : MeasurableSet {y : L | 1 < |k y|} :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp hk)
  have hcamp := integrable_and_integral_poissonLaw ℓ hk hk1
  have hsplit_k : (∫ x, k x ∂ℓ) =
      (∫ x in {y | |k y| ≤ 1}, k x ∂ℓ) + ∫ x in {y | 1 < |k y|}, k x ∂ℓ := by
    rw [← setIntegral_union (Set.disjoint_left.mpr fun _ (h1 : |k _| ≤ 1) (h2 : 1 < |k _|) ↦
        not_lt.mpr h1 h2) hgt1 hk1.integrableOn hk1.integrableOn,
      show {y | |k y| ≤ 1} ∪ {y | 1 < |k y|} = Set.univ by ext x; simp [le_or_gt],
      setIntegral_univ]
  have hX_mean : ∫ θ, X θ ∂P = ∫ x in {y | 1 < |k y|}, k x ∂ℓ := by
    rw [integral_congr_ae (poissonIntegral_ae_eq_of_integrable ℓ hk hk1)]
    simpa [sub_eq_add_neg, hcamp.2, hsplit_k] using
      integral_add_const_prob hcamp.1 (-∫ x in {y | |k y| ≤ 1}, k x ∂ℓ)
  let u (n : ℕ) : ℝ := (1 : ℝ) / ((n : ℝ) + 1)
  have hu_pos (n : ℕ) : 0 < u n := by dsimp [u]; positivity
  let ψ (v : ℝ) : ℂ := ∫ x, (Complex.exp (Complex.I * (v : ℂ) * (k x : ℂ)) - 1 -
    Complex.I * (v : ℂ) * (({y | |k y| ≤ 1}.indicator k x : ℝ) : ℂ)) ∂ℓ
  have hψ_int (v : ℝ) : Integrable (fun x ↦ Complex.exp (Complex.I * (v : ℂ) * (k x : ℂ)) - 1 -
      Complex.I * (v : ℂ) * (({y | |k y| ≤ 1}.indicator k x : ℝ) : ℂ)) ℓ := by
    simpa [Fin.sum_univ_one, mul_assoc] using
      integrable_levyKhintchineIntegrand ℓ (fun _ : Fin 1 ↦ hk_pi) (fun _ ↦ v)
  have hre_eq (n : ℕ) : -(ψ (u n)).re = ∫ x, (1 - Real.cos (u n * k x)) ∂ℓ := by
    change -(RCLike.re (ψ (u n))) = _; rw [← integral_re (hψ_int (u n)), ← integral_neg]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      change -(Complex.exp (Complex.I * (u n : ℂ) * (k x : ℂ)) - 1 - Complex.I * (u n : ℂ) *
        (({y | |k y| ≤ 1}.indicator k x : ℝ) : ℂ)).re = 1 - Real.cos (u n * k x)
      rw [Complex.sub_re, Complex.sub_re, Complex.one_re, (cexp_I_mul_mul_re_im _ _).1]; simp)
  have hre_tend : Tendsto (fun n ↦ -(ψ (u n)).re / u n ^ 2) atTop (𝓝 (∫ x, k x ^ 2 / 2 ∂ℓ)) := by
    simp_rw [hre_eq, ← integral_div]; exact tendsto_integral_one_sub_cos_div_sq ℓ hk hk2
  have him_eq (n : ℕ) : (ψ (u n)).im =
      u n * (∫ θ, X θ ∂P) + ∫ x, (Real.sin (u n * k x) - u n * k x) ∂ℓ := by
    have hsin_i : Integrable (fun x ↦ Real.sin (u n * k x) - u n * k x) ℓ :=
      (hk1.norm.const_mul (2 * u n)).mono
        ((Real.continuous_sin.measurable.comp (measurable_const.mul hk)).sub
          (measurable_const.mul hk)).aestronglyMeasurable (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
          exact abs_sin_mul_sub_le (hu_pos n))
    have hrem_i : Integrable (fun x ↦ u n * (k x - {y | |k y| ≤ 1}.indicator k x)) ℓ :=
      (hk1.sub (hk1.indicator hle1)).const_mul (u n)
    rw [show (ψ (u n)).im = ∫ x, ((Real.sin (u n * k x) - u n * k x) +
          u n * (k x - ({y | |k y| ≤ 1}.indicator k x))) ∂ℓ by
        change RCLike.im (ψ (u n)) = _; rw [← integral_im (hψ_int (u n))]
        exact integral_congr_ae (ae_of_all _ fun x ↦ by
          change (Complex.exp (Complex.I * (u n : ℂ) * (k x : ℂ)) - 1 - Complex.I * (u n : ℂ) *
            (({y | |k y| ≤ 1}.indicator k x : ℝ) : ℂ)).im =
            (Real.sin (u n * k x) - u n * k x) + u n * (k x - ({y | |k y| ≤ 1}.indicator k x))
          rw [Complex.sub_im, Complex.sub_im, Complex.one_im, (cexp_I_mul_mul_re_im _ _).2]
          simp; ring),
      integral_add hsin_i hrem_i, integral_const_mul, integral_sub hk1 (hk1.indicator hle1),
      integral_indicator hle1, hX_mean, add_comm, hsplit_k]; ring
  have him_tend : Tendsto (fun n ↦ (ψ (u n)).im / u n) atTop (𝓝 (∫ θ, X θ ∂P)) := by
    simp_rw [fun n ↦ show (ψ (u n)).im / u n = (∫ θ, X θ ∂P) +
      ∫ x, (Real.sin (u n * k x) - u n * k x) / u n ∂ℓ by
        rw [him_eq, add_div, mul_div_cancel_left₀ _ (hu_pos n).ne', integral_div]]
    simpa only [add_zero] using tendsto_const_nhds.add
      (show Tendsto (fun n ↦ ∫ x, (Real.sin (u n * k x) - u n * k x) / u n ∂ℓ) atTop (𝓝 0) by
        rw [← MeasureTheory.integral_zero (α := L) (G := ℝ) (μ := ℓ)]
        exact tendsto_integral_of_dominated_convergence (fun x ↦ 2 * |k x|)
          (fun n ↦ (((Real.continuous_sin.measurable.comp (measurable_const.mul hk)).sub
            (measurable_const.mul hk)).div_const _).aestronglyMeasurable)
          (hk1.norm.const_mul 2) (fun n ↦ ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs, abs_div, abs_of_pos (hu_pos n), div_le_iff₀ (hu_pos n)]
            exact (abs_sin_mul_sub_le (hu_pos n)).trans_eq (by ring))
          (ae_of_all _ fun x ↦ by
            by_cases hx : k x = 0
            · simp [hx]
            · have hsin : Tendsto (fun n : ℕ ↦ Real.sin (u n * k x) / (u n * k x)) atTop (𝓝 1) :=
                by simpa [Function.comp_def, div_eq_inv_mul, u] using
                  ((Real.hasDerivAt_sin 0).tendsto_slope_zero).comp
                    (tendsto_inv_add_one_mul_nhdsWithin_zero hx)
              exact (by
                simpa using (hsin.sub (tendsto_const_nhds (x := (1 : ℝ)))).const_mul (k x) :
                Tendsto (fun n ↦ k x * (Real.sin (u n * k x) / (u n * k x) - 1))
                  atTop (𝓝 0)).congr fun n ↦ by field_simp [hx, (hu_pos n).ne']))
  have hre_zero : Tendsto (fun n ↦ (ψ (u n)).re) atTop (𝓝 0) :=
    (by simpa [Function.comp_def, u] using
      (hre_tend.mul ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2)).neg :
      Tendsto (fun n ↦ -(-(ψ (u n)).re / u n ^ 2) * (1 / ((n : ℝ) + 1)) ^ 2) atTop (𝓝 0)).congr
      fun n ↦ by dsimp only [u]; field_simp [(hu_pos n).ne']
  have him_zero : Tendsto (fun n ↦ (ψ (u n)).im) atTop (𝓝 0) :=
    (by simpa [Function.comp_def, u] using
      him_tend.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) :
      Tendsto (fun n ↦ ((ψ (u n)).im / u n) * (1 / ((n : ℝ) + 1))) atTop (𝓝 0)).congr
      fun n ↦ by dsimp only [u]; field_simp [(hu_pos n).ne']
  have hexp_term : Tendsto (fun n ↦ (1 - Real.exp ((ψ (u n)).re)) / u n ^ 2)
      atTop (𝓝 (∫ x, k x ^ 2 / 2 ∂ℓ)) := by
    refine (by simpa [Function.comp_def] using
      (((tendsto_update_of_tendsto_nhdsWithin ((by simpa [div_eq_inv_mul] using
        ((Real.hasDerivAt_exp 0).tendsto_slope_zero).neg :
        Tendsto (fun y : ℝ ↦ -((Real.exp y - 1) / y)) (𝓝[≠] 0) (𝓝 (-1))).congr
          fun _ ↦ by ring)).comp hre_zero).mul hre_tend).neg :
      Tendsto (fun n ↦ -(Function.update (fun y ↦ (1 - Real.exp y) / y) 0 (-1) ((ψ (u n)).re) *
        (-(ψ (u n)).re / u n ^ 2))) atTop (𝓝 (∫ x, k x ^ 2 / 2 ∂ℓ))).congr fun n ↦ ?_
    by_cases hr0 : (ψ (u n)).re = 0 <;> simp [hr0]; field_simp [hr0, (hu_pos n).ne']
  have hcos_term :
      Tendsto (fun n ↦ Real.exp ((ψ (u n)).re) * (1 - Real.cos ((ψ (u n)).im)) / u n ^ 2)
        atTop (𝓝 ((∫ θ, X θ ∂P) ^ 2 / 2)) := by
    have hraw := ((by simpa only [Function.comp_def, Real.exp_zero] using
      Real.continuous_exp.continuousAt.tendsto.comp hre_zero :
        Tendsto (fun n ↦ Real.exp ((ψ (u n)).re)) atTop (𝓝 1)).mul
      ((tendsto_update_of_tendsto_nhdsWithin tendsto_one_sub_cos_nhdsWithin).comp him_zero)).mul
      (him_tend.pow 2)
    rw [one_mul, mul_comm (1 / 2 : ℝ), mul_one_div] at hraw
    refine hraw.congr fun n ↦ ?_
    by_cases hi0 : (ψ (u n)).im = 0 <;> simp [hi0]
    field_simp [hi0, (hu_pos n).ne']
  have hchar_tend : Tendsto (fun n ↦ (1 - ∫ θ, Real.cos (u n * X θ) ∂P) / u n ^ 2)
      atTop (𝓝 ((∫ x, k x ^ 2 / 2 ∂ℓ) + (∫ θ, X θ ∂P) ^ 2 / 2)) := by
    simpa [fun n ↦ show (1 - ∫ θ, Real.cos (u n * X θ) ∂P) / u n ^ 2 =
        (1 - Real.exp ((ψ (u n)).re)) / u n ^ 2 +
          Real.exp ((ψ (u n)).re) * (1 - Real.cos ((ψ (u n)).im)) / u n ^ 2 by
      have h1 : RCLike.re (∫ θ, Complex.exp (Complex.I * (u n : ℂ) * (X θ : ℂ)) ∂P) =
          (Complex.exp (ψ (u n))).re :=
        congr_arg Complex.re (ProbabilityTheory.integral_exp_I_mul_poissonIntegral ℓ hk_pi (u n))
      rw [← integral_re (integrable_cexp_I_mul hX_meas (u n) (P := P)), Complex.exp_re] at h1
      rw [(integral_congr_ae (ae_of_all _ fun θ ↦ by
        change Real.cos (u n * X θ) = (Complex.exp (Complex.I * (u n : ℂ) * (X θ : ℂ))).re
        exact (cexp_I_mul_mul_re_im _ _).1.symm)).trans h1]; ring] using hexp_term.add hcos_term
  have hcos_int (n : ℕ) : (1 - ∫ θ, Real.cos (u n * X θ) ∂P) / u n ^ 2 =
      ∫ θ, (1 - Real.cos (u n * X θ)) / u n ^ 2 ∂P := by
    have hcos_i : Integrable (fun θ ↦ Real.cos (u n * X θ)) P := Integrable.of_bound
      (Real.continuous_cos.measurable.comp (measurable_const.mul hX_meas)).aestronglyMeasurable 1
      (ae_of_all _ fun θ ↦ Real.abs_cos_le_one _)
    rw [integral_div, integral_sub (integrable_const 1) hcos_i, integral_const, probReal_univ,
      smul_eq_mul, mul_one]
  have hX_sq_int : Integrable (fun θ ↦ X θ ^ 2) P := by
    have hhalf_int : Integrable (fun θ ↦ X θ ^ 2 / 2) P :=
      ⟨((hX_meas.pow_const 2).div_const 2).aestronglyMeasurable, by
        rw [HasFiniteIntegral]
        simp_rw [← ofReal_norm, Real.norm_of_nonneg (div_nonneg (sq_nonneg _) zero_le_two),
          show (fun θ ↦ ENNReal.ofReal (X θ ^ 2 / 2)) = fun θ ↦ Filter.liminf (fun n ↦
            ENNReal.ofReal ((1 - Real.cos (u n * X θ)) / u n ^ 2)) atTop from funext fun θ ↦
            ((ENNReal.continuous_ofReal.continuousAt.tendsto.comp
              (tendsto_one_sub_cos_div_sq (X θ))).liminf_eq).symm]
        have hmeas_n (n : ℕ) :
            Measurable (fun θ ↦ ENNReal.ofReal ((1 - Real.cos (u n * X θ)) / u n ^ 2)) :=
          ((measurable_const.sub (Real.continuous_cos.measurable.comp
            (measurable_const.mul hX_meas))).div_const _).ennreal_ofReal
        refine (MeasureTheory.lintegral_liminf_le hmeas_n).trans_lt ?_
        simp_rw [fun n ↦ show ∫⁻ θ, ENNReal.ofReal ((1 - Real.cos (u n * X θ)) / u n ^ 2) ∂P =
          ENNReal.ofReal ((1 - ∫ θ, Real.cos (u n * X θ) ∂P) / u n ^ 2) by
            rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.of_bound
                (one_sub_cos_div_sq_dom P hX_meas n).1 (2 / u n ^ 2) (ae_of_all _ fun θ ↦ by
                  have hb := one_sub_cos_bounds (u n * X θ)
                  rw [Real.norm_of_nonneg (div_nonneg hb.1 (sq_nonneg _))]
                  exact div_le_div_of_nonneg_right
                    (by linarith [Real.neg_one_le_cos (u n * X θ)]) (sq_nonneg _)))
              (ae_of_all _ fun θ ↦ div_nonneg (one_sub_cos_bounds _).1 (sq_nonneg _)),
              hcos_int]]
        exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hchar_tend).liminf_eq ▸
          ENNReal.ofReal_lt_top⟩
    simpa [div_mul_cancel₀ _ (two_ne_zero' ℝ)] using hhalf_int.mul_const 2
  have hdct_sq : Tendsto (fun n ↦ (1 - ∫ θ, Real.cos (u n * X θ) ∂P) / u n ^ 2)
      atTop (𝓝 (∫ θ, X θ ^ 2 / 2 ∂P)) := by
    simp_rw [hcos_int]; exact tendsto_integral_one_sub_cos_div_sq P hX_meas hX_sq_int
  have heq_lim := tendsto_nhds_unique hdct_sq hchar_tend
  rw [integral_div, integral_div] at heq_lim
  exact ⟨(memLp_two_iff_integrable_sq hX_meas.aestronglyMeasurable).mpr hX_sq_int, by linarith⟩

private lemma integrable_mul_of_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a b : α → ℝ} (ha : AEStronglyMeasurable a μ) (hb : AEStronglyMeasurable b μ)
    (ha2 : Integrable (fun x ↦ a x ^ 2) μ) (hb2 : Integrable (fun x ↦ b x ^ 2) μ) :
    Integrable (fun x ↦ a x * b x) μ :=
  ((ha2.add hb2).div_const 2).mono' (ha.mul hb) (ae_of_all _ fun x ↦ by
    rw [Real.norm_eq_abs]; simp only [Pi.add_apply]
    have hsq := sq_nonneg (|a x| - |b x|); rw [sub_sq, sq_abs, sq_abs] at hsq
    linarith [abs_mul (a x) (b x)])

private lemma integral_add_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {a b : Ω → ℝ} (ha2 : Integrable (fun ω ↦ a ω ^ 2) μ)
    (hab : Integrable (fun ω ↦ a ω * b ω) μ) (hb2 : Integrable (fun ω ↦ b ω ^ 2) μ) :
    (∫ ω, (a ω + b ω) ^ 2 ∂μ) =
      (∫ ω, a ω ^ 2 ∂μ) + 2 * (∫ ω, a ω * b ω ∂μ) + ∫ ω, b ω ^ 2 ∂μ := by
  have h1 := integral_add (ha2.add (hab.const_mul 2)) hb2
  have h2 := integral_add ha2 (hab.const_mul 2)
  simp only [Pi.add_apply, integral_const_mul] at h1 h2
  rw [show (∫ ω, (a ω + b ω) ^ 2 ∂μ) = ∫ ω, (a ω ^ 2 + 2 * (a ω * b ω) + b ω ^ 2) ∂μ from
    integral_congr_ae (ae_of_all _ fun _ ↦ by ring)]; linarith

private lemma covariance_poissonIntegral {L : Type*} [MeasurableSpace L]
    (ℓ : Measure L) [SigmaFinite ℓ] {k₀ k₁ : L → ℝ} (hk₀ : Measurable k₀) (hk₁ : Measurable k₁)
    (hk₀1 : Integrable k₀ ℓ) (hk₁1 : Integrable k₁ ℓ)
    (hk₀2 : Integrable (fun x ↦ k₀ x ^ 2) ℓ) (hk₁2 : Integrable (fun x ↦ k₁ x ^ 2) ℓ) :
    cov[poissonIntegral ℓ k₀, poissonIntegral ℓ k₁; ℓ.poissonLaw] = ∫ x, k₀ x * k₁ x ∂ℓ := by
  let P := ℓ.poissonLaw; let X₀ := poissonIntegral ℓ k₀; let X₁ := poissonIntegral ℓ k₁
  have hprod_int :=
    integrable_mul_of_sq hk₀.aestronglyMeasurable hk₁.aestronglyMeasurable hk₀2 hk₁2
  have h0 := memLp_two_and_integral_sq_poissonIntegral ℓ hk₀ hk₀1 hk₀2
  have h1 := memLp_two_and_integral_sq_poissonIntegral ℓ hk₁ hk₁1 hk₁2
  have hs := memLp_two_and_integral_sq_poissonIntegral ℓ (hk₀.add hk₁) (hk₀1.add hk₁1)
    (((hk₀2.add (hprod_int.const_mul 2)).add hk₁2).congr (ae_of_all _ fun _ ↦ by simp; ring))
  let c₁₂ : ℝ := (∫ x in {y | |k₀ y| ≤ 1}, k₀ x ∂ℓ) + (∫ x in {y | |k₁ y| ≤ 1}, k₁ x ∂ℓ) -
    ∫ x in {y | |(k₀ + k₁) y| ≤ 1}, (k₀ + k₁) x ∂ℓ
  have hae_add : poissonIntegral ℓ (k₀ + k₁) =ᵐ[P] fun θ ↦ X₀ θ + X₁ θ + c₁₂ := by
    filter_upwards [poissonIntegral_ae_eq_of_integrable ℓ (hk₀.add hk₁) (hk₀1.add hk₁1),
      poissonIntegral_ae_eq_of_integrable ℓ hk₀ hk₀1,
      poissonIntegral_ae_eq_of_integrable ℓ hk₁ hk₁1,
      ae_integrable_poissonLaw ℓ hk₀ hk₀1, ae_integrable_poissonLaw ℓ hk₁ hk₁1]
      with θ h12 h0' h1' hi0 hi1
    dsimp only [X₀, X₁, c₁₂]; simp only [Pi.add_apply] at h12 ⊢
    rw [h12, h0', h1', integral_add hi0 hi1]; ring
  have hi0 := h0.1.integrable one_le_two; have hi1 := h1.1.integrable one_le_two
  have his := hs.1.integrable one_le_two
  have hsq0 := (memLp_two_iff_integrable_sq h0.1.aestronglyMeasurable).mp h0.1
  have hsq1 := (memLp_two_iff_integrable_sq h1.1.aestronglyMeasurable).mp h1.1
  have hsqs := (memLp_two_iff_integrable_sq hs.1.aestronglyMeasurable).mp hs.1
  have hprod_P :=
    integrable_mul_of_sq h0.1.aestronglyMeasurable h1.1.aestronglyMeasurable hsq0 hsq1
  let μ₀ := ∫ θ, X₀ θ ∂P; let μ₁ := ∫ θ, X₁ θ ∂P
  have hvs : (∫ θ, ((X₀ θ - μ₀) + (X₁ θ - μ₁)) ^ 2 ∂P) = ∫ x, (k₀ + k₁) x ^ 2 ∂ℓ := by
    have hmean_s : (∫ θ, poissonIntegral ℓ (k₀ + k₁) θ ∂P) = μ₀ + μ₁ + c₁₂ := by
      have hi01 : Integrable (fun θ ↦ X₀ θ + X₁ θ) P := hi0.add hi1
      rw [integral_congr_ae hae_add, integral_add_const_prob hi01 c₁₂, integral_add hi0 hi1]
    have hdiff_ae : (fun θ ↦ poissonIntegral ℓ (k₀ + k₁) θ -
        ∫ θ', poissonIntegral ℓ (k₀ + k₁) θ' ∂P) =ᵐ[P] fun θ ↦ (X₀ θ - μ₀) + (X₁ θ - μ₁) := by
      filter_upwards [hae_add] with θ hθ; rw [hθ, hmean_s]; ring
    rw [← integral_congr_ae (hdiff_ae.mono fun θ (hθ : _ = _) ↦ congr_arg (· ^ 2) hθ)]
    exact (integral_sub_mean_sq his hsqs).trans (by rw [hs.2]; ring)
  have h_lhs : (∫ θ, ((X₀ θ - μ₀) + (X₁ θ - μ₁)) ^ 2 ∂P) =
      (∫ θ, (X₀ θ - μ₀) ^ 2 ∂P) + 2 * cov[X₀, X₁; P] + ∫ θ, (X₁ θ - μ₁) ^ 2 ∂P := by
    rw [ProbabilityTheory.covariance]; exact integral_add_sq
      (((hsq0.sub (hi0.const_mul (2 * μ₀))).add (integrable_const (μ₀ ^ 2))).congr
        (ae_of_all _ fun _ ↦ by simp only [Pi.add_apply, Pi.sub_apply]; ring))
      ((((hprod_P.sub (hi0.const_mul μ₁)).sub (hi1.const_mul μ₀)).add
        (integrable_const (μ₀ * μ₁))).congr
        (ae_of_all _ fun _ ↦ by simp only [Pi.add_apply, Pi.sub_apply]; ring))
      (((hsq1.sub (hi1.const_mul (2 * μ₁))).add (integrable_const (μ₁ ^ 2))).congr
        (ae_of_all _ fun _ ↦ by simp only [Pi.add_apply, Pi.sub_apply]; ring))
  dsimp only [P, X₀, X₁, μ₀, μ₁] at hvs h_lhs; simp only [Pi.add_apply] at hvs
  linarith [integral_sub_mean_sq hi0 hsq0, integral_sub_mean_sq hi1 hsq1, h0.2, h1.2,
    integral_add_sq hk₀2 hprod_int hk₁2]

private lemma idMovingAverage_first_moment_gen {E : Type*} [AddGroup E] [MeasurableSpace E]
    [MeasurableAdd E] [MeasurableNeg E] [MeasurableSub₂ E] {μE : Measure E} [SigmaFinite μE]
    [μE.IsAddLeftInvariant] [μE.IsNegInvariant] {ν : Measure ℝ} [SigmaFinite ν]
    (μ : Measure (E × ℝ)) [SigmaFinite μ] (hμ : μ = μE.prod ν) {f : E → ℝ}
    (hf_meas : Measurable f) (hf1 : Integrable f μE) (hν1 : Integrable (fun y : ℝ ↦ |y|) ν)
    (t : E) {Xt : Measure (E × ℝ) → ℝ} {c : ℝ}
    (haet : Xt =ᵐ[μ.poissonLaw] fun θ ↦ (∫ p : E × ℝ, p.2 * f (t - p.1) ∂θ) - c) :
    ∫ θ, Xt θ ∂μ.poissonLaw = (∫ s : E, f s ∂μE) * (∫ y : ℝ, y ∂ν) - c := by
  have hk_meas : Measurable (fun p : E × ℝ ↦ p.2 * f (t - p.1)) :=
    measurable_snd.mul (hf_meas.comp (measurable_const.sub measurable_fst))
  have hk_int : Integrable (fun p : E × ℝ ↦ p.2 * f (t - p.1)) μ :=
    hμ ▸ shiftKernel_integrable_gen (μE := μE) hf1 hν1 t
  have hcamp := integrable_and_integral_poissonLaw μ hk_meas hk_int
  rw [integral_congr_ae haet,
    show (fun θ : Measure (E × ℝ) ↦ (∫ p : E × ℝ, p.2 * f (t - p.1) ∂θ) - c) =
      fun θ ↦ (∫ p : E × ℝ, p.2 * f (t - p.1) ∂θ) + (-c) from funext fun _ ↦ sub_eq_add_neg _ _,
    integral_add_const_prob hcamp.1 (-c), hcamp.2, hμ,
    show (fun p : E × ℝ ↦ p.2 * f (t - p.1)) = fun p ↦ f (t - p.1) * p.2 from
      funext fun _ ↦ mul_comm _ _,
    MeasureTheory.integral_prod_mul (fun s : E ↦ f (t - s)) (fun y : ℝ ↦ y),
    (Measure.measurePreserving_sub_left μE t).integral_comp
      (MeasurableEquiv.subLeft t).measurableEmbedding f]
  ring

private lemma idMovingAverage_second_order_gen {E : Type*} [AddGroup E] [MeasurableSpace E]
    [MeasurableAdd E] [MeasurableNeg E] [MeasurableSub₂ E] {μE : Measure E} [SigmaFinite μE]
    [μE.IsAddLeftInvariant] [μE.IsNegInvariant] {ν : Measure ℝ} [SigmaFinite ν]
    (μ : Measure (E × ℝ)) [SigmaFinite μ] (hμ : μ = μE.prod ν) {f : E → ℝ}
    (hf_meas : Measurable f) (hf1 : Integrable f μE) (hf2 : MemLp f 2 μE)
    (hν1 : Integrable (fun y : ℝ ↦ |y|) ν) (hν2 : Integrable (fun y : ℝ ↦ y ^ 2) ν)
    (t : E) {X0 Xt : Measure (E × ℝ) → ℝ} {c : ℝ}
    (hae0 : X0 =ᵐ[μ.poissonLaw] fun θ ↦ (∫ p : E × ℝ, p.2 * f (0 - p.1) ∂θ) - c)
    (haet : Xt =ᵐ[μ.poissonLaw] fun θ ↦ (∫ p : E × ℝ, p.2 * f (t - p.1) ∂θ) - c) :
    MemLp Xt 2 μ.poissonLaw ∧
      cov[X0, Xt; μ.poissonLaw] = (∫ y : ℝ, y ^ 2 ∂ν) * ∫ x : E, f (-x) * f (t - x) ∂μE := by
  let k (u : E) : E × ℝ → ℝ := fun p ↦ p.2 * f (u - p.1)
  have hk_m (u : E) : Measurable (k u) :=
    measurable_snd.mul (hf_meas.comp (measurable_const.sub measurable_fst))
  have hk_1 (u : E) : Integrable (k u) μ := hμ ▸ shiftKernel_integrable_gen (μE := μE) hf1 hν1 u
  have hk_2 (u : E) : Integrable (fun p : E × ℝ ↦ k u p ^ 2) μ :=
    hμ ▸ shiftKernel_sq_integrable_gen (μE := μE) hf2 hν2 u
  let d (u : E) : ℝ := (∫ p in {q : E × ℝ | |k u q| ≤ 1}, k u p ∂μ) - c
  have hshift_ae {u : E} {Xu : Measure (E × ℝ) → ℝ}
      (haeu : Xu =ᵐ[μ.poissonLaw] fun θ ↦ (∫ p, k u p ∂θ) - c) :
      Xu =ᵐ[μ.poissonLaw] fun θ ↦ poissonIntegral μ (k u) θ + d u := by
    filter_upwards [haeu, poissonIntegral_ae_eq_of_integrable μ (hk_m u) (hk_1 u)] with θ h1 h2
    dsimp only [d]; rw [h1, h2]; ring
  have hmem_t := (memLp_two_and_integral_sq_poissonIntegral μ (hk_m t) (hk_1 t) (hk_2 t)).1
  refine ⟨MemLp.ae_eq (hshift_ae haet).symm (hmem_t.add (memLp_const (d t))), ?_⟩
  have hmem_0 := (memLp_two_and_integral_sq_poissonIntegral μ (hk_m 0) (hk_1 0) (hk_2 0)).1
  rw [show cov[X0, Xt; μ.poissonLaw] =
      cov[poissonIntegral μ (k 0), poissonIntegral μ (k t); μ.poissonLaw] by
      rw [ProbabilityTheory.covariance, ProbabilityTheory.covariance,
        integral_congr_ae (hshift_ae hae0), integral_congr_ae (hshift_ae haet),
        integral_add_const_prob (hmem_0.integrable one_le_two) _,
        integral_add_const_prob (hmem_t.integrable one_le_two) _]
      refine integral_congr_ae ?_
      filter_upwards [hshift_ae hae0, hshift_ae haet] with θ h0 ht; rw [h0, ht]; ring,
    covariance_poissonIntegral μ (hk_m 0) (hk_m t) (hk_1 0) (hk_1 t) (hk_2 0) (hk_2 t), hμ,
    show (fun p : E × ℝ ↦ k 0 p * k t p) = fun p ↦ (f (-p.1) * f (t - p.1)) * p.2 ^ 2
      from by ext ⟨x, y⟩; simp only [k, zero_sub]; ring,
    MeasureTheory.integral_prod_mul (fun x : E ↦ f (-x) * f (t - x)) (fun y : ℝ ↦ y ^ 2),
    mul_comm]

/-- **Square integrability of `X(t)` in `ℝ^d`** (`\eqref{eqNu2}`). -/
theorem memLp_two_idMovingAverage {d : ℕ} {ν : Measure ℝ} [SigmaFinite ν]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f) (hf1 : Integrable f volume)
    (hf2 : MemLp f 2 volume) (hν1 : Integrable (fun y : ℝ ↦ |y|) ν)
    (hν2 : Integrable (fun y : ℝ ↦ y ^ 2) ν) (t : EuclideanSpace ℝ (Fin d)) :
    MemLp (idMovingAverage d ν f t) 2 (levyControlMeasure d ν).poissonLaw :=
  (idMovingAverage_second_order_gen (levyControlMeasure d ν) (levyControlMeasure_def d ν)
    hf_meas hf1 hf2 hν1 hν2 t (idMovingAverage_ae_eq_shotNoise hf_meas hf1 hν1 0)
    (idMovingAverage_ae_eq_shotNoise hf_meas hf1 hν1 t)).1

/-- **Square integrability of `X(t)` in `ℝ`** (`\eqref{eqNu2}` for `d = 1`). -/
theorem memLp_two_idMovingAverageReal {ν : Measure ℝ} [SigmaFinite ν]
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf1 : Integrable f volume)
    (hf2 : MemLp f 2 volume) (hν1 : Integrable (fun y : ℝ ↦ |y|) ν)
    (hν2 : Integrable (fun y : ℝ ↦ y ^ 2) ν) (t : ℝ) :
    MemLp (idMovingAverageReal ν f t) 2 (levyControlMeasureReal ν).poissonLaw :=
  (idMovingAverage_second_order_gen (levyControlMeasureReal ν) (levyControlMeasureReal_def ν)
    hf_meas hf1 hf2 hν1 hν2 t (idMovingAverageReal_ae_eq_shotNoise hf_meas hf1 hν1 0)
    (idMovingAverageReal_ae_eq_shotNoise hf_meas hf1 hν1 t)).1

/-- **Mean of `X(t)` in `ℝ^d`**. -/
theorem integral_idMovingAverage {d : ℕ} {ν : Measure ℝ} [SigmaFinite ν]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f) (hf1 : Integrable f volume)
    (hν1 : Integrable (fun y : ℝ ↦ |y|) ν) (t : EuclideanSpace ℝ (Fin d)) :
    ∫ θ, idMovingAverage d ν f t θ ∂(levyControlMeasure d ν).poissonLaw =
      (∫ s : EuclideanSpace ℝ (Fin d), f s) * (∫ y : ℝ, y ∂ν) - shotNoiseDrift d ν f :=
  idMovingAverage_first_moment_gen (levyControlMeasure d ν) (levyControlMeasure_def d ν)
    hf_meas hf1 hν1 t (idMovingAverage_ae_eq_shotNoise hf_meas hf1 hν1 t)

/-- **Mean of `X(t)` in `ℝ`** (`d = 1`). -/
theorem integral_idMovingAverageReal {ν : Measure ℝ} [SigmaFinite ν]
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf1 : Integrable f volume)
    (hν1 : Integrable (fun y : ℝ ↦ |y|) ν) (t : ℝ) :
    ∫ θ, idMovingAverageReal ν f t θ ∂(levyControlMeasureReal ν).poissonLaw =
      (∫ s : ℝ, f s) * (∫ y : ℝ, y ∂ν) - shotNoiseDriftReal ν f :=
  idMovingAverage_first_moment_gen (levyControlMeasureReal ν) (levyControlMeasureReal_def ν)
    hf_meas hf1 hν1 t (idMovingAverageReal_ae_eq_shotNoise hf_meas hf1 hν1 t)

/-- **Mean of `X(t)` for a centered Lévy measure (`∫_ℝ y ν(dy) = 0`)**. -/
theorem integral_idMovingAverage_of_integral_eq_zero {d : ℕ} {ν : Measure ℝ} [SigmaFinite ν]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f) (hf1 : Integrable f volume)
    (hν1 : Integrable (fun y : ℝ ↦ |y|) ν) (hν_cent : ∫ y : ℝ, y ∂ν = 0)
    (t : EuclideanSpace ℝ (Fin d)) :
    ∫ θ, idMovingAverage d ν f t θ ∂(levyControlMeasure d ν).poissonLaw =
      -shotNoiseDrift d ν f := by
  rw [integral_idMovingAverage hf_meas hf1 hν1 t, hν_cent, mul_zero, zero_sub]

/-- **Mean of `X(t)` in `ℝ` for a centered Lévy measure (`∫_ℝ y ν(dy) = 0`)**. -/
theorem integral_idMovingAverageReal_of_integral_eq_zero {ν : Measure ℝ} [SigmaFinite ν]
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf1 : Integrable f volume)
    (hν1 : Integrable (fun y : ℝ ↦ |y|) ν) (hν_cent : ∫ y : ℝ, y ∂ν = 0) (t : ℝ) :
    ∫ θ, idMovingAverageReal ν f t θ ∂(levyControlMeasureReal ν).poissonLaw =
      -shotNoiseDriftReal ν f := by
  rw [integral_idMovingAverageReal hf_meas hf1 hν1 t, hν_cent, mul_zero, zero_sub]

/-- **Mean of `X(t)` in `ℝ^d` for an antipersistent kernel (`∫ f = 0`)**, without centering
`ν`. -/
theorem integral_idMovingAverage_of_integral_f_eq_zero {d : ℕ} {ν : Measure ℝ} [SigmaFinite ν]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f) (hf1 : Integrable f volume)
    (hν1 : Integrable (fun y : ℝ ↦ |y|) ν)
    (hf0 : ∫ s : EuclideanSpace ℝ (Fin d), f s = 0) (t : EuclideanSpace ℝ (Fin d)) :
    ∫ θ, idMovingAverage d ν f t θ ∂(levyControlMeasure d ν).poissonLaw = 0 := by
  rw [integral_idMovingAverage hf_meas hf1 hν1 t, shotNoiseDrift_def, hf0, zero_mul, zero_mul,
    sub_zero]

/-- **Mean of `X(t)` in `ℝ` for an antipersistent kernel (`∫ f = 0`)**, without centering `ν`. -/
theorem integral_idMovingAverageReal_of_integral_f_eq_zero {ν : Measure ℝ} [SigmaFinite ν]
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf1 : Integrable f volume)
    (hν1 : Integrable (fun y : ℝ ↦ |y|) ν) (hf0 : ∫ s : ℝ, f s = 0) (t : ℝ) :
    ∫ θ, idMovingAverageReal ν f t θ ∂(levyControlMeasureReal ν).poissonLaw = 0 := by
  rw [integral_idMovingAverageReal hf_meas hf1 hν1 t, shotNoiseDriftReal_def, hf0, zero_mul,
    zero_mul, sub_zero]

/-- **Covariance function of `X(t)` in `ℝ^d`** (`\eqref{eqCov}`). -/
theorem covariance_idMovingAverage {d : ℕ} {ν : Measure ℝ} [SigmaFinite ν]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f) (hf1 : Integrable f volume)
    (hf2 : MemLp f 2 volume) (hν1 : Integrable (fun y : ℝ ↦ |y|) ν)
    (hν2 : Integrable (fun y : ℝ ↦ y ^ 2) ν) (t : EuclideanSpace ℝ (Fin d)) :
    cov[idMovingAverage d ν f 0, idMovingAverage d ν f t; (levyControlMeasure d ν).poissonLaw] =
      (∫ y : ℝ, y ^ 2 ∂ν) * ∫ x : EuclideanSpace ℝ (Fin d), f (-x) * f (t - x) :=
  (idMovingAverage_second_order_gen (levyControlMeasure d ν) (levyControlMeasure_def d ν)
    hf_meas hf1 hf2 hν1 hν2 t (idMovingAverage_ae_eq_shotNoise hf_meas hf1 hν1 0)
    (idMovingAverage_ae_eq_shotNoise hf_meas hf1 hν1 t)).2

/-- **Covariance function of `X(t)` in `ℝ`** (`\eqref{eqCov}` for `d = 1`). -/
theorem covariance_idMovingAverageReal {ν : Measure ℝ} [SigmaFinite ν]
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf1 : Integrable f volume)
    (hf2 : MemLp f 2 volume) (hν1 : Integrable (fun y : ℝ ↦ |y|) ν)
    (hν2 : Integrable (fun y : ℝ ↦ y ^ 2) ν) (t : ℝ) :
    cov[idMovingAverageReal ν f 0, idMovingAverageReal ν f t;
        (levyControlMeasureReal ν).poissonLaw] =
      (∫ y : ℝ, y ^ 2 ∂ν) * ∫ x : ℝ, f (-x) * f (t - x) :=
  (idMovingAverage_second_order_gen (levyControlMeasureReal ν) (levyControlMeasureReal_def ν)
    hf_meas hf1 hf2 hν1 hν2 t (idMovingAverageReal_ae_eq_shotNoise hf_meas hf1 hν1 0)
    (idMovingAverageReal_ae_eq_shotNoise hf_meas hf1 hν1 t)).2

/-- **Product expectation `𝔼[X(0) X(t)]` for centered `X` in `ℝ^d`** (`\eqref{eqCov}`). -/
theorem integral_mul_idMovingAverage_of_centered {d : ℕ} {ν : Measure ℝ} [SigmaFinite ν]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f) (hf1 : Integrable f volume)
    (hf2 : MemLp f 2 volume) (hν1 : Integrable (fun y : ℝ ↦ |y|) ν)
    (hν2 : Integrable (fun y : ℝ ↦ y ^ 2) ν) (hν_cent : ∫ y : ℝ, y ∂ν = 0)
    (ha : shotNoiseDrift d ν f = 0) (t : EuclideanSpace ℝ (Fin d)) :
    ∫ θ, idMovingAverage d ν f 0 θ * idMovingAverage d ν f t θ
        ∂(levyControlMeasure d ν).poissonLaw =
      (∫ y : ℝ, y ^ 2 ∂ν) * ∫ x : EuclideanSpace ℝ (Fin d), f (-x) * f (t - x) := by
  simpa only [ProbabilityTheory.covariance,
    integral_idMovingAverage_of_integral_eq_zero hf_meas hf1 hν1 hν_cent, ha, neg_zero,
    sub_zero] using covariance_idMovingAverage hf_meas hf1 hf2 hν1 hν2 t

/-- **Product expectation `𝔼[X(0) X(t)]` for centered `X` in `ℝ`** (`d = 1`). -/
theorem integral_mul_idMovingAverageReal_of_centered {ν : Measure ℝ} [SigmaFinite ν]
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf1 : Integrable f volume)
    (hf2 : MemLp f 2 volume) (hν1 : Integrable (fun y : ℝ ↦ |y|) ν)
    (hν2 : Integrable (fun y : ℝ ↦ y ^ 2) ν) (hν_cent : ∫ y : ℝ, y ∂ν = 0)
    (ha : shotNoiseDriftReal ν f = 0) (t : ℝ) :
    ∫ θ, idMovingAverageReal ν f 0 θ * idMovingAverageReal ν f t θ
        ∂(levyControlMeasureReal ν).poissonLaw =
      (∫ y : ℝ, y ^ 2 ∂ν) * ∫ x : ℝ, f (-x) * f (t - x) := by
  simpa only [ProbabilityTheory.covariance,
    integral_idMovingAverageReal_of_integral_eq_zero hf_meas hf1 hν1 hν_cent, ha, neg_zero,
    sub_zero] using covariance_idMovingAverageReal hf_meas hf1 hf2 hν1 hν2 t

/-- **Product expectation `𝔼[X(0) X(t)]` in `ℝ^d` when `∫ f = 0`** (without centering `ν`). -/
theorem integral_mul_idMovingAverage_of_integral_f_eq_zero {d : ℕ} {ν : Measure ℝ}
    [SigmaFinite ν] {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume)
    (hν1 : Integrable (fun y : ℝ ↦ |y|) ν) (hν2 : Integrable (fun y : ℝ ↦ y ^ 2) ν)
    (hf0 : ∫ s : EuclideanSpace ℝ (Fin d), f s = 0) (t : EuclideanSpace ℝ (Fin d)) :
    ∫ θ, idMovingAverage d ν f 0 θ * idMovingAverage d ν f t θ
        ∂(levyControlMeasure d ν).poissonLaw =
      (∫ y : ℝ, y ^ 2 ∂ν) * ∫ x : EuclideanSpace ℝ (Fin d), f (-x) * f (t - x) := by
  simpa only [ProbabilityTheory.covariance,
    integral_idMovingAverage_of_integral_f_eq_zero hf_meas hf1 hν1 hf0,
    sub_zero] using covariance_idMovingAverage hf_meas hf1 hf2 hν1 hν2 t

/-- **Product expectation `𝔼[X(0) X(t)]` in `ℝ` when `∫ f = 0`** (without centering `ν`). -/
theorem integral_mul_idMovingAverageReal_of_integral_f_eq_zero {ν : Measure ℝ} [SigmaFinite ν]
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf1 : Integrable f volume)
    (hf2 : MemLp f 2 volume) (hν1 : Integrable (fun y : ℝ ↦ |y|) ν)
    (hν2 : Integrable (fun y : ℝ ↦ y ^ 2) ν) (hf0 : ∫ s : ℝ, f s = 0) (t : ℝ) :
    ∫ θ, idMovingAverageReal ν f 0 θ * idMovingAverageReal ν f t θ
        ∂(levyControlMeasureReal ν).poissonLaw =
      (∫ y : ℝ, y ^ 2 ∂ν) * ∫ x : ℝ, f (-x) * f (t - x) := by
  simpa only [ProbabilityTheory.covariance,
    integral_idMovingAverageReal_of_integral_f_eq_zero hf_meas hf1 hν1 hf0,
    sub_zero] using covariance_idMovingAverageReal hf_meas hf1 hf2 hν1 hν2 t

end SecondOrderAndCovariance

/-! ### Sample path and hypercube $L^1$ bounds (`main.tex` lines 215–216 and 288) -/

section SamplePathAndBoxL1Bound

private lemma integrable_uncurry_Ioc_prod {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℝ → Ω → ℝ}
    (hX_meas : Measurable (Function.uncurry X)) (hX_stat : ∀ t : ℝ, IdentDistrib (X t) (X 0) P P)
    (hX0_int : Integrable (X 0) P) (T l : ℝ) :
    Integrable (Function.uncurry X) ((volume.restrict (Set.Ioc l (T + l))).prod P) := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioc l (T + l))) :=
    isFiniteMeasure_restrict.mpr (by simp)
  rw [integrable_prod_iff hX_meas.aestronglyMeasurable]
  refine ⟨ae_of_all _ fun t ↦ (hX_stat t).integrable_iff.mpr hX0_int, ?_⟩
  simpa only [Function.uncurry_apply_pair, funext fun t ↦ (hX_stat t).norm.integral_eq] using
    integrable_const (∫ ω, ‖X 0 ω‖ ∂P)

/-- **Integrability of the 1D sample-path integral `S_{T, l}`**. -/
theorem integrable_samplePathIntegralReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℝ → Ω → ℝ}
    (hX_meas : Measurable (Function.uncurry X)) (hX_stat : ∀ t : ℝ, IdentDistrib (X t) (X 0) P P)
    (hX0_int : Integrable (X 0) P) {T : ℝ} (hT : 0 < T) (l : ℝ) :
    Integrable (samplePathIntegralReal X T l) P := by
  rw [show samplePathIntegralReal X T l = fun ω ↦
      ∫ t, Function.uncurry X (t, ω) ∂(volume.restrict (Set.Ioc l (T + l))) from funext fun ω ↦ by
        rw [samplePathIntegralReal_apply, intervalIntegral.integral_of_le (by linarith)]; rfl]
  exact (integrable_uncurry_Ioc_prod hX_meas hX_stat hX0_int T l).integral_prod_right

/-- **1D sample-path $L^1$ bound**: `𝔼|S_{T, l}| ≤ T 𝔼|X(0)|` for `T > 0`. -/
theorem integral_abs_samplePathIntegralReal_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℝ → Ω → ℝ}
    (hX_meas : Measurable (Function.uncurry X)) (hX_stat : ∀ t : ℝ, IdentDistrib (X t) (X 0) P P)
    (hX0_int : Integrable (X 0) P) {T : ℝ} (hT : 0 < T) (l : ℝ) :
    ∫ ω, |samplePathIntegralReal X T l ω| ∂P ≤ T * ∫ ω, |X 0 ω| ∂P := by
  have hprod_int := integrable_uncurry_Ioc_prod hX_meas hX_stat hX0_int T l
  have h_ae : (fun ω ↦ |samplePathIntegralReal X T l ω|) = fun ω ↦
      ‖∫ t, Function.uncurry X (t, ω) ∂(volume.restrict (Set.Ioc l (T + l)))‖ := funext fun ω ↦ by
    rw [samplePathIntegralReal_apply, intervalIntegral.integral_of_le (by linarith),
      Real.norm_eq_abs]; rfl
  rw [h_ae]
  refine (integral_mono
    ((integrable_samplePathIntegralReal hX_meas hX_stat hX0_int hT l).norm.congr
      (ae_of_all _ fun ω ↦ congrFun h_ae ω))
    hprod_int.norm.integral_prod_right
    fun ω ↦ norm_integral_le_integral_norm _).trans_eq ?_
  rw [(integral_integral_swap hprod_int.norm).symm, integral_congr_ae (ae_of_all _ fun t ↦ by
    simpa [Real.norm_eq_abs] using (hX_stat t).norm.integral_eq)]
  simp [measureReal_def, Real.volume_Ioc, hT.le]

private lemma shiftedBox_eq_preimage (d : ℕ) (T : ℝ) (l : EuclideanSpace ℝ (Fin d)) :
    shiftedBox d T l =
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
        (Set.univ.pi fun j : Fin d ↦ Set.Icc (l j) (l j + T)) := by
  ext t
  simp only [mem_shiftedBox_iff, Set.mem_preimage, Set.mem_univ_pi, Set.mem_Icc]
  rfl

/-- Measurability of the shifted hypercube `shiftedBox d T l = [0, T]^d + l`. -/
theorem measurableSet_shiftedBox (d : ℕ) (T : ℝ) (l : EuclideanSpace ℝ (Fin d)) :
    MeasurableSet (shiftedBox d T l) := by
  rw [shiftedBox_eq_preimage]
  exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).preimage
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurable

/-- Lebesgue measure of the shifted hypercube `shiftedBox d T l` is `(ENNReal.ofReal T) ^ d`. -/
theorem volume_shiftedBox (d : ℕ) (T : ℝ) (l : EuclideanSpace ℝ (Fin d)) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))) (shiftedBox d T l) =
      (ENNReal.ofReal T) ^ d := by
  rw [shiftedBox_eq_preimage,
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet,
    volume_pi_pi]
  simp [Real.volume_Icc]

private lemma integrable_uncurry_shiftedBox_prod {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : EuclideanSpace ℝ (Fin d) → Ω → ℝ}
    (hX_meas : Measurable (Function.uncurry X))
    (hX_stat : ∀ t : EuclideanSpace ℝ (Fin d), IdentDistrib (X t) (X 0) P P)
    (hX0_int : Integrable (X 0) P) (T : ℝ) (l : EuclideanSpace ℝ (Fin d)) :
    Integrable (Function.uncurry X) ((volume.restrict (shiftedBox d T l)).prod P) := by
  have hfin : volume (shiftedBox d T l) < ⊤ := by
    rw [volume_shiftedBox]; exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top
  have : IsFiniteMeasure (volume.restrict (shiftedBox d T l)) :=
    isFiniteMeasure_restrict.mpr hfin.ne
  rw [integrable_prod_iff hX_meas.aestronglyMeasurable]
  refine ⟨ae_of_all _ fun t ↦ (hX_stat t).integrable_iff.mpr hX0_int, ?_⟩
  simpa only [Function.uncurry_apply_pair, funext fun t ↦ (hX_stat t).norm.integral_eq] using
    integrable_const (∫ ω, ‖X 0 ω‖ ∂P)

/-- **Integrability of the `d`-dimensional sample box integral `S_{T, l}`**. -/
theorem integrable_sampleBoxIntegral {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : EuclideanSpace ℝ (Fin d) → Ω → ℝ}
    (hX_meas : Measurable (Function.uncurry X))
    (hX_stat : ∀ t : EuclideanSpace ℝ (Fin d), IdentDistrib (X t) (X 0) P P)
    (hX0_int : Integrable (X 0) P) (T : ℝ) (l : EuclideanSpace ℝ (Fin d)) :
    Integrable (sampleBoxIntegral X T l) P := by
  rw [show sampleBoxIntegral X T l = fun ω ↦
      ∫ t, Function.uncurry X (t, ω) ∂(volume.restrict (shiftedBox d T l)) from
    funext fun ω ↦ by rw [sampleBoxIntegral_apply]; rfl]
  exact (integrable_uncurry_shiftedBox_prod hX_meas hX_stat hX0_int T l).integral_prod_right

/-- **`d`-dimensional sample-box $L^1$ bound**: `𝔼|S_{T, l}| ≤ T ^ d * 𝔼|X(0)|` for `T > 0`. -/
theorem integral_abs_sampleBoxIntegral_le {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : EuclideanSpace ℝ (Fin d) → Ω → ℝ}
    (hX_meas : Measurable (Function.uncurry X))
    (hX_stat : ∀ t : EuclideanSpace ℝ (Fin d), IdentDistrib (X t) (X 0) P P)
    (hX0_int : Integrable (X 0) P) {T : ℝ} (hT : 0 < T) (l : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, |sampleBoxIntegral X T l ω| ∂P ≤ T ^ d * ∫ ω, |X 0 ω| ∂P := by
  have hprod_int := integrable_uncurry_shiftedBox_prod hX_meas hX_stat hX0_int T l
  have h_ae : (fun ω ↦ |sampleBoxIntegral X T l ω|) = fun ω ↦
      ‖∫ t, Function.uncurry X (t, ω) ∂(volume.restrict (shiftedBox d T l))‖ :=
    funext fun ω ↦ by rw [sampleBoxIntegral_apply, Real.norm_eq_abs]; rfl
  rw [h_ae]
  refine (integral_mono
    ((integrable_sampleBoxIntegral hX_meas hX_stat hX0_int T l).norm.congr
      (ae_of_all _ fun ω ↦ congrFun h_ae ω))
    hprod_int.norm.integral_prod_right
    fun ω ↦ norm_integral_le_integral_norm _).trans_eq ?_
  rw [(integral_integral_swap hprod_int.norm).symm, integral_congr_ae (ae_of_all _ fun t ↦ by
    simpa [Real.norm_eq_abs] using (hX_stat t).norm.integral_eq)]
  simp [measureReal_def, volume_shiftedBox, ENNReal.toReal_pow, ENNReal.toReal_ofReal hT.le]

end SamplePathAndBoxL1Bound

end Papers.arxiv_2407_06806
