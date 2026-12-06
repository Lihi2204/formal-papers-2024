module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ghurumuruhan Ganesan, "Classification and Regression Error Bounds for Inhomogenous Data With
Applications to Wireless Networks", arXiv:2404.02262 (v1), https://arxiv.org/abs/2404.02262.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2404_02262.RegressionApplication

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Probability.Density

/-!
# Counterexamples for Section 2 Regression (`arXiv:2404.02262v1`)

This module formalizes concrete, machine-checked counterexamples documenting the statement
discrepancies in Section 2 of Ghurumuruhan Ganesan, *Classification and Regression Error Bounds for
Inhomogenous Data With Applications to Wireless Networks* (`arXiv:2404.02262v1`).

## Main declarations

- `cauchyLikeDensity`, `uniformContinuous_cauchyLikeDensity`, `isProbDensityOn_cauchyLikeDensity`,
  `unboundedRegressionFn`, `uniformContinuous_unboundedRegressionFn`,
  `exists_unbounded_regression_infinite_mse`, `exists_unbounded_regression_infinite_avg_mse`,
  `exists_unbounded_regression_not_isConsistentRegressor`,
  `knnUniversalRegressor_unbounded_infinite_mse`: heavy-tailed Cauchy-like density on `ℝ^1` and
  `1`-Lipschitz regression functions showing that Theorem 2.1 fails without a
  boundedness or moment condition on `h`.
- `eq_kat_tits_unnormalized_counterexample`: counterexample showing that Equation (2.3)
  fails without the ball-volume normalization `(\pi_d r^d)^{-1}`.

## Formalization notes

- Theorem 2.1 states universal consistency for arbitrary uniformly continuous
  `h : ℝ^d → ℝ` without a boundedness or moment condition;
  `exists_unbounded_regression_infinite_mse`, `exists_unbounded_regression_infinite_avg_mse`,
  `exists_unbounded_regression_not_isConsistentRegressor`, and
  `knnUniversalRegressor_unbounded_infinite_mse` show that for `cauchyLikeDensity` on `ℝ^1`, no
  universal regressor satisfies `IsConsistentRegressor` or avoids infinite `ℝ≥0∞` expected
  squared error across `1`-Lipschitz functions `h`.
- Equation (2.3) omits the ball-volume normalization `(\pi_d r^d)^{-1}` on
  `\int_{B_r(x)} f(y) dy`; `eq_kat_tits_unnormalized_counterexample` shows that without this
  factor the difference converges to `f(0) > 0` rather than `0`.
- See `README.md#formalization-notes` for full details.
-/

public section

namespace Papers.arxiv_2404_02262

open Filter MeasureTheory Metric ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology

local notation "Euc " d:max => EuclideanSpace ℝ (Fin d)

section ErrataCounterexamples

/-- Heavy-tailed Cauchy-like probability density `x ↦ (2 : ℝ)⁻¹ * (1 + ‖x‖) ^ (-2 : ℝ)` on
`Euc 1`, used to demonstrate that universal regression consistency fails without a boundedness
or moment hypothesis on the regression function `h`. -/
@[nolint defsWithUnderscore]
noncomputable def cauchyLikeDensity (x : Euc 1) : ℝ :=
  (2 : ℝ)⁻¹ * (1 + ‖x‖) ^ (-2 : ℝ)

/-- Function-level definitional expansion of `cauchyLikeDensity`. -/
theorem cauchyLikeDensity_def :
    cauchyLikeDensity = fun x : Euc 1 ↦ (2 : ℝ)⁻¹ * (1 + ‖x‖) ^ (-2 : ℝ) := by rfl

/-- Pointwise evaluation of `cauchyLikeDensity x`. -/
@[simp, grind =]
theorem cauchyLikeDensity_apply (x : Euc 1) :
    cauchyLikeDensity x = (2 : ℝ)⁻¹ * (1 + ‖x‖) ^ (-2 : ℝ) := by rfl

/-- `cauchyLikeDensity` is uniformly continuous on `Euc 1`. -/
theorem uniformContinuous_cauchyLikeDensity : UniformContinuous cauchyLikeDensity := by
  have hcont : Continuous cauchyLikeDensity :=
    continuous_const.mul ((continuous_const.add continuous_norm).rpow continuous_const
      fun x ↦ Or.inl (by dsimp; linarith [norm_nonneg x]))
  refine hcont.uniformContinuous_of_tendsto_cocompact (x := 0) ?_
  have h1_top : Tendsto (fun x : Euc 1 ↦ 1 + ‖x‖) (cocompact (Euc 1)) atTop :=
    tendsto_atTop_add_const_left (cocompact (Euc 1)) (1 : ℝ) tendsto_norm_cocompact_atTop
  have hinv_zero : Tendsto (fun t : ℝ ↦ (t ^ (2 : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2))
  have hmul_zero : Tendsto (fun x : Euc 1 ↦ (2 : ℝ)⁻¹ * ((1 + ‖x‖) ^ (2 : ℝ))⁻¹)
      (cocompact (Euc 1)) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ)⁻¹)).mul (hinv_zero.comp h1_top)
  refine hmul_zero.congr fun x ↦ ?_
  dsimp [cauchyLikeDensity]
  rw [Real.rpow_neg (by linarith [norm_nonneg x])]

/-- `cauchyLikeDensity` is a genuine Lebesgue probability density on `Euc 1`. -/
theorem isProbDensityOn_cauchyLikeDensity : IsProbDensityOn volume cauchyLikeDensity := by
  let e : Euc 1 ≃ᵐ ℝ :=
    { toFun := fun x ↦ x.ofLp 0
      invFun := fun t ↦ WithLp.toLp 2 (fun _ ↦ t)
      left_inv := fun x ↦ by
        ext i
        fin_cases i
        rfl
      right_inv := fun _ ↦ rfl
      measurable_toFun :=
        (continuous_apply 0).measurable.comp (PiLp.continuous_ofLp 2 _).measurable
      measurable_invFun :=
        (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun _ ↦ measurable_id) }
  have he : MeasurePreserving e volume volume :=
    (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).comp
      (PiLp.volume_preserving_ofLp (Fin 1))
  have hnorm_e : ∀ x : Euc 1, ‖x‖ = |e x| := by
    intro x
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs]
    rfl
  have hadd : MeasurePreserving (fun t : ℝ ↦ t + 1) volume volume :=
    MeasureTheory.measurePreserving_add_right volume (1 : ℝ)
  have hadd_emb : MeasurableEmbedding (fun t : ℝ ↦ t + 1) :=
    (Homeomorph.addRight (1 : ℝ)).measurableEmbedding
  have hpre1 : (fun t : ℝ ↦ t + 1) ⁻¹' Ioi (1 : ℝ) = Ioi 0 := by ext t; simp
  have hint1 : IntegrableOn (fun u : ℝ ↦ u ^ (-2 : ℝ)) (Ioi 1) volume :=
    integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one
  have hint_pos_int : IntegrableOn (fun t : ℝ ↦ (1 + t) ^ (-2 : ℝ)) (Ioi 0) volume := by
    have h1 := (hadd.integrableOn_comp_preimage hadd_emb (s := Ioi 1)).mpr hint1
    rw [hpre1] at h1
    exact h1.congr_fun (fun t _ ↦ by dsimp [Function.comp]; ring_nf) measurableSet_Ioi
  have hint_pos : ∫ t in Ioi (0 : ℝ), (1 + t) ^ (-2 : ℝ) = 1 := by
    have h1 := hadd.setIntegral_preimage_emb hadd_emb (fun u : ℝ ↦ u ^ (-2 : ℝ)) (Ioi 1)
    rw [hpre1] at h1
    calc
      ∫ t in Ioi (0 : ℝ), (1 + t) ^ (-2 : ℝ) = ∫ t in Ioi (0 : ℝ), (t + 1) ^ (-2 : ℝ) :=
        setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by simp only [add_comm]
      _ = ∫ u in Ioi (1 : ℝ), u ^ (-2 : ℝ) := h1
      _ = 1 := by
        rw [integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one]
        norm_num
  have hint_abs_pos : IntegrableOn (fun t : ℝ ↦ (1 + |t|) ^ (-2 : ℝ)) (Ioi 0) volume :=
    hint_pos_int.congr_fun (fun t ht ↦ by rw [abs_of_pos ht]) measurableSet_Ioi
  have hneg : MeasurePreserving (Neg.neg : ℝ → ℝ) volume volume :=
    Measure.measurePreserving_neg volume
  have hneg_emb : MeasurableEmbedding (Neg.neg : ℝ → ℝ) :=
    (MeasurableEquiv.neg ℝ).measurableEmbedding
  have hpre0 : Neg.neg ⁻¹' Iio (0 : ℝ) = Ioi (0 : ℝ) := by ext t; simp
  have hint_abs_neg : IntegrableOn (fun t : ℝ ↦ (1 + |t|) ^ (-2 : ℝ)) (Iic 0) volume := by
    rw [integrableOn_Iic_iff_integrableOn_Iio]
    have hneg_pos : IntegrableOn ((fun t : ℝ ↦ (1 + |t|) ^ (-2 : ℝ)) ∘ Neg.neg)
        (Neg.neg ⁻¹' Iio 0) volume := by
      rw [hpre0]
      exact hint_abs_pos.congr_fun (fun t _ ↦ by dsimp [Function.comp]; rw [abs_neg])
        measurableSet_Ioi
    exact (hneg.integrableOn_comp_preimage (f := fun t : ℝ ↦ (1 + |t|) ^ (-2 : ℝ)) hneg_emb
      (s := Iio 0)).mp hneg_pos
  have hint_abs_all : Integrable (fun t : ℝ ↦ (1 + |t|) ^ (-2 : ℝ)) volume := by
    rw [← integrableOn_univ, ← Iic_union_Ioi]
    exact hint_abs_neg.union hint_abs_pos
  have hint_real : Integrable (fun t : ℝ ↦ (2 : ℝ)⁻¹ * (1 + |t|) ^ (-2 : ℝ)) volume :=
    hint_abs_all.const_mul _
  have hcomp : ∀ x : Euc 1, cauchyLikeDensity x = (2 : ℝ)⁻¹ * (1 + |e x|) ^ (-2 : ℝ) :=
    fun x ↦ by simp [cauchyLikeDensity, hnorm_e]
  have hint_euc : Integrable cauchyLikeDensity volume := by
    have heq : cauchyLikeDensity = (fun t : ℝ ↦ (2 : ℝ)⁻¹ * (1 + |t|) ^ (-2 : ℝ)) ∘ e :=
      funext hcomp
    rw [heq]
    exact (he.integrable_comp_emb e.measurableEmbedding).mpr hint_real
  rw [isProbDensityOn_iff]
  refine ⟨uniformContinuous_cauchyLikeDensity.continuous.measurable,
    fun x ↦ by dsimp [cauchyLikeDensity]; positivity, hint_euc, ?_⟩
  have hIoi : ∫ t in Ioi (0 : ℝ), (1 + |t|) ^ (-2 : ℝ) = 1 :=
    (setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by rw [abs_of_pos ht]).trans hint_pos
  have hIic : ∫ t in Iic (0 : ℝ), (1 + |t|) ^ (-2 : ℝ) = 1 := by
    rw [integral_Iic_eq_integral_Iio]
    have h1 := hneg.setIntegral_preimage_emb hneg_emb (fun t : ℝ ↦ (1 + |t|) ^ (-2 : ℝ)) (Iio 0)
    rw [hpre0] at h1
    rw [← h1, setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by rw [abs_neg]]
    exact hIoi
  simp_rw [hcomp]
  rw [he.integral_comp' (fun t : ℝ ↦ (2 : ℝ)⁻¹ * (1 + |t|) ^ (-2 : ℝ)), integral_const_mul,
    ← integral_add_compl measurableSet_Iic hint_abs_all, compl_Iic, hIic, hIoi]
  norm_num

/-- Unbounded `1`-Lipschitz regression function `x ↦ max 0 (‖x‖ - 1)` on `Euc 1`, vanishing on
`closedBall 0 1` and growing linearly at infinity. -/
@[nolint defsWithUnderscore]
noncomputable def unboundedRegressionFn (x : Euc 1) : ℝ := max 0 (‖x‖ - 1)

/-- Function-level definitional expansion of `unboundedRegressionFn`. -/
theorem unboundedRegressionFn_def :
    unboundedRegressionFn = fun x : Euc 1 ↦ max 0 (‖x‖ - 1) := by rfl

/-- Pointwise evaluation of `unboundedRegressionFn x`. -/
@[simp, grind =]
theorem unboundedRegressionFn_apply (x : Euc 1) :
    unboundedRegressionFn x = max 0 (‖x‖ - 1) := by rfl

/-- `unboundedRegressionFn` is uniformly continuous on `Euc 1`. -/
theorem uniformContinuous_unboundedRegressionFn : UniformContinuous unboundedRegressionFn := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  refine ⟨ε, hε, fun x y hxy ↦ ?_⟩
  rw [Real.dist_eq, unboundedRegressionFn_apply, unboundedRegressionFn_apply]
  have h1 : |max 0 (‖x‖ - 1) - max 0 (‖y‖ - 1)| ≤ |(‖x‖ - 1) - (‖y‖ - 1)| := by
    have ha := le_abs_self ((‖x‖ - 1) - (‖y‖ - 1))
    have hb := neg_le_abs ((‖x‖ - 1) - (‖y‖ - 1))
    rcases max_cases 0 (‖x‖ - 1) with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ <;>
      rcases max_cases 0 (‖y‖ - 1) with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩ <;>
      rw [hx1, hy1, abs_le] <;> constructor <;> linarith
  have h2 : |(‖x‖ - 1) - (‖y‖ - 1)| ≤ dist x y := by
    have hsub : (‖x‖ - 1) - (‖y‖ - 1) = ‖x‖ - ‖y‖ := by ring
    rw [hsub, dist_eq_norm]
    exact abs_norm_sub_norm_le x y
  exact (h1.trans h2).trans_lt hxy

private lemma exists_unbounded_regression_infinite_mse_or (g : UniversalRegressor 1)
    (hg_meas : ∀ m, Measurable (Function.uncurry (g m))) (n : ℕ) :
    (∫⁻ x, ∫⁻ smp, ENNReal.ofReal ((unboundedRegressionFn x - g n smp x) ^ 2)
      ∂(regTrainMeasure (fun _ ↦ cauchyLikeDensity) unboundedRegressionFn
          (fun _ ↦ Measure.dirac 0) n)
      ∂(regCovariateMeasure cauchyLikeDensity) = ⊤) ∨
    (∫⁻ x, ∫⁻ smp, ENNReal.ofReal ((-unboundedRegressionFn x - g n smp x) ^ 2)
      ∂(regTrainMeasure (fun _ ↦ cauchyLikeDensity) (fun x ↦ -unboundedRegressionFn x)
          (fun _ ↦ Measure.dirac 0) n)
      ∂(regCovariateMeasure cauchyLikeDensity) = ⊤) := by
  let h₁ : Euc 1 → ℝ := unboundedRegressionFn
  let h₂ : Euc 1 → ℝ := fun x ↦ -unboundedRegressionFn x
  by_cases h1_top :
      ∫⁻ x, ∫⁻ smp, ENNReal.ofReal ((h₁ x - g n smp x) ^ 2)
        ∂(regTrainMeasure (fun _ ↦ cauchyLikeDensity) h₁ (fun _ ↦ Measure.dirac 0) n)
        ∂(regCovariateMeasure cauchyLikeDensity) = ⊤
  · exact Or.inl h1_top
  · refine Or.inr ?_
    by_contra h2_top
    let P₀ := regCovariateMeasure cauchyLikeDensity
    let Q₁ := regTrainMeasure (fun _ ↦ cauchyLikeDensity) h₁ (fun _ ↦ Measure.dirac 0) n
    let Q₂ := regTrainMeasure (fun _ ↦ cauchyLikeDensity) h₂ (fun _ ↦ Measure.dirac 0) n
    have hh₁_meas : Measurable h₁ := uniformContinuous_unboundedRegressionFn.continuous.measurable
    have hh₂_meas : Measurable h₂ :=
      uniformContinuous_unboundedRegressionFn.neg.continuous.measurable
    have : IsProbabilityMeasure (regStepLaw cauchyLikeDensity h₁ (Measure.dirac 0)) :=
      isProbabilityMeasure_regStepLaw isProbDensityOn_cauchyLikeDensity hh₁_meas
    have : IsProbabilityMeasure (regStepLaw cauchyLikeDensity h₂ (Measure.dirac 0)) :=
      isProbabilityMeasure_regStepLaw isProbDensityOn_cauchyLikeDensity hh₂_meas
    have : IsProbabilityMeasure Q₁ :=
      isProbabilityMeasure_regTrainMeasure (fun _ ↦ isProbDensityOn_cauchyLikeDensity) hh₁_meas
        (fun _ ↦ Measure.dirac.isProbabilityMeasure) n
    have : IsProbabilityMeasure Q₂ :=
      isProbabilityMeasure_regTrainMeasure (fun _ ↦ isProbDensityOn_cauchyLikeDensity) hh₂_meas
        (fun _ ↦ Measure.dirac.isProbabilityMeasure) n
    let B₁ : Set (Euc 1 × ℝ) := closedBall (0 : Euc 1) 1 ×ˢ univ
    let Sₙ : Set (Fin n → Euc 1 × ℝ) := Set.univ.pi (fun _ : Fin n ↦ B₁)
    have hB₁_meas : MeasurableSet B₁ := measurableSet_closedBall.prod MeasurableSet.univ
    have hSₙ_meas : MeasurableSet Sₙ := MeasurableSet.univ_pi fun _ ↦ hB₁_meas
    have hStepEq :
        (regStepLaw cauchyLikeDensity h₁ (Measure.dirac 0)).restrict B₁ =
          (regStepLaw cauchyLikeDensity h₂ (Measure.dirac 0)).restrict B₁ := by
      ext A hA
      rw [Measure.restrict_apply hA, Measure.restrict_apply hA, regStepLaw_apply,
        regStepLaw_apply,
        Measure.map_apply (measurable_regObsPair hh₁_meas) (hA.inter hB₁_meas),
        Measure.map_apply (measurable_regObsPair hh₂_meas) (hA.inter hB₁_meas)]
      congr 1
      ext ⟨z, y⟩
      simp only [mem_preimage, mem_inter_iff, B₁, mem_prod, mem_closedBall, dist_zero_right,
        mem_univ, and_true, regObsPair_apply, h₁, h₂, unboundedRegressionFn_apply]
      constructor <;>
        (rintro ⟨hmem, hz⟩; have hz0 : max 0 (‖z‖ - 1) = 0 := max_eq_left (by linarith);
         simpa [hz0] using And.intro hmem hz)
    have hQ_restrict : Q₁.restrict Sₙ = Q₂.restrict Sₙ := by
      dsimp [Q₁, Q₂, Sₙ]
      rw [regTrainMeasure_apply, regTrainMeasure_apply, Measure.restrict_pi_pi,
        Measure.restrict_pi_pi]
      congr 1
      funext _
      exact hStepEq
    have hQ₁_Sₙ_pos : 0 < Q₁ Sₙ := by
      dsimp [Q₁, Sₙ]
      rw [regTrainMeasure_apply, Measure.pi_pi, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
      intro _ _
      rw [← pos_iff_ne_zero]
      rw [regStepLaw_apply, Measure.map_apply (measurable_regObsPair hh₁_meas) hB₁_meas]
      have hpre : regObsPair h₁ ⁻¹' B₁ = closedBall (0 : Euc 1) 1 ×ˢ univ := by
        ext ⟨z, y⟩
        simp [B₁, regObsPair_apply]
      rw [hpre, Measure.prod_prod, measure_univ, mul_one, regCovariateMeasure_apply,
        withDensity_apply _ measurableSet_closedBall]
      have hlow_int : ENNReal.ofReal (1 / 8) * volume (closedBall (0 : Euc 1) 1) ≤
          ∫⁻ z in closedBall (0 : Euc 1) 1, ENNReal.ofReal (cauchyLikeDensity z) := by
        rw [← setLIntegral_const]
        refine setLIntegral_mono' measurableSet_closedBall fun z hz ↦ ENNReal.ofReal_le_ofReal ?_
        have hz1 : ‖z‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hz
        rw [cauchyLikeDensity_apply]
        have hle : (2 : ℝ) ^ (-2 : ℝ) ≤ (1 + ‖z‖) ^ (-2 : ℝ) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
        norm_num at hle ⊢
        linarith
      have hpos_prod :
          (0 : ℝ≥0∞) < ENNReal.ofReal (1 / 8) * volume (closedBall (0 : Euc 1) 1) := by
        rw [pos_iff_ne_zero]
        exact mul_ne_zero (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
          (measure_closedBall_pos volume 0 zero_lt_one).ne'
      exact lt_of_lt_of_le hpos_prod hlow_int
    have h_inner : ∀ x : Euc 1,
        ENNReal.ofReal ((2 * unboundedRegressionFn x) ^ 2) * Q₁ Sₙ ≤
          2 * ((∫⁻ smp, ENNReal.ofReal ((h₁ x - g n smp x) ^ 2) ∂Q₁) +
            (∫⁻ smp, ENNReal.ofReal ((h₂ x - g n smp x) ^ 2) ∂Q₂)) := by
      intro x
      calc
        ENNReal.ofReal ((2 * unboundedRegressionFn x) ^ 2) * Q₁ Sₙ =
            ∫⁻ _ in Sₙ, ENNReal.ofReal ((2 * unboundedRegressionFn x) ^ 2) ∂Q₁ := by
          rw [setLIntegral_const]
        _ ≤ ∫⁻ smp in Sₙ, 2 * (ENNReal.ofReal ((h₁ x - g n smp x) ^ 2) +
              ENNReal.ofReal ((h₂ x - g n smp x) ^ 2)) ∂Q₁ := by
          refine setLIntegral_mono' hSₙ_meas fun smp _ ↦ ?_
          rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_ofNat,
            ← ENNReal.ofReal_mul zero_le_two]
          refine ENNReal.ofReal_le_ofReal ?_
          have hdiff : 2 * unboundedRegressionFn x =
              (h₁ x - g n smp x) - (h₂ x - g n smp x) := by dsimp [h₁, h₂]; ring
          rw [hdiff]
          nlinarith [sq_nonneg ((h₁ x - g n smp x) + (h₂ x - g n smp x))]
        _ = 2 * ((∫⁻ smp in Sₙ, ENNReal.ofReal ((h₁ x - g n smp x) ^ 2) ∂Q₁) +
              (∫⁻ smp in Sₙ, ENNReal.ofReal ((h₂ x - g n smp x) ^ 2) ∂Q₂)) := by
          rw [lintegral_const_mul' _ _ (by simp), lintegral_add_left]
          · congr 2
            change ∫⁻ smp, ENNReal.ofReal ((h₂ x - g n smp x) ^ 2) ∂(Q₁.restrict Sₙ) =
              ∫⁻ smp, ENNReal.ofReal ((h₂ x - g n smp x) ^ 2) ∂(Q₂.restrict Sₙ)
            rw [hQ_restrict]
          · exact ENNReal.measurable_ofReal.comp
              ((measurable_const.sub ((hg_meas n).comp
                (measurable_id.prodMk measurable_const))).pow_const 2)
        _ ≤ 2 * ((∫⁻ smp, ENNReal.ofReal ((h₁ x - g n smp x) ^ 2) ∂Q₁) +
              (∫⁻ smp, ENNReal.ofReal ((h₂ x - g n smp x) ^ 2) ∂Q₂)) :=
          mul_le_mul_of_nonneg_left (add_le_add (setLIntegral_le_lintegral Sₙ _)
            (setLIntegral_le_lintegral Sₙ _)) zero_le_two
    have hsq_meas :
        Measurable (fun x : Euc 1 ↦ ENNReal.ofReal ((2 * unboundedRegressionFn x) ^ 2)) :=
      ENNReal.measurable_ofReal.comp ((hh₁_meas.const_mul 2).pow_const 2)
    have h_outer_inf :
        ∫⁻ x, ENNReal.ofReal ((2 * unboundedRegressionFn x) ^ 2) ∂P₀ = ⊤ := by
      let T : Set (Euc 1) := {x : Euc 1 | 2 ≤ ‖x‖}
      have hT_meas : MeasurableSet T :=
        (isClosed_le continuous_const continuous_norm).measurableSet
      have hT_top : volume T = ⊤ := by
        have huniv : (univ : Set (Euc 1)) = ball (0 : Euc 1) 2 ∪ T := by
          ext x
          simp only [mem_univ, mem_union, mem_ball, dist_zero_right, T, mem_ofPred_eq, true_iff]
          exact lt_or_ge ‖x‖ 2
        have hvol_univ : volume (univ : Set (Euc 1)) = ⊤ := by simp
        rw [huniv] at hvol_univ
        by_contra hT_fin
        have hle := measure_union_le (μ := volume) (ball (0 : Euc 1) 2) T
        rw [hvol_univ, top_le_iff] at hle
        exact ENNReal.add_ne_top.mpr ⟨measure_ball_lt_top.ne, hT_fin⟩ hle
      rw [eq_top_iff]
      calc
        ⊤ = ENNReal.ofReal (1 / 8) * volume T := by rw [hT_top, ENNReal.mul_top]; norm_num
        _ = ∫⁻ _ in T, ENNReal.ofReal (1 / 8) ∂volume := by rw [setLIntegral_const]
        _ ≤ ∫⁻ x in T, ENNReal.ofReal ((2 * unboundedRegressionFn x) ^ 2) *
              ENNReal.ofReal (cauchyLikeDensity x) ∂volume := by
          refine setLIntegral_mono' hT_meas fun x hx ↦ ?_
          have hx2 : 2 ≤ ‖x‖ := hx
          rw [← ENNReal.ofReal_mul (sq_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : ‖x‖ ^ 2 ≤ (2 * unboundedRegressionFn x) ^ 2 := by
            rw [unboundedRegressionFn_apply, max_eq_right (by linarith)]
            nlinarith
          have h2 : (8 : ℝ)⁻¹ * ‖x‖ ^ (-2 : ℝ) ≤ cauchyLikeDensity x := by
            rw [cauchyLikeDensity_apply]
            have hle : (2 * ‖x‖) ^ (-2 : ℝ) ≤ (1 + ‖x‖) ^ (-2 : ℝ) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
            have hpow : (2 * ‖x‖) ^ (-2 : ℝ) = (4 : ℝ)⁻¹ * ‖x‖ ^ (-2 : ℝ) := by
              rw [Real.mul_rpow (by norm_num) (by positivity)]
              norm_num
            linarith
          have hnorm_ne : ‖x‖ ≠ 0 := by linarith
          calc
            1 / 8 = (‖x‖ ^ 2) * ((8 : ℝ)⁻¹ * ‖x‖ ^ (-2 : ℝ)) := by
              rw [Real.rpow_neg (by positivity), show (‖x‖ ^ (2 : ℝ)) = ‖x‖ ^ 2 by norm_cast]
              field_simp [hnorm_ne]
            _ ≤ (2 * unboundedRegressionFn x) ^ 2 * cauchyLikeDensity x :=
              mul_le_mul h1 h2 (by positivity) (sq_nonneg _)
        _ = ∫⁻ x in T, ENNReal.ofReal ((2 * unboundedRegressionFn x) ^ 2) ∂P₀ := by
          dsimp [P₀]
          rw [regCovariateMeasure_apply, restrict_withDensity hT_meas]
          change ∫⁻ x in T, ENNReal.ofReal ((2 * unboundedRegressionFn x) ^ 2) *
              ENNReal.ofReal (cauchyLikeDensity x) =
            ∫⁻ x, ENNReal.ofReal ((2 * unboundedRegressionFn x) ^ 2)
              ∂((volume.restrict T).withDensity (ENNReal.ofReal ∘ cauchyLikeDensity))
          rw [lintegral_withDensity_eq_lintegral_mul _
            (ENNReal.measurable_ofReal.comp
              uniformContinuous_cauchyLikeDensity.continuous.measurable) hsq_meas]
          refine setLIntegral_congr_fun hT_meas fun x _ ↦ ?_
          dsimp [Function.comp]
          ring
        _ ≤ ∫⁻ x, ENNReal.ofReal ((2 * unboundedRegressionFn x) ^ 2) ∂P₀ :=
          setLIntegral_le_lintegral _ _
    have h_sum_top :
        2 * ((∫⁻ x, ∫⁻ smp, ENNReal.ofReal ((h₁ x - g n smp x) ^ 2) ∂Q₁ ∂P₀) +
          (∫⁻ x, ∫⁻ smp, ENNReal.ofReal ((h₂ x - g n smp x) ^ 2) ∂Q₂ ∂P₀)) = ⊤ := by
      rw [eq_top_iff]
      calc
        ⊤ = (∫⁻ x, ENNReal.ofReal ((2 * unboundedRegressionFn x) ^ 2) ∂P₀) * Q₁ Sₙ := by
          rw [h_outer_inf, ENNReal.top_mul hQ₁_Sₙ_pos.ne']
        _ = ∫⁻ x, ENNReal.ofReal ((2 * unboundedRegressionFn x) ^ 2) * Q₁ Sₙ ∂P₀ := by
          rw [lintegral_mul_const _ hsq_meas]
        _ ≤ ∫⁻ x, 2 * ((∫⁻ smp, ENNReal.ofReal ((h₁ x - g n smp x) ^ 2) ∂Q₁) +
              (∫⁻ smp, ENNReal.ofReal ((h₂ x - g n smp x) ^ 2) ∂Q₂)) ∂P₀ :=
          lintegral_mono h_inner
        _ = 2 * ((∫⁻ x, ∫⁻ smp, ENNReal.ofReal ((h₁ x - g n smp x) ^ 2) ∂Q₁ ∂P₀) +
              (∫⁻ x, ∫⁻ smp, ENNReal.ofReal ((h₂ x - g n smp x) ^ 2) ∂Q₂ ∂P₀)) := by
          have hm₁ : Measurable (fun x ↦ ∫⁻ smp, ENNReal.ofReal ((h₁ x - g n smp x) ^ 2) ∂Q₁) :=
            Measurable.lintegral_prod_left' (ENNReal.measurable_ofReal.comp
              (((hh₁_meas.comp measurable_snd).sub (hg_meas n)).pow_const 2))
          rw [lintegral_const_mul' _ _ (by simp : (2 : ℝ≥0∞) ≠ ⊤), lintegral_add_left hm₁]
    exact ENNReal.mul_ne_top (by simp) (ENNReal.add_ne_top.mpr ⟨h1_top, h2_top⟩) h_sum_top

/-- **Unbounded regression counterexample**: for the heavy-tailed probability density
`cauchyLikeDensity` on `Euc 1`, noiseless observations `Measure.dirac 0`, ANY measurable
universal regressor `g : UniversalRegressor 1`, and ANY sample size `n : ℕ`, there exists a
`1`-Lipschitz (hence uniformly continuous) regression function `h` (`unboundedRegressionFn` or
`-unboundedRegressionFn`) whose `ℝ≥0∞` expected squared error is `⊤`. -/
theorem exists_unbounded_regression_infinite_mse (g : UniversalRegressor 1)
    (hg_meas : ∀ m, Measurable (Function.uncurry (g m))) (n : ℕ) :
    ∃ h : Euc 1 → ℝ, UniformContinuous h ∧
      ∫⁻ x, ∫⁻ smp, ENNReal.ofReal ((h x - g n smp x) ^ 2)
        ∂(regTrainMeasure (fun _ ↦ cauchyLikeDensity) h (fun _ ↦ Measure.dirac 0) n)
        ∂(regCovariateMeasure cauchyLikeDensity) = ⊤ := by
  rcases exists_unbounded_regression_infinite_mse_or g hg_meas n with h1 | h2
  · exact ⟨unboundedRegressionFn, uniformContinuous_unboundedRegressionFn, h1⟩
  · exact ⟨fun x ↦ -unboundedRegressionFn x, uniformContinuous_unboundedRegressionFn.neg, h2⟩

/-- **Single-function infinite Cesàro average MSE counterexample**: for the heavy-tailed
probability density `cauchyLikeDensity` on `Euc 1`, noiseless observations `Measure.dirac 0`,
and ANY measurable universal regressor `g : UniversalRegressor 1`, there exists a single
`1`-Lipschitz (hence uniformly continuous) regression function `h` independent of `n` whose
`ℝ≥0∞` expected squared error equals `⊤` for infinitely many `n`, and whose Cesàro average
`ℝ≥0∞` expected squared error equals `⊤` for all sufficiently large `N`. -/
theorem exists_unbounded_regression_infinite_avg_mse (g : UniversalRegressor 1)
    (hg_meas : ∀ m, Measurable (Function.uncurry (g m))) :
    ∃ h : Euc 1 → ℝ,
      IsProbDensityOn volume cauchyLikeDensity ∧ UniformContinuous cauchyLikeDensity ∧
      HasUniformCesaroConvergence (fun _ ↦ cauchyLikeDensity) cauchyLikeDensity ∧
      IsBoundedZeroMeanNoise (Measure.dirac 0) 1 0 ∧ UniformContinuous h ∧
      (∃ᶠ n in atTop,
        ∫⁻ x, ∫⁻ smp, ENNReal.ofReal ((h x - g n smp x) ^ 2)
          ∂(regTrainMeasure (fun _ ↦ cauchyLikeDensity) h (fun _ ↦ Measure.dirac 0) n)
          ∂(regCovariateMeasure cauchyLikeDensity) = ⊤) ∧
      (∀ᶠ (N : ℕ) in atTop,
        (N : ℝ≥0∞)⁻¹ * ∑ i ∈ Finset.range N,
          ∫⁻ x, ∫⁻ smp, ENNReal.ofReal ((h x - g i smp x) ^ 2)
            ∂(regTrainMeasure (fun _ ↦ cauchyLikeDensity) h (fun _ ↦ Measure.dirac 0) i)
            ∂(regCovariateMeasure cauchyLikeDensity) = ⊤) := by
  have hcesaro : HasUniformCesaroConvergence (fun _ ↦ cauchyLikeDensity) cauchyLikeDensity := by
    rw [hasUniformCesaroConvergence_iff]
    intro ε hε
    filter_upwards [eventually_ne_atTop 0] with n hn0 x
    rw [inhomCesaroMean_const hn0, sub_self, abs_zero]
    exact hε
  have hnoise : IsBoundedZeroMeanNoise (Measure.dirac 0) 1 0 :=
    isBoundedZeroMeanNoise_iff.mpr ⟨Measure.dirac.isProbabilityMeasure,
      (ae_dirac_iff (isClosed_le continuous_abs continuous_const).measurableSet).mpr
        (by norm_num),
      by simp, by simp⟩
  have hfreq_or : ∃ᶠ n in atTop,
      (∫⁻ x, ∫⁻ smp, ENNReal.ofReal ((unboundedRegressionFn x - g n smp x) ^ 2)
        ∂(regTrainMeasure (fun _ ↦ cauchyLikeDensity) unboundedRegressionFn
            (fun _ ↦ Measure.dirac 0) n)
        ∂(regCovariateMeasure cauchyLikeDensity) = ⊤) ∨
      (∫⁻ x, ∫⁻ smp, ENNReal.ofReal ((-unboundedRegressionFn x - g n smp x) ^ 2)
        ∂(regTrainMeasure (fun _ ↦ cauchyLikeDensity) (fun x ↦ -unboundedRegressionFn x)
            (fun _ ↦ Measure.dirac 0) n)
        ∂(regCovariateMeasure cauchyLikeDensity) = ⊤) :=
    (Eventually.of_forall (exists_unbounded_regression_infinite_mse_or g hg_meas)).frequently
  have havg : ∀ (h : Euc 1 → ℝ),
      (∃ᶠ n in atTop,
        ∫⁻ x, ∫⁻ smp, ENNReal.ofReal ((h x - g n smp x) ^ 2)
          ∂(regTrainMeasure (fun _ ↦ cauchyLikeDensity) h (fun _ ↦ Measure.dirac 0) n)
          ∂(regCovariateMeasure cauchyLikeDensity) = ⊤) →
      ∀ᶠ (N : ℕ) in atTop,
        (N : ℝ≥0∞)⁻¹ * ∑ i ∈ Finset.range N,
          ∫⁻ x, ∫⁻ smp, ENNReal.ofReal ((h x - g i smp x) ^ 2)
            ∂(regTrainMeasure (fun _ ↦ cauchyLikeDensity) h (fun _ ↦ Measure.dirac 0) i)
            ∂(regCovariateMeasure cauchyLikeDensity) = ⊤ := by
    intro h hfreq
    obtain ⟨n₀, hn₀⟩ := hfreq.exists
    filter_upwards [eventually_ge_atTop (n₀ + 1)] with N hN
    have hmem : n₀ ∈ Finset.range N := Finset.mem_range.mpr (Nat.lt_of_succ_le hN)
    let F : ℕ → ℝ≥0∞ := fun i ↦
      ∫⁻ x, ∫⁻ smp, ENNReal.ofReal ((h x - g i smp x) ^ 2)
        ∂(regTrainMeasure (fun _ ↦ cauchyLikeDensity) h (fun _ ↦ Measure.dirac 0) i)
        ∂(regCovariateMeasure cauchyLikeDensity)
    have hsum_top : ∑ i ∈ Finset.range N, F i = ⊤ :=
      top_unique (hn₀ ▸ Finset.single_le_sum (f := F) (fun _ _ ↦ bot_le) hmem)
    change (N : ℝ≥0∞)⁻¹ * ∑ i ∈ Finset.range N, F i = ⊤
    rw [hsum_top, ENNReal.mul_top]
    exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top N)
  rcases frequently_or_distrib.mp hfreq_or with h1 | h2
  · exact ⟨unboundedRegressionFn, isProbDensityOn_cauchyLikeDensity,
      uniformContinuous_cauchyLikeDensity, hcesaro, hnoise,
      uniformContinuous_unboundedRegressionFn, h1, havg _ h1⟩
  · exact ⟨fun x ↦ -unboundedRegressionFn x, isProbDensityOn_cauchyLikeDensity,
      uniformContinuous_cauchyLikeDensity, hcesaro, hnoise,
      uniformContinuous_unboundedRegressionFn.neg, h2, havg _ h2⟩

/-- Specialization of `exists_unbounded_regression_infinite_mse` to the canonical $k$-NN
regressor `knnUniversalRegressor 1 canonicalKnnCount`. -/
theorem knnUniversalRegressor_unbounded_infinite_mse (n : ℕ) :
    ∃ h : Euc 1 → ℝ, UniformContinuous h ∧
      ∫⁻ x, ∫⁻ smp, ENNReal.ofReal
        ((h x - knnUniversalRegressor 1 canonicalKnnCount n smp x) ^ 2)
        ∂(regTrainMeasure (fun _ ↦ cauchyLikeDensity) h (fun _ ↦ Measure.dirac 0) n)
        ∂(regCovariateMeasure cauchyLikeDensity) = ⊤ :=
  exists_unbounded_regression_infinite_mse (knnUniversalRegressor 1 canonicalKnnCount)
    (measurable_knnUniversalRegressor_uncurry canonicalKnnCount) n

/-- **Negation of `IsConsistentRegressor` for unbounded uniformly continuous `h`**: for the
heavy-tailed probability density `cauchyLikeDensity` on `Euc 1`, noiseless observations
`Measure.dirac 0`, and ANY `g : UniversalRegressor 1` (even without assuming measurability a
priori), there exists a `1`-Lipschitz (hence uniformly continuous) function `h` such that `g` fails
`IsConsistentRegressor g (fun _ ↦ cauchyLikeDensity) h (fun _ ↦ Measure.dirac 0) 0`. -/
theorem exists_unbounded_regression_not_isConsistentRegressor (g : UniversalRegressor 1) :
    ∃ h : Euc 1 → ℝ, UniformContinuous h ∧
      ¬ IsConsistentRegressor g (fun _ ↦ cauchyLikeDensity) h (fun _ ↦ Measure.dirac 0) 0 := by
  by_cases hg_meas : ∀ m, Measurable (Function.uncurry (g m))
  · obtain ⟨h, hh_uc, h_inf⟩ := exists_unbounded_regression_infinite_mse g hg_meas 0
    refine ⟨h, hh_uc, fun hc ↦ ?_⟩
    rcases isConsistentRegressor_iff.mp hc with ⟨_, _, h_int_smp, h_int_x, _⟩
    have hdirac : ∀ x smp,
        ∫ u : ℝ, (h x + u - g 0 smp x) ^ 2 ∂(Measure.dirac (0 : ℝ)) = (h x - g 0 smp x) ^ 2 :=
      fun x smp ↦ by
        have hm : StronglyMeasurable (fun u : ℝ ↦ (h x + u - g 0 smp x) ^ 2) :=
          Continuous.stronglyMeasurable (by continuity)
        rw [MeasureTheory.integral_dirac' _ 0 hm, add_zero]
    have hint_smp : ∀ x, Integrable (fun smp ↦ (h x - g 0 smp x) ^ 2)
        (regTrainMeasure (fun _ ↦ cauchyLikeDensity) h (fun _ ↦ Measure.dirac 0) 0) :=
      fun x ↦ (h_int_smp 0 x).congr (ae_of_all _ fun smp ↦ hdirac x smp)
    have hint_x : Integrable
        (fun x ↦ ∫ smp, (h x - g 0 smp x) ^ 2
          ∂(regTrainMeasure (fun _ ↦ cauchyLikeDensity) h (fun _ ↦ Measure.dirac 0) 0))
        (regCovariateMeasure cauchyLikeDensity) := by
      have hx0 := h_int_x 0
      simp_rw [hdirac] at hx0
      exact hx0
    have h_inner_eq : ∀ x,
        ∫⁻ smp, ENNReal.ofReal ((h x - g 0 smp x) ^ 2)
          ∂(regTrainMeasure (fun _ ↦ cauchyLikeDensity) h (fun _ ↦ Measure.dirac 0) 0) =
        ENNReal.ofReal (∫ smp, (h x - g 0 smp x) ^ 2
          ∂(regTrainMeasure (fun _ ↦ cauchyLikeDensity) h (fun _ ↦ Measure.dirac 0) 0)) :=
      fun x ↦ (MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hint_smp x)
        (ae_of_all _ fun _ ↦ sq_nonneg _)).symm
    have h_outer_eq :
        ∫⁻ x, ∫⁻ smp, ENNReal.ofReal ((h x - g 0 smp x) ^ 2)
          ∂(regTrainMeasure (fun _ ↦ cauchyLikeDensity) h (fun _ ↦ Measure.dirac 0) 0)
          ∂(regCovariateMeasure cauchyLikeDensity) =
        ENNReal.ofReal (∫ x, ∫ smp, (h x - g 0 smp x) ^ 2
          ∂(regTrainMeasure (fun _ ↦ cauchyLikeDensity) h (fun _ ↦ Measure.dirac 0) 0)
          ∂(regCovariateMeasure cauchyLikeDensity)) := by
      simp_rw [h_inner_eq]
      exact (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_x
        (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)).symm
    rw [h_outer_eq] at h_inf
    exact ENNReal.ofReal_ne_top h_inf
  · refine ⟨fun _ ↦ 0, uniformContinuous_const, fun hc ↦ ?_⟩
    exact hg_meas (isConsistentRegressor_iff.mp hc).1

/-- **Unnormalized ball-integral counterexample**:
for `f_i = fLim = tentProbDensity 1` and `r(n, x) = canonicalRadiusSeq 1 n → 0`, the ratio
`knnExpectedBallCount f n (r n 0) 0 / (n * (\pi_1 r(n, 0)^1))` converges to `fLim 0 > 0`, whereas
the unnormalized integral `∫ y in closedBall 0 (r n 0), fLim y` converges to `0`, so their
difference converges to `tentProbDensity 1 0 > 0` rather than `0`. -/
theorem eq_kat_tits_unnormalized_counterexample :
    let f : ℕ → Euc 1 → ℝ := fun _ ↦ tentProbDensity 1
    let fLim : Euc 1 → ℝ := tentProbDensity 1
    let r : ℕ → Euc 1 → ℝ := fun n _ ↦ canonicalRadiusSeq 1 n
    (∀ i, IsProbDensityOn volume (f i)) ∧ IsProbDensityOn volume fLim ∧
    UniformContinuous fLim ∧ HasUniformCesaroConvergence f fLim ∧
    (∀ n x, 0 < r n x) ∧ Tendsto (fun n ↦ r n 0) atTop (𝓝 0) ∧
    0 < tentProbDensity 1 0 ∧
    Tendsto (fun n : ℕ ↦
      knnExpectedBallCount f n (r n 0) 0 / ((n : ℝ) * (unitBallVolume 1 * (r n 0) ^ 1)) -
        ∫ y in closedBall (0 : Euc 1) (r n 0), fLim y) atTop (𝓝 (tentProbDensity 1 0)) := by
  dsimp only
  let f : ℕ → Euc 1 → ℝ := fun _ ↦ tentProbDensity 1
  let fLim : Euc 1 → ℝ := tentProbDensity 1
  let r : ℕ → Euc 1 → ℝ := fun n _ ↦ canonicalRadiusSeq 1 n
  have hf : ∀ i, IsProbDensityOn volume (f i) := fun _ ↦ isProbDensityOn_tentProbDensity 1
  have hfLim : IsProbDensityOn volume fLim := isProbDensityOn_tentProbDensity 1
  have hfLim_uc : UniformContinuous fLim := uniformContinuous_tentProbDensity 1
  have h_cesaro : HasUniformCesaroConvergence f fLim := by
    rw [hasUniformCesaroConvergence_iff]
    intro ε hε
    filter_upwards [eventually_ne_atTop 0] with n hn0 x
    have hconst : inhomCesaroMean (fun _ ↦ fLim x) n = fLim x := inhomCesaroMean_const hn0
    have heq : inhomCesaroMean (fun i ↦ f i x) n - fLim x = 0 := by
      change inhomCesaroMean (fun _ ↦ fLim x) n - fLim x = 0
      rw [hconst, sub_self]
    rw [heq, abs_zero]
    exact hε
  have hadm := isAdmissibleRadiusSeq_canonicalRadiusSeq Nat.zero_lt_one
  have hr_pos : ∀ n x, 0 < r n x := fun n _ ↦ hadm.pos n
  have hr_zero : Tendsto (fun n ↦ r n 0) atTop (𝓝 0) := hadm.tendsto_zero
  have hZ_pos : 0 < ∫ y, tentKernel 1 y := integral_tentKernel_pos 1
  have hfLim0_eq : fLim 0 = (∫ y, tentKernel 1 y)⁻¹ := by
    dsimp [fLim]
    rw [tentProbDensity_apply, tentKernel_apply, norm_zero, sub_zero, max_eq_right zero_le_one,
      mul_one]
  have hfLim0_pos : 0 < fLim 0 := hfLim0_eq ▸ inv_pos.mpr hZ_pos
  have hfLim_le : ∀ y, fLim y ≤ fLim 0 := by
    intro y
    rw [hfLim0_eq]
    dsimp [fLim]
    rw [tentProbDensity_apply, tentKernel_apply]
    exact mul_le_of_le_one_right (inv_nonneg.mpr hZ_pos.le)
      (max_le zero_le_one (sub_le_self 1 (norm_nonneg y)))
  have hnorm_lim : Tendsto (fun n : ℕ ↦
      knnExpectedBallCount f n (r n 0) 0 / ((n : ℝ) * (unitBallVolume 1 * (r n 0) ^ 1)) -
        (unitBallVolume 1 * (r n 0) ^ 1)⁻¹ *
          ∫ y in closedBall (0 : Euc 1) (r n 0), fLim y) atTop (𝓝 0) := by
    have hunif := tendstoUniformlyOn_iff.mp
      (tendstoUniformlyOn_knnExpectedBallCount_div_sub_setIntegral
        hf hfLim h_cesaro (s := univ) fun n _ _ ↦ hr_pos n 0)
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hunif ε hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    simpa [Real.dist_eq, abs_sub_comm] using hN n hn 0 (mem_univ 0)
  have h_unnorm_zero : Tendsto (fun n : ℕ ↦ ∫ y in closedBall (0 : Euc 1) (r n 0), fLim y)
      atTop (𝓝 0) := by
    have hpow_zero : Tendsto (fun n : ℕ ↦ (r n 0) ^ 1) atTop (𝓝 0) := by simpa using hr_zero
    have hvol_zero : Tendsto (fun n : ℕ ↦ fLim 0 * (unitBallVolume 1 * (r n 0) ^ 1))
        atTop (𝓝 0) := by
      simpa using (hpow_zero.const_mul (unitBallVolume 1)).const_mul (fLim 0)
    refine squeeze_zero
      (fun n ↦ setIntegral_nonneg measurableSet_closedBall fun y _ ↦ hfLim.nonneg y)
      (fun n ↦ ?_) hvol_zero
    calc
      ∫ y in closedBall (0 : Euc 1) (r n 0), fLim y ≤
          ∫ _ in closedBall (0 : Euc 1) (r n 0), fLim 0 :=
        setIntegral_mono_on hfLim.integrable.integrableOn
          (integrableOn_const (hs := measure_closedBall_lt_top.ne) (hC := ENNReal.coe_ne_top))
          measurableSet_closedBall fun y _ ↦ hfLim_le y
      _ = fLim 0 * (unitBallVolume 1 * (r n 0) ^ 1) := by
        rw [setIntegral_const, smul_eq_mul, volume_real_closedBall 0 (hr_pos n 0).le, mul_comm]
  have h_avg_fLim0 : Tendsto (fun n : ℕ ↦
      (unitBallVolume 1 * (r n 0) ^ 1)⁻¹ * ∫ y in closedBall (0 : Euc 1) (r n 0), fLim y)
      atTop (𝓝 (fLim 0)) := by
    have hlow_lim : Tendsto (fun n : ℕ ↦ fLim 0 * (1 - r n 0)) atTop (𝓝 (fLim 0)) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hr_zero).const_mul (fLim 0)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds ?_
      (Eventually.of_forall fun n ↦ ?_)
    · filter_upwards [(tendsto_order.mp hr_zero).2 1 zero_lt_one] with n hrn_lt
      have hrn_pos : 0 < r n 0 := hr_pos n 0
      have hV_pos : 0 < unitBallVolume 1 * (r n 0) ^ 1 :=
        mul_pos (unitBallVolume_pos 1) (pow_pos hrn_pos 1)
      refine (le_inv_mul_iff₀ hV_pos).mpr ?_
      calc
        (unitBallVolume 1 * (r n 0) ^ 1) * (fLim 0 * (1 - r n 0)) =
            ∫ _ in closedBall (0 : Euc 1) (r n 0), fLim 0 * (1 - r n 0) := by
          rw [setIntegral_const, smul_eq_mul, volume_real_closedBall 0 hrn_pos.le]
        _ ≤ ∫ y in closedBall (0 : Euc 1) (r n 0), fLim y := by
          refine setIntegral_mono_on
            (integrableOn_const (hs := measure_closedBall_lt_top.ne) (hC := ENNReal.coe_ne_top))
            hfLim.integrable.integrableOn measurableSet_closedBall fun y hy ↦ ?_
          have hy_norm : ‖y‖ ≤ r n 0 := by simpa [mem_closedBall, dist_zero_right] using hy
          rw [hfLim0_eq]
          dsimp [fLim]
          rw [tentProbDensity_apply, tentKernel_apply, max_eq_right (by linarith)]
          exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hZ_pos.le)
    · have hV_pos : 0 < unitBallVolume 1 * (r n 0) ^ 1 :=
        mul_pos (unitBallVolume_pos 1) (pow_pos (hr_pos n 0) 1)
      refine (inv_mul_le_iff₀ hV_pos).mpr ?_
      calc
        ∫ y in closedBall (0 : Euc 1) (r n 0), fLim y ≤
            ∫ _ in closedBall (0 : Euc 1) (r n 0), fLim 0 :=
          setIntegral_mono_on hfLim.integrable.integrableOn
            (integrableOn_const (hs := measure_closedBall_lt_top.ne) (hC := ENNReal.coe_ne_top))
            measurableSet_closedBall fun y _ ↦ hfLim_le y
        _ = (unitBallVolume 1 * (r n 0) ^ 1) * fLim 0 := by
          rw [setIntegral_const, smul_eq_mul, volume_real_closedBall 0 (hr_pos n 0).le]
  refine ⟨hf, hfLim, hfLim_uc, h_cesaro, hr_pos, hr_zero, hfLim0_pos, ?_⟩
  have hsum := (hnorm_lim.add h_avg_fLim0).sub h_unnorm_zero
  simp only [zero_add, sub_zero] at hsum
  refine hsum.congr fun n ↦ ?_
  ring

end ErrataCounterexamples

end Papers.arxiv_2404_02262
