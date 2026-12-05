module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Yu. Osipenko, "Optimal recovery of
   linear operators from information of random functions", arXiv:2405.11363v1,
   https://arxiv.org/abs/2405.11363v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11363.Defs

/-!
# Optimal Recovery Upper Bound

Section 2, Part 2 ("2. The upper bound") of K. Yu. Osipenko's
*Optimal recovery of linear operators from information of random functions*
(`main.tex`), establishing the error upper bound for
multiplication recovery methods and the optimal cutoff multiplier method
`Papers.arxiv_2405_11363.optimalMultiplierMethod`.

## Main declarations

* **Cutoff weight integrals**:
  `Papers.arxiv_2405_11363.integrableOn_cutoffWeight_mul_norm_sq`,
  `Papers.arxiv_2405_11363.integrableOn_cutoffWeight_sq_mul_norm_sq`,
  `Papers.arxiv_2405_11363.integral_cutoffWeight_mul_norm_sq_nonneg`,
  `Papers.arxiv_2405_11363.optimalMultiplierWeight_ae_eq_on_Icc`,
  `Papers.arxiv_2405_11363.integral_cutoffWeight_eq_integral_one_sub`,
  `Papers.arxiv_2405_11363.integral_cutoffWeight_eq_integral_sub`,
  `Papers.arxiv_2405_11363.integral_cutoffWeight_sq_mul_norm_sq_eq`.
* **Linearity and bias-variance orthogonality decomposition**:
  `Papers.arxiv_2405_11363.optimalMultiplierMethod_eq_mulOp`,
  `Papers.arxiv_2405_11363.optimalMultiplierMethod_add`,
  `Papers.arxiv_2405_11363.optimalMultiplierMethod_neg`,
  `Papers.arxiv_2405_11363.optimalMultiplierMethod_sub`,
  `Papers.arxiv_2405_11363.integral_re_inner_mulOp_sub_eq_zero`,
  `Papers.arxiv_2405_11363.integral_re_inner_optimalMultiplierMethod_sub_eq_zero`,
  `Papers.arxiv_2405_11363.lintegral_norm_sq_mulOp_sub_le`,
  `Papers.arxiv_2405_11363.integrable_norm_sq_mulOp_sub`,
  `Papers.arxiv_2405_11363.lintegral_norm_sq_optimalMultiplierMethod_sub_le`,
  `Papers.arxiv_2405_11363.integrable_norm_sq_optimalMultiplierMethod_sub`,
  `Papers.arxiv_2405_11363.lintegral_error_mulOp_eq`,
  `Papers.arxiv_2405_11363.lintegral_error_mul_le`,
  `Papers.arxiv_2405_11363.lintegral_error_optimalMultiplierMethod_le`.
* **Algebraic cancellation and optimal method upper bound**:
  `Papers.arxiv_2405_11363.bias_add_variance_eq_cutoffWeight_integral`,
  `Papers.arxiv_2405_11363.methodErrorSq_optimalMultiplierMethod_le`,
  `Papers.arxiv_2405_11363.methodError_optimalMultiplierMethod_le`.

## Source correspondence

Read against `main.tex` (Section 2, Part 2, lines 336–395):

* Linearity and cross-term vanishing via `\eqref{eq1}` (lines 338–350):
  `optimalMultiplierMethod_sub`, `integral_re_inner_mulOp_sub_eq_zero`,
  `integral_re_inner_optimalMultiplierMethod_sub_eq_zero`.
* Tonelli variance bound via `\eqref{eq2}` and pointwise variance (lines 351–358):
  `lintegral_norm_sq_mulOp_sub_le`, `integrable_norm_sq_mulOp_sub`,
  `lintegral_norm_sq_optimalMultiplierMethod_sub_le`.
* General bounded-symbol essential-supremum error bound (lines 359–366):
  `lintegral_error_mul_le`.
* Cutoff bias-variance cancellation using `f(t_\delta) = \delta^{-2}` and upper bound
  `\eqref{eb}` (lines 368–394):
  `integral_cutoffWeight_eq_integral_one_sub`,
  `lintegral_error_optimalMultiplierMethod_le`,
  `bias_add_variance_eq_cutoffWeight_integral`,
  `methodErrorSq_optimalMultiplierMethod_le`,
  `methodError_optimalMultiplierMethod_le`.

-/

@[expose] public section
noncomputable section

open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace

namespace Papers.arxiv_2405_11363

attribute [local instance] RandomL2Fun.instMeas RandomL2Fun.instProb

section Helpers

private theorem ae_ne_zero : ∀ᵐ (t : ℝ) ∂volume, t ≠ 0 :=
  compl_mem_ae_iff.mpr (measure_singleton (μ := (volume : Measure ℝ)) 0)

private theorem ae_even_eval {α : Type*} {f : ℝ → α} (hf : Function.Even f) (t : ℝ) :
    f |t| = f t := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
  · rw [abs_of_nonpos ht, hf t]

private theorem lp_norm_sq_eq_integral_norm_sq (g : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖g‖ ^ 2 = ∫ t : ℝ, ‖(g : ℝ → ℂ) t‖ ^ 2 := by
  have hre : ‖g‖ ^ 2 = RCLike.re ⟪g, g⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) g).symm
  rw [hre, L2.inner_def, ← integral_re (L2.integrable_inner g g)]
  exact integral_congr_ae (.of_forall fun t ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (g t))

private theorem lp_enorm_sq_eq_lintegral_enorm_sq (g : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖g‖ₑ ^ 2 = ∫⁻ t : ℝ, ‖(g : ℝ → ℂ) t‖ₑ ^ 2 := by
  have hg_sq : Integrable (fun t : ℝ ↦ ‖(g : ℝ → ℂ) t‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mp (Lp.memLp g)
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), lp_norm_sq_eq_integral_norm_sq,
    ofReal_integral_eq_lintegral_ofReal hg_sq (.of_forall fun _ ↦ sq_nonneg _)]
  exact lintegral_congr_ae
    (.of_forall fun t ↦ by dsimp only; rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm])

private theorem memLp_mul_of_memLp_top {σ : ℝ → ℂ} (hσ : MemLp σ ∞ volume)
    (z : Lp ℂ 2 (volume : Measure ℝ)) :
    MemLp (fun t ↦ σ t * (z : ℝ → ℂ) t) 2 volume :=
  hσ.fun_mul (Lp.memLp z)

private theorem measurable_optimalMultiplierWeight {ν : ℝ → ℝ} {μ : ℝ → ℂ}
    (hν_cont : Continuous ν) (hμ_cont : Continuous μ) (t_δ : ℝ) :
    Measurable (optimalMultiplierWeight μ ν t_δ) := by
  have heq : optimalMultiplierWeight μ ν t_δ = fun t ↦
      max (1 - Real.sqrt (ν t) / ‖μ t‖ * (‖μ t_δ‖ / Real.sqrt (ν t_δ))) 0 :=
    funext (optimalMultiplierWeight_def μ ν t_δ)
  rw [heq]
  exact (measurable_const.sub ((hν_cont.sqrt.measurable.div
    (continuous_norm.comp hμ_cont).measurable).mul measurable_const)).max measurable_const

private theorem integrableOn_cutoffWeight_pow_mul_norm_sq {ν : ℝ → ℝ} {μ : ℝ → ℂ}
    (hν_cont : Continuous ν) (hμ_cont : Continuous μ) (t_δ : ℝ) (k : ℕ) :
    IntegrableOn (fun t ↦ ‖μ t‖ ^ 2 * (optimalMultiplierWeight μ ν t_δ t) ^ k)
      (Set.Icc (-t_δ) t_δ) volume := by
  have hmeas : AEStronglyMeasurable
      (fun t ↦ ‖μ t‖ ^ 2 * (optimalMultiplierWeight μ ν t_δ t) ^ k)
      (volume.restrict (Set.Icc (-t_δ) t_δ)) :=
    (((continuous_norm.comp hμ_cont).pow 2).measurable.mul
      ((measurable_optimalMultiplierWeight hν_cont hμ_cont t_δ).pow_const k)).aestronglyMeasurable
  have hdom : IntegrableOn (fun t ↦ ‖μ t‖ ^ 2) (Set.Icc (-t_δ) t_δ) volume :=
    ((continuous_norm.comp hμ_cont).pow 2).integrableOn_Icc
  refine hdom.mono' hmeas (.of_forall fun t ↦ ?_)
  have hw0 : 0 ≤ optimalMultiplierWeight μ ν t_δ t := optimalMultiplierWeight_nonneg _ _ _ _
  have hw1 : optimalMultiplierWeight μ ν t_δ t ≤ 1 := optimalMultiplierWeight_le_one _ _ _ _
  have hpow0 : 0 ≤ (optimalMultiplierWeight μ ν t_δ t) ^ k := pow_nonneg hw0 k
  have hpow1 : (optimalMultiplierWeight μ ν t_δ t) ^ k ≤ 1 := pow_le_one₀ hw0 hw1
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hpow0)]
  exact mul_le_of_le_one_right (sq_nonneg _) hpow1

private theorem cutoffWeight_eq_one_sub_of_mem_Icc {ν : ℝ → ℝ} {μ : ℝ → ℂ}
    (hν_even : Function.Even ν) (hμ_even : Function.Even (fun t ↦ ‖μ t‖))
    (hratio_anti : AntitoneOn (fun t ↦ ‖μ t‖ / Real.sqrt (ν t)) (Set.Ioi 0))
    {t_δ t : ℝ} (ht_δ : 0 < t_δ) (ht0 : t ≠ 0) (ht : t ∈ Set.Icc (-t_δ) t_δ)
    (hνt : 0 < ν t) (hμt : 0 < ‖μ t‖) :
    optimalMultiplierWeight μ ν t_δ t =
      1 - Real.sqrt (ν t) / ‖μ t‖ * (‖μ t_δ‖ / Real.sqrt (ν t_δ)) := by
  have hle : ‖μ t_δ‖ / Real.sqrt (ν t_δ) ≤ ‖μ t‖ / Real.sqrt (ν t) := by
    simpa [ae_even_eval hμ_even t, ae_even_eval hν_even t] using
      hratio_anti (abs_pos.mpr ht0) ht_δ (abs_le.mpr ht)
  have hmul_le : Real.sqrt (ν t) / ‖μ t‖ * (‖μ t_δ‖ / Real.sqrt (ν t_δ)) ≤ 1 := by
    calc
      Real.sqrt (ν t) / ‖μ t‖ * (‖μ t_δ‖ / Real.sqrt (ν t_δ))
        ≤ Real.sqrt (ν t) / ‖μ t‖ * (‖μ t‖ / Real.sqrt (ν t)) :=
          mul_le_mul_of_nonneg_left hle (div_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      _ = 1 := by field_simp [(Real.sqrt_pos.mpr hνt).ne', hμt.ne']
  rw [optimalMultiplierWeight_def, max_eq_left (sub_nonneg.mpr hmul_le)]

private theorem norm_sq_mul_one_sub_ratio_eq (μ : ℝ → ℂ) (ν : ℝ → ℝ) (t_δ t : ℝ) :
    ‖μ t‖ ^ 2 * (1 - Real.sqrt (ν t) / ‖μ t‖ * (‖μ t_δ‖ / Real.sqrt (ν t_δ))) =
      ‖μ t‖ ^ 2 - ‖μ t‖ * Real.sqrt (ν t) * (‖μ t_δ‖ / Real.sqrt (ν t_δ)) := by
  by_cases hμ : ‖μ t‖ = 0
  · simp [hμ]
  · rw [mul_sub, mul_one]
    congr 1
    field_simp [hμ]

private theorem cutoffObjective_eq_sub_integrals {μ : ℝ → ℂ} {ν : ℝ → ℝ}
    (hν_cont : Continuous ν) (hν_pos : ∀ᵐ t ∂volume, 0 < ν t) (hμ_cont : Continuous μ)
    (s : ℝ) :
    cutoffObjective μ ν s =
      Real.sqrt (ν s) / ‖μ s‖ * (∫ t in Set.Icc (-s) s, ‖μ t‖ * Real.sqrt (ν t)) -
        ∫ t in Set.Icc (-s) s, ν t := by
  have hint1 : IntegrableOn (fun t ↦ Real.sqrt (ν s) / ‖μ s‖ * (‖μ t‖ * Real.sqrt (ν t)))
      (Set.Icc (-s) s) volume :=
    (continuous_const.mul ((continuous_norm.comp hμ_cont).mul hν_cont.sqrt)).integrableOn_Icc
  rw [cutoffObjective_def, integral_congr_ae (cutoffIntegrand_ae_eq hν_pos s).restrict,
    integral_sub hint1 hν_cont.integrableOn_Icc, integral_const_mul]

private theorem norm_sq_optimalMultiplierWeight_mul (μ : ℝ → ℂ) (ν : ℝ → ℝ) (t_δ : ℝ) :
    (fun t ↦ ‖((optimalMultiplierWeight μ ν t_δ t : ℝ) : ℂ) * μ t‖ ^ 2) =
      fun t ↦ ‖μ t‖ ^ 2 * (optimalMultiplierWeight μ ν t_δ t) ^ 2 := by
  ext t
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (optimalMultiplierWeight_nonneg _ _ _ _),
    mul_pow, mul_comm]

private theorem enorm_sq_mulOp_sub_eq_lintegral {σ : ℝ → ℂ} (hσ_top : MemLp σ ∞ volume)
    (x : Lp ℂ 2 (volume : Measure ℝ)) (y : RandomL2Fun) (ω : y.Ω) :
    ‖mulOp σ (y.toLp ω - x)‖ₑ ^ 2 =
      ∫⁻ t : ℝ, ‖σ t * (y.eval ω t - (x : ℝ → ℂ) t)‖ₑ ^ 2 ∂volume := by
  have hmul_mem : MemLp (fun t ↦ σ t * ((y.toLp ω - x : Lp ℂ 2 volume) : ℝ → ℂ) t) 2 volume :=
    memLp_mul_of_memLp_top hσ_top (y.toLp ω - x)
  rw [lp_enorm_sq_eq_lintegral_enorm_sq]
  refine lintegral_congr_ae ?_
  filter_upwards [coeFn_mulOp hmul_mem, Lp.coeFn_sub (y.toLp ω) x, y.coeFn_toLp ω] with
    t ht1 ht2 ht3
  rw [ht1, ht2, Pi.sub_apply, ht3]

private theorem aemeasurable_enorm_sq_mul {σ : ℝ → ℂ} (hσ_top : MemLp σ ∞ volume)
    (x : Lp ℂ 2 (volume : Measure ℝ)) (y : RandomL2Fun) :
    AEMeasurable
      (Function.uncurry fun (ω : y.Ω) (t : ℝ) ↦ ‖σ t * (y.eval ω t - (x : ℝ → ℂ) t)‖ₑ ^ 2)
      (y.prob.prod volume) := by
  have hσ_snd : AEMeasurable (fun z : y.Ω × ℝ ↦ σ z.2) (y.prob.prod volume) :=
    hσ_top.aestronglyMeasurable.aemeasurable.comp_snd
  have hy_meas : AEMeasurable (fun z : y.Ω × ℝ ↦ y.eval z.1 z.2) (y.prob.prod volume) :=
    y.jointMeas.aemeasurable
  have hx_meas : AEMeasurable (fun z : y.Ω × ℝ ↦ (x : ℝ → ℂ) z.2) (y.prob.prod volume) :=
    (Lp.stronglyMeasurable x).measurable.comp measurable_snd |>.aemeasurable
  exact ((hσ_snd.mul (hy_meas.sub hx_meas)).eNorm.pow_const 2)

end Helpers

section CutoffWeightIntegrals

/-- Integrability of `t ↦ ‖μ t‖ ^ 2 * optimalMultiplierWeight μ ν t_δ t` on `Set.Icc (-t_δ) t_δ`
for continuous `ν` and `μ`. -/
theorem integrableOn_cutoffWeight_mul_norm_sq {ν : ℝ → ℝ} {μ : ℝ → ℂ}
    (hν_cont : Continuous ν) (hμ_cont : Continuous μ) (t_δ : ℝ) :
    IntegrableOn (fun t ↦ ‖μ t‖ ^ 2 * optimalMultiplierWeight μ ν t_δ t)
      (Set.Icc (-t_δ) t_δ) volume := by
  simpa using integrableOn_cutoffWeight_pow_mul_norm_sq hν_cont hμ_cont t_δ 1

/-- Integrability of `t ↦ ‖μ t‖ ^ 2 * (optimalMultiplierWeight μ ν t_δ t) ^ 2` on
`Set.Icc (-t_δ) t_δ` for continuous `ν` and `μ`. -/
theorem integrableOn_cutoffWeight_sq_mul_norm_sq {ν : ℝ → ℝ} {μ : ℝ → ℂ}
    (hν_cont : Continuous ν) (hμ_cont : Continuous μ) (t_δ : ℝ) :
    IntegrableOn (fun t ↦ ‖μ t‖ ^ 2 * (optimalMultiplierWeight μ ν t_δ t) ^ 2)
      (Set.Icc (-t_δ) t_δ) volume :=
  integrableOn_cutoffWeight_pow_mul_norm_sq hν_cont hμ_cont t_δ 2

/-- Non-negativity of the cutoff weight integral
`∫ t in Set.Icc (-t_δ) t_δ, ‖μ t‖ ^ 2 * optimalMultiplierWeight μ ν t_δ t`. -/
theorem integral_cutoffWeight_mul_norm_sq_nonneg (μ : ℝ → ℂ) (ν : ℝ → ℝ) (t_δ : ℝ) :
    0 ≤ ∫ t in Set.Icc (-t_δ) t_δ, ‖μ t‖ ^ 2 * optimalMultiplierWeight μ ν t_δ t :=
  setIntegral_nonneg measurableSet_Icc
    fun _ _ ↦ mul_nonneg (sq_nonneg _) (optimalMultiplierWeight_nonneg _ _ _ _)

/-- Almost-everywhere evaluation of `optimalMultiplierWeight μ ν t_δ` on `Set.Icc (-t_δ) t_δ`
under Section 2 hypotheses and `0 < t_δ`. -/
theorem optimalMultiplierWeight_ae_eq_on_Icc {ν : ℝ → ℝ} {μ : ℝ → ℂ}
    (hν_cont : Continuous ν) (hν_pos : ∀ᵐ t ∂volume, 0 < ν t) (hν_even : Function.Even ν)
    (hμ_cont : Continuous μ) (hμ_pos : ∀ᵐ t ∂volume, 0 < ‖μ t‖)
    (hμ_even : Function.Even (fun t ↦ ‖μ t‖))
    (hratio_anti : AntitoneOn (fun t ↦ ‖μ t‖ / Real.sqrt (ν t)) (Set.Ioi 0))
    {t_δ : ℝ} (ht_δ : 0 < t_δ) :
    ∀ᵐ t ∂volume.restrict (Set.Icc (-t_δ) t_δ),
      optimalMultiplierWeight μ ν t_δ t =
        1 - Real.sqrt (ν t) / ‖μ t‖ * (‖μ t_δ‖ / Real.sqrt (ν t_δ)) := by
  have hpos := pos_of_ae_pos_of_antitoneOn hν_cont hν_pos hν_even hμ_cont hμ_pos hμ_even hratio_anti
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae ae_ne_zero] with t ht ht0
  obtain ⟨hνt, hμt⟩ := hpos t ht0
  exact cutoffWeight_eq_one_sub_of_mem_Icc hν_even hμ_even hratio_anti ht_δ ht0 ht hνt hμt

/-- Equality between `∫ t in Set.Icc (-t_δ) t_δ, ‖μ t‖ ^ 2 * optimalMultiplierWeight μ ν t_δ t`
and the untruncated ratio integral under Section 2 hypotheses and `0 < t_δ`. -/
theorem integral_cutoffWeight_eq_integral_one_sub {ν : ℝ → ℝ} {μ : ℝ → ℂ}
    (hν_cont : Continuous ν) (hν_pos : ∀ᵐ t ∂volume, 0 < ν t) (hν_even : Function.Even ν)
    (hμ_cont : Continuous μ) (hμ_pos : ∀ᵐ t ∂volume, 0 < ‖μ t‖)
    (hμ_even : Function.Even (fun t ↦ ‖μ t‖))
    (hratio_anti : AntitoneOn (fun t ↦ ‖μ t‖ / Real.sqrt (ν t)) (Set.Ioi 0))
    {t_δ : ℝ} (ht_δ : 0 < t_δ) :
    ∫ t in Set.Icc (-t_δ) t_δ, ‖μ t‖ ^ 2 * optimalMultiplierWeight μ ν t_δ t =
      ∫ t in Set.Icc (-t_δ) t_δ,
        ‖μ t‖ ^ 2 * (1 - Real.sqrt (ν t) / ‖μ t‖ * (‖μ t_δ‖ / Real.sqrt (ν t_δ))) := by
  refine integral_congr_ae ?_
  filter_upwards [optimalMultiplierWeight_ae_eq_on_Icc hν_cont hν_pos hν_even hμ_cont hμ_pos
    hμ_even hratio_anti ht_δ] with t ht
  rw [ht]

/-- Division-free integral identity for `‖μ t‖ ^ 2 * optimalMultiplierWeight μ ν t_δ t` on
`Set.Icc (-t_δ) t_δ` under Section 2 hypotheses and `0 < t_δ`. -/
theorem integral_cutoffWeight_eq_integral_sub {ν : ℝ → ℝ} {μ : ℝ → ℂ}
    (hν_cont : Continuous ν) (hν_pos : ∀ᵐ t ∂volume, 0 < ν t) (hν_even : Function.Even ν)
    (hμ_cont : Continuous μ) (hμ_pos : ∀ᵐ t ∂volume, 0 < ‖μ t‖)
    (hμ_even : Function.Even (fun t ↦ ‖μ t‖))
    (hratio_anti : AntitoneOn (fun t ↦ ‖μ t‖ / Real.sqrt (ν t)) (Set.Ioi 0))
    {t_δ : ℝ} (ht_δ : 0 < t_δ) :
    ∫ t in Set.Icc (-t_δ) t_δ, ‖μ t‖ ^ 2 * optimalMultiplierWeight μ ν t_δ t =
      ∫ t in Set.Icc (-t_δ) t_δ,
        (‖μ t‖ ^ 2 - ‖μ t‖ * Real.sqrt (ν t) * (‖μ t_δ‖ / Real.sqrt (ν t_δ))) := by
  rw [integral_cutoffWeight_eq_integral_one_sub hν_cont hν_pos hν_even hμ_cont hμ_pos hμ_even
    hratio_anti ht_δ]
  exact integral_congr_ae (.of_forall fun t ↦ norm_sq_mul_one_sub_ratio_eq μ ν t_δ t)

/-- Global integrability of `t ↦ ‖μ t‖ ^ 2 * (optimalMultiplierWeight μ ν t_δ t) ^ 2` on `ℝ`
under Section 2 hypotheses and `0 < t_δ`. -/
theorem integrable_cutoffWeight_sq_mul_norm_sq {ν : ℝ → ℝ} {μ : ℝ → ℂ}
    (hν_cont : Continuous ν) (hν_pos : ∀ᵐ t ∂volume, 0 < ν t) (hν_even : Function.Even ν)
    (hμ_cont : Continuous μ) (hμ_pos : ∀ᵐ t ∂volume, 0 < ‖μ t‖)
    (hμ_even : Function.Even (fun t ↦ ‖μ t‖))
    (hratio_anti : AntitoneOn (fun t ↦ ‖μ t‖ / Real.sqrt (ν t)) (Set.Ioi 0))
    {t_δ : ℝ} (ht_δ : 0 < t_δ) :
    Integrable (fun t ↦ ‖μ t‖ ^ 2 * (optimalMultiplierWeight μ ν t_δ t) ^ 2) volume := by
  have hind : (fun t ↦ ‖μ t‖ ^ 2 * (optimalMultiplierWeight μ ν t_δ t) ^ 2) =
      (Set.Icc (-t_δ) t_δ).indicator
        (fun t ↦ ‖μ t‖ ^ 2 * (optimalMultiplierWeight μ ν t_δ t) ^ 2) := by
    ext t
    by_cases ht : t ∈ Set.Icc (-t_δ) t_δ
    · simp [ht]
    · have habs : t_δ ≤ |t| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
        rcases ht with hlt | hgt
        · exact le_abs.mpr (Or.inr (by linarith))
        · exact le_abs.mpr (Or.inl hgt.le)
      simp [ht, optimalMultiplierWeight_eq_zero_of_abs_ge hν_cont hν_pos hν_even hμ_cont hμ_pos
        hμ_even hratio_anti ht_δ habs]
  rw [hind]
  exact (integrableOn_cutoffWeight_sq_mul_norm_sq hν_cont hμ_cont t_δ).integrable_indicator
    measurableSet_Icc

/-- Global-to-cutoff integral equality for `‖μ t‖ ^ 2 * (optimalMultiplierWeight μ ν t_δ t) ^ 2`
under Section 2 hypotheses and `0 < t_δ`. -/
theorem integral_cutoffWeight_sq_mul_norm_sq_eq {ν : ℝ → ℝ} {μ : ℝ → ℂ}
    (hν_cont : Continuous ν) (hν_pos : ∀ᵐ t ∂volume, 0 < ν t) (hν_even : Function.Even ν)
    (hμ_cont : Continuous μ) (hμ_pos : ∀ᵐ t ∂volume, 0 < ‖μ t‖)
    (hμ_even : Function.Even (fun t ↦ ‖μ t‖))
    (hratio_anti : AntitoneOn (fun t ↦ ‖μ t‖ / Real.sqrt (ν t)) (Set.Ioi 0))
    {t_δ : ℝ} (ht_δ : 0 < t_δ) :
    ∫ t : ℝ, ‖μ t‖ ^ 2 * (optimalMultiplierWeight μ ν t_δ t) ^ 2 =
      ∫ t in Set.Icc (-t_δ) t_δ, ‖μ t‖ ^ 2 * (optimalMultiplierWeight μ ν t_δ t) ^ 2 := by
  rw [← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  by_cases ht : t ∈ Set.Icc (-t_δ) t_δ
  · simp [ht]
  · have habs : t_δ ≤ |t| := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
      rcases ht with hlt | hgt
      · exact le_abs.mpr (Or.inr (by linarith))
      · exact le_abs.mpr (Or.inl hgt.le)
    simp [ht, optimalMultiplierWeight_eq_zero_of_abs_ge hν_cont hν_pos hν_even hμ_cont hμ_pos
      hμ_even hratio_anti ht_δ habs]

end CutoffWeightIntegrals

section BiasVarianceDecomposition

/-- Under Section 2 hypotheses and `0 < t_δ`, `optimalMultiplierMethod μ ν t_δ` agrees with
`mulOp` for the effective symbol `t ↦ (optimalMultiplierWeight μ ν t_δ t : ℂ) * μ t`. -/
theorem optimalMultiplierMethod_eq_mulOp {ν : ℝ → ℝ} {μ : ℝ → ℂ}
    (hν_cont : Continuous ν) (hν_pos : ∀ᵐ t ∂volume, 0 < ν t) (hν_even : Function.Even ν)
    (hμ_cont : Continuous μ) (hμ_pos : ∀ᵐ t ∂volume, 0 < ‖μ t‖)
    (hμ_even : Function.Even (fun t ↦ ‖μ t‖))
    (hratio_anti : AntitoneOn (fun t ↦ ‖μ t‖ / Real.sqrt (ν t)) (Set.Ioi 0))
    {t_δ : ℝ} (ht_δ : 0 < t_δ) (y : Lp ℂ 2 (volume : Measure ℝ)) :
    optimalMultiplierMethod μ ν t_δ y =
      mulOp (fun t ↦ ((optimalMultiplierWeight μ ν t_δ t : ℝ) : ℂ) * μ t) y := by
  have hmem : MemLp
      (fun t ↦ (((optimalMultiplierWeight μ ν t_δ t : ℝ) : ℂ) * μ t) * (y : ℝ → ℂ) t)
      2 volume :=
    memLp_optimalMultiplierMethod_integrand hν_cont hν_pos hν_even hμ_cont hμ_pos hμ_even
      hratio_anti ht_δ y
  exact Lp.ext_iff.mpr <|
    (coeFn_optimalMultiplierMethod hν_cont hν_pos hν_even hμ_cont hμ_pos hμ_even hratio_anti
      ht_δ y).trans (coeFn_mulOp hmem).symm

/-- Additivity of `optimalMultiplierMethod μ ν t_δ` under Section 2 hypotheses and `0 < t_δ`. -/
theorem optimalMultiplierMethod_add {ν : ℝ → ℝ} {μ : ℝ → ℂ}
    (hν_cont : Continuous ν) (hν_pos : ∀ᵐ t ∂volume, 0 < ν t) (hν_even : Function.Even ν)
    (hμ_cont : Continuous μ) (hμ_pos : ∀ᵐ t ∂volume, 0 < ‖μ t‖)
    (hμ_even : Function.Even (fun t ↦ ‖μ t‖))
    (hratio_anti : AntitoneOn (fun t ↦ ‖μ t‖ / Real.sqrt (ν t)) (Set.Ioi 0))
    {t_δ : ℝ} (ht_δ : 0 < t_δ) (y₁ y₂ : Lp ℂ 2 (volume : Measure ℝ)) :
    optimalMultiplierMethod μ ν t_δ (y₁ + y₂) =
      optimalMultiplierMethod μ ν t_δ y₁ + optimalMultiplierMethod μ ν t_δ y₂ := by
  rw [optimalMultiplierMethod_eq_mulOp hν_cont hν_pos hν_even hμ_cont hμ_pos hμ_even hratio_anti
      ht_δ,
    optimalMultiplierMethod_eq_mulOp hν_cont hν_pos hν_even hμ_cont hμ_pos hμ_even hratio_anti
      ht_δ y₁,
    optimalMultiplierMethod_eq_mulOp hν_cont hν_pos hν_even hμ_cont hμ_pos hμ_even hratio_anti
      ht_δ y₂]
  exact mulOp_add
    (memLp_optimalMultiplierMethod_integrand hν_cont hν_pos hν_even hμ_cont hμ_pos hμ_even
      hratio_anti ht_δ y₁)
    (memLp_optimalMultiplierMethod_integrand hν_cont hν_pos hν_even hμ_cont hμ_pos hμ_even
      hratio_anti ht_δ y₂)

/-- Negation preservation of `optimalMultiplierMethod μ ν t_δ` under Section 2 hypotheses and
`0 < t_δ`. -/
theorem optimalMultiplierMethod_neg {ν : ℝ → ℝ} {μ : ℝ → ℂ}
    (hν_cont : Continuous ν) (hν_pos : ∀ᵐ t ∂volume, 0 < ν t) (hν_even : Function.Even ν)
    (hμ_cont : Continuous μ) (hμ_pos : ∀ᵐ t ∂volume, 0 < ‖μ t‖)
    (hμ_even : Function.Even (fun t ↦ ‖μ t‖))
    (hratio_anti : AntitoneOn (fun t ↦ ‖μ t‖ / Real.sqrt (ν t)) (Set.Ioi 0))
    {t_δ : ℝ} (ht_δ : 0 < t_δ) (y : Lp ℂ 2 (volume : Measure ℝ)) :
    optimalMultiplierMethod μ ν t_δ (-y) = -optimalMultiplierMethod μ ν t_δ y := by
  rw [optimalMultiplierMethod_eq_mulOp hν_cont hν_pos hν_even hμ_cont hμ_pos hμ_even hratio_anti
      ht_δ,
    optimalMultiplierMethod_eq_mulOp hν_cont hν_pos hν_even hμ_cont hμ_pos hμ_even hratio_anti
      ht_δ y]
  exact mulOp_neg
    (memLp_optimalMultiplierMethod_integrand hν_cont hν_pos hν_even hμ_cont hμ_pos hμ_even
      hratio_anti ht_δ y)

/-- Subtractivity of `optimalMultiplierMethod μ ν t_δ` under Section 2 hypotheses and `0 < t_δ`. -/
theorem optimalMultiplierMethod_sub {ν : ℝ → ℝ} {μ : ℝ → ℂ}
    (hν_cont : Continuous ν) (hν_pos : ∀ᵐ t ∂volume, 0 < ν t) (hν_even : Function.Even ν)
    (hμ_cont : Continuous μ) (hμ_pos : ∀ᵐ t ∂volume, 0 < ‖μ t‖)
    (hμ_even : Function.Even (fun t ↦ ‖μ t‖))
    (hratio_anti : AntitoneOn (fun t ↦ ‖μ t‖ / Real.sqrt (ν t)) (Set.Ioi 0))
    {t_δ : ℝ} (ht_δ : 0 < t_δ) (y₁ y₂ : Lp ℂ 2 (volume : Measure ℝ)) :
    optimalMultiplierMethod μ ν t_δ (y₁ - y₂) =
      optimalMultiplierMethod μ ν t_δ y₁ - optimalMultiplierMethod μ ν t_δ y₂ := by
  rw [sub_eq_add_neg,
    optimalMultiplierMethod_add hν_cont hν_pos hν_even hμ_cont hμ_pos hμ_even hratio_anti ht_δ,
    optimalMultiplierMethod_neg hν_cont hν_pos hν_even hμ_cont hμ_pos hμ_even hratio_anti ht_δ,
    sub_eq_add_neg]

/-- Zero cross-term expectation for any bounded multiplier `mulOp σ` via `\eqref{eq1}`. -/
theorem integral_re_inner_mulOp_sub_eq_zero {σ : ℝ → ℂ} (hσ : MemLp σ ∞ volume)
    (x e_bias : Lp ℂ 2 (volume : Measure ℝ)) {δ : ℝ} {y : RandomL2Fun}
    (hy : y ∈ admissibleRandomL2Funs x δ) :
    Integrable (fun ω : y.Ω ↦ RCLike.re ⟪mulOp σ (y.toLp ω - x), e_bias⟫_ℂ) y.prob ∧
      (∫ ω : y.Ω, RCLike.re ⟪mulOp σ (y.toLp ω - x), e_bias⟫_ℂ ∂y.prob) = 0 := by
  have he_star : MemLp (fun t : ℝ ↦ star ((e_bias : ℝ → ℂ) t)) 2 volume := by
    have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ star ((e_bias : ℝ → ℂ) t)) volume :=
      continuous_star.comp_aestronglyMeasurable (Lp.aestronglyMeasurable e_bias)
    have hsq : Integrable (fun t : ℝ ↦ ‖star ((e_bias : ℝ → ℂ) t)‖ ^ 2) volume := by
      have h1 : Integrable (fun t : ℝ ↦ ‖(e_bias : ℝ → ℂ) t‖ ^ 2) volume :=
        (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable e_bias)).mp (Lp.memLp e_bias)
      exact h1.congr (.of_forall fun t ↦ by simp)
    exact (memLp_two_iff_integrable_sq_norm hmeas).mpr hsq
  have hp_mem : MemLp (fun t : ℝ ↦ star ((e_bias : ℝ → ℂ) t) * σ t) 2 volume := by
    have heq : (fun t : ℝ ↦ star ((e_bias : ℝ → ℂ) t) * σ t) =
        (fun t : ℝ ↦ σ t * star ((e_bias : ℝ → ℂ) t)) := by
      ext t; ring
    rw [heq]
    exact hσ.fun_mul he_star
  let p : Lp ℂ 2 (volume : Measure ℝ) := hp_mem.toLp _
  have hint_px : Integrable (fun t : ℝ ↦ (p : ℝ → ℂ) t * (x : ℝ → ℂ) t) volume :=
    (Lp.memLp p).integrable_mul (Lp.memLp x)
  have hinner_eq : ∀ ω : y.Ω,
      ⟪mulOp σ (y.toLp ω - x), e_bias⟫_ℂ =
        star ((∫ t : ℝ, (p : ℝ → ℂ) t * y.eval ω t ∂volume) -
          ∫ t : ℝ, (p : ℝ → ℂ) t * (x : ℝ → ℂ) t ∂volume) := by
    intro ω
    rw [← inner_conj_symm (mulOp σ (y.toLp ω - x)) e_bias, starRingEnd_apply]
    congr 1
    rw [L2.inner_def]
    have hmul_mem : MemLp (fun t ↦ σ t * ((y.toLp ω - x : Lp ℂ 2 volume) : ℝ → ℂ) t) 2 volume :=
      memLp_mul_of_memLp_top hσ (y.toLp ω - x)
    have hint_py : Integrable (fun t : ℝ ↦ (p : ℝ → ℂ) t * y.eval ω t) volume :=
      (Lp.memLp p).integrable_mul (y.memLp_eval ω)
    rw [← integral_sub hint_py hint_px]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_mulOp hmul_mem, Lp.coeFn_sub (y.toLp ω) x, y.coeFn_toLp ω,
      hp_mem.coeFn_toLp] with t ht1 ht2 ht3 ht4
    rw [RCLike.inner_apply', starRingEnd_apply, ht1, ht2, Pi.sub_apply, ht3, ht4]
    ring
  have hre_eq : ∀ ω : y.Ω,
      RCLike.re ⟪mulOp σ (y.toLp ω - x), e_bias⟫_ℂ =
        Complex.reCLM ((∫ t : ℝ, (p : ℝ → ℂ) t * y.eval ω t ∂volume) -
          ∫ t : ℝ, (p : ℝ → ℂ) t * (x : ℝ → ℂ) t ∂volume) := by
    intro ω
    rw [hinner_eq ω]
    simp [Complex.reCLM_apply]
  obtain ⟨hint_eq1, heq1⟩ := mem_admissibleRandomL2Funs_eq1 hy p
  have hint_sub : Integrable (fun ω : y.Ω ↦
      (∫ t : ℝ, (p : ℝ → ℂ) t * y.eval ω t ∂volume) -
        ∫ t : ℝ, (p : ℝ → ℂ) t * (x : ℝ → ℂ) t ∂volume) y.prob :=
    hint_eq1.sub (integrable_const _)
  have hint_re : Integrable (fun ω : y.Ω ↦ RCLike.re ⟪mulOp σ (y.toLp ω - x), e_bias⟫_ℂ) y.prob :=
    (Complex.reCLM.integrable_comp hint_sub).congr (.of_forall fun ω ↦ (hre_eq ω).symm)
  refine ⟨hint_re, ?_⟩
  simp_rw [hre_eq]
  rw [Complex.reCLM.integral_comp_comm hint_sub, integral_sub hint_eq1 (integrable_const _),
    heq1, integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul, sub_self,
    map_zero]

/-- Zero cross-term expectation for `optimalMultiplierMethod μ ν t_δ` via `\eqref{eq1}`. -/
theorem integral_re_inner_optimalMultiplierMethod_sub_eq_zero {ν : ℝ → ℝ} {μ : ℝ → ℂ}
    (hν_cont : Continuous ν) (hν_pos : ∀ᵐ t ∂volume, 0 < ν t) (hν_even : Function.Even ν)
    (hμ_cont : Continuous μ) (hμ_pos : ∀ᵐ t ∂volume, 0 < ‖μ t‖)
    (hμ_even : Function.Even (fun t ↦ ‖μ t‖))
    (hratio_anti : AntitoneOn (fun t ↦ ‖μ t‖ / Real.sqrt (ν t)) (Set.Ioi 0))
    {t_δ : ℝ} (ht_δ : 0 < t_δ) (x e_bias : Lp ℂ 2 (volume : Measure ℝ))
    {δ : ℝ} {y : RandomL2Fun} (hy : y ∈ admissibleRandomL2Funs x δ) :
    Integrable
        (fun ω : y.Ω ↦ RCLike.re ⟪optimalMultiplierMethod μ ν t_δ (y.toLp ω - x), e_bias⟫_ℂ)
        y.prob ∧
      (∫ ω : y.Ω,
        RCLike.re ⟪optimalMultiplierMethod μ ν t_δ (y.toLp ω - x), e_bias⟫_ℂ ∂y.prob) = 0 := by
  have hσ := memLp_optimalMultiplierWeight_mul hν_cont hν_pos hν_even hμ_cont hμ_pos hμ_even
    hratio_anti ht_δ
  simpa only [optimalMultiplierMethod_eq_mulOp hν_cont hν_pos hν_even hμ_cont hμ_pos hμ_even
    hratio_anti ht_δ] using integral_re_inner_mulOp_sub_eq_zero hσ x e_bias hy

/-- Tonelli variance upper bound for any bounded square-integrable multiplier `mulOp σ`. -/
theorem lintegral_norm_sq_mulOp_sub_le {σ : ℝ → ℂ} (hσ_top : MemLp σ ∞ volume)
    (hσ_sq : Integrable (fun t ↦ ‖σ t‖ ^ 2) volume)
    (x : Lp ℂ 2 (volume : Measure ℝ)) {δ : ℝ} {y : RandomL2Fun}
    (hy : y ∈ admissibleRandomL2Funs x δ) :
    (∫⁻ ω : y.Ω, ‖mulOp σ (y.toLp ω - x)‖ₑ ^ 2 ∂y.prob) ≤
      ENNReal.ofReal (δ ^ 2 * ∫ t : ℝ, ‖σ t‖ ^ 2 ∂volume) := by
  calc
    ∫⁻ ω : y.Ω, ‖mulOp σ (y.toLp ω - x)‖ₑ ^ 2 ∂y.prob
      = ∫⁻ ω : y.Ω, ∫⁻ t : ℝ, ‖σ t * (y.eval ω t - (x : ℝ → ℂ) t)‖ₑ ^ 2 ∂volume ∂y.prob :=
        lintegral_congr_ae (.of_forall (enorm_sq_mulOp_sub_eq_lintegral hσ_top x y))
    _ = ∫⁻ t : ℝ, ∫⁻ ω : y.Ω, ‖σ t * (y.eval ω t - (x : ℝ → ℂ) t)‖ₑ ^ 2 ∂y.prob ∂volume :=
        lintegral_lintegral_swap (aemeasurable_enorm_sq_mul hσ_top x y)
    _ = ∫⁻ t : ℝ, ‖σ t‖ₑ ^ 2 * ∫⁻ ω : y.Ω, ‖y.eval ω t - (x : ℝ → ℂ) t‖ₑ ^ 2 ∂y.prob ∂volume := by
        refine lintegral_congr_ae (.of_forall fun t ↦ ?_)
        have hmul_enorm : ∀ ω : y.Ω,
            ‖σ t * (y.eval ω t - (x : ℝ → ℂ) t)‖ₑ ^ 2 =
              ‖σ t‖ₑ ^ 2 * ‖y.eval ω t - (x : ℝ → ℂ) t‖ₑ ^ 2 := fun ω ↦ by
          rw [eNorm_mul, mul_pow]
        simp_rw [hmul_enorm]
        exact lintegral_const_mul' (‖σ t‖ₑ ^ 2) _ (by finiteness)
    _ ≤ ∫⁻ t : ℝ, ‖σ t‖ₑ ^ 2 * ENNReal.ofReal (δ ^ 2) ∂volume := by
        refine lintegral_mono_ae ?_
        filter_upwards [mem_admissibleRandomL2Funs_ae_var hy] with t ht
        exact mul_le_mul_right ht _
    _ = ENNReal.ofReal (δ ^ 2) * ∫⁻ t : ℝ, ‖σ t‖ₑ ^ 2 ∂volume := by
        have hcomm : (fun t : ℝ ↦ ‖σ t‖ₑ ^ 2 * ENNReal.ofReal (δ ^ 2)) =
            fun t : ℝ ↦ ENNReal.ofReal (δ ^ 2) * ‖σ t‖ₑ ^ 2 := by
          ext t; ring
        rw [hcomm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal (δ ^ 2 * ∫ t : ℝ, ‖σ t‖ ^ 2 ∂volume) := by
        have hsq_eq : ∫⁻ t : ℝ, ‖σ t‖ₑ ^ 2 ∂volume =
            ENNReal.ofReal (∫ t : ℝ, ‖σ t‖ ^ 2 ∂volume) := by
          rw [ofReal_integral_eq_lintegral_ofReal hσ_sq (.of_forall fun _ ↦ sq_nonneg _)]
          exact lintegral_congr_ae (.of_forall fun t ↦ by
            dsimp only; rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)])
        rw [hsq_eq, ← ENNReal.ofReal_mul (sq_nonneg δ)]

/-- Integrability of `ω ↦ ‖mulOp σ (y.toLp ω - x)‖ ^ 2` under `y.prob` for bounded
square-integrable `σ`. -/
theorem integrable_norm_sq_mulOp_sub {σ : ℝ → ℂ} (hσ_top : MemLp σ ∞ volume)
    (hσ_sq : Integrable (fun t ↦ ‖σ t‖ ^ 2) volume)
    (x : Lp ℂ 2 (volume : Measure ℝ)) {δ : ℝ} {y : RandomL2Fun}
    (hy : y ∈ admissibleRandomL2Funs x δ) :
    Integrable (fun ω : y.Ω ↦ ‖mulOp σ (y.toLp ω - x)‖ ^ 2) y.prob := by
  have haemeas_enorm : AEMeasurable
      (fun ω : y.Ω ↦ ∫⁻ t : ℝ, ‖σ t * (y.eval ω t - (x : ℝ → ℂ) t)‖ₑ ^ 2 ∂volume) y.prob :=
    (aemeasurable_enorm_sq_mul hσ_top x y).lintegral_prod_right
  have heq_toReal : (fun ω : y.Ω ↦ ‖mulOp σ (y.toLp ω - x)‖ ^ 2) =
      fun ω : y.Ω ↦ (∫⁻ t : ℝ, ‖σ t * (y.eval ω t - (x : ℝ → ℂ) t)‖ₑ ^ 2 ∂volume).toReal := by
    ext ω
    rw [← enorm_sq_mulOp_sub_eq_lintegral hσ_top x y ω, ← ofReal_norm,
      ← ENNReal.ofReal_pow (norm_nonneg _), ENNReal.toReal_ofReal (sq_nonneg _)]
  have haes : AEStronglyMeasurable (fun ω : y.Ω ↦ ‖mulOp σ (y.toLp ω - x)‖ ^ 2) y.prob := by
    rw [heq_toReal]
    exact haemeas_enorm.ennreal_toReal.aestronglyMeasurable
  have hlt : (∫⁻ ω : y.Ω, ENNReal.ofReal (‖mulOp σ (y.toLp ω - x)‖ ^ 2) ∂y.prob) ≠ ⊤ := by
    have heq_e : (fun ω : y.Ω ↦ ENNReal.ofReal (‖mulOp σ (y.toLp ω - x)‖ ^ 2)) =
        fun ω : y.Ω ↦ ‖mulOp σ (y.toLp ω - x)‖ₑ ^ 2 := by
      ext ω; rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rw [heq_e]
    exact ((lintegral_norm_sq_mulOp_sub_le hσ_top hσ_sq x hy).trans_lt
      ENNReal.ofReal_lt_top).ne
  exact (lintegral_ofReal_ne_top_iff_integrable haes (.of_forall fun _ ↦ sq_nonneg _)).mp hlt

/-- Tonelli variance upper bound for `optimalMultiplierMethod μ ν t_δ` under Section 2 hypotheses
and `0 < t_δ`. -/
theorem lintegral_norm_sq_optimalMultiplierMethod_sub_le {ν : ℝ → ℝ} {μ : ℝ → ℂ}
    (hν_cont : Continuous ν) (hν_pos : ∀ᵐ t ∂volume, 0 < ν t) (hν_even : Function.Even ν)
    (hμ_cont : Continuous μ) (hμ_pos : ∀ᵐ t ∂volume, 0 < ‖μ t‖)
    (hμ_even : Function.Even (fun t ↦ ‖μ t‖))
    (hratio_anti : AntitoneOn (fun t ↦ ‖μ t‖ / Real.sqrt (ν t)) (Set.Ioi 0))
    {t_δ : ℝ} (ht_δ : 0 < t_δ) (x : Lp ℂ 2 (volume : Measure ℝ))
    {δ : ℝ} {y : RandomL2Fun} (hy : y ∈ admissibleRandomL2Funs x δ) :
    (∫⁻ ω : y.Ω, ‖optimalMultiplierMethod μ ν t_δ (y.toLp ω - x)‖ₑ ^ 2 ∂y.prob) ≤
      ENNReal.ofReal (δ ^ 2 *
        ∫ t in Set.Icc (-t_δ) t_δ, ‖μ t‖ ^ 2 * (optimalMultiplierWeight μ ν t_δ t) ^ 2) := by
  have hσ_top := memLp_optimalMultiplierWeight_mul hν_cont hν_pos hν_even hμ_cont hμ_pos hμ_even
    hratio_anti ht_δ
  have hσ_sq : Integrable
      (fun t ↦ ‖((optimalMultiplierWeight μ ν t_δ t : ℝ) : ℂ) * μ t‖ ^ 2) volume := by
    rw [norm_sq_optimalMultiplierWeight_mul]
    exact integrable_cutoffWeight_sq_mul_norm_sq hν_cont hν_pos hν_even hμ_cont hμ_pos hμ_even
      hratio_anti ht_δ
  have hbound := lintegral_norm_sq_mulOp_sub_le hσ_top hσ_sq x hy
  have hint_eq : ∫ t : ℝ, ‖((optimalMultiplierWeight μ ν t_δ t : ℝ) : ℂ) * μ t‖ ^ 2 ∂volume =
      ∫ t in Set.Icc (-t_δ) t_δ, ‖μ t‖ ^ 2 * (optimalMultiplierWeight μ ν t_δ t) ^ 2 := by
    rw [norm_sq_optimalMultiplierWeight_mul]
    exact integral_cutoffWeight_sq_mul_norm_sq_eq hν_cont hν_pos hν_even hμ_cont hμ_pos hμ_even
      hratio_anti ht_δ
  simpa only [optimalMultiplierMethod_eq_mulOp hν_cont hν_pos hν_even hμ_cont hμ_pos hμ_even
    hratio_anti ht_δ, hint_eq] using hbound

/-- Integrability of `ω ↦ ‖optimalMultiplierMethod μ ν t_δ (y.toLp ω - x)‖ ^ 2` under `y.prob`
for Section 2 weights and `0 < t_δ`. -/
theorem integrable_norm_sq_optimalMultiplierMethod_sub {ν : ℝ → ℝ} {μ : ℝ → ℂ}
    (hν_cont : Continuous ν) (hν_pos : ∀ᵐ t ∂volume, 0 < ν t) (hν_even : Function.Even ν)
    (hμ_cont : Continuous μ) (hμ_pos : ∀ᵐ t ∂volume, 0 < ‖μ t‖)
    (hμ_even : Function.Even (fun t ↦ ‖μ t‖))
    (hratio_anti : AntitoneOn (fun t ↦ ‖μ t‖ / Real.sqrt (ν t)) (Set.Ioi 0))
    {t_δ : ℝ} (ht_δ : 0 < t_δ) (x : Lp ℂ 2 (volume : Measure ℝ))
    {δ : ℝ} {y : RandomL2Fun} (hy : y ∈ admissibleRandomL2Funs x δ) :
    Integrable (fun ω : y.Ω ↦ ‖optimalMultiplierMethod μ ν t_δ (y.toLp ω - x)‖ ^ 2) y.prob := by
  have hσ_top := memLp_optimalMultiplierWeight_mul hν_cont hν_pos hν_even hμ_cont hμ_pos hμ_even
    hratio_anti ht_δ
  have hσ_sq : Integrable
      (fun t ↦ ‖((optimalMultiplierWeight μ ν t_δ t : ℝ) : ℂ) * μ t‖ ^ 2) volume := by
    rw [norm_sq_optimalMultiplierWeight_mul]
    exact integrable_cutoffWeight_sq_mul_norm_sq hν_cont hν_pos hν_even hμ_cont hμ_pos hμ_even
      hratio_anti ht_δ
  simpa only [optimalMultiplierMethod_eq_mulOp hν_cont hν_pos hν_even hμ_cont hμ_pos hμ_even
    hratio_anti ht_δ] using integrable_norm_sq_mulOp_sub hσ_top hσ_sq x hy

/-- Exact bias-variance `lintegral` identity for any bounded square-integrable multiplier
`mulOp σ` and arbitrary deterministic residual `e_bias`. -/
theorem lintegral_error_mulOp_eq {σ : ℝ → ℂ} (hσ_top : MemLp σ ∞ volume)
    (hσ_sq : Integrable (fun t ↦ ‖σ t‖ ^ 2) volume)
    (x e_bias : Lp ℂ 2 (volume : Measure ℝ)) {δ : ℝ} {y : RandomL2Fun}
    (hy : y ∈ admissibleRandomL2Funs x δ) :
    (∫⁻ ω : y.Ω, ‖e_bias - mulOp σ (y.toLp ω - x)‖ₑ ^ 2 ∂y.prob) =
      ENNReal.ofReal (‖e_bias‖ ^ 2) +
        ∫⁻ ω : y.Ω, ‖mulOp σ (y.toLp ω - x)‖ₑ ^ 2 ∂y.prob := by
  have hint_var : Integrable (fun ω : y.Ω ↦ ‖mulOp σ (y.toLp ω - x)‖ ^ 2) y.prob :=
    integrable_norm_sq_mulOp_sub hσ_top hσ_sq x hy
  obtain ⟨hint_cross, hzero_cross⟩ := integral_re_inner_mulOp_sub_eq_zero hσ_top x e_bias hy
  have hinner_symm : ∀ ω : y.Ω,
      RCLike.re ⟪e_bias, mulOp σ (y.toLp ω - x)⟫_ℂ =
        RCLike.re ⟪mulOp σ (y.toLp ω - x), e_bias⟫_ℂ :=
    fun ω ↦ inner_re_symm _ _
  have hexp : ∀ ω : y.Ω,
      ‖e_bias - mulOp σ (y.toLp ω - x)‖ ^ 2 =
        ‖e_bias‖ ^ 2 - 2 * RCLike.re ⟪mulOp σ (y.toLp ω - x), e_bias⟫_ℂ +
          ‖mulOp σ (y.toLp ω - x)‖ ^ 2 := by
    intro ω
    rw [norm_sub_sq (𝕜 := ℂ), hinner_symm ω]
  have hint_tot : Integrable (fun ω : y.Ω ↦ ‖e_bias - mulOp σ (y.toLp ω - x)‖ ^ 2) y.prob := by
    have hsum : Integrable (fun ω : y.Ω ↦
        ‖e_bias‖ ^ 2 - 2 * RCLike.re ⟪mulOp σ (y.toLp ω - x), e_bias⟫_ℂ +
          ‖mulOp σ (y.toLp ω - x)‖ ^ 2) y.prob :=
      ((integrable_const _).sub (hint_cross.const_mul 2)).add hint_var
    exact hsum.congr (.of_forall fun ω ↦ (hexp ω).symm)
  have hl_tot : ∫⁻ ω : y.Ω, ‖e_bias - mulOp σ (y.toLp ω - x)‖ₑ ^ 2 ∂y.prob =
      ENNReal.ofReal (∫ ω : y.Ω, ‖e_bias - mulOp σ (y.toLp ω - x)‖ ^ 2 ∂y.prob) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_tot (.of_forall fun _ ↦ sq_nonneg _)]
    exact lintegral_congr_ae (.of_forall fun ω ↦ by
      dsimp only; rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)])
  have hl_var : ∫⁻ ω : y.Ω, ‖mulOp σ (y.toLp ω - x)‖ₑ ^ 2 ∂y.prob =
      ENNReal.ofReal (∫ ω : y.Ω, ‖mulOp σ (y.toLp ω - x)‖ ^ 2 ∂y.prob) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_var (.of_forall fun _ ↦ sq_nonneg _)]
    exact lintegral_congr_ae (.of_forall fun ω ↦ by
      dsimp only; rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)])
  have hint_eval : ∫ ω : y.Ω, ‖e_bias - mulOp σ (y.toLp ω - x)‖ ^ 2 ∂y.prob =
      ‖e_bias‖ ^ 2 + ∫ ω : y.Ω, ‖mulOp σ (y.toLp ω - x)‖ ^ 2 ∂y.prob := by
    simp_rw [hexp]
    have h1 : ∫ ω : y.Ω,
        ‖e_bias‖ ^ 2 - 2 * RCLike.re ⟪mulOp σ (y.toLp ω - x), e_bias⟫_ℂ +
          ‖mulOp σ (y.toLp ω - x)‖ ^ 2 ∂y.prob =
        (∫ ω : y.Ω,
          ‖e_bias‖ ^ 2 - 2 * RCLike.re ⟪mulOp σ (y.toLp ω - x), e_bias⟫_ℂ ∂y.prob) +
          ∫ ω : y.Ω, ‖mulOp σ (y.toLp ω - x)‖ ^ 2 ∂y.prob :=
      integral_add ((integrable_const _).sub (hint_cross.const_mul 2)) hint_var
    have h2 : ∫ ω : y.Ω,
        ‖e_bias‖ ^ 2 - 2 * RCLike.re ⟪mulOp σ (y.toLp ω - x), e_bias⟫_ℂ ∂y.prob =
        (∫ _ : y.Ω, ‖e_bias‖ ^ 2 ∂y.prob) -
          ∫ ω : y.Ω, 2 * RCLike.re ⟪mulOp σ (y.toLp ω - x), e_bias⟫_ℂ ∂y.prob :=
      integral_sub (integrable_const _) (hint_cross.const_mul 2)
    rw [h1, h2, integral_const_mul, hzero_cross, mul_zero, sub_zero, integral_const,
      Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
  rw [hl_tot, hl_var, hint_eval, ENNReal.ofReal_add (sq_nonneg _)
    (integral_nonneg fun _ ↦ sq_nonneg _)]

/-- General bounded-symbol upper bound on the expected squared $L_2$ recovery error for
`mulOp (fun t ↦ α t * μ t)`. -/
theorem lintegral_error_mul_le {ν : ℝ → ℝ} (hν_pos : ∀ᵐ t ∂volume, 0 < ν t)
    {μ α : ℝ → ℂ} {x : Lp ℂ 2 (volume : Measure ℝ)}
    (hx : x ∈ weightedL2Ellipsoid ν) (hxμ : MemLp (fun t ↦ μ t * (x : ℝ → ℂ) t) 2 volume)
    {δ : ℝ} {y : RandomL2Fun} (hy : y ∈ admissibleRandomL2Funs x δ)
    (hαμ_top : MemLp (fun t ↦ α t * μ t) ∞ volume)
    (hαμ_sq : Integrable (fun t ↦ ‖μ t‖ ^ 2 * ‖α t‖ ^ 2) volume) :
    (∫⁻ ω : y.Ω, ‖mulOp μ x - mulOp (fun t ↦ α t * μ t) (y.toLp ω)‖ₑ ^ 2 ∂y.prob) ≤
      essSup (fun t : ℝ ↦ ENNReal.ofReal (‖μ t‖ ^ 2 / ν t * ‖1 - α t‖ ^ 2)) volume +
        ENNReal.ofReal (δ ^ 2 * ∫ t : ℝ, ‖μ t‖ ^ 2 * ‖α t‖ ^ 2 ∂volume) := by
  let σ : ℝ → ℂ := fun t ↦ α t * μ t
  have hσ_sq : Integrable (fun t ↦ ‖σ t‖ ^ 2) volume := by
    refine hαμ_sq.congr (.of_forall fun t ↦ ?_)
    dsimp [σ]
    rw [norm_mul, mul_pow, mul_comm]
  have hsplit : ∀ ω : y.Ω,
      mulOp μ x - mulOp (fun t ↦ α t * μ t) (y.toLp ω) =
        (mulOp μ x - mulOp σ x) - mulOp σ (y.toLp ω - x) := by
    intro ω
    have hmul : mulOp σ (y.toLp ω - x) = mulOp σ (y.toLp ω) - mulOp σ x :=
      mulOp_sub (memLp_mul_of_memLp_top hαμ_top (y.toLp ω))
        (memLp_mul_of_memLp_top hαμ_top x)
    rw [hmul]
    change mulOp μ x - mulOp σ (y.toLp ω) =
      (mulOp μ x - mulOp σ x) - (mulOp σ (y.toLp ω) - mulOp σ x)
    abel
  simp_rw [hsplit]
  rw [lintegral_error_mulOp_eq hαμ_top hσ_sq x (mulOp μ x - mulOp σ x) hy]
  have hvar := lintegral_norm_sq_mulOp_sub_le hαμ_top hσ_sq x hy
  have hvar_eq : ∫ t : ℝ, ‖σ t‖ ^ 2 ∂volume = ∫ t : ℝ, ‖μ t‖ ^ 2 * ‖α t‖ ^ 2 ∂volume := by
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp [σ]
    rw [norm_mul, mul_pow, mul_comm]
  rw [hvar_eq] at hvar
  have hbias_mem : MemLp (fun t ↦ σ t * (x : ℝ → ℂ) t) 2 volume :=
    memLp_mul_of_memLp_top hαμ_top x
  have hbias_ae : (fun t : ℝ ↦ ‖((mulOp μ x - mulOp σ x : Lp ℂ 2 volume) : ℝ → ℂ) t‖ ^ 2) =ᵐ[volume]
      fun t : ℝ ↦ ‖(1 - α t) * μ t * (x : ℝ → ℂ) t‖ ^ 2 := by
    filter_upwards [Lp.coeFn_sub (mulOp μ x) (mulOp σ x), coeFn_mulOp hxμ,
      coeFn_mulOp hbias_mem] with t ht1 ht2 ht3
    rw [ht1, Pi.sub_apply, ht2, ht3]
    dsimp [σ]
    congr 2
    ring
  have hbias_norm : ‖mulOp μ x - mulOp σ x‖ ^ 2 =
      ∫ t : ℝ, ‖(1 - α t) * μ t * (x : ℝ → ℂ) t‖ ^ 2 ∂volume := by
    rw [lp_norm_sq_eq_integral_norm_sq]
    exact integral_congr_ae hbias_ae
  have hbias_int : Integrable (fun t : ℝ ↦ ‖(1 - α t) * μ t * (x : ℝ → ℂ) t‖ ^ 2) volume :=
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (mulOp μ x - mulOp σ x))).mp
      (Lp.memLp (mulOp μ x - mulOp σ x))).congr hbias_ae
  have hν_nonneg : ∀ᵐ t ∂volume, 0 ≤ ν t * ‖(x : ℝ → ℂ) t‖ ^ 2 := by
    filter_upwards [hν_pos] with t ht
    exact mul_nonneg ht.le (sq_nonneg _)
  have hx_int : Integrable (fun t : ℝ ↦ ν t * ‖(x : ℝ → ℂ) t‖ ^ 2) volume :=
    memWeightedL2Subspace_of_mem_weightedL2Ellipsoid hx
  have hbias_le : ENNReal.ofReal (‖mulOp μ x - mulOp σ x‖ ^ 2) ≤
      essSup (fun t : ℝ ↦ ENNReal.ofReal (‖μ t‖ ^ 2 / ν t * ‖1 - α t‖ ^ 2)) volume := by
    calc
      ENNReal.ofReal (‖mulOp μ x - mulOp σ x‖ ^ 2)
        = ENNReal.ofReal (∫ t : ℝ, ‖(1 - α t) * μ t * (x : ℝ → ℂ) t‖ ^ 2 ∂volume) := by
          rw [hbias_norm]
      _ = ∫⁻ t : ℝ, ENNReal.ofReal (‖(1 - α t) * μ t * (x : ℝ → ℂ) t‖ ^ 2) ∂volume :=
          ofReal_integral_eq_lintegral_ofReal hbias_int (.of_forall fun _ ↦ sq_nonneg _)
      _ = ∫⁻ t : ℝ, ENNReal.ofReal (‖μ t‖ ^ 2 / ν t * ‖1 - α t‖ ^ 2) *
            ENNReal.ofReal (ν t * ‖(x : ℝ → ℂ) t‖ ^ 2) ∂volume := by
          refine lintegral_congr_ae ?_
          filter_upwards [hν_pos] with t ht
          have h1 : 0 ≤ ‖μ t‖ ^ 2 / ν t * ‖1 - α t‖ ^ 2 :=
            mul_nonneg (div_nonneg (sq_nonneg _) ht.le) (sq_nonneg _)
          rw [← ENNReal.ofReal_mul h1]
          congr 1
          rw [norm_mul, norm_mul, mul_pow, mul_pow]
          field_simp [ht.ne']
      _ ≤ ∫⁻ t : ℝ,
            essSup (fun s : ℝ ↦ ENNReal.ofReal (‖μ s‖ ^ 2 / ν s * ‖1 - α s‖ ^ 2)) volume *
              ENNReal.ofReal (ν t * ‖(x : ℝ → ℂ) t‖ ^ 2) ∂volume := by
          refine lintegral_mono_ae ?_
          filter_upwards [ENNReal.ae_le_essSup
            (fun s : ℝ ↦ ENNReal.ofReal (‖μ s‖ ^ 2 / ν s * ‖1 - α s‖ ^ 2))] with t ht
          exact mul_le_mul' ht le_rfl
      _ = essSup (fun s : ℝ ↦ ENNReal.ofReal (‖μ s‖ ^ 2 / ν s * ‖1 - α s‖ ^ 2)) volume *
            ∫⁻ t : ℝ, ENNReal.ofReal (ν t * ‖(x : ℝ → ℂ) t‖ ^ 2) ∂volume :=
          lintegral_const_mul'' _ hx_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      _ = essSup (fun s : ℝ ↦ ENNReal.ofReal (‖μ s‖ ^ 2 / ν s * ‖1 - α s‖ ^ 2)) volume *
            ENNReal.ofReal (∫ t : ℝ, ν t * ‖(x : ℝ → ℂ) t‖ ^ 2 ∂volume) := by
          rw [ofReal_integral_eq_lintegral_ofReal hx_int hν_nonneg]
      _ ≤ essSup (fun s : ℝ ↦ ENNReal.ofReal (‖μ s‖ ^ 2 / ν s * ‖1 - α s‖ ^ 2)) volume * 1 := by
          gcongr
          calc
            ENNReal.ofReal (∫ t : ℝ, ν t * ‖(x : ℝ → ℂ) t‖ ^ 2 ∂volume)
              ≤ ENNReal.ofReal 1 :=
                ENNReal.ofReal_le_ofReal (weighted_integral_le_one_of_mem_weightedL2Ellipsoid hx)
            _ = 1 := ENNReal.ofReal_one
      _ = essSup (fun s : ℝ ↦ ENNReal.ofReal (‖μ s‖ ^ 2 / ν s * ‖1 - α s‖ ^ 2)) volume :=
          mul_one _
  exact add_le_add hbias_le hvar

/-- Bias-variance upper bound on the expected squared recovery error of
`optimalMultiplierMethod μ ν t_δ` for any `x ∈ weightedL2Ellipsoid ν` and
`y ∈ admissibleRandomL2Funs x δ`. -/
theorem lintegral_error_optimalMultiplierMethod_le {ν : ℝ → ℝ} {μ : ℝ → ℂ}
    (hν_cont : Continuous ν) (hν_pos : ∀ᵐ t ∂volume, 0 < ν t) (hν_even : Function.Even ν)
    (hμ_cont : Continuous μ) (hμ_pos : ∀ᵐ t ∂volume, 0 < ‖μ t‖)
    (hμ_even : Function.Even (fun t ↦ ‖μ t‖))
    (hratio_anti : AntitoneOn (fun t ↦ ‖μ t‖ / Real.sqrt (ν t)) (Set.Ioi 0))
    {t_δ : ℝ} (ht_δ : 0 < t_δ) {x : Lp ℂ 2 (volume : Measure ℝ)}
    (hx : x ∈ weightedL2Ellipsoid ν) {δ : ℝ} {y : RandomL2Fun}
    (hy : y ∈ admissibleRandomL2Funs x δ) :
    (∫⁻ ω : y.Ω, ‖mulOp μ x - optimalMultiplierMethod μ ν t_δ (y.toLp ω)‖ₑ ^ 2 ∂y.prob) ≤
      ENNReal.ofReal (‖μ t_δ‖ ^ 2 / ν t_δ +
        δ ^ 2 *
          ∫ t in Set.Icc (-t_δ) t_δ, ‖μ t‖ ^ 2 * (optimalMultiplierWeight μ ν t_δ t) ^ 2) := by
  have hpos := pos_of_ae_pos_of_antitoneOn hν_cont hν_pos hν_even hμ_cont hμ_pos hμ_even hratio_anti
  obtain ⟨hνtδ, _⟩ := hpos t_δ ht_δ.ne'
  let α : ℝ → ℂ := fun t ↦ ((optimalMultiplierWeight μ ν t_δ t : ℝ) : ℂ)
  have hα_norm : ∀ t : ℝ, ‖α t‖ = optimalMultiplierWeight μ ν t_δ t := fun t ↦ by
    dsimp [α]
    rw [Complex.norm_real, Real.norm_of_nonneg (optimalMultiplierWeight_nonneg _ _ _ _)]
  have hxμ : MemLp (fun t ↦ μ t * (x : ℝ → ℂ) t) 2 volume :=
    memLp_mul_of_memWeightedL2Subspace hν_cont hν_pos hν_even hμ_cont hμ_pos hμ_even hratio_anti
      (memWeightedL2Subspace_of_mem_weightedL2Ellipsoid hx)
  have hαμ_top : MemLp (fun t ↦ α t * μ t) ∞ volume :=
    memLp_optimalMultiplierWeight_mul hν_cont hν_pos hν_even hμ_cont hμ_pos hμ_even hratio_anti ht_δ
  have hαμ_sq : Integrable (fun t ↦ ‖μ t‖ ^ 2 * ‖α t‖ ^ 2) volume := by
    simp_rw [hα_norm]
    exact integrable_cutoffWeight_sq_mul_norm_sq hν_cont hν_pos hν_even hμ_cont hμ_pos hμ_even
      hratio_anti ht_δ
  have hmul_le := lintegral_error_mul_le hν_pos hx hxμ hy hαμ_top hαμ_sq
  have hess_le : essSup (fun t : ℝ ↦ ENNReal.ofReal (‖μ t‖ ^ 2 / ν t * ‖1 - α t‖ ^ 2)) volume ≤
      ENNReal.ofReal (‖μ t_δ‖ ^ 2 / ν t_δ) := by
    refine essSup_le_of_ae_le _ ?_
    filter_upwards [ae_ne_zero] with t ht0
    refine ENNReal.ofReal_le_ofReal ?_
    obtain ⟨hνt, hμt⟩ := hpos t ht0
    have h1_sub : ‖1 - α t‖ = 1 - optimalMultiplierWeight μ ν t_δ t := by
      dsimp [α]
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.mpr (optimalMultiplierWeight_le_one _ _ _ _))]
    rw [h1_sub]
    by_cases ht : t ∈ Set.Icc (-t_δ) t_δ
    · rw [cutoffWeight_eq_one_sub_of_mem_Icc hν_even hμ_even hratio_anti ht_δ ht0 ht hνt hμt]
      have hdiff : 1 - (1 - Real.sqrt (ν t) / ‖μ t‖ * (‖μ t_δ‖ / Real.sqrt (ν t_δ))) =
          Real.sqrt (ν t) / ‖μ t‖ * (‖μ t_δ‖ / Real.sqrt (ν t_δ)) := by ring
      rw [hdiff]
      have heq : ‖μ t‖ ^ 2 / ν t * (Real.sqrt (ν t) / ‖μ t‖ * (‖μ t_δ‖ / Real.sqrt (ν t_δ))) ^ 2 =
          ‖μ t_δ‖ ^ 2 / ν t_δ := by
        rw [mul_pow, div_pow, div_pow, Real.sq_sqrt hνt.le, Real.sq_sqrt hνtδ.le]
        field_simp [hνt.ne', hμt.ne', hνtδ.ne']
      exact heq.le
    · have habs : t_δ ≤ |t| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
        rcases ht with hlt | hgt
        · exact le_abs.mpr (Or.inr (by linarith))
        · exact le_abs.mpr (Or.inl hgt.le)
      rw [optimalMultiplierWeight_eq_zero_of_abs_ge hν_cont hν_pos hν_even hμ_cont hμ_pos hμ_even
        hratio_anti ht_δ habs, sub_zero, one_pow, mul_one]
      have hratio_le : ‖μ t‖ / Real.sqrt (ν t) ≤ ‖μ t_δ‖ / Real.sqrt (ν t_δ) := by
        simpa [ae_even_eval hμ_even t, ae_even_eval hν_even t] using
          hratio_anti ht_δ (abs_pos.mpr ht0) habs
      have hsq_le : (‖μ t‖ / Real.sqrt (ν t)) ^ 2 ≤ (‖μ t_δ‖ / Real.sqrt (ν t_δ)) ^ 2 := by
        have hnonneg : 0 ≤ ‖μ t‖ / Real.sqrt (ν t) :=
          div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
        nlinarith
      rwa [div_pow, div_pow, Real.sq_sqrt hνt.le, Real.sq_sqrt hνtδ.le] at hsq_le
  have hint_eq : ∫ t : ℝ, ‖μ t‖ ^ 2 * ‖α t‖ ^ 2 ∂volume =
      ∫ t in Set.Icc (-t_δ) t_δ, ‖μ t‖ ^ 2 * (optimalMultiplierWeight μ ν t_δ t) ^ 2 := by
    simp_rw [hα_norm]
    exact integral_cutoffWeight_sq_mul_norm_sq_eq hν_cont hν_pos hν_even hμ_cont hμ_pos hμ_even
      hratio_anti ht_δ
  have hmethod_eq : ∀ ω : y.Ω,
      optimalMultiplierMethod μ ν t_δ (y.toLp ω) = mulOp (fun t ↦ α t * μ t) (y.toLp ω) :=
    fun ω ↦ optimalMultiplierMethod_eq_mulOp hν_cont hν_pos hν_even hμ_cont hμ_pos hμ_even
      hratio_anti ht_δ (y.toLp ω)
  simp_rw [hmethod_eq]
  refine hmul_le.trans ?_
  rw [hint_eq]
  have hadd_le : essSup (fun t : ℝ ↦ ENNReal.ofReal (‖μ t‖ ^ 2 / ν t * ‖1 - α t‖ ^ 2)) volume +
      ENNReal.ofReal (δ ^ 2 *
        ∫ t in Set.Icc (-t_δ) t_δ, ‖μ t‖ ^ 2 * (optimalMultiplierWeight μ ν t_δ t) ^ 2) ≤
      ENNReal.ofReal (‖μ t_δ‖ ^ 2 / ν t_δ) +
        ENNReal.ofReal (δ ^ 2 *
          ∫ t in Set.Icc (-t_δ) t_δ, ‖μ t‖ ^ 2 * (optimalMultiplierWeight μ ν t_δ t) ^ 2) :=
    add_le_add_left hess_le _
  refine hadd_le.trans_eq ?_
  rw [← ENNReal.ofReal_add (div_nonneg (sq_nonneg _) hνtδ.le)]
  exact mul_nonneg (sq_nonneg δ) (setIntegral_nonneg measurableSet_Icc
    fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))

end BiasVarianceDecomposition

section OptimalMethodUpperBound

/-- Algebraic bias-variance cancellation identity using `cutoffObjective μ ν t_δ = (δ ^ 2)⁻¹`. -/
theorem bias_add_variance_eq_cutoffWeight_integral {ν : ℝ → ℝ} {μ : ℝ → ℂ} {δ t_δ : ℝ}
    (hν_cont : Continuous ν) (hν_pos : ∀ᵐ t ∂volume, 0 < ν t) (hν_even : Function.Even ν)
    (hμ_cont : Continuous μ) (hμ_pos : ∀ᵐ t ∂volume, 0 < ‖μ t‖)
    (hμ_even : Function.Even (fun t ↦ ‖μ t‖))
    (hratio_anti : AntitoneOn (fun t ↦ ‖μ t‖ / Real.sqrt (ν t)) (Set.Ioi 0))
    (hδ : 0 < δ) (ht_δ : 0 < t_δ) (ht_eq : cutoffObjective μ ν t_δ = (δ ^ 2)⁻¹) :
    ‖μ t_δ‖ ^ 2 / ν t_δ +
        δ ^ 2 * ∫ t in Set.Icc (-t_δ) t_δ, ‖μ t‖ ^ 2 * (optimalMultiplierWeight μ ν t_δ t) ^ 2 =
      δ ^ 2 * ∫ t in Set.Icc (-t_δ) t_δ, ‖μ t‖ ^ 2 * optimalMultiplierWeight μ ν t_δ t := by
  have hpos := pos_of_ae_pos_of_antitoneOn hν_cont hν_pos hν_even hμ_cont hμ_pos hμ_even hratio_anti
  obtain ⟨hνtδ, hμtδ⟩ := hpos t_δ ht_δ.ne'
  let R : ℝ := ‖μ t_δ‖ / Real.sqrt (ν t_δ)
  have hR_pos : 0 < R := div_pos hμtδ (Real.sqrt_pos.mpr hνtδ)
  have hR_sq : R ^ 2 = ‖μ t_δ‖ ^ 2 / ν t_δ := by
    dsimp [R]; rw [div_pow, Real.sq_sqrt hνtδ.le]
  let I_w : ℝ := ∫ t in Set.Icc (-t_δ) t_δ, ‖μ t‖ ^ 2 * optimalMultiplierWeight μ ν t_δ t
  let I_w2 : ℝ :=
    ∫ t in Set.Icc (-t_δ) t_δ, ‖μ t‖ ^ 2 * (optimalMultiplierWeight μ ν t_δ t) ^ 2
  let I_cross : ℝ := ∫ t in Set.Icc (-t_δ) t_δ, ‖μ t‖ * Real.sqrt (ν t)
  let I_nu : ℝ := ∫ t in Set.Icc (-t_δ) t_δ, ν t
  have hobj_eq : R⁻¹ * I_cross - I_nu = (δ ^ 2)⁻¹ := by
    have hsub := cutoffObjective_eq_sub_integrals hν_cont hν_pos hμ_cont t_δ
    have hR_inv : Real.sqrt (ν t_δ) / ‖μ t_δ‖ = R⁻¹ := by dsimp [R]; rw [inv_div]
    rw [hR_inv] at hsub
    exact hsub.symm.trans ht_eq
  have hcancel : R ^ 2 + δ ^ 2 * (R ^ 2 * I_nu - R * I_cross) = 0 := by
    have hdiff : (δ ^ 2)⁻¹ - (R⁻¹ * I_cross - I_nu) = 0 := sub_eq_zero.mpr hobj_eq.symm
    have hmul : R ^ 2 * δ ^ 2 * ((δ ^ 2)⁻¹ - (R⁻¹ * I_cross - I_nu)) = 0 := by
      rw [hdiff, mul_zero]
    have hexpand : R ^ 2 * δ ^ 2 * ((δ ^ 2)⁻¹ - (R⁻¹ * I_cross - I_nu)) =
        R ^ 2 + δ ^ 2 * (R ^ 2 * I_nu - R * I_cross) := by
      field_simp [hδ.ne', hR_pos.ne']
      ring
    linarith
  have hae_integrand : ∀ᵐ t ∂volume.restrict (Set.Icc (-t_δ) t_δ),
      ‖μ t‖ ^ 2 * (optimalMultiplierWeight μ ν t_δ t) ^ 2 =
        ‖μ t‖ ^ 2 * optimalMultiplierWeight μ ν t_δ t - R * (‖μ t‖ * Real.sqrt (ν t)) +
          R ^ 2 * ν t := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae ae_ne_zero] with t ht ht0
    obtain ⟨hνt, hμt⟩ := hpos t ht0
    have hw := cutoffWeight_eq_one_sub_of_mem_Icc hν_even hμ_even hratio_anti ht_δ ht0 ht hνt hμt
    rw [hw]
    have hsq_nu : Real.sqrt (ν t) ^ 2 = ν t := Real.sq_sqrt hνt.le
    dsimp [R]
    field_simp [hμt.ne']
    ring_nf
    rw [hsq_nu]
    ring
  have hint_w : IntegrableOn (fun t ↦ ‖μ t‖ ^ 2 * optimalMultiplierWeight μ ν t_δ t)
      (Set.Icc (-t_δ) t_δ) volume :=
    integrableOn_cutoffWeight_mul_norm_sq hν_cont hμ_cont t_δ
  have hint_cross : IntegrableOn (fun t ↦ R * (‖μ t‖ * Real.sqrt (ν t)))
      (Set.Icc (-t_δ) t_δ) volume :=
    (continuous_const.mul ((continuous_norm.comp hμ_cont).mul hν_cont.sqrt)).integrableOn_Icc
  have hint_nu : IntegrableOn (fun t ↦ R ^ 2 * ν t) (Set.Icc (-t_δ) t_δ) volume :=
    (continuous_const.mul hν_cont).integrableOn_Icc
  have hI_w2_eq : I_w2 = I_w - R * I_cross + R ^ 2 * I_nu := by
    dsimp [I_w2, I_w, I_cross, I_nu]
    rw [integral_congr_ae hae_integrand]
    have h1 : ∫ t in Set.Icc (-t_δ) t_δ,
        ‖μ t‖ ^ 2 * optimalMultiplierWeight μ ν t_δ t - R * (‖μ t‖ * Real.sqrt (ν t)) +
          R ^ 2 * ν t =
        (∫ t in Set.Icc (-t_δ) t_δ,
          ‖μ t‖ ^ 2 * optimalMultiplierWeight μ ν t_δ t - R * (‖μ t‖ * Real.sqrt (ν t))) +
          ∫ t in Set.Icc (-t_δ) t_δ, R ^ 2 * ν t :=
      integral_add (hint_w.sub hint_cross) hint_nu
    have h2 : ∫ t in Set.Icc (-t_δ) t_δ,
        ‖μ t‖ ^ 2 * optimalMultiplierWeight μ ν t_δ t - R * (‖μ t‖ * Real.sqrt (ν t)) =
        (∫ t in Set.Icc (-t_δ) t_δ, ‖μ t‖ ^ 2 * optimalMultiplierWeight μ ν t_δ t) -
          ∫ t in Set.Icc (-t_δ) t_δ, R * (‖μ t‖ * Real.sqrt (ν t)) :=
      integral_sub hint_w hint_cross
    rw [h1, h2, integral_const_mul, integral_const_mul]
  change ‖μ t_δ‖ ^ 2 / ν t_δ + δ ^ 2 * I_w2 = δ ^ 2 * I_w
  rw [← hR_sq, hI_w2_eq]
  linarith

/-- Squared error upper bound `\eqref{eb}` for `optimalMultiplierMethod μ ν t_δ` under Section 2
hypotheses and `cutoffObjective μ ν t_δ = (δ ^ 2)⁻¹`. -/
theorem methodErrorSq_optimalMultiplierMethod_le {ν : ℝ → ℝ} {μ : ℝ → ℂ} {δ t_δ : ℝ}
    (hν_cont : Continuous ν) (hν_pos : ∀ᵐ t ∂volume, 0 < ν t) (hν_even : Function.Even ν)
    (hμ_cont : Continuous μ) (hμ_pos : ∀ᵐ t ∂volume, 0 < ‖μ t‖)
    (hμ_even : Function.Even (fun t ↦ ‖μ t‖))
    (hratio_anti : AntitoneOn (fun t ↦ ‖μ t‖ / Real.sqrt (ν t)) (Set.Ioi 0))
    (hδ : 0 < δ) (ht_δ : 0 < t_δ) (ht_eq : cutoffObjective μ ν t_δ = (δ ^ 2)⁻¹) :
    methodErrorSq μ (weightedL2Ellipsoid ν) δ (optimalMultiplierMethod μ ν t_δ) ≤
      ENNReal.ofReal
        (δ ^ 2 * ∫ t in Set.Icc (-t_δ) t_δ, ‖μ t‖ ^ 2 * optimalMultiplierWeight μ ν t_δ t) := by
  refine methodErrorSq_le fun x hx y hy ↦ ?_
  have hbound := lintegral_error_optimalMultiplierMethod_le hν_cont hν_pos hν_even hμ_cont hμ_pos
    hμ_even hratio_anti ht_δ hx hy
  have hcancel := bias_add_variance_eq_cutoffWeight_integral hν_cont hν_pos hν_even hμ_cont hμ_pos
    hμ_even hratio_anti hδ ht_δ ht_eq
  rwa [hcancel] at hbound

/-- Error upper bound for `optimalMultiplierMethod μ ν t_δ` under Section 2 hypotheses and
`cutoffObjective μ ν t_δ = (δ ^ 2)⁻¹`. -/
theorem methodError_optimalMultiplierMethod_le {ν : ℝ → ℝ} {μ : ℝ → ℂ} {δ t_δ : ℝ}
    (hν_cont : Continuous ν) (hν_pos : ∀ᵐ t ∂volume, 0 < ν t) (hν_even : Function.Even ν)
    (hμ_cont : Continuous μ) (hμ_pos : ∀ᵐ t ∂volume, 0 < ‖μ t‖)
    (hμ_even : Function.Even (fun t ↦ ‖μ t‖))
    (hratio_anti : AntitoneOn (fun t ↦ ‖μ t‖ / Real.sqrt (ν t)) (Set.Ioi 0))
    (hδ : 0 < δ) (ht_δ : 0 < t_δ) (ht_eq : cutoffObjective μ ν t_δ = (δ ^ 2)⁻¹) :
    methodError μ (weightedL2Ellipsoid ν) δ (optimalMultiplierMethod μ ν t_δ) ≤
      δ * Real.sqrt
        (∫ t in Set.Icc (-t_δ) t_δ, ‖μ t‖ ^ 2 * optimalMultiplierWeight μ ν t_δ t) := by
  have hsq := methodErrorSq_optimalMultiplierMethod_le hν_cont hν_pos hν_even hμ_cont hμ_pos
    hμ_even hratio_anti hδ ht_δ ht_eq
  have hI_nonneg : 0 ≤ ∫ t in Set.Icc (-t_δ) t_δ, ‖μ t‖ ^ 2 * optimalMultiplierWeight μ ν t_δ t :=
    integral_cutoffWeight_mul_norm_sq_nonneg μ ν t_δ
  have htoReal : (methodErrorSq μ (weightedL2Ellipsoid ν) δ
      (optimalMultiplierMethod μ ν t_δ)).toReal ≤
      δ ^ 2 * ∫ t in Set.Icc (-t_δ) t_δ, ‖μ t‖ ^ 2 * optimalMultiplierWeight μ ν t_δ t := by
    calc
      (methodErrorSq μ (weightedL2Ellipsoid ν) δ (optimalMultiplierMethod μ ν t_δ)).toReal
        ≤ (ENNReal.ofReal (δ ^ 2 *
            ∫ t in Set.Icc (-t_δ) t_δ, ‖μ t‖ ^ 2 * optimalMultiplierWeight μ ν t_δ t)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hsq
      _ = δ ^ 2 * ∫ t in Set.Icc (-t_δ) t_δ, ‖μ t‖ ^ 2 * optimalMultiplierWeight μ ν t_δ t :=
          ENNReal.toReal_ofReal (mul_nonneg (sq_nonneg δ) hI_nonneg)
  rw [methodError_def]
  calc
    Real.sqrt (methodErrorSq μ (weightedL2Ellipsoid ν) δ (optimalMultiplierMethod μ ν t_δ)).toReal
      ≤ Real.sqrt
          (δ ^ 2 * ∫ t in Set.Icc (-t_δ) t_δ, ‖μ t‖ ^ 2 * optimalMultiplierWeight μ ν t_δ t) :=
        Real.sqrt_le_sqrt htoReal
    _ = Real.sqrt (δ ^ 2) *
          Real.sqrt (∫ t in Set.Icc (-t_δ) t_δ, ‖μ t‖ ^ 2 * optimalMultiplierWeight μ ν t_δ t) :=
        Real.sqrt_mul (sq_nonneg δ) _
    _ = δ *
          Real.sqrt (∫ t in Set.Icc (-t_δ) t_δ, ‖μ t‖ ^ 2 * optimalMultiplierWeight μ ν t_δ t) := by
        rw [Real.sqrt_sq hδ.le]

end OptimalMethodUpperBound

end Papers.arxiv_2405_11363
