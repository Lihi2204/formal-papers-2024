module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Devika Khurana, Sascha Desmettre, Evelyn Buckwar, "Exact simulation of the first-passage time of
SDEs to time-dependent thresholds", arXiv:2412.13060 (v1), https://arxiv.org/abs/2412.13060.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Probability.BrownianMotion.MovingBoundary.Fortet
public import PaperLib.Probability.FunctionalLimit.Donsker
public import PaperLib.Probability.MonteCarlo.RejectionSampling
public import Papers.arxiv_2412_13060.Section2LampertiGirsanov
public import Papers.arxiv_2412_13060.Section2RejectionSampling
public import Papers.arxiv_2412_13060.Section3LinearAndEx1

import Papers.arxiv_2412_13060.Section3NovikovAndEx2
import TauCeti.Probability.Distributions.InverseGaussian.Transforms
import TauCeti.Probability.Distributions.Levy.Transforms

/-!
# Section 4: Expected Iterations, Shifting, and Space-Splitting Linear Complexity

This module formalizes Section 4 of Khurana, Desmettre, and Buckwar (`arXiv:2412.13060v1`):
geometric trial-count expectations and exponential acceptance lower bounds, infimum-shifting of
$\gamma_1 + \gamma_2$, two-stage space-splitting Girsanov factorizations, and linear complexity
bounds in all three boundary regimes ($a < 0$, $a > 0$, and $a = 0$).

## Main declarations

* `Papers.«arxiv-2412.13060».expected_iterations_and_lower_bound_of_movingBoundary`,
  `exists_wiener_theorem_2_2_and_complexity_witness`, `sInf_add_le_sInf_add_comp_Ici`,
  `shifted_sum_nonneg_and_le`, `sInf_add_strict_lt_counterexample`: geometric expected trial count,
  Wiener-space joint witness, and infimum shifting.
* `Papers.«arxiv-2412.13060».spaceSplitting_girsanovWeight_factorization`,
  `spaceSplitting_stage2_girsanov_fpt_expectation`, `exists_wiener_spaceSplitting_expectation_ne`,
  `inv_integral_exp_neg_mul_linearIG_neg`, `spaceSplitting_sum_le_of_neg`,
  `spaceSplitting_linear_bound_of_neg`, `inv_integral_exp_neg_mul_linearIG_pos`,
  `spaceSplitting_sum_le_of_pos`, `spaceSplitting_linear_bound_of_pos`,
  `integral_exp_neg_mul_levyMeasure_sq`, `inv_integral_exp_neg_mul_levyMeasure_sq`,
  `spaceSplitting_sum_le_const`, `spaceSplitting_linear_bound_const`: two-stage factorization and
  linear complexity bounds.

## Source correspondence

* `arXiv:2412.13060v1`, Section 4 (lines 578–658).

## Formalization notes

1. Section 4.1 (`main.tex` line 593): `inf f + inf g ≤ inf (f + g)` can be strict (`sin^2, cos^2`).
2. Section 4.2.1 (`main.tex` line 625): `E_Q[Ψ(τ_{β₁})] ≠ E_P[Ψ(τ_{β₁})]` in general under nonzero
   drift (`exists_wiener_spaceSplitting_expectation_ne`); Stage 2 holds conditionally given `t₁`
   (`spaceSplitting_stage2_girsanov_fpt_expectation`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2412_13060

/-! ### 1. Expected Iterations, Shifting, and Space-Splitting Complexity -/

section TimeComplexityAndShifting

private lemma exp_neg_mul_le_exp_neg_intervalIntegral {g : ℝ → ℝ} {T κ : ℝ} (hT : 0 ≤ T)
    (hg : IntervalIntegrable g volume 0 T) (hle : ∀ s ∈ Icc 0 T, g s ≤ κ) :
    Real.exp (-κ * T) ≤ Real.exp (-(∫ s in (0 : ℝ)..T, g s)) := by
  rw [Real.exp_le_exp]
  have hint := intervalIntegral.integral_mono_on hT hg intervalIntegrable_const hle
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint; linarith

/-- **Expected geometric trial count and exponential acceptance lower bound** for moving-boundary
rejection sampling on filtered Brownian motion: under `0 ≤ gamma1 α β t + gamma2 α x ≤ κ` (`t ≥ 0`)
and almost-sure finiteness under both `Q` and the Girsanov measure `P`, the indicator path weight
`W_ind` is `Q`-integrable, the conditional weight `η = Q[W_ind | σ(τR)]` has expectation
`exp (A x₀ - A (β 0)) ∈ (0, 1]`, the expected geometric trial count equals
`(∫ η ∂Q)⁻¹ = exp (-A x₀ + A (β 0))`, and `∫ exp (-κ * τR) ∂Q ≤ ∫ η ∂Q` with inverse bound
`(∫ η ∂Q)⁻¹ ≤ (∫ exp (-κ * τR) ∂Q)⁻¹`. -/
theorem expected_iterations_and_lower_bound_of_movingBoundary {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {Q : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W Q) (hWp : IsStronglyPredictable ℱ W)
    (hcont : ∀ ω, Continuous (fun t ↦ W t ω)) (h0 : ∀ ω, W 0 ω = 0)
    {α β : ℝ → ℝ} (hα : ContDiff ℝ 1 α) (hβ : ContDiff ℝ 1 β) {x₀ : ℝ} (hx₀ : x₀ ≤ β 0)
    {κ : ℝ} (hκ : 0 ≤ κ)
    (hbounds : ∀ t, 0 ≤ t → ∀ x : ℝ,
      0 ≤ gamma1 α β t + gamma2 α x ∧ gamma1 α β t + gamma2 α x ≤ κ)
    (hQ_fin : Q {ω | movingBoundaryPassageTime x₀ β W ω < ⊤} = 1)
    (hP_fin : (Q.withDensity (fun ω ↦ ENNReal.ofReal
      (hW.stochasticExp (fun s ω' ↦ α (x₀ + W s ω'))
        ((movingBoundaryPassageTime x₀ β W ω).untopD 0) ω))).real
      {ω | movingBoundaryPassageTime x₀ β W ω < ⊤} = 1) :
    let X : ℝ≥0 → Ω → ℝ := fun t ω ↦ x₀ + W t ω
    let τ : Ω → WithTop ℝ≥0 := movingBoundaryPassageTime x₀ β W
    let τR : Ω → ℝ := fun ω ↦ (((τ ω).untopD 0 : ℝ≥0) : ℝ)
    let W_ind : Ω → ℝ := {ω | τ ω < ⊤}.indicator
      (fun ω ↦ pathExpWeight (gamma1 α β) (gamma2 α) X ((τ ω).untopD 0) ω)
    let η : Ω → ℝ := Q[W_ind | MeasurableSpace.comap τR inferInstance]
    Integrable W_ind Q ∧
      ∫ ω, η ω ∂Q = Real.exp (driftPotential α 0 x₀ - driftPotential α 0 (β 0)) ∧
      (∃ hp : ∫ ω, η ω ∂Q ∈ Set.Ioc (0 : ℝ) 1,
        ∫ k : ℕ, ((k : ℝ) + 1) ∂(geometricMeasure ⟨∫ ω, η ω ∂Q, Set.Ioc_subset_Icc_self hp⟩) =
          (∫ ω, η ω ∂Q)⁻¹) ∧
      (∫ ω, η ω ∂Q)⁻¹ = Real.exp (-driftPotential α 0 x₀ + driftPotential α 0 (β 0)) ∧
      ∫ ω, Real.exp (-κ * τR ω) ∂Q ≤ ∫ ω, η ω ∂Q ∧
      (∫ ω, η ω ∂Q)⁻¹ ≤ (∫ ω, Real.exp (-κ * τR ω) ∂Q)⁻¹ := by
  intro X τ τR W_ind η
  have : IsProbabilityMeasure Q := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hW_meas (t : ℝ≥0) : Measurable (W t) := (hW.adapted t).mono (ℱ.le t) le_rfl
  have hτ_meas : Measurable τ := measurable_movingBoundaryPassageTime hW_meas hcont hβ.continuous
  have hE : MeasurableSet {ω | τ ω < ⊤} := hτ_meas measurableSet_Iio
  have hτR_meas : Measurable τR := NNReal.continuous_coe.measurable.comp (hτ_meas.untopD 0)
  have hW_ind_meas : Measurable W_ind :=
    (measurable_pathExpWeight hα hβ (fun t ↦ (hW_meas t).const_add x₀)
      (fun ω ↦ continuous_const.add (hcont ω)) (hτ_meas.untopD 0)).indicator hE
  have hW_ind_unit (ω : Ω) : 0 ≤ W_ind ω ∧ W_ind ω ≤ 1 := by
    by_cases hω : ω ∈ {ω | τ ω < ⊤}
    · rw [show W_ind ω = pathExpWeight (gamma1 α β) (gamma2 α) X ((τ ω).untopD 0) ω from
        indicator_of_mem hω _]
      exact ⟨(pathExpWeight_pos _ _ _ _ _).le,
        pathExpWeight_le_one_of_nonneg fun s hs ↦ (hbounds s hs.1 _).1⟩
    · simp [W_ind, hω]
  have hW_int : Integrable W_ind Q :=
    Integrable.of_bound hW_ind_meas.aestronglyMeasurable 1 (.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hW_ind_unit ω).1]; exact (hW_ind_unit ω).2)
  have hη_eq : ∫ ω, η ω ∂Q = Real.exp (driftPotential α 0 x₀ - driftPotential α 0 (β 0)) := by
    rw [integral_condExp hτR_meas.comap_le, integral_indicator hE]
    exact normalizing_constant_pathExpWeight_eq hW hWp hcont h0 hα hβ hx₀ hP_fin
  have hη_le_one : ∫ ω, η ω ∂Q ≤ 1 := by
    rw [integral_condExp hτR_meas.comap_le]
    exact (integral_mono hW_int (integrable_const 1) fun ω ↦ (hW_ind_unit ω).2).trans (by simp)
  have hp_mem : ∫ ω, η ω ∂Q ∈ Set.Ioc (0 : ℝ) 1 := ⟨hη_eq ▸ Real.exp_pos _, hη_le_one⟩
  have hp_ne : (⟨∫ ω, η ω ∂Q, Set.Ioc_subset_Icc_self hp_mem⟩ : unitInterval) ≠ 0 :=
    fun h0 ↦ hp_mem.1.ne' (congrArg Subtype.val h0)
  have hgeom : ∫ k : ℕ, ((k : ℝ) + 1)
      ∂(geometricMeasure ⟨∫ ω, η ω ∂Q, Set.Ioc_subset_Icc_self hp_mem⟩) = (∫ ω, η ω ∂Q)⁻¹ := by
    simpa only [one_div] using integral_add_one_geometricMeasure hp_ne
  have hη_inv : (∫ ω, η ω ∂Q)⁻¹ = Real.exp (-driftPotential α 0 x₀ + driftPotential α 0 (β 0)) := by
    rw [hη_eq, ← Real.exp_neg]; congr 1; ring
  have hm_exp : Measurable (fun ω ↦ Real.exp (-κ * τR ω)) := by fun_prop
  have hexp_int : Integrable (fun ω ↦ Real.exp (-κ * τR ω)) Q :=
    Integrable.of_bound hm_exp.aestronglyMeasurable 1 (.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hκ) (NNReal.coe_nonneg _)))
  have hae_fin : ∀ᵐ ω ∂Q, τ ω < ⊤ := ae_iff.mpr ((prob_compl_eq_zero_iff hE).mpr hQ_fin)
  have hlow : ∫ ω, Real.exp (-κ * τR ω) ∂Q ≤ ∫ ω, η ω ∂Q := by
    rw [integral_condExp hτR_meas.comap_le]
    refine integral_mono_ae hexp_int hW_int (hae_fin.mono fun ω (hω : ω ∈ {ω | τ ω < ⊤}) ↦ ?_)
    rw [show W_ind ω = pathExpWeight (gamma1 α β) (gamma2 α) X ((τ ω).untopD 0) ω from
      indicator_of_mem hω _, pathExpWeight_apply]
    have hxt : Continuous (fun s : ℝ ↦ X s.toNNReal ω) :=
      (continuous_const.add (hcont ω)).comp continuous_real_toNNReal
    have hg_cont : Continuous (fun s : ℝ ↦ gamma1 α β s + gamma2 α (X s.toNNReal ω)) :=
      (((hα.continuous.comp hβ.continuous).mul (hβ.continuous_deriv le_rfl)).neg).add
        ((((hα.continuous_deriv le_rfl).comp hxt).add ((hα.continuous.comp hxt).pow 2)).div_const 2)
    exact exp_neg_mul_le_exp_neg_intervalIntegral (NNReal.coe_nonneg _)
      (hg_cont.intervalIntegrable 0 _) fun s hs ↦ (hbounds s hs.1 _).2
  have hexp_pos : 0 < ∫ ω, Real.exp (-κ * τR ω) ∂Q := by
    by_contra hle
    have h0_eq := le_antisymm (not_lt.mp hle) (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
    obtain ⟨ω, hω⟩ := ((integral_eq_zero_iff_of_nonneg (fun _ ↦ (Real.exp_pos _).le)
      hexp_int).mp h0_eq).exists
    exact (Real.exp_pos (-κ * τR ω)).ne' hω
  exact ⟨hW_int, hη_eq, ⟨hp_mem, hgeom⟩, hη_inv, hlow, inv_anti₀ hexp_pos hlow⟩

private lemma wiener_unit_drift_linear_setup :
    let hm : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
      fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
    let ℱ : Filtration ℝ≥0 inferInstance := Filtration.natural gluedWienerProcess hm
    let τ := movingBoundaryPassageTime 0 (fun t ↦ -t + 1) gluedWienerProcess
    ∃ hW : IsFilteredPreBrownianReal ℱ gluedWienerProcess stdWienerInfinitePi,
      IsStronglyPredictable ℱ gluedWienerProcess ∧
      ContDiff ℝ 1 (fun _ : ℝ ↦ (1 : ℝ)) ∧ ContDiff ℝ 1 (fun t : ℝ ↦ -t + 1) ∧
      (∀ t x : ℝ, gamma1 (fun _ ↦ 1) (fun t ↦ -t + 1) t + gamma2 (fun _ ↦ 1) x = 3 / 2) ∧
      (∀ u : ℝ≥0, ∀ ω : ℕ → C(unitInterval, ℝ),
        pathExpWeight (gamma1 (fun _ ↦ 1) (fun t ↦ -t + 1)) (gamma2 (fun _ ↦ 1))
          (fun t ω' ↦ 0 + gluedWienerProcess t ω') u ω = Real.exp (-(3 / 2 : ℝ) * (u : ℝ))) ∧
      driftPotential (fun _ ↦ 1) 0 0 = 0 ∧
      driftPotential (fun _ ↦ 1) 0 ((fun t : ℝ ↦ -t + 1) 0) = 1 ∧
      stdWienerInfinitePi {ω | τ ω < ⊤} = 1 ∧
      IsProbabilityMeasure (stdWienerInfinitePi.withDensity (fun ω ↦ ENNReal.ofReal
        (hW.stochasticExp (fun s ω' ↦ (fun _ : ℝ ↦ (1 : ℝ)) (0 + gluedWienerProcess s ω'))
          ((τ ω).untopD 0) ω))) ∧
      (stdWienerInfinitePi.withDensity (fun ω ↦ ENNReal.ofReal
        (hW.stochasticExp (fun s ω' ↦ (fun _ : ℝ ↦ (1 : ℝ)) (0 + gluedWienerProcess s ω'))
          ((τ ω).untopD 0) ω))).real {ω | τ ω < ⊤} = 1 := by
  intro hm ℱ τ
  let Ω := ℕ → C(unitInterval, ℝ); let Q : Measure Ω := stdWienerInfinitePi
  let W : ℝ≥0 → Ω → ℝ := gluedWienerProcess
  let α : ℝ → ℝ := fun _ ↦ 1; let β : ℝ → ℝ := fun t ↦ -t + 1
  have hW : IsFilteredPreBrownianReal ℱ W Q :=
    isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hm
  have hWp : IsStronglyPredictable ℱ W :=
    (Filtration.stronglyAdapted_natural hm).isStronglyPredictable_of_continuous
      continuous_gluedWienerProcess
  have hα : ContDiff ℝ 1 α := contDiff_const
  have hβ : ContDiff ℝ 1 β := contDiff_id.neg.add contDiff_const
  have hβ_eq : (fun t : ℝ ↦ -t + 1) = fun t ↦ (-1 : ℝ) * t + 1 := by ext t; ring
  have hg_sum (t x : ℝ) : gamma1 α β t + gamma2 α x = 3 / 2 := by
    have hdβ : deriv β t = -1 := ((hasDerivAt_id t).neg.add_const 1).deriv
    rw [gamma1_apply, gamma2_apply, deriv_const x (1 : ℝ), hdβ]; dsimp [α]; norm_num
  have hpw (u : ℝ≥0) (ω : Ω) : pathExpWeight (gamma1 α β) (gamma2 α) (fun t ω' ↦ 0 + W t ω') u ω =
      Real.exp (-(3 / 2 : ℝ) * (u : ℝ)) := by
    rw [pathExpWeight_apply]; simp_rw [hg_sum]
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; congr 1; ring
  have hA0 : driftPotential α 0 0 = 0 := driftPotential_self α 0
  have hA1 : driftPotential α 0 (β 0) = 1 := by rw [driftPotential_apply]; dsimp [α, β]; simp
  have hQ_fin : Q {ω | τ ω < ⊤} = 1 := by
    dsimp [τ]; rw [hβ_eq]
    exact prob_movingBoundaryPassageTime_linear_lt_top_of_neg hW continuous_gluedWienerProcess
      gluedWienerProcess_zero (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)
  have hτ_meas : Measurable τ := measurable_movingBoundaryPassageTime measurable_gluedWienerProcess
    continuous_gluedWienerProcess hβ.continuous
  have hae_fin : ∀ᵐ ω ∂Q, τ ω < ⊤ :=
    ae_iff.mpr ((prob_compl_eq_zero_iff (hτ_meas measurableSet_Iio)).mpr hQ_fin)
  let τR : Ω → ℝ := fun ω ↦ (((τ ω).untopD 0 : ℝ≥0) : ℝ)
  have hlap_32 : ∫ ω, Real.exp (-(3 / 2 : ℝ) * τR ω) ∂Q = Real.exp (-1) := by
    have h := integral_exp_neg_mul_movingBoundaryPassageTime_linear_of_neg hW
      continuous_gluedWienerProcess gluedWienerProcess_zero (by norm_num : (-1 : ℝ) < 0)
      (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) ≤ 3 / 2)
    simp only [← hβ_eq] at h; rw [h]; congr 1
    rw [show (1 : ℝ) + 2 * (3 / 2) / (-1) ^ 2 = (2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  let Zτ : Ω → ℝ := fun ω ↦ hW.stochasticExp (fun s ω' ↦ α (0 + W s ω')) ((τ ω).untopD 0) ω
  have hZ_ae : Zτ =ᵐ[Q] fun ω ↦ Real.exp 1 * Real.exp (-(3 / 2 : ℝ) * τR ω) := by
    filter_upwards [stochasticExp_eq_pathExpWeight_at_passage hW hWp continuous_gluedWienerProcess
      gluedWienerProcess_zero hα hβ (by norm_num [β] : (0 : ℝ) ≤ β 0), hae_fin] with ω hω hfin
    dsimp only [Zτ, τ]; rw [hω hfin, hA0, hA1, hpw]; congr 2; ring
  have hτR_meas : Measurable τR := NNReal.continuous_coe.measurable.comp (hτ_meas.untopD 0)
  have hm_exp : Measurable (fun ω ↦ Real.exp (-(3 / 2 : ℝ) * τR ω)) := by fun_prop
  have hZ_int : Integrable Zτ Q :=
    ((Integrable.of_bound hm_exp.aestronglyMeasurable 1 (.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num)
        (NNReal.coe_nonneg _)))).const_mul _).congr hZ_ae.symm
  have hZ_one : ∫ ω, Zτ ω ∂Q = 1 := by
    rw [integral_congr_ae hZ_ae, integral_const_mul, hlap_32, ← Real.exp_add]; norm_num
  obtain ⟨hP_prob, -, hP_eq⟩ := girsanov_unbounded_stopping_time hZ_int
    (.of_forall fun ω ↦ hW.stochasticExp_nonneg _ _ _) hZ_one hτ_meas
  have hP_fin : (Q.withDensity (fun ω ↦ ENNReal.ofReal (Zτ ω))).real {ω | τ ω < ⊤} = 1 := by
    have h1 := hP_eq (fun _ ↦ (1 : ℝ))
    simp only [setIntegral_const, smul_eq_mul, mul_one, one_mul] at h1
    rw [h1, Measure.restrict_eq_self_of_ae_mem hae_fin, hZ_one]
  exact ⟨hW, hWp, hα, hβ, hg_sum, hpw, hA0, hA1, hQ_fin, hP_prob, hP_fin⟩

/-- **Joint canonical Wiener-space witness for Girsanov moving-boundary expectations and expected
rejection-sampling iterations**: on `(ℕ → C(unitInterval, ℝ), stdWienerInfinitePi)` with
`gluedWienerProcess`, `α ≡ 1`, `β(t) = -t + 1`, and `x₀ = 0`, all hypotheses of
`theorem_2_2_girsanov_fpt_condExp`, `normalizing_constant_pathExpWeight_eq`, and
`expected_iterations_and_lower_bound_of_movingBoundary` hold simultaneously with `κ = 3 / 2`,
`∫ η ∂Q = exp (-1)`, and expected geometric trial count `exp 1`. -/
theorem exists_wiener_theorem_2_2_and_complexity_witness :
    let Ω := ℕ → C(unitInterval, ℝ); let Q : Measure Ω := stdWienerInfinitePi
    let W : ℝ≥0 → Ω → ℝ := gluedWienerProcess
    let hm : ∀ t, StronglyMeasurable (W t) :=
      fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
    let ℱ : Filtration ℝ≥0 inferInstance := Filtration.natural W hm
    let α : ℝ → ℝ := fun _ ↦ 1; let β : ℝ → ℝ := fun t ↦ -t + 1
    let X : ℝ≥0 → Ω → ℝ := fun t ω ↦ 0 + W t ω; let τ := movingBoundaryPassageTime 0 β W
    let τR : Ω → ℝ := fun ω ↦ (((τ ω).untopD 0 : ℝ≥0) : ℝ)
    let W_ind : Ω → ℝ := {ω | τ ω < ⊤}.indicator
      (fun ω ↦ pathExpWeight (gamma1 α β) (gamma2 α) X ((τ ω).untopD 0) ω)
    let η : Ω → ℝ := Q[W_ind | MeasurableSpace.comap τR inferInstance]
    ∃ hW : IsFilteredPreBrownianReal ℱ W Q,
      let P := Q.withDensity (fun ω ↦ ENNReal.ofReal
        (hW.stochasticExp (fun s ω' ↦ α (X s ω')) ((τ ω).untopD 0) ω))
      IsProbabilityMeasure P ∧ Q {ω | τ ω < ⊤} = 1 ∧ P.real {ω | τ ω < ⊤} = 1 ∧
        Integrable W_ind Q ∧
        (∀ {Ψ : ℝ → ℝ} {C : ℝ}, Measurable Ψ → (∀ r, |Ψ r| ≤ C) →
          ∫ ω in {ω | τ ω < ⊤}, Ψ (τR ω) ∂P = Real.exp 1 * ∫ ω, Ψ (τR ω) * η ω ∂Q) ∧
        ∫ ω in {ω | τ ω < ⊤}, pathExpWeight (gamma1 α β) (gamma2 α) X ((τ ω).untopD 0) ω ∂Q =
          Real.exp (-1) ∧ ∫ ω, η ω ∂Q = Real.exp (-1) ∧
        (∃ hp : ∫ ω, η ω ∂Q ∈ Set.Ioc (0 : ℝ) 1, ∫ k : ℕ, ((k : ℝ) + 1)
          ∂(geometricMeasure ⟨∫ ω, η ω ∂Q, Set.Ioc_subset_Icc_self hp⟩) = Real.exp 1) := by
  intro Ω Q W hm ℱ α β X τ τR W_ind η
  obtain ⟨hW, hWp, hα, hβ, hg_sum, -, hA0, hA1, hQ_fin, hP_prob, hP_fin⟩ :=
    wiener_unit_drift_linear_setup
  have hx₀ : (0 : ℝ) ≤ β 0 := by norm_num [β]
  have hbounds (t : ℝ) (_ : 0 ≤ t) (x : ℝ) :
      0 ≤ gamma1 α β t + gamma2 α x ∧ gamma1 α β t + gamma2 α x ≤ 3 / 2 := by
    rw [hg_sum t x]; constructor <;> norm_num
  obtain ⟨hW_int, hη_eq, ⟨hp_mem, hgeom⟩, hη_inv, -, -⟩ :=
    expected_iterations_and_lower_bound_of_movingBoundary hW hWp continuous_gluedWienerProcess
      gluedWienerProcess_zero hα hβ hx₀ (by norm_num : (0 : ℝ) ≤ 3 / 2) hbounds hQ_fin hP_fin
  have hnorm := normalizing_constant_pathExpWeight_eq hW hWp continuous_gluedWienerProcess
    gluedWienerProcess_zero hα hβ hx₀ hP_fin
  rw [hA0, hA1, zero_sub] at hη_eq hnorm; rw [hA0, hA1, neg_zero, zero_add] at hη_inv
  refine ⟨hW, hP_prob, hQ_fin, hP_fin, hW_int, fun {Ψ C} hΨ_m hΨ_b ↦ ?_, hnorm, hη_eq,
    ⟨hp_mem, hgeom.trans hη_inv⟩⟩
  have hcond := theorem_2_2_girsanov_fpt_condExp hW hWp continuous_gluedWienerProcess
    gluedWienerProcess_zero hα hβ hx₀ hW_int hΨ_m hΨ_b
  change ∫ ω in {ω | τ ω < ⊤}, Ψ (τR ω) ∂_ =
    Real.exp (-driftPotential α 0 0 + driftPotential α 0 (β 0)) * ∫ ω, Ψ (τR ω) * η ω ∂Q at hcond
  rwa [hA0, hA1, neg_zero, zero_add] at hcond

/-- **Superadditivity of infima and upper bound for `γ₁(t) + γ₂(X_t)`**:
`inf_{t ≥ 0} γ₁(t) + inf_{x ∈ ℝ} γ₂(x) ≤ inf_{t ≥ 0} (γ₁(t) + γ₂(X_t)) ≤ κ₁ + κ₂`. -/
theorem sInf_add_le_sInf_add_comp_Ici {γ₁ γ₂ X : ℝ → ℝ} {κ₁ κ₂ : ℝ}
    (hb₁ : BddBelow (γ₁ '' Ici 0)) (hb₂ : BddBelow (Set.range γ₂))
    (hu₁ : ∀ t ∈ Ici 0, γ₁ t ≤ κ₁) (hu₂ : ∀ x, γ₂ x ≤ κ₂) :
    sInf (γ₁ '' Ici 0) + sInf (Set.range γ₂) ≤
        sInf ((fun t ↦ γ₁ t + γ₂ (X t)) '' Ici 0) ∧
      sInf ((fun t ↦ γ₁ t + γ₂ (X t)) '' Ici 0) ≤ κ₁ + κ₂ := by
  have hlow : ∀ y ∈ (fun t ↦ γ₁ t + γ₂ (X t)) '' Ici 0,
      sInf (γ₁ '' Ici 0) + sInf (Set.range γ₂) ≤ y := by
    rintro _ ⟨t, ht, rfl⟩; exact add_le_add (csInf_le hb₁ ⟨t, ht, rfl⟩) (csInf_le hb₂ ⟨X t, rfl⟩)
  exact ⟨le_csInf ((nonempty_Ici (a := (0 : ℝ))).image _) hlow,
    (csInf_le ⟨_, hlow⟩ ⟨0, self_mem_Ici, rfl⟩).trans
      (add_le_add (hu₁ 0 self_mem_Ici) (hu₂ (X 0)))⟩

/-- **Infimum-shifting preserves nonnegativity and lowers the upper bound**:
shifting `γ₁` by `γ₀₁ = inf_{t ≥ 0} γ₁` via `shiftedGamma1` and `γ₂` by `γ₀₂ = inf_{x ∈ ℝ} γ₂` via
`shiftedGamma2` yields `(γ₁(t) + γ₂(X_t)) - γ₀₁ - γ₀₂ ∈ [0, κ₁ + κ₂ - γ₀₁ - γ₀₂]` for `t ≥ 0`. -/
theorem shifted_sum_nonneg_and_le {γ₁ γ₂ X : ℝ → ℝ} {κ₁ κ₂ : ℝ}
    (hb₁ : BddBelow (γ₁ '' Ici 0)) (hb₂ : BddBelow (Set.range γ₂))
    (hu₁ : ∀ t ∈ Ici 0, γ₁ t ≤ κ₁) (hu₂ : ∀ x, γ₂ x ≤ κ₂)
    {t : ℝ} (ht : t ∈ Ici 0) :
    let γ₀₁ := sInf (γ₁ '' Ici 0); let γ₀₂ := sInf (Set.range γ₂)
    shiftedGamma1 γ₁ γ₀₁ t + shiftedGamma2 γ₂ γ₀₂ (X t) = (γ₁ t + γ₂ (X t)) - γ₀₁ - γ₀₂ ∧
      0 ≤ shiftedGamma1 γ₁ γ₀₁ t + shiftedGamma2 γ₂ γ₀₂ (X t) ∧
      shiftedGamma1 γ₁ γ₀₁ t + shiftedGamma2 γ₂ γ₀₂ (X t) ≤ κ₁ + κ₂ - γ₀₁ - γ₀₂ := by
  intro γ₀₁ γ₀₂
  refine ⟨by simp only [shiftedGamma1_apply, shiftedGamma2_apply]; ring,
    shiftedGamma_add_nonneg (csInf_le hb₁ ⟨t, ht, rfl⟩) (csInf_le hb₂ ⟨X t, rfl⟩), ?_⟩
  simp only [shiftedGamma1_apply, shiftedGamma2_apply]; linarith [hu₁ t ht, hu₂ (X t)]

/-- **Counterexample to exact additivity of infima**:
`sin ^ 2` and `cos ^ 2` are nonnegative on `[0, ∞)` with `inf = 0` each, while their sum is
identically `1`, so `inf (sin ^ 2) + inf (cos ^ 2) = 0 < 1 = inf (sin ^ 2 + cos ^ 2)`. -/
theorem sInf_add_strict_lt_counterexample :
    (∀ t ∈ Ici (0 : ℝ), 0 ≤ (Real.sin t) ^ 2 ∧ 0 ≤ (Real.cos t) ^ 2) ∧
      sInf ((fun t : ℝ ↦ (Real.sin t) ^ 2) '' Ici 0) = 0 ∧
      sInf ((fun t : ℝ ↦ (Real.cos t) ^ 2) '' Ici 0) = 0 ∧
      sInf ((fun t : ℝ ↦ (Real.sin t) ^ 2 + (Real.cos t) ^ 2) '' Ici 0) = 1 ∧
      sInf ((fun t : ℝ ↦ (Real.sin t) ^ 2) '' Ici 0) +
        sInf ((fun t : ℝ ↦ (Real.cos t) ^ 2) '' Ici 0) <
        sInf ((fun t : ℝ ↦ (Real.sin t) ^ 2 + (Real.cos t) ^ 2) '' Ici 0) := by
  have hsin0 : sInf ((fun t : ℝ ↦ (Real.sin t) ^ 2) '' Ici 0) = 0 :=
    le_antisymm (csInf_le ⟨0, by rintro _ ⟨t, -, rfl⟩; exact sq_nonneg _⟩
        ⟨0, self_mem_Ici, by simp⟩)
      (le_csInf ((nonempty_Ici (a := (0 : ℝ))).image _)
        (by rintro _ ⟨t, -, rfl⟩; exact sq_nonneg _))
  have hcos0 : sInf ((fun t : ℝ ↦ (Real.cos t) ^ 2) '' Ici 0) = 0 :=
    le_antisymm (csInf_le ⟨0, by rintro _ ⟨t, -, rfl⟩; exact sq_nonneg _⟩
        ⟨Real.pi / 2, Real.pi_div_two_pos.le, by simp⟩)
      (le_csInf ((nonempty_Ici (a := (0 : ℝ))).image _)
        (by rintro _ ⟨t, -, rfl⟩; exact sq_nonneg _))
  have hsum1 : sInf ((fun t : ℝ ↦ (Real.sin t) ^ 2 + (Real.cos t) ^ 2) '' Ici 0) = 1 := by
    have heq : (fun t : ℝ ↦ (Real.sin t) ^ 2 + (Real.cos t) ^ 2) '' Ici 0 = {1} := by
      ext y; simp only [mem_image, mem_Ici, Real.sin_sq_add_cos_sq, mem_singleton_iff]
      exact ⟨by rintro ⟨_, _, rfl⟩; rfl, fun hy ↦ ⟨0, le_rfl, hy.symm⟩⟩
    rw [heq, csInf_singleton]
  refine ⟨fun _ _ ↦ ⟨sq_nonneg _, sq_nonneg _⟩, hsin0, hcos0, hsum1, ?_⟩
  rw [hsin0, hcos0, hsum1]; norm_num

end TimeComplexityAndShifting

section SpaceSplitting

/-- **Deterministic two-stage Girsanov weight factorization**:
for antiderivative `A' = α`, continuous `α`, and $C^1$ second-stage threshold `β₂`, the path weight
up to `t₂` factors across `t₁` into the first-stage weight, `exp (-A(β₁(t₁)) + A(β₂(t₁)))`, and the
second-stage integral weight with `gamma1 α β₂`. -/
theorem spaceSplitting_girsanovWeight_factorization
    {A α β₁ β₂ γ₂ X : ℝ → ℝ} {x₀ t₁ t₂ : ℝ}
    (hA : ∀ x, HasDerivAt A (α x) x) (hα : Continuous α) (hβ₂ : ContDiff ℝ 1 β₂)
    (hInt₁ : IntervalIntegrable (fun s ↦ γ₂ (X s)) volume 0 t₁)
    (hInt₂ : IntervalIntegrable (fun s ↦ γ₂ (X s)) volume t₁ t₂) :
    Real.exp (A (β₂ t₂) - A x₀ - ∫ s in (0 : ℝ)..t₂, γ₂ (X s)) =
      Real.exp (A (β₁ t₁) - A x₀ - ∫ s in (0 : ℝ)..t₁, γ₂ (X s)) *
        Real.exp (-A (β₁ t₁) + A (β₂ t₁)) *
        Real.exp (-(∫ s in t₁..t₂, (gamma1 α β₂ s + γ₂ (X s)))) := by
  have hcomp_deriv (s : ℝ) : HasDerivAt (fun u ↦ A (β₂ u)) (α (β₂ s) * deriv β₂ s) s :=
    (hA (β₂ s)).comp s (hβ₂.differentiable one_ne_zero s).hasDerivAt
  have hγ₁₂_cont : Continuous (gamma1 α β₂) :=
    ((hα.comp hβ₂.continuous).mul (hβ₂.continuous_deriv le_rfl)).neg
  have hftc : ∫ s in t₁..t₂, gamma1 α β₂ s = -(A (β₂ t₂) - A (β₂ t₁)) := by
    simp_rw [gamma1_apply, intervalIntegral.integral_neg,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hcomp_deriv s)
        (((hα.comp hβ₂.continuous).mul (hβ₂.continuous_deriv le_rfl)).intervalIntegrable t₁ t₂)]
  rw [← Real.exp_add, ← Real.exp_add,
    (intervalIntegral.integral_add_adjacent_intervals hInt₁ hInt₂).symm,
    intervalIntegral.integral_add (hγ₁₂_cont.intervalIntegrable t₁ t₂) hInt₂, hftc]
  congr 1; ring

/-- **Stochastic second-stage Girsanov first-passage expectation** given a realized first-stage
hitting time `t₁`: starting at `β₁ (t₁ : ℝ) ≤ β₂ (t₁ : ℝ)` toward `u ↦ β₂ ((t₁ : ℝ) + u)`, the
Girsanov expectation of `Ψ (t₁ + τ₂)` over `{τ₂ < ⊤}` equals `exp (-A(β₁(t₁)) + A(β₂(t₁)))` times
the `Q`-expectation weighted by `gamma1 α β₂ s + gamma2 α (β₁(t₁) + W_{s - t₁})` on
`[t₁, t₁ + τ₂]`. -/
theorem spaceSplitting_stage2_girsanov_fpt_expectation {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {Q : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W Q) (hWp : IsStronglyPredictable ℱ W)
    (hcont : ∀ ω, Continuous (fun t ↦ W t ω)) (h0 : ∀ ω, W 0 ω = 0)
    {α β₁ β₂ : ℝ → ℝ} (hα : ContDiff ℝ 1 α) (hβ₂ : ContDiff ℝ 1 β₂)
    {t₁ : ℝ≥0} (hβ₁₂ : β₁ (t₁ : ℝ) ≤ β₂ (t₁ : ℝ)) (Ψ : ℝ → ℝ) :
    let X₂ : ℝ≥0 → Ω → ℝ := fun u ω ↦ β₁ (t₁ : ℝ) + W u ω
    let τ₂ := movingBoundaryPassageTime (β₁ (t₁ : ℝ)) (fun u ↦ β₂ ((t₁ : ℝ) + u)) W
    let Zτ₂ : Ω → ℝ := fun ω ↦ hW.stochasticExp (fun u ω' ↦ α (X₂ u ω')) ((τ₂ ω).untopD 0) ω
    let P₂ : Measure Ω := Q.withDensity (fun ω ↦ ENNReal.ofReal (Zτ₂ ω))
    ∫ ω in {ω | τ₂ ω < ⊤}, Ψ ((t₁ : ℝ) + (((τ₂ ω).untopD 0 : ℝ≥0) : ℝ)) ∂P₂ =
      Real.exp (-driftPotential α 0 (β₁ (t₁ : ℝ)) + driftPotential α 0 (β₂ (t₁ : ℝ))) *
        ∫ ω in {ω | τ₂ ω < ⊤}, Ψ ((t₁ : ℝ) + (((τ₂ ω).untopD 0 : ℝ≥0) : ℝ)) *
          Real.exp (-(∫ s in (t₁ : ℝ)..((t₁ : ℝ) + (((τ₂ ω).untopD 0 : ℝ≥0) : ℝ)),
            (gamma1 α β₂ s + gamma2 α (β₁ (t₁ : ℝ) + W (s - (t₁ : ℝ)).toNNReal ω)))) ∂Q := by
  intro X₂ τ₂ Zτ₂ P₂
  let β₂s : ℝ → ℝ := fun u ↦ β₂ ((t₁ : ℝ) + u)
  have hβ₂s : ContDiff ℝ 1 β₂s := hβ₂.comp (contDiff_const.add contDiff_id)
  have hbase := theorem_2_2_girsanov_fpt_expectation hW hWp hcont h0 hα hβ₂s
    (by simpa [β₂s] using hβ₁₂ : β₁ (t₁ : ℝ) ≤ β₂s 0) (fun u ↦ Ψ ((t₁ : ℝ) + u))
  rw [hbase, show β₂s 0 = β₂ (t₁ : ℝ) by simp [β₂s]]; congr 1
  refine setIntegral_congr_fun (measurable_movingBoundaryPassageTime
    (fun t ↦ (hW.adapted t).mono (ℱ.le t) le_rfl) hcont hβ₂s.continuous measurableSet_Iio)
    fun ω _ ↦ ?_
  congr 1; rw [pathExpWeight_apply]; congr 2
  have hg1_eq (r : ℝ) : gamma1 α β₂s r = gamma1 α β₂ ((t₁ : ℝ) + r) := by
    have hd : HasDerivAt β₂s (deriv β₂ ((t₁ : ℝ) + r) * 1) r :=
      (hβ₂.differentiable one_ne_zero ((t₁ : ℝ) + r)).hasDerivAt.comp r
        ((hasDerivAt_id r).const_add (t₁ : ℝ))
    rw [gamma1_apply, gamma1_apply, hd.deriv, mul_one]
  let f : ℝ → ℝ := fun s ↦ gamma1 α β₂ s + gamma2 α (β₁ (t₁ : ℝ) + W (s - (t₁ : ℝ)).toNNReal ω)
  have hintegrand : (fun r : ℝ ↦ gamma1 α β₂s r + gamma2 α (X₂ r.toNNReal ω)) =
      fun r ↦ f ((t₁ : ℝ) + r) := by ext r; simp only [f, hg1_eq r, X₂, add_sub_cancel_left]
  rw [hintegrand, intervalIntegral.integral_comp_add_left f (t₁ : ℝ), add_zero]

/-- **Canonical Wiener-space counterexample to `∫ Ψ(τ) ∂Q = ∫ Ψ(τ) ∂P` under nonzero drift**:
on `(ℕ → C(unitInterval, ℝ), stdWienerInfinitePi)` with `gluedWienerProcess`, `α ≡ 1`,
`β₁(t) = -t + 1`, `x₀ = 0`, and bounded measurable `Ψ(t) = exp (-max t 0)`, both `Q` and `P` are
probability measures assigning mass `1` to `{τ < ⊤}`, yet `∫ Ψ(τR) ∂Q = exp (1 - √3)` while
`∫_{τ < ⊤} Ψ(τR) ∂P = ∫ Ψ(τR) ∂P = exp (2 - √6) ≠ ∫ Ψ(τR) ∂Q`. -/
theorem exists_wiener_spaceSplitting_expectation_ne :
    let Ω := ℕ → C(unitInterval, ℝ); let Q : Measure Ω := stdWienerInfinitePi
    let W : ℝ≥0 → Ω → ℝ := gluedWienerProcess
    let hm : ∀ t, StronglyMeasurable (W t) :=
      fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
    let ℱ : Filtration ℝ≥0 inferInstance := Filtration.natural W hm
    let α : ℝ → ℝ := fun _ ↦ 1; let β₁ : ℝ → ℝ := fun t ↦ -t + 1
    let τ := movingBoundaryPassageTime 0 β₁ W
    let τR : Ω → ℝ := fun ω ↦ (((τ ω).untopD 0 : ℝ≥0) : ℝ)
    let Ψ : ℝ → ℝ := fun t ↦ Real.exp (-max t 0)
    ∃ hW : IsFilteredPreBrownianReal ℱ W Q,
      let P := Q.withDensity (fun ω ↦ ENNReal.ofReal
        (hW.stochasticExp (fun s ω' ↦ α (0 + W s ω')) ((τ ω).untopD 0) ω))
      Measurable Ψ ∧ (∀ t, |Ψ t| ≤ 1) ∧ IsProbabilityMeasure P ∧
        Q {ω | τ ω < ⊤} = 1 ∧ P.real {ω | τ ω < ⊤} = 1 ∧ ∫ ω, Ψ (τR ω) ∂Q = Real.exp (1 - √3) ∧
        ∫ ω in {ω | τ ω < ⊤}, Ψ (τR ω) ∂P = Real.exp (2 - √6) ∧
        ∫ ω, Ψ (τR ω) ∂Q ≠ ∫ ω in {ω | τ ω < ⊤}, Ψ (τR ω) ∂P ∧
        ∫ ω, Ψ (τR ω) ∂Q ≠ ∫ ω, Ψ (τR ω) ∂P := by
  intro Ω Q W hm ℱ α β₁ τ τR Ψ
  obtain ⟨hW, hWp, hα, hβ₁, -, hpw, hA0, hA1, hQ_fin, hP_prob, hP_fin⟩ :=
    wiener_unit_drift_linear_setup
  have hΨ_meas : Measurable Ψ := by fun_prop
  have hΨ_bdd (t : ℝ) : |Ψ t| ≤ 1 := by
    dsimp [Ψ]; rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]; linarith [le_max_right t 0]
  have hβ_eq : β₁ = fun t : ℝ ↦ (-1 : ℝ) * t + 1 := by ext t; dsimp [β₁]; ring
  have hΨ_τR (ω : Ω) : Ψ (τR ω) = Real.exp (-1 * τR ω) := by
    dsimp [Ψ, τR]; rw [max_eq_left (NNReal.coe_nonneg _), neg_one_mul]
  have hQ_val : ∫ ω, Ψ (τR ω) ∂Q = Real.exp (1 - √3) := by
    simp_rw [hΨ_τR]
    have h := integral_exp_neg_mul_movingBoundaryPassageTime_linear_of_neg hW
      continuous_gluedWienerProcess gluedWienerProcess_zero (by norm_num : (-1 : ℝ) < 0)
      (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) ≤ 1)
    simp only [← hβ_eq] at h; rw [h]; congr 1
    rw [show (1 : ℝ) + 2 * 1 / (-1) ^ 2 = 3 by norm_num]; ring
  have hE : MeasurableSet {ω | τ ω < ⊤} :=
    (measurable_movingBoundaryPassageTime measurable_gluedWienerProcess
      continuous_gluedWienerProcess hβ₁.continuous) measurableSet_Iio
  have hae_Q : ∀ᵐ ω ∂Q, τ ω < ⊤ := ae_iff.mpr ((prob_compl_eq_zero_iff hE).mpr hQ_fin)
  let P : Measure Ω := Q.withDensity (fun ω ↦ ENNReal.ofReal
    (hW.stochasticExp (fun s ω' ↦ α (0 + W s ω')) ((τ ω).untopD 0) ω))
  have hP_val : ∫ ω in {ω | τ ω < ⊤}, Ψ (τR ω) ∂P = Real.exp (2 - √6) := by
    have h := theorem_2_2_girsanov_fpt_expectation hW hWp continuous_gluedWienerProcess
      gluedWienerProcess_zero hα hβ₁ (by norm_num [β₁] : (0 : ℝ) ≤ β₁ 0) Ψ
    rw [h, hA0, hA1, neg_zero, zero_add, Measure.restrict_eq_self_of_ae_mem hae_Q]
    have hprod : (fun ω : Ω ↦ Ψ (τR ω) *
        pathExpWeight (gamma1 α β₁) (gamma2 α) (fun t ω' ↦ 0 + W t ω') ((τ ω).untopD 0) ω) =
        fun ω ↦ Real.exp (-(5 / 2 : ℝ) * τR ω) := by
      ext ω; rw [hΨ_τR, hpw, ← Real.exp_add]; congr 1; dsimp [τR]; ring
    rw [hprod]
    have h52 := integral_exp_neg_mul_movingBoundaryPassageTime_linear_of_neg hW
      continuous_gluedWienerProcess gluedWienerProcess_zero (by norm_num : (-1 : ℝ) < 0)
      (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) ≤ 5 / 2)
    simp only [← hβ_eq] at h52; rw [h52, ← Real.exp_add]; congr 1
    rw [show (1 : ℝ) + 2 * (5 / 2) / (-1) ^ 2 = 6 by norm_num]; ring
  have hne : Real.exp (1 - √3) ≠ Real.exp (2 - √6) := by
    intro heq
    have hsub : √(6 : ℝ) - √(3 : ℝ) = 1 := by linarith [Real.exp_injective heq]
    have hsq1 : (√(6 : ℝ) - √(3 : ℝ)) ^ 2 = 1 := by rw [hsub]; norm_num
    have hmul : √(6 : ℝ) * √(3 : ℝ) = √(18 : ℝ) := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6)]; norm_num
    have hsqrt18 : √(18 : ℝ) = 4 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    have h18 : (18 : ℝ) = 16 := (Real.sq_sqrt (by norm_num)).symm.trans (by rw [hsqrt18]; norm_num)
    norm_num at h18
  have hP_prob_one : P {ω | τ ω < ⊤} = 1 := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top P _), ← Measure.real, hP_fin, ENNReal.ofReal_one]
  have hae_P : ∀ᵐ ω ∂P, τ ω < ⊤ := ae_iff.mpr ((prob_compl_eq_zero_iff hE).mpr hP_prob_one)
  have hP_full : ∫ ω, Ψ (τR ω) ∂P = ∫ ω in {ω | τ ω < ⊤}, Ψ (τR ω) ∂P := by
    rw [Measure.restrict_eq_self_of_ae_mem hae_P]
  exact ⟨hW, hΨ_meas, hΨ_bdd, hP_prob, hQ_fin, hP_fin, hQ_val, hP_val,
    hQ_val ▸ hP_val ▸ hne, hQ_val ▸ hP_full ▸ hP_val ▸ hne⟩

private lemma mul_exp_div_floor_add_one_le (L : ℝ) :
    ((Nat.floor L + 1 : ℕ) : ℝ) * Real.exp (L / ((Nat.floor L + 1 : ℕ) : ℝ)) ≤
      ((Nat.floor L : ℝ) + 1) * Real.exp 1 := by
  have hk_pos : (0 : ℝ) < ((Nat.floor L + 1 : ℕ) : ℝ) := by positivity
  have hdiv_le : L / ((Nat.floor L + 1 : ℕ) : ℝ) ≤ 1 :=
    (div_le_one hk_pos).mpr (by push_cast; exact (Nat.lt_floor_add_one L).le)
  exact (show ((Nat.floor L + 1 : ℕ) : ℝ) * Real.exp 1 = ((Nat.floor L : ℝ) + 1) * Real.exp 1 by
    push_cast; rfl) ▸ mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hdiv_le) hk_pos.le

private lemma sum_integral_add_one_geometricMeasure_le {k : ℕ} {c : Fin k → ℝ}
    {p : Fin k → unitInterval} (hp : ∀ i, Real.exp (-c i) ≤ (p i : ℝ)) :
    ∑ i : Fin k, ∫ m : ℕ, ((m : ℝ) + 1) ∂(geometricMeasure (p i)) ≤
      ∑ i : Fin k, Real.exp (c i) := by
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hpos : 0 < (p i : ℝ) := (Real.exp_pos (-c i)).trans_le (hp i)
  rw [integral_add_one_geometricMeasure (fun h0 ↦ hpos.ne' (congrArg Subtype.val h0)), one_div]
  exact (inv_anti₀ (Real.exp_pos (-c i)) (hp i)).trans_eq (by rw [← Real.exp_neg, neg_neg])

/-- **Inverse Laplace transform bound for `a < 0, b > 0`**. -/
theorem inv_integral_exp_neg_mul_linearIG_neg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {τ : Ω → ℝ} {a b κ : ℝ} (ha : a < 0) (hb : 0 < b) (hκ : 0 ≤ κ)
    (hτ : HasLaw τ (inverseGaussianMeasure (-b / a) (b ^ 2)) P) :
    (∫ ω, Real.exp (-κ * τ ω) ∂P)⁻¹ = Real.exp (a * b * (1 - √(1 + 2 * κ / a ^ 2))) := by
  rw [integral_exp_neg_mul_linearIG_neg ha hb hκ hτ, ← Real.exp_neg]; congr 1; ring
/-- **Space-splitting sum bound for `a < 0, b > 0`** with `k` uniform levels `b / k`. -/
theorem spaceSplitting_sum_le_of_neg {a b κ_max : ℝ} {k : ℕ} {κ_i : Fin k → ℝ}
    (ha : a < 0) (hb : 0 < b) (hk : 0 < k) (hκ : ∀ i, 0 ≤ κ_i i ∧ κ_i i ≤ κ_max) :
    ∑ i : Fin k, Real.exp (a * (b / (k : ℝ)) * (1 - √(1 + 2 * κ_i i / a ^ 2))) ≤
      (k : ℝ) * Real.exp ((a * b / (k : ℝ)) * (1 - √(1 + 2 * κ_max / a ^ 2))) := by
  have habk_neg : a * (b / (k : ℝ)) < 0 :=
    mul_neg_of_neg_of_pos ha (div_pos hb (Nat.cast_pos.mpr hk))
  refine (Finset.sum_le_sum (g := fun _ ↦ Real.exp ((a * b / (k : ℝ)) *
    (1 - √(1 + 2 * κ_max / a ^ 2)))) fun i _ ↦ Real.exp_le_exp.mpr ?_).trans_eq (by simp)
  have hsqrt : √(1 + 2 * κ_i i / a ^ 2) ≤ √(1 + 2 * κ_max / a ^ 2) :=
    Real.sqrt_le_sqrt (by gcongr; exact (hκ i).2)
  have hsub : 1 - √(1 + 2 * κ_max / a ^ 2) ≤ 1 - √(1 + 2 * κ_i i / a ^ 2) := by linarith
  simpa only [mul_div_assoc] using mul_le_mul_of_nonpos_left hsub habk_neg.le
/-- **Optimal linear space-splitting complexity bound (`a < 0, b > 0`)**: with
`L = a * b * (1 - √(1 + 2 * κ_max / a ^ 2))` and `k = ⌊L⌋₊ + 1`, `0 ≤ L` and both the exponential
sum and total expected geometric trial count are at most `(⌊L⌋₊ + 1) * e`. -/
theorem spaceSplitting_linear_bound_of_neg {a b κ_max : ℝ} (ha : a < 0) (hb : 0 < b)
    (hκ_max : 0 ≤ κ_max) :
    let L : ℝ := a * b * (1 - √(1 + 2 * κ_max / a ^ 2)); let k : ℕ := Nat.floor L + 1
    0 ≤ L ∧ ∀ κ_i : Fin k → ℝ, (∀ i, 0 ≤ κ_i i ∧ κ_i i ≤ κ_max) →
      ∑ i : Fin k, Real.exp (a * (b / (k : ℝ)) * (1 - √(1 + 2 * κ_i i / a ^ 2))) ≤
          ((Nat.floor L : ℝ) + 1) * Real.exp 1 ∧
        ∀ p : Fin k → unitInterval,
          (∀ i, Real.exp (-(a * (b / (k : ℝ)) * (1 - √(1 + 2 * κ_i i / a ^ 2)))) ≤ (p i : ℝ)) →
          ∑ i : Fin k, ∫ m : ℕ, ((m : ℝ) + 1) ∂(geometricMeasure (p i)) ≤
            ((Nat.floor L : ℝ) + 1) * Real.exp 1 := by
  intro L k
  have hsqrt : 1 ≤ √(1 + 2 * κ_max / a ^ 2) := Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt
    (le_add_of_nonneg_right (div_nonneg (mul_nonneg zero_le_two hκ_max) (sq_nonneg a))))
  refine ⟨mul_nonneg_of_nonpos_of_nonpos (mul_neg_of_neg_of_pos ha hb).le (by linarith),
    fun κ_i hκ_i ↦ ?_⟩
  have hsum : ∑ i : Fin k, Real.exp (a * (b / (k : ℝ)) * (1 - √(1 + 2 * κ_i i / a ^ 2))) ≤
      ((Nat.floor L : ℝ) + 1) * Real.exp 1 :=
    (spaceSplitting_sum_le_of_neg ha hb (Nat.succ_pos _) hκ_i).trans <| by
      rw [show (a * b / (k : ℝ)) * (1 - √(1 + 2 * κ_max / a ^ 2)) = L / (k : ℝ) by dsimp [L]; ring]
      exact mul_exp_div_floor_add_one_le L
  exact ⟨hsum, fun _ hp ↦ (sum_integral_add_one_geometricMeasure_le hp).trans hsum⟩
/-- **Inverse Laplace transform for the conditioned upward-sloping IG law (`a > 0, b > 0`)**. -/
theorem inv_integral_exp_neg_mul_linearIG_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {τ : Ω → ℝ} {a b κ : ℝ} (ha : 0 < a) (hb : 0 < b) (hκ : 0 ≤ κ)
    (hτ : HasLaw τ (inverseGaussianMeasure (b / a) (b ^ 2)) P) :
    (∫ ω, Real.exp (-κ * τ ω) ∂P)⁻¹ = Real.exp (a * b * (√(1 + 2 * κ / a ^ 2) - 1)) := by
  have ht : -κ ≤ b ^ 2 / (2 * (b / a) ^ 2) := (neg_nonpos.mpr hκ).trans (by positivity)
  have hmgf := mgf_of_hasLaw_inverseGaussianMeasure (div_pos hb ha) (sq_pos_of_pos hb) hτ ht
  rw [mgf] at hmgf; rw [hmgf, ← Real.exp_neg]; congr 1
  rw [show 1 - 2 * (b / a) ^ 2 * (-κ) / b ^ 2 = 1 + 2 * κ / a ^ 2 by
    field_simp [ha.ne', hb.ne']; ring,
    show b ^ 2 / (b / a) = a * b by field_simp [ha.ne', hb.ne']]; ring
/-- **Space-splitting sum bound for `a > 0, b > 0`** with `k` uniform levels `b / k`. -/
theorem spaceSplitting_sum_le_of_pos {a b κ_max : ℝ} {k : ℕ} {κ_i : Fin k → ℝ}
    (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (hκ : ∀ i, 0 ≤ κ_i i ∧ κ_i i ≤ κ_max) :
    ∑ i : Fin k, Real.exp (a * (b / (k : ℝ)) * (√(1 + 2 * κ_i i / a ^ 2) - 1)) ≤
      (k : ℝ) * Real.exp ((a * b / (k : ℝ)) * (√(1 + 2 * κ_max / a ^ 2) - 1)) := by
  have habk_pos : 0 < a * (b / (k : ℝ)) := mul_pos ha (div_pos hb (Nat.cast_pos.mpr hk))
  refine (Finset.sum_le_sum (g := fun _ ↦ Real.exp ((a * b / (k : ℝ)) *
    (√(1 + 2 * κ_max / a ^ 2) - 1))) fun i _ ↦ Real.exp_le_exp.mpr ?_).trans_eq (by simp)
  have hsqrt : √(1 + 2 * κ_i i / a ^ 2) ≤ √(1 + 2 * κ_max / a ^ 2) :=
    Real.sqrt_le_sqrt (by gcongr; exact (hκ i).2)
  simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left (sub_le_sub_right hsqrt 1) habk_pos.le
/-- **Optimal linear space-splitting complexity bound (`a > 0, b > 0`)**: with
`L = a * b * (√(1 + 2 * κ_max / a ^ 2) - 1)` and `k = ⌊L⌋₊ + 1`, `0 ≤ L` and both the exponential
sum and total expected geometric trial count are at most `(⌊L⌋₊ + 1) * e`. -/
theorem spaceSplitting_linear_bound_of_pos {a b κ_max : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hκ_max : 0 ≤ κ_max) :
    let L : ℝ := a * b * (√(1 + 2 * κ_max / a ^ 2) - 1); let k : ℕ := Nat.floor L + 1
    0 ≤ L ∧ ∀ κ_i : Fin k → ℝ, (∀ i, 0 ≤ κ_i i ∧ κ_i i ≤ κ_max) →
      ∑ i : Fin k, Real.exp (a * (b / (k : ℝ)) * (√(1 + 2 * κ_i i / a ^ 2) - 1)) ≤
          ((Nat.floor L : ℝ) + 1) * Real.exp 1 ∧
        ∀ p : Fin k → unitInterval,
          (∀ i, Real.exp (-(a * (b / (k : ℝ)) * (√(1 + 2 * κ_i i / a ^ 2) - 1))) ≤ (p i : ℝ)) →
          ∑ i : Fin k, ∫ m : ℕ, ((m : ℝ) + 1) ∂(geometricMeasure (p i)) ≤
            ((Nat.floor L : ℝ) + 1) * Real.exp 1 := by
  intro L k
  have hsqrt : 1 ≤ √(1 + 2 * κ_max / a ^ 2) := Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt
    (le_add_of_nonneg_right (div_nonneg (mul_nonneg zero_le_two hκ_max) (sq_nonneg a))))
  refine ⟨mul_nonneg (mul_pos ha hb).le (by linarith), fun κ_i hκ_i ↦ ?_⟩
  have hsum : ∑ i : Fin k, Real.exp (a * (b / (k : ℝ)) * (√(1 + 2 * κ_i i / a ^ 2) - 1)) ≤
      ((Nat.floor L : ℝ) + 1) * Real.exp 1 :=
    (spaceSplitting_sum_le_of_pos ha hb (Nat.succ_pos _) hκ_i).trans <| by
      rw [show (a * b / (k : ℝ)) * (√(1 + 2 * κ_max / a ^ 2) - 1) = L / (k : ℝ) by dsimp [L]; ring]
      exact mul_exp_div_floor_add_one_le L
  exact ⟨hsum, fun _ hp ↦ (sum_integral_add_one_geometricMeasure_le hp).trans hsum⟩
/-- **Exact Laplace transform for a constant-threshold Lévy FPT (`a = 0, b > 0`)**. -/
theorem integral_exp_neg_mul_levyMeasure_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {τ : Ω → ℝ} {b κ : ℝ} (hb : 0 < b) (hκ : 0 ≤ κ)
    (hτ : HasLaw τ (levyMeasure 0 (b ^ 2)) P) :
    ∫ ω, Real.exp (-κ * τ ω) ∂P = Real.exp (-b * √(2 * κ)) := by
  have hmgf := mgf_of_hasLaw_levyMeasure (sq_pos_of_pos hb) hτ (neg_nonpos.mpr hκ)
  rw [mgf] at hmgf; rw [hmgf]; congr 1
  rw [zero_mul, zero_sub, show -2 * b ^ 2 * (-κ) = b ^ 2 * (2 * κ) by ring,
    Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq hb.le]; ring
/-- **Inverse Laplace transform for a constant-threshold Lévy FPT (`a = 0, b > 0`)**. -/
theorem inv_integral_exp_neg_mul_levyMeasure_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {τ : Ω → ℝ} {b κ : ℝ} (hb : 0 < b) (hκ : 0 ≤ κ)
    (hτ : HasLaw τ (levyMeasure 0 (b ^ 2)) P) :
    (∫ ω, Real.exp (-κ * τ ω) ∂P)⁻¹ = Real.exp (b * √(2 * κ)) := by
  rw [integral_exp_neg_mul_levyMeasure_sq hb hκ hτ, ← Real.exp_neg]; congr 1; ring
/-- **Space-splitting sum bound for a constant threshold (`a = 0, b > 0`)** (`k` levels `b / k`). -/
theorem spaceSplitting_sum_le_const {b κ_max : ℝ} {k : ℕ} {κ_i : Fin k → ℝ}
    (hb : 0 < b) (hk : 0 < k) (hκ : ∀ i, 0 ≤ κ_i i ∧ κ_i i ≤ κ_max) :
    ∑ i : Fin k, Real.exp ((b / (k : ℝ)) * √(2 * κ_i i)) ≤
      (k : ℝ) * Real.exp ((b / (k : ℝ)) * √(2 * κ_max)) := by
  have hbk_pos : 0 < b / (k : ℝ) := div_pos hb (Nat.cast_pos.mpr hk)
  refine (Finset.sum_le_sum (g := fun _ ↦ Real.exp ((b / (k : ℝ)) * √(2 * κ_max))) fun i _ ↦
    Real.exp_le_exp.mpr <| mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (by linarith [(hκ i).2])) hbk_pos.le).trans_eq (by simp)
/-- **Optimal linear space-splitting complexity bound for a constant threshold (`a = 0, b > 0`)**:
with `L = b * √(2 * κ_max)` and `k = ⌊L⌋₊ + 1`, `0 ≤ L` and both the exponential sum and total
expected geometric trial count are at most `(⌊L⌋₊ + 1) * e`. -/
theorem spaceSplitting_linear_bound_const {b κ_max : ℝ} (hb : 0 < b) (hκ_max : 0 ≤ κ_max) :
    let L : ℝ := b * √(2 * κ_max); let k : ℕ := Nat.floor L + 1
    0 ≤ L ∧ ((k : ℝ) * Real.exp ((b / (k : ℝ)) * √(2 * κ_max)) ≤
      ((Nat.floor L : ℝ) + 1) * Real.exp 1) ∧
      ∀ κ_i : Fin k → ℝ, (∀ i, 0 ≤ κ_i i ∧ κ_i i ≤ κ_max) →
        ∑ i : Fin k, Real.exp ((b / (k : ℝ)) * √(2 * κ_i i)) ≤
            ((Nat.floor L : ℝ) + 1) * Real.exp 1 ∧
          ∀ p : Fin k → unitInterval,
            (∀ i, Real.exp (-((b / (k : ℝ)) * √(2 * κ_i i))) ≤ (p i : ℝ)) →
            ∑ i : Fin k, ∫ m : ℕ, ((m : ℝ) + 1) ∂(geometricMeasure (p i)) ≤
              ((Nat.floor L : ℝ) + 1) * Real.exp 1 := by
  intro L k
  have hL_nn : 0 ≤ L := mul_nonneg hb.le (by
    rw [← Real.sqrt_zero]; exact Real.sqrt_le_sqrt (mul_nonneg zero_le_two hκ_max))
  have hmain : (k : ℝ) * Real.exp ((b / (k : ℝ)) * √(2 * κ_max)) ≤
      ((Nat.floor L : ℝ) + 1) * Real.exp 1 := by
    rw [show (b / (k : ℝ)) * √(2 * κ_max) = L / (k : ℝ) by dsimp [L]; ring]
    exact mul_exp_div_floor_add_one_le L
  refine ⟨hL_nn, hmain, fun _ hκ ↦ ?_⟩
  have hsum := (spaceSplitting_sum_le_const hb (Nat.succ_pos _) hκ).trans hmain
  exact ⟨hsum, fun _ hp ↦ (sum_integral_add_one_geometricMeasure_le hp).trans hsum⟩
end SpaceSplitting

end Papers.arxiv_2412_13060

end
