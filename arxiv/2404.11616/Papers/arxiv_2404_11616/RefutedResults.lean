module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdul Awal Hadi Ahmed, Bipan Hazarika, "On
   Abstract Nonlinear Integro-Dynamic Equations in Time Scale", arXiv:2404.11616 (v1),
   https://arxiv.org/abs/2404.11616. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_11616.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.Real.Irrational

/-!
# Non-Vacuity and Section 3 Disproofs for `arXiv:2404.11616v1`

Standard-Lean-axiom (`propext`, `Classical.choice`, `Quot.sound`) joint non-vacuity witness and
disproofs under all standing and local hypotheses: `eq_zero_of_hasH2'_real`,
`exists_joint_standing_hypotheses_witness`, `not_lemma_3_2_forward` / `not_lemma_3_2`,
`not_prop_3_6`, `not_prop_7`, `not_prop_8`, and `not_main_theorem_exists` / `not_main_theorem`.

## Source correspondence

* `main.tex` (`lemma-3.2`, `Prop-3.6`, `prop-7`, `prop-8`, and
  Main Theorem, lines 483–569 and 652–739).
-/

public section

namespace Papers.arxiv_2404_11616

open Filter MeasureTheory Set Metric TauCeti.Semigroups TimeScale
open scoped Topology

/-! ### 1. Shared `TimeScale.real` Helpers and Vanishing of `L_H` under `(H2')` -/

private lemma isSymmetricTimeScale_real : IsSymmetricTimeScale TimeScale.real := by
  rw [isSymmetricTimeScale_def]; intro _ _; exact TimeScale.mem_real _

private lemma isSemigroupTimeScale_real : IsSemigroupTimeScale TimeScale.real := by
  rw [isSemigroupTimeScale_def]; intro _ _ _ _ _; exact TimeScale.mem_real _

private lemma translationPeriods_real : translationPeriods TimeScale.real = Set.univ := by
  ext τ; simp [TimeScale.mem_real]

private lemma isTranslationInvariant_real : IsTranslationInvariant TimeScale.real := by
  rw [isTranslationInvariant_def]; exact ⟨1, by simp [translationPeriods_real], one_ne_zero⟩

private lemma nontrivial_real : Nontrivial TimeScale.real :=
  ⟨⟨⟨0, TimeScale.mem_real 0⟩, ⟨1, TimeScale.mem_real 1⟩, fun h ↦ by simp at h⟩⟩

private lemma tsIio_real (s : ℝ) : tsIio TimeScale.real s = Set.Iio s := by
  rw [tsIio_def, TimeScale.coe_real, Set.inter_univ]

private lemma tsIci_real (a : ℝ) : tsIci TimeScale.real a = Set.Ici a := by
  rw [tsIci_def, TimeScale.coe_real, Set.inter_univ]

private lemma ico_real (a b : ℝ) : TimeScale.real.Ico a b = Set.Ico a b := by
  rw [TimeScale.Ico_def, TimeScale.coe_real, Set.inter_univ]

private lemma real_nonneg_carrier (hne : ((TimeScale.real : Set ℝ) ∩ Set.Ici 0).Nonempty) :
    (TimeScale.real.nonneg hne : Set ℝ) = Set.Ici 0 := by
  rw [TimeScale.nonneg_def, TimeScale.coe_real, Set.univ_inter]

private lemma continuous_of_isRdContinuous_real {Y : Type*} [TopologicalSpace Y]
    {f : ℝ → Y} (hf : TimeScale.real.IsRdContinuous f) : Continuous f := by
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  have hrd : TimeScale.real.IsRightDense t := TimeScale.isRightDense_iff_forall_exists.mpr
    ⟨TimeScale.mem_real t, fun ε hε ↦ ⟨t + ε / 2, TimeScale.mem_real _, by linarith, by linarith⟩⟩
  exact (hf.continuousWithinAt_of_isRightDense hrd).continuousAt
    (by rw [TimeScale.coe_real]; exact Filter.univ_mem)

private lemma continuousAt_one_of_isRdContinuous_nonneg_real {Y : Type*} [TopologicalSpace Y]
    {hne : ((TimeScale.real : Set ℝ) ∩ Set.Ici 0).Nonempty} {f : ℝ → Y}
    (hf : (TimeScale.real.nonneg hne).IsRdContinuous f) : ContinuousAt f 1 := by
  have hwithin : ContinuousWithinAt f (Set.Ici 0) 1 := by
    rw [← real_nonneg_carrier hne]
    refine hf.continuousWithinAt_of_isRightDense
      (TimeScale.isRightDense_iff_forall_exists.mpr ⟨TimeScale.mem_nonneg.mpr
        ⟨TimeScale.mem_real 1, zero_le_one⟩, fun ε hε ↦
        ⟨1 + ε / 2, TimeScale.mem_nonneg.mpr ⟨TimeScale.mem_real _, by linarith⟩,
          by linarith, by linarith⟩⟩)
  exact hwithin.continuousAt (Ici_mem_nhds one_pos)

private noncomputable def brcRealOfContinuous (f : ℝ → ℝ) (hf : Continuous f)
    (hbdd : ∃ C : ℝ, ∀ t : ℝ, ‖f t‖ ≤ C) : BoundedRdContinuous TimeScale.real ℝ where
  toFun t := f t
  isRdContinuous' := by
    rw [show TimeScale.real.extendZero (fun t : TimeScale.real ↦ f t) = f from
      funext fun t ↦ TimeScale.real.extendZero_of_mem _ (TimeScale.mem_real t)]
    exact TimeScale.continuousOn_isRdContinuous hf.continuousOn
  bounded' := let ⟨C, hC⟩ := hbdd; ⟨C, fun t ↦ hC t⟩

private lemma brcRealOfContinuous_extendZero (f : ℝ → ℝ) (hf : Continuous f)
    (hbdd : ∃ C : ℝ, ∀ t : ℝ, ‖f t‖ ≤ C) (t : ℝ) :
    TimeScale.real.extendZero (brcRealOfContinuous f hf hbdd) t = f t :=
  TimeScale.real.extendZero_of_mem _ (TimeScale.mem_real t)

private lemma expShift1_nonneg_apply {s : ℝ} (hs : 0 ≤ s) (z : ℝ) :
    TimeScaleSemigroup.expShiftRealSemigroup ℝ 1 s z = Real.exp (-s) * z := by
  rw [TimeScaleSemigroup.expShiftRealSemigroup_apply_of_nonneg ℝ 1 hs, one_mul,
    smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]

private lemma expShift1_sigma_apply {s t : ℝ} (hst : t ≤ s) (z : ℝ) :
    TimeScaleSemigroup.expShiftRealSemigroup ℝ 1 (s - TimeScale.real.sigma t) z =
      Real.exp (-(s - t)) * z := by
  rw [TimeScale.real_sigma, expShift1_nonneg_apply (sub_nonneg.mpr hst)]

private lemma expShift_isContraction :
    (TimeScaleSemigroup.expShiftRealSemigroup ℝ 1).IsContraction := by
  rw [TimeScaleSemigroup.isContraction_def]; intro s _ hs
  rw [TimeScaleSemigroup.expShiftRealSemigroup_apply_of_nonneg ℝ 1 hs, one_mul, norm_smul,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  exact (mul_le_mul (Real.exp_le_one_iff.mpr (by linarith)) ContinuousLinearMap.norm_id_le
    (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)

private lemma expShift_isUniformlyContinuous :
    (TimeScaleSemigroup.expShiftRealSemigroup ℝ 1).IsUniformlyContinuous := by
  rw [TimeScaleSemigroup.isUniformlyContinuous_def, tendsto_iff_norm_sub_tendsto_zero]
  have hc : Continuous (fun t : ℝ ↦ |Real.exp (-t) - 1| * ‖ContinuousLinearMap.id ℝ ℝ‖) :=
    ((Real.continuous_exp.comp continuous_neg).sub continuous_const).abs.mul continuous_const
  refine (((by simp : |Real.exp (-0 : ℝ) - 1| * ‖ContinuousLinearMap.id ℝ ℝ‖ = 0) ▸
    hc.continuousAt.tendsto).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [TimeScaleSemigroup.expShiftRealSemigroup_apply_of_nonneg ℝ 1 ht.2, one_mul,
    show Real.exp (-t) • ContinuousLinearMap.id ℝ ℝ - ContinuousLinearMap.id ℝ ℝ =
      (Real.exp (-t) - 1) • ContinuousLinearMap.id ℝ ℝ by ext; simp,
    norm_smul, Real.norm_eq_abs]

private lemma continuous_exp_neg_sub (s : ℝ) : Continuous (fun t : ℝ ↦ Real.exp (-(s - t))) :=
  Real.continuous_exp.comp (continuous_const.sub continuous_id).neg

private lemma intervalIntegral_exp_neg_sub (s : ℝ) :
    (∫ t in 0..s, Real.exp (-(s - t))) = 1 - Real.exp (-s) := by
  have hderiv : ∀ x ∈ Set.uIcc 0 s,
      HasDerivAt (fun t ↦ Real.exp (-(s - t))) (Real.exp (-(s - x))) x := fun x _ ↦ by
    simpa using ((hasDerivAt_const x s).sub (hasDerivAt_id x)).neg.exp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_exp_neg_sub s).intervalIntegrable 0 s)]
  simp

private lemma isAlmostAutomorphic_const_real (c : ℝ) :
    IsAlmostAutomorphic TimeScale.real (fun _ : ℝ ↦ c) := by
  rw [isAlmostAutomorphic_iff]
  exact ⟨TimeScale.isRdContinuous_const _ c, fun _ _ ↦ ⟨id, fun _ ↦ c, strictMono_id,
    fun _ _ ↦ tendsto_const_nhds, fun _ _ ↦ tendsto_const_nhds⟩⟩

private lemma isRdContinuous2_3_const (c : ℝ) :
    IsRdContinuous2_3 TimeScale.real (fun _ _ _ : ℝ ↦ c) := by
  rw [isRdContinuous2_3_iff]
  exact ⟨fun _ _ _ _ ↦ continuous_const, fun _ ↦ continuous_isRdContinuous2 _ continuous_const⟩

private lemma isAsymptoticallyAlmostAutomorphic3_of_const_time_real (f : ℝ → ℝ → ℝ)
    (hf : Continuous (Function.uncurry f)) :
    IsAsymptoticallyAlmostAutomorphic3 TimeScale.real (fun (_ : ℝ) x y ↦ f x y) := by
  rw [isAsymptoticallyAlmostAutomorphic3_def]
  refine ⟨fun _ x y ↦ f x y, fun _ _ _ ↦ 0, ?_, ?_, fun _ _ _ _ _ ↦ by simp⟩
  · rw [isAlmostAutomorphic3_iff, isRdContinuous3_iff]
    exact ⟨⟨fun _ _ ↦ hf, fun _ _ ↦ TimeScale.isRdContinuous_const _ _⟩, fun _ _ ↦ ⟨id,
      fun _ x y ↦ f x y, strictMono_id, fun _ _ _ _ ↦ tendsto_const_nhds,
      fun _ _ _ _ ↦ tendsto_const_nhds⟩⟩
  · rw [isCrdZero3_def]; intro _; rw [isRdContinuous3_iff]
    exact ⟨⟨fun _ _ ↦ continuous_const, fun _ _ ↦ TimeScale.isRdContinuous_const _ 0⟩,
      fun _ _ ↦ by simpa using tendsto_const_nhds⟩

private lemma isAsymptoticallyAlmostAutomorphic_zero_real :
    IsAsymptoticallyAlmostAutomorphic TimeScale.real (fun _ : ℝ ↦ (0 : ℝ)) := by
  rw [isAsymptoticallyAlmostAutomorphic_iff]
  refine ⟨fun _ ↦ 0, fun _ ↦ 0, isAlmostAutomorphic_const_real 0, ?_, fun _ _ _ ↦ by simp⟩
  rw [isCrdZero_iff]; intro _
  exact ⟨TimeScale.isRdContinuous_const _ 0, by simpa using tendsto_const_nhds⟩

private lemma hasH2'_of_isBiAlmostAutomorphic3_const_y {H : ℝ → ℝ → ℝ → ℝ}
    (hJ : IsBiAlmostAutomorphic3 TimeScale.real H)
    (hconst : ∀ t s y₁ y₂ : ℝ, H t s y₁ = H t s y₂) :
    HasH2' TimeScale.real H (fun _ ↦ 0) := by
  rw [hasH2'_iff]
  refine ⟨⟨H, fun _ _ _ ↦ 0, hJ, ?_, fun _ _ _ _ _ _ _ ↦ by simp,
      fun _ ↦ ⟨fun _ _ ↦ integrableOn_zero, by simpa using tendsto_const_nhds⟩⟩,
    isAlmostAutomorphic_const_real 0, fun _ _ ↦ le_rfl, fun _ _ ↦ integrableOn_zero,
    fun t _ s _ y₁ y₂ ↦ by simp [hconst t s y₁ y₂]⟩
  rw [isCrdZero2_3_def]; intro _; rw [isRdContinuous2_3_iff]
  exact ⟨⟨fun _ _ _ _ ↦ continuous_const, fun _ ↦ continuous_isRdContinuous2 _ continuous_const⟩,
    fun _ ↦ by simpa using tendsto_const_nhds⟩

private lemma hasH2'_const_real (c : ℝ) :
    HasH2' TimeScale.real (fun _ _ _ : ℝ ↦ c) (fun _ ↦ 0) := by
  refine hasH2'_of_isBiAlmostAutomorphic3_const_y ?_ (fun _ _ _ _ ↦ rfl)
  rw [isBiAlmostAutomorphic3_iff]
  exact ⟨isRdContinuous2_3_const c, fun _ _ ↦ ⟨id, fun _ _ _ ↦ c, strictMono_id,
    fun _ _ _ _ ↦ (tendsto_const_nhds (x := c)).tendstoUniformly_const,
    fun _ _ _ _ ↦ (tendsto_const_nhds (x := c)).tendstoUniformly_const⟩⟩

private lemma exists_bound_of_isAlmostAutomorphic_real {g : ℝ → ℝ}
    (hg : IsAlmostAutomorphic TimeScale.real g) : ∃ C : ℝ, ∀ t : ℝ, |g t| ≤ C := by
  by_contra hnb; push Not at hnb
  choose s hs using fun n : ℕ ↦ hnb n
  rw [isAlmostAutomorphic_iff] at hg
  obtain ⟨ψ, gbar, hψ, hlim, _⟩ := hg.2 s (fun _ ↦ by rw [translationPeriods_real]; trivial)
  have h0 : Tendsto (fun n ↦ |g (s (ψ n))|) atTop (𝓝 |gbar 0|) := by
    simpa [zero_add, Real.norm_eq_abs] using (hlim 0 (TimeScale.mem_real 0)).norm
  obtain ⟨N, hN⟩ := (Metric.tendsto_nhds.mp h0 1 one_pos).exists_forall_of_atTop
  obtain ⟨k, hk⟩ := exists_nat_gt (|gbar 0| + 1)
  have hkψ : (k : ℝ) ≤ (ψ (max N k) : ℝ) :=
    Nat.cast_le.mpr ((le_max_right N k).trans (hψ.id_le _))
  have hdist := hN (max N k) (le_max_left N k)
  rw [Real.dist_eq, abs_sub_lt_iff] at hdist
  linarith [hs (ψ (max N k)), hdist.2]

private lemma exists_bound_ge_of_isAsymptoticallyAlmostAutomorphic_real {f : ℝ → ℝ}
    (hf : IsAsymptoticallyAlmostAutomorphic TimeScale.real f) :
    ∃ R M : ℝ, 0 ≤ M ∧ ∀ s : ℝ, M ≤ s → |f s| ≤ R := by
  rw [isAsymptoticallyAlmostAutomorphic_iff] at hf
  rcases hf with ⟨g, φ, hg, hφ, hfg⟩
  obtain ⟨C, hC⟩ := exists_bound_of_isAlmostAutomorphic_real hg
  rw [isCrdZero_iff] at hφ
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (Filter.eventually_inf_principal.mp
    (Metric.tendsto_nhds.mp (hφ ⟨0, TimeScale.mem_real 0, le_rfl⟩).2 1 one_pos))
  refine ⟨C + 1, max 0 M₀, le_max_left 0 M₀, fun s hs ↦ ?_⟩
  have hs0 : 0 ≤ s := (le_max_left 0 M₀).trans hs
  rw [hfg s (TimeScale.mem_real s) hs0]
  have hφs : |φ s| < 1 := by
    simpa [Real.dist_eq, Real.norm_eq_abs] using
      hM₀ s ((le_max_right 0 M₀).trans hs) ⟨TimeScale.mem_real s, hs0⟩
  exact (abs_add_le _ _).trans (by linarith [hC s])

/-- Any Lipschitz bound `L_H` satisfying `(H2')` on `TimeScale.real` must vanish identically. -/
theorem eq_zero_of_hasH2'_real {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {H : ℝ → ℝ → Y → Y} {L_H : ℝ → ℝ} (hH : HasH2' TimeScale.real H L_H) (t₀ : ℝ) :
    L_H t₀ = 0 := by
  rw [hasH2'_iff] at hH
  rcases hH with ⟨_, hAA, hnn, hint, _⟩
  have hnn' : ∀ t : ℝ, 0 ≤ L_H t := fun t ↦ hnn t (TimeScale.mem_real t)
  have hint0 : IntegrableOn L_H (Set.Iio 0) volume := by
    simpa [tsIio_real, TimeScale.deltaMeasure_real] using hint 0 (TimeScale.mem_real 0)
  obtain ⟨C, hC⟩ := exists_bound_of_isAlmostAutomorphic_real hAA
  rw [isAlmostAutomorphic_iff] at hAA
  have hcont : Continuous L_H := continuous_of_isRdContinuous_real hAA.1
  by_contra hne
  have ht₀_pos : 0 < L_H t₀ := lt_of_le_of_ne (hnn' t₀) (Ne.symm hne)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := t₀))
    (L_H t₀ / 2) (half_pos ht₀_pos)
  obtain ⟨φ, Lbar, hφ, hfwd, hbwd⟩ :=
    hAA.2 (fun n : ℕ ↦ -(n : ℝ)) (fun _ ↦ by rw [translationPeriods_real]; trivial)
  have hLbar_nn : ∀ t : ℝ, 0 ≤ Lbar t := fun t ↦
    ge_of_tendsto (hfwd t (TimeScale.mem_real t)) (Filter.Eventually.of_forall fun _ ↦ hnn' _)
  have hLbar_bdd : ∀ t : ℝ, ‖Lbar t‖ ≤ C := fun t ↦ by
    rw [Real.norm_eq_abs]
    exact le_of_tendsto (hfwd t (TimeScale.mem_real t)).abs
      (Filter.Eventually.of_forall fun _ ↦ hC _)
  have hLbar_meas : Measurable Lbar := measurable_of_tendsto_metrizable
    (fun _ ↦ (hcont.comp (continuous_id.add continuous_const)).measurable)
    (tendsto_pi_nhds.mpr fun t ↦ hfwd t (TimeScale.mem_real t))
  have hnull_on_Ioo : ∀ R : ℕ, volume (Set.Ioo (-(R : ℝ)) R ∩ {t : ℝ | Lbar t ≠ 0}) = 0 := by
    intro R
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ C) (Set.Ioo (-(R : ℝ)) R) volume :=
      integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)
    have hLbar_int : IntegrableOn Lbar (Set.Ioo (-(R : ℝ)) R) volume :=
      hconst_int.mono' hLbar_meas.aestronglyMeasurable (Filter.Eventually.of_forall hLbar_bdd)
    have hlim_Lbar : Tendsto (fun n ↦ ∫ t in Set.Ioo (-(R : ℝ)) R, L_H (t + -(φ n : ℝ))) atTop
          (𝓝 (∫ t in Set.Ioo (-(R : ℝ)) R, Lbar t)) :=
      MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C)
        (Filter.Eventually.of_forall fun _ ↦
          (hcont.comp (continuous_id.add continuous_const)).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun _ ↦ Filter.Eventually.of_forall fun _ ↦ hC _)
        hconst_int (Filter.Eventually.of_forall fun t ↦ hfwd t (TimeScale.mem_real t))
    have hdom_int : Tendsto
        (fun n ↦ ∫ u in Set.Iio 0, Set.indicator (Set.Iio ((R : ℝ) - (φ n : ℝ))) L_H u)
        atTop (𝓝 0) := by
      have hdom := MeasureTheory.tendsto_integral_filter_of_dominated_convergence L_H
        (Filter.Eventually.of_forall fun _ ↦
          (hcont.stronglyMeasurable.indicator measurableSet_Iio).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun n ↦ Filter.Eventually.of_forall fun u ↦ by
          by_cases hu : u < (R : ℝ) - (φ n : ℝ)
          · rw [Set.indicator_of_mem (Set.mem_Iio.mpr hu), Real.norm_of_nonneg (hnn' u)]
          · rw [Set.indicator_of_notMem (by simpa [Set.mem_Iio] using hu), norm_zero]
            exact hnn' u)
        hint0 (Filter.Eventually.of_forall fun u ↦ by
          obtain ⟨N, hN⟩ := exists_nat_gt ((R : ℝ) - u)
          refine tendsto_const_nhds.congr' ((Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩).mono
            fun n hn ↦ (Set.indicator_of_notMem (by simpa [Set.mem_Iio] using hn) L_H).symm)
          have hle : (N : ℝ) ≤ (φ n : ℝ) := by exact_mod_cast hn.trans (hφ.id_le n)
          linarith)
      simpa using hdom
    have hle_ev : ∀ᶠ n in atTop,
        ∫ t in Set.Ioo (-(R : ℝ)) R, L_H (t + -(φ n : ℝ)) ≤
          ∫ u in Set.Iio 0, Set.indicator (Set.Iio ((R : ℝ) - (φ n : ℝ))) L_H u := by
      refine Filter.eventually_atTop.mpr ⟨R, fun n hn ↦ ?_⟩
      have hφR : (R : ℝ) ≤ (φ n : ℝ) := by exact_mod_cast hn.trans (hφ.id_le n)
      have hshift : ∫ t in Set.Ioo (-(R : ℝ)) R, L_H (t + -(φ n : ℝ)) =
          ∫ u in Set.Ioo (-(R : ℝ) - (φ n : ℝ)) ((R : ℝ) - (φ n : ℝ)), L_H u := by
        rw [← MeasureTheory.integral_indicator measurableSet_Ioo,
          ← MeasureTheory.integral_indicator measurableSet_Ioo,
          show (Set.Ioo (-(R : ℝ)) R).indicator (fun x ↦ L_H (x + -(φ n : ℝ))) =
            fun t ↦ (Set.Ioo (-(R : ℝ) - (φ n : ℝ)) ((R : ℝ) - (φ n : ℝ))).indicator L_H
              (t + -(φ n : ℝ)) from funext fun t ↦ by
            by_cases ht : t ∈ Set.Ioo (-(R : ℝ)) R
            · rw [Set.indicator_of_mem ht, Set.indicator_of_mem (Set.mem_Ioo.mpr
                ⟨by linarith [ht.1], by linarith [ht.2]⟩)]
            · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem
                (fun hm ↦ ht (Set.mem_Ioo.mpr ⟨by linarith [hm.1], by linarith [hm.2]⟩))],
          MeasureTheory.integral_add_right_eq_self]
      have hint_sub : IntegrableOn L_H (Set.Iio ((R : ℝ) - (φ n : ℝ))) volume :=
        hint0.mono_set fun _ hu ↦ Set.mem_Iio.mpr (by linarith [Set.mem_Iio.mp hu])
      have heq_int : ∫ u in Set.Iio 0, Set.indicator (Set.Iio ((R : ℝ) - (φ n : ℝ))) L_H u =
          ∫ u in Set.Iio ((R : ℝ) - (φ n : ℝ)), L_H u := by
        rw [← MeasureTheory.integral_indicator measurableSet_Iio,
          ← MeasureTheory.integral_indicator measurableSet_Iio]
        congr 1; ext u; simp only [Set.indicator, Set.mem_Iio]; split_ifs <;> first | rfl | linarith
      rw [hshift, heq_int]
      exact MeasureTheory.setIntegral_mono_set hint_sub (Filter.Eventually.of_forall hnn')
        (Filter.Eventually.of_forall fun _ (hu : _ ∈ Set.Ioo _ _) ↦ Set.mem_Iio.mpr hu.2)
    have hlim_zero : Tendsto
        (fun n ↦ ∫ t in Set.Ioo (-(R : ℝ)) R, L_H (t + -(φ n : ℝ))) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom_int
        (Filter.Eventually.of_forall fun _ ↦
          MeasureTheory.setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ hnn' _) hle_ev
    have hae : ∀ᵐ t ∂volume, t ∈ Set.Ioo (-(R : ℝ)) R → Lbar t = 0 :=
      (MeasureTheory.ae_restrict_iff' measurableSet_Ioo).mp
        ((MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
          (Filter.Eventually.of_forall hLbar_nn) hLbar_int).mp
          (tendsto_nhds_unique hlim_Lbar hlim_zero))
    refine measure_mono_null ?_ (ae_iff.mp hae)
    exact fun _ ht h ↦ ht.2 (h ht.1)
  have hnull_all : volume {t : ℝ | Lbar t ≠ 0} = 0 := by
    rw [show {t : ℝ | Lbar t ≠ 0} = ⋃ R : ℕ, (Set.Ioo (-(R : ℝ)) R ∩ {t : ℝ | Lbar t ≠ 0}) by
      ext t; refine ⟨fun ht ↦ ?_, fun ht ↦ let ⟨_, h⟩ := Set.mem_iUnion.mp ht; h.2⟩
      obtain ⟨R, hR⟩ := exists_nat_gt |t|; exact Set.mem_iUnion.mpr ⟨R, ⟨abs_lt.mp hR, ht⟩⟩]
    exact MeasureTheory.measure_iUnion_null hnull_on_Ioo
  have hnull_shifts : volume (⋃ n : ℕ, {t : ℝ | Lbar (t - -(φ n : ℝ)) ≠ 0}) = 0 := by
    refine MeasureTheory.measure_iUnion_null fun n ↦ ?_
    rw [show {t : ℝ | Lbar (t - -(φ n : ℝ)) ≠ 0} =
        (fun t ↦ t + (φ n : ℝ)) ⁻¹' (Lbar ⁻¹' ({0} : Set ℝ)ᶜ) by ext t; simp [sub_neg_eq_add],
      (MeasureTheory.measurePreserving_add_right volume (φ n : ℝ)).measure_preimage
        (hLbar_meas (measurableSet_singleton 0).compl).nullMeasurableSet]
    exact hnull_all
  obtain ⟨t, ht_Ioo, ht_nmem⟩ : ∃ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ),
      t ∉ ⋃ n : ℕ, {t : ℝ | Lbar (t - -(φ n : ℝ)) ≠ 0} := by
    by_contra hsub; push Not at hsub
    exact (by rw [Real.volume_Ioo, ne_eq, ENNReal.ofReal_eq_zero]; linarith :
      volume (Set.Ioo (t₀ - δ) (t₀ + δ)) ≠ 0) (measure_mono_null hsub hnull_shifts)
  have hLt0 : L_H t = 0 := tendsto_nhds_unique (hbwd t (TimeScale.mem_real t))
    (tendsto_const_nhds.congr fun n ↦ Eq.symm (by
      by_contra hne0; exact ht_nmem (Set.mem_iUnion.mpr ⟨n, hne0⟩)))
  have hclose := hδ (x := t) (by rw [Real.dist_eq, abs_sub_lt_iff]; exact ⟨by linarith [ht_Ioo.2],
    by linarith [ht_Ioo.1]⟩)
  rw [Real.dist_eq, hLt0, zero_sub, abs_neg, abs_of_pos ht₀_pos] at hclose; linarith

/-! ### 2. Counterexample to the Main Theorem and Joint Non-Vacuity Witness -/

private noncomputable def hLogSin (z : ℝ) : ℝ := Real.sin (Real.log (z ^ 2 + 1))

private noncomputable def hLogSinDeriv (z : ℝ) : ℝ :=
  Real.cos (Real.log (z ^ 2 + 1)) * ((2 * z) / (z ^ 2 + 1))

private lemma continuous_hLogSin : Continuous hLogSin :=
  Real.continuous_sin.comp <| Continuous.log (by fun_prop) fun _ ↦ by positivity

private lemma continuous_hLogSinDeriv : Continuous hLogSinDeriv := by
  unfold hLogSinDeriv; fun_prop (disch := intros; positivity)

private lemma hasDerivAt_hLogSin (z : ℝ) : HasDerivAt hLogSin (hLogSinDeriv z) z := by
  have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2 + 1) (2 * z) z := by
    simpa using (hasDerivAt_pow 2 z).add_const 1
  exact (hsq.log (by positivity : z ^ 2 + 1 ≠ 0)).sin

private lemma abs_hLogSinDeriv_le_one (z : ℝ) : |hLogSinDeriv z| ≤ 1 := by
  rw [hLogSinDeriv, abs_mul, abs_div]
  have hden : 0 < z ^ 2 + 1 := by positivity
  have hnum : |2 * z| ≤ |z ^ 2 + 1| := by
    rw [abs_of_pos hden, abs_mul, abs_two]; nlinarith [sq_nonneg (|z| - 1), sq_abs z]
  exact (mul_le_mul (Real.abs_cos_le_one _) ((div_le_one (abs_pos.mpr hden.ne')).mpr hnum)
    (by positivity) zero_le_one).trans_eq (mul_one 1)

private lemma abs_hLogSin_sub_le (z₁ z₂ : ℝ) : |hLogSin z₁ - hLogSin z₂| ≤ |z₁ - z₂| := by
  have hderiv : ∀ x ∈ (Set.univ : Set ℝ), ‖deriv hLogSin x‖ ≤ (1 : ℝ) := fun x _ ↦ by
    rw [(hasDerivAt_hLogSin x).deriv, Real.norm_eq_abs]; exact abs_hLogSinDeriv_le_one x
  simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le (f := hLogSin)
    (s := Set.univ) (fun x _ ↦ (hasDerivAt_hLogSin x).differentiableAt) hderiv
    convex_univ (Set.mem_univ z₂) (Set.mem_univ z₁)

private noncomputable def mainF (_ _ z : ℝ) : ℝ := 1 + (1 / 10 : ℝ) * hLogSin z
private noncomputable def mainH (_ _ _ : ℝ) : ℝ := 1

private lemma hasH1'_mainF : HasH1' TimeScale.real mainF (fun _ ↦ 1 / 5) := by
  rw [hasH1'_iff]
  refine ⟨isAsymptoticallyAlmostAutomorphic3_of_const_time_real
      (fun _ z ↦ 1 + (1 / 10 : ℝ) * hLogSin z)
      (continuous_const.add (continuous_const.mul (continuous_hLogSin.comp continuous_snd))),
    isAlmostAutomorphic_const_real _, fun _ _ ↦ by norm_num, fun _ _ x₁ x₂ z₁ z₂ ↦ ?_⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, mainF, mainF,
    show (1 + (1 / 10 : ℝ) * hLogSin z₁) - (1 + (1 / 10 : ℝ) * hLogSin z₂) =
      (1 / 10 : ℝ) * (hLogSin z₁ - hLogSin z₂) by ring, abs_mul, abs_of_pos (by norm_num)]
  exact (mul_le_mul_of_nonneg_left (abs_hLogSin_sub_le z₁ z₂) (by norm_num)).trans
    (by nlinarith [abs_nonneg (x₁ - x₂), abs_nonneg (z₁ - z₂)])

private lemma isRdContinuous3_mainF : IsRdContinuous3 TimeScale.real mainF := by
  rw [isRdContinuous3_iff]
  exact ⟨fun _ _ ↦ continuous_const.add (continuous_const.mul (continuous_hLogSin.comp
    continuous_snd)), fun _ _ ↦ TimeScale.isRdContinuous_const _ _⟩

private lemma mainF_norm_le (s z : ℝ) : ‖mainF s 0 z‖ ≤ (11 / 10 : ℝ) := by
  rw [Real.norm_eq_abs, mainF]
  have h1 : |hLogSin z| ≤ 1 := Real.abs_sin_le_one _
  exact (abs_add_le _ _).trans (by rw [abs_one, abs_mul, abs_of_pos (by norm_num)]; linarith)

private lemma isF0BoundedOn_mainF (S : Set ℝ) : IsF0BoundedOn S mainF := by
  rw [isF0BoundedOn_iff]; exact ⟨11 / 10, by rintro _ ⟨s, _, z, rfl⟩; exact mainF_norm_le s z⟩

private lemma supF0On_mainF_le (S : Set ℝ) (hS : S.Nonempty) :
    supF0On S mainF ≤ (11 / 10 : ℝ) := by
  rw [supF0On_def]; obtain ⟨s, hs⟩ := hS
  exact csSup_le ⟨‖mainF s 0 0‖, s, hs, 0, rfl⟩
    (by rintro _ ⟨s, _, z, rfl⟩; exact mainF_norm_le s z)

private lemma supF0On_mainF_pos (S : Set ℝ) (h0 : (0 : ℝ) ∈ S) : 0 < supF0On S mainF := by
  have hval : ‖mainF 0 0 0‖ = 1 := by simp [mainF, hLogSin]
  linarith [hval ▸ norm_F0_le_supF0On (isF0BoundedOn_mainF S) h0 (0 : ℝ)]

private lemma hasH4'_real_const_aux {F : ℝ → ℝ → ℝ → ℝ} (c : ℝ)
    (hbdd : IsF0BoundedOn (tsIci TimeScale.real 0) F)
    {r M_bound : ℝ} (hr : 0 < r) (hsup : supF0On (tsIci TimeScale.real 0) F ≤ M_bound)
    (hineq : M_bound < r - r * c) :
    HasH4' TimeScale.real 1 1 F (fun _ ↦ c) (fun _ ↦ 0) := by
  rw [hasH4'_iff]
  have hne : (tsIci TimeScale.real 0).Nonempty := ⟨0, mem_tsIci.mpr ⟨le_rfl, TimeScale.mem_real 0⟩⟩
  have hmu_set : TimeScale.real.mu '' (TimeScale.real : Set ℝ) = {0} := by
    rw [show TimeScale.real.mu = fun _ ↦ (0 : ℝ) from funext TimeScale.real_mu]
    exact Set.Nonempty.image_const ⟨0, TimeScale.mem_real 0⟩ 0
  have hlf_set : (fun _ : ℝ ↦ c) '' tsIci TimeScale.real 0 = {c} := hne.image_const c
  have hlh1_set : lh1 TimeScale.real (fun _ ↦ 0) '' tsIci TimeScale.real 0 = {0} := by
    rw [show lh1 TimeScale.real (fun _ ↦ 0) = fun _ ↦ 0 from funext fun s ↦ by rw [lh1_def]; simp]
    exact hne.image_const 0
  refine ⟨by rw [hmu_set]; exact bddAbove_singleton, by rw [hlf_set]; exact bddAbove_singleton,
    by rw [hlh1_set]; exact bddAbove_singleton, hbdd, r, hr, ?_⟩
  rw [supMu_def, hmu_set, csSup_singleton, supOnNonneg_def, hlf_set, csSup_singleton,
    supLH1_def, supOnNonneg_def, hlh1_set, csSup_singleton]
  nlinarith

private lemma hasH4'_mainF : HasH4' TimeScale.real 1 1 mainF (fun _ ↦ 1 / 5) (fun _ ↦ 0) :=
  hasH4'_real_const_aux (1 / 5) (isF0BoundedOn_mainF _) (r := 2) (by norm_num)
    (supF0On_mainF_le _ ⟨0, mem_tsIci.mpr ⟨le_rfl, TimeScale.mem_real 0⟩⟩) (by norm_num)

/-- **Joint standing-hypothesis non-vacuity witness**: all time-scale, semigroup, `(H1')`, `(H2')`,
`(H4')`, `0 < M_F < ∞`, and nontriviality hypotheses are jointly inhabited on `TimeScale.real`. -/
theorem exists_joint_standing_hypotheses_witness :
    ∃ (𝕋 : TimeScale) (T : TimeScaleSemigroup 𝕋 ℝ) (M α : ℝ)
      (F : ℝ → ℝ → ℝ → ℝ) (H : ℝ → ℝ → ℝ → ℝ) (L_F L_H : ℝ → ℝ) (s₀ : ℝ),
      (0 : ℝ) ∈ 𝕋 ∧ Nontrivial 𝕋 ∧ IsSymmetricTimeScale 𝕋 ∧ IsSemigroupTimeScale 𝕋 ∧
      IsTranslationInvariant 𝕋 ∧ s₀ ∈ 𝕋 ∧ T.HasExpStability M α ∧
      T.IsUniformlyContinuous ∧ T.IsContraction ∧
      HasH1' 𝕋 F L_F ∧ HasH2' 𝕋 H L_H ∧ HasH4' 𝕋 M α F L_F L_H ∧
      IsRdContinuous3 𝕋 F ∧ IsRdContinuous2_3 𝕋 H ∧
      IsF0BoundedOn (𝕋 : Set ℝ) F ∧ 0 < supF0On (𝕋 : Set ℝ) F ∧
      IsF0BoundedOn (tsIci 𝕋 0) F ∧ 0 < supF0On (tsIci 𝕋 0) F ∧
      (∃ s ∈ 𝕋, L_F s ≠ 0) ∧
      (∃ s ∈ 𝕋, ∃ t ∈ 𝕋, ∃ y : ℝ, H s t y ≠ 0) ∧
      (∃ s ∈ 𝕋, ∃ x z : ℝ, F s x z ≠ 0) :=
  ⟨TimeScale.real, TimeScaleSemigroup.expShiftRealSemigroup ℝ 1, 1, 1, mainF, mainH,
    (fun _ ↦ 1 / 5), (fun _ ↦ 0), 0, TimeScale.mem_real 0, nontrivial_real,
    isSymmetricTimeScale_real, isSemigroupTimeScale_real, isTranslationInvariant_real,
    TimeScale.mem_real 0, TimeScaleSemigroup.expShiftRealSemigroup_hasExpStability ℝ one_pos,
    expShift_isUniformlyContinuous, expShift_isContraction, hasH1'_mainF, hasH2'_const_real 1,
    hasH4'_mainF, isRdContinuous3_mainF, isRdContinuous2_3_const 1,
    isF0BoundedOn_mainF (TimeScale.real : Set ℝ), supF0On_mainF_pos _ (TimeScale.mem_real 0),
    isF0BoundedOn_mainF (tsIci TimeScale.real 0),
    supF0On_mainF_pos _ (mem_tsIci.mpr ⟨le_rfl, TimeScale.mem_real 0⟩),
    ⟨0, TimeScale.mem_real 0, by norm_num⟩,
    ⟨0, TimeScale.mem_real 0, 0, TimeScale.mem_real 0, 0, one_ne_zero⟩,
    ⟨0, TimeScale.mem_real 0, 0, 0, by simp [mainF, hLogSin]⟩⟩

private lemma main_mild_formula {y₀ : ℝ} {y : BoundedRdContinuous TimeScale.real ℝ}
    (hy : IsMildSolution (TimeScaleSemigroup.expShiftRealSemigroup ℝ 1) mainF mainH 0 y₀ y)
    {s : ℝ} (hs : 0 ≤ s) :
    y ⟨s, TimeScale.mem_real s⟩ = Real.exp (-s) * y₀ + (1 - Real.exp (-s)) +
      (1 / 10 : ℝ) * (hLogSin s - Real.exp (-s) * ∫ t in 0..s, Real.exp t * hLogSinDeriv t) := by
  rw [isMildSolution_iff] at hy
  have hms := hy s (TimeScale.mem_real s) hs
  rw [TimeScale.real.extendZero_of_mem _ (TimeScale.mem_real s), sub_zero,
    expShift1_nonneg_apply hs y₀] at hms
  have hint_eq :
      (∫ t in TimeScale.real.Ico 0 s,
        TimeScaleSemigroup.expShiftRealSemigroup ℝ 1 (s - TimeScale.real.sigma t)
          (mainF t (TimeScale.real.extendZero y t)
            (∫ τ in TimeScale.real.Ico 0 t,
              mainH t τ (TimeScale.real.extendZero y τ) ∂TimeScale.real.deltaMeasure))
        ∂TimeScale.real.deltaMeasure) =
      ∫ t in 0..s, Real.exp (-(s - t)) * (1 + (1 / 10 : ℝ) * hLogSin t) := by
    simp_rw [ico_real, TimeScale.deltaMeasure_real]
    rw [MeasureTheory.integral_Ico_eq_integral_Ioo, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hs]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht ↦ ?_)
    rw [Set.uIoc_of_le hs] at ht
    have hinner : (∫ τ in Set.Ico 0 t, mainH t τ (TimeScale.real.extendZero y τ)) = t := by
      rw [MeasureTheory.integral_Ico_eq_integral_Ioo, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le ht.1.le]
      simp [mainH]
    rw [expShift1_sigma_apply ht.2, hinner, mainF]
  have hsplit : (∫ t in 0..s, Real.exp (-(s - t)) * (1 + (1 / 10 : ℝ) * hLogSin t)) =
      (∫ t in 0..s, Real.exp (-(s - t))) +
        (1 / 10 : ℝ) * Real.exp (-s) * (∫ t in 0..s, Real.exp t * hLogSin t) := by
    have hi1 : IntervalIntegrable (fun t ↦ Real.exp (-(s - t))) volume 0 s :=
      (continuous_exp_neg_sub s).intervalIntegrable 0 s
    have hi2 : IntervalIntegrable
        (fun t ↦ Real.exp (-(s - t)) * ((1 / 10 : ℝ) * hLogSin t)) volume 0 s :=
      ((continuous_exp_neg_sub s).mul (continuous_const.mul continuous_hLogSin)).intervalIntegrable
        0 s
    rw [show (fun t ↦ Real.exp (-(s - t)) * (1 + (1 / 10 : ℝ) * hLogSin t)) =
        fun t ↦ Real.exp (-(s - t)) + Real.exp (-(s - t)) * ((1 / 10 : ℝ) * hLogSin t) by
        ext t; ring, intervalIntegral.integral_add hi1 hi2,
      show (fun t ↦ Real.exp (-(s - t)) * ((1 / 10 : ℝ) * hLogSin t)) =
        fun t ↦ ((1 / 10 : ℝ) * Real.exp (-s)) * (Real.exp t * hLogSin t) by
        ext t; rw [show -(s - t) = -s + t by ring, Real.exp_add]; ring,
      intervalIntegral.integral_const_mul]
  have hibp : ∫ t in 0..s, Real.exp t * hLogSin t =
      Real.exp s * hLogSin s - ∫ t in 0..s, Real.exp t * hLogSinDeriv t := by
    have hint1 : IntervalIntegrable (fun t ↦ Real.exp t * hLogSin t) volume 0 s :=
      (Real.continuous_exp.mul continuous_hLogSin).intervalIntegrable 0 s
    have hint2 : IntervalIntegrable (fun t ↦ Real.exp t * hLogSinDeriv t) volume 0 s :=
      (Real.continuous_exp.mul continuous_hLogSinDeriv).intervalIntegrable 0 s
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦
      (Real.hasDerivAt_exp x).fun_mul (hasDerivAt_hLogSin x)) (hint1.add hint2)
    rw [intervalIntegral.integral_add hint1 hint2] at hftc
    have h0 : Real.exp 0 * hLogSin 0 = 0 := by simp [hLogSin]
    linarith
  rw [hms, hint_eq, hsplit, intervalIntegral_exp_neg_sub s, hibp]
  have hexp_mul : Real.exp (-s) * Real.exp s = 1 := by rw [← Real.exp_add]; simp
  linear_combination (1 / 10 : ℝ) * hLogSin s * hexp_mul

private lemma main_mild_remainder_tendsto {y₀ : ℝ}
    {y : BoundedRdContinuous TimeScale.real ℝ}
    (hy : IsMildSolution (TimeScaleSemigroup.expShiftRealSemigroup ℝ 1) mainF mainH 0 y₀ y) :
    Tendsto (fun s : ℝ ↦ y ⟨s, TimeScale.mem_real s⟩ - (1 + (1 / 10 : ℝ) * hLogSin s))
      atTop (𝓝 0) := by
  have hc_cont : Continuous (fun t ↦ Real.exp t * hLogSinDeriv t) :=
    Real.continuous_exp.mul continuous_hLogSinDeriv
  have hint_bd : ∀ s : ℝ, 2 ≤ s →
      |Real.exp (-s) * ∫ t in 0..s, Real.exp t * hLogSinDeriv t| ≤ 12 / s := by
    intro s hs2
    have hsplit : ∫ t in 0..s, Real.exp t * hLogSinDeriv t =
        (∫ t in 0..(s / 2), Real.exp t * hLogSinDeriv t) +
          (∫ t in (s / 2)..s, Real.exp t * hLogSinDeriv t) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hc_cont.intervalIntegrable 0 (s / 2)) (hc_cont.intervalIntegrable (s / 2) s)).symm
    have h1 : |∫ t in 0..(s / 2), Real.exp t * hLogSinDeriv t| ≤ (s / 2) * Real.exp (s / 2) := by
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun t ↦ Real.exp t * hLogSinDeriv t) (a := (0 : ℝ)) (b := s / 2)
        (C := Real.exp (s / 2)) fun t ht ↦ by
        rw [Set.uIoc_of_le (by linarith)] at ht
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos t)]
        exact (mul_le_mul (Real.exp_le_exp.mpr ht.2) (abs_hLogSinDeriv_le_one t)
          (abs_nonneg _) (Real.exp_pos _).le).trans_eq (mul_one _)
      simpa [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ s / 2 by linarith), mul_comm] using hnorm
    have h2 : |∫ t in (s / 2)..s, Real.exp t * hLogSinDeriv t| ≤ (4 / s) * Real.exp s := by
      have hnorm1 : |∫ t in (s / 2)..s, Real.exp t * hLogSinDeriv t| ≤
          ∫ t in (s / 2)..s, ‖Real.exp t * hLogSinDeriv t‖ := by
        rw [← Real.norm_eq_abs]; exact intervalIntegral.norm_integral_le_integral_norm (by linarith)
      have hmono : ∫ t in (s / 2)..s, ‖Real.exp t * hLogSinDeriv t‖ ≤
          ∫ t in (s / 2)..s, (4 / s) * Real.exp t := by
        refine intervalIntegral.integral_mono_on (by linarith)
          (hc_cont.norm.intervalIntegrable (s / 2) s)
          ((continuous_const.mul Real.continuous_exp).intervalIntegrable (s / 2) s) fun t ht ↦ ?_
        have hdt : |hLogSinDeriv t| ≤ 4 / s := by
          have ht0 : 0 < t := by linarith [ht.1]
          rw [hLogSinDeriv, abs_mul, abs_div,
            abs_of_pos (by positivity : 0 < t ^ 2 + 1), abs_of_pos (by linarith : 0 < 2 * t)]
          have hfrac : 2 * t / (t ^ 2 + 1) ≤ 4 / s := calc
            2 * t / (t ^ 2 + 1) ≤ 2 * t / t ^ 2 :=
              div_le_div_of_nonneg_left (by linarith) (sq_pos_of_pos ht0) (by linarith)
            _ = 2 / t := by field_simp
            _ ≤ 2 / (s / 2) := div_le_div_of_nonneg_left zero_le_two (by linarith) ht.1
            _ = 4 / s := by ring
          exact (mul_le_mul (Real.abs_cos_le_one _) hfrac
            (div_nonneg (by linarith) (by positivity)) zero_le_one).trans_eq (one_mul _)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos t), mul_comm (4 / s)]
        exact mul_le_mul_of_nonneg_left hdt (Real.exp_pos t).le
      have hftc : ∫ t in (s / 2)..s, (4 / s) * Real.exp t =
          (4 / s) * (Real.exp s - Real.exp (s / 2)) := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun x _ ↦ Real.hasDerivAt_exp x) (Real.continuous_exp.intervalIntegrable (s / 2) s)]
      exact hnorm1.trans (hmono.trans (hftc ▸ mul_le_mul_of_nonneg_left
        (by linarith [(Real.exp_pos (s / 2)).le]) (by positivity)))
    have hexp_half : (s / 2) * Real.exp (-(s / 2)) ≤ 8 / s := by
      have hsq : (s / 4) ^ 2 ≤ Real.exp (s / 2) := by
        have h1 := sq_le_sq' (by linarith [(Real.exp_pos (s / 4)).le])
          (by linarith [Real.add_one_le_exp (s / 4)] : s / 4 ≤ Real.exp (s / 4))
        rw [pow_two (Real.exp (s / 4)), ← Real.exp_add, show s / 4 + s / 4 = s / 2 by ring] at h1
        exact h1
      have hinv : Real.exp (-(s / 2)) ≤ 16 / s ^ 2 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
        exact (by field_simp; ring : (16 / s ^ 2)⁻¹ = (s / 4) ^ 2).symm ▸ hsq
      exact (mul_le_mul_of_nonneg_left hinv (by linarith)).trans_eq (by field_simp; ring)
    have hmul_half :
        Real.exp (-s) * ((s / 2) * Real.exp (s / 2)) = (s / 2) * Real.exp (-(s / 2)) := by
      rw [mul_comm (s / 2), ← mul_assoc, ← Real.exp_add, show -s + s / 2 = -(s / 2) by ring,
        mul_comm]
    have hmul_s : Real.exp (-s) * ((4 / s) * Real.exp s) = 4 / s := by
      rw [mul_comm (4 / s), ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    rw [abs_mul, abs_of_pos (Real.exp_pos (-s)), hsplit]
    have hsum := mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h1 h2))
      (Real.exp_pos (-s)).le
    rw [mul_add, hmul_half, hmul_s] at hsum
    linarith [show (8 : ℝ) / s + 4 / s = 12 / s by ring]
  have hint_tend :
      Tendsto (fun s : ℝ ↦ Real.exp (-s) * ∫ t in 0..s, Real.exp t * hLogSinDeriv t)
        atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_const_nhds (x := (12 : ℝ))).div_atTop tendsto_id)
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with s hs2
    simpa [Real.norm_eq_abs] using hint_bd s hs2
  have hexp := Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hmain : Tendsto (fun s : ℝ ↦ Real.exp (-s) * y₀ - Real.exp (-s) -
      (1 / 10 : ℝ) * (Real.exp (-s) * ∫ t in 0..s, Real.exp t * hLogSinDeriv t)) atTop (𝓝 0) := by
    simpa using ((hexp.mul_const y₀).sub hexp).sub ((tendsto_const_nhds (x := (1 / 10 : ℝ))).mul
      hint_tend)
  refine hmain.congr' (Filter.eventually_ge_atTop (0 : ℝ) |>.mono fun s hs0 ↦ ?_)
  dsimp only; rw [main_mild_formula hy hs0]; ring

private lemma hLogSin_shift_tendsto {a : ℕ → ℝ} (ha : Tendsto a atTop atTop) (t : ℝ) :
    Tendsto (fun n ↦ |hLogSin (t + a n) - hLogSin (a n)|) atTop (𝓝 0) := by
  have hev : ∀ᶠ n in atTop, |hLogSin (t + a n) - hLogSin (a n)| ≤ (2 / (a n - |t|)) * |t| := by
    refine ((tendsto_atTop.mp ha) (|t| + 1)).mono fun n hn ↦ ?_
    have hlog_deriv : ∀ x : ℝ, HasDerivAt (fun u : ℝ ↦ Real.log (u ^ 2 + 1))
        ((2 * x) / (x ^ 2 + 1)) x := fun x ↦ by
      simpa using ((hasDerivAt_pow 2 x).add_const 1).log (by positivity : x ^ 2 + 1 ≠ 0)
    have hbound : ∀ x ∈ Set.Icc (a n - |t|) (a n + |t|),
        ‖deriv (fun u : ℝ ↦ Real.log (u ^ 2 + 1)) x‖ ≤ 2 / (a n - |t|) := fun x hx ↦ by
      have hx_pos : 0 < x := by linarith [hx.1]
      rw [(hlog_deriv x).deriv, Real.norm_eq_abs, abs_div,
        abs_of_pos (by positivity : 0 < x ^ 2 + 1), abs_mul, abs_two, abs_of_pos hx_pos]
      exact (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by linarith)).trans <| (show 2 * x / x ^ 2 = 2 / x by field_simp).symm ▸
        div_le_div_of_nonneg_left zero_le_two (by linarith) hx.1
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
      (f := fun u : ℝ ↦ Real.log (u ^ 2 + 1)) (s := Set.Icc (a n - |t|) (a n + |t|))
      (x := a n) (y := t + a n) (fun x _ ↦ (hlog_deriv x).differentiableAt) hbound
      (convex_Icc _ _) ⟨by linarith [abs_nonneg t], by linarith [abs_nonneg t]⟩
      ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
    exact (Real.abs_sin_sub_sin_le _ _).trans
      (by simpa [Real.norm_eq_abs, add_sub_cancel_right] using hmvt)
  have hlim_rhs : Tendsto (fun n ↦ (2 / (a n - |t|)) * |t|) atTop (𝓝 0) := by
    simpa [sub_eq_add_neg] using ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop
      (ha.atTop_add (tendsto_const_nhds (x := -|t|)))).mul_const |t|
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs
    (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hev

private noncomputable def logExpSqSeq (θ : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (Real.exp (2 * Real.pi * n + θ) - 1)

private lemma logExpSqSeq_hLogSin {θ : ℝ} (hθ : 0 ≤ θ) (n : ℕ) :
    hLogSin (logExpSqSeq θ n) = Real.sin θ := by
  have hsq : (logExpSqSeq θ n) ^ 2 + 1 = Real.exp (2 * Real.pi * n + θ) := by
    rw [logExpSqSeq, Real.sq_sqrt (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity)))]; ring
  rw [hLogSin, hsq, Real.log_exp,
    show 2 * Real.pi * (n : ℝ) + θ = θ + (n : ℤ) * (2 * Real.pi) by push_cast; ring,
    Real.sin_add_int_mul_two_pi]

private lemma logExpSqSeq_tendsto (θ : ℝ) : Tendsto (logExpSqSeq θ) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp <| (Real.tendsto_exp_atTop.comp
    ((tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)).atTop_add
      tendsto_const_nhds)).atTop_add tendsto_const_nhds

private lemma main_mild_not_aaa {y₀ : ℝ}
    {y : BoundedRdContinuous TimeScale.real ℝ}
    (hy : IsMildSolution (TimeScaleSemigroup.expShiftRealSemigroup ℝ 1) mainF mainH 0 y₀ y) :
    ¬ IsAsymptoticallyAlmostAutomorphic TimeScale.real (TimeScale.real.extendZero y) := by
  intro haaa
  rw [isAsymptoticallyAlmostAutomorphic_iff] at haaa
  rcases haaa with ⟨g, φ, hgAA, hφ0, hy_eq⟩
  rw [isCrdZero_iff] at hφ0; rw [isAlmostAutomorphic_iff] at hgAA
  have hrem := main_mild_remainder_tendsto hy
  have hφ_lim : Tendsto φ atTop (𝓝 0) := by
    have h0 := (hφ0 ⟨0, TimeScale.mem_real 0, le_rfl⟩).2
    rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds] at h0 ⊢
    exact fun ε hε ↦ (Filter.eventually_inf_principal.mp (h0 ε hε) |>.and
      (Filter.eventually_ge_atTop (0 : ℝ))).mono fun s ⟨hs, hs0⟩ ↦ by
      simpa using hs ⟨TimeScale.mem_real s, hs0⟩
  let g₀ : ℝ → ℝ := fun s ↦ 10 * (g s - 1)
  have hg₀_diff : Tendsto (fun s ↦ g₀ s - hLogSin s) atTop (𝓝 0) := by
    have h0_lim : Tendsto (fun s ↦
        10 * ((y ⟨s, TimeScale.mem_real s⟩ - (1 + (1 / 10 : ℝ) * hLogSin s)) - φ s))
        atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (10 : ℝ))).mul (hrem.sub hφ_lim)
    refine h0_lim.congr' (Filter.eventually_ge_atTop (0 : ℝ) |>.mono fun s hs0 ↦ ?_)
    have hy_s := hy_eq s (TimeScale.mem_real s) hs0
    rw [TimeScale.real.extendZero_of_mem _ (TimeScale.mem_real s)] at hy_s
    simp only [g₀]; linarith
  obtain ⟨ψ, gbar, hψ, hfwd, hbwd⟩ :=
    hgAA.2 (logExpSqSeq (Real.pi / 2)) (fun _ ↦ by rw [translationPeriods_real]; trivial)
  have hψ_top : Tendsto (fun n ↦ logExpSqSeq (Real.pi / 2) (ψ n)) atTop atTop :=
    (logExpSqSeq_tendsto (Real.pi / 2)).comp hψ.tendsto_atTop
  have hgbar_const : ∀ t : ℝ, 10 * (gbar t - 1) = 1 := fun t ↦ by
    have hg₀_aa : Tendsto (fun n ↦ g₀ (t + logExpSqSeq (Real.pi / 2) (ψ n))) atTop
        (𝓝 (10 * (gbar t - 1))) :=
      tendsto_const_nhds.mul ((hfwd t (TimeScale.mem_real t)).sub tendsto_const_nhds)
    have hdiff_n := hg₀_diff.comp ((tendsto_const_nhds (x := t)).add_atTop hψ_top)
    have hsin_diff : Tendsto (fun n ↦ hLogSin (t + logExpSqSeq (Real.pi / 2) (ψ n)) - 1)
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine (hLogSin_shift_tendsto hψ_top t).congr fun n ↦ ?_
      rw [logExpSqSeq_hLogSin (by positivity), Real.sin_pi_div_two, Real.norm_eq_abs]
    exact tendsto_nhds_unique hg₀_aa (by
      simpa [sub_add_sub_cancel, add_zero] using (hdiff_n.add hsin_diff).add_const 1)
  have hg_const : ∀ t : ℝ, g t = 11 / 10 := fun t ↦ tendsto_nhds_unique
    (hbwd t (TimeScale.mem_real t)) (tendsto_const_nhds.congr fun n ↦ by
      linarith [hgbar_const (t - logExpSqSeq (Real.pi / 2) (ψ n))])
  have htwo : Tendsto (fun n ↦ g₀ (logExpSqSeq (3 * Real.pi / 2) n) -
      hLogSin (logExpSqSeq (3 * Real.pi / 2) n)) atTop (𝓝 2) :=
    tendsto_const_nhds.congr fun n ↦ by
      have hsin3 : hLogSin (logExpSqSeq (3 * Real.pi / 2) n) = -1 := by
        rw [logExpSqSeq_hLogSin (by positivity),
          show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi]; simp
      simp only [g₀, hg_const _, hsin3]; norm_num
  exact absurd (tendsto_nhds_unique htwo (hg₀_diff.comp (logExpSqSeq_tendsto (3 * Real.pi / 2))))
    (by norm_num)

/-- **Disproof of Main Theorem (existence of an AAA mild solution)** (`main.tex:737–739`): even
under all standing hypotheses, `(H1')–(H4')`, and `0 < M_F < ∞`, an IVP `(3.1)–(3.2)` may fail to
admit any asymptotically almost automorphic mild solution. -/
theorem not_main_theorem_exists :
    ¬ (∀ (𝕋 : TimeScale) (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
        [CompleteSpace Y] (T : TimeScaleSemigroup 𝕋 Y) (M α : ℝ)
        (F : ℝ → Y → Y → Y) (H : ℝ → ℝ → Y → Y) (L_F L_H : ℝ → ℝ) (s₀ : ℝ) (y₀ : Y),
        (0 : ℝ) ∈ 𝕋 → Nontrivial 𝕋 → IsSymmetricTimeScale 𝕋 → IsSemigroupTimeScale 𝕋 →
        IsTranslationInvariant 𝕋 → s₀ ∈ 𝕋 → T.HasExpStability M α →
        T.IsUniformlyContinuous → T.IsContraction →
        HasH1' 𝕋 F L_F → HasH2' 𝕋 H L_H → HasH4' 𝕋 M α F L_F L_H →
        IsRdContinuous3 𝕋 F → IsRdContinuous2_3 𝕋 H →
        IsF0BoundedOn (𝕋 : Set ℝ) F → 0 < supF0On (𝕋 : Set ℝ) F →
        IsF0BoundedOn (tsIci 𝕋 0) F → 0 < supF0On (tsIci 𝕋 0) F →
        ∃ y : BoundedRdContinuous 𝕋 Y,
          IsMildSolution T F H s₀ y₀ y ∧
          IsAsymptoticallyAlmostAutomorphic 𝕋 (𝕋.extendZero y)) := by
  intro hall
  obtain ⟨y, hy_mild, hy_aaa⟩ := hall TimeScale.real ℝ
    (TimeScaleSemigroup.expShiftRealSemigroup ℝ 1) 1 1 mainF mainH (fun _ ↦ 1 / 5) (fun _ ↦ 0)
    0 0 (TimeScale.mem_real 0) nontrivial_real isSymmetricTimeScale_real isSemigroupTimeScale_real
    isTranslationInvariant_real (TimeScale.mem_real 0)
    (TimeScaleSemigroup.expShiftRealSemigroup_hasExpStability ℝ one_pos)
    expShift_isUniformlyContinuous expShift_isContraction hasH1'_mainF (hasH2'_const_real 1)
    hasH4'_mainF isRdContinuous3_mainF (isRdContinuous2_3_const 1)
    (isF0BoundedOn_mainF _) (supF0On_mainF_pos _ (TimeScale.mem_real 0))
    (isF0BoundedOn_mainF _) (supF0On_mainF_pos _ (mem_tsIci.mpr ⟨le_rfl, TimeScale.mem_real 0⟩))
  exact main_mild_not_aaa hy_mild hy_aaa

/-- **Disproof of Main Theorem (`∃!` formulation)** (`main.tex:737–739`). -/
theorem not_main_theorem :
    ¬ (∀ (𝕋 : TimeScale) (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
        [CompleteSpace Y] (T : TimeScaleSemigroup 𝕋 Y) (M α : ℝ)
        (F : ℝ → Y → Y → Y) (H : ℝ → ℝ → Y → Y) (L_F L_H : ℝ → ℝ) (s₀ : ℝ) (y₀ : Y),
        (0 : ℝ) ∈ 𝕋 → Nontrivial 𝕋 → IsSymmetricTimeScale 𝕋 → IsSemigroupTimeScale 𝕋 →
        IsTranslationInvariant 𝕋 → s₀ ∈ 𝕋 → T.HasExpStability M α →
        T.IsUniformlyContinuous → T.IsContraction →
        HasH1' 𝕋 F L_F → HasH2' 𝕋 H L_H → HasH4' 𝕋 M α F L_F L_H →
        IsRdContinuous3 𝕋 F → IsRdContinuous2_3 𝕋 H →
        IsF0BoundedOn (𝕋 : Set ℝ) F → 0 < supF0On (𝕋 : Set ℝ) F →
        IsF0BoundedOn (tsIci 𝕋 0) F → 0 < supF0On (tsIci 𝕋 0) F →
        ∃! y : BoundedRdContinuous 𝕋 Y,
          IsMildSolution T F H s₀ y₀ y ∧
          IsAsymptoticallyAlmostAutomorphic 𝕋 (𝕋.extendZero y)) := by
  intro hall
  apply not_main_theorem_exists
  intro 𝕋 Y _ _ _ T M α F H L_F L_H s₀ y₀ h0 hnt hsym hsemi hinv hs₀ hT huc hcon
    h1 h2 h4 hrf hrh hfb hfp hfbp hfpp
  exact (hall 𝕋 Y T M α F H L_F L_H s₀ y₀ h0 hnt hsym hsemi hinv hs₀ hT huc hcon
    h1 h2 h4 hrf hrh hfb hfp hfbp hfpp).exists

/-! ### 3. Counterexamples to Lemma 3.2 (`main.tex:490–495`) -/

private lemma hasH1'_const_one :
    HasH1' TimeScale.real (fun _ _ _ : ℝ ↦ (1 : ℝ)) (fun _ ↦ 1 / 4) := by
  rw [hasH1'_iff]
  refine ⟨isAsymptoticallyAlmostAutomorphic3_of_const_time_real (fun _ _ ↦ 1) continuous_const,
    isAlmostAutomorphic_const_real _, fun _ _ ↦ by norm_num, fun _ _ x₁ x₂ z₁ z₂ ↦ ?_⟩
  simp only [sub_self, norm_zero]; positivity

private lemma isF0BoundedOn_const_one (S : Set ℝ) :
    IsF0BoundedOn S (fun _ _ _ : ℝ ↦ (1 : ℝ)) := by
  rw [isF0BoundedOn_iff]; exact ⟨1, by rintro _ ⟨_, _, _, rfl⟩; simp⟩

private lemma supF0On_const_one (S : Set ℝ) (hS : S.Nonempty) :
    supF0On S (fun _ _ _ : ℝ ↦ (1 : ℝ)) = 1 := by
  rw [supF0On_def]
  have hset : {r : ℝ | ∃ s ∈ S, ∃ z : ℝ, r = ‖(1 : ℝ)‖} = {1} := by
    ext r; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, norm_one]
    exact ⟨fun ⟨_, _, _, h⟩ ↦ h, fun h ↦ let ⟨s, hs⟩ := hS; ⟨s, hs, 0, h⟩⟩
  rw [hset, csSup_singleton]

private lemma hasH4'_const_one :
    HasH4' TimeScale.real 1 1 (fun _ _ _ : ℝ ↦ (1 : ℝ)) (fun _ ↦ 1 / 4) (fun _ ↦ 0) :=
  hasH4'_real_const_aux (1 / 4) (isF0BoundedOn_const_one _) (r := 2) (by norm_num)
    (by rw [supF0On_const_one _ ⟨0, mem_tsIci.mpr ⟨le_rfl, TimeScale.mem_real 0⟩⟩]) (by norm_num)

private lemma isRdContinuous3_const_one :
    IsRdContinuous3 TimeScale.real (fun _ _ _ : ℝ ↦ (1 : ℝ)) :=
  isRdContinuous3_iff.mpr ⟨fun _ _ ↦ continuous_const, fun _ _ ↦ TimeScale.isRdContinuous_const _ 1⟩

/-- **Disproof of the forward direction of Lemma 3.2** (`main.tex:490–495`):
`y(s) = 1 + e^{-max(s,0)}` is bounded `rd`-continuous and satisfies `(3.1)–(3.2)` for `s₀ = 0`,
`y₀ = 2`, yet fails `(3.8)` at `s = 0`. -/
theorem not_lemma_3_2_forward :
    ¬ (∀ (𝕋 : TimeScale) (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
        [CompleteSpace Y] (T : TimeScaleSemigroup 𝕋 Y) (M α : ℝ)
        (F : ℝ → Y → Y → Y) (H : ℝ → ℝ → Y → Y) (L_F L_H : ℝ → ℝ) (s₀ : ℝ) (y₀ : Y),
        (0 : ℝ) ∈ 𝕋 → Nontrivial 𝕋 → IsSymmetricTimeScale 𝕋 → IsSemigroupTimeScale 𝕋 →
        IsTranslationInvariant 𝕋 → s₀ ∈ 𝕋 → T.HasExpStability M α →
        T.IsUniformlyContinuous → T.IsContraction →
        HasH1' 𝕋 F L_F → HasH2' 𝕋 H L_H → HasH4' 𝕋 M α F L_F L_H →
        IsF0BoundedOn (𝕋 : Set ℝ) F → 0 < supF0On (𝕋 : Set ℝ) F →
        IsRdContinuous3 𝕋 F → IsRdContinuous2_3 𝕋 H →
        ∀ y : BoundedRdContinuous 𝕋 Y,
          IsMildSolution T F H s₀ y₀ y → IsImproperMildSolution T F H y) := by
  intro hall
  let f₂ : ℝ → ℝ := fun s ↦ 1 + Real.exp (-max s 0)
  have hf₂_cont : Continuous f₂ :=
    continuous_const.add (Real.continuous_exp.comp (continuous_id.max continuous_const).neg)
  have hf₂_bdd : ∃ C : ℝ, ∀ t : ℝ, ‖f₂ t‖ ≤ C := ⟨2, fun t ↦ by
    rw [Real.norm_of_nonneg (by positivity)]
    linarith [Real.exp_le_one_iff.mpr (by linarith [le_max_right t 0] : -max t 0 ≤ 0)]⟩
  let y₂ : BoundedRdContinuous TimeScale.real ℝ := brcRealOfContinuous f₂ hf₂_cont hf₂_bdd
  have hmild : IsMildSolution (TimeScaleSemigroup.expShiftRealSemigroup ℝ 1)
      (fun _ _ _ ↦ 1) (fun _ _ _ ↦ 0) 0 2 y₂ := by
    rw [isMildSolution_iff]
    intro s _ hs
    rw [brcRealOfContinuous_extendZero, show f₂ s = 1 + Real.exp (-s) by simp [f₂, max_eq_left hs],
      sub_zero, expShift1_nonneg_apply hs, ico_real, TimeScale.deltaMeasure_real,
      MeasureTheory.integral_Ico_eq_integral_Ioo, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hs]
    have hcongr : ∫ t in 0..s,
        TimeScaleSemigroup.expShiftRealSemigroup ℝ 1 (s - TimeScale.real.sigma t) 1 =
        ∫ t in 0..s, Real.exp (-(s - t)) := by
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht ↦ ?_)
      rw [Set.uIoc_of_le hs] at ht; rw [expShift1_sigma_apply ht.2, mul_one]
    rw [hcongr, intervalIntegral_exp_neg_sub s]; ring
  have himp := hall TimeScale.real ℝ (TimeScaleSemigroup.expShiftRealSemigroup ℝ 1) 1 1
    (fun _ _ _ ↦ 1) (fun _ _ _ ↦ 0) (fun _ ↦ 1 / 4) (fun _ ↦ 0) 0 2
    (TimeScale.mem_real 0) nontrivial_real isSymmetricTimeScale_real isSemigroupTimeScale_real
    isTranslationInvariant_real (TimeScale.mem_real 0)
    (TimeScaleSemigroup.expShiftRealSemigroup_hasExpStability ℝ one_pos)
    expShift_isUniformlyContinuous expShift_isContraction hasH1'_const_one (hasH2'_const_real 0)
    hasH4'_const_one (isF0BoundedOn_const_one _)
    (by rw [supF0On_const_one _ ⟨0, TimeScale.mem_real 0⟩]; norm_num)
    isRdContinuous3_const_one (isRdContinuous2_3_const 0) y₂ hmild
  rw [isImproperMildSolution_iff] at himp
  have h0 := (himp 0 (TimeScale.mem_real 0)).2
  dsimp only [y₂] at h0; rw [brcRealOfContinuous_extendZero] at h0
  simp_rw [tsIio_real, TimeScale.deltaMeasure_real] at h0
  have hcongr0 : ∫ t in Set.Iio 0,
      TimeScaleSemigroup.expShiftRealSemigroup ℝ 1 (0 - TimeScale.real.sigma t) 1 =
      ∫ t in Set.Iio (0 : ℝ), Real.exp t := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Iio fun t ht ↦ ?_
    rw [expShift1_sigma_apply (Set.mem_Iio.mp ht).le, mul_one, zero_sub, neg_neg]
  rw [hcongr0, ← MeasureTheory.integral_Iic_eq_integral_Iio, integral_exp_Iic 0] at h0
  dsimp only [f₂] at h0; simp at h0

/-- **Disproof of Lemma 3.2 (literal equivalence)** (`main.tex:490–495`): immediate from
`not_lemma_3_2_forward`. -/
theorem not_lemma_3_2 :
    ¬ (∀ (𝕋 : TimeScale) (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
        [CompleteSpace Y] (T : TimeScaleSemigroup 𝕋 Y) (M α : ℝ)
        (F : ℝ → Y → Y → Y) (H : ℝ → ℝ → Y → Y) (L_F L_H : ℝ → ℝ) (s₀ : ℝ) (y₀ : Y),
        (0 : ℝ) ∈ 𝕋 → Nontrivial 𝕋 → IsSymmetricTimeScale 𝕋 → IsSemigroupTimeScale 𝕋 →
        IsTranslationInvariant 𝕋 → s₀ ∈ 𝕋 → T.HasExpStability M α →
        T.IsUniformlyContinuous → T.IsContraction →
        HasH1' 𝕋 F L_F → HasH2' 𝕋 H L_H → HasH4' 𝕋 M α F L_F L_H →
        IsF0BoundedOn (𝕋 : Set ℝ) F → 0 < supF0On (𝕋 : Set ℝ) F →
        IsRdContinuous3 𝕋 F → IsRdContinuous2_3 𝕋 H →
        ∀ y : BoundedRdContinuous 𝕋 Y,
          IsMildSolution T F H s₀ y₀ y ↔ IsImproperMildSolution T F H y) := by
  intro hall; apply not_lemma_3_2_forward
  intro 𝕋 Y _ _ _ T M α F H L_F L_H s₀ y₀ h0 hnt hsym hsemi hinv hs₀ hT huc hcon
    h1 h2 h4 hfb hfp hrf hrh y
  exact (hall 𝕋 Y T M α F H L_F L_H s₀ y₀ h0 hnt hsym hsemi hinv hs₀ hT huc hcon
    h1 h2 h4 hfb hfp hrf hrh y).mp

/-! ### 4. Counterexamples to Propositions 3.6 and 7 (`main.tex:652–654, 678–681`) -/

private noncomputable def prop36J (s τ _ : ℝ) : ℝ :=
  (Real.sin (Real.pi * s)) ^ 2 * Real.exp (- |s - τ| * (Real.sin (Real.pi * s)) ^ 2)

private lemma prop36J_isBiAlmostAutomorphic3 :
    IsBiAlmostAutomorphic3 TimeScale.real prop36J := by
  rw [isBiAlmostAutomorphic3_iff]
  refine ⟨isRdContinuous2_3_iff.mpr ⟨fun _ _ _ _ ↦ continuous_const,
    fun _ ↦ continuous_isRdContinuous2 _ (by unfold prop36J; fun_prop)⟩, fun s _ ↦ ?_⟩
  let r : ℕ → ℝ := fun n ↦ 2 * Int.fract (s n / 2)
  have hcomp : IsCompact (Set.Icc (0 : ℝ) 2) := CompactIccSpace.isCompact_Icc
  obtain ⟨r₀, _, φ, hφ, hlim⟩ := hcomp.tendsto_subseq (x := r) fun n ↦
    ⟨by linarith [Int.fract_nonneg (s n / 2)], by linarith [Int.fract_lt_one (s n / 2)]⟩
  have hdecomp (n) : s (φ n) = 2 * (⌊s (φ n) / 2⌋ : ℝ) + r (φ n) := by
    linarith [Int.floor_add_fract (s (φ n) / 2)]
  have hsin2 (z : ℝ) (k : ℤ) : Real.sin (Real.pi * (z + 2 * k)) = Real.sin (Real.pi * z) := by
    rw [show Real.pi * (z + 2 * k) = Real.pi * z + k * (2 * Real.pi) by ring]; simp
  let Jtilde : ℝ → ℝ → ℝ → ℝ := fun u v _ ↦ (Real.sin (Real.pi * (u + r₀))) ^ 2 *
    Real.exp (- |u - v| * (Real.sin (Real.pi * (u + r₀))) ^ 2)
  refine ⟨φ, Jtilde, hφ, fun u _ v _ ↦ ?_, fun u _ v _ ↦ ?_⟩
  · let f : ℝ → ℝ := fun x ↦ (Real.sin (Real.pi * (u + x))) ^ 2 *
      Real.exp (- |u - v| * (Real.sin (Real.pi * (u + x))) ^ 2)
    have heq : (fun n y ↦ prop36J (u + s (φ n)) (v + s (φ n)) y) =
        fun n (_ : ℝ) ↦ f (r (φ n)) := by
      ext n _
      have hsin : Real.sin (Real.pi * (u + s (φ n))) = Real.sin (Real.pi * (u + r (φ n))) := by
        rw [hdecomp n, show u + (2 * (⌊s (φ n) / 2⌋ : ℝ) + r (φ n)) =
          (u + r (φ n)) + 2 * (⌊s (φ n) / 2⌋ : ℤ) by ring, hsin2]
      simp only [prop36J, f, hsin, show u + s (φ n) - (v + s (φ n)) = u - v by ring]
    rw [heq]; exact ((by dsimp only [f]; fun_prop : Continuous f).continuousAt.tendsto.comp
      hlim).tendstoUniformly_const
  · let f : ℝ → ℝ := fun x ↦ (Real.sin (Real.pi * (u - x + r₀))) ^ 2 *
      Real.exp (- |u - v| * (Real.sin (Real.pi * (u - x + r₀))) ^ 2)
    have heq : (fun n y ↦ Jtilde (u - s (φ n)) (v - s (φ n)) y) =
        fun n (_ : ℝ) ↦ f (r (φ n)) := by
      ext n _
      have hsin : Real.sin (Real.pi * (u - s (φ n) + r₀)) =
          Real.sin (Real.pi * (u - r (φ n) + r₀)) := by
        rw [hdecomp n, show u - (2 * (⌊s (φ n) / 2⌋ : ℝ) + r (φ n)) + r₀ =
          (u - r (φ n) + r₀) + 2 * ((-⌊s (φ n) / 2⌋ : ℤ) : ℝ) by push_cast; ring, hsin2]
      simp only [Jtilde, f, hsin, show u - s (φ n) - (v - s (φ n)) = u - v by ring]
    have hval : prop36J u v = fun _ ↦ f r₀ := by ext _; simp only [prop36J, f, sub_add_cancel]
    rw [heq, hval]; exact ((by dsimp only [f]; fun_prop : Continuous f).continuousAt.tendsto.comp
      hlim).tendstoUniformly_const

private lemma prop36J_eq_of_lt {s τ : ℝ} (hτ : τ < s) :
    prop36J s τ 0 = (Real.sin (Real.pi * s)) ^ 2 * Real.exp (-(s * (Real.sin (Real.pi * s)) ^ 2)) *
      Real.exp ((Real.sin (Real.pi * s)) ^ 2 * τ) := by
  rw [prop36J, abs_of_nonneg (sub_nonneg.mpr hτ.le),
    show -(s - τ) * (Real.sin (Real.pi * s)) ^ 2 =
      -(s * (Real.sin (Real.pi * s)) ^ 2) + (Real.sin (Real.pi * s)) ^ 2 * τ by ring, Real.exp_add]
  ring

private lemma prop36J_integrable (s : ℝ) :
    IntegrableOn (fun τ ↦ prop36J s τ 0) (tsIio TimeScale.real s) TimeScale.real.deltaMeasure := by
  rw [tsIio_real, TimeScale.deltaMeasure_real]
  by_cases hsin : Real.sin (Real.pi * s) = 0
  · exact integrableOn_zero.congr_fun (fun _ _ ↦ by simp [prop36J, hsin]) measurableSet_Iio
  · let a : ℝ := (Real.sin (Real.pi * s)) ^ 2
    exact IntegrableOn.congr_fun
      (((integrableOn_exp_mul_Iic (sq_pos_of_ne_zero hsin) s).mono_set
        Set.Iio_subset_Iic_self).const_mul (a * Real.exp (-(s * a))))
      (fun τ hτ ↦ (prop36J_eq_of_lt (Set.mem_Iio.mp hτ)).symm) measurableSet_Iio

private lemma prop36J_integral_of_sin_eq_zero {s : ℝ} (hsin : Real.sin (Real.pi * s) = 0) :
    (∫ τ in tsIio TimeScale.real s, prop36J s τ 0 ∂TimeScale.real.deltaMeasure) = 0 := by
  rw [tsIio_real, TimeScale.deltaMeasure_real]
  exact MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun _ _ ↦ by simp [prop36J, hsin]

private lemma prop36J_integral_of_sin_ne_zero {s : ℝ} (hsin : Real.sin (Real.pi * s) ≠ 0) :
    (∫ τ in tsIio TimeScale.real s, prop36J s τ 0 ∂TimeScale.real.deltaMeasure) = 1 := by
  let a : ℝ := (Real.sin (Real.pi * s)) ^ 2
  have ha : 0 < a := sq_pos_of_ne_zero hsin
  rw [tsIio_real, TimeScale.deltaMeasure_real,
    MeasureTheory.setIntegral_congr_fun measurableSet_Iio fun τ hτ ↦
      prop36J_eq_of_lt (Set.mem_Iio.mp hτ),
    MeasureTheory.integral_const_mul, ← MeasureTheory.integral_Iic_eq_integral_Iio,
    integral_exp_mul_Iic ha s, show a * Real.exp (-(s * a)) * (Real.exp (a * s) / a) =
      (a / a) * (Real.exp (-(s * a)) * Real.exp (a * s)) by ring,
    div_self ha.ne', ← Real.exp_add, show -(s * a) + a * s = 0 by ring, Real.exp_zero, mul_one]

/-- **Disproof of Proposition 3.6** (`main.tex:652–654`): `prop36J` is `bAA`, satisfies `(H2')`,
and is `deltaMeasure`-integrable on `(-∞, s)` against `y ≡ 0 ∈ AA`, yet `Φ(s) = 1_{ℝ \ ℤ}(s)` is
discontinuous at `0` and hence not almost automorphic. -/
theorem not_prop_3_6 :
    ¬ (∀ (𝕋 : TimeScale) (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
        [CompleteSpace Y] (J : ℝ → ℝ → Y → Y) (L_H : ℝ → ℝ) (y : ℝ → Y),
        (0 : ℝ) ∈ 𝕋 → Nontrivial 𝕋 → IsSymmetricTimeScale 𝕋 → IsSemigroupTimeScale 𝕋 →
        IsTranslationInvariant 𝕋 →
        IsBiAlmostAutomorphic3 𝕋 J → HasH2' 𝕋 J L_H → IsAlmostAutomorphic 𝕋 y →
        (∀ s ∈ 𝕋, IntegrableOn (fun τ ↦ J s τ (y τ)) (tsIio 𝕋 s) 𝕋.deltaMeasure) →
        IsAlmostAutomorphic 𝕋 (fun s ↦ ∫ τ in tsIio 𝕋 s, J s τ (y τ) ∂𝕋.deltaMeasure)) := by
  intro hall
  have hΦ_aa := hall TimeScale.real ℝ prop36J (fun _ ↦ 0) (fun _ ↦ 0)
    (TimeScale.mem_real 0) nontrivial_real isSymmetricTimeScale_real isSemigroupTimeScale_real
    isTranslationInvariant_real prop36J_isBiAlmostAutomorphic3
    (hasH2'_of_isBiAlmostAutomorphic3_const_y prop36J_isBiAlmostAutomorphic3 (fun _ _ _ _ ↦ rfl))
    (isAlmostAutomorphic_const_real 0) (fun s _ ↦ prop36J_integrable s)
  rw [isAlmostAutomorphic_iff] at hΦ_aa
  have hcont : Continuous (fun s ↦ ∫ τ in tsIio TimeScale.real s, prop36J s τ 0
      ∂TimeScale.real.deltaMeasure) := continuous_of_isRdContinuous_real hΦ_aa.1
  let seq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  have hseq_lim : Tendsto seq atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hval_seq : ∀ n : ℕ,
      (∫ τ in tsIio TimeScale.real (seq n), prop36J (seq n) τ 0 ∂TimeScale.real.deltaMeasure) =
        1 := fun n ↦ prop36J_integral_of_sin_ne_zero (Real.sin_pos_of_pos_of_lt_pi
    (mul_pos Real.pi_pos (by positivity))
    (mul_lt_of_lt_one_right Real.pi_pos (by rw [div_lt_one (by positivity)]; linarith))).ne'
  have h1 := (hcont.continuousAt.tendsto.comp hseq_lim).congr hval_seq
  rw [prop36J_integral_of_sin_eq_zero (by simp)] at h1
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1)

/-- **Disproof of Proposition 7** (`main.tex:678–681`): with `H = prop36J` and `y ≡ 0`, all
hypotheses `(H2')` and `bAAA` hold, yet `Φ = 1_{ℝ \ ℤ}` is discontinuous at `1 ∈ [0, ∞)` and hence
not asymptotically almost automorphic. -/
theorem not_prop_7 :
    ¬ (∀ (𝕋 : TimeScale) (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
        [CompleteSpace Y] (H : ℝ → ℝ → Y → Y) (L_H : ℝ → ℝ) (y : ℝ → Y),
        (0 : ℝ) ∈ 𝕋 → Nontrivial 𝕋 → IsSymmetricTimeScale 𝕋 → IsSemigroupTimeScale 𝕋 →
        IsTranslationInvariant 𝕋 →
        IsBiAsymptoticallyAlmostAutomorphic3 𝕋 H → HasH2' 𝕋 H L_H →
        IsRdContinuous2_3 𝕋 H → IsAsymptoticallyAlmostAutomorphic 𝕋 y →
        (∀ s ∈ 𝕋, IntegrableOn (fun τ ↦ H s τ (y τ)) (tsIio 𝕋 s) 𝕋.deltaMeasure) →
        IsAsymptoticallyAlmostAutomorphic 𝕋
          (fun s ↦ ∫ τ in tsIio 𝕋 s, H s τ (y τ) ∂𝕋.deltaMeasure)) := by
  intro hall
  have hH2 := hasH2'_of_isBiAlmostAutomorphic3_const_y prop36J_isBiAlmostAutomorphic3
    (fun _ _ _ _ ↦ rfl)
  have hJ := prop36J_isBiAlmostAutomorphic3; rw [isBiAlmostAutomorphic3_iff] at hJ
  have hΦ_aaa := hall TimeScale.real ℝ prop36J (fun _ ↦ 0) (fun _ ↦ 0)
    (TimeScale.mem_real 0) nontrivial_real isSymmetricTimeScale_real isSemigroupTimeScale_real
    isTranslationInvariant_real hH2.isBiAsymptoticallyAlmostAutomorphic3 hH2 hJ.1
    isAsymptoticallyAlmostAutomorphic_zero_real (fun s _ ↦ prop36J_integrable s)
  rw [isAsymptoticallyAlmostAutomorphic_iff] at hΦ_aaa
  rcases hΦ_aaa with ⟨g, φ, hg, hφ, hdecomp⟩
  rw [isAlmostAutomorphic_iff] at hg; rw [isCrdZero_iff] at hφ
  have hsum_cont : ContinuousAt (fun s : ℝ ↦ g s + φ s) 1 :=
    (continuous_of_isRdContinuous_real hg.1).continuousAt.add
      (continuousAt_one_of_isRdContinuous_nonneg_real (hφ ⟨0, TimeScale.mem_real 0, le_rfl⟩).1)
  let seq : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hseq_nn : ∀ n : ℕ, 0 ≤ seq n := fun n ↦
    sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith))
  have hseq_lim : Tendsto seq atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))
  have hval_seq : ∀ n : ℕ, g (seq n) + φ (seq n) = 1 := fun n ↦ by
    rw [← hdecomp (seq n) (TimeScale.mem_real (seq n)) (hseq_nn n)]
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    have hlt1 : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    refine prop36J_integral_of_sin_ne_zero (Real.sin_pos_of_pos_of_lt_pi
      (mul_pos Real.pi_pos (by dsimp [seq]; linarith))
      (mul_lt_of_lt_one_right Real.pi_pos (by dsimp [seq]; linarith))).ne'
  have h1 := (hsum_cont.tendsto.comp hseq_lim).congr hval_seq
  rw [← hdecomp 1 (TimeScale.mem_real 1) zero_le_one,
    prop36J_integral_of_sin_eq_zero (by simp)] at h1
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1)

/-! ### 5. Counterexample to Proposition 8 (`main.tex:724–726`) -/

private noncomputable def prop8G (t : ℝ) : ℝ :=
  2 + Real.cos (2 * Real.pi * t) + Real.cos (2 * Real.pi * Real.sqrt 2 * t)

private noncomputable def prop8H (t τ _ : ℝ) : ℝ := Real.exp (- |t - τ| * prop8G t)

private lemma continuous_prop8G : Continuous prop8G := by unfold prop8G; fun_prop

private lemma prop8G_pos (t : ℝ) : 0 < prop8G t := by
  have h1 := Real.neg_one_le_cos (2 * Real.pi * t)
  have h2 := Real.neg_one_le_cos (2 * Real.pi * Real.sqrt 2 * t)
  refine lt_of_le_of_ne (by unfold prop8G; linarith) fun heq ↦ ?_
  obtain ⟨k, hk⟩ := Real.cos_eq_neg_one_iff.mp (by unfold prop8G at heq; linarith :
    Real.cos (2 * Real.pi * t) = -1)
  obtain ⟨m, hm⟩ := Real.cos_eq_neg_one_iff.mp (by unfold prop8G at heq; linarith :
    Real.cos (2 * Real.pi * Real.sqrt 2 * t) = -1)
  have ht1 : 2 * t = 2 * (k : ℝ) + 1 := mul_left_cancel₀ Real.pi_ne_zero (by linarith)
  have ht2 : 2 * Real.sqrt 2 * t = 2 * (m : ℝ) + 1 := mul_left_cancel₀ Real.pi_ne_zero (by linarith)
  have hk0 : 2 * (k : ℝ) + 1 ≠ 0 := by exact_mod_cast (by omega : 2 * k + 1 ≠ 0)
  exact irrational_sqrt_two ⟨(2 * m + 1 : ℤ) / (2 * k + 1 : ℤ), by
    push_cast; rw [div_eq_iff hk0, ← ht1, ← ht2]; ring⟩

private lemma prop8G_cos_sq_lb (x : ℝ) :
    ∃ p : ℤ, (∃ m : ℤ, p = 2 * m + 1) ∧
      |2 * x - (p : ℝ)| ≤ |Real.cos (Real.pi * x)| ∧ |(p : ℝ)| ≤ 2 * |x| + 1 := by
  let n : ℤ := ⌊x⌋; let r : ℝ := Int.fract x; let p : ℤ := 2 * n + 1
  have hr0 : 0 ≤ r := Int.fract_nonneg x; have hr1 : r < 1 := Int.fract_lt_one x
  have hx : (n : ℝ) + r = x := Int.floor_add_fract x
  have hcos_abs : |Real.cos (Real.pi * x)| = |Real.cos (Real.pi * r)| := by
    have h2 : Real.cos (2 * (Real.pi * x)) = Real.cos (2 * (Real.pi * r)) := by
      rw [show 2 * (Real.pi * x) = 2 * (Real.pi * r) + (n : ℝ) * (2 * Real.pi) by
        rw [← hx]; ring, Real.cos_add_int_mul_two_pi]
    rw [Real.cos_two_mul, Real.cos_two_mul] at h2
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq_eq_abs,
      show (Real.cos (Real.pi * x)) ^ 2 = (Real.cos (Real.pi * r)) ^ 2 by linarith]
  have h12 : |1 / 2 - r| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hsin_eq : |Real.cos (Real.pi * r)| = Real.sin (Real.pi * |1 / 2 - r|) := by
    rw [← Real.sin_pi_div_two_sub, show Real.pi / 2 - Real.pi * r = Real.pi * (1 / 2 - r) by ring]
    rcases abs_cases (1 / 2 - r) with ⟨habs, h0⟩ | ⟨habs, h0⟩
    · rw [habs]; exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
        (mul_nonneg Real.pi_pos.le h0) (by nlinarith [Real.pi_pos, h12]))
    · rw [habs, show Real.pi * (1 / 2 - r) = -(Real.pi * -(1 / 2 - r)) by ring,
        Real.sin_neg, abs_neg]
      exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
        (mul_nonneg Real.pi_pos.le (by linarith)) (by nlinarith [Real.pi_pos]))
  have hmule : 2 * |1 / 2 - r| ≤ Real.sin (Real.pi * |1 / 2 - r|) := by
    have hsin := Real.mul_le_sin (mul_nonneg Real.pi_pos.le (abs_nonneg (1 / 2 - r)))
      (by nlinarith [Real.pi_pos, h12])
    have heq : 2 / Real.pi * (Real.pi * |1 / 2 - r|) = 2 * |1 / 2 - r| := by
      field_simp [Real.pi_ne_zero]
    linarith
  have hdiff : 2 * |1 / 2 - r| = |2 * x - (p : ℝ)| := by
    rw [abs_sub_comm (2 * x) (p : ℝ),
      show (p : ℝ) - 2 * x = 2 * (1 / 2 - r) by dsimp [p]; rw [← hx]; push_cast; ring,
      abs_mul, abs_two]
  refine ⟨p, ⟨n, rfl⟩, by linarith, ?_⟩
  have hp_diff : |(p : ℝ) - 2 * x| ≤ 1 := by rw [abs_sub_comm, ← hdiff]; linarith
  have hp_bd := abs_add_le (2 * x) ((p : ℝ) - 2 * x)
  rw [add_sub_cancel, abs_mul, abs_two] at hp_bd; linarith

private lemma prop8G_poly_lb (t : ℝ) : 1 / (144 * (|t| + 1) ^ 2) ≤ prop8G t := by
  obtain ⟨p, -, hp1, hp2⟩ := prop8G_cos_sq_lb t
  obtain ⟨q, ⟨m, rfl⟩, hq1, hq2⟩ := prop8G_cos_sq_lb (Real.sqrt 2 * t)
  have hsqrt2_lt : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hodd : (2 * p ^ 2 - (2 * m + 1) ^ 2 : ℤ) ≠ 0 := by
    rw [show 2 * p ^ 2 - (2 * m + 1) ^ 2 = 2 * (p ^ 2 - 2 * m ^ 2 - 2 * m) - 1 by ring]; omega
  let q' : ℤ := 2 * m + 1
  have hge1 : (1 : ℝ) ≤ |2 * (p : ℝ) ^ 2 - (q' : ℝ) ^ 2| := by exact_mod_cast Int.one_le_abs hodd
  have hfac : 2 * (p : ℝ) ^ 2 - (q' : ℝ) ^ 2 =
      (Real.sqrt 2 * p - q') * (Real.sqrt 2 * p + q') := by
    have : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_le_two; nlinarith
  have hsum_bd : |Real.sqrt 2 * p + q'| ≤ 6 * (|t| + 1) := by
    have htri : |Real.sqrt 2 * p + q'| ≤ Real.sqrt 2 * |(p : ℝ)| + |(q' : ℝ)| := by
      simpa [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] using abs_add_le (Real.sqrt 2 * p) q'
    have hbd2 : Real.sqrt 2 * |(p : ℝ)| + |(q' : ℝ)| ≤
        (3 / 2) * (2 * |t| + 1) + (2 * |Real.sqrt 2 * t| + 1) :=
      add_le_add (mul_le_mul hsqrt2_lt.le hp2 (abs_nonneg _) (by norm_num)) hq2
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at hbd2; nlinarith [abs_nonneg t]
  have hdiff_lb : 1 / (6 * (|t| + 1)) ≤ |Real.sqrt 2 * p - q'| := by
    rw [div_le_iff₀ (by positivity)]
    exact hge1.trans ((by rw [hfac, abs_mul] : |2 * (p : ℝ) ^ 2 - (q' : ℝ) ^ 2| =
      |Real.sqrt 2 * p - q'| * |Real.sqrt 2 * p + q'|) ▸
      mul_le_mul_of_nonneg_left hsum_bd (abs_nonneg _))
  have hdiff_ub : |Real.sqrt 2 * p - q'| ≤
      2 * |Real.cos (Real.pi * t)| + |Real.cos (Real.pi * Real.sqrt 2 * t)| := by
    have htri : |Real.sqrt 2 * p - q'| ≤
        Real.sqrt 2 * |2 * t - (p : ℝ)| + |2 * (Real.sqrt 2 * t) - q'| := by
      rw [show Real.sqrt 2 * p - q' =
        Real.sqrt 2 * ((p : ℝ) - 2 * t) + (2 * (Real.sqrt 2 * t) - q') by ring]
      refine (abs_add_le _ _).trans_eq ?_
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2), abs_sub_comm (p : ℝ) (2 * t)]
    rw [mul_assoc Real.pi (Real.sqrt 2) t]
    exact htri.trans (add_le_add
      (mul_le_mul (hsqrt2_lt.le.trans (by norm_num)) hp1 (abs_nonneg _) zero_le_two) hq1)
  have hsq_lb : 1 / (36 * (|t| + 1) ^ 2) ≤
      (2 * |Real.cos (Real.pi * t)| + |Real.cos (Real.pi * Real.sqrt 2 * t)|) ^ 2 :=
    (by field_simp; ring : (1 / (6 * (|t| + 1))) ^ 2 = 1 / (36 * (|t| + 1) ^ 2)) ▸
      sq_le_sq' (by linarith [div_pos one_pos (by positivity : 0 < 6 * (|t| + 1))])
        (hdiff_lb.trans hdiff_ub)
  have hsq_ub : (2 * |Real.cos (Real.pi * t)| + |Real.cos (Real.pi * Real.sqrt 2 * t)|) ^ 2 ≤
      4 * prop8G t := by
    have hg_eq : prop8G t =
        2 * (Real.cos (Real.pi * t)) ^ 2 + 2 * (Real.cos (Real.pi * Real.sqrt 2 * t)) ^ 2 := by
      unfold prop8G
      rw [show 2 * Real.pi * t = 2 * (Real.pi * t) by ring,
        show 2 * Real.pi * Real.sqrt 2 * t = 2 * (Real.pi * Real.sqrt 2 * t) by ring,
        Real.cos_two_mul, Real.cos_two_mul]; ring
    rw [hg_eq]
    nlinarith [sq_nonneg (|Real.cos (Real.pi * t)| - |Real.cos (Real.pi * Real.sqrt 2 * t)|),
      sq_abs (Real.cos (Real.pi * t)), sq_abs (Real.cos (Real.pi * Real.sqrt 2 * t))]
  linarith [hsq_lb.trans hsq_ub,
    (by field_simp; ring : 1 / (36 * (|t| + 1) ^ 2) = 4 * (1 / (144 * (|t| + 1) ^ 2)))]

private lemma prop8H_isBiAlmostAutomorphic3 :
    IsBiAlmostAutomorphic3 TimeScale.real prop8H := by
  rw [isBiAlmostAutomorphic3_iff]
  refine ⟨?_, fun s _ ↦ ?_⟩
  · rw [isRdContinuous2_3_iff]
    refine ⟨fun _ _ _ _ ↦ continuous_const, fun _ ↦ continuous_isRdContinuous2 _ ?_⟩
    unfold prop8H
    exact Real.continuous_exp.comp
      (((continuous_fst.sub continuous_snd).abs.neg).mul (continuous_prop8G.comp continuous_fst))
  let r : ℕ → ℝ × ℝ := fun n ↦ (Int.fract (s n), Int.fract (Real.sqrt 2 * s n))
  have hcomp : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    CompactIccSpace.isCompact_Icc.prod CompactIccSpace.isCompact_Icc
  obtain ⟨⟨a, b⟩, _, φ, hφ, hlim⟩ := hcomp.tendsto_subseq (x := r) fun n ↦
    ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩
  have hs1 (n) : s (φ n) = (⌊s (φ n)⌋ : ℝ) + (r (φ n)).1 := (Int.floor_add_fract _).symm
  have hs2 (n) : Real.sqrt 2 * s (φ n) = (⌊Real.sqrt 2 * s (φ n)⌋ : ℝ) + (r (φ n)).2 :=
    (Int.floor_add_fract _).symm
  have hcos2 (x : ℝ) (k : ℤ) : Real.cos (2 * Real.pi * (x + k)) = Real.cos (2 * Real.pi * x) := by
    rw [show 2 * Real.pi * (x + k) = 2 * Real.pi * x + k * (2 * Real.pi) by ring]; simp
  let gbar : ℝ → ℝ := fun u ↦ 2 + Real.cos (2 * Real.pi * (u + a)) +
    Real.cos (2 * Real.pi * (Real.sqrt 2 * u + b))
  let Htilde : ℝ → ℝ → ℝ → ℝ := fun u v _ ↦ Real.exp (- |u - v| * gbar u)
  refine ⟨φ, Htilde, hφ, fun u _ v _ ↦ ?_, fun u _ v _ ↦ ?_⟩
  · let f : ℝ × ℝ → ℝ := fun p ↦ Real.exp (- |u - v| * (2 + Real.cos (2 * Real.pi * (u + p.1)) +
      Real.cos (2 * Real.pi * (Real.sqrt 2 * u + p.2))))
    have heq : (fun n y ↦ prop8H (u + s (φ n)) (v + s (φ n)) y) =
        fun n (_ : ℝ) ↦ f (r (φ n)) := by
      ext n _
      have hc1 : Real.cos (2 * Real.pi * (u + s (φ n))) =
          Real.cos (2 * Real.pi * (u + (r (φ n)).1)) := by
        rw [hs1 n, show u + ((⌊s (φ n)⌋ : ℝ) + (r (φ n)).1) =
          (u + (r (φ n)).1) + (⌊s (φ n)⌋ : ℤ) by ring, hcos2]
      have hc2 : Real.cos (2 * Real.pi * Real.sqrt 2 * (u + s (φ n))) =
          Real.cos (2 * Real.pi * (Real.sqrt 2 * u + (r (φ n)).2)) := by
        rw [show 2 * Real.pi * Real.sqrt 2 * (u + s (φ n)) =
          2 * Real.pi * (Real.sqrt 2 * u + Real.sqrt 2 * s (φ n)) by ring, hs2 n,
          show Real.sqrt 2 * u + ((⌊Real.sqrt 2 * s (φ n)⌋ : ℝ) + (r (φ n)).2) =
          (Real.sqrt 2 * u + (r (φ n)).2) + (⌊Real.sqrt 2 * s (φ n)⌋ : ℤ) by ring, hcos2]
      simp only [prop8H, prop8G, f, hc1, hc2, show u + s (φ n) - (v + s (φ n)) = u - v by ring]
    rw [heq]; exact ((by dsimp only [f]; fun_prop : Continuous f).continuousAt.tendsto.comp
      hlim).tendstoUniformly_const
  · let f : ℝ × ℝ → ℝ := fun p ↦ Real.exp (- |u - v| *
      (2 + Real.cos (2 * Real.pi * (u - p.1 + a)) +
        Real.cos (2 * Real.pi * (Real.sqrt 2 * u + b - p.2))))
    have heq : (fun n y ↦ Htilde (u - s (φ n)) (v - s (φ n)) y) =
        fun n (_ : ℝ) ↦ f (r (φ n)) := by
      ext n _
      have hc1 : Real.cos (2 * Real.pi * (u - s (φ n) + a)) =
          Real.cos (2 * Real.pi * (u - (r (φ n)).1 + a)) := by
        rw [hs1 n, show u - ((⌊s (φ n)⌋ : ℝ) + (r (φ n)).1) + a =
          (u - (r (φ n)).1 + a) + ((-⌊s (φ n)⌋ : ℤ) : ℝ) by push_cast; ring, hcos2]
      have hc2 : Real.cos (2 * Real.pi * (Real.sqrt 2 * (u - s (φ n)) + b)) =
          Real.cos (2 * Real.pi * (Real.sqrt 2 * u + b - (r (φ n)).2)) := by
        rw [show Real.sqrt 2 * (u - s (φ n)) + b = Real.sqrt 2 * u + b - Real.sqrt 2 * s (φ n) by
          ring, hs2 n, show Real.sqrt 2 * u + b - ((⌊Real.sqrt 2 * s (φ n)⌋ : ℝ) + (r (φ n)).2) =
          (Real.sqrt 2 * u + b - (r (φ n)).2) + ((-⌊Real.sqrt 2 * s (φ n)⌋ : ℤ) : ℝ) by
          push_cast; ring, hcos2]
      simp only [Htilde, gbar, f, hc1, hc2, show u - s (φ n) - (v - s (φ n)) = u - v by ring]
    have hval : prop8H u v = fun _ ↦ f (a, b) := by ext _; simp [prop8H, prop8G, f, mul_assoc]
    rw [heq, hval]; exact ((by dsimp only [f]; fun_prop : Continuous f).continuousAt.tendsto.comp
      hlim).tendstoUniformly_const

private lemma prop8H_eq_of_lt {t τ : ℝ} (hτ : τ < t) :
    prop8H t τ 0 = Real.exp (-(t * prop8G t)) * Real.exp (prop8G t * τ) := by
  rw [prop8H, abs_of_nonneg (sub_nonneg.mpr hτ.le),
    show -(t - τ) * prop8G t = -(t * prop8G t) + prop8G t * τ by ring, Real.exp_add]

private lemma prop8H_inner_integrable (t : ℝ) :
    IntegrableOn (fun τ ↦ prop8H t τ 0) (tsIio TimeScale.real t) TimeScale.real.deltaMeasure := by
  rw [tsIio_real, TimeScale.deltaMeasure_real]
  exact IntegrableOn.congr_fun
    (((integrableOn_exp_mul_Iic (prop8G_pos t) t).mono_set Set.Iio_subset_Iic_self).const_mul _)
    (fun τ hτ ↦ (prop8H_eq_of_lt (Set.mem_Iio.mp hτ)).symm) measurableSet_Iio

private lemma prop8H_inner_integral (t : ℝ) :
    (∫ τ in Set.Iio t, prop8H t τ 0) = (prop8G t)⁻¹ := by
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Iio fun τ hτ ↦
      prop8H_eq_of_lt (Set.mem_Iio.mp hτ),
    MeasureTheory.integral_const_mul, ← MeasureTheory.integral_Iic_eq_integral_Iio,
    integral_exp_mul_Iic (prop8G_pos t) t, div_eq_mul_inv, ← mul_assoc, ← Real.exp_add,
    show -(t * prop8G t) + prop8G t * t = 0 by ring, Real.exp_zero, one_mul]

private noncomputable def prop8Outer (s t : ℝ) : ℝ :=
  TimeScaleSemigroup.expShiftRealSemigroup ℝ 1 (s - TimeScale.real.sigma t)
    (∫ τ in tsIio TimeScale.real t, prop8H t τ 0 ∂TimeScale.real.deltaMeasure)

private lemma prop8Outer_eq {s t : ℝ} (ht : t ≤ s) :
    prop8Outer s t = Real.exp (-(s - t)) * (prop8G t)⁻¹ := by
  rw [prop8Outer, tsIio_real, TimeScale.deltaMeasure_real, expShift1_sigma_apply ht,
    prop8H_inner_integral t]

private lemma prop8_outer_integrable (s : ℝ) :
    IntegrableOn (fun t ↦ prop8Outer s t) (tsIio TimeScale.real s) TimeScale.real.deltaMeasure := by
  rw [tsIio_real, TimeScale.deltaMeasure_real]
  have hcont_fn : Continuous (fun t ↦ Real.exp (-(s - t)) * (prop8G t)⁻¹) :=
    (continuous_exp_neg_sub s).mul (continuous_prop8G.inv₀ fun t ↦ (prop8G_pos t).ne')
  have hint_neg : IntegrableOn (fun t ↦ Real.exp (-(s - t)) * (prop8G t)⁻¹) (Set.Iio 0) volume := by
    refine MeasureTheory.Integrable.mono'
      (((integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 1 / 2) 0).mono_set
        Set.Iio_subset_Iic_self).const_mul (2304 * Real.exp (-s)))
      hcont_fn.aestronglyMeasurable ?_
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Iio]
    refine Filter.Eventually.of_forall fun t ht ↦ ?_
    have hginv : (prop8G t)⁻¹ ≤ 144 * (|t| + 1) ^ 2 := by
      simpa only [one_div, inv_inv] using (inv_le_inv₀ (prop8G_pos t)
        (by positivity : 0 < 1 / (144 * (|t| + 1) ^ 2))).mpr (prop8G_poly_lb t)
    have hlin : |t| + 1 ≤ 4 * Real.exp (-t / 4) := by
      rw [abs_of_neg (Set.mem_Iio.mp ht)]; linarith [Real.add_one_le_exp (-t / 4)]
    have hsq : (|t| + 1) ^ 2 ≤ 16 * Real.exp (-(1 / 2 : ℝ) * t) := by
      have h1 := sq_le_sq' (by linarith [abs_nonneg t]) hlin
      rw [mul_pow, pow_two (Real.exp (-t / 4)), ← Real.exp_add,
        show -t / 4 + -t / 4 = -(1 / 2 : ℝ) * t by ring] at h1
      linarith
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr (prop8G_pos t).le)),
      show Real.exp (-(s - t)) = Real.exp (-s) * Real.exp t by
        rw [show -(s - t) = -s + t by ring, Real.exp_add]]
    calc (Real.exp (-s) * Real.exp t) * (prop8G t)⁻¹
        ≤ (Real.exp (-s) * Real.exp t) * (144 * (16 * Real.exp (-(1 / 2 : ℝ) * t))) := by
          gcongr; exact hginv.trans (mul_le_mul_of_nonneg_left hsq (by norm_num))
      _ = 2304 * Real.exp (-s) * (Real.exp t * Real.exp (-(1 / 2 : ℝ) * t)) := by ring
      _ = 2304 * Real.exp (-s) * Real.exp ((1 / 2 : ℝ) * t) := by
          rw [← Real.exp_add]; ring_nf
  have hint_fn : IntegrableOn (fun t ↦ Real.exp (-(s - t)) * (prop8G t)⁻¹) (Set.Iio s) volume := by
    rcases le_or_gt s 0 with hs0 | hs0
    · exact hint_neg.mono_set fun _ ht ↦ by simp only [Set.mem_Iio] at ht ⊢; linarith
    · have hsplit : Set.Iio s = Set.Iio 0 ∪ Set.Ico 0 s := by
        ext t; simp only [Set.mem_Iio, Set.mem_union, Set.mem_Ico]
        exact ⟨fun ht ↦ (lt_or_ge t 0).imp id fun h ↦ ⟨h, ht⟩,
          fun ht ↦ ht.elim (fun h ↦ h.trans hs0) And.right⟩
      exact hsplit ▸ hint_neg.union
        ((hcont_fn.continuousOn.integrableOn_Icc (a := 0) (b := s)).mono_set
          Set.Ico_subset_Icc_self)
  exact hint_fn.congr_fun (fun t ht ↦ (prop8Outer_eq (Set.mem_Iio.mp ht).le).symm) measurableSet_Iio

private def pellSeq : ℕ → ℤ × ℤ
  | 0 => (1, 1)
  | n + 1 => (3 * (pellSeq n).1 + 4 * (pellSeq n).2, 2 * (pellSeq n).1 + 3 * (pellSeq n).2)

private lemma pellSeq_spec (n : ℕ) :
    ((pellSeq n).1 ^ 2 - 2 * (pellSeq n).2 ^ 2 = -1) ∧
    (pellSeq n).1 % 2 = 1 ∧ (pellSeq n).2 % 2 = 1 ∧
    (3 : ℤ) ^ n ≤ (pellSeq n).1 ∧ (3 : ℤ) ^ n ≤ (pellSeq n).2 := by
  induction n with
  | zero => simp [pellSeq]
  | succ k ih =>
    rcases ih with ⟨heq, h1, h2, hb1, hb2⟩
    have hk1 : (0 : ℤ) ≤ 3 ^ k := by positivity
    refine ⟨by simp only [pellSeq]; linarith, by simp only [pellSeq]; omega,
      by simp only [pellSeq]; omega, by simp only [pellSeq, pow_succ']; linarith,
      by simp only [pellSeq, pow_succ']; linarith⟩

private lemma nat_le_three_pow (m : ℕ) : (m : ℝ) ≤ (3 : ℝ) ^ m := by
  induction m with
  | zero => norm_num
  | succ k ih =>
    push_cast; rw [pow_succ']; linarith [one_le_pow₀ (n := k) (by norm_num : (1 : ℝ) ≤ 3)]

/-- **Disproof of Proposition 8** (`main.tex:724–726`): under `(H1')–(H3')`, taking
`F(t, x, z) = z`, `H(t, τ, y) = e^{-|t-τ| g(t)}` with `g(t) = 2 + cos(2π t) + cos(2π √2 t)`,
and `y ≡ 0`, both improper integrals converge everywhere yet `Ψ(s)` is unbounded on `[0, ∞)` and
hence not asymptotically almost automorphic. -/
theorem not_prop_8 :
    ¬ (∀ (𝕋 : TimeScale) (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
        [CompleteSpace Y] (T : TimeScaleSemigroup 𝕋 Y) (M α : ℝ)
        (F : ℝ → Y → Y → Y) (H : ℝ → ℝ → Y → Y) (L_F L_H : ℝ → ℝ) (y : ℝ → Y),
        (0 : ℝ) ∈ 𝕋 → Nontrivial 𝕋 → IsSymmetricTimeScale 𝕋 → IsSemigroupTimeScale 𝕋 →
        IsTranslationInvariant 𝕋 → T.HasExpStability M α → T.IsUniformlyContinuous →
        T.IsContraction → HasH1' 𝕋 F L_F → HasH2' 𝕋 H L_H →
        IsRdContinuous3 𝕋 F → IsRdContinuous2_3 𝕋 H →
        IsAsymptoticallyAlmostAutomorphic 𝕋 y →
        (∀ t ∈ 𝕋, IntegrableOn (fun τ ↦ H t τ (y τ)) (tsIio 𝕋 t) 𝕋.deltaMeasure) →
        (∀ s ∈ 𝕋, IntegrableOn
          (fun t ↦ T (s - 𝕋.sigma t)
            (F t (y t) (∫ τ in tsIio 𝕋 t, H t τ (y τ) ∂𝕋.deltaMeasure)))
          (tsIio 𝕋 s) 𝕋.deltaMeasure) →
        IsAsymptoticallyAlmostAutomorphic 𝕋
          (fun s ↦ ∫ t in tsIio 𝕋 s,
            T (s - 𝕋.sigma t)
              (F t (y t) (∫ τ in tsIio 𝕋 t, H t τ (y τ) ∂𝕋.deltaMeasure))
            ∂𝕋.deltaMeasure)) := by
  intro hall
  have hH1 : HasH1' TimeScale.real (fun _ _ z : ℝ ↦ z) (fun _ ↦ 1) := by
    rw [hasH1'_iff]
    refine ⟨isAsymptoticallyAlmostAutomorphic3_of_const_time_real (fun _ z ↦ z) continuous_snd,
      isAlmostAutomorphic_const_real 1, fun _ _ ↦ zero_le_one, fun _ _ x₁ x₂ z₁ z₂ ↦ ?_⟩
    rw [one_mul]; exact le_add_of_nonneg_left (norm_nonneg _)
  have hF_rd : IsRdContinuous3 TimeScale.real (fun _ _ z : ℝ ↦ z) :=
    isRdContinuous3_iff.mpr ⟨fun _ _ ↦ continuous_snd, fun _ _ ↦ TimeScale.isRdContinuous_const _ _⟩
  have hH := prop8H_isBiAlmostAutomorphic3
  have hH2 : HasH2' TimeScale.real prop8H (fun _ ↦ 0) :=
    hasH2'_of_isBiAlmostAutomorphic3_const_y hH (fun _ _ _ _ ↦ rfl)
  rw [isBiAlmostAutomorphic3_iff] at hH
  have hΨ_aaa := hall TimeScale.real ℝ (TimeScaleSemigroup.expShiftRealSemigroup ℝ 1) 1 1
    (fun _ _ z ↦ z) prop8H (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0)
    (TimeScale.mem_real 0) nontrivial_real isSymmetricTimeScale_real isSemigroupTimeScale_real
    isTranslationInvariant_real (TimeScaleSemigroup.expShiftRealSemigroup_hasExpStability ℝ one_pos)
    expShift_isUniformlyContinuous expShift_isContraction hH1 hH2 hF_rd hH.1
    isAsymptoticallyAlmostAutomorphic_zero_real (fun t _ ↦ prop8H_inner_integrable t)
    (fun s _ ↦ prop8_outer_integrable s)
  change IsAsymptoticallyAlmostAutomorphic TimeScale.real
    (fun s ↦ ∫ t in tsIio TimeScale.real s, prop8Outer s t ∂TimeScale.real.deltaMeasure)
    at hΨ_aaa
  simp_rw [tsIio_real, TimeScale.deltaMeasure_real] at hΨ_aaa
  obtain ⟨R, M, _, hR⟩ := exists_bound_ge_of_isAsymptoticallyAlmostAutomorphic_real hΨ_aaa
  let c₀ : ℝ := 2 * Real.exp (-1 / 2) / (5 * Real.pi ^ 2)
  have hc₀_pos : 0 < c₀ := by positivity
  have hcos_ub : ∀ {θ B : ℝ}, |θ| ≤ B → 1 - Real.cos θ ≤ B ^ 2 / 2 := fun {θ B} hB ↦ by
    nlinarith [abs_le.mp hB, Real.one_sub_sq_div_two_le_cos (x := θ)]
  have hgrow : ∀ n : ℕ, 1 ≤ n → ∃ s : ℝ, (3 : ℝ) ^ n / 2 ≤ s ∧
      c₀ * (3 : ℝ) ^ n ≤ ∫ t in Set.Iio s, prop8Outer s t := by
    intro n hn1
    rcases pellSeq_spec n with ⟨hpell, hxodd, hyodd, hxlb, hylb⟩
    let xn : ℝ := (pellSeq n).1; let yn : ℝ := (pellSeq n).2
    let tn : ℝ := yn / 2; let eps : ℝ := 1 / (4 * (3 : ℝ) ^ n); let sn : ℝ := tn + eps
    have hxn_pos : (3 : ℝ) ^ n ≤ xn := by dsimp [xn]; exact_mod_cast hxlb
    have hyn_pos : (3 : ℝ) ^ n ≤ yn := by dsimp [yn]; exact_mod_cast hylb
    refine ⟨sn, by dsimp [sn, tn]; linarith [show (0 : ℝ) < eps by positivity], ?_⟩
    have hxy_diff : |xn - Real.sqrt 2 * yn| ≤ 1 / (2 * (3 : ℝ) ^ n) := by
      have hp_r : xn ^ 2 - 2 * yn ^ 2 = -1 := by dsimp [xn, yn]; exact_mod_cast hpell
      have hmul_abs : |xn - Real.sqrt 2 * yn| * |xn + Real.sqrt 2 * yn| = 1 := by
        rw [← abs_mul, show (xn - Real.sqrt 2 * yn) * (xn + Real.sqrt 2 * yn) = -1 by
          nlinarith [Real.sq_sqrt zero_le_two], abs_neg, abs_one]
      have hsum_ge : 2 * (3 : ℝ) ^ n ≤ |xn + Real.sqrt 2 * yn| := by
        have : (1 : ℝ) ≤ Real.sqrt 2 := by rw [Real.one_le_sqrt]; norm_num
        rw [abs_of_pos (by nlinarith [show (0 : ℝ) < 3 ^ n by positivity])]
        nlinarith [show (0 : ℝ) ≤ 3 ^ n by positivity]
      rw [eq_one_div_of_mul_eq_one_left hmul_abs]
      exact one_div_le_one_div_of_le (by positivity) hsum_ge
    have hg_ub : ∀ t ∈ Set.Icc (tn - eps) (tn + eps), prop8G t ≤ 20 * Real.pi ^ 2 * eps ^ 2 := by
      intro t ht
      have hdt : |t - tn| ≤ eps := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      obtain ⟨k, hk⟩ : ∃ k : ℤ, (pellSeq n).1 = 2 * k + 1 := ⟨(pellSeq n).1 / 2, by omega⟩
      obtain ⟨m, hm⟩ : ∃ m : ℤ, (pellSeq n).2 = 2 * m + 1 := ⟨(pellSeq n).2 / 2, by omega⟩
      have hc1 : 1 + Real.cos (2 * Real.pi * t) ≤ 2 * Real.pi ^ 2 * eps ^ 2 := by
        have hym : yn = 2 * (m : ℝ) + 1 := by dsimp [yn]; exact_mod_cast hm
        have hcos_eq : Real.cos (2 * Real.pi * t) = -Real.cos (2 * Real.pi * (t - tn)) := by
          rw [show 2 * Real.pi * t = (2 * Real.pi * (t - tn) + Real.pi) +
            (m : ℝ) * (2 * Real.pi) by dsimp [tn]; rw [hym]; ring,
            Real.cos_add_int_mul_two_pi, Real.cos_add_pi]
        have hbd : |2 * Real.pi * (t - tn)| ≤ 2 * Real.pi * eps := by
          rw [abs_mul, abs_of_pos (by positivity)]; gcongr
        linarith [hcos_ub hbd]
      have hc2 : 1 + Real.cos (2 * Real.pi * Real.sqrt 2 * t) ≤ 18 * Real.pi ^ 2 * eps ^ 2 := by
        let δ : ℝ := 2 * Real.pi * (Real.sqrt 2 * t - xn / 2)
        have hxk : xn = 2 * (k : ℝ) + 1 := by dsimp [xn]; exact_mod_cast hk
        have hcos_eq : Real.cos (2 * Real.pi * Real.sqrt 2 * t) = -Real.cos δ := by
          rw [show 2 * Real.pi * Real.sqrt 2 * t = (δ + Real.pi) + (k : ℝ) * (2 * Real.pi) by
            dsimp [δ]; rw [hxk]; ring, Real.cos_add_int_mul_two_pi, Real.cos_add_pi]
        have htri : |Real.sqrt 2 * t - xn / 2| ≤
            Real.sqrt 2 * |t - tn| + (1 / 2 : ℝ) * |Real.sqrt 2 * yn - xn| := by
          rw [show Real.sqrt 2 * t - xn / 2 =
            Real.sqrt 2 * (t - tn) + (1 / 2 : ℝ) * (Real.sqrt 2 * yn - xn) by dsimp [tn]; ring]
          refine (abs_add_le _ _).trans_eq ?_
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2), abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        have hsqrt2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
        have hhalf : (1 / 2 : ℝ) * |Real.sqrt 2 * yn - xn| ≤ eps := by
          have h3 : (3 : ℝ) ^ n ≠ 0 := by positivity
          rw [abs_sub_comm]; dsimp [eps]
          exact (mul_le_mul_of_nonneg_left hxy_diff (by norm_num)).trans_eq
            (by field_simp; norm_num)
        have hδ_bd : |δ| ≤ 6 * Real.pi * eps := by
          have hlin : |Real.sqrt 2 * t - xn / 2| ≤ 3 * eps :=
            htri.trans (by linarith [mul_le_mul hsqrt2 hdt (abs_nonneg _) zero_le_two])
          dsimp [δ]; rw [abs_mul, abs_of_pos (by positivity)]
          linarith [mul_le_mul_of_nonneg_left hlin (by positivity : 0 ≤ 2 * Real.pi)]
        linarith [hcos_ub hδ_bd]
      unfold prop8G; linarith
    have hint_s : IntegrableOn (fun t ↦ prop8Outer sn t) (Set.Iio sn) volume := by
      simpa [tsIio_real, TimeScale.deltaMeasure_real] using prop8_outer_integrable sn
    have hmono : ∫ t in Set.Icc (tn - eps) (tn + eps), prop8Outer sn t ≤
        ∫ t in Set.Iio sn, prop8Outer sn t := by
      refine MeasureTheory.setIntegral_mono_set hint_s ?_ ?_
      · change ∀ᵐ t ∂volume.restrict (Set.Iio sn), 0 ≤ prop8Outer sn t
        rw [MeasureTheory.ae_restrict_iff' measurableSet_Iio]
        refine Filter.Eventually.of_forall fun t ht ↦ ?_
        rw [prop8Outer_eq (Set.mem_Iio.mp ht).le]
        exact mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr (prop8G_pos t).le)
      · filter_upwards [show ∀ᵐ t ∂volume, t ∉ ({sn} : Set ℝ) by simp [ae_iff]] with t hne ht
        exact lt_of_le_of_ne ht.2 fun heq ↦ hne (by simpa using heq)
    have hlow : c₀ * (3 : ℝ) ^ n ≤ ∫ t in Set.Icc (tn - eps) (tn + eps), prop8Outer sn t := by
      let c : ℝ := Real.exp (-1 / 2) / (20 * Real.pi ^ 2 * eps ^ 2)
      have hint_icc : IntegrableOn (fun t ↦ prop8Outer sn t) (Set.Icc (tn - eps) (tn + eps))
          volume :=
        (hint_s.union (integrableOn_singleton (hx := by simp))).mono_set fun t ht ↦
          (lt_or_eq_of_le ht.2).elim Or.inl fun heq ↦ Or.inr (Set.mem_singleton_iff.mpr heq)
      have hge_const : ∀ t ∈ Set.Icc (tn - eps) (tn + eps), c ≤ prop8Outer sn t := fun t ht ↦ by
        have h3n : (3 : ℝ) ≤ (3 : ℝ) ^ n := by
          simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hn1
        have h2eps : 2 * eps ≤ 1 / 2 := by
          dsimp [eps]; rw [show 2 * (1 / (4 * (3 : ℝ) ^ n)) = 1 / (2 * (3 : ℝ) ^ n) by ring,
            div_le_div_iff₀ (by positivity) zero_lt_two]; linarith
        rw [prop8Outer_eq (by dsimp [sn]; linarith [ht.2])]
        dsimp only [c]; rw [div_eq_mul_inv]
        exact mul_le_mul (Real.exp_le_exp.mpr (by dsimp [sn]; linarith [ht.1]))
          ((inv_le_inv₀ (by positivity) (prop8G_pos t)).mpr (hg_ub t ht)) (by positivity)
          (Real.exp_pos _).le
      have hcalc : volume.real (Set.Icc (tn - eps) (tn + eps)) • c = c₀ * (3 : ℝ) ^ n := by
        have hvol : volume.real (Set.Icc (tn - eps) (tn + eps)) = 2 * eps := by
          have heps : 0 < eps := by positivity
          rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
        rw [hvol, smul_eq_mul]; dsimp [c, c₀, eps]
        have hpi0 := Real.pi_ne_zero; have h30 : (3 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
        field_simp; ring
      exact hcalc ▸ MeasureTheory.setIntegral_ge_of_const_le measurableSet_Icc
        (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) hge_const hint_icc
    exact hlow.trans hmono
  obtain ⟨k, hk⟩ := exists_nat_gt (max (2 * M) (R / c₀))
  obtain ⟨s, hs_lb, hs_val⟩ := hgrow (max k 1) (le_max_right k 1)
  have hpow := nat_le_three_pow (max k 1)
  have hk_le : (k : ℝ) ≤ ((max k 1 : ℕ) : ℝ) := Nat.cast_le.mpr (le_max_left k 1)
  have hsM : M ≤ s := by linarith [(le_max_left (2 * M) (R / c₀)).trans_lt hk]
  have hmul : R < c₀ * (3 : ℝ) ^ max k 1 := ((div_lt_iff₀ hc₀_pos).mp
    ((le_max_right (2 * M) (R / c₀)).trans_lt hk |>.trans_le (hk_le.trans hpow))).trans_eq
    (mul_comm _ _)
  linarith [hR s hsM, le_abs_self (∫ t in Set.Iio s, prop8Outer s t)]

end Papers.arxiv_2404_11616
