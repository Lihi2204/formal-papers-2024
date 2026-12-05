module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergii Favorov, "Application of Meyer's
   theorem on quasicrystals to exponential polynomials and Dirichlet series", arXiv:2411.07190,
   https://arxiv.org/abs/2411.07190, DOI: https://doi.org/10.1007/s00013-025-02140-y. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2411_07190/README.md.
-/

public import Papers.arxiv_2411_07190.Defs
public import Papers.arxiv_2411_07190.StripAlmostPeriodic
public import Papers.arxiv_2411_07190.WienerSlice

import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Extremal Frequencies for Real-Rooted Dirichlet Series

This module proves that the infimum and supremum of the frequency support of an absolutely
convergent Dirichlet series `Q` with bounded real frequency support and only real zeros are
attained (`q_{ω⁻} ≠ 0` and `q_{ω⁺} ≠ 0`), corresponding to `arXiv:2411.07190`, lines 175–176:

1. **Frequency reflection** (`DirichletSeries.reflect`): negating frequencies `ω ↦ -ω` preserves
   `HasOnlyRealZeros` and maps `sSup (supp Q.coeff)` to `-sInf (supp Q.reflect.coeff)`.
2. **Bohr mean-value growth of `log ‖Q(x + i y)‖`** and **upper-half-plane Harnack / Poisson
   oscillation estimate** for nonnegative harmonic functions.
3. **Attainment of extremal frequencies**:
   `DirichletSeries.coeff_sInf_ne_zero_of_hasOnlyRealZeros` and
   `DirichletSeries.coeff_sSup_ne_zero_of_hasOnlyRealZeros`.

## Main declarations

* `Papers.arxiv_2411_07190.DirichletSeries.reflect`
* `Papers.arxiv_2411_07190.DirichletSeries.hasOnlyRealZeros_reflect`
* `Papers.arxiv_2411_07190.DirichletSeries.coeff_sInf_ne_zero_of_hasOnlyRealZeros`
* `Papers.arxiv_2411_07190.DirichletSeries.coeff_sSup_ne_zero_of_hasOnlyRealZeros`

## Source correspondence

From `main.tex` (`arXiv:2411.07190`):
* Lines 175–176 (`ω⁺ := sup Γ`, `ω⁻ := inf Γ` belong to `Γ`):
  `DirichletSeries.coeff_sInf_ne_zero_of_hasOnlyRealZeros`,
  `DirichletSeries.coeff_sSup_ne_zero_of_hasOnlyRealZeros`

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter Metric Set Topology
open scoped Interval

namespace Papers.arxiv_2411_07190

/-! ### 1. Frequency Reflection of Dirichlet Series -/

/-- Frequency reflection `Q.reflect(z) = Q(-z)` obtained by negating all frequencies `ω ↦ -ω`. -/
def DirichletSeries.reflect (Q : DirichletSeries) : DirichletSeries where
  freqSet := Neg.neg '' Q.freqSet
  coeff ω := Q.coeff (-ω)
  isBounded_freqSet :=
    (isometry_neg (G := ℝ)).lipschitzWith.isBounded_image Q.isBounded_freqSet
  support_coeff_subset ω hω := ⟨-ω, Q.support_coeff_subset hω, neg_neg ω⟩
  summable_norm_coeff := (Equiv.neg ℝ).summable_iff.2 Q.summable_norm_coeff

/-- Frequency set of `Q.reflect`. -/
@[simp]
theorem DirichletSeries.reflect_freqSet (Q : DirichletSeries) :
    Q.reflect.freqSet = Neg.neg '' Q.freqSet := by
  rfl

/-- Coefficient formula for `Q.reflect` at frequency `ω : ℝ`. -/
@[simp]
theorem DirichletSeries.reflect_coeff (Q : DirichletSeries) (ω : ℝ) :
    Q.reflect.coeff ω = Q.coeff (-ω) := by
  rfl

/-- Pointwise evaluation identity `Q.reflect z = Q (-z)`. -/
@[simp]
theorem DirichletSeries.reflect_apply (Q : DirichletSeries) (z : ℂ) :
    Q.reflect z = Q (-z) := by
  rw [DirichletSeries.eval_def, DirichletSeries.eval_def]
  conv_rhs =>
    rw [← (Equiv.neg ℝ).tsum_eq
      (fun ω ↦ Q.coeff ω * Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * (-z)))]
  refine tsum_congr fun ω ↦ ?_
  rw [Q.reflect_coeff]
  simp only [Equiv.neg_apply, Complex.ofReal_neg]
  congr 2
  ring

/-- Frequency reflection preserves the property of having only real zeros. -/
theorem DirichletSeries.hasOnlyRealZeros_reflect
    {Q : DirichletSeries} (hreal : HasOnlyRealZeros (Q : ℂ → ℂ)) :
    HasOnlyRealZeros (Q.reflect : ℂ → ℂ) := by
  intro z hz
  rw [Q.reflect_apply] at hz
  simpa using hreal (-z) hz

/-! ### 2. Horizontal Mean-Value Log-Norm Growth and Harnack Oscillation Estimate -/

private lemma intervalIntegrable_log_norm_horiz {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {s : ℝ} (hs : ∀ x : ℝ, f ((x : ℂ) + (s : ℂ) * Complex.I) ≠ 0) (T : ℝ) :
    IntervalIntegrable (fun x : ℝ ↦ Real.log ‖f ((x : ℂ) + (s : ℂ) * Complex.I)‖)
      MeasureTheory.volume (-T) T :=
  (Continuous.log (continuous_norm.comp (hf.continuous.comp (by fun_prop)))
    fun x ↦ norm_ne_zero_iff.mpr (hs x)).intervalIntegrable (-T) T

private lemma intervalIntegrable_log_norm_horiz_one {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hs : ∀ x : ℝ, f ((x : ℂ) + Complex.I) ≠ 0) (T : ℝ) :
    IntervalIntegrable (fun x : ℝ ↦ Real.log ‖f ((x : ℂ) + Complex.I)‖)
      MeasureTheory.volume (-T) T := by
  simpa using intervalIntegrable_log_norm_horiz hf (s := 1) (by simpa using hs) T

private lemma bohrMeanValue_log_norm_diff_of_hasOnlyRealZeros
    {Q : DirichletSeries} (hreal : HasOnlyRealZeros (Q : ℂ → ℂ)) (ω₀ : ℝ) :
    ∃ α : ℝ, ∀ y : ℝ, 1 < y →
      Tendsto
        (fun T : ℝ ↦
          ((2 * T)⁻¹ * ∫ x : ℝ in (-T)..T,
            Real.log ‖Q ((x : ℂ) + (y : ℂ) * Complex.I) *
              Complex.exp (-2 * Real.pi * Complex.I * (ω₀ : ℂ) *
                ((x : ℂ) + (y : ℂ) * Complex.I))‖) -
          ((2 * T)⁻¹ * ∫ x : ℝ in (-T)..T,
            Real.log ‖Q ((x : ℂ) + Complex.I) *
              Complex.exp (-2 * Real.pi * Complex.I * (ω₀ : ℂ) *
                ((x : ℂ) + Complex.I))‖))
        atTop (𝓝 (α * (y - 1))) := by
  obtain ⟨cOf, hcOf_eval, hcOf_indep⟩ := Q.exists_logDeriv_upperHalfPlane_l1_slice hreal
  let c₀ : ℂ := (cOf ⟨1, zero_lt_one⟩).ofConv 0
  have hc0_indep : ∀ y : {y : ℝ // 0 < y}, (cOf y).ofConv 0 = c₀ := fun y ↦ by
    simpa [c₀] using hcOf_indep y ⟨1, zero_lt_one⟩ 0
  refine ⟨-c₀.im + 2 * Real.pi * ω₀, fun y hy ↦ ?_⟩
  let g : ℝ → ℝ → ℝ := fun x t ↦
    -(deriv (Q : ℂ → ℂ) ((x : ℂ) + (t : ℂ) * Complex.I) /
      Q ((x : ℂ) + (t : ℂ) * Complex.I)).im
  have hg_cont : ContinuousOn (Function.uncurry g) (Set.univ ×ˢ Set.Ioi (0 : ℝ)) := by
    let emb : ℝ × ℝ → ℂ := fun p ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I
    have hemb : Continuous emb :=
      (Complex.continuous_ofReal.comp continuous_fst).add
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
    have hq_nz : ∀ p ∈ (Set.univ ×ˢ Set.Ioi (0 : ℝ)), Q (emb p) ≠ 0 := fun p hp h0 ↦ by
      have him : 0 < (emb p).im := by simpa [emb] using Set.mem_Ioi.mp hp.2
      linarith [hreal _ h0]
    exact (Complex.continuous_im.comp_continuousOn
      (((Q.differentiable.contDiff.continuous_deriv le_rfl).comp hemb).continuousOn.div
        (Q.differentiable.continuous.comp hemb).continuousOn hq_nz)).neg
  have hderiv_log : ∀ (x t : ℝ), 0 < t →
      HasDerivAt (fun s : ℝ ↦ Real.log ‖Q ((x : ℂ) + (s : ℂ) * Complex.I)‖) (g x t) t := by
    intro x t ht
    let γ : ℝ → ℂ := fun s ↦ (x : ℂ) + (s : ℂ) * Complex.I
    have hγ : HasDerivAt γ Complex.I t := by
      convert (hasDerivAt_const t (x : ℂ)).add
        (((hasDerivAt_id t).ofReal_comp).mul_const Complex.I) using 1
      · rfl
      · simp
    have hf : HasDerivAt (fun s : ℝ ↦ Q (γ s)) (deriv (Q : ℂ → ℂ) (γ t) * Complex.I) t :=
      (Q.differentiable.differentiableAt.hasDerivAt).comp t hγ
    have hsq : HasDerivAt (fun s : ℝ ↦ ‖Q (γ s)‖ ^ 2)
        (2 * (Q (γ t)).re ^ (2 - 1) * (deriv (Q : ℂ → ℂ) (γ t) * Complex.I).re +
          2 * (Q (γ t)).im ^ (2 - 1) * (deriv (Q : ℂ → ℂ) (γ t) * Complex.I).im) t := by
      have hnsq : (fun s : ℝ ↦ ‖Q (γ s)‖ ^ 2) =
          fun s : ℝ ↦ (Q (γ s)).re ^ 2 + (Q (γ s)).im ^ 2 := by
        ext s; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [hnsq]
      exact ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf).pow 2).add
        ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hf).pow 2)
    have hnz : ‖Q (γ t)‖ ^ 2 ≠ 0 := pow_ne_zero 2 <| norm_ne_zero_iff.mpr fun h0 ↦ by
      linarith [hreal (γ t) h0, show 0 < (γ t).im by simpa [γ] using ht]
    have hlog2 := (hsq.log hnz).const_mul (1 / 2 : ℝ)
    have hlog_eq : (fun s : ℝ ↦ (1 / 2 : ℝ) * Real.log (‖Q (γ s)‖ ^ 2)) =
        fun s : ℝ ↦ Real.log ‖Q (γ s)‖ := by ext s; rw [Real.log_pow]; push_cast; ring
    rw [hlog_eq] at hlog2
    convert hlog2 using 1
    dsimp only [g, γ]
    rw [Complex.div_im, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.mul_re, Complex.I_re, mul_zero, Complex.I_im, mul_one, Complex.mul_im]
    field_simp; ring
  have hftc : ∀ x : ℝ,
      Real.log ‖Q ((x : ℂ) + (y : ℂ) * Complex.I)‖ - Real.log ‖Q ((x : ℂ) + Complex.I)‖ =
        ∫ t : ℝ in (1 : ℝ)..y, g x t := by
    intro x
    have h1 : ((x : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) = (x : ℂ) + Complex.I := by simp
    rw [← h1, ← intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s : ℝ ↦ Real.log ‖Q ((x : ℂ) + (s : ℂ) * Complex.I)‖) (f' := g x)]
    · intro t ht; rw [Set.uIcc_of_le hy.le] at ht; exact hderiv_log x t (by linarith [ht.1])
    · refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hy.le]
      exact hg_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun t ht ↦ ⟨Set.mem_univ x, by simp only [Set.mem_Ioi, id_eq]; linarith [ht.1]⟩)
  obtain ⟨m, hm_pos, hm⟩ := Q.exists_strip_lower_bound_of_hasOnlyRealZeros hreal zero_lt_one hy.le
  obtain ⟨C, hC0, hC⟩ := Q.norm_deriv_le_on_strip y
  let M : ℝ := C / m
  have hg_bound : ∀ (x t : ℝ), 1 ≤ t → t ≤ y → |g x t| ≤ M := by
    intro x t ht1 hty
    have htim : |((x : ℂ) + (t : ℂ) * Complex.I).im| ≤ y := by
      simpa using abs_le.mpr ⟨by linarith, hty⟩
    have htim1 : 1 ≤ |((x : ℂ) + (t : ℂ) * Complex.I).im| := by
      simp [abs_of_nonneg (by linarith : 0 ≤ t), ht1]
    dsimp only [g]; rw [abs_neg]
    refine (Complex.abs_im_le_norm _).trans ?_
    rw [norm_div]; exact div_le_div₀ hC0 (hC _ htim) hm_pos (hm _ htim1 htim)
  have hq_nz_s : ∀ s : ℝ, 0 < s → ∀ x : ℝ, Q ((x : ℂ) + (s : ℂ) * Complex.I) ≠ 0 :=
    fun s hs x h0 ↦ by have him := hreal _ h0; simp at him; linarith
  have hswap : ∀ T : ℝ, 0 < T →
      ((2 * T)⁻¹ * ∫ x : ℝ in (-T)..T, Real.log ‖Q ((x : ℂ) + (y : ℂ) * Complex.I)‖) -
      ((2 * T)⁻¹ * ∫ x : ℝ in (-T)..T, Real.log ‖Q ((x : ℂ) + Complex.I)‖) =
      ∫ t : ℝ in (1 : ℝ)..y, (2 * T)⁻¹ * ∫ x : ℝ in (-T)..T, g x t := by
    intro T hT
    rw [← mul_sub, ← intervalIntegral.integral_sub
      (intervalIntegrable_log_norm_horiz Q.differentiable (s := y) (hq_nz_s y (by linarith)) T)
      (intervalIntegrable_log_norm_horiz_one Q.differentiable
        (by simpa using hq_nz_s 1 zero_lt_one) T)]
    simp_rw [hftc, intervalIntegral.integral_of_le (by linarith : -T ≤ T),
      intervalIntegral.integral_of_le hy.le]
    have hint_prod : MeasureTheory.Integrable (Function.uncurry g)
        ((MeasureTheory.volume.restrict (Set.Ioc (-T) T)).prod
          (MeasureTheory.volume.restrict (Set.Ioc (1 : ℝ) y))) := by
      rw [MeasureTheory.Measure.prod_restrict]
      refine (ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
        (hg_cont.mono fun p hp ↦ by
          simp only [Set.mem_prod, Set.mem_Icc] at hp
          exact ⟨Set.mem_univ p.1, by simp only [Set.mem_Ioi]; linarith [hp.2.1]⟩)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    rw [MeasureTheory.integral_integral_swap (f := g) hint_prod]
    simp_rw [← smul_eq_mul, ← MeasureTheory.integral_smul]
  have ht_lim : ∀ t ∈ Set.Ioc (1 : ℝ) y,
      Tendsto (fun T : ℝ ↦ (2 * T)⁻¹ * ∫ x : ℝ in (-T)..T, g x t) atTop (𝓝 (-c₀.im)) := by
    intro t ht
    let yt : {r : ℝ // 0 < r} := ⟨t, by linarith [ht.1]⟩
    have hterm : ∀ x : ℝ,
        deriv (Q : ℂ → ℂ) ((x : ℂ) + (t : ℂ) * Complex.I) /
          Q ((x : ℂ) + (t : ℂ) * Complex.I) =
        (∑' ω : ℝ, (cOf yt).ofConv ω *
          Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * (x : ℂ))) *
          Complex.exp (-2 * Real.pi * Complex.I * ((0 : ℝ) : ℂ) * (x : ℂ)) := by
      intro x
      rw [← hcOf_eval yt x, bohrEvalAlgHom_apply]
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
      refine tsum_congr fun ω ↦ ?_
      rw [BohrReal.realToBohr_apply, fourierChar_mul_coe_eq_exp]
    have hclim := bohrMeanValue_tendsto_of_l1 (cOf yt).ofConv (cOf yt).summable_norm_ofConv 0
    simp_rw [← hterm] at hclim
    rw [hc0_indep yt] at hclim
    have him_lim := Complex.continuous_im.continuousAt.tendsto.comp hclim
    have hcongr : ∀ T : ℝ, 0 < T →
        (2 * T)⁻¹ * ∫ x : ℝ in (-T)..T, g x t =
          -(((2 * T : ℂ)⁻¹ * ∫ x : ℝ in (-T)..T,
              deriv (Q : ℂ → ℂ) ((x : ℂ) + (t : ℂ) * Complex.I) /
                Q ((x : ℂ) + (t : ℂ) * Complex.I)).im) := by
      intro T hT
      dsimp only [g]; rw [intervalIntegral.integral_neg, mul_neg]; congr 1
      have h2T : ((2 * T : ℂ)⁻¹) = (((2 * T)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [h2T, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]; congr 1
      refine Complex.imCLM.intervalIntegral_comp_comm (Continuous.intervalIntegrable ?_ (-T) T)
      exact ((Q.differentiable.contDiff.continuous_deriv le_rfl).comp (by fun_prop)).div
        (Q.differentiable.continuous.comp (by fun_prop)) (hq_nz_s t (by linarith [ht.1]))
    exact (him_lim.neg).congr' ((eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦ (hcongr T hT).symm)
  have hint_lim :
      Tendsto (fun T : ℝ ↦ ∫ t : ℝ in (1 : ℝ)..y, (2 * T)⁻¹ * ∫ x : ℝ in (-T)..T, g x t)
        atTop (𝓝 (∫ _ : ℝ in (1 : ℝ)..y, (-c₀.im))) := by
    simp_rw [intervalIntegral.integral_of_le hy.le]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun _ : ℝ ↦ M) ?_ ?_ (MeasureTheory.integrableOn_const (by simp))
      (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioc ht_lim)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      refine ContinuousOn.aestronglyMeasurable (ContinuousOn.mul continuousOn_const ?_)
        measurableSet_Ioc
      simp_rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
      refine MeasureTheory.continuousOn_of_dominated
        (bound := fun _ : ℝ ↦ M) ?_ ?_ (MeasureTheory.integrableOn_const (by simp)) ?_
      · intro t ht
        exact (hg_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun x _ ↦ ⟨Set.mem_univ x, lt_trans zero_lt_one ht.1⟩)).aestronglyMeasurable
          measurableSet_Ioc
      · intro t ht
        exact MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioc
          fun x _ ↦ by simpa [Real.norm_eq_abs] using hg_bound x t ht.1.le ht.2
      · refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioc fun x _ t ht ↦ ?_
        exact ((hg_cont.continuousAt (IsOpen.mem_nhds (isOpen_univ.prod isOpen_Ioi)
          ⟨Set.mem_univ x, lt_trans zero_lt_one ht.1⟩)).comp
          (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < (2 * T)⁻¹)]
      have hint_le : |∫ x : ℝ in (-T)..T, g x t| ≤ M * (2 * T) := by
        rw [← Real.norm_eq_abs,
          show 2 * T = |T - -T| by rw [show T - -T = 2 * T by ring, abs_of_pos (by linarith)] ]
        exact intervalIntegral.norm_integral_le_of_norm_le_const fun x _ ↦
          by simpa [Real.norm_eq_abs] using hg_bound x t ht.1.le ht.2
      exact (mul_le_mul_of_nonneg_left hint_le (by positivity)).trans_eq (by field_simp)
  have hq_lim :
      Tendsto
        (fun T : ℝ ↦
          ((2 * T)⁻¹ * ∫ x : ℝ in (-T)..T, Real.log ‖Q ((x : ℂ) + (y : ℂ) * Complex.I)‖) -
          ((2 * T)⁻¹ * ∫ x : ℝ in (-T)..T, Real.log ‖Q ((x : ℂ) + Complex.I)‖))
        atTop (𝓝 ((-c₀.im) * (y - 1))) := by
    have hconst : (∫ _ : ℝ in (1 : ℝ)..y, (-c₀.im)) = (-c₀.im) * (y - 1) := by
      simp [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    rw [← hconst]
    exact hint_lim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦ (hswap T hT).symm)
  have hshift : ∀ (T s : ℝ), 0 < T → 0 < s →
      ((2 * T)⁻¹ * ∫ x : ℝ in (-T)..T,
        Real.log ‖Q ((x : ℂ) + (s : ℂ) * Complex.I) *
          Complex.exp (-2 * Real.pi * Complex.I * (ω₀ : ℂ) *
            ((x : ℂ) + (s : ℂ) * Complex.I))‖) =
      ((2 * T)⁻¹ * ∫ x : ℝ in (-T)..T, Real.log ‖Q ((x : ℂ) + (s : ℂ) * Complex.I)‖) +
        2 * Real.pi * ω₀ * s := by
    intro T s hT hs
    have hpt : ∀ x : ℝ,
        Real.log ‖Q ((x : ℂ) + (s : ℂ) * Complex.I) *
          Complex.exp (-2 * Real.pi * Complex.I * (ω₀ : ℂ) *
            ((x : ℂ) + (s : ℂ) * Complex.I))‖ =
        Real.log ‖Q ((x : ℂ) + (s : ℂ) * Complex.I)‖ + 2 * Real.pi * ω₀ * s := fun x ↦ by
      have hre : (-2 * Real.pi * Complex.I * (ω₀ : ℂ) *
          ((x : ℂ) + (s : ℂ) * Complex.I)).re = 2 * Real.pi * ω₀ * s := by
        simp [Complex.mul_re, Complex.mul_im]
      rw [norm_mul, Complex.norm_exp, hre,
        Real.log_mul (norm_ne_zero_iff.mpr (hq_nz_s s hs x)) (Real.exp_ne_zero _), Real.log_exp]
    simp_rw [hpt]
    rw [intervalIntegral.integral_add
      (intervalIntegrable_log_norm_horiz Q.differentiable (hq_nz_s s hs) T)
      intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]
    have h2T : (2 * T)⁻¹ * ((T - -T) * (2 * Real.pi * ω₀ * s)) = 2 * Real.pi * ω₀ * s := by
      rw [show T - -T = 2 * T by ring]; field_simp
    rw [mul_add, h2T]
  rw [show (-c₀.im + 2 * Real.pi * ω₀) * (y - 1) =
    (-c₀.im) * (y - 1) + 2 * Real.pi * ω₀ * (y - 1) by ring]
  refine (hq_lim.add_const (2 * Real.pi * ω₀ * (y - 1))).congr'
    ((eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦ ?_)
  have hy_eq := hshift T y hT (by linarith)
  have h1_eq := hshift T 1 hT zero_lt_one
  simp only [Complex.ofReal_one, one_mul, mul_one] at h1_eq
  linarith

private lemma continuousOn_poissonKernel_sphere {c w : ℂ} {r : ℝ} (hr : 0 < r)
    (hw : w ∈ Metric.ball c r) :
    ContinuousOn (poissonKernel c w) (Metric.sphere c r) := by
  rw [poissonKernel_eq_re_herglotzRieszKernel]
  have hne : w ∉ Metric.sphere c |r| := by
    rw [abs_of_pos hr, Metric.mem_sphere]; exact ne_of_lt hw
  exact Complex.continuous_re.comp_continuousOn
    ((continuousOn_herglotzRieszKernel_sphere hne).mono (by rw [abs_of_pos hr]))

private lemma harmonic_upperHalfPlane_horiz_osc_le
    {u : ℂ → ℝ} {C₀ : ℝ}
    (hu_harm : ∀ z : ℂ, 0 < z.im → InnerProductSpace.HarmonicAt u z)
    (hu_nonneg : ∀ z : ℂ, 0 < z.im → 0 ≤ u z)
    (hu_line1 : ∀ x : ℝ, u ((x : ℂ) + Complex.I) ≤ C₀)
    (x₁ x₂ y : ℝ) (hy : 2 ≤ y) :
    u ((x₂ : ℂ) + (y : ℂ) * Complex.I) ≤ u ((x₁ : ℂ) + (y : ℂ) * Complex.I) + 25 * C₀ := by
  have hu_strip : ∀ z : ℂ, 1 ≤ z.im → z.im ≤ 2 → u z ≤ 25 * C₀ := by
    intro z hz1 hz2
    let c : ℂ := (z.re : ℂ) + 2 * Complex.I
    let r : ℝ := 3 / 2
    have hr_pos : 0 < r := by dsimp only [r]; norm_num
    have hcb_upper : ∀ ζ ∈ Metric.closedBall c r, 0 < ζ.im := fun ζ hζ ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm] at hζ
      have him_diff : |ζ.im - 2| ≤ r := by
        simpa [c] using (Complex.abs_im_le_norm (ζ - c)).trans hζ
      rw [abs_le] at him_diff; dsimp only [r] at him_diff; linarith
    have hu_cb : InnerProductSpace.HarmonicOnNhd u (Metric.closedBall c r) :=
      fun ζ hζ ↦ hu_harm ζ (hcb_upper ζ hζ)
    have hcont_u : ContinuousOn u (Metric.sphere c r) :=
      (hu_cb.mono Metric.sphere_subset_closedBall).continuousOn
    let w₀ : ℂ := (z.re : ℂ) + Complex.I
    have hw₀_norm : ‖w₀ - c‖ = 1 := by
      have hsub : w₀ - c = -Complex.I := by dsimp only [w₀, c]; ring
      rw [hsub, norm_neg, Complex.norm_I]
    have hw₀_ball : w₀ ∈ Metric.ball c r := by
      rw [Metric.mem_ball, dist_eq_norm, hw₀_norm]; dsimp only [r]; norm_num
    have hlow : (1 / 5) * Real.circleAverage u c r ≤ u w₀ := by
      rw [← hu_cb.circleAverage_poissonKernel_smul hw₀_ball, ← smul_eq_mul,
        ← Real.circleAverage_smul]
      refine Real.circleAverage_mono
        ((continuousOn_const.smul hcont_u).circleIntegrable hr_pos.le)
        (((continuousOn_poissonKernel_sphere hr_pos hw₀_ball).smul hcont_u).circleIntegrable
          hr_pos.le) fun ζ hζ ↦ ?_
      rw [abs_of_pos hr_pos] at hζ
      simp only [Pi.smul_apply', smul_eq_mul, poissonKernel_eq_re_herglotzRieszKernel,
        Function.comp_apply, herglotzRieszKernel_def]
      have hk := le_re_herglotzRieszKernel hζ hw₀_ball
      rw [hw₀_norm, show (r - 1) / (r + 1) = 1 / 5 by dsimp only [r]; norm_num] at hk
      exact mul_le_mul_of_nonneg_right hk
        (hu_nonneg ζ (hcb_upper ζ (Metric.sphere_subset_closedBall hζ)))
    have havg_le : Real.circleAverage u c r ≤ 5 * C₀ := by
      have := hu_line1 z.re; dsimp only [w₀] at hlow; linarith
    have hzc_norm : ‖z - c‖ ≤ 1 := by
      have hsub : z - c = (((z.im - 2 : ℝ) : ℂ) * Complex.I) := by
        dsimp only [c]; apply Complex.ext <;> simp
      rw [hsub, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    have hz_ball : z ∈ Metric.ball c r := by
      rw [Metric.mem_ball, dist_eq_norm]; dsimp only [r]; linarith
    have hhigh : u z ≤ 5 * Real.circleAverage u c r := by
      rw [← hu_cb.circleAverage_poissonKernel_smul hz_ball, ← smul_eq_mul,
        ← Real.circleAverage_smul]
      refine Real.circleAverage_mono
        (((continuousOn_poissonKernel_sphere hr_pos hz_ball).smul hcont_u).circleIntegrable
          hr_pos.le)
        ((continuousOn_const.smul hcont_u).circleIntegrable hr_pos.le) fun ζ hζ ↦ ?_
      rw [abs_of_pos hr_pos] at hζ
      simp only [Pi.smul_apply', smul_eq_mul, poissonKernel_eq_re_herglotzRieszKernel,
        Function.comp_apply, herglotzRieszKernel_def]
      have hk := re_herglotzRieszKernel_le hζ hz_ball
      have hk5 : (r + ‖z - c‖) / (r - ‖z - c‖) ≤ 5 := by
        rw [div_le_iff₀ (by dsimp only [r]; linarith : 0 < r - ‖z - c‖)]; dsimp only [r]; linarith
      exact mul_le_mul_of_nonneg_right (hk.trans hk5)
        (hu_nonneg ζ (hcb_upper ζ (Metric.sphere_subset_closedBall hζ)))
    linarith
  let w₁ : ℂ := (x₁ : ℂ) + (y : ℂ) * Complex.I
  let w₂ : ℂ := (x₂ : ℂ) + (y : ℂ) * Complex.I
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let d : ℝ := |x₂ - x₁|
  have hd_nonneg : 0 ≤ d := abs_nonneg _
  have huw₁_nonneg : 0 ≤ u w₁ := hu_nonneg w₁ (by simp [w₁]; linarith)
  let R : ℝ :=
    max (y ^ 2 + d ^ 2 + 5) (max ((3 * d + 2) ^ 2 + 1) ((3 * d * u w₁ / ε + 1) ^ 2 + 1))
  have hR_gt1 : y ^ 2 + d ^ 2 + 4 < R := by
    have : y ^ 2 + d ^ 2 + 5 ≤ R := le_max_left _ _; linarith
  have hR_gt2 : (3 * d + 2) ^ 2 < R := by
    have : (3 * d + 2) ^ 2 + 1 ≤ R := (le_max_left _ _).trans (le_max_right _ _); linarith
  have hR_gt3 : (3 * d * u w₁ / ε + 1) ^ 2 < R := by
    have : (3 * d * u w₁ / ε + 1) ^ 2 + 1 ≤ R := (le_max_right _ _).trans (le_max_right _ _)
    linarith
  have hR_pos : 0 < R := by positivity
  have hsqrt_pos : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR_pos
  have hsqrt_gt2 : 3 * d + 2 < Real.sqrt R := Real.lt_sqrt_of_sq_lt hR_gt2
  have hsqrt_gt3 : 3 * d * u w₁ / ε + 1 < Real.sqrt R := Real.lt_sqrt_of_sq_lt hR_gt3
  let cR : ℂ := (x₁ : ℂ) + ((R + 1 : ℝ) : ℂ) * Complex.I
  have hcb_ge1 : ∀ z ∈ Metric.closedBall cR R, 1 ≤ z.im := fun z hz ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have him : |z.im - (R + 1)| ≤ R := by
      simpa [cR] using (Complex.abs_im_le_norm (z - cR)).trans hz
    rw [abs_le] at him; linarith
  have hu_cb : InnerProductSpace.HarmonicOnNhd u (Metric.closedBall cR R) :=
    fun z hz ↦ hu_harm z (by linarith [hcb_ge1 z hz])
  have hw₁_norm : ‖w₁ - cR‖ = R + 1 - y := by
    have hsub : w₁ - cR = (((y - (R + 1) : ℝ) : ℂ) * Complex.I) := by
      dsimp only [w₁, cR]; push_cast; ring
    have hy_le_sq : y ≤ y ^ 2 := by nlinarith
    rw [hsub, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_of_nonpos (by linarith [sq_nonneg d])]; ring
  have hw₁_ball : w₁ ∈ Metric.ball cR R := by
    rw [Metric.mem_ball, dist_eq_norm, hw₁_norm]; linarith
  have hw₂_norm_sq : ‖w₂ - cR‖ ^ 2 = d ^ 2 + (R + 1 - y) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [w₂, cR, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.I_im, mul_one, sub_zero, add_zero, Complex.sub_im,
      Complex.add_im, Complex.ofReal_im, Complex.mul_im, zero_add]
    have hd2 : (x₂ - x₁) * (x₂ - x₁) = d ^ 2 := by dsimp only [d]; rw [← sq, sq_abs]
    linarith [show (y - (R + 1)) * (y - (R + 1)) = (R + 1 - y) ^ 2 by ring]
  have hw₂_ball : w₂ ∈ Metric.ball cR R := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsq_lt : ‖w₂ - cR‖ ^ 2 < R ^ 2 := by
      rw [hw₂_norm_sq]
      have hy_sq : (y - 1) ^ 2 ≤ y ^ 2 := by nlinarith
      nlinarith
    nlinarith [norm_nonneg (w₂ - cR)]
  let αR : ℝ := (1 + d / Real.sqrt R) ^ 2
  have hαR_uw₁ : αR * u w₁ ≤ u w₁ + ε := by
    have hd_le1 : d / Real.sqrt R ≤ 1 := by rw [div_le_one hsqrt_pos]; linarith
    have hα_le : αR ≤ 1 + 3 * (d / Real.sqrt R) := by
      dsimp only [αR]; nlinarith [div_nonneg hd_nonneg hsqrt_pos.le]
    have h3d : 3 * (d / Real.sqrt R) * u w₁ ≤ ε := by
      have hmul : 3 * d * u w₁ ≤ ε * Real.sqrt R := by
        rw [div_add_one hε.ne', div_lt_iff₀ hε] at hsqrt_gt3; linarith
      calc 3 * (d / Real.sqrt R) * u w₁ = (3 * d * u w₁) / Real.sqrt R := by ring
        _ ≤ ε := (div_le_iff₀ hsqrt_pos).mpr hmul
    nlinarith
  have hcont_u : ContinuousOn u (Metric.sphere cR R) :=
    (hu_cb.mono Metric.sphere_subset_closedBall).continuousOn
  have hcont_p1 := continuousOn_poissonKernel_sphere hR_pos hw₁_ball
  have hcont_p2 := continuousOn_poissonKernel_sphere hR_pos hw₂_ball
  clear_value R
  have hpt_le : ∀ z ∈ Metric.sphere cR R,
      (poissonKernel cR w₂ • u) z ≤
        ((αR • poissonKernel cR w₁) • u + (25 * C₀) • poissonKernel cR w₂) z := by
    intro z hz
    simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    have hC₀_nonneg : 0 ≤ C₀ := (hu_nonneg ((0 : ℂ) + Complex.I) (by simp)).trans (hu_line1 0)
    have hzc : ‖z - cR‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
    have hp1_nonneg : 0 ≤ poissonKernel cR w₁ z := by
      rw [poissonKernel_def, hzc, hw₁_norm]; exact div_nonneg (by nlinarith) (sq_nonneg _)
    have hp2_nonneg : 0 ≤ poissonKernel cR w₂ z := by
      rw [poissonKernel_def, hzc]
      have := mem_ball_iff_norm.mp hw₂_ball
      exact div_nonneg (by nlinarith [norm_nonneg (w₂ - cR)]) (sq_nonneg _)
    have huz_nonneg : 0 ≤ u z :=
      hu_nonneg z (by linarith [hcb_ge1 z (Metric.sphere_subset_closedBall hz)])
    by_cases hnear : ‖z - w₂‖ < Real.sqrt R
    · have hzim_ge1 : 1 ≤ z.im := hcb_ge1 z (Metric.sphere_subset_closedBall hz)
      have hzim_le2 : z.im ≤ 2 := by
        have hre_diff : |z.re - x₁| ≤ Real.sqrt R + d := by
          have h1 : |z.re - x₂| ≤ Real.sqrt R := by
            simpa [w₂] using (Complex.abs_re_le_norm (z - w₂)).trans hnear.le
          rw [show z.re - x₁ = (z.re - x₂) + (x₂ - x₁) by ring]
          exact (abs_add_le _ _).trans (add_le_add h1 (le_refl d))
        have hsq_eq : (z.re - x₁) ^ 2 + (z.im - (R + 1)) ^ 2 = R ^ 2 := by
          have hnsq : ‖z - cR‖ ^ 2 = R ^ 2 := by rw [hzc]
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hnsq
          simp only [cR, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
            Complex.I_re, mul_zero, Complex.I_im, mul_one, sub_zero, add_zero, Complex.sub_im,
            Complex.add_im, Complex.ofReal_im, Complex.mul_im, zero_add] at hnsq
          linarith [show (z.re - x₁) * (z.re - x₁) = (z.re - x₁) ^ 2 by ring,
            show (z.im - (R + 1)) * (z.im - (R + 1)) = (z.im - (R + 1)) ^ 2 by ring]
        have hre_sq : (z.re - x₁) ^ 2 < 2 * R - 1 := by
          have h1 : (z.re - x₁) ^ 2 ≤ (Real.sqrt R + d) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hre_diff 2
          have h2 : (Real.sqrt R + d) ^ 2 = R + (2 * d * Real.sqrt R + d ^ 2) := by
            rw [add_sq, Real.sq_sqrt hR_pos.le]; ring
          have hd_sq : d ^ 2 ≤ d * Real.sqrt R := by
            rw [sq]; exact mul_le_mul_of_nonneg_left (by linarith) hd_nonneg
          have hmul_lt : 2 * d * Real.sqrt R + d ^ 2 + 1 ≤ (3 * d + 2) * Real.sqrt R := by
            have := mul_le_mul_of_nonneg_right (by linarith : 3 * d + 1 ≤ 3 * d + 2)
              hsqrt_pos.le
            linarith
          have hsq_lt : (3 * d + 2) * Real.sqrt R < R := by
            simpa [Real.mul_self_sqrt hR_pos.le] using mul_lt_mul_of_pos_right hsqrt_gt2 hsqrt_pos
          linarith
        have him_sq : (R - 1) ^ 2 < (R + 1 - z.im) ^ 2 := by
          have heq_im : (z.im - (R + 1)) ^ 2 = (R + 1 - z.im) ^ 2 := by ring
          rw [show (R + 1 - z.im) ^ 2 = R ^ 2 - (z.re - x₁) ^ 2 by linarith,
            show (R - 1) ^ 2 = R ^ 2 - (2 * R - 1) by ring]
          exact sub_lt_sub_left hre_sq (R ^ 2)
        have him_pos : 0 ≤ R + 1 - z.im := by
          have him_near : |z.im - y| ≤ Real.sqrt R := by
            simpa [w₂] using (Complex.abs_im_le_norm (z - w₂)).trans hnear.le
          have hy_lt : y < Real.sqrt R := Real.lt_sqrt_of_sq_lt (by linarith [sq_nonneg d])
          have h2sqrt : 2 * Real.sqrt R ≤ R := by
            have h1 := mul_le_mul_of_nonneg_right (by linarith : 2 ≤ Real.sqrt R) hsqrt_pos.le
            rwa [Real.mul_self_sqrt hR_pos.le] at h1
          rw [abs_le] at him_near; linarith
        have hlt_lin : R - 1 < R + 1 - z.im := by
          by_contra hle; push Not at hle
          exact not_lt_of_ge (pow_le_pow_left₀ him_pos hle 2) him_sq
        linarith
      have h1 : 0 ≤ αR * poissonKernel cR w₁ z * u z := by positivity
      have h2 := (mul_le_mul_of_nonneg_left (hu_strip z hzim_ge1 hzim_le2) hp2_nonneg).trans_eq
        (by ring : poissonKernel cR w₂ z * (25 * C₀) = 25 * C₀ * poissonKernel cR w₂ z)
      linarith
    · push Not at hnear
      have hzw₂_pos : 0 < ‖z - w₂‖ := lt_of_lt_of_le hsqrt_pos hnear
      have hzw₁_pos : 0 < ‖z - w₁‖ := by
        rw [norm_pos_iff, sub_ne_zero]; intro heq
        have h1 := hzc; rw [heq, hw₁_norm] at h1; linarith
      have hdist_le : ‖z - w₁‖ ≤ (1 + d / Real.sqrt R) * ‖z - w₂‖ := by
        have hw₁₂ : ‖w₂ - w₁‖ = d := by
          have hsub : w₂ - w₁ = ((x₂ - x₁ : ℝ) : ℂ) := by dsimp only [w₁, w₂]; push_cast; ring
          rw [hsub, Complex.norm_real, Real.norm_eq_abs]
        have htri : ‖z - w₁‖ ≤ ‖z - w₂‖ + d := by
          calc ‖z - w₁‖ = ‖(z - w₂) + (w₂ - w₁)‖ := by ring_nf
            _ ≤ ‖z - w₂‖ + ‖w₂ - w₁‖ := norm_add_le _ _
            _ = ‖z - w₂‖ + d := by rw [hw₁₂]
        have hd_bound : d ≤ (d / Real.sqrt R) * ‖z - w₂‖ := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hsqrt_pos]
          exact mul_le_mul_of_nonneg_left hnear hd_nonneg
        linarith
      have hnum_le : R ^ 2 - ‖w₂ - cR‖ ^ 2 ≤ R ^ 2 - ‖w₁ - cR‖ ^ 2 := by
        rw [hw₂_norm_sq, hw₁_norm]; linarith [sq_nonneg d]
      have hden_le : ‖z - w₁‖ ^ 2 ≤ αR * ‖z - w₂‖ ^ 2 :=
        (pow_le_pow_left₀ hzw₁_pos.le hdist_le 2).trans_eq (by dsimp only [αR]; ring)
      have hp_le : poissonKernel cR w₂ z ≤ αR * poissonKernel cR w₁ z := by
        rw [poissonKernel_def, poissonKernel_def, hzc, sub_sub_sub_cancel_right,
          sub_sub_sub_cancel_right]
        have hnum1_nonneg : 0 ≤ R ^ 2 - ‖w₁ - cR‖ ^ 2 := by
          have hy_le_sq : y ≤ y ^ 2 := by nlinarith
          rw [hw₁_norm]
          have : (R + 1 - y) ^ 2 ≤ R ^ 2 :=
            pow_le_pow_left₀ (by linarith [sq_nonneg d]) (by linarith) 2
          linarith
        rw [mul_div_assoc', div_le_div_iff₀ (sq_pos_of_pos hzw₂_pos) (sq_pos_of_pos hzw₁_pos)]
        calc (R ^ 2 - ‖w₂ - cR‖ ^ 2) * ‖z - w₁‖ ^ 2
              ≤ (R ^ 2 - ‖w₁ - cR‖ ^ 2) * ‖z - w₁‖ ^ 2 :=
                mul_le_mul_of_nonneg_right hnum_le (sq_nonneg _)
          _ ≤ (R ^ 2 - ‖w₁ - cR‖ ^ 2) * (αR * ‖z - w₂‖ ^ 2) :=
                mul_le_mul_of_nonneg_left hden_le hnum1_nonneg
          _ = αR * (R ^ 2 - ‖w₁ - cR‖ ^ 2) * ‖z - w₂‖ ^ 2 := by ring
      have h1 : poissonKernel cR w₂ z * u z ≤ αR * poissonKernel cR w₁ z * u z :=
        mul_le_mul_of_nonneg_right hp_le huz_nonneg
      have h2 : 0 ≤ 25 * C₀ * poissonKernel cR w₂ z :=
        mul_nonneg (mul_nonneg (by norm_num) hC₀_nonneg) hp2_nonneg
      linarith
  have hi2 : CircleIntegrable (poissonKernel cR w₂ • u) cR R :=
    (hcont_p2.smul hcont_u).circleIntegrable hR_pos.le
  have hi1 : CircleIntegrable ((αR • poissonKernel cR w₁) • u) cR R :=
    ((continuousOn_const.smul hcont_p1).smul hcont_u).circleIntegrable hR_pos.le
  have hi3 : CircleIntegrable ((25 * C₀) • poissonKernel cR w₂) cR R :=
    (continuousOn_const.smul hcont_p2).circleIntegrable hR_pos.le
  have havg_mono := Real.circleAverage_mono hi2 (hi1.add hi3)
    (by simpa [abs_of_pos hR_pos] using hpt_le)
  rw [hu_cb.circleAverage_poissonKernel_smul hw₂_ball,
    Real.circleAverage_add hi1 hi3] at havg_mono
  have hsmul1 : Real.circleAverage ((αR • poissonKernel cR w₁) • u) cR R = αR * u w₁ := by
    have heq : (αR • poissonKernel cR w₁) • u = αR • (poissonKernel cR w₁ • u) := by
      ext; simp [mul_assoc]
    rw [heq, Real.circleAverage_smul, hu_cb.circleAverage_poissonKernel_smul hw₁_ball,
      smul_eq_mul]
  have hsmul3 : Real.circleAverage ((25 * C₀) • poissonKernel cR w₂) cR R = 25 * C₀ := by
    have hone := (InnerProductSpace.harmonicOnNhd_const (1 : ℝ)).circleAverage_poissonKernel_smul
      hw₂_ball
    rw [show (poissonKernel cR w₂ • fun _ : ℂ ↦ (1 : ℝ)) = poissonKernel cR w₂ by ext; simp]
      at hone
    rw [Real.circleAverage_smul, smul_eq_mul, hone, mul_one]
  rw [hsmul1, hsmul3] at havg_mono
  linarith

private lemma intervalIntegral_mean_le_of_le {f : ℝ → ℝ} {T C : ℝ} (hT : 0 < T)
    (hf : IntervalIntegrable f MeasureTheory.volume (-T) T) (hle : ∀ x, f x ≤ C) :
    (2 * T)⁻¹ * ∫ x : ℝ in (-T)..T, f x ≤ C := by
  have hint := intervalIntegral.integral_mono_on (by linarith) hf intervalIntegrable_const
    fun x _ ↦ hle x
  rw [intervalIntegral.integral_const, smul_eq_mul, show T - -T = 2 * T by ring] at hint
  exact (mul_le_mul_of_nonneg_left hint (by positivity)).trans_eq (by field_simp)

private lemma le_intervalIntegral_mean_of_le {f : ℝ → ℝ} {T C : ℝ} (hT : 0 < T)
    (hf : IntervalIntegrable f MeasureTheory.volume (-T) T) (hle : ∀ x, C ≤ f x) :
    C ≤ (2 * T)⁻¹ * ∫ x : ℝ in (-T)..T, f x := by
  have h := intervalIntegral_mean_le_of_le hT hf.neg fun x ↦ neg_le_neg (hle x)
  simp_rw [Pi.neg_apply, intervalIntegral.integral_neg, mul_neg] at h
  linarith

/-! ### 3. Attainment of Infimum and Supremum Frequencies -/

private lemma nonempty_support_coeff_of_hasOnlyRealZeros {Q : DirichletSeries}
    (hreal : HasOnlyRealZeros (Q : ℂ → ℂ)) : (Function.support Q.coeff).Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  apply hreal.apply_I_ne_zero
  rw [DirichletSeries.eval_def]
  have h0 : ∀ ω : ℝ, Q.coeff ω = 0 := fun ω ↦ by
    by_contra hne
    have hmem : ω ∈ Function.support Q.coeff := hne
    rw [hemp] at hmem
    exact hmem
  simp [h0]

/-- If a Dirichlet series `Q` has only real zeros, then the infimum
`sInf (Function.support Q.coeff)` of its frequency support is attained
(`Q.coeff (sInf (Function.support Q.coeff)) ≠ 0`). -/
theorem DirichletSeries.coeff_sInf_ne_zero_of_hasOnlyRealZeros
    {Q : DirichletSeries} (hreal : HasOnlyRealZeros (Q : ℂ → ℂ)) :
    Q.coeff (sInf (Function.support Q.coeff)) ≠ 0 := by
  let Ω : Set ℝ := Function.support Q.coeff
  have hΩ_ne : Ω.Nonempty := nonempty_support_coeff_of_hasOnlyRealZeros hreal
  have hΩ_bdd : BddBelow Ω :=
    (Q.isBounded_freqSet.subset Q.support_coeff_subset).bddBelow
  let ω₀ : ℝ := sInf Ω
  by_contra hcoeff0
  have hstrict : ∀ ω : ℝ, Q.coeff ω ≠ 0 → ω₀ < ω := fun ω hω ↦
    lt_of_le_of_ne (csInf_le hΩ_bdd hω) fun heq ↦ hω (heq ▸ hcoeff0)
  let R : ℂ → ℂ := fun z ↦
    Q z * Complex.exp (-2 * Real.pi * Complex.I * (ω₀ : ℂ) * z)
  have hR_diff : Differentiable ℂ R := Q.differentiable.mul (by fun_prop)
  have hR_nz_upper : ∀ z : ℂ, 0 < z.im → R z ≠ 0 := by
    intro z hz h0
    dsimp only [R] at h0
    rcases mul_eq_zero.mp h0 with hq | hexp
    · linarith [hreal z hq]
    · exact Complex.exp_ne_zero _ hexp
  let A : ℝ := ∑' ω : ℝ, ‖Q.coeff ω‖
  have hA_pos : 0 < A := by
    obtain ⟨ω₁, hω₁⟩ := hΩ_ne
    exact (norm_pos_iff.mpr hω₁).trans_le
      (Q.summable_norm_coeff.le_tsum ω₁ fun _ _ ↦ norm_nonneg _)
  have hR_tsum : ∀ z : ℂ, R z =
      ∑' ω : ℝ, Q.coeff ω *
        Complex.exp (-2 * Real.pi * ((ω - ω₀ : ℝ) : ℂ) * (z.im : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((ω - ω₀ : ℝ) : ℂ) * (z.re : ℂ)) := by
    intro z
    dsimp only [R]
    rw [DirichletSeries.eval_def, ← (Q.summable_term z).tsum_mul_right]
    refine tsum_congr fun ω ↦ ?_
    rw [mul_assoc (Q.coeff ω), ← Complex.exp_add, mul_assoc (Q.coeff ω), ← Complex.exp_add]
    congr 2
    have hz : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
    calc 2 * Real.pi * Complex.I * (ω : ℂ) * z + -2 * Real.pi * Complex.I * (ω₀ : ℂ) * z
          = 2 * Real.pi * Complex.I * ((ω : ℂ) - (ω₀ : ℂ)) *
              ((z.re : ℂ) + (z.im : ℂ) * Complex.I) := by
            conv_lhs => rw [hz]
            ring
      _ = -2 * Real.pi * ((ω - ω₀ : ℝ) : ℂ) * (z.im : ℂ) +
            2 * Real.pi * Complex.I * ((ω - ω₀ : ℝ) : ℂ) * (z.re : ℂ) := by
            push_cast
            linear_combination
              (2 * Real.pi * ((ω : ℂ) - (ω₀ : ℂ)) * (z.im : ℂ)) * Complex.I_mul_I
  have hR_le_A : ∀ z : ℂ, 0 ≤ z.im → ‖R z‖ ≤ A := by
    intro z hz
    rw [hR_tsum]
    have hterm : ∀ ω : ℝ,
        ‖Q.coeff ω * Complex.exp (-2 * Real.pi * ((ω - ω₀ : ℝ) : ℂ) * (z.im : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((ω - ω₀ : ℝ) : ℂ) * (z.re : ℂ))‖ ≤
          ‖Q.coeff ω‖ := by
      intro ω
      by_cases hω : Q.coeff ω = 0
      · simp [hω]
      · have hre1 : (-2 * Real.pi * ((ω - ω₀ : ℝ) : ℂ) * (z.im : ℂ)).re =
            -2 * Real.pi * (ω - ω₀) * z.im := by simp [Complex.mul_re]
        have hre2 : (2 * Real.pi * Complex.I * ((ω - ω₀ : ℝ) : ℂ) * (z.re : ℂ)).re = 0 := by
          simp [Complex.mul_re]
        rw [norm_mul, norm_mul, Complex.norm_exp, hre1, Complex.norm_exp, hre2,
          Real.exp_zero, mul_one]
        exact mul_le_of_le_one_right (norm_nonneg _)
          (exp_neg_two_pi_mul_le_one (sub_pos.mpr (hstrict ω hω)).le hz)
    have hnorm_sum := Q.summable_norm_coeff.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
    exact (norm_tsum_le_tsum_norm hnorm_sum).trans
      (hnorm_sum.tsum_le_tsum hterm Q.summable_norm_coeff)
  let B : ℝ → ℝ := fun y ↦ ∑' ω : ℝ, ‖Q.coeff ω‖ * Real.exp (-2 * Real.pi * (ω - ω₀) * y)
  have hB_lim : Tendsto B atTop (𝓝 0) :=
    tendsto_tsum_mul_exp_neg_two_pi (fun _ ↦ norm_nonneg _) Q.summable_norm_coeff
      fun ω hω ↦ sub_pos.mpr (hstrict ω (norm_ne_zero_iff.mp hω))
  have ha_y_sum : ∀ y : ℝ, 0 ≤ y →
      Summable fun ω : ℝ ↦
        ‖Q.coeff ω * Complex.exp (-2 * Real.pi * ((ω - ω₀ : ℝ) : ℂ) * (y : ℂ))‖ := by
    intro y hy
    refine Q.summable_norm_coeff.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun ω ↦ ?_
    by_cases hω : Q.coeff ω = 0
    · simp [hω]
    · have hre : (-2 * Real.pi * ((ω - ω₀ : ℝ) : ℂ) * (y : ℂ)).re =
          -2 * Real.pi * (ω - ω₀) * y := by simp [Complex.mul_re]
      rw [norm_mul, Complex.norm_exp, hre]
      exact mul_le_of_le_one_right (norm_nonneg _)
        (exp_neg_two_pi_mul_le_one (sub_pos.mpr (hstrict ω hω)).le hy)
  have hR_le_B : ∀ (x y : ℝ), 0 ≤ y → ‖R ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ B y := by
    intro x y hy
    rw [hR_tsum]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im, Complex.ofReal_im,
      Complex.mul_im, zero_add]
    have hterm : ∀ ω : ℝ,
        ‖Q.coeff ω * Complex.exp (-2 * Real.pi * ((ω - ω₀ : ℝ) : ℂ) * (y : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((ω - ω₀ : ℝ) : ℂ) * (x : ℂ))‖ ≤
          ‖Q.coeff ω‖ * Real.exp (-2 * Real.pi * (ω - ω₀) * y) := fun ω ↦ by
      have hre1 : (-2 * Real.pi * ((ω - ω₀ : ℝ) : ℂ) * (y : ℂ)).re =
          -2 * Real.pi * (ω - ω₀) * y := by simp [Complex.mul_re]
      have hre2 : (2 * Real.pi * Complex.I * ((ω - ω₀ : ℝ) : ℂ) * (x : ℂ)).re = 0 := by
        simp [Complex.mul_re]
      rw [norm_mul, norm_mul, Complex.norm_exp, hre1, Complex.norm_exp, hre2,
        Real.exp_zero, mul_one]
    have hsum_rhs : Summable fun ω : ℝ ↦
        ‖Q.coeff ω‖ * Real.exp (-2 * Real.pi * (ω - ω₀) * y) := by
      refine Q.summable_norm_coeff.of_nonneg_of_le (fun _ ↦ by positivity) fun ω ↦ ?_
      by_cases hω : Q.coeff ω = 0
      · simp [hω]
      · exact mul_le_of_le_one_right (norm_nonneg _)
          (exp_neg_two_pi_mul_le_one (sub_pos.mpr (hstrict ω hω)).le hy)
    have hnorm_sum := hsum_rhs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
    exact (norm_tsum_le_tsum_norm hnorm_sum).trans (hnorm_sum.tsum_le_tsum hterm hsum_rhs)
  obtain ⟨m, hm_pos, hm⟩ :=
    Q.exists_strip_lower_bound_of_hasOnlyRealZeros hreal zero_lt_one le_rfl
  let m₁ : ℝ := m * Real.exp (2 * Real.pi * ω₀)
  have hm₁_pos : 0 < m₁ := mul_pos hm_pos (Real.exp_pos _)
  have hR_line1 : ∀ x : ℝ, m₁ ≤ ‖R ((x : ℂ) + Complex.I)‖ := fun x ↦ by
    dsimp only [R, m₁]
    have hre : (-2 * Real.pi * Complex.I * (ω₀ : ℂ) * ((x : ℂ) + Complex.I)).re =
        2 * Real.pi * ω₀ := by simp [Complex.mul_re, Complex.mul_im]
    rw [norm_mul, Complex.norm_exp, hre]
    exact mul_le_mul_of_nonneg_right (hm ((x : ℂ) + Complex.I) (by simp) (by simp))
      (Real.exp_pos _).le
  obtain ⟨α, hα_lim⟩ := bohrMeanValue_log_norm_diff_of_hasOnlyRealZeros hreal ω₀
  have hα_neg : α < 0 := by
    obtain ⟨y, hy1, hyB⟩ :=
      ((eventually_gt_atTop (1 : ℝ)).and (hB_lim.eventually (gt_mem_nhds hm₁_pos))).exists
    have hBy_pos : 0 < B y :=
      (norm_pos_iff.mpr (hR_nz_upper _ (by simp; linarith))).trans_le (hR_le_B 0 y (by linarith))
    have havg_le : ∀ T : ℝ, 0 < T →
        ((2 * T)⁻¹ * ∫ x : ℝ in (-T)..T, Real.log ‖R ((x : ℂ) + (y : ℂ) * Complex.I)‖) -
        ((2 * T)⁻¹ * ∫ x : ℝ in (-T)..T, Real.log ‖R ((x : ℂ) + Complex.I)‖) ≤
        Real.log (B y) - Real.log m₁ := by
      intro T hT
      have h1 := intervalIntegral_mean_le_of_le hT
        (intervalIntegrable_log_norm_horiz hR_diff (s := y)
          (fun x ↦ hR_nz_upper _ (by simp; linarith)) T)
        fun x ↦ Real.log_le_log (norm_pos_iff.mpr (hR_nz_upper _ (by simp; linarith)))
          (hR_le_B x y (by linarith))
      have h2 := le_intervalIntegral_mean_of_le hT
        (intervalIntegrable_log_norm_horiz_one hR_diff (fun x ↦ hR_nz_upper _ (by simp)) T)
        fun x ↦ Real.log_le_log hm₁_pos (hR_line1 x)
      linarith
    have hlim_le : α * (y - 1) ≤ Real.log (B y) - Real.log m₁ :=
      le_of_tendsto_of_tendsto (hα_lim y hy1) tendsto_const_nhds
        ((eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦ havg_le T hT)
    have hlog_lt : Real.log (B y) - Real.log m₁ < 0 :=
      sub_neg.mpr (Real.log_lt_log hBy_pos hyB)
    nlinarith
  let κ : ℝ := -α
  have hκ_pos : 0 < κ := neg_pos.mpr hα_neg
  obtain ⟨ω_ε, hω_mem, hω_lt⟩ := (csInf_lt_iff hΩ_bdd hΩ_ne).mp
    (lt_add_of_pos_right ω₀ (by positivity : 0 < κ / (4 * Real.pi)))
  let δ : ℝ := ω_ε - ω₀
  have hδ_pos : 0 < δ := sub_pos.mpr (hstrict ω_ε hω_mem)
  have hδ_bound : 2 * Real.pi * δ < κ / 2 := by
    have : δ < κ / (4 * Real.pi) := by dsimp only [δ]; linarith
    calc 2 * Real.pi * δ < 2 * Real.pi * (κ / (4 * Real.pi)) :=
          mul_lt_mul_of_pos_left this (by positivity)
      _ = κ / 2 := by field_simp; norm_num
  let c_ε : ℝ := ‖Q.coeff ω_ε‖
  have hc_ε_pos : 0 < c_ε := norm_pos_iff.mpr hω_mem
  let u : ℂ → ℝ := fun z ↦ Real.log A - Real.log ‖R z‖
  have hu_harm : ∀ z : ℂ, 0 < z.im → InnerProductSpace.HarmonicAt u z := fun z hz ↦
    (InnerProductSpace.harmonicAt_const (Real.log A)).sub
      ((hR_diff.analyticAt z).harmonicAt_log_norm (hR_nz_upper z hz))
  have hu_nonneg : ∀ z : ℂ, 0 < z.im → 0 ≤ u z := fun z hz ↦
    sub_nonneg.mpr (Real.log_le_log (norm_pos_iff.mpr (hR_nz_upper z hz)) (hR_le_A z hz.le))
  let C₀ : ℝ := Real.log A - Real.log m₁
  have hu_line1 : ∀ x : ℝ, u ((x : ℂ) + Complex.I) ≤ C₀ := fun x ↦ by
    dsimp only [u, C₀]; linarith [Real.log_le_log hm₁_pos (hR_line1 x)]
  let C₂ : ℝ := A * Real.exp (26 * C₀ + κ)
  have hR_exp_bound : ∀ (y : ℝ), 2 ≤ y → ∀ x₀ : ℝ,
      ‖R ((x₀ : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C₂ * Real.exp (-κ * y) := by
    intro y hy x₀
    have hosc := harmonic_upperHalfPlane_horiz_osc_le hu_harm hu_nonneg hu_line1 x₀
    have hdiff_ge : ∀ T : ℝ, 0 < T →
        -u ((x₀ : ℂ) + (y : ℂ) * Complex.I) - 25 * C₀ ≤
        ((2 * T)⁻¹ * ∫ x : ℝ in (-T)..T, Real.log ‖R ((x : ℂ) + (y : ℂ) * Complex.I)‖) -
        ((2 * T)⁻¹ * ∫ x : ℝ in (-T)..T, Real.log ‖R ((x : ℂ) + Complex.I)‖) := by
      intro T hT
      have h1 : Real.log A - u ((x₀ : ℂ) + (y : ℂ) * Complex.I) - 25 * C₀ ≤
          (2 * T)⁻¹ * ∫ x : ℝ in (-T)..T, Real.log ‖R ((x : ℂ) + (y : ℂ) * Complex.I)‖ :=
        le_intervalIntegral_mean_of_le hT
          (intervalIntegrable_log_norm_horiz hR_diff (s := y)
            (fun x ↦ hR_nz_upper _ (by simp; linarith)) T)
          fun x ↦ by have hox := hosc x y hy; dsimp only [u] at hox ⊢; linarith
      have h2 := intervalIntegral_mean_le_of_le hT
        (intervalIntegrable_log_norm_horiz_one hR_diff (fun x ↦ hR_nz_upper _ (by simp)) T)
        fun x ↦ Real.log_le_log (norm_pos_iff.mpr (hR_nz_upper _ (by simp))) (hR_le_A _ (by simp))
      linarith
    have hlim_ge : -u ((x₀ : ℂ) + (y : ℂ) * Complex.I) - 25 * C₀ ≤ α * (y - 1) :=
      ge_of_tendsto (hα_lim y (by linarith))
        ((eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦ hdiff_ge T hT)
    have hlog_le : Real.log ‖R ((x₀ : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        Real.log A + (26 * C₀ + κ) + (-κ * y) := by
      have hC₀_nonneg : 0 ≤ C₀ := (hu_nonneg ((0 : ℂ) + Complex.I) (by simp)).trans (hu_line1 0)
      rw [show α * (y - 1) = α * y - α by ring] at hlim_ge
      dsimp only [u, κ] at hlim_ge ⊢
      rw [show - -α * y = α * y by ring] at *
      linarith
    have hR_pos : 0 < ‖R ((x₀ : ℂ) + (y : ℂ) * Complex.I)‖ :=
      norm_pos_iff.mpr (hR_nz_upper _ (by simp; linarith))
    calc ‖R ((x₀ : ℂ) + (y : ℂ) * Complex.I)‖
          = Real.exp (Real.log ‖R ((x₀ : ℂ) + (y : ℂ) * Complex.I)‖) :=
            (Real.exp_log hR_pos).symm
      _ ≤ Real.exp (Real.log A + (26 * C₀ + κ) + (-κ * y)) := Real.exp_le_exp.mpr hlog_le
      _ = Real.exp (Real.log A) * Real.exp (26 * C₀ + κ) * Real.exp (-κ * y) := by
            rw [Real.exp_add, Real.exp_add]
      _ = C₂ * Real.exp (-κ * y) := by rw [Real.exp_log hA_pos]
  have hbohr_lower : ∀ y : ℝ, 2 ≤ y →
      c_ε * Real.exp (-2 * Real.pi * δ * y) ≤ C₂ * Real.exp (-κ * y) := by
    intro y hy
    let a_y : ℝ → ℂ := fun ω : ℝ ↦
      Q.coeff ω * Complex.exp (-2 * Real.pi * ((ω - ω₀ : ℝ) : ℂ) * (y : ℂ))
    have hR_eq : ∀ x : ℝ, R ((x : ℂ) + (y : ℂ) * Complex.I) =
        ∑' ω : ℝ, a_y ω * Complex.exp (2 * Real.pi * Complex.I * ((ω - ω₀ : ℝ) : ℂ) * (x : ℂ)) :=
      fun x ↦ by rw [hR_tsum]; exact tsum_congr fun ω ↦ by simp [a_y]
    have hmean := bohrMeanValue_tendsto_of_l1 (fun τ : ℝ ↦ a_y (ω₀ + τ))
      ((Equiv.addLeft ω₀).summable_iff.2 (ha_y_sum y (by linarith))) δ
    have hmean_rewrite :
        Tendsto
          (fun T : ℝ ↦
            ((2 * T : ℂ)⁻¹) * ∫ x : ℝ in (-T)..T,
              R ((x : ℂ) + (y : ℂ) * Complex.I) *
                Complex.exp (-2 * Real.pi * Complex.I * (δ : ℂ) * (x : ℂ)))
          atTop (𝓝 (a_y ω_ε)) := by
      have heq_fn : ∀ x : ℝ,
          (∑' τ : ℝ, a_y (ω₀ + τ) *
            Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ) * (x : ℂ))) *
            Complex.exp (-2 * Real.pi * Complex.I * (δ : ℂ) * (x : ℂ)) =
          R ((x : ℂ) + (y : ℂ) * Complex.I) *
            Complex.exp (-2 * Real.pi * Complex.I * (δ : ℂ) * (x : ℂ)) := fun x ↦ by
        rw [hR_eq x, ← (Equiv.addLeft ω₀).tsum_eq
          (fun ω : ℝ ↦
            a_y ω * Complex.exp (2 * Real.pi * Complex.I * ((ω - ω₀ : ℝ) : ℂ) * (x : ℂ)))]
        simp [Equiv.addLeft]
      simp_rw [heq_fn] at hmean
      rwa [add_sub_cancel ω₀ ω_ε] at hmean
    have hnorm_lim := hmean_rewrite.norm
    have ha_norm : ‖a_y ω_ε‖ = c_ε * Real.exp (-2 * Real.pi * δ * y) := by
      dsimp only [a_y, c_ε, δ]
      have hre : (-2 * Real.pi * ((ω_ε - ω₀ : ℝ) : ℂ) * (y : ℂ)).re =
          -2 * Real.pi * (ω_ε - ω₀) * y := by simp [Complex.mul_re]
      rw [norm_mul, Complex.norm_exp, hre]
    rw [ha_norm] at hnorm_lim
    refine le_of_tendsto hnorm_lim ((eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦ ?_)
    rw [norm_mul, norm_inv, show (2 * T : ℂ) = ((2 * T : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have hint_le : ‖∫ x : ℝ in (-T)..T,
        R ((x : ℂ) + (y : ℂ) * Complex.I) *
          Complex.exp (-2 * Real.pi * Complex.I * (δ : ℂ) * (x : ℂ))‖ ≤
        (C₂ * Real.exp (-κ * y)) * (2 * T) := by
      have habs : 2 * T = |T - -T| := by
        rw [show T - -T = 2 * T by ring, abs_of_pos (by linarith)]
      rw [habs]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun x _ ↦ ?_
      have hre : (-2 * Real.pi * Complex.I * (δ : ℂ) * (x : ℂ)).re = 0 := by simp [Complex.mul_re]
      rw [norm_mul, Complex.norm_exp, hre, Real.exp_zero, mul_one]
      exact hR_exp_bound y hy x
    exact (mul_le_mul_of_nonneg_left hint_le (by positivity)).trans_eq (by field_simp)
  let Y : ℝ := max 2 ((Real.log (C₂ / c_ε) + 1) / (κ - 2 * Real.pi * δ))
  have hgap_pos : 0 < κ - 2 * Real.pi * δ := by linarith
  have hY_mul : Real.log (C₂ / c_ε) + 1 ≤ (κ - 2 * Real.pi * δ) * Y := by
    have h1 : (Real.log (C₂ / c_ε) + 1) / (κ - 2 * Real.pi * δ) ≤ Y := le_max_right _ _
    rw [div_le_iff₀ hgap_pos] at h1
    linarith
  have hC₂_pos : 0 < C₂ := by positivity
  have hexp_lt : C₂ * Real.exp (-κ * Y) < c_ε * Real.exp (-2 * Real.pi * δ * Y) := by
    have hdiv : C₂ / c_ε < Real.exp (-2 * Real.pi * δ * Y) / Real.exp (-κ * Y) := by
      rw [← Real.exp_sub, ← Real.exp_log (div_pos hC₂_pos hc_ε_pos)]
      exact Real.exp_lt_exp.mpr (by linarith)
    linarith [(div_lt_div_iff₀ hc_ε_pos (Real.exp_pos _)).mp hdiv]
  linarith [hbohr_lower Y (le_max_left _ _)]

/-- If a Dirichlet series `Q` has only real zeros, then the supremum
`sSup (Function.support Q.coeff)` of its frequency support is attained
(`Q.coeff (sSup (Function.support Q.coeff)) ≠ 0`). -/
theorem DirichletSeries.coeff_sSup_ne_zero_of_hasOnlyRealZeros
    {Q : DirichletSeries} (hreal : HasOnlyRealZeros (Q : ℂ → ℂ)) :
    Q.coeff (sSup (Function.support Q.coeff)) ≠ 0 := by
  let Ω : Set ℝ := Function.support Q.coeff
  let Ω' : Set ℝ := Function.support Q.reflect.coeff
  have hΩ_ne : Ω.Nonempty := nonempty_support_coeff_of_hasOnlyRealZeros hreal
  have hΩ'_ne : Ω'.Nonempty :=
    nonempty_support_coeff_of_hasOnlyRealZeros (Q.hasOnlyRealZeros_reflect hreal)
  have hΩ_bdd : BddAbove Ω := (Q.isBounded_freqSet.subset Q.support_coeff_subset).bddAbove
  have hΩ'_bdd : BddBelow Ω' :=
    (Q.reflect.isBounded_freqSet.subset Q.reflect.support_coeff_subset).bddBelow
  have hs : sSup Ω = -sInf Ω' := by
    apply le_antisymm
    · refine csSup_le hΩ_ne fun ω hω ↦ le_neg.mpr <| csInf_le hΩ'_bdd ?_
      change Q.reflect.coeff (-ω) ≠ 0; rwa [Q.reflect_coeff, neg_neg]
    · refine neg_le.mpr <| le_csInf hΩ'_ne fun μ hμ ↦ neg_le.mp <| le_csSup hΩ_bdd ?_
      change Q.coeff (-μ) ≠ 0; rwa [← Q.reflect_coeff]
  rw [show sSup (Function.support Q.coeff) = -sInf (Function.support Q.reflect.coeff) from hs,
    ← Q.reflect_coeff]
  exact Q.reflect.coeff_sInf_ne_zero_of_hasOnlyRealZeros (Q.hasOnlyRealZeros_reflect hreal)

end Papers.arxiv_2411_07190
