module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grigorios Pavliotis, Renato Spacek, Gabriel
   Stoltz, Urbain Vaes, "Neural network approaches for variance reduction in fluctuation
   formulas", arXiv:2410.00278, https://arxiv.org/abs/2410.00278. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_00278.GeneralWeightsLemma
public import Papers.arxiv_2410_00278.HalfEinsteinVariance

import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Probability.Moments.Covariance
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Smooth Weighted Approximation and Corollary A.3 for General Lag Weights

This module extends Proposition 2.6 from $C^2([0, 1])$ lag weights to general measurable weights
with $\zeta_w < \infty$ for `arXiv:2410.00278v2` under standard Lean axioms:

1. **Smooth weighted $L^2((1 - u)\,\mathrm{d}u)$ approximation**
   (`exists_contDiffOn_heWeightFactor_sub_lt`): approximation of any measurable weight $w$ with
   $\zeta_w < \infty$ in $\int_0^1 (1 - u)(w(u) - w_\varepsilon(u))^2\,\mathrm{d}u < \varepsilon$
   by $w_\varepsilon \in C^2([0, 1])$ matching $w(0)$ at $0$.
2. **Corollary A.3 (`\label{corollary:generalization}`)**:
   `tendsto_variance_heSingle_of_heWeightFactorENNReal_lt_top` and
   `tendsto_variance_heEstimator_of_heWeightFactorENNReal_lt_top`, proving
   $\lim_{T \to \infty} \mathrm{Var}(\widehat{\rho}^{\mathrm{HE}}_{K, T}) =
   \frac{4\zeta_w}{K} \rho(f, f)\rho(g, g)$ for measurable weights continuous at $0$ with
   $\zeta_w < \infty$.

## Source correspondence

* `main.tex` (`arXiv:2410.00278v2`), Appendix A (`\label{corollary:generalization}`,
  lines 2092–2167).
-/

public section

noncomputable section

namespace Papers.arxiv_2410_00278

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Semigroups
open scoped NNReal ENNReal Topology InnerProductSpace Polynomial

/-! ### 1. Smooth weighted $L^2((1 - u)\,\mathrm{d}u)$ approximation -/

section SmoothApproximation

private def smoothCutoff (δ : ℝ) (u : ℝ) : ℝ :=
  Real.smoothTransition ((u - δ) / δ) * Real.smoothTransition ((1 - δ - u) / δ)

private lemma smoothCutoff_nonneg (δ u : ℝ) : 0 ≤ smoothCutoff δ u :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

private lemma smoothCutoff_le_one (δ u : ℝ) : smoothCutoff δ u ≤ 1 :=
  (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
    (Real.smoothTransition.nonneg _) zero_le_one).trans_eq (one_mul 1)

private lemma smoothCutoff_contDiff {δ : ℝ} : ContDiff ℝ 2 (smoothCutoff δ) :=
  ((Real.smoothTransition.contDiff (n := 2)).comp
    ((contDiff_id.sub contDiff_const).div_const δ)).mul
    ((Real.smoothTransition.contDiff (n := 2)).comp
      ((contDiff_const.sub contDiff_id).div_const δ))

private lemma smoothCutoff_eq_zero_of_le {δ u : ℝ} (hδ : 0 < δ) (hu : u ≤ δ) :
    smoothCutoff δ u = 0 := by
  simp [smoothCutoff, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu) hδ.le)]

private lemma smoothCutoff_eq_zero_of_ge {δ u : ℝ} (hδ : 0 < δ) (hu : 1 - δ ≤ u) :
    smoothCutoff δ u = 0 := by
  have h0 : Real.smoothTransition ((1 - δ - u) / δ) = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)
  rw [smoothCutoff, h0, mul_zero]

private lemma smoothCutoff_eq_one {δ u : ℝ} (hδ : 0 < δ) (hu1 : 2 * δ ≤ u) (hu2 : u ≤ 1 - 2 * δ) :
    smoothCutoff δ u = 1 := by
  have h1 : 1 ≤ (u - δ) / δ := (one_le_div hδ).mpr (by linarith)
  have h2 : 1 ≤ (1 - δ - u) / δ := (one_le_div hδ).mpr (by linarith)
  simp [smoothCutoff, Real.smoothTransition.one_of_one_le h1,
    Real.smoothTransition.one_of_one_le h2]

private lemma heWeightFactor_nonneg_of_integrableOn {w : ℝ → ℝ} :
    0 ≤ heWeightFactor w := by
  rw [heWeightFactor_def]
  exact intervalIntegral.integral_nonneg zero_le_one fun u hu ↦
    mul_nonneg (sub_nonneg.mpr hu.2) (sq_nonneg _)

/-- Any measurable lag weight $w$ with $\zeta_w < \infty$ can be approximated arbitrarily closely
in $L^2((0, 1), (1 - u)\,\mathrm{d}u)$ by a $C^2([0, 1])$ weight matching $w(0)$ at $0$. -/
theorem exists_contDiffOn_heWeightFactor_sub_lt {w : ℝ → ℝ}
    (hw_m : AEStronglyMeasurable w (volume.restrict (Ico 0 1)))
    (hw_fin : heWeightFactorENNReal w < ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ w_ε : ℝ → ℝ, ContDiffOn ℝ 2 w_ε (Icc 0 1) ∧ w_ε 0 = w 0 ∧
      heWeightFactor (fun u ↦ w u - w_ε u) < ε := by
  let Ω : ℝ → ℝ := (Ioo (0 : ℝ) 1).indicator fun u ↦ (w u - w 0) * Real.sqrt (1 - u)
  have hw_sq := integrableOn_one_sub_mul_sq_of_heWeightFactorENNReal_lt_top hw_m hw_fin
  have hΩ_sq_int : IntegrableOn (fun u ↦ (1 - u) * (w u - w 0) ^ 2) (Ioo 0 1) volume := by
    have hconst_int : IntegrableOn (fun u : ℝ ↦ (1 - u) * (w 0) ^ 2) (Ioo 0 1) volume :=
      ((by fun_prop : Continuous fun u : ℝ ↦ (1 - u) * (w 0) ^ 2).continuousOn.integrableOn_Icc
        |>.mono_set Ioo_subset_Icc_self)
    have hdom : IntegrableOn (fun u ↦ 2 * ((1 - u) * (w u) ^ 2) + 2 * ((1 - u) * (w 0) ^ 2))
        (Ioo 0 1) volume :=
      ((hw_sq.mono_set Ioo_subset_Ico_self).const_mul 2).add (hconst_int.const_mul 2)
    refine hdom.mono' (((continuousOn_const.sub continuousOn_id).aestronglyMeasurable
      measurableSet_Ioo).mul (((hw_m.mono_set Ioo_subset_Ico_self).sub
        aestronglyMeasurable_const).pow 2)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr hu.2.le) (sq_nonneg _))]
    have h1u : 0 ≤ 1 - u := sub_nonneg.mpr hu.2.le
    nlinarith [sq_nonneg (w u + w 0)]
  have hΩ_mem : MemLp Ω (ENNReal.ofReal 2) volume := by
    rw [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num]
    have hΩ_m : AEStronglyMeasurable Ω volume :=
      (aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr
        (((hw_m.mono_set Ioo_subset_Ico_self).sub aestronglyMeasurable_const).mul
          (Real.continuous_sqrt.comp
            (continuous_const.sub continuous_id)).aestronglyMeasurable)
    refine (memLp_two_iff_integrable_sq hΩ_m).mpr ?_
    have hsq_eq : (fun u ↦ (Ω u) ^ 2) = (Ioo (0 : ℝ) 1).indicator
        (fun u ↦ (1 - u) * (w u - w 0) ^ 2) := by
      ext u; by_cases hu : u ∈ Ioo (0 : ℝ) 1
      · simp only [Ω, indicator_of_mem hu, mul_pow, Real.sq_sqrt (sub_nonneg.mpr hu.2.le)]; ring
      · simp only [Ω, indicator_of_notMem hu, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow]
    rw [hsq_eq, integrable_indicator_iff measurableSet_Ioo]
    exact hΩ_sq_int
  have hη : 0 < ε / 12 := by positivity
  obtain ⟨g, hg_supp, hg_dist, hg_cont, _⟩ :=
    hΩ_mem.exists_hasCompactSupport_integral_rpow_sub_le (by norm_num : (0 : ℝ) < 2) hη
  have hg2_all : MemLp g 2 volume := hg_cont.memLp_of_hasCompactSupport hg_supp
  have hη2 : 0 < Real.sqrt (ε / 12) := Real.sqrt_pos.mpr hη
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 g hg_cont.continuousOn
    (Real.sqrt (ε / 12)) hη2
  obtain ⟨M, hM⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn p.continuous.continuousOn
  let M' : ℝ := max M 0 + 1
  have hM'_pos : 0 < M' := by positivity
  let δ : ℝ := min (1 / 8) (ε / (48 * M' ^ 2))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hp_cd : ContDiff ℝ 2 (fun u : ℝ ↦ p.eval u) := by
    rw [show (fun u : ℝ ↦ p.eval u) = fun u ↦ ∑ i ∈ p.support, p.coeff i * u ^ i from
      funext fun u ↦ by simp [Polynomial.eval_eq_sum, Polynomial.sum]]
    exact ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_id.pow i)
  let w_ε : ℝ → ℝ := fun u ↦ w 0 + smoothCutoff δ u * p.eval u / Real.sqrt (1 - u)
  refine ⟨w_ε, ?_, ?_, ?_⟩
  · intro u hu
    by_cases hlt : u < 1 - δ / 2
    · have h1u : 0 < 1 - u := by linarith [hδ_pos]
      have hsq_cd : ContDiffAt ℝ 2 (fun x : ℝ ↦ Real.sqrt (1 - x)) u :=
        (Real.contDiffAt_sqrt h1u.ne').comp u (contDiffAt_const.sub contDiffAt_id)
      have hcd : ContDiffAt ℝ 2 w_ε u :=
        contDiffAt_const.add (((smoothCutoff_contDiff.contDiffAt.mul
          hp_cd.contDiffAt).div hsq_cd (Real.sqrt_ne_zero'.mpr h1u)))
      exact hcd.contDiffWithinAt
    · have hgt : 1 - δ < u := by linarith [hδ_pos]
      have hev : w_ε =ᶠ[𝓝 u] fun _ ↦ w 0 :=
        Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun y hy ↦ by
          dsimp only [w_ε]
          rw [smoothCutoff_eq_zero_of_ge hδ_pos (le_of_lt hy), zero_mul, zero_div, add_zero]
      exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt
  · dsimp only [w_ε]
    rw [smoothCutoff_eq_zero_of_le hδ_pos hδ_pos.le, zero_mul, zero_div, add_zero]
  · have hstep1 : ∫ u in Ioo (0 : ℝ) 1, (Ω u - g u) ^ 2 ≤ ε / 12 := by
      have hnn : ∀ u : ℝ, 0 ≤ ‖Ω u - g u‖ ^ (2 : ℝ) := fun _ ↦ by positivity
      have hint_all : Integrable (fun u : ℝ ↦ ‖Ω u - g u‖ ^ (2 : ℝ)) volume := by
        have hmem_sub : MemLp (fun u ↦ Ω u - g u) 2 volume :=
          ((show ENNReal.ofReal (2 : ℝ) = 2 by norm_num) ▸ hΩ_mem).sub hg2_all
        simpa only [Real.rpow_two, Real.norm_eq_abs, sq_abs] using hmem_sub.integrable_sq
      have hsub := setIntegral_le_integral (s := Ioo 0 1) hint_all (.of_forall hnn)
      have hcongr : ∫ u in Ioo (0 : ℝ) 1, (Ω u - g u) ^ 2 =
          ∫ u in Ioo (0 : ℝ) 1, ‖Ω u - g u‖ ^ (2 : ℝ) :=
        setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ by
          rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
      rw [hcongr]
      exact hsub.trans hg_dist
    have hstep2 : ∫ u in Ioo (0 : ℝ) 1, (g u - p.eval u) ^ 2 ≤ ε / 12 := by
      have hint_gp : IntegrableOn (fun u ↦ (g u - p.eval u) ^ 2) (Ioo 0 1) volume :=
        (((hg_cont.sub p.continuous).pow 2).continuousOn.integrableOn_Icc).mono_set
          Ioo_subset_Icc_self
      calc ∫ u in Ioo (0 : ℝ) 1, (g u - p.eval u) ^ 2
          ≤ ∫ _ in Ioo (0 : ℝ) 1, (ε / 12) := by
            refine setIntegral_mono_on hint_gp (integrableOn_const (by simp)) measurableSet_Ioo
              fun u hu ↦ ?_
            have hlt := hp u (Ioo_subset_Icc_self hu)
            have hsq : |p.eval u - g u| ^ 2 ≤ (Real.sqrt (ε / 12)) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) hlt.le 2
            rw [Real.sq_sqrt hη.le, sq_abs] at hsq
            linarith [show (g u - p.eval u) ^ 2 = (p.eval u - g u) ^ 2 by ring]
        _ = ε / 12 := by simp [Real.volume_real_Ioo_of_le zero_le_one]
    have hstep3 : ∫ u in Ioo (0 : ℝ) 1, ((1 - smoothCutoff δ u) * p.eval u) ^ 2 ≤ ε / 12 := by
      have hcont_c : Continuous fun u : ℝ ↦ ((1 - smoothCutoff δ u) * p.eval u) ^ 2 :=
        (((continuous_const.sub smoothCutoff_contDiff.continuous).mul p.continuous).pow 2)
      let S : Set ℝ := Ioo 0 (2 * δ) ∪ Ioo (1 - 2 * δ) 1
      have hS_meas : MeasurableSet S := measurableSet_Ioo.union measurableSet_Ioo
      have hv1 : volume (Ioo (0 : ℝ) (2 * δ)) = ENNReal.ofReal (2 * δ) := by
        rw [Real.volume_Ioo, sub_zero]
      have hv2 : volume (Ioo (1 - 2 * δ) (1 : ℝ)) = ENNReal.ofReal (2 * δ) := by
        rw [Real.volume_Ioo, show (1 : ℝ) - (1 - 2 * δ) = 2 * δ by ring]
      have hfin_u : volume (Ioo (0 : ℝ) (2 * δ) ∪ Ioo (1 - 2 * δ) 1) < ⊤ :=
        (measure_union_le _ _).trans_lt (by
          rw [hv1, hv2]
          exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩)
      have hS_vol : volume.real S ≤ 4 * δ := by
        rw [Measure.real]
        have hle := measure_union_le (μ := volume) (Ioo (0 : ℝ) (2 * δ)) (Ioo (1 - 2 * δ) 1)
        have hsum_ne : volume (Ioo (0 : ℝ) (2 * δ)) + volume (Ioo (1 - 2 * δ) 1) ≠ ⊤ := by
          rw [hv1, hv2]
          exact ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩
        have hto := ENNReal.toReal_mono hsum_ne hle
        rw [hv1, hv2, ← ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.toReal_ofReal (by positivity)] at hto
        linarith
      have hbound_pt : ∀ u ∈ Ioo (0 : ℝ) 1,
          ((1 - smoothCutoff δ u) * p.eval u) ^ 2 ≤ S.indicator (fun _ ↦ M' ^ 2) u := by
        intro u hu
        by_cases hmid : 2 * δ ≤ u ∧ u ≤ 1 - 2 * δ
        · rw [smoothCutoff_eq_one hδ_pos hmid.1 hmid.2, sub_self, zero_mul, zero_pow two_ne_zero]
          exact indicator_nonneg (fun _ _ ↦ sq_nonneg M') u
        · have huS : u ∈ S := by
            by_cases h1 : u < 2 * δ
            · exact Or.inl ⟨hu.1, h1⟩
            · push Not at h1
              have h2 : 1 - 2 * δ < u := by
                by_contra hc; push Not at hc; exact hmid ⟨h1, hc⟩
              exact Or.inr ⟨h2, hu.2⟩
          rw [indicator_of_mem huS]
          have h1c : |1 - smoothCutoff δ u| ≤ 1 := by
            rw [abs_of_nonneg (sub_nonneg.mpr (smoothCutoff_le_one δ u))]
            linarith [smoothCutoff_nonneg δ u]
          have hpM : |p.eval u| ≤ M' := by
            have := hM u (Ioo_subset_Icc_self hu)
            rw [Real.norm_eq_abs] at this
            linarith [le_max_left M 0]
          have hmul : |(1 - smoothCutoff δ u) * p.eval u| ≤ M' := by
            rw [abs_mul]
            exact (mul_le_mul h1c hpM (abs_nonneg _) zero_le_one).trans_eq (one_mul M')
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hmul 2
      have hint_ind : IntegrableOn (S.indicator fun _ : ℝ ↦ M' ^ 2) (Ioo 0 1) volume :=
        (integrableOn_const (by simp : volume (Ioo (0 : ℝ) 1) ≠ ∞)).indicator hS_meas
      calc ∫ u in Ioo (0 : ℝ) 1, ((1 - smoothCutoff δ u) * p.eval u) ^ 2
          ≤ ∫ u in Ioo (0 : ℝ) 1, S.indicator (fun _ ↦ M' ^ 2) u :=
            setIntegral_mono_on (hcont_c.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
              hint_ind measurableSet_Ioo hbound_pt
        _ ≤ ∫ u, S.indicator (fun _ ↦ M' ^ 2) u :=
            setIntegral_le_integral
              (integrable_indicator_iff hS_meas |>.mpr (integrableOn_const hfin_u.ne))
              (.of_forall fun _ ↦ indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)
        _ = volume.real S * M' ^ 2 := by
            rw [integral_indicator hS_meas, setIntegral_const, smul_eq_mul]
        _ ≤ (4 * δ) * M' ^ 2 := mul_le_mul_of_nonneg_right hS_vol (sq_nonneg M')
        _ ≤ ε / 12 := by
            have hδ2 : δ ≤ ε / (48 * M' ^ 2) := min_le_right _ _
            have hM2 : 0 < M' ^ 2 := sq_pos_of_pos hM'_pos
            have := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hδ2 (by norm_num : (0 : ℝ) ≤ 4)) hM2.le
            have hEq : 4 * (ε / (48 * M' ^ 2)) * M' ^ 2 = ε / 12 := by
              field_simp [hM2.ne']; ring
            linarith
    have hdiff_eq : ∀ u ∈ Ioo (0 : ℝ) 1,
        (1 - u) * (w u - w_ε u) ^ 2 = (Ω u - smoothCutoff δ u * p.eval u) ^ 2 := by
      intro u hu
      have h1u : 0 < 1 - u := sub_pos.mpr hu.2
      have hsq_ne : Real.sqrt (1 - u) ≠ 0 := Real.sqrt_ne_zero'.mpr h1u
      dsimp only [Ω, w_ε]; rw [indicator_of_mem hu]
      have : (w u - (w 0 + smoothCutoff δ u * p.eval u / Real.sqrt (1 - u))) *
          Real.sqrt (1 - u) = (w u - w 0) * Real.sqrt (1 - u) - smoothCutoff δ u * p.eval u := by
        field_simp [hsq_ne]; ring
      calc (1 - u) * (w u - (w 0 + smoothCutoff δ u * p.eval u / Real.sqrt (1 - u))) ^ 2
          = ((w u - (w 0 + smoothCutoff δ u * p.eval u / Real.sqrt (1 - u))) *
              Real.sqrt (1 - u)) ^ 2 := by rw [mul_pow, Real.sq_sqrt h1u.le]; ring
        _ = ((w u - w 0) * Real.sqrt (1 - u) - smoothCutoff δ u * p.eval u) ^ 2 := by rw [this]
    have hstep_int1 : IntegrableOn (fun u ↦ (Ω u - g u) ^ 2) (Ioo 0 1) volume := by
      have hg2 : MemLp g 2 (volume.restrict (Ioo 0 1)) := hg2_all.restrict (Ioo 0 1)
      have hΩ2 : MemLp Ω 2 (volume.restrict (Ioo 0 1)) :=
        ((show ENNReal.ofReal (2 : ℝ) = 2 by norm_num) ▸ hΩ_mem).restrict _
      exact (hΩ2.sub hg2).integrable_sq
    have hstep_int2 : IntegrableOn (fun u ↦ (g u - p.eval u) ^ 2) (Ioo 0 1) volume :=
      (((hg_cont.sub p.continuous).pow 2).continuousOn.integrableOn_Icc).mono_set
        Ioo_subset_Icc_self
    have hstep_int3 : IntegrableOn (fun u ↦ ((1 - smoothCutoff δ u) * p.eval u) ^ 2)
        (Ioo 0 1) volume :=
      ((((continuous_const.sub smoothCutoff_contDiff.continuous).mul
        p.continuous).pow 2).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
    have hmain_int : IntegrableOn (fun u ↦ (Ω u - smoothCutoff δ u * p.eval u) ^ 2)
        (Ioo 0 1) volume := by
      have hdom := ((hstep_int1.const_mul 3).add (hstep_int2.const_mul 3)).add
        (hstep_int3.const_mul 3)
      refine hdom.mono' ((((show ENNReal.ofReal (2 : ℝ) = 2 by norm_num) ▸
        hΩ_mem).aestronglyMeasurable.restrict.sub
        (smoothCutoff_contDiff.continuous.mul p.continuous).aestronglyMeasurable).pow 2) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u _
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      dsimp only [Pi.add_apply]
      have hsplit : Ω u - smoothCutoff δ u * p.eval u =
          (Ω u - g u) + (g u - p.eval u) + (1 - smoothCutoff δ u) * p.eval u := by ring
      rw [hsplit]
      nlinarith [sq_nonneg ((Ω u - g u) - (g u - p.eval u)),
        sq_nonneg ((g u - p.eval u) - (1 - smoothCutoff δ u) * p.eval u),
        sq_nonneg ((Ω u - g u) - (1 - smoothCutoff δ u) * p.eval u)]
    rw [heWeightFactor_def, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, setIntegral_congr_fun measurableSet_Ioo hdiff_eq]
    have hle : ∫ u in Ioo (0 : ℝ) 1, (Ω u - smoothCutoff δ u * p.eval u) ^ 2 ≤
        ∫ u in Ioo (0 : ℝ) 1, (3 * (Ω u - g u) ^ 2 + 3 * (g u - p.eval u) ^ 2 +
          3 * ((1 - smoothCutoff δ u) * p.eval u) ^ 2) := by
      refine setIntegral_mono_on hmain_int
        (((hstep_int1.const_mul 3).add (hstep_int2.const_mul 3)).add (hstep_int3.const_mul 3))
        measurableSet_Ioo fun u _ ↦ ?_
      have hsplit : Ω u - smoothCutoff δ u * p.eval u =
          (Ω u - g u) + (g u - p.eval u) + (1 - smoothCutoff δ u) * p.eval u := by ring
      rw [hsplit]
      nlinarith [sq_nonneg ((Ω u - g u) - (g u - p.eval u)),
        sq_nonneg ((g u - p.eval u) - (1 - smoothCutoff δ u) * p.eval u),
        sq_nonneg ((Ω u - g u) - (1 - smoothCutoff δ u) * p.eval u)]
    have hadd1 := integral_add ((hstep_int1.const_mul 3).add (hstep_int2.const_mul 3))
      (hstep_int3.const_mul 3)
    have hadd2 := integral_add (hstep_int1.const_mul 3) (hstep_int2.const_mul 3)
    simp only [Pi.add_apply, integral_const_mul] at hadd1 hadd2
    linarith

end SmoothApproximation

/-! ### 2. Corollary A.3 (`\label{corollary:generalization}`) -/

section CorollaryA3

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
  {κ : Type*} [Fintype κ] {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : κ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}

private lemma abs_two_mul_covariance_le [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) {s : ℝ} (hs : 0 < s) :
    |2 * covariance X Y P| ≤ s * variance X P + s⁻¹ * variance Y P := by
  have hpos : 0 ≤ s ^ 2 * variance X P + 2 * s * covariance X Y P + variance Y P := by
    have h := variance_nonneg (s • X + Y) P
    rw [variance_add (hX.const_smul s) hY, variance_smul, covariance_smul_left] at h
    simpa [smul_eq_mul, mul_assoc] using h
  have hneg : 0 ≤ s ^ 2 * variance X P - 2 * s * covariance X Y P + variance Y P := by
    have h := variance_nonneg ((-s) • X + Y) P
    rw [variance_add (hX.const_smul (-s)) hY, variance_smul, covariance_smul_left, neg_sq] at h
    linarith
  rw [abs_le]
  have h1 : -(s * variance X P + s⁻¹ * variance Y P) =
      -(s ^ 2 * variance X P + variance Y P) / s := by field_simp [hs.ne']
  have h2 : s * variance X P + s⁻¹ * variance Y P =
      (s ^ 2 * variance X P + variance Y P) / s := by field_simp [hs.ne']
  constructor
  · rw [h1, div_le_iff₀ hs]; linarith
  · rw [h2, le_div_iff₀ hs]; linarith

private lemma heWeightFactorENNReal_sub_lt_top {w w' : ℝ → ℝ}
    (hw_m : AEStronglyMeasurable w (volume.restrict (Ico 0 1)))
    (hw_fin : heWeightFactorENNReal w < ⊤) (hw' : ContinuousOn w' (Icc 0 1)) :
    heWeightFactorENNReal (fun u ↦ w u - w' u) < ⊤ := by
  have hw_sq := integrableOn_one_sub_mul_sq_of_heWeightFactorENNReal_lt_top hw_m hw_fin
  have hw'_sq : IntegrableOn (fun u ↦ (1 - u) * (w' u) ^ 2) (Ico 0 1) volume :=
    (((continuousOn_const.sub continuousOn_id).mul (hw'.pow 2)).integrableOn_Icc).mono_set
      Ico_subset_Icc_self
  have hsub_sq : IntegrableOn (fun u ↦ (1 - u) * (w u - w' u) ^ 2) (Ico 0 1) volume := by
    refine ((hw_sq.const_mul 2).add (hw'_sq.const_mul 2)).mono'
      (((continuousOn_const.sub continuousOn_id).aestronglyMeasurable measurableSet_Ico).mul
        ((hw_m.sub ((hw'.mono Ico_subset_Icc_self).aestronglyMeasurable measurableSet_Ico)).pow 2))
      ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with u hu
    rw [Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr hu.2.le) (sq_nonneg _))]
    have h1u : 0 ≤ 1 - u := sub_nonneg.mpr hu.2.le
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (w u + w' u)]
  rw [heWeightFactorENNReal_def]
  refine lt_of_eq_of_lt (setLIntegral_congr_fun measurableSet_Ico fun u hu ↦ ?_)
    hsub_sq.hasFiniteIntegral
  rw [Real.eNorm_eq_ofReal (mul_nonneg (sub_nonneg.mpr hu.2.le) (sq_nonneg _))]

private lemma abs_heWeightFactor_sub_le {w w' : ℝ → ℝ}
    (hw_m : AEStronglyMeasurable w (volume.restrict (Ico 0 1)))
    (hw_fin : heWeightFactorENNReal w < ⊤) (hw' : ContinuousOn w' (Icc 0 1))
    {α : ℝ} (hα : 0 < α) :
    |heWeightFactor w - heWeightFactor w'| ≤
      α * heWeightFactor w + (1 + α⁻¹) * heWeightFactor (fun u ↦ w u - w' u) := by
  have hw_sq := integrableOn_one_sub_mul_sq_of_heWeightFactorENNReal_lt_top hw_m hw_fin
  have hw'_sq : IntegrableOn (fun u ↦ (1 - u) * (w' u) ^ 2) (Ico 0 1) volume :=
    (((continuousOn_const.sub continuousOn_id).mul (hw'.pow 2)).integrableOn_Icc).mono_set
      Ico_subset_Icc_self
  have hd_m : AEStronglyMeasurable (fun u ↦ w u - w' u) (volume.restrict (Ico 0 1)) :=
    hw_m.sub ((hw'.mono Ico_subset_Icc_self).aestronglyMeasurable measurableSet_Ico)
  have hd_sq := integrableOn_one_sub_mul_sq_of_heWeightFactorENNReal_lt_top hd_m
    (heWeightFactorENNReal_sub_lt_top hw_m hw_fin hw')
  have hdiff_int : IntegrableOn (fun u ↦ (1 - u) * (w u) ^ 2 - (1 - u) * (w' u) ^ 2)
      (Ioo 0 1) volume :=
    (hw_sq.mono_set Ioo_subset_Ico_self).sub (hw'_sq.mono_set Ioo_subset_Ico_self)
  have hrhs_int : IntegrableOn (fun u ↦ α * ((1 - u) * (w u) ^ 2) +
      (1 + α⁻¹) * ((1 - u) * (w u - w' u) ^ 2)) (Ioo 0 1) volume :=
    ((hw_sq.mono_set Ioo_subset_Ico_self).const_mul α).add
      ((hd_sq.mono_set Ioo_subset_Ico_self).const_mul (1 + α⁻¹))
  simp only [heWeightFactor_def, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]
  rw [← integral_sub (hw_sq.mono_set Ioo_subset_Ico_self) (hw'_sq.mono_set Ioo_subset_Ico_self)]
  calc |∫ u in Ioo (0 : ℝ) 1, ((1 - u) * (w u) ^ 2 - (1 - u) * (w' u) ^ 2)|
      ≤ ∫ u in Ioo (0 : ℝ) 1, |(1 - u) * (w u) ^ 2 - (1 - u) * (w' u) ^ 2| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ u in Ioo (0 : ℝ) 1,
          (α * ((1 - u) * (w u) ^ 2) + (1 + α⁻¹) * ((1 - u) * (w u - w' u) ^ 2)) := by
        refine setIntegral_mono_on hdiff_int.abs hrhs_int measurableSet_Ioo fun u hu ↦ ?_
        have h1u : 0 ≤ 1 - u := sub_nonneg.mpr hu.2.le
        have hpt : |(w u) ^ 2 - (w' u) ^ 2| ≤ α * (w u) ^ 2 + (1 + α⁻¹) * (w u - w' u) ^ 2 := by
          have h2ab : 2 * |w u| * |w u - w' u| ≤ α * (w u) ^ 2 + α⁻¹ * (w u - w' u) ^ 2 := by
            have h0 : 0 ≤ (α * |w u| - |w u - w' u|) ^ 2 / α := div_nonneg (sq_nonneg _) hα.le
            have h0' : (α * |w u| - |w u - w' u|) ^ 2 / α =
                α * (w u) ^ 2 - 2 * |w u| * |w u - w' u| + α⁻¹ * (w u - w' u) ^ 2 := by
              rw [sub_sq, mul_pow, sq_abs, sq_abs]; field_simp [hα.ne']
            linarith
          have hid : (w u) ^ 2 - (w' u) ^ 2 = 2 * w u * (w u - w' u) - (w u - w' u) ^ 2 := by ring
          rw [hid]
          calc |2 * w u * (w u - w' u) - (w u - w' u) ^ 2|
              ≤ |2 * w u * (w u - w' u)| + |(w u - w' u) ^ 2| := abs_sub _ _
            _ = 2 * |w u| * |w u - w' u| + (w u - w' u) ^ 2 := by
                rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
                  abs_of_nonneg (sq_nonneg (w u - w' u))]
            _ ≤ α * (w u) ^ 2 + (1 + α⁻¹) * (w u - w' u) ^ 2 := by linarith
        rw [← mul_sub, abs_mul, abs_of_nonneg h1u]
        exact (mul_le_mul_of_nonneg_left hpt h1u).trans_eq (by ring)
    _ = α * (∫ u in Ioo (0 : ℝ) 1, (1 - u) * (w u) ^ 2) +
          (1 + α⁻¹) * (∫ u in Ioo (0 : ℝ) 1, (1 - u) * (w u - w' u) ^ 2) := by
        rw [integral_add ((hw_sq.mono_set Ioo_subset_Ico_self).const_mul α)
          ((hd_sq.mono_set Ioo_subset_Ico_self).const_mul (1 + α⁻¹)),
          integral_const_mul, integral_const_mul]

/-- Single-trajectory ($K = 1$) asymptotic half-Einstein variance limit for general measurable lag
weights $w$ continuous at $0$ with finite weight factor $\zeta_w < \infty$:
$\lim_{T \to \infty} \mathrm{Var}(\widehat{\rho}^{\mathrm{HE}}_{1, T}) =
4 \zeta_w \rho(f, f) \rho(g, g)$. -/
theorem tendsto_variance_heSingle_of_heWeightFactorENNReal_lt_top
    (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam) {L4 lam4 : ℝ}
    (hdec4 : SemigroupDecayL4 D L4 lam4)
    {f g : 𝒳 → ℝ} (hf : MemLpZero f 4 μ) (hg : MemLpZero g 4 μ)
    (hF_L4 : MemLp ((D.poissonSol hdec hf.to_two : Lp ℝ 2 μ) : 𝒳 → ℝ) 4 μ)
    (hG_L4 : MemLp ((D.poissonSol hdec hg.to_two : Lp ℝ 2 μ) : 𝒳 → ℝ) 4 μ)
    (hchiF : MemLp (D.chi (D.poissonSol hdec hf.to_two)) 2 μ)
    (hchiG : MemLp (D.chi (D.poissonSol hdec hg.to_two)) 4 μ)
    {w : ℝ → ℝ} (hw_m : AEStronglyMeasurable w (volume.restrict (Ico 0 1)))
    (hw0 : ContinuousWithinAt w (Ico 0 1) 0) (hw_fin : heWeightFactorENNReal w < ⊤) :
    Tendsto (fun T : ℝ ↦ variance (heSingle D w f g T) P) atTop
      (𝓝 (4 * heWeightFactor w * D.transportCoeff hdec hf.to_two hf.to_two *
        D.transportCoeff hdec hg.to_two hg.to_two)) := by
  have := D.isProbabilityMeasure
  let ρf := D.transportCoeff hdec hf.to_two hf.to_two
  let ρg := D.transportCoeff hdec hg.to_two hg.to_two
  let ζ := heWeightFactor w
  let V := 4 * ζ * ρf * ρg
  have hζ_nn : 0 ≤ ζ := heWeightFactor_nonneg_of_integrableOn
  have hρf_nn : 0 ≤ ρf := D.transportCoeff_self_nonneg hdec hf.to_two
  have hρg_nn : 0 ≤ ρg := D.transportCoeff_self_nonneg hdec hg.to_two
  let M : ℝ := 4 * ρf * ρg + 1
  have hM_pos : 0 < M := by positivity
  let Cfg : ℝ := L4 ^ 2 * (eLpNorm f 4 μ).toReal ^ 2 * (eLpNorm g 4 μ).toReal ^ 2 * (4 / lam4 ^ 2)
  have hCfg_nn : 0 ≤ Cfg := by have := hdec4.lam4_pos; positivity
  rw [Metric.tendsto_atTop]
  intro η hη
  let B : ℝ := M * (2 * ζ + 3) + 1
  have hB_pos : 0 < B := by positivity
  let s : ℝ := min 1 (η / (4 * B))
  have hs_pos : 0 < s := lt_min one_pos (by positivity)
  let α : ℝ := η / (8 * M * (ζ + 1))
  have hα_pos : 0 < α := by positivity
  let ε : ℝ := min (1 / 2) (min (η / (16 * M * (1 + α⁻¹))) (η / (8 * (1 + s⁻¹) * (Cfg + 1))))
  have hε_pos : 0 < ε := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  obtain ⟨w_ε, hw_ε_cd, hw_ε0, hclose⟩ :=
    exists_contDiffOn_heWeightFactor_sub_lt hw_m hw_fin hε_pos
  let d : ℝ → ℝ := fun u ↦ w u - w_ε u
  have hw_ε_m : AEStronglyMeasurable w_ε (volume.restrict (Ico 0 1)) :=
    (hw_ε_cd.continuousOn.mono Ico_subset_Icc_self).aestronglyMeasurable measurableSet_Ico
  have hd_m : AEStronglyMeasurable d (volume.restrict (Ico 0 1)) := hw_m.sub hw_ε_m
  have hd_fin : heWeightFactorENNReal d < ⊤ :=
    heWeightFactorENNReal_sub_lt_top hw_m hw_fin hw_ε_cd.continuousOn
  have hw_ε_abs : IntegrableOn (fun u ↦ (1 - u) * |w_ε u|) (Ico 0 1) volume :=
    (((continuousOn_const.sub continuousOn_id).mul
      hw_ε_cd.continuousOn.abs).integrableOn_Icc).mono_set Ico_subset_Icc_self
  have hd_abs := integrableOn_one_sub_mul_abs_of_heWeightFactorENNReal_lt_top hd_m hd_fin
  have hd0 : ContinuousWithinAt d (Ico 0 1) 0 :=
    hw0.sub ((hw_ε_cd.continuousOn 0 ⟨le_rfl, zero_le_one⟩).mono Ico_subset_Icc_self)
  have hd_zero : d 0 = 0 := sub_eq_zero.mpr hw_ε0.symm
  have hlim_r := tendsto_variance_heSingle_of_contDiffOn D hdec hf hg hF_L4 hG_L4 hchiF hchiG
    hw_ε_cd
  have hls_d := limsup_variance_heSingle_le D hdec4 hd_m hd0 hd_fin hf hg
  have hls_d' : limsup (fun T : ℝ ↦ variance (heSingle D d f g T) P) atTop < (Cfg + 1) * ε := by
    rw [hd_zero, abs_zero, zero_pow two_ne_zero, zero_div, zero_add] at hls_d
    have h1 : L4 ^ 2 * (eLpNorm f 4 μ).toReal ^ 2 * (eLpNorm g 4 μ).toReal ^ 2 *
        (4 / lam4 ^ 2 * heWeightFactor d) = Cfg * heWeightFactor d := by dsimp only [Cfg]; ring
    rw [h1] at hls_d
    exact hls_d.trans_lt (by nlinarith [hclose, hε_pos, hCfg_nn])
  have hbdd_d : IsBoundedUnder (· ≤ ·) atTop (fun T : ℝ ↦ variance (heSingle D d f g T) P) := by
    have hcont_Ici : ContinuousWithinAt d (Ici 0) 0 := hd0.mono_of_mem_nhdsWithin
      (mem_nhdsWithin.mpr ⟨Iio 1, isOpen_Iio, zero_lt_one, fun _ ⟨h1, h2⟩ ↦ ⟨h2, h1⟩⟩)
    have hIcc : IntegrableOn (fun u ↦ |d u| * (1 - u)) (Icc 0 1) volume := by
      rw [← Ico_union_right zero_le_one, integrableOn_union]
      exact ⟨hd_abs.congr_fun (fun _ _ ↦ mul_comm _ _) measurableSet_Ico,
        integrableOn_singleton (hx := by simp)⟩
    have hA2 := (tendsto_mul_integral_exp_atTop hdec4.lam4_pos hIcc
      (hcont_Ici.abs.mul (continuousWithinAt_const.sub continuousWithinAt_id))).pow 2
    have hevA : ∀ᶠ T : ℝ in atTop,
        (T * ∫ u in (0 : ℝ)..1, |d u| * (1 - u) * Real.exp (-lam4 * T * u)) ^ 2 ≤ 1 := by
      have := hA2.eventually (gt_mem_nhds (by simp [hd_zero] :
        (lam4⁻¹ * (|d 0| * (1 - 0))) ^ 2 < 1))
      exact this.mono fun _ h ↦ h.le
    refine ⟨L4 ^ 2 * (eLpNorm f 4 μ).toReal ^ 2 * (eLpNorm g 4 μ).toReal ^ 2 *
        (1 + 4 / lam4 ^ 2 * heWeightFactor d), ?_⟩
    rw [Filter.eventually_map]
    filter_upwards [eventually_gt_atTop (0 : ℝ), hevA] with T hT hA
    have hmem_d := memLp_two_heSingle_of_integrableOn_one_sub_mul_abs D hd_m hd_abs hf.memLp
      hg.memLp hT
    have hv := ((variance_eq_sub hmem_d).trans_le (sub_le_self _ (sq_nonneg _))).trans
      (integral_sq_heSingle_le D hdec4 hd_m hd_fin hf hg hT)
    refine hv.trans (mul_le_mul_of_nonneg_left (add_le_add hA le_rfl) (by positivity))
  have hev_d : ∀ᶠ T : ℝ in atTop, variance (heSingle D d f g T) P < (Cfg + 1) * ε :=
    eventually_lt_of_limsup_lt hls_d' hbdd_d
  let V_ε : ℝ := 4 * heWeightFactor w_ε * ρf * ρg
  have hev_r : ∀ᶠ T : ℝ in atTop, |variance (heSingle D w_ε f g T) P - V_ε| < min (η / 4) 1 := by
    obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp hlim_r (min (η / 4) 1)
      (lt_min (by positivity) one_pos)
    exact eventually_atTop.mpr ⟨T₁, fun T hT ↦ by simpa only [Real.dist_eq] using hT₁ T hT⟩
  have hζ_diff : |heWeightFactor w - heWeightFactor w_ε| ≤ α * ζ + (1 + α⁻¹) * ε := by
    have h1 := abs_heWeightFactor_sub_le hw_m hw_fin hw_ε_cd.continuousOn hα_pos
    have h2 : 0 ≤ 1 + α⁻¹ := by positivity
    nlinarith [hclose]
  have hζ_ε_le : heWeightFactor w_ε ≤ 2 * ζ + 3 := by
    have h1 := abs_heWeightFactor_sub_le hw_m hw_fin hw_ε_cd.continuousOn one_pos
    have hε1 : ε ≤ 1 / 2 := min_le_left _ _
    have hsub := neg_le_of_abs_le h1
    nlinarith [hclose, hε1]
  have hV_diff : |V_ε - V| < η / 4 := by
    have h1 : |V_ε - V| = 4 * ρf * ρg * |heWeightFactor w - heWeightFactor w_ε| := by
      rw [show V_ε - V = -(4 * ρf * ρg * (heWeightFactor w - heWeightFactor w_ε)) by
        dsimp only [V_ε, V, ζ]; ring, abs_neg, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ 4 * ρf * ρg)]
    have hM_ge : 4 * ρf * ρg ≤ M := by dsimp only [M]; linarith
    have hα_term : M * (α * ζ) < η / 8 := by
      have : M * (α * ζ) = (η / 8) * (ζ / (ζ + 1)) := by
        dsimp only [α]; field_simp [hM_pos.ne', (show ζ + 1 ≠ 0 by positivity)]
      rw [this]
      have hfrac : ζ / (ζ + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      nlinarith
    have hε_term : M * ((1 + α⁻¹) * ε) ≤ η / 16 := by
      have hε_le : ε ≤ η / (16 * M * (1 + α⁻¹)) :=
        (min_le_right _ _).trans (min_le_left _ _)
      have hpos : 0 < 1 + α⁻¹ := by positivity
      calc M * ((1 + α⁻¹) * ε)
          ≤ M * ((1 + α⁻¹) * (η / (16 * M * (1 + α⁻¹)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hε_le hpos.le) hM_pos.le
        _ = η / 16 := by field_simp [hM_pos.ne', hpos.ne']
    rw [h1]
    calc 4 * ρf * ρg * |heWeightFactor w - heWeightFactor w_ε|
        ≤ M * (α * ζ + (1 + α⁻¹) * ε) :=
          mul_le_mul hM_ge hζ_diff (abs_nonneg _) hM_pos.le
      _ = M * (α * ζ) + M * ((1 + α⁻¹) * ε) := mul_add _ _ _
      _ < η / 4 := by linarith
  have hev_all : ∀ᶠ T : ℝ in atTop,
      |variance (heSingle D w f g T) P - V| < η := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hev_r, hev_d] with T hT hr hd
    have hmem_r := memLp_two_heSingle_of_integrableOn_one_sub_mul_abs D hw_ε_m hw_ε_abs hf.memLp
      hg.memLp hT
    have hmem_d := memLp_two_heSingle_of_integrableOn_one_sub_mul_abs D hd_m hd_abs hf.memLp
      hg.memLp hT
    have hadd_ae : heSingle D w f g T =ᵐ[P]
        fun ω ↦ heSingle D w_ε f g T ω + heSingle D d f g T ω := by
      have hw_eq : w = fun u ↦ w_ε u + d u := funext fun u ↦ by dsimp only [d]; ring
      conv_lhs => rw [hw_eq]
      exact heSingle_add_ae_eq D hw_ε_m hd_m hw_ε_abs hd_abs hf.to_two.memLp hg.to_two.memLp hT
    have hv_eq : variance (heSingle D w f g T) P - variance (heSingle D w_ε f g T) P =
        variance (heSingle D d f g T) P +
          2 * covariance (heSingle D w_ε f g T) (heSingle D d f g T) P := by
      rw [variance_congr hadd_ae,
        show (fun ω ↦ heSingle D w_ε f g T ω + heSingle D d f g T ω) =
          heSingle D w_ε f g T + heSingle D d f g T from rfl,
        variance_add hmem_r hmem_d]
      ring
    have hv_diff : |variance (heSingle D w f g T) P - variance (heSingle D w_ε f g T) P| ≤
        s * variance (heSingle D w_ε f g T) P + (1 + s⁻¹) * variance (heSingle D d f g T) P := by
      rw [hv_eq]
      calc |variance (heSingle D d f g T) P +
              2 * covariance (heSingle D w_ε f g T) (heSingle D d f g T) P|
          ≤ |variance (heSingle D d f g T) P| +
              |2 * covariance (heSingle D w_ε f g T) (heSingle D d f g T) P| := abs_add_le _ _
        _ ≤ variance (heSingle D d f g T) P +
              (s * variance (heSingle D w_ε f g T) P + s⁻¹ * variance (heSingle D d f g T) P) := by
            rw [abs_of_nonneg (variance_nonneg _ _)]
            exact add_le_add le_rfl (abs_two_mul_covariance_le hmem_r hmem_d hs_pos)
        _ = s * variance (heSingle D w_ε f g T) P +
              (1 + s⁻¹) * variance (heSingle D d f g T) P := by ring
    have hr_le : variance (heSingle D w_ε f g T) P ≤ B := by
      have hV_ε_le : V_ε ≤ M * (2 * ζ + 3) := by
        dsimp only [V_ε]
        have hζ_ε_nn : 0 ≤ heWeightFactor w_ε := heWeightFactor_nonneg_of_integrableOn
        have h1 : 4 * heWeightFactor w_ε * ρf * ρg = (4 * ρf * ρg) * heWeightFactor w_ε := by ring
        rw [h1]
        exact mul_le_mul (by dsimp only [M]; linarith) hζ_ε_le hζ_ε_nn hM_pos.le
      have hr1 : variance (heSingle D w_ε f g T) P - V_ε < 1 :=
        (le_abs_self _).trans_lt (hr.trans_le (min_le_right _ _))
      dsimp only [B]; linarith
    have hs_term : s * variance (heSingle D w_ε f g T) P ≤ η / 4 := by
      have hs_le : s ≤ η / (4 * B) := min_le_right _ _
      calc s * variance (heSingle D w_ε f g T) P
          ≤ (η / (4 * B)) * B := mul_le_mul hs_le hr_le (variance_nonneg _ _) (by positivity)
        _ = η / 4 := by field_simp [hB_pos.ne']
    have hd_term : (1 + s⁻¹) * variance (heSingle D d f g T) P < η / 4 := by
      have hε_le : ε ≤ η / (8 * (1 + s⁻¹) * (Cfg + 1)) :=
        (min_le_right _ _).trans (min_le_right _ _)
      have hs1_pos : 0 < 1 + s⁻¹ := by positivity
      have hC1_pos : 0 < Cfg + 1 := by positivity
      calc (1 + s⁻¹) * variance (heSingle D d f g T) P
          < (1 + s⁻¹) * ((Cfg + 1) * ε) := mul_lt_mul_of_pos_left hd hs1_pos
        _ ≤ (1 + s⁻¹) * ((Cfg + 1) * (η / (8 * (1 + s⁻¹) * (Cfg + 1)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hε_le hC1_pos.le) hs1_pos.le
        _ = η / 8 := by field_simp [hs1_pos.ne', hC1_pos.ne']
        _ < η / 4 := by linarith
    have hr_η : |variance (heSingle D w_ε f g T) P - V_ε| < η / 4 :=
      hr.trans_le (min_le_left _ _)
    have htri : |variance (heSingle D w f g T) P - V| ≤
        |variance (heSingle D w f g T) P - variance (heSingle D w_ε f g T) P| +
          |variance (heSingle D w_ε f g T) P - V_ε| + |V_ε - V| := by
      calc |variance (heSingle D w f g T) P - V|
          = |(variance (heSingle D w f g T) P - variance (heSingle D w_ε f g T) P) +
              ((variance (heSingle D w_ε f g T) P - V_ε) + (V_ε - V))| := by ring_nf
        _ ≤ |variance (heSingle D w f g T) P - variance (heSingle D w_ε f g T) P| +
              |(variance (heSingle D w_ε f g T) P - V_ε) + (V_ε - V)| := abs_add_le _ _
        _ ≤ |variance (heSingle D w f g T) P - variance (heSingle D w_ε f g T) P| +
              (|variance (heSingle D w_ε f g T) P - V_ε| + |V_ε - V|) :=
            add_le_add le_rfl (abs_add_le _ _)
        _ = _ := by ring
    linarith
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hev_all
  exact ⟨T₀, fun T hT ↦ by simpa only [Real.dist_eq] using hT₀ T hT⟩

/-- $K$-replica asymptotic half-Einstein variance limit for general measurable lag weights $w$
continuous at $0$ with finite weight factor $\zeta_w < \infty$:
$\lim_{T \to \infty} \mathrm{Var}(\widehat{\rho}^{\mathrm{HE}}_{K, T}) =
\frac{4\zeta_w}{K} \rho(f, f) \rho(g, g)$. -/
theorem tendsto_variance_heEstimator_of_heWeightFactorENNReal_lt_top
    {D : StationaryItoDiffusion μ ℱ W P} {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam) {L4 lam4 : ℝ}
    (hdec4 : SemigroupDecayL4 D L4 lam4) {K : ℕ} [NeZero K] {Ω_rep : Type*}
    [MeasurableSpace Ω_rep] {X : Fin K → ℝ≥0 → Ω_rep → 𝒳} {P_rep : Measure Ω_rep}
    (hrep : IsIIDReplicas D X P_rep)
    {f g : 𝒳 → ℝ} (hf : MemLpZero f 4 μ) (hg : MemLpZero g 4 μ)
    (hF_L4 : MemLp ((D.poissonSol hdec hf.to_two : Lp ℝ 2 μ) : 𝒳 → ℝ) 4 μ)
    (hG_L4 : MemLp ((D.poissonSol hdec hg.to_two : Lp ℝ 2 μ) : 𝒳 → ℝ) 4 μ)
    (hchiF : MemLp (D.chi (D.poissonSol hdec hf.to_two)) 2 μ)
    (hchiG : MemLp (D.chi (D.poissonSol hdec hg.to_two)) 4 μ)
    {w : ℝ → ℝ} (hw_m : AEStronglyMeasurable w (volume.restrict (Ico 0 1)))
    (hw0 : ContinuousWithinAt w (Ico 0 1) 0) (hw_fin : heWeightFactorENNReal w < ⊤) :
    Tendsto (fun T : ℝ ↦ variance (heEstimator X w f g T) P_rep) atTop
      (𝓝 (4 * heWeightFactor w / (K : ℝ) * D.transportCoeff hdec hf.to_two hf.to_two *
        D.transportCoeff hdec hg.to_two hg.to_two)) := by
  have hw_abs := integrableOn_one_sub_mul_abs_of_heWeightFactorENNReal_lt_top hw_m hw_fin
  have hlim := (tendsto_variance_heSingle_of_heWeightFactorENNReal_lt_top D hdec hdec4 hf hg hF_L4
    hG_L4 hchiF hchiG hw_m hw0 hw_fin).const_mul (K : ℝ)⁻¹
  refine (show Tendsto _ atTop (𝓝 _) by
    simpa only [div_eq_inv_mul, mul_assoc, mul_left_comm (K : ℝ)⁻¹] using hlim).congr'
    ((eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦ by
      dsimp only
      exact (variance_heEstimator_eq_heSingle hrep
        (memLp_two_heSingle_of_integrableOn_one_sub_mul_abs D hw_m hw_abs hf.memLp hg.memLp
          hT)).symm)

end CorollaryA3

end Papers.arxiv_2410_00278
end
end
