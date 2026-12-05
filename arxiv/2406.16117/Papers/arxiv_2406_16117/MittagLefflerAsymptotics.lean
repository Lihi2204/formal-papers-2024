module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah M. MacKay, "Non-Equilibrium Noise in
   V-Shape Linear Well Profiles", arXiv:2406.16117 (v1), https://arxiv.org/abs/2406.16117.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_16117.FractionalFokkerPlanck

import PaperLib.Analysis.SpecialFunctions.MittagLefflerBounds
import PaperLib.Analysis.SpecialFunctions.MittagLefflerDecay
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.NonIntegrable

/-!
# Mittag--Leffler Asymptotics and Non-Integrability for $1 < \alpha < 2$

Formalizes the asymptotic representations of $E_a(-t^a)$ (`\label{normal}`, Eq. 22) and the
divergence of the un-truncated Mittag--Leffler steady-state profile for $1 < \alpha < 2$ in
Section 3 of Noah M. MacKay, *Non-Equilibrium Noise in V-Shape Linear Well Profiles*
(`arXiv:2406.16117v1`).

## Main declarations

- `smallTimeAsymp`, `largeTimeAsymp`: small-$t$ stretched-exponential representation
  $e_a^0(t) = \exp(-t^a / \Gamma(1 + a))$ and large-$t$ algebraic tail
  $e_a^\infty(t) = t^{-a} / \Gamma(1 - a)$ of $E_a(-t^a)$ (`\label{normal}`, Eq. 22).
- `tendsto_mittagLefflerOne_sub_smallTimeAsymp_div_rpow`,
  `tendsto_mittagLefflerOne_div_smallTimeAsymp_zero_right`: first-order small-$t$ asymptotic
  equivalence $E_a(-t^a) - e_a^0(t) = o(t^a)$ and $E_a(-t^a) / e_a^0(t) \to 1$ as $t \to 0^+$.
- `tendsto_rpow_mul_mittagLefflerOne_neg_rpow_atTop`,
  `tendsto_mittagLefflerOne_div_largeTimeAsymp_atTop`: large-$t$ Mainardi algebraic tail
  asymptotic $t^a E_a(-t^a) \to \Gamma(1 - a)^{-1}$ and $E_a(-t^a) / e_a^\infty(t) \to 1$ as
  $t \to \infty$ for $0 < a < 1$.
- `exists_smallTimeAsymp_le_largeTimeAsymp_near_zero`,
  `exists_smallTimeAsymp_le_largeTimeAsymp_atTop`, `not_forall_smallTimeAsymp_le_largeTimeAsymp`:
  ordering $e_a^0(t) \le e_a^\infty(t)$ for sufficiently small and sufficiently large $t > 0$,
  together with failure at intermediate $t$ near $a \to 1^-$.
- `not_integrable_steadyMittagLefflerProfile`: divergence of
  $\int_{-\infty}^\infty E_{\alpha - 1}(-(F/\sigma^\alpha)|x|^{\alpha - 1})\,dx$ for
  $1 < \alpha < 2$.

## Source correspondence

- `main.tex` (`\label{normal}`, Eq. 22).
-/

public section

open Filter MeasureTheory Set
open scoped Real Topology

namespace Papers.arxiv_2406_16117

/-! ### Small-$t$ and Large-$t$ Asymptotic Representations (`\label{normal}`, Eq. 22) -/

/-- Small-$t$ stretched-exponential asymptotic representation
$e_a^0(t) = \exp(-t^a / \Gamma(1 + a))$ of $E_a(-t^a)$ (Eq. 22a). -/
noncomputable def smallTimeAsymp (a t : ℝ) : ℝ :=
  Real.exp (-(t ^ a / Real.Gamma (1 + a)))

/-- Definitional unfolding of `smallTimeAsymp`. -/
lemma smallTimeAsymp_def (a t : ℝ) :
    smallTimeAsymp a t = Real.exp (-(t ^ a / Real.Gamma (1 + a))) := by
  rw [smallTimeAsymp]

/-- Large-$t$ power-law asymptotic representation $e_a^\infty(t) = t^{-a} / \Gamma(1 - a)$ of
$E_a(-t^a)$ (Eq. 22b). -/
noncomputable def largeTimeAsymp (a t : ℝ) : ℝ :=
  t ^ (-a) / Real.Gamma (1 - a)

/-- Definitional unfolding of `largeTimeAsymp`. -/
lemma largeTimeAsymp_def (a t : ℝ) :
    largeTimeAsymp a t = t ^ (-a) / Real.Gamma (1 - a) := by
  rw [largeTimeAsymp]

private lemma tendsto_rpow_nhdsGT_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ ↦ t ^ a) (𝓝[>] 0) (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · have hc : ContinuousWithinAt (fun t : ℝ ↦ t ^ a) (Ioi 0) 0 :=
      (Real.continuous_rpow_const ha.le).continuousWithinAt
    simpa only [Real.zero_rpow ha.ne'] using hc.tendsto
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact Real.rpow_pos_of_pos ht a

/-- First-order small-$t$ asymptotic equivalence (Eq. 22a): for $a > 0$,
$(E_a(-t^a) - e_a^0(t)) / t^a \to 0$ as $t \to 0^+$. -/
theorem tendsto_mittagLefflerOne_sub_smallTimeAsymp_div_rpow {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ ↦ (Real.mittagLefflerOne a (-t ^ a) - smallTimeAsymp a t) / t ^ a)
      (𝓝[>] 0) (𝓝 0) := by
  have hG : 0 < Real.Gamma (1 + a) := Real.Gamma_pos_of_pos (by linarith)
  let h : ℝ → ℝ := fun u ↦ Real.mittagLefflerOne a (-u) - Real.exp (-(u / Real.Gamma (1 + a)))
  have hd_ml : HasDerivAt (fun u : ℝ ↦ Real.mittagLefflerOne a (-u))
      (-(Real.Gamma (1 + a))⁻¹) 0 := by
    have hd1 : HasDerivAt (Real.mittagLeffler a 1) (Real.prabhakar a (a + 1) 2 0) 0 :=
      Real.hasDerivAt_mittagLeffler ha 1 0
    have hd2 : HasDerivAt (Real.mittagLefflerOne a) (Real.Gamma (1 + a))⁻¹ 0 := by
      rw [show Real.mittagLefflerOne a = Real.mittagLeffler a 1 from
        funext fun _ ↦ Real.mittagLefflerOne_def _ _,
        show (Real.Gamma (1 + a))⁻¹ = Real.prabhakar a (a + 1) 2 0 by
          rw [Real.prabhakar_zero, add_comm a 1]]
      exact hd1
    have hd2_neg : HasDerivAt (Real.mittagLefflerOne a) (Real.Gamma (1 + a))⁻¹ (-(0 : ℝ)) := by
      simpa only [neg_zero] using hd2
    have hd3 := hd2_neg.comp 0 (hasDerivAt_neg (0 : ℝ))
    refine hd3.congr_deriv ?_
    ring
  have hd_exp : HasDerivAt (fun u : ℝ ↦ Real.exp (-(u / Real.Gamma (1 + a))))
      (-(Real.Gamma (1 + a))⁻¹) 0 := by
    have hd1 : HasDerivAt (fun u : ℝ ↦ -(u / Real.Gamma (1 + a)))
        (-(Real.Gamma (1 + a))⁻¹) 0 := by
      have hd0 := ((hasDerivAt_id (0 : ℝ)).div_const (Real.Gamma (1 + a))).neg
      refine hd0.congr_deriv ?_
      ring
    have hd2 := (Real.hasDerivAt_exp (-(0 / Real.Gamma (1 + a)))).comp 0 hd1
    refine hd2.congr_deriv ?_
    simp [Real.exp_zero]
  have hd_h : HasDerivAt h 0 0 := by
    refine (hd_ml.sub hd_exp).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
    ring
  have hslope := hd_h.tendsto_slope_zero_right
  have hh0 : h 0 = 0 := by
    simp [h, Real.mittagLefflerOne_zero, zero_div, neg_zero, Real.exp_zero]
  have hcomp := hslope.comp (tendsto_rpow_nhdsGT_zero ha)
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t _
  dsimp only [Function.comp_apply]
  rw [zero_add, hh0, sub_zero, smul_eq_mul, inv_mul_eq_div]
  simp only [h, smallTimeAsymp_def]

/-- Small-$t$ ratio limit (Eq. 22a): for $a > 0$, $E_a(-t^a) / e_a^0(t) \to 1$ as $t \to 0^+$. -/
theorem tendsto_mittagLefflerOne_div_smallTimeAsymp_zero_right {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ ↦ Real.mittagLefflerOne a (-t ^ a) / smallTimeAsymp a t)
      (𝓝[>] 0) (𝓝 1) := by
  have hml : Tendsto (fun t : ℝ ↦ Real.mittagLefflerOne a (-t ^ a)) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun t : ℝ ↦ Real.mittagLefflerOne a (-t ^ a)) :=
      (Real.contDiff_mittagLefflerOne ha).continuous.comp
        ((Real.continuous_rpow_const ha.le).neg)
    have h0 := hc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    simpa only [Real.zero_rpow ha.ne', neg_zero, Real.mittagLefflerOne_zero] using h0
  have he : Tendsto (fun t : ℝ ↦ smallTimeAsymp a t) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun t : ℝ ↦ smallTimeAsymp a t) := by
      simp only [smallTimeAsymp_def]
      exact Real.continuous_exp.comp (((Real.continuous_rpow_const ha.le).div_const _).neg)
    have h0 := hc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    simpa only [smallTimeAsymp_def, Real.zero_rpow ha.ne', zero_div, neg_zero, Real.exp_zero]
      using h0
  have hdiv : Tendsto (fun t : ℝ ↦ Real.mittagLefflerOne a (-t ^ a) / smallTimeAsymp a t)
      (𝓝[>] 0) (𝓝 (1 / 1)) := hml.div he one_ne_zero
  simpa only [div_one] using hdiv

/-- Large-$t$ Mainardi algebraic decay asymptotic (Eq. 22b): for $0 < a < 1$,
$t^a E_a(-t^a) \to \Gamma(1 - a)^{-1}$ as $t \to \infty$. -/
theorem tendsto_rpow_mul_mittagLefflerOne_neg_rpow_atTop {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    Tendsto (fun t : ℝ ↦ t ^ a * Real.mittagLefflerOne a (-t ^ a))
      atTop (𝓝 (Real.Gamma (1 - a))⁻¹) := by
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hc_pos : 0 < (1 + Real.cos (Real.pi * a)) / 2 := by
    have hlt : Real.cos Real.pi < Real.cos (Real.pi * a) :=
      Real.strictAntiOn_cos ⟨by positivity, by nlinarith [Real.pi_pos]⟩
        ⟨Real.pi_pos.le, le_rfl⟩ (by nlinarith [Real.pi_pos])
    rw [Real.cos_pi] at hlt
    linarith
  set c : ℝ := (1 + Real.cos (Real.pi * a)) / 2
  have hden_ge : ∀ χ u : ℝ, 0 < χ → 0 < u →
      c * χ ^ 2 ≤ u ^ (2 * a) + 2 * u ^ a * χ * Real.cos (Real.pi * a) + χ ^ 2 := by
    intro χ u hχ hu
    have h2 : u ^ (2 * a) = (u ^ a) ^ 2 := by
      rw [← Real.rpow_natCast (u ^ a), ← Real.rpow_mul hu.le]
      congr 1
      ring
    have hid : u ^ (2 * a) + 2 * u ^ a * χ * Real.cos (Real.pi * a) + χ ^ 2 =
        c * (u ^ a + χ) ^ 2 + (1 - Real.cos (Real.pi * a)) / 2 * (u ^ a - χ) ^ 2 := by
      rw [h2]
      dsimp only [c]
      ring
    have h1 : 0 ≤ (1 - Real.cos (Real.pi * a)) / 2 * (u ^ a - χ) ^ 2 :=
      mul_nonneg (div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) zero_le_two) (sq_nonneg _)
    have hsq : χ ^ 2 ≤ (u ^ a + χ) ^ 2 := by
      have := Real.rpow_nonneg hu.le a
      nlinarith
    have h3 : c * χ ^ 2 ≤ c * (u ^ a + χ) ^ 2 := mul_le_mul_of_nonneg_left hsq hc_pos.le
    linarith
  let F : ℝ → ℝ → ℝ := fun χ u ↦
    χ ^ 2 * u ^ (a - 1) * Real.exp (-u) /
      (u ^ (2 * a) + 2 * u ^ a * χ * Real.cos (Real.pi * a) + χ ^ 2)
  let bound : ℝ → ℝ := fun u ↦ c⁻¹ * (Real.exp (-u) * u ^ (a - 1))
  have hF_meas : ∀ᶠ χ : ℝ in atTop, AEStronglyMeasurable (F χ) μ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with χ hχ
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine (((continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
      fun u hu ↦ Or.inl (mem_Ioi.mp hu).ne')).mul
        (Real.continuous_exp.comp continuous_neg).continuousOn).div ?_ ?_)
    · exact ((ContinuousOn.rpow_const continuousOn_id
          fun u hu ↦ Or.inl (mem_Ioi.mp hu).ne').add
        (((continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
          fun u hu ↦ Or.inl (mem_Ioi.mp hu).ne')).mul continuousOn_const).mul
          continuousOn_const)).add continuousOn_const
    · intro u hu
      have hpos : 0 < c * χ ^ 2 := mul_pos hc_pos (sq_pos_of_pos hχ)
      exact (lt_of_lt_of_le hpos (hden_ge χ u hχ hu)).ne'
  have h_bound : ∀ᶠ χ : ℝ in atTop, ∀ᵐ u ∂μ, ‖F χ u‖ ≤ bound u := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with χ hχ
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := hu
    have hden_pos : 0 < u ^ (2 * a) + 2 * u ^ a * χ * Real.cos (Real.pi * a) + χ ^ 2 :=
      lt_of_lt_of_le (mul_pos hc_pos (sq_pos_of_pos hχ)) (hden_ge χ u hχ hu0)
    have hF_nn : 0 ≤ F χ u := by
      dsimp only [F]
      exact div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg χ) (Real.rpow_nonneg hu0.le _))
        (Real.exp_pos _).le) hden_pos.le
    rw [Real.norm_of_nonneg hF_nn]
    dsimp only [F, bound]
    calc χ ^ 2 * u ^ (a - 1) * Real.exp (-u) /
          (u ^ (2 * a) + 2 * u ^ a * χ * Real.cos (Real.pi * a) + χ ^ 2)
        ≤ χ ^ 2 * u ^ (a - 1) * Real.exp (-u) / (c * χ ^ 2) :=
          div_le_div_of_nonneg_left
            (mul_nonneg (mul_nonneg (sq_nonneg χ) (Real.rpow_nonneg hu0.le _))
              (Real.exp_pos _).le)
            (mul_pos hc_pos (sq_pos_of_pos hχ)) (hden_ge χ u hχ hu0)
      _ = c⁻¹ * (Real.exp (-u) * u ^ (a - 1)) := by
          field_simp [hc_pos.ne', hχ.ne']
  have hbound_int : Integrable bound μ :=
    (Real.GammaIntegral_convergent ha0).const_mul c⁻¹
  have h_lim : ∀ᵐ u ∂μ, Tendsto (fun χ : ℝ ↦ F χ u) atTop
      (𝓝 (Real.exp (-u) * u ^ (a - 1))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
    have hden_lim : Tendsto
        (fun χ : ℝ ↦ u ^ (2 * a) / χ ^ 2 + 2 * u ^ a * Real.cos (Real.pi * a) / χ + 1)
        atTop (𝓝 1) := by
      have ht1 : Tendsto (fun χ : ℝ ↦ u ^ (2 * a) / χ ^ 2) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_id)
      have ht2 : Tendsto (fun χ : ℝ ↦ 2 * u ^ a * Real.cos (Real.pi * a) / χ) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      simpa only [zero_add] using (ht1.add ht2).add tendsto_const_nhds
    have hrat_lim : Tendsto
        (fun χ : ℝ ↦ Real.exp (-u) * u ^ (a - 1) /
          (u ^ (2 * a) / χ ^ 2 + 2 * u ^ a * Real.cos (Real.pi * a) / χ + 1))
        atTop (𝓝 (Real.exp (-u) * u ^ (a - 1))) := by
      have h0 : Tendsto (fun χ : ℝ ↦ Real.exp (-u) * u ^ (a - 1) /
          (u ^ (2 * a) / χ ^ 2 + 2 * u ^ a * Real.cos (Real.pi * a) / χ + 1))
          atTop (𝓝 ((Real.exp (-u) * u ^ (a - 1)) / 1)) :=
        tendsto_const_nhds.div hden_lim one_ne_zero
      simpa only [div_one] using h0
    refine hrat_lim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with χ hχ
    dsimp only [F]
    field_simp [hχ.ne']
  have hint_lim : Tendsto (fun χ : ℝ ↦ ∫ u in Ioi (0 : ℝ), F χ u) atTop
      (𝓝 (∫ u in Ioi (0 : ℝ), Real.exp (-u) * u ^ (a - 1))) :=
    MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound hF_meas h_bound
      hbound_int h_lim
  rw [← Real.Gamma_eq_integral ha0] at hint_lim
  have hχ_lim : Tendsto (fun χ : ℝ ↦ χ * Real.mittagLefflerOne a (-χ))
      atTop (𝓝 (Real.Gamma (1 - a))⁻¹) := by
    have hmul_lim : Tendsto (fun χ : ℝ ↦ (Real.sin (Real.pi * a) / Real.pi) *
        ∫ u in Ioi (0 : ℝ), F χ u) atTop
        (𝓝 ((Real.sin (Real.pi * a) / Real.pi) * Real.Gamma a)) :=
      tendsto_const_nhds.mul hint_lim
    have hval : (Real.sin (Real.pi * a) / Real.pi) * Real.Gamma a =
        (Real.Gamma (1 - a))⁻¹ := by
      have href := Real.Gamma_mul_Gamma_one_sub a
      have hG1 : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha0).ne'
      have hG2 : Real.Gamma (1 - a) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
      calc (Real.sin (Real.pi * a) / Real.pi) * Real.Gamma a
          = (Real.Gamma a * Real.Gamma (1 - a))⁻¹ * Real.Gamma a := by rw [href, inv_div]
        _ = (Real.Gamma (1 - a))⁻¹ := by field_simp [hG1, hG2]
    rw [hval] at hmul_lim
    refine hmul_lim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with χ hχ
    rw [Real.mittagLefflerOne_neg_eq_branchCutIntegral ha0 ha1 hχ, ← mul_assoc,
      mul_comm χ (Real.sin (Real.pi * a) / Real.pi), mul_assoc]
    congr 1
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    dsimp only [F]
    ring
  exact hχ_lim.comp (tendsto_rpow_atTop ha0)

/-- Large-$t$ ratio limit (Eq. 22b): for $0 < a < 1$,
$E_a(-t^a) / e_a^\infty(t) \to 1$ as $t \to \infty$. -/
theorem tendsto_mittagLefflerOne_div_largeTimeAsymp_atTop {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    Tendsto (fun t : ℝ ↦ Real.mittagLefflerOne a (-t ^ a) / largeTimeAsymp a t)
      atTop (𝓝 1) := by
  have hG : 0 < Real.Gamma (1 - a) := Real.Gamma_pos_of_pos (by linarith)
  have hlim := (tendsto_rpow_mul_mittagLefflerOne_neg_rpow_atTop ha0 ha1).mul_const
    (Real.Gamma (1 - a))
  rw [inv_mul_cancel₀ hG.ne'] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [largeTimeAsymp_def, Real.rpow_neg ht.le, div_div_eq_mul_div,
    div_inv_eq_mul, mul_comm (t ^ a)]
  ring

/-- For $0 < a < 1$, $e_a^0(t) \le e_a^\infty(t)$ holds for all sufficiently small $t > 0$. -/
theorem exists_smallTimeAsymp_le_largeTimeAsymp_near_zero {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ∃ t₀ > 0, ∀ t ∈ Ioo (0 : ℝ) t₀, smallTimeAsymp a t ≤ largeTimeAsymp a t := by
  have hG1 : 0 < Real.Gamma (1 + a) := Real.Gamma_pos_of_pos (by linarith)
  have hG2 : 0 < Real.Gamma (1 - a) := Real.Gamma_pos_of_pos (by linarith)
  have hrpow : Tendsto (fun t : ℝ ↦ t ^ (-a)) (𝓝[>] 0) atTop := by
    have hinv := Tendsto.inv_tendsto_nhdsGT_zero (tendsto_rpow_nhdsGT_zero ha0)
    refine hinv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (Real.rpow_neg ht.le a).symm
  have hlim : Tendsto (fun t : ℝ ↦ largeTimeAsymp a t) (𝓝[>] 0) atTop :=
    Filter.Tendsto.atTop_div_const hG2 hrpow
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, 1 ≤ largeTimeAsymp a t :=
    hlim.eventually_ge_atTop 1
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨t₀, ht₀, hball⟩ := hev
  refine ⟨t₀, ht₀, fun t ht ↦ ?_⟩
  have ht_mem : t ∈ Metric.ball 0 t₀ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
    exact ht.2
  have hge1 : 1 ≤ largeTimeAsymp a t := hball ht_mem ht.1
  have hle1 : smallTimeAsymp a t ≤ 1 := by
    rw [smallTimeAsymp_def, Real.exp_le_one_iff]
    have hnonneg : 0 ≤ t ^ a / Real.Gamma (1 + a) :=
      div_nonneg (Real.rpow_nonneg ht.1.le a) hG1.le
    linarith
  exact hle1.trans hge1

/-- For $0 < a < 1$, $e_a^0(t) \le e_a^\infty(t)$ holds for all sufficiently large $t > 0$. -/
theorem exists_smallTimeAsymp_le_largeTimeAsymp_atTop {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ∃ T > 0, ∀ t : ℝ, T ≤ t → smallTimeAsymp a t ≤ largeTimeAsymp a t := by
  have hG1 : 0 < Real.Gamma (1 + a) := Real.Gamma_pos_of_pos (by linarith)
  have hG2 : 0 < Real.Gamma (1 - a) := Real.Gamma_pos_of_pos (by linarith)
  let b : ℝ := (Real.Gamma (1 + a))⁻¹
  have hb : 0 < b := inv_pos.mpr hG1
  let U : ℝ := max 1 (2 * Real.Gamma (1 - a) / b ^ 2)
  have hU : 0 < U := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let T : ℝ := U ^ (1 / a)
  have hT : 0 < T := Real.rpow_pos_of_pos hU _
  refine ⟨T, hT, fun t ht ↦ ?_⟩
  have ht0 : 0 < t := lt_of_lt_of_le hT ht
  have hu_ge : U ≤ t ^ a := by
    have h1 := Real.rpow_le_rpow hT.le ht ha0.le
    rw [← Real.rpow_mul hU.le, one_div_mul_cancel ha0.ne', Real.rpow_one] at h1
    exact h1
  set u : ℝ := t ^ a
  have hu0 : 0 < u := lt_of_lt_of_le hU hu_ge
  have hexp_ge : b ^ 2 * u ^ 2 / 2 ≤ Real.exp (b * u) := by
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ b * u) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial_zero,
      Nat.factorial_one, Nat.factorial_two, pow_zero, pow_one, Nat.cast_one, Nat.cast_ofNat]
      at hsum
    linarith [show 0 ≤ 1 + b * u by positivity]
  have hprod : u * Real.exp (-(b * u)) ≤ (Real.Gamma (1 - a))⁻¹ := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have hu_bound : 2 * Real.Gamma (1 - a) / b ^ 2 ≤ u := le_trans (le_max_right _ _) hu_ge
    have hmul1 : 2 * Real.Gamma (1 - a) ≤ b ^ 2 * u := by
      rw [div_le_iff₀ (sq_pos_of_pos hb)] at hu_bound
      linarith
    have hmul2 : u ≤ (Real.Gamma (1 - a))⁻¹ * (b ^ 2 * u ^ 2 / 2) := by
      have h1 := mul_le_mul_of_nonneg_left hmul1 (by positivity : 0 ≤ u * (Real.Gamma (1 - a))⁻¹)
      have hlhs : u * (Real.Gamma (1 - a))⁻¹ * (2 * Real.Gamma (1 - a)) = 2 * u := by
        field_simp [hG2.ne']
      have hrhs : u * (Real.Gamma (1 - a))⁻¹ * (b ^ 2 * u) =
          2 * ((Real.Gamma (1 - a))⁻¹ * (b ^ 2 * u ^ 2 / 2)) := by
        ring
      rw [hlhs, hrhs] at h1
      linarith
    exact hmul2.trans (mul_le_mul_of_nonneg_left hexp_ge (inv_nonneg.mpr hG2.le))
  rw [smallTimeAsymp_def, largeTimeAsymp_def, Real.rpow_neg ht0.le,
    show -(u / Real.Gamma (1 + a)) = -(b * u) by dsimp only [b]; ring]
  rw [div_eq_mul_inv, mul_comm (u⁻¹), ← div_eq_mul_inv, le_div_iff₀ hu0, mul_comm]
  exact hprod

/-- Counterexample showing $e_a^0(t) \le e_a^\infty(t)$ fails at intermediate $t = 1$ for
$a = 19999999 / 20000000 \in (0, 1)$. -/
theorem not_forall_smallTimeAsymp_le_largeTimeAsymp :
    ¬ ∀ (a t : ℝ), 0 < a → a < 1 → 0 < t → smallTimeAsymp a t ≤ largeTimeAsymp a t := by
  intro hall
  have h := hall (19999999 / 20000000) 1 (by norm_num) (by norm_num) zero_lt_one
  rw [smallTimeAsymp_def, largeTimeAsymp_def, Real.one_rpow, Real.one_rpow] at h
  have he1_low : (8 : ℝ) / 3 ≤ Real.exp 1 := by
    have hsum := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial_zero,
      Nat.factorial_succ, one_pow, Nat.cast_one] at hsum
    norm_num at hsum
    linarith
  have he1_high : Real.exp 1 ≤ 4 := by
    have h1 : (1 : ℝ) / 2 ≤ Real.exp (-(1 / (2 : ℝ))) := by
      linarith [Real.add_one_le_exp (-(1 / (2 : ℝ)))]
    rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at h1
    have hsq : Real.exp 1 = Real.exp (1 / (2 : ℝ)) * Real.exp (1 / (2 : ℝ)) := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (1 / (2 : ℝ))]
  have hGamma_ge : ∀ s : ℝ, 1 ≤ s → 1 / 10 ≤ Real.Gamma s := by
    intro s hs
    have hs_pos : 0 < s := by linarith
    rw [Real.Gamma_eq_integral hs_pos]
    have hint : IntegrableOn (fun x : ℝ ↦ Real.exp (-x) * x ^ (s - 1)) (Ioi 0) :=
      Real.GammaIntegral_convergent hs_pos
    have hsub : Ioc (1 : ℝ) 2 ⊆ Ioi (0 : ℝ) := fun x hx ↦ lt_trans zero_lt_one hx.1
    have hmono : ∫ x in Ioc (1 : ℝ) 2, Real.exp (-x) * x ^ (s - 1) ≤
        ∫ x in Ioi (0 : ℝ), Real.exp (-x) * x ^ (s - 1) :=
      setIntegral_mono_set hint
        (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦
          mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (mem_Ioi.mp hx).le _))
        (Eventually.of_forall hsub)
    have hlow_int : ∫ x in Ioc (1 : ℝ) 2, Real.exp (-x) ≤
        ∫ x in Ioc (1 : ℝ) 2, Real.exp (-x) * x ^ (s - 1) := by
      refine setIntegral_mono_on (Continuous.integrableOn_Ioc (by fun_prop))
        (hint.mono_set hsub) measurableSet_Ioc fun x hx ↦ ?_
      have hrp : (1 : ℝ) ≤ x ^ (s - 1) := Real.one_le_rpow hx.1.le (by linarith)
      nlinarith [Real.exp_pos (-x)]
    have heval : ∫ x in Ioc (1 : ℝ) 2, Real.exp (-x) = Real.exp (-1) - Real.exp (-2) := by
      rw [← intervalIntegral.integral_of_le (by norm_num)]
      have hderiv : ∀ x ∈ uIcc (1 : ℝ) 2,
          HasDerivAt (fun y : ℝ ↦ -Real.exp (-y)) (Real.exp (-x)) x := by
        intro x _
        have hd := ((hasDerivAt_id x).neg.exp).neg
        refine hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
        simp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      ring
    have hexp1 : (1 : ℝ) / 4 ≤ Real.exp (-1) := by
      rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos 1)]
      linarith
    have hexp2 : Real.exp (-2) ≤ 9 / 64 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 2) (by norm_num)]
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      nlinarith
    linarith [hlow_int.trans hmono]
  have hG_small : 2000000 ≤ Real.Gamma (1 - 19999999 / 20000000) := by
    have hrec := Real.Gamma_add_one (by norm_num : (1 : ℝ) / 20000000 ≠ 0)
    have hge := hGamma_ge ((1 : ℝ) / 20000000 + 1) (by norm_num)
    rw [show (1 : ℝ) - 19999999 / 20000000 = 1 / 20000000 by norm_num]
    linarith
  have hG_large : 1 / 10 ≤ Real.Gamma (1 + 19999999 / 20000000) :=
    hGamma_ge (1 + 19999999 / 20000000) (by norm_num)
  have hleft_gt : Real.exp (-10) ≤ Real.exp (-(1 / Real.Gamma (1 + 19999999 / 20000000))) := by
    refine Real.exp_le_exp.mpr ?_
    have hdiv : 1 / Real.Gamma (1 + 19999999 / 20000000) ≤ 10 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    linarith
  have hright_lt : 1 / Real.Gamma (1 - 19999999 / 20000000) < Real.exp (-10) := by
    have hexp10 : Real.exp 10 ≤ 1048576 := by
      have h10 : Real.exp 10 = Real.exp 1 ^ 10 := by
        simpa only [Nat.cast_ofNat, mul_one] using Real.exp_nat_mul 1 10
      rw [h10]
      calc Real.exp 1 ^ 10 ≤ (4 : ℝ) ^ 10 := pow_le_pow_left₀ (Real.exp_pos 1).le he1_high 10
        _ = 1048576 := by norm_num
    have h1 : 1 / Real.Gamma (1 - 19999999 / 20000000) ≤ 1 / (2000000 : ℝ) := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have h2 : (1 : ℝ) / 2000000 < Real.exp (-10) := by
      rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos 10)]
      linarith
    exact lt_of_le_of_lt h1 h2
  linarith

/-! ### Non-Integrability of Un-Truncated Mittag--Leffler Profile ($1 < \alpha < 2$) -/

/-- For $1 < \alpha < 2$ and $F, \sigma > 0$, the un-truncated Mittag--Leffler steady-state
profile $f_{\mathrm{st}}(x) = E_{\alpha - 1}(-(F/\sigma^\alpha)|x|^{\alpha - 1})$ decays like
$|x|^{-(\alpha - 1)}$ and is therefore not integrable on $\mathbb{R}$. -/
theorem not_integrable_steadyMittagLefflerProfile {F σ α : ℝ}
    (hF : 0 < F) (hσ : 0 < σ) (hα1 : 1 < α) (hα2 : α < 2) :
    ¬ Integrable (steadyMittagLefflerProfile F σ α) := by
  intro hint
  have ha0 : 0 < α - 1 := by linarith
  have ha1 : α - 1 < 1 := by linarith
  obtain ⟨C₁, hC₁, hbound⟩ :=
    Real.exists_div_Gamma_mul_le_mittagLefflerOne_neg ha0 le_rfl ha1
  have hG : 0 < Real.Gamma (1 - (α - 1)) := Real.Gamma_pos_of_pos (by linarith)
  let κ : ℝ := F / σ ^ α
  have hκ : 0 < κ := by positivity
  let c₀ : ℝ := C₁ / (Real.Gamma (1 - (α - 1)) * (1 + κ))
  have hc₀ : 0 < c₀ := by positivity
  have hdom : ∀ x ∈ Ioi (1 : ℝ), c₀ * x⁻¹ ≤ steadyMittagLefflerProfile F σ α x := by
    intro x hx
    have hx1 : 1 < x := hx
    have hx0 : 0 < x := lt_trans zero_lt_one hx1
    have hχ : 0 ≤ κ * x ^ (α - 1) := by positivity
    have hb := hbound (α - 1) ⟨le_rfl, le_rfl⟩ (κ * x ^ (α - 1)) hχ
    rw [steadyMittagLefflerProfile_def, abs_of_pos hx0]
    have hden_le : 1 + κ * x ^ (α - 1) ≤ (1 + κ) * x := by
      have hrp : x ^ (α - 1) ≤ x ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)
      rw [Real.rpow_one] at hrp
      nlinarith
    have hden_pos : 0 < Real.Gamma (1 - (α - 1)) * (1 + κ * x ^ (α - 1)) := by positivity
    calc c₀ * x⁻¹ = C₁ / (Real.Gamma (1 - (α - 1)) * ((1 + κ) * x)) := by
          dsimp only [c₀]
          field_simp [hG.ne', hx0.ne']
      _ ≤ C₁ / (Real.Gamma (1 - (α - 1)) * (1 + κ * x ^ (α - 1))) := by gcongr
      _ ≤ Real.mittagLefflerOne (α - 1) (-(κ * x ^ (α - 1))) := hb
      _ = Real.mittagLefflerOne (α - 1) (-(F / σ ^ α) * x ^ (α - 1)) := by
          dsimp only [κ]; ring_nf
  have hint_Ioi1 : IntegrableOn (steadyMittagLefflerProfile F σ α) (Ioi (1 : ℝ)) :=
    hint.integrableOn
  have hinv_int : IntegrableOn (fun x : ℝ ↦ c₀ * x⁻¹) (Ioi (1 : ℝ)) := by
    refine hint_Ioi1.mono' (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi) ?_
    · exact continuousOn_const.mul (continuousOn_id.inv₀ fun x hx ↦
        (lt_trans zero_lt_one (mem_Ioi.mp hx)).ne')
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [Real.norm_of_nonneg (mul_nonneg hc₀.le (inv_nonneg.mpr (lt_trans zero_lt_one hx).le))]
      exact hdom x hx
  have hinv_pure : IntegrableOn (fun x : ℝ ↦ x⁻¹) (Ioi (1 : ℝ)) := by
    change Integrable (fun x : ℝ ↦ x⁻¹) (volume.restrict (Ioi (1 : ℝ)))
    simpa [hc₀.ne'] using hinv_int.const_mul c₀⁻¹
  exact not_integrableOn_Ioi_inv hinv_pure

end Papers.arxiv_2406_16117

end
