module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark J. Crumpton, Tim R. Würfel, "Spectral
   density of complex eigenvalues and associated mean eigenvector self-overlaps at the edge of
   elliptic Ginibre ensembles", arXiv:2405.02103 (v1), https://arxiv.org/abs/2405.02103.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Airy
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Papers.arxiv_2405_02103.Defs
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import PaperLib.Analysis.SpecialFunctions.ErfcAsymptotics
import PaperLib.Probability.RandomMatrixUniversality.AiryAsymptotics
import PaperLib.Probability.RandomMatrixUniversality.DysonAiryEdge
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-!
# Airy and Complementary Error Function Identities for Elliptic Ginibre Edge Limits

This module proves the Airy and complementary error function identities, positivity results,
algebraic reductions, and the literal Eq. (2.4) counterexample needed for Crumpton & Würfel
(`arXiv:2405.02103v1`):

- Airy ODE, `Ioi 0` integrability and strict positivity of `Ai(x + t)^2` and `t Ai(x + t)^2`,
  the key Proposition 2.6 integral identity
  `∫_0^∞ (Ai'(x + t)^2 - Ai(x + t) Ai''(x + t)) dt = ∫_0^∞ t Ai(x + t)^2 dt`, and strict
  positivity of the limiting WNH edge spectral densities `rhoWNHEdgeUE` and `rhoWNHEdgeOE`;
- the leading `erfc` tail asymptotic `√π x exp(x^2) erfc(x) → 1` and the shifted complementary
  error function integral identity of Eq. (3.16);
- Corollary 2.4 (`weightedCondOverlapSNHEdge_eq_ratio`), Remark 2.5 (`τ = 0` classical Ginibre
  reduction), Remark 2.10 (`1 < condOverlapWNHEdgeOE κ y`), and the erratum counterexample
  showing that literal Eq. (2.4) is strictly negative whenever `Im(z) < 0`.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_02103

open Filter MeasureTheory Real Set Topology

/-! ### Section 1: Airy Integrability, Positivity, and the Key Integral Identity -/

/-- The real Airy ODE `Ai''(x) = x Ai(x)`. -/
theorem airyAi_ode_real (x : ℝ) : deriv (deriv Real.airyAi) x = x * Real.airyAi x :=
  Real.deriv_deriv_airyAi x

private theorem continuous_deriv_airyAi_real : Continuous (deriv Real.airyAi) :=
  (Real.contDiff_airyAi.of_le (by simp)).continuous_deriv le_rfl

private theorem integrableOn_exp_neg_rpow_shift_Ioi {c : ℝ} (hc : 0 < c) (x : ℝ) :
    IntegrableOn (fun t : ℝ => Real.exp (-c * (max (x + t) 0) ^ ((3 : ℝ) / 2))) (Set.Ioi 0) := by
  have h := (ProbabilityTheory.integrableOn_exp_neg_rpow_Ioi hc x).integrable_indicator
    measurableSet_Ioi
  have hcomp := h.comp_add_left x
  rw [← MeasureTheory.integrable_indicator_iff measurableSet_Ioi]
  refine hcomp.congr (Eventually.of_forall fun t => ?_)
  by_cases ht : 0 < t
  · have hxt : x < x + t := by linarith
    simp [Set.indicator_of_mem, ht, hxt]
  · have hxt : ¬ (x < x + t) := by linarith
    simp [Set.indicator_of_notMem, ht, hxt]

/-- Integrability of `t ↦ Ai(x + t)^2` on `(0, ∞)`. -/
theorem integrableOn_airyAi_sq_Ioi (x : ℝ) :
    IntegrableOn (fun t : ℝ => Real.airyAi (x + t) ^ 2) (Set.Ioi 0) := by
  obtain ⟨C, hCpos, hC⟩ := ProbabilityTheory.tw_abs_ai_le_exp₁ x
  have hdom :
      IntegrableOn
        (fun t : ℝ => C ^ 2 * Real.exp (-(4 / 3 : ℝ) * (max (x + t) 0) ^ ((3 : ℝ) / 2)))
        (Set.Ioi 0) :=
    (integrableOn_exp_neg_rpow_shift_Ioi (by norm_num : (0 : ℝ) < 4 / 3) x).const_mul (C ^ 2)
  refine hdom.mono' ?_ ?_
  · exact ((Real.continuous_airyAi.comp
      (continuous_const.add continuous_id)).pow 2).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hxle : x ≤ x + t := by linarith [show (0 : ℝ) < t from ht]
    have hbd := hC (x + t) hxle
    rw [Real.norm_eq_abs, abs_pow]
    have hsq : |Real.airyAi (x + t)| ^ 2 ≤
        (C * Real.exp (-(2 / 3 : ℝ) * (max (x + t) 0) ^ ((3 : ℝ) / 2))) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hbd 2
    calc
      |Real.airyAi (x + t)| ^ 2 ≤
          (C * Real.exp (-(2 / 3 : ℝ) * (max (x + t) 0) ^ ((3 : ℝ) / 2))) ^ 2 := hsq
      _ = C ^ 2 * Real.exp (-(4 / 3 : ℝ) * (max (x + t) 0) ^ ((3 : ℝ) / 2)) := by
        rw [mul_pow, ← Real.exp_nat_mul]
        congr 2
        ring

/-- Elementary bound `u ≤ 3 * exp((1 / 3) * u^(3/2))` for `0 ≤ u`. -/
private lemma le_three_mul_exp_one_third_rpow {u : ℝ} (hu : 0 ≤ u) :
    u ≤ 3 * Real.exp ((1 / 3 : ℝ) * u ^ ((3 : ℝ) / 2)) := by
  by_cases h1 : u ≤ 1
  · have hexp : (1 : ℝ) ≤ Real.exp ((1 / 3 : ℝ) * u ^ ((3 : ℝ) / 2)) :=
      Real.one_le_exp (by positivity)
    linarith
  · push Not at h1
    have hrpow : u ≤ u ^ ((3 : ℝ) / 2) := by
      calc
        u = u ^ (1 : ℝ) := (Real.rpow_one u).symm
        _ ≤ u ^ ((3 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le h1.le (by norm_num)
    have hexp := Real.add_one_le_exp ((1 / 3 : ℝ) * u ^ ((3 : ℝ) / 2))
    linarith

/-- Integrability of `t ↦ t * Ai(x + t)^2` on `(0, ∞)`. -/
theorem integrableOn_mul_airyAi_sq_Ioi (x : ℝ) :
    IntegrableOn (fun t : ℝ => t * Real.airyAi (x + t) ^ 2) (Set.Ioi 0) := by
  obtain ⟨C, hCpos, hC⟩ := ProbabilityTheory.tw_abs_ai_le_exp₁ x
  have hdom :
      IntegrableOn
        (fun t : ℝ =>
          (3 + |x|) * C ^ 2 * Real.exp (-(1 : ℝ) * (max (x + t) 0) ^ ((3 : ℝ) / 2)))
        (Set.Ioi 0) :=
    (integrableOn_exp_neg_rpow_shift_Ioi one_pos x).const_mul ((3 + |x|) * C ^ 2)
  refine hdom.mono' ?_ ?_
  · exact (continuous_id.mul
      ((Real.continuous_airyAi.comp
        (continuous_const.add continuous_id)).pow 2)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    have hxle : x ≤ x + t := by linarith
    have hbd := hC (x + t) hxle
    have hsq : Real.airyAi (x + t) ^ 2 ≤
        C ^ 2 * Real.exp (-(4 / 3 : ℝ) * (max (x + t) 0) ^ ((3 : ℝ) / 2)) := by
      have h1 : |Real.airyAi (x + t)| ^ 2 ≤
          (C * Real.exp (-(2 / 3 : ℝ) * (max (x + t) 0) ^ ((3 : ℝ) / 2))) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hbd 2
      rw [sq_abs, mul_pow, ← Real.exp_nat_mul] at h1
      convert h1 using 2
      ring
    have ht_le : t ≤ (3 + |x|) * Real.exp ((1 / 3 : ℝ) * (max (x + t) 0) ^ ((3 : ℝ) / 2)) := by
      have hmax : t ≤ max (x + t) 0 + |x| := by
        have h1 : x + t ≤ max (x + t) 0 := le_max_left _ _
        have h2 : -x ≤ |x| := neg_le_abs x
        linarith
      have h3 := le_three_mul_exp_one_third_rpow (le_max_right (x + t) 0)
      have hexp : (1 : ℝ) ≤ Real.exp ((1 / 3 : ℝ) * (max (x + t) 0) ^ ((3 : ℝ) / 2)) :=
        Real.one_le_exp (by positivity)
      have h4 : |x| ≤ |x| * Real.exp ((1 / 3 : ℝ) * (max (x + t) 0) ^ ((3 : ℝ) / 2)) :=
        le_mul_of_one_le_right (abs_nonneg x) hexp
      linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht0.le (sq_nonneg _))]
    calc
      t * Real.airyAi (x + t) ^ 2 ≤
          ((3 + |x|) * Real.exp ((1 / 3 : ℝ) * (max (x + t) 0) ^ ((3 : ℝ) / 2))) *
            (C ^ 2 * Real.exp (-(4 / 3 : ℝ) * (max (x + t) 0) ^ ((3 : ℝ) / 2))) :=
        mul_le_mul ht_le hsq (sq_nonneg _) (by positivity)
      _ = (3 + |x|) * C ^ 2 * Real.exp (-(1 : ℝ) * (max (x + t) 0) ^ ((3 : ℝ) / 2)) := by
        rw [show ((3 + |x|) * Real.exp ((1 / 3 : ℝ) * (max (x + t) 0) ^ ((3 : ℝ) / 2))) *
              (C ^ 2 * Real.exp (-(4 / 3 : ℝ) * (max (x + t) 0) ^ ((3 : ℝ) / 2))) =
            (3 + |x|) * C ^ 2 *
              (Real.exp ((1 / 3 : ℝ) * (max (x + t) 0) ^ ((3 : ℝ) / 2)) *
                Real.exp (-(4 / 3 : ℝ) * (max (x + t) 0) ^ ((3 : ℝ) / 2))) by ring]
        rw [← Real.exp_add]
        congr 2
        ring

private theorem integrableOn_deriv_airyAi_sq_Ioi (x : ℝ) :
    IntegrableOn (fun t : ℝ => deriv Real.airyAi (x + t) ^ 2) (Set.Ioi 0) := by
  obtain ⟨C, hCpos, hC⟩ := ProbabilityTheory.tw_abs_dai_le_exp₁ x
  have hdom :
      IntegrableOn
        (fun t : ℝ => C ^ 2 * Real.exp (-(1 : ℝ) * (max (x + t) 0) ^ ((3 : ℝ) / 2)))
        (Set.Ioi 0) :=
    (integrableOn_exp_neg_rpow_shift_Ioi one_pos x).const_mul (C ^ 2)
  refine hdom.mono' ?_ ?_
  · exact ((continuous_deriv_airyAi_real.comp
      (continuous_const.add continuous_id)).pow 2).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hxle : x ≤ x + t := by linarith [show (0 : ℝ) < t from ht]
    have hbd := hC (x + t) hxle
    rw [Real.norm_eq_abs, abs_pow]
    have hsq : |deriv Real.airyAi (x + t)| ^ 2 ≤
        (C * Real.exp (-(1 / 2 : ℝ) * (max (x + t) 0) ^ ((3 : ℝ) / 2))) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hbd 2
    calc
      |deriv Real.airyAi (x + t)| ^ 2 ≤
          (C * Real.exp (-(1 / 2 : ℝ) * (max (x + t) 0) ^ ((3 : ℝ) / 2))) ^ 2 := hsq
      _ = C ^ 2 * Real.exp (-(1 : ℝ) * (max (x + t) 0) ^ ((3 : ℝ) / 2)) := by
        rw [mul_pow, ← Real.exp_nat_mul]
        congr 2
        ring

/-- Integrability of `t ↦ Ai'(x + t)^2 - Ai(x + t) Ai''(x + t)` on `(0, ∞)`. -/
theorem integrableOn_airy_wronskian_Ioi (x : ℝ) :
    IntegrableOn (fun t : ℝ =>
      deriv Real.airyAi (x + t) ^ 2 - Real.airyAi (x + t) * deriv (deriv Real.airyAi) (x + t))
      (Set.Ioi 0) := by
  have heq :
      (fun t : ℝ =>
        deriv Real.airyAi (x + t) ^ 2 - Real.airyAi (x + t) * deriv (deriv Real.airyAi) (x + t)) =
      (fun t : ℝ =>
        deriv Real.airyAi (x + t) ^ 2 - x * Real.airyAi (x + t) ^ 2 -
          t * Real.airyAi (x + t) ^ 2) := by
    ext t
    rw [airyAi_ode_real (x + t)]
    ring
  rw [heq]
  exact ((integrableOn_deriv_airyAi_sq_Ioi x).sub
    ((integrableOn_airyAi_sq_Ioi x).const_mul x)).sub (integrableOn_mul_airyAi_sq_Ioi x)

private lemma exists_pos_airyAi_ne_zero (x : ℝ) : ∃ t : ℝ, 0 < t ∧ Real.airyAi (x + t) ≠ 0 := by
  by_contra h
  push Not at h
  have h0 : Real.airyAi (x + 1) = 0 := h 1 zero_lt_one
  have hev : Real.airyAi =ᶠ[𝓝 (x + 1)] fun _ => (0 : ℝ) := by
    filter_upwards [Ioi_mem_nhds (by linarith : x < x + 1)] with y hy
    have hpos : 0 < y - x := sub_pos.mpr hy
    simpa [add_sub_cancel] using h (y - x) hpos
  have hd0 : deriv Real.airyAi (x + 1) = 0 := by
    rw [hev.deriv_eq, deriv_const]
  have hw := Real.wronskian_airyAi_airyBi (x + 1)
  rw [h0, hd0] at hw
  simp only [zero_mul, sub_self] at hw
  have hpi : (0 : ℝ) < Real.pi⁻¹ := inv_pos.mpr Real.pi_pos
  linarith

/-- Strict positivity of `∫_0^∞ Ai(x + t)^2 dt` for all `x : ℝ`. -/
theorem integral_airyAi_sq_Ioi_pos (x : ℝ) :
    0 < ∫ t in Set.Ioi (0 : ℝ), Real.airyAi (x + t) ^ 2 := by
  rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun t => sq_nonneg _) (integrableOn_airyAi_sq_Ioi x)]
  obtain ⟨t₀, ht₀, hne⟩ := exists_pos_airyAi_ne_zero x
  have hcont : Continuous (fun t : ℝ => Real.airyAi (x + t) ^ 2) :=
    (Real.continuous_airyAi.comp (continuous_const.add continuous_id)).pow 2
  have hopen : IsOpen (Function.support (fun t : ℝ => Real.airyAi (x + t) ^ 2) ∩ Set.Ioi 0) :=
    (hcont.isOpen_support).inter isOpen_Ioi
  exact hopen.measure_pos volume ⟨t₀, by simp [Function.mem_support, hne], ht₀⟩

/-- Strict positivity of `∫_0^∞ t Ai(x + t)^2 dt` for all `x : ℝ`. -/
theorem integral_mul_airyAi_sq_Ioi_pos (x : ℝ) :
    0 < ∫ t in Set.Ioi (0 : ℝ), t * Real.airyAi (x + t) ^ 2 := by
  have hnn :
      0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] fun t : ℝ => t * Real.airyAi (x + t) ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (le_of_lt ht) (sq_nonneg _)
  rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae hnn
    (integrableOn_mul_airyAi_sq_Ioi x)]
  obtain ⟨t₀, ht₀, hne⟩ := exists_pos_airyAi_ne_zero x
  have hcont : Continuous (fun t : ℝ => t * Real.airyAi (x + t) ^ 2) :=
    continuous_id.mul ((Real.continuous_airyAi.comp (continuous_const.add continuous_id)).pow 2)
  have hopen : IsOpen (Function.support (fun t : ℝ => t * Real.airyAi (x + t) ^ 2) ∩ Set.Ioi 0) :=
    (hcont.isOpen_support).inter isOpen_Ioi
  exact hopen.measure_pos volume
    ⟨t₀, by simp [Function.mem_support, ht₀.ne', hne], ht₀⟩

/-- Key Airy integral identity for Proposition 2.6:
`∫_0^∞ (Ai'(x + t)^2 - Ai(x + t) Ai''(x + t)) dt = ∫_0^∞ t Ai(x + t)^2 dt`. -/
theorem integral_airy_wronskian_eq_integral_mul_sq (x : ℝ) :
    ∫ t in Set.Ioi (0 : ℝ),
      (deriv Real.airyAi (x + t) ^ 2 - Real.airyAi (x + t) * deriv (deriv Real.airyAi) (x + t)) =
      ∫ t in Set.Ioi (0 : ℝ), t * Real.airyAi (x + t) ^ 2 := by
  let μ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let F : ℝ × ℝ → ℝ := fun p => if p.1 < p.2 then Real.airyAi (x + p.2) ^ 2 else 0
  have hstep1 : ∀ t : ℝ, 0 < t →
      deriv Real.airyAi (x + t) ^ 2 - Real.airyAi (x + t) * deriv (deriv Real.airyAi) (x + t) =
        ∫ u in Set.Ioi (0 : ℝ), F (t, u) := by
    intro t ht
    have hker :
        deriv Real.airyAi (x + t) ^ 2 - Real.airyAi (x + t) * deriv (deriv Real.airyAi) (x + t) =
          (ProbabilityTheory.airyKernel ((x + t : ℝ) : ℂ) ((x + t : ℝ) : ℂ)).re := by
      rw [ProbabilityTheory.airyKernel_ofReal_diag (x + t), Complex.ofReal_re,
        airyAi_ode_real (x + t)]
      ring
    rw [hker, ProbabilityTheory.tw_re_aiKer_eq_int_Ioi₁ (x + t) (x + t)]
    have hsq : (fun s : ℝ => Real.airyAi (x + t + s) * Real.airyAi (x + t + s)) =
        fun s : ℝ => Real.airyAi (x + (t + s)) ^ 2 := by
      ext s; rw [sq, add_assoc]
    rw [hsq]
    have hshift :
        ∫ s in Set.Ioi (0 : ℝ), Real.airyAi (x + (t + s)) ^ 2 =
          ∫ u in Set.Ioi t, Real.airyAi (x + u) ^ 2 := by
      rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
        ← MeasureTheory.integral_indicator measurableSet_Ioi,
        ← MeasureTheory.integral_add_left_eq_self
          (fun u : ℝ => (Set.Ioi t).indicator (fun u => Real.airyAi (x + u) ^ 2) u) t]
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun s => ?_)
      by_cases hs : 0 < s
      · have hts : t < t + s := by linarith
        simp [Set.indicator_of_mem, hs, hts]
      · have hts : ¬ (t < t + s) := by linarith
        simp [Set.indicator_of_notMem, hs, hts]
    rw [hshift, ← MeasureTheory.integral_indicator measurableSet_Ioi,
      ← MeasureTheory.integral_indicator measurableSet_Ioi]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun u => ?_)
    by_cases htu : t < u
    · have hu0 : 0 < u := lt_trans ht htu
      simp [F, htu, hu0]
    · by_cases hu0 : 0 < u
      · simp [F, htu, hu0]
      · simp [F, htu, hu0]
  have hF_meas : Measurable F := by
    refine Measurable.ite ?_ ?_ measurable_const
    · exact measurableSet_lt measurable_fst measurable_snd
    · exact (Real.continuous_airyAi.measurable.comp
        (measurable_const.add measurable_snd)).pow_const 2
  have hF_inner : ∀ u : ℝ, 0 < u →
      ∫ t in Set.Ioi (0 : ℝ), F (t, u) = u * Real.airyAi (x + u) ^ 2 := by
    intro u hu
    have hind : ∀ t ∈ Set.Ioi (0 : ℝ),
        F (t, u) = (Set.Ioo (0 : ℝ) u).indicator (fun _ => Real.airyAi (x + u) ^ 2) t := by
      intro t ht
      by_cases htu : t < u
      · rw [Set.indicator_of_mem (show t ∈ Set.Ioo (0 : ℝ) u from ⟨ht, htu⟩)]
        simp [F, htu]
      · rw [Set.indicator_of_notMem (show t ∉ Set.Ioo (0 : ℝ) u from fun h => htu h.2)]
        simp [F, htu]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hind,
      MeasureTheory.setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_self_of_subset_right Set.Ioo_subset_Ioi_self,
      MeasureTheory.setIntegral_const, Measure.real_def, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal hu.le, smul_eq_mul]
  have hF_int : Integrable F (μ.prod μ) := by
    rw [MeasureTheory.integrable_prod_iff' hF_meas.aestronglyMeasurable]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hind : (fun t => F (t, u)) =ᵐ[μ]
          (Set.Ioo (0 : ℝ) u).indicator (fun _ => Real.airyAi (x + u) ^ 2) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        by_cases htu : t < u
        · rw [Set.indicator_of_mem (show t ∈ Set.Ioo (0 : ℝ) u from ⟨ht, htu⟩)]
          simp [F, htu]
        · rw [Set.indicator_of_notMem (show t ∉ Set.Ioo (0 : ℝ) u from fun h => htu h.2)]
          simp [F, htu]
      refine Integrable.congr ?_ hind.symm
      rw [MeasureTheory.integrable_indicator_iff measurableSet_Ioo]
      exact integrableOn_const (hs := by
        rw [Measure.restrict_apply measurableSet_Ioo,
          Set.inter_eq_self_of_subset_left Set.Ioo_subset_Ioi_self, Real.volume_Ioo]
        exact ENNReal.ofReal_lt_top.ne)
    · have hnorm_eq : (fun u => ∫ t, ‖F (t, u)‖ ∂μ) =ᵐ[μ]
          fun u => u * Real.airyAi (x + u) ^ 2 := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have hnn : ∀ t, ‖F (t, u)‖ = F (t, u) := fun t => by
          dsimp [F]
          split_ifs
          · exact Real.norm_of_nonneg (sq_nonneg _)
          · simp
        simp_rw [hnn]
        exact hF_inner u hu
      exact (integrableOn_mul_airyAi_sq_Ioi x).congr hnorm_eq.symm
  calc
    ∫ t in Set.Ioi (0 : ℝ),
        (deriv Real.airyAi (x + t) ^ 2 - Real.airyAi (x + t) * deriv (deriv Real.airyAi) (x + t))
      = ∫ t, (∫ u, F (t, u) ∂μ) ∂μ := by
        exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hstep1
    _ = ∫ u, (∫ t, F (t, u) ∂μ) ∂μ := MeasureTheory.integral_integral_swap hF_int
    _ = ∫ u in Set.Ioi (0 : ℝ), u * Real.airyAi (x + u) ^ 2 :=
        MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hF_inner

/-- Strict positivity of the limiting WNH edge spectral density for `eGinUE`. -/
theorem rhoWNHEdgeUE_pos {κ x y : ℝ} (hκ : 0 < κ) : 0 < rhoWNHEdgeUE κ x y := by
  rw [rhoWNHEdgeUE_def]
  have hint := integral_airyAi_sq_Ioi_pos x
  positivity

/-- Strict positivity of the limiting WNH edge spectral density for `eGinOE`. -/
theorem rhoWNHEdgeOE_pos {κ x y : ℝ} (hκ : 0 < κ) (hy : 0 < y) : 0 < rhoWNHEdgeOE κ x y := by
  rw [rhoWNHEdgeOE_def, integral_airy_wronskian_eq_integral_mul_sq]
  have hu : 0 < y / Real.sqrt κ := div_pos hy (Real.sqrt_pos.mpr hκ)
  have herfc : 0 < TauCeti.Real.erfc (y / Real.sqrt κ) := by
    simpa [TauCeti.Real.erfcAsympSum_zero] using TauCeti.Real.erfcAsympSum_even_lt_erfc 0 hu
  have hint := integral_mul_airyAi_sq_Ioi_pos x
  positivity

/-! ### Section 2: Erfc Tail Asymptotics and Shifted Integral Identity (Eq. 3.16) -/

/-- Leading asymptotic of `erfc(x)` as `x → +∞`: `√π x exp(x²) erfc(x) → 1`. -/
theorem tendsto_mul_exp_sq_mul_erfc_atTop :
    Tendsto (fun x : ℝ => Real.sqrt Real.pi * x * Real.exp (x ^ 2) * TauCeti.Real.erfc x)
      atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (2 * ε))
  refine ⟨max (N : ℝ) 1, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hNx : (N : ℝ) ≤ x := le_trans (le_max_left _ _) hx
  have hbd := TauCeti.Real.abs_erfc_sub_erfcAsympSum_lt 1 hx0
  have hsum1 : TauCeti.Real.erfcAsympSum 1 x = Real.exp (-x ^ 2) / (Real.sqrt Real.pi * x) := by
    rw [TauCeti.Real.erfcAsympSum_succ, TauCeti.Real.erfcAsympSum_zero,
      TauCeti.Real.erfcAsympCoeff_zero]
    simp
  have hcoeff1 : TauCeti.Real.erfcAsympCoeff 1 = 1 / 2 := by
    rw [TauCeti.Real.erfcAsympCoeff_succ, TauCeti.Real.erfcAsympCoeff_zero]
    norm_num
  rw [hsum1, hcoeff1] at hbd
  have hfac_pos : 0 < Real.sqrt Real.pi * x * Real.exp (x ^ 2) := by positivity
  have hdiff :
      Real.sqrt Real.pi * x * Real.exp (x ^ 2) * TauCeti.Real.erfc x - 1 =
        (Real.sqrt Real.pi * x * Real.exp (x ^ 2)) *
          (TauCeti.Real.erfc x - Real.exp (-x ^ 2) / (Real.sqrt Real.pi * x)) := by
    have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hexp_mul : Real.exp (x ^ 2) * Real.exp (-x ^ 2) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [mul_sub]
    congr 1
    calc
      (1 : ℝ) = Real.exp (x ^ 2) * Real.exp (-x ^ 2) := hexp_mul.symm
      _ = Real.sqrt Real.pi * x * Real.exp (x ^ 2) *
            (Real.exp (-x ^ 2) / (Real.sqrt Real.pi * x)) := by
        field_simp [hsqrt_ne, hx0.ne']
  rw [Real.dist_eq, hdiff, abs_mul, abs_of_pos hfac_pos]
  have hmul :
      Real.sqrt Real.pi * x * Real.exp (x ^ 2) *
          |TauCeti.Real.erfc x - Real.exp (-x ^ 2) / (Real.sqrt Real.pi * x)| <
        Real.sqrt Real.pi * x * Real.exp (x ^ 2) *
          (Real.exp (-x ^ 2) / (Real.sqrt Real.pi * x) * ((1 / 2 : ℝ) / x ^ (2 * 1))) :=
    mul_lt_mul_of_pos_left hbd hfac_pos
  have hrhs :
      Real.sqrt Real.pi * x * Real.exp (x ^ 2) *
          (Real.exp (-x ^ 2) / (Real.sqrt Real.pi * x) * ((1 / 2 : ℝ) / x ^ (2 * 1))) =
        1 / (2 * x ^ 2) := by
    have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hexp_mul : Real.exp (x ^ 2) * Real.exp (-x ^ 2) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc
      Real.sqrt Real.pi * x * Real.exp (x ^ 2) *
          (Real.exp (-x ^ 2) / (Real.sqrt Real.pi * x) * ((1 / 2 : ℝ) / x ^ (2 * 1)))
        = (Real.exp (x ^ 2) * Real.exp (-x ^ 2)) *
            ((Real.sqrt Real.pi * x) / (Real.sqrt Real.pi * x)) * (1 / (2 * x ^ 2)) := by
          simp only [mul_one]; ring
      _ = 1 / (2 * x ^ 2) := by
          rw [hexp_mul, div_self (mul_ne_zero hsqrt_ne hx0.ne'), one_mul, one_mul]
  rw [hrhs] at hmul
  have hx_le_sq : x ≤ x ^ 2 := by nlinarith
  have h1 : 1 / (2 * x ^ 2) ≤ 1 / (2 * x) := by
    apply one_div_le_one_div_of_le (by positivity)
    linarith
  have h2 : 1 / (2 * x) < ε := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * x)]
    have hN' : 1 / (2 * ε) < x := lt_of_lt_of_le hN hNx
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * ε)] at hN'
    linarith
  linarith

/-- Shifted complementary error function integral (equivalent to Eq. 3.16):
`∫_0^∞ (1/2) erfc(a + u / √2) du = (2π)^{-1/2} exp(-a²) - (a / √2) erfc(a)`. -/
theorem integral_half_erfc_shift_Ioi (a : ℝ) :
    ∫ u in Set.Ioi (0 : ℝ), (1 / 2 : ℝ) * TauCeti.Real.erfc (a + u / Real.sqrt 2) =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(a ^ 2)) -
        (a / Real.sqrt 2) * TauCeti.Real.erfc a := by
  let F : ℝ → ℝ := fun u =>
    (1 / 2 : ℝ) * (u + Real.sqrt 2 * a) * TauCeti.Real.erfc (a + u / Real.sqrt 2) -
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((a + u / Real.sqrt 2) ^ 2))
  have hs2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hspi_pos : (0 : ℝ) < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hderiv : ∀ u ∈ Set.Ici (0 : ℝ),
      HasDerivAt F ((1 / 2 : ℝ) * TauCeti.Real.erfc (a + u / Real.sqrt 2)) u := by
    intro u _
    have hw : HasDerivAt (fun t : ℝ => a + t / Real.sqrt 2) (1 / Real.sqrt 2) u := by
      simpa using (hasDerivAt_id u).div_const (Real.sqrt 2) |>.const_add a
    have herfc :
        HasDerivAt (fun t : ℝ => TauCeti.Real.erfc (a + t / Real.sqrt 2))
          (-(2 / Real.sqrt Real.pi * Real.exp (-((a + u / Real.sqrt 2) ^ 2))) *
            (1 / Real.sqrt 2)) u :=
      (TauCeti.Real.hasDerivAt_erfc (a + u / Real.sqrt 2)).comp u hw
    have hlin : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * (t + Real.sqrt 2 * a)) (1 / 2 : ℝ) u := by
      simpa using ((hasDerivAt_id u).add_const (Real.sqrt 2 * a)).const_mul (1 / 2 : ℝ)
    have hterm1 := hlin.mul herfc
    have hsq_pos : HasDerivAt (fun t : ℝ => (a + t / Real.sqrt 2) ^ 2)
        (2 * (a + u / Real.sqrt 2) * (1 / Real.sqrt 2)) u := by
      simpa [Function.comp_def, pow_one] using (hasDerivAt_pow 2 (a + u / Real.sqrt 2)).comp u hw
    have hsq : HasDerivAt (fun t : ℝ => -((a + t / Real.sqrt 2) ^ 2))
        (-(2 * (a + u / Real.sqrt 2) * (1 / Real.sqrt 2))) u := by
      simpa [Function.comp_def] using (hasDerivAt_neg ((a + u / Real.sqrt 2) ^ 2)).comp u hsq_pos
    have hterm2 := (hsq.exp).const_mul (Real.sqrt (2 * Real.pi))⁻¹
    have hsub := hterm1.sub hterm2
    convert hsub using 1
    have hsqrt_mul : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
      Real.sqrt_mul zero_le_two Real.pi
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have hsq3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hsq2]
    rw [hsqrt_mul]
    field_simp [hs2_pos.ne', hspi_pos.ne']
    rw [hsq3, hsq2]
    ring
  have hlim : Tendsto F atTop (𝓝 0) := by
    have hw_top : Tendsto (fun u : ℝ => a + u / Real.sqrt 2) atTop atTop :=
      Filter.tendsto_atTop_add_const_left atTop a
        (Filter.Tendsto.atTop_div_const hs2_pos tendsto_id)
    have hexp0 : Tendsto (fun u : ℝ => Real.exp (-((a + u / Real.sqrt 2) ^ 2))) atTop (𝓝 0) := by
      have hsq_top : Tendsto (fun w : ℝ => -w ^ 2) atTop atBot :=
        Filter.tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
      exact (Real.tendsto_exp_atBot.comp hsq_top).comp hw_top
    have ht1 :
        Tendsto (fun u : ℝ =>
          (1 / 2 : ℝ) * (u + Real.sqrt 2 * a) * TauCeti.Real.erfc (a + u / Real.sqrt 2))
          atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_
        ((hexp0.const_mul (Real.sqrt 2 / (2 * Real.sqrt Real.pi))).trans (by simp))
      filter_upwards [hw_top.eventually (Filter.eventually_gt_atTop (0 : ℝ))] with u hu
      have herfc_lt := TauCeti.Real.erfc_lt_erfcAsympSum_odd 0 hu
      have hsum1 :
          TauCeti.Real.erfcAsympSum 1 (a + u / Real.sqrt 2) =
            Real.exp (-((a + u / Real.sqrt 2) ^ 2)) /
              (Real.sqrt Real.pi * (a + u / Real.sqrt 2)) := by
        rw [TauCeti.Real.erfcAsympSum_succ, TauCeti.Real.erfcAsympSum_zero,
          TauCeti.Real.erfcAsympCoeff_zero]
        simp
      rw [hsum1] at herfc_lt
      have hlin_eq : u + Real.sqrt 2 * a = Real.sqrt 2 * (a + u / Real.sqrt 2) := by
        field_simp [hs2_pos.ne']
        ring
      have hpos : 0 ≤ (1 / 2 : ℝ) * (u + Real.sqrt 2 * a) *
          TauCeti.Real.erfc (a + u / Real.sqrt 2) := by
        rw [hlin_eq]
        have := (TauCeti.Real.erfc_pos (a + u / Real.sqrt 2)).le
        positivity
      rw [Real.norm_eq_abs, abs_of_nonneg hpos, hlin_eq]
      have hmul := mul_le_mul_of_nonneg_left herfc_lt.le
        (show 0 ≤ (1 / 2 : ℝ) * (Real.sqrt 2 * (a + u / Real.sqrt 2)) by positivity)
      refine hmul.trans_eq ?_
      have hw_ne : a + u / Real.sqrt 2 ≠ 0 := hu.ne'
      calc
        1 / 2 * (Real.sqrt 2 * (a + u / Real.sqrt 2)) *
            (Real.exp (-((a + u / Real.sqrt 2) ^ 2)) /
              (Real.sqrt Real.pi * (a + u / Real.sqrt 2)))
          = ((a + u / Real.sqrt 2) / (a + u / Real.sqrt 2)) *
              (Real.sqrt 2 / (2 * Real.sqrt Real.pi) *
                Real.exp (-((a + u / Real.sqrt 2) ^ 2))) := by
            simp only [div_eq_mul_inv, mul_inv]; ring
        _ = Real.sqrt 2 / (2 * Real.sqrt Real.pi) *
              Real.exp (-((a + u / Real.sqrt 2) ^ 2)) := by
            rw [div_self hw_ne, one_mul]
    have ht2 :
        Tendsto (fun u : ℝ =>
          (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((a + u / Real.sqrt 2) ^ 2)))
          atTop (𝓝 0) := by
      simpa using hexp0.const_mul (Real.sqrt (2 * Real.pi))⁻¹
    simpa [F] using ht1.sub ht2
  have hint := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hderiv
    (fun u _ => mul_nonneg (by norm_num) (TauCeti.Real.erfc_pos _).le) hlim
  rw [hint]
  simp only [F, zero_div, add_zero, zero_add]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  field_simp [hs2_pos.ne']
  ring_nf
  rw [hsq2]
  ring

/-! ### Section 3: Corollary 2.4, Remark 2.5, Remark 2.10, and Literal Eq. (2.4) Erratum -/

/-- Exact algebraic identity of Corollary 2.4 (Eq. 2.19). -/
theorem weightedCondOverlapSNHEdge_eq_ratio {τ θ η : ℝ} (hτ : |τ| < 1) :
    (2 * Real.sqrt ((1 - τ ^ 2) * (1 + τ ^ 2 - 2 * τ * Real.cos (2 * θ))))⁻¹ *
        (overlapSNHEdge τ θ η / rhoSNHEdge τ η) =
      weightedCondOverlapSNHEdge (η / Real.sqrt (1 - τ ^ 2)) := by
  rw [overlapSNHEdge_def, rhoSNHEdge_def, weightedCondOverlapSNHEdge_def]
  have h1 : 0 < 1 - τ ^ 2 := by nlinarith [sq_abs τ, abs_nonneg τ]
  have hD : 0 < 1 + τ ^ 2 - 2 * τ * Real.cos (2 * θ) := by
    have hp := snhNormFactor_pos hτ θ
    rw [snhNormFactor_def] at hp
    exact Real.sqrt_pos.mp hp
  have hs1 : 0 < Real.sqrt (1 - τ ^ 2) := Real.sqrt_pos.mpr h1
  have hsD : 0 < Real.sqrt (1 + τ ^ 2 - 2 * τ * Real.cos (2 * θ)) := Real.sqrt_pos.mpr hD
  have hsqrt_mul :
      Real.sqrt ((1 - τ ^ 2) * (1 + τ ^ 2 - 2 * τ * Real.cos (2 * θ))) =
        Real.sqrt (1 - τ ^ 2) * Real.sqrt (1 + τ ^ 2 - 2 * τ * Real.cos (2 * θ)) :=
    Real.sqrt_mul h1.le _
  have hsqrt_div :
      Real.sqrt ((1 + τ ^ 2 - 2 * τ * Real.cos (2 * θ)) / (1 - τ ^ 2)) =
        Real.sqrt (1 + τ ^ 2 - 2 * τ * Real.cos (2 * θ)) / Real.sqrt (1 - τ ^ 2) :=
    Real.sqrt_div hD.le _
  have harg : Real.sqrt (2 / (1 - τ ^ 2)) * η = Real.sqrt 2 * (η / Real.sqrt (1 - τ ^ 2)) := by
    rw [Real.sqrt_div zero_le_two]
    ring
  have hexp : -(2 * η ^ 2) / (1 - τ ^ 2) = -(2 * (η / Real.sqrt (1 - τ ^ 2)) ^ 2) := by
    rw [div_pow, Real.sq_sqrt h1.le]
    ring
  have herfc_ne : TauCeti.Real.erfc (Real.sqrt 2 * (η / Real.sqrt (1 - τ ^ 2))) ≠ 0 :=
    (TauCeti.Real.erfc_pos _).ne'
  rw [hsqrt_mul, hsqrt_div, harg, hexp]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hsq1 : Real.sqrt (1 - τ ^ 2) ^ 2 = 1 - τ ^ 2 := Real.sq_sqrt h1.le
  field_simp [h1.ne', hs1.ne', hsD.ne', hpi_ne, herfc_ne]
  rw [hsq1]

/-- Remark 2.5: at `τ = 0`, the SNH edge spectral density reduces to the classical Ginibre
limit. -/
theorem rhoSNHEdge_zero_tau (η : ℝ) :
    rhoSNHEdge 0 η = (2 * Real.pi)⁻¹ * TauCeti.Real.erfc (Real.sqrt 2 * η) := by
  rw [rhoSNHEdge_def]
  norm_num

/-- Remark 2.5: at `τ = 0`, the SNH edge self-overlap reduces to the `θ`-independent classical
Ginibre limit. -/
theorem overlapSNHEdge_zero_tau (θ η : ℝ) :
    overlapSNHEdge 0 θ η =
      Real.pi⁻¹ * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(2 * η ^ 2)) -
        η * TauCeti.Real.erfc (Real.sqrt 2 * η)) := by
  rw [overlapSNHEdge_def]
  norm_num

/-- Remark 2.10 (WNH non-universality): the limiting eGinOE conditional self-overlap is strictly
greater than `1` for all `κ > 0, y > 0`, whereas the eGinUE conditional self-overlap approaches
`1` in the same limit. -/
theorem one_lt_condOverlapWNHEdgeOE {κ y : ℝ} (hκ : 0 < κ) (hy : 0 < y) :
    1 < condOverlapWNHEdgeOE κ y := by
  rw [condOverlapWNHEdgeOE_def]
  have hsk : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ
  have hspi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hu : 0 < y / Real.sqrt κ := div_pos hy hsk
  have herfc_pos : 0 < TauCeti.Real.erfc (y / Real.sqrt κ) := TauCeti.Real.erfc_pos _
  have herfc_lt := TauCeti.Real.erfc_lt_erfcAsympSum_odd 0 hu
  have hsum1 :
      TauCeti.Real.erfcAsympSum 1 (y / Real.sqrt κ) =
        Real.exp (-((y / Real.sqrt κ) ^ 2)) / (Real.sqrt Real.pi * (y / Real.sqrt κ)) := by
    rw [TauCeti.Real.erfcAsympSum_succ, TauCeti.Real.erfcAsympSum_zero,
      TauCeti.Real.erfcAsympCoeff_zero]
    simp
  rw [hsum1] at herfc_lt
  have hsq : (y / Real.sqrt κ) ^ 2 = y ^ 2 / κ := by
    rw [div_pow, Real.sq_sqrt hκ.le]
  rw [hsq] at herfc_lt
  have h1 : y * TauCeti.Real.erfc (y / Real.sqrt κ) <
      Real.sqrt (κ / Real.pi) * Real.exp (-(y ^ 2 / κ)) := by
    have hmul := mul_lt_mul_of_pos_left herfc_lt hy
    refine hmul.trans_eq ?_
    rw [Real.sqrt_div hκ.le]
    field_simp [hy.ne', hsk.ne', hspi.ne']
  have h2 : 0 < (κ / (2 * y)) * TauCeti.Real.erfc (y / Real.sqrt κ) := by positivity
  rw [inv_mul_eq_div, one_lt_div (mul_pos hy herfc_pos)]
  linarith

/-- Erratum counterexample for literal Eq. (2.4) of `arXiv:2405.02103v1`:
for every `N ≥ 2`, `τ ∈ [0, 1)`, and `z` with `Im(z) < 0`, literal Eq. (2.4) is strictly negative
because it writes `Im(z)` instead of `|Im(z)|`. -/
theorem rhoEGinOELiteral_neg_of_im_neg {N : ℕ} (hN : 2 ≤ N) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1)
    {z : ℂ} (hz : z.im < 0) :
    rhoEGinOELiteral N τ z < 0 := by
  have hτ : |τ| < 1 := abs_lt.mpr ⟨by linarith, hτ1⟩
  have heq : rhoEGinOELiteral N τ z = -rhoEGinOE N τ z := by
    rw [rhoEGinOELiteral_def, rhoEGinOE_of_two_le hN, prefactorRhoOE_def]
    simp only [hN, ↓reduceIte, abs_of_neg hz]
    ring
  rw [heq, neg_lt_zero, rhoEGinOE_of_two_le hN]
  exact mul_pos (prefactorRhoOE_pos hτ hz.ne) (auxPN_pos (N - 2) hτ0 z)

/-- Concrete counterexample for literal Eq. (2.4) at `N = 2, τ = 0, z = -i`. -/
theorem rhoEGinOELiteral_neg_at_neg_I : rhoEGinOELiteral 2 0 (-Complex.I) < 0 :=
  rhoEGinOELiteral_neg_of_im_neg le_rfl le_rfl zero_lt_one (by simp)

end Papers.arxiv_2405_02103
