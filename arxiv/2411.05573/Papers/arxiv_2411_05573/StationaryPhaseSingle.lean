module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Hughes, Solomon Lugmayer,
   Andrew Pearce‐Crump, "The second moment of the Riemann zeta function at its local extrema",
   arXiv:2411.05573, https://arxiv.org/abs/2411.05573, DOI: https://doi.org/10.1112/jlms.70250.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_05573.StationaryPhaseWindow

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Uniform Single-Term Stationary Phase Theorem

This module proves the uniform single-term stationary phase error bound
`Papers.arxiv_2411_05573.exists_norm_single_term_stationaryPhase_le` for vertical integrals
`(1 / (2 * π)) * ∫ t in T₀..T, χ(1 - c - i t) * (log (t / (2 * π))) ^ k * m ^ (-i t)`
in `namespace Papers.arxiv_2411_05573`, uniformly across `c ∈ [1, B]`, `T₀ ≥ 4 * π`, `T ≥ 2 * T₀`,
`m ≥ 1`, and `k : ℤ`.

## Main declarations

- `Papers.arxiv_2411_05573.stationaryPhaseTerm`,
  `Papers.arxiv_2411_05573.stationaryPhaseMainTerm`,
  `Papers.arxiv_2411_05573.stationaryPhaseSingleErr`: single-term vertical stationary phase
  integral,
  its main term `m ^ c * (log m) ^ k` on `T₀ ≤ 2 * π * m ≤ T`, and the explicit error envelope.
- `Papers.arxiv_2411_05573.exists_norm_single_term_stationaryPhase_le`: uniform single-term
  stationary
  phase error bound on `c ∈ [1, B]`, `T₀ ≥ 4 * π`, `T ≥ 2 * T₀`, `m ≥ 1`, `k : ℤ`.

## Source correspondence

- `main.tex`, Lemma: single-term
  stationary phase estimate supporting `Papers.arxiv_2411_05573.StationaryPhase`.

## Formalization Notes

None (requires lower limit `T₀ ≥ 4 * π` to avoid the pole at `t = 2 * π` when `k < 0`, as
documented in `Papers.arxiv_2411_05573.OscillatoryIntegrals`).
-/

@[expose] public section

open Complex Real MeasureTheory Filter Topology Set
open PaperLib

namespace Papers.arxiv_2411_05573

/-! ### Section 1: Single-term stationary phase theorem -/

/-- The single-term vertical stationary phase integral
`(1 / (2 * π)) * ∫ t in T₀..T, χ(1 - c - i t) * (log (t / (2 * π))) ^ k * m ^ (-i t)`. -/
noncomputable def stationaryPhaseTerm (c : ℝ) (k : ℤ) (T₀ T : ℝ) (m : ℕ) : ℂ :=
  (1 / (2 * Real.pi : ℂ)) *
    ∫ t in T₀..T, RiemannZeta.chiFactor (1 - (c : ℂ) - (t : ℂ) * I) *
      (((Real.log (t / (2 * Real.pi))) ^ k : ℝ) : ℂ) * (m : ℂ) ^ (-((t : ℂ) * I))

/-- Definitional unfolding of `stationaryPhaseTerm`. -/
lemma stationaryPhaseTerm_def (c : ℝ) (k : ℤ) (T₀ T : ℝ) (m : ℕ) :
    stationaryPhaseTerm c k T₀ T m =
      (1 / (2 * Real.pi : ℂ)) *
        ∫ t in T₀..T, RiemannZeta.chiFactor (1 - (c : ℂ) - (t : ℂ) * I) *
          (((Real.log (t / (2 * Real.pi))) ^ k : ℝ) : ℂ) * (m : ℂ) ^ (-((t : ℂ) * I)) :=
  rfl

/-- The stationary phase main term for index `m`: `m ^ c * (log m) ^ k` when
`T₀ ≤ 2 * π * m ≤ T`, and `0` otherwise. -/
noncomputable def stationaryPhaseMainTerm (c : ℝ) (k : ℤ) (T₀ T : ℝ) (m : ℕ) : ℂ :=
  if T₀ ≤ 2 * Real.pi * (m : ℝ) ∧ 2 * Real.pi * (m : ℝ) ≤ T then
    (((m : ℝ) ^ c * (Real.log (m : ℝ)) ^ k : ℝ) : ℂ)
  else 0

/-- Definitional unfolding of `stationaryPhaseMainTerm`. -/
lemma stationaryPhaseMainTerm_def (c : ℝ) (k : ℤ) (T₀ T : ℝ) (m : ℕ) :
    stationaryPhaseMainTerm c k T₀ T m =
      if T₀ ≤ 2 * Real.pi * (m : ℝ) ∧ 2 * Real.pi * (m : ℝ) ≤ T then
        (((m : ℝ) ^ c * (Real.log (m : ℝ)) ^ k : ℝ) : ℂ)
      else 0 :=
  rfl

/-- Explicit single-term stationary phase error bound envelope (before multiplying by `C(B, k)`). -/
noncomputable def stationaryPhaseSingleErr (c : ℝ) (k : ℤ) (T₀ T : ℝ) (m : ℕ) : ℝ :=
  let t₀ : ℝ := 2 * Real.pi * (m : ℝ)
  let wT : ℝ := spWeight c k T
  let wt₀ : ℝ := (m : ℝ) ^ (c - 1 / 2) * (Real.log (m : ℝ)) ^ k
  if t₀ ≤ T₀ / 2 ∨ 2 * T ≤ t₀ then wT
  else if t₀ < T₀ then
    wT + Real.sqrt (2 * T₀) * spWeight c k (2 * T₀)
  else if t₀ ≤ T then
    wT + wt₀ +
      (if (3 / 4) * T < t₀ then
        wt₀ * (if t₀ < T then min (Real.sqrt T) (T / (T - t₀)) else Real.sqrt T)
      else 0) +
      (if t₀ < (4 / 3) * T₀ then wt₀ * Real.sqrt t₀ else 0)
  else
    wT + wT * min (Real.sqrt T) (T / (t₀ - T))

/-- Definitional unfolding of `stationaryPhaseSingleErr`. -/
lemma stationaryPhaseSingleErr_def (c : ℝ) (k : ℤ) (T₀ T : ℝ) (m : ℕ) :
    stationaryPhaseSingleErr c k T₀ T m =
      let t₀ : ℝ := 2 * Real.pi * (m : ℝ)
      let wT : ℝ := spWeight c k T
      let wt₀ : ℝ := (m : ℝ) ^ (c - 1 / 2) * (Real.log (m : ℝ)) ^ k
      if t₀ ≤ T₀ / 2 ∨ 2 * T ≤ t₀ then wT
      else if t₀ < T₀ then
        wT + Real.sqrt (2 * T₀) * spWeight c k (2 * T₀)
      else if t₀ ≤ T then
        wT + wt₀ +
          (if (3 / 4) * T < t₀ then
            wt₀ * (if t₀ < T then min (Real.sqrt T) (T / (T - t₀)) else Real.sqrt T)
          else 0) +
          (if t₀ < (4 / 3) * T₀ then wt₀ * Real.sqrt t₀ else 0)
      else
        wT + wT * min (Real.sqrt T) (T / (t₀ - T)) :=
  rfl

private lemma stationaryPhaseSingleErr_ge_wT {c T₀ T : ℝ} {k : ℤ} {m : ℕ}
    (hT₀ : 4 * Real.pi ≤ T₀) (hT : 2 * T₀ ≤ T) :
    spWeight c k T ≤ stationaryPhaseSingleErr c k T₀ T m := by
  have hwT : 0 ≤ spWeight c k T := (spWeight_pos (by linarith [Real.pi_pos])).le
  have hw2T₀ : 0 ≤ spWeight c k (2 * T₀) := (spWeight_pos (by linarith [Real.pi_pos])).le
  rw [stationaryPhaseSingleErr_def]
  set t₀ : ℝ := 2 * Real.pi * (m : ℝ)
  change spWeight c k T ≤
    if t₀ ≤ T₀ / 2 ∨ 2 * T ≤ t₀ then spWeight c k T
    else if t₀ < T₀ then spWeight c k T + Real.sqrt (2 * T₀) * spWeight c k (2 * T₀)
    else if t₀ ≤ T then
      spWeight c k T + (m : ℝ) ^ (c - 1 / 2) * (Real.log (m : ℝ)) ^ k +
        (if (3 / 4) * T < t₀ then
          (m : ℝ) ^ (c - 1 / 2) * (Real.log (m : ℝ)) ^ k *
            (if t₀ < T then min (Real.sqrt T) (T / (T - t₀)) else Real.sqrt T)
        else 0) +
        (if t₀ < (4 / 3) * T₀ then
          (m : ℝ) ^ (c - 1 / 2) * (Real.log (m : ℝ)) ^ k * Real.sqrt t₀ else 0)
    else spWeight c k T + spWeight c k T * min (Real.sqrt T) (T / (t₀ - T))
  by_cases h1 : t₀ ≤ T₀ / 2 ∨ 2 * T ≤ t₀
  · simp only [h1, ↓reduceIte, le_rfl]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : t₀ < T₀
    · simp only [h2, ↓reduceIte]
      linarith [mul_nonneg (Real.sqrt_nonneg (2 * T₀)) hw2T₀]
    · simp only [h2, ↓reduceIte]
      by_cases h3 : t₀ ≤ T
      · simp only [h3, ↓reduceIte]
        have hm_ge : (2 : ℝ) ≤ m := by
          have ht₀_ge : T₀ ≤ t₀ := not_lt.mp h2
          dsimp only [t₀] at ht₀_ge; nlinarith [Real.pi_pos]
        have hlogm : 0 < Real.log (m : ℝ) :=
          lt_of_lt_of_le (by linarith [log_two_gt_half]) (Real.log_le_log zero_lt_two hm_ge)
        have hwt₀ : 0 ≤ (m : ℝ) ^ (c - 1 / 2) * (Real.log (m : ℝ)) ^ k := by positivity
        have hp1 : 0 ≤ if (3 / 4) * T < t₀ then
            (m : ℝ) ^ (c - 1 / 2) * (Real.log (m : ℝ)) ^ k *
              (if t₀ < T then min (Real.sqrt T) (T / (T - t₀)) else Real.sqrt T) else 0 := by
          split_ifs with ha hb
          · exact mul_nonneg hwt₀
              (le_min (Real.sqrt_nonneg _) (div_nonneg (by linarith [Real.pi_pos]) (by linarith)))
          · exact mul_nonneg hwt₀ (Real.sqrt_nonneg _)
          · exact le_rfl
        have hp2 : 0 ≤ if t₀ < (4 / 3) * T₀ then
            (m : ℝ) ^ (c - 1 / 2) * (Real.log (m : ℝ)) ^ k * Real.sqrt t₀ else 0 := by
          split_ifs <;> positivity
        linarith
      · simp only [h3, ↓reduceIte]
        have hmin : 0 ≤ min (Real.sqrt T) (T / (t₀ - T)) :=
          le_min (Real.sqrt_nonneg _)
            (div_nonneg (by linarith [Real.pi_pos]) (by linarith [not_le.mp h3]))
        linarith [mul_nonneg hwT hmin]

private lemma continuousOn_spWeight_mul_exp_spPhase {c T₀ T : ℝ} {k : ℤ} {m : ℕ}
    (hT₀ : 4 * Real.pi ≤ T₀) (hm : 1 ≤ m) :
    ContinuousOn
      (fun t : ℝ ↦ (spWeight c k t : ℂ) * Complex.exp (I * (spPhase m t : ℂ)))
      (Set.Icc T₀ T) := by
  have hT₀_pos : 0 < T₀ := by linarith [Real.pi_pos]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsp_c : ContinuousOn (spPhase m) (Set.Icc T₀ T) := by
    have heq : spPhase m = fun t : ℝ ↦
        t * Real.log (t / (2 * Real.pi * Real.exp 1 * (m : ℝ))) - Real.pi / 4 :=
      funext (spPhase_def m)
    rw [heq]
    refine (continuousOn_id.mul ((continuousOn_id.div_const _).log fun t ht ↦ ?_)).sub
      continuousOn_const
    exact (div_pos (hT₀_pos.trans_le ht.1) (by positivity)).ne'
  exact (Complex.continuous_ofReal.comp_continuousOn (continuousOn_spWeight hT₀)).mul
    (Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hsp_c)))

private lemma norm_stirling_remainder_integral_le {B : ℝ} (hB : 1 ≤ B) (k : ℤ) :
    ∃ C > 0, ∀ c ∈ Set.Icc (1 : ℝ) B, ∀ T₀ T : ℝ, 4 * Real.pi ≤ T₀ → T₀ ≤ T → ∀ m : ℕ, 1 ≤ m →
      ‖stationaryPhaseTerm c k T₀ T m -
          (1 / (2 * Real.pi : ℂ)) *
            ∫ t in T₀..T, (spWeight c k t : ℂ) * Complex.exp (I * (spPhase m t : ℂ))‖ ≤
        C * spWeight c k T := by
  obtain ⟨C_S, hC_S_pos, hC_S⟩ := exists_norm_chiStirlingRem_le_of_mem_Icc hB
  refine ⟨C_S * spWeightIntConst k, mul_pos hC_S_pos (spWeightIntConst_pos k),
    fun c hc T₀ T hT₀ hT m hm ↦ ?_⟩
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hc_pos : 0 < c := by linarith [hc.1]
  have hT₀_pos : 0 < T₀ := by linarith [Real.pi_pos]
  have hfactor : ∀ t ∈ Set.Icc T₀ T,
      RiemannZeta.chiFactor (1 - (c : ℂ) - (t : ℂ) * I) *
        (((Real.log (t / (2 * Real.pi))) ^ k : ℝ) : ℂ) * (m : ℂ) ^ (-((t : ℂ) * I)) =
      (spWeight c k t : ℂ) * Complex.exp (I * (spPhase m t : ℂ)) +
        (spWeight c k t : ℂ) * Complex.exp (I * (spPhase m t : ℂ)) * chiStirlingRem c t := by
    intro t ht
    have ht_pos : 0 < t := hT₀_pos.trans_le ht.1
    rw [chiFactor_eq_stirling ht_pos]
    have hcpow : (m : ℂ) ^ (-((t : ℂ) * I)) =
        Complex.exp (-(I * ((t * Real.log (m : ℝ) : ℝ) : ℂ))) := by
      rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (by omega)),
        ← Complex.ofReal_natCast, ← Complex.ofReal_log hm_pos.le]
      congr 1; push_cast; ring
    have hexp_mul :
        Complex.exp (I * ((t * Real.log (t / (2 * Real.pi * Real.exp 1)) - Real.pi / 4 : ℝ) : ℂ)) *
          (m : ℂ) ^ (-((t : ℂ) * I)) = Complex.exp (I * (spPhase m t : ℂ)) := by
      rw [hcpow, ← Complex.exp_add]
      congr 1
      have hlog : Real.log (t / (2 * Real.pi * Real.exp 1)) - Real.log (m : ℝ) =
          Real.log (t / (2 * Real.pi * Real.exp 1 * (m : ℝ))) := by
        rw [← Real.log_div (div_pos ht_pos (by positivity)).ne' hm_pos.ne', div_div]
      have hre : (t * Real.log (t / (2 * Real.pi * Real.exp 1)) - Real.pi / 4) -
          t * Real.log (m : ℝ) = spPhase m t := by
        rw [spPhase_def]; linear_combination t * hlog
      rw [← hre]; push_cast; ring
    rw [spWeight_def]
    calc (((t / (2 * Real.pi)) ^ (c - 1 / 2) : ℝ) : ℂ) *
            Complex.exp (I * ((t * Real.log (t / (2 * Real.pi * Real.exp 1)) -
              Real.pi / 4 : ℝ) : ℂ)) * (1 + chiStirlingRem c t) *
            (((Real.log (t / (2 * Real.pi))) ^ k : ℝ) : ℂ) * (m : ℂ) ^ (-((t : ℂ) * I))
        = (((t / (2 * Real.pi)) ^ (c - 1 / 2) * (Real.log (t / (2 * Real.pi))) ^ k : ℝ) : ℂ) *
            (Complex.exp (I * ((t * Real.log (t / (2 * Real.pi * Real.exp 1)) -
              Real.pi / 4 : ℝ) : ℂ)) * (m : ℂ) ^ (-((t : ℂ) * I))) *
            (1 + chiStirlingRem c t) := by push_cast; ring
      _ = (((t / (2 * Real.pi)) ^ (c - 1 / 2) * (Real.log (t / (2 * Real.pi))) ^ k : ℝ) : ℂ) *
            Complex.exp (I * (spPhase m t : ℂ)) * (1 + chiStirlingRem c t) := by rw [hexp_mul]
      _ = _ := by ring
  have hcont_orig : ContinuousOn (fun t : ℝ ↦
      RiemannZeta.chiFactor (1 - (c : ℂ) - (t : ℂ) * I) *
        (((Real.log (t / (2 * Real.pi))) ^ k : ℝ) : ℂ) * (m : ℂ) ^ (-((t : ℂ) * I)))
      (Set.Icc T₀ T) := by
    have hlog_c : ContinuousOn (fun t : ℝ ↦ (Real.log (t / (2 * Real.pi))) ^ k) (Set.Icc T₀ T) := by
      have hdiv : ContinuousOn (fun t : ℝ ↦ t / (2 * Real.pi)) (Set.Icc T₀ T) :=
        continuousOn_id.div_const (2 * Real.pi)
      have hlg : ContinuousOn (fun t : ℝ ↦ Real.log (t / (2 * Real.pi))) (Set.Icc T₀ T) :=
        hdiv.log fun t ht ↦ (div_pos (hT₀_pos.trans_le ht.1) h2pi_pos).ne'
      exact hlg.zpow₀ k fun t ht ↦ Or.inl (lt_of_lt_of_le (by linarith [log_two_gt_half])
        (log_div_two_pi_ge_log_two (hT₀.trans ht.1))).ne'
    have hcpow_c : Continuous (fun t : ℝ ↦ (m : ℂ) ^ (-((t : ℂ) * I))) := by
      have heq : (fun t : ℝ ↦ (m : ℂ) ^ (-((t : ℂ) * I))) =
          fun t : ℝ ↦ Complex.exp (Complex.log (m : ℂ) * -((t : ℂ) * I)) :=
        funext fun t ↦ Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (by omega)) _
      rw [heq]; fun_prop
    exact (((continuous_chiFactor_vertical hc_pos).continuousOn).mul
      (Complex.continuous_ofReal.comp_continuousOn hlog_c)).mul hcpow_c.continuousOn
  have hcont_main : ContinuousOn (fun t : ℝ ↦
      (spWeight c k t : ℂ) * Complex.exp (I * (spPhase m t : ℂ))) (Set.Icc T₀ T) :=
    continuousOn_spWeight_mul_exp_spPhase hT₀ hm
  rw [stationaryPhaseTerm_def, ← mul_sub,
    ← intervalIntegral.integral_sub (hcont_orig.intervalIntegrable_of_Icc hT)
      (hcont_main.intervalIntegrable_of_Icc hT)]
  have hsub_eq : ∫ t in T₀..T,
        (RiemannZeta.chiFactor (1 - (c : ℂ) - (t : ℂ) * I) *
          (((Real.log (t / (2 * Real.pi))) ^ k : ℝ) : ℂ) * (m : ℂ) ^ (-((t : ℂ) * I)) -
          (spWeight c k t : ℂ) * Complex.exp (I * (spPhase m t : ℂ))) =
      ∫ t in T₀..T, (spWeight c k t : ℂ) * Complex.exp (I * (spPhase m t : ℂ)) *
        chiStirlingRem c t := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hT] at ht
    rw [hfactor t ht]; ring
  rw [hsub_eq, norm_mul]
  have h2pi_norm : ‖(1 / (2 * Real.pi : ℂ))‖ ≤ 1 := by
    rw [one_div, norm_inv, show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg h2pi_pos.le]
    exact inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])
  have hint_le : ‖∫ t in T₀..T, (spWeight c k t : ℂ) * Complex.exp (I * (spPhase m t : ℂ)) *
        chiStirlingRem c t‖ ≤ C_S * spWeightIntConst k * spWeight c k T := by
    have hdom_int : IntervalIntegrable (fun t : ℝ ↦ C_S * (spWeight c k t / t)) volume T₀ T :=
      ((continuousOn_spWeight_div hT₀).intervalIntegrable_of_Icc hT).const_mul C_S
    calc ‖∫ t in T₀..T, (spWeight c k t : ℂ) * Complex.exp (I * (spPhase m t : ℂ)) *
            chiStirlingRem c t‖
        ≤ ∫ t in T₀..T, C_S * (spWeight c k t / t) := by
          refine intervalIntegral.norm_integral_le_of_norm_le hT
            (Eventually.of_forall fun t ht ↦ ?_) hdom_int
          have ht_Icc : t ∈ Set.Icc T₀ T := Set.Ioc_subset_Icc_self ht
          rw [norm_mul, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (spWeight_pos (hT₀.trans ht_Icc.1)).le,
            mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one]
          have hrem := hC_S c hc t (hT₀.trans ht_Icc.1)
          have hW_nn := (spWeight_pos (c := c) (k := k) (hT₀.trans ht_Icc.1)).le
          calc spWeight c k t * ‖chiStirlingRem c t‖
              ≤ spWeight c k t * (C_S / t) := mul_le_mul_of_nonneg_left hrem hW_nn
            _ = C_S * (spWeight c k t / t) := by ring
      _ = C_S * ∫ t in T₀..T, spWeight c k t / t := intervalIntegral.integral_const_mul _ _
      _ ≤ C_S * (spWeightIntConst k * spWeight c k T) :=
          mul_le_mul_of_nonneg_left (integral_spWeight_div_le hc.1 hT₀ hT) hC_S_pos.le
      _ = C_S * spWeightIntConst k * spWeight c k T := by ring
  calc ‖(1 / (2 * Real.pi : ℂ))‖ * ‖∫ t in T₀..T, (spWeight c k t : ℂ) *
          Complex.exp (I * (spPhase m t : ℂ)) * chiStirlingRem c t‖
      ≤ 1 * (C_S * spWeightIntConst k * spWeight c k T) :=
        mul_le_mul h2pi_norm hint_le (norm_nonneg _) zero_le_one
    _ = C_S * spWeightIntConst k * spWeight c k T := one_mul _

private lemma norm_fresnel_left_window_le {T₀ t₀ : ℝ} (ht₀_pos : 0 < t₀) (hT₀_pos : 0 < T₀)
    (ht₀_lo : T₀ ≤ t₀) :
    let a : ℝ := max T₀ ((3 / 4) * t₀)
    let v : ℝ → ℝ := fun t ↦ Real.log (t / t₀) * Real.sqrt (morseQ (Real.log (t / t₀)))
    ‖(t₀ : ℂ) * ((∫ u in (0 : ℝ)..(-v a), Complex.exp (I * ((t₀ / 2 : ℝ) : ℂ) * (u : ℂ) ^ 2)) -
        ((Real.sqrt (Real.pi / (t₀ / 2)) / 2 : ℝ) : ℂ) *
          Complex.exp (I * ((Real.pi / 4 : ℝ) : ℂ)))‖ ≤
      32 + (if t₀ < (4 / 3) * T₀ then 4 * Real.sqrt 2 * Real.sqrt t₀ else 0) := by
  intro a v
  have hT₀_a : T₀ ≤ a := le_max_left _ _
  have ha_t₀ : a ≤ t₀ := max_le ht₀_lo (by linarith)
  have hA_pos : 0 < t₀ / 2 := by linarith
  have hva_le0 : v a ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (Real.log_nonpos (div_nonneg (hT₀_pos.le.trans hT₀_a) ht₀_pos.le)
        ((div_le_one ht₀_pos).mpr ha_t₀)) (Real.sqrt_nonneg _)
  set J_L : ℂ := (∫ u in (0 : ℝ)..(-v a), Complex.exp (I * ((t₀ / 2 : ℝ) : ℂ) * (u : ℂ) ^ 2)) -
    ((Real.sqrt (Real.pi / (t₀ / 2)) / 2 : ℝ) : ℂ) * Complex.exp (I * ((Real.pi / 4 : ℝ) : ℂ))
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht₀_pos.le]
  by_cases hlt : t₀ < (4 / 3) * T₀
  · simp only [hlt, ↓reduceIte]
    have hb1 : ‖J_L‖ ≤ 2 / Real.sqrt (t₀ / 2) :=
      norm_fresnel_half_integral_sub_le hA_pos (neg_nonneg.mpr hva_le0)
    have hsq : t₀ * (2 / Real.sqrt (t₀ / 2)) = 2 * Real.sqrt 2 * Real.sqrt t₀ := by
      rw [Real.sqrt_div ht₀_pos.le]
      field_simp [(Real.sqrt_pos.mpr ht₀_pos).ne', (Real.sqrt_pos.mpr zero_lt_two).ne']
      rw [Real.sq_sqrt ht₀_pos.le]
    calc t₀ * ‖J_L‖ ≤ 2 * Real.sqrt 2 * Real.sqrt t₀ :=
          (mul_le_mul_of_nonneg_left hb1 ht₀_pos.le).trans_eq hsq
      _ ≤ 32 + 4 * Real.sqrt 2 * Real.sqrt t₀ := by
          nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg t₀]
  · simp only [hlt, ↓reduceIte, add_zero]
    have ha_eq : a = (3 / 4) * t₀ := max_eq_right (by linarith)
    have hneg_va_ge : (1 / 8 : ℝ) ≤ -v a := by
      have hlog34 : Real.log (a / t₀) = -Real.log (4 / 3 : ℝ) := by
        rw [ha_eq, mul_div_cancel_right₀ _ ht₀_pos.ne',
          show (3 / 4 : ℝ) = (4 / 3 : ℝ)⁻¹ by norm_num, Real.log_inv]
      have hlog43 : (1 / 4 : ℝ) ≤ Real.log (4 / 3 : ℝ) := by
        have h1 : Real.log (3 / 4 : ℝ) ≤ -(1 / 4 : ℝ) :=
          (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
        rw [show (3 / 4 : ℝ) = (4 / 3 : ℝ)⁻¹ by norm_num, Real.log_inv] at h1; linarith
      have hQ_ge : (1 / 4 : ℝ) ≤ morseQ (-Real.log (4 / 3 : ℝ)) := by
        have habs : |-Real.log (4 / 3 : ℝ)| ≤ 1 := by
          rw [abs_neg, abs_of_pos (by linarith)]
          exact (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
        have h1 := (morseQ_bounds habs).1
        have he4 : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
          rw [Real.exp_neg, one_div]
          exact inv_anti₀ (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
        linarith
      have hsQ : (1 / 2 : ℝ) ≤ Real.sqrt (morseQ (-Real.log (4 / 3 : ℝ))) := by
        calc (1 / 2 : ℝ) = Real.sqrt ((1 / 2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
          _ ≤ Real.sqrt (morseQ (-Real.log (4 / 3 : ℝ))) := Real.sqrt_le_sqrt (by linarith)
      dsimp only [v]; rw [hlog34, neg_mul, neg_neg]; nlinarith
    have hb1 : ‖J_L‖ ≤ 2 / (t₀ / 2 * (-v a)) :=
      norm_fresnel_half_integral_sub_le_div hA_pos (by linarith : 0 < -v a)
    calc t₀ * ‖J_L‖ ≤ t₀ * (2 / (t₀ / 2 * (-v a))) := mul_le_mul_of_nonneg_left hb1 ht₀_pos.le
      _ = 4 / (-v a) := by field_simp [ht₀_pos.ne', (by linarith : -v a ≠ 0)]; ring
      _ ≤ 4 / (1 / 8) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hneg_va_ge
      _ = 32 := by norm_num

private lemma norm_fresnel_right_window_le {t₀ T : ℝ} (ht₀_pos : 0 < t₀) (ht₀_hi : t₀ ≤ T) :
    let b : ℝ := min T ((4 / 3) * t₀)
    let v : ℝ → ℝ := fun t ↦ Real.log (t / t₀) * Real.sqrt (morseQ (Real.log (t / t₀)))
    ‖(t₀ : ℂ) * ((∫ u in (0 : ℝ)..(v b), Complex.exp (I * ((t₀ / 2 : ℝ) : ℂ) * (u : ℂ) ^ 2)) -
        ((Real.sqrt (Real.pi / (t₀ / 2)) / 2 : ℝ) : ℂ) *
          Complex.exp (I * ((Real.pi / 4 : ℝ) : ℂ)))‖ ≤
      16 + (if (3 / 4) * T < t₀ then
        (4 * Real.sqrt 2 + 4) *
          (if t₀ < T then min (Real.sqrt T) (T / (T - t₀)) else Real.sqrt T) else 0) := by
  intro b v
  have hT_pos : 0 < T := ht₀_pos.trans_le ht₀_hi
  have ht₀_b : t₀ ≤ b := le_min ht₀_hi (by linarith)
  have hA_pos : 0 < t₀ / 2 := by linarith
  have hvb_ge0 : 0 ≤ v b :=
    mul_nonneg (Real.log_nonneg ((one_le_div ht₀_pos).mpr ht₀_b)) (Real.sqrt_nonneg _)
  set J_R : ℂ := (∫ u in (0 : ℝ)..(v b), Complex.exp (I * ((t₀ / 2 : ℝ) : ℂ) * (u : ℂ) ^ 2)) -
    ((Real.sqrt (Real.pi / (t₀ / 2)) / 2 : ℝ) : ℂ) * Complex.exp (I * ((Real.pi / 4 : ℝ) : ℂ))
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht₀_pos.le]
  by_cases hgt : (3 / 4) * T < t₀
  · simp only [hgt, ↓reduceIte]
    have hb_eq : b = T := min_eq_left (by linarith)
    have hb_sq : t₀ * ‖J_R‖ ≤ (4 * Real.sqrt 2 + 4) * Real.sqrt T := by
      have hb1 : ‖J_R‖ ≤ 2 / Real.sqrt (t₀ / 2) :=
        norm_fresnel_half_integral_sub_le hA_pos hvb_ge0
      have hsq : t₀ * (2 / Real.sqrt (t₀ / 2)) = 2 * Real.sqrt 2 * Real.sqrt t₀ := by
        rw [Real.sqrt_div ht₀_pos.le]
        field_simp [(Real.sqrt_pos.mpr ht₀_pos).ne', (Real.sqrt_pos.mpr zero_lt_two).ne']
        rw [Real.sq_sqrt ht₀_pos.le]
      have hst : Real.sqrt t₀ ≤ Real.sqrt T := Real.sqrt_le_sqrt ht₀_hi
      calc t₀ * ‖J_R‖ ≤ 2 * Real.sqrt 2 * Real.sqrt t₀ :=
            (mul_le_mul_of_nonneg_left hb1 ht₀_pos.le).trans_eq hsq
        _ ≤ (4 * Real.sqrt 2 + 4) * Real.sqrt T := by
            nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg t₀, Real.sqrt_nonneg T]
    by_cases hlt : t₀ < T
    · simp only [hlt, ↓reduceIte]
      have hvb_ge : (T - t₀) / T ≤ v b := by
        have hlog_ge : (T - t₀) / T ≤ Real.log (T / t₀) := by
          have h1 := Real.log_le_sub_one_of_pos (div_pos ht₀_pos hT_pos)
          rw [Real.log_div ht₀_pos.ne' hT_pos.ne'] at h1
          rw [Real.log_div hT_pos.ne' ht₀_pos.ne']
          have h2 : 1 - t₀ / T = (T - t₀) / T := by field_simp [hT_pos.ne']
          linarith
        have hQ1 : 1 ≤ Real.sqrt (morseQ (Real.log (T / t₀))) := by
          rw [Real.one_le_sqrt]
          exact morseQ_ge_one_of_nonneg (Real.log_nonneg ((one_le_div ht₀_pos).mpr ht₀_hi))
        dsimp only [v]; rw [hb_eq]
        have hnn : 0 ≤ (T - t₀) / T := div_nonneg (by linarith) hT_pos.le
        nlinarith
      have hvb_pos : 0 < v b := lt_of_lt_of_le (div_pos (by linarith) hT_pos) hvb_ge
      have hb_div : t₀ * ‖J_R‖ ≤ (4 * Real.sqrt 2 + 4) * (T / (T - t₀)) := by
        have hb1 : ‖J_R‖ ≤ 2 / (t₀ / 2 * v b) :=
          norm_fresnel_half_integral_sub_le_div hA_pos hvb_pos
        have h4 : 4 / v b ≤ 4 * (T / (T - t₀)) := by
          calc 4 / v b ≤ 4 / ((T - t₀) / T) :=
                div_le_div_of_nonneg_left (by norm_num) (div_pos (by linarith) hT_pos) hvb_ge
            _ = 4 * (T / (T - t₀)) := by field_simp [hT_pos.ne', (by linarith : T - t₀ ≠ 0)]
        calc t₀ * ‖J_R‖ ≤ t₀ * (2 / (t₀ / 2 * v b)) := mul_le_mul_of_nonneg_left hb1 ht₀_pos.le
          _ = 4 / v b := by field_simp [ht₀_pos.ne', hvb_pos.ne']; ring
          _ ≤ 4 * (T / (T - t₀)) := h4
          _ ≤ (4 * Real.sqrt 2 + 4) * (T / (T - t₀)) := by
              nlinarith [Real.sqrt_nonneg 2, div_nonneg hT_pos.le (by linarith : 0 ≤ T - t₀)]
      have hmin : t₀ * ‖J_R‖ ≤ (4 * Real.sqrt 2 + 4) * min (Real.sqrt T) (T / (T - t₀)) := by
        rcases le_total (Real.sqrt T) (T / (T - t₀)) with hle | hle
        · rwa [min_eq_left hle]
        · rwa [min_eq_right hle]
      linarith
    · simp only [hlt, ↓reduceIte]; linarith
  · simp only [hgt, ↓reduceIte, add_zero]
    have hb_eq : b = (4 / 3) * t₀ := min_eq_right (by linarith)
    have hvb_ge : (1 / 4 : ℝ) ≤ v b := by
      have hlog43 : (1 / 4 : ℝ) ≤ Real.log (4 / 3 : ℝ) := by
        have h1 : Real.log (3 / 4 : ℝ) ≤ -(1 / 4 : ℝ) :=
          (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
        rw [show (3 / 4 : ℝ) = (4 / 3 : ℝ)⁻¹ by norm_num, Real.log_inv] at h1; linarith
      have hQ1 : 1 ≤ Real.sqrt (morseQ (Real.log (4 / 3 : ℝ))) := by
        rw [Real.one_le_sqrt]
        exact morseQ_ge_one_of_nonneg (by linarith)
      dsimp only [v]; rw [hb_eq, mul_div_cancel_right₀ _ ht₀_pos.ne']; nlinarith
    have hb1 : ‖J_R‖ ≤ 2 / (t₀ / 2 * v b) :=
      norm_fresnel_half_integral_sub_le_div hA_pos (by linarith : 0 < v b)
    calc t₀ * ‖J_R‖ ≤ t₀ * (2 / (t₀ / 2 * v b)) := mul_le_mul_of_nonneg_left hb1 ht₀_pos.le
      _ = 4 / v b := by field_simp [ht₀_pos.ne', (by linarith : v b ≠ 0)]; ring
      _ ≤ 4 / (1 / 4) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hvb_ge
      _ = 16 := by norm_num

private lemma norm_spMain_stationary_le {B : ℝ} (hB : 1 ≤ B) (k : ℤ) :
    ∃ C > 0, ∀ c ∈ Set.Icc (1 : ℝ) B, ∀ T₀ T : ℝ, 4 * Real.pi ≤ T₀ → 2 * T₀ ≤ T →
      ∀ m : ℕ, T₀ ≤ 2 * Real.pi * (m : ℝ) → 2 * Real.pi * (m : ℝ) ≤ T →
      ‖(1 / (2 * Real.pi : ℂ)) *
          (∫ t in T₀..T, (spWeight c k t : ℂ) * Complex.exp (I * (spPhase m t : ℂ))) -
        (((m : ℝ) ^ c * (Real.log (m : ℝ)) ^ k : ℝ) : ℂ)‖ ≤
        C * stationaryPhaseSingleErr c k T₀ T m := by
  obtain ⟨C_W, hC_W_pos, hC_W⟩ := norm_stationaryPhase_window_sub_le hB k
  set K_V : ℝ := 1 + (B + 2 * |(k : ℝ)|) * spWeightIntConst k
  have hK_V_pos : 0 < K_V := by have := spWeightIntConst_pos k; positivity
  set C_out : ℝ := (2 / (1 / 4 : ℝ)) * K_V
  set C_tot : ℝ := C_out + C_W + 48 + 4 * Real.sqrt 2 + C_out * (2 : ℝ) ^ k.natAbs
  refine ⟨C_tot, by positivity, fun c hc T₀ T hT₀ hT m ht₀_lo ht₀_hi ↦ ?_⟩
  set t₀ : ℝ := 2 * Real.pi * (m : ℝ)
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hm_ge2 : 2 ≤ m := by
    have h2 : (2 : ℝ) ≤ m := by nlinarith [Real.pi_pos]
    exact_mod_cast h2
  have hm_ge1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_ge1
  have ht₀_pos : 0 < t₀ := by dsimp only [t₀]; positivity
  have hT₀_pos : 0 < T₀ := by linarith [Real.pi_pos]
  have hT_pos : 0 < T := by linarith
  have hwt₀_eq : spWeight c k t₀ = (m : ℝ) ^ (c - 1 / 2) * (Real.log (m : ℝ)) ^ k := by
    rw [spWeight_def]; dsimp only [t₀]; rw [mul_div_cancel_left₀ _ h2pi_pos.ne']
  have hwt₀_pos : 0 < spWeight c k t₀ := spWeight_pos (hT₀.trans ht₀_lo)
  have hwT_pos : 0 < spWeight c k T := spWeight_pos (by linarith)
  set a : ℝ := max T₀ ((3 / 4) * t₀)
  set b : ℝ := min T ((4 / 3) * t₀)
  have hT₀_a : T₀ ≤ a := le_max_left _ _
  have ha_lo : (3 / 4) * t₀ ≤ a := le_max_right _ _
  have ha_t₀ : a ≤ t₀ := max_le ht₀_lo (by linarith)
  have ht₀_b : t₀ ≤ b := le_min ht₀_hi (by linarith)
  have hb_T : b ≤ T := min_le_left _ _
  have hb_hi : b ≤ (4 / 3) * t₀ := min_le_right _ _
  have hcont_all : ContinuousOn (fun t : ℝ ↦
      (spWeight c k t : ℂ) * Complex.exp (I * (spPhase m t : ℂ))) (Set.Icc T₀ T) :=
    continuousOn_spWeight_mul_exp_spPhase hT₀ hm_ge1
  have hsplit_int :
      ∫ t in T₀..T, (spWeight c k t : ℂ) * Complex.exp (I * (spPhase m t : ℂ)) =
        (∫ t in T₀..a, (spWeight c k t : ℂ) * Complex.exp (I * (spPhase m t : ℂ))) +
        (∫ t in a..b, (spWeight c k t : ℂ) * Complex.exp (I * (spPhase m t : ℂ))) +
        (∫ t in b..T, (spWeight c k t : ℂ) * Complex.exp (I * (spPhase m t : ℂ))) := by
    have hi1 : IntervalIntegrable (fun t : ℝ ↦
        (spWeight c k t : ℂ) * Complex.exp (I * (spPhase m t : ℂ))) volume T₀ a :=
      (hcont_all.mono
        (Set.Icc_subset_Icc_right (ha_t₀.trans ht₀_hi))).intervalIntegrable_of_Icc hT₀_a
    have hi2 : IntervalIntegrable (fun t : ℝ ↦
        (spWeight c k t : ℂ) * Complex.exp (I * (spPhase m t : ℂ))) volume a b :=
      (hcont_all.mono (Set.Icc_subset_Icc hT₀_a hb_T)).intervalIntegrable_of_Icc (ha_t₀.trans ht₀_b)
    have hi3 : IntervalIntegrable (fun t : ℝ ↦
        (spWeight c k t : ℂ) * Complex.exp (I * (spPhase m t : ℂ))) volume b T :=
      (hcont_all.mono
        (Set.Icc_subset_Icc_left (hT₀_a.trans (ha_t₀.trans ht₀_b)))).intervalIntegrable_of_Icc hb_T
    rw [intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
      intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3]
  have hleft_bd : ‖∫ t in T₀..a, (spWeight c k t : ℂ) * Complex.exp (I * (spPhase m t : ℂ))‖ ≤
      C_out * (2 : ℝ) ^ k.natAbs * spWeight c k t₀ := by
    by_cases hTa : T₀ = a
    · rw [hTa, intervalIntegral.integral_same, norm_zero]; positivity
    · have ha_eq : a = (3 / 4) * t₀ := by
        dsimp only [a] at hTa ⊢
        rcases max_choice T₀ ((3 / 4) * t₀) with h | h
        · exact (hTa h.symm).elim
        · exact h
      have hge : ∀ t ∈ Set.Icc T₀ a, Real.log (t / (2 * Real.pi * (m : ℝ))) ≤ -(1 / 4 : ℝ) := by
        intro t ht
        have hle : t / t₀ ≤ 3 / 4 := (div_le_iff₀ ht₀_pos).mpr (ht.2.trans ha_eq.le)
        exact (Real.log_le_sub_one_of_pos (div_pos (hT₀_pos.trans_le ht.1) ht₀_pos)).trans
          (by linarith)
      have hvdc := norm_spIntegral_vdc_first (k := k) hc.1 hc.2 hm_ge1 hT₀ hT₀_a (by norm_num)
        (Or.inr hge)
      have hwa_le : spWeight c k a ≤ (2 : ℝ) ^ k.natAbs * spWeight c k t₀ := by
        have ha_pos : 0 < a := hT₀_pos.trans_le hT₀_a
        have hr1 : (a / (2 * Real.pi)) ^ (c - 1 / 2) ≤ (t₀ / (2 * Real.pi)) ^ (c - 1 / 2) :=
          Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right ha_t₀ h2pi_pos.le)
            (by linarith [hc.1])
        have hloga_le : Real.log (a / (2 * Real.pi)) ≤ Real.log (t₀ / (2 * Real.pi)) :=
          Real.log_le_log (by positivity) (div_le_div_of_nonneg_right ha_t₀ h2pi_pos.le)
        have hloga_ge : Real.log (t₀ / (2 * Real.pi)) / 2 ≤ Real.log (a / (2 * Real.pi)) := by
          have hlog34 : -(1 / 3 : ℝ) ≤ Real.log (3 / 4 : ℝ) := by
            have h1 : Real.log (4 / 3 : ℝ) ≤ 1 / 3 :=
              (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
            rw [show (3 / 4 : ℝ) = (4 / 3 : ℝ)⁻¹ by norm_num, Real.log_inv]; linarith
          have hmul : a / (2 * Real.pi) = (3 / 4 : ℝ) * (t₀ / (2 * Real.pi)) := by
            rw [ha_eq]; ring
          rw [hmul, Real.log_mul (by norm_num) (div_pos ht₀_pos h2pi_pos).ne']
          have hlogm : (2 / 3 : ℝ) < Real.log (t₀ / (2 * Real.pi)) := by
            rw [show t₀ / (2 * Real.pi) = (m : ℝ) by dsimp only [t₀]; field_simp [h2pi_pos.ne']]
            exact log_two_gt_two_thirds.trans_le
              (Real.log_le_log zero_lt_two (Nat.ofNat_le_cast.mpr hm_ge2))
          linarith
        have hlogt₀_pos : 0 < Real.log (t₀ / (2 * Real.pi)) :=
          lt_of_lt_of_le (by linarith [log_two_gt_half])
            (log_div_two_pi_ge_log_two (hT₀.trans ht₀_lo))
        have hloga_pos : 0 < Real.log (a / (2 * Real.pi)) :=
          lt_of_lt_of_le (by linarith [log_two_gt_half])
            (log_div_two_pi_ge_log_two (hT₀.trans hT₀_a))
        have hzpow : (Real.log (a / (2 * Real.pi))) ^ k ≤
            (2 : ℝ) ^ k.natAbs * (Real.log (t₀ / (2 * Real.pi))) ^ k := by
          cases k with
          | ofNat n =>
            have h1 := pow_le_pow_left₀ hloga_pos.le hloga_le n
            have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
            rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast, Int.natAbs_natCast]
            nlinarith [pow_nonneg hlogt₀_pos.le n]
          | negSucc n =>
            rw [zpow_negSucc, zpow_negSucc, Int.natAbs_negSucc, Nat.succ_eq_add_one]
            have hpow := pow_le_pow_left₀ (by positivity) hloga_ge (n + 1)
            rw [div_pow] at hpow
            have hinv := inv_anti₀ (div_pos (pow_pos hlogt₀_pos (n + 1)) (by positivity)) hpow
            rw [inv_div] at hinv
            exact hinv.trans_eq (by ring)
        rw [spWeight_def, spWeight_def]
        calc (a / (2 * Real.pi)) ^ (c - 1 / 2) * (Real.log (a / (2 * Real.pi))) ^ k
            ≤ (t₀ / (2 * Real.pi)) ^ (c - 1 / 2) *
                ((2 : ℝ) ^ k.natAbs * (Real.log (t₀ / (2 * Real.pi))) ^ k) :=
              mul_le_mul hr1 hzpow (zpow_nonneg hloga_pos.le k) (by positivity)
          _ = (2 : ℝ) ^ k.natAbs * ((t₀ / (2 * Real.pi)) ^ (c - 1 / 2) *
                (Real.log (t₀ / (2 * Real.pi))) ^ k) := by ring
      calc ‖∫ t in T₀..a, (spWeight c k t : ℂ) * Complex.exp (I * (spPhase m t : ℂ))‖
          ≤ C_out * spWeight c k a := hvdc
        _ ≤ C_out * ((2 : ℝ) ^ k.natAbs * spWeight c k t₀) :=
            mul_le_mul_of_nonneg_left hwa_le (by positivity)
        _ = C_out * (2 : ℝ) ^ k.natAbs * spWeight c k t₀ := by ring
  have hright_bd : ‖∫ t in b..T, (spWeight c k t : ℂ) * Complex.exp (I * (spPhase m t : ℂ))‖ ≤
      C_out * spWeight c k T := by
    by_cases hbT : b = T
    · rw [hbT, intervalIntegral.integral_same, norm_zero]; positivity
    · have hb_eq : b = (4 / 3) * t₀ := by
        dsimp only [b] at hbT ⊢
        rcases min_choice T ((4 / 3) * t₀) with h | h
        · exact (hbT h).elim
        · exact h
      have hge : ∀ t ∈ Set.Icc b T, (1 / 4 : ℝ) ≤ Real.log (t / (2 * Real.pi * (m : ℝ))) := by
        intro t ht
        have ht_pos : 0 < t := hT₀_pos.trans_le (hT₀_a.trans (ha_t₀.trans (ht₀_b.trans ht.1)))
        have h1 : t₀ / t ≤ 3 / 4 := (div_le_iff₀ ht_pos).mpr (by linarith [hb_eq ▸ ht.1])
        have h2 : Real.log (t₀ / t) ≤ -(1 / 4 : ℝ) :=
          (Real.log_le_sub_one_of_pos (div_pos ht₀_pos ht_pos)).trans (by linarith)
        rw [Real.log_div ht₀_pos.ne' ht_pos.ne'] at h2
        rw [Real.log_div ht_pos.ne' ht₀_pos.ne']
        linarith
      exact norm_spIntegral_vdc_first hc.1 hc.2 hm_ge1
        (hT₀.trans (hT₀_a.trans (ha_t₀.trans ht₀_b))) hb_T (by norm_num) (Or.inl hge)
  let v : ℝ → ℝ := fun t ↦ Real.log (t / t₀) * Real.sqrt (morseQ (Real.log (t / t₀)))
  have hwin := hC_W c hc m hm_ge2 a b ha_lo ha_t₀ ht₀_b hb_hi
  have hmain_eq : (1 / (2 * Real.pi : ℂ)) *
      ((spWeight c k t₀ : ℂ) * Complex.exp (-(I * ((Real.pi / 4 : ℝ) : ℂ))) * (t₀ : ℂ) *
        (((Real.sqrt (Real.pi / (t₀ / 2)) : ℝ) : ℂ) * Complex.exp (I * ((Real.pi / 4 : ℝ) : ℂ)))) =
      (((m : ℝ) ^ c * (Real.log (m : ℝ)) ^ k : ℝ) : ℂ) := by
    have hexp_cancel : Complex.exp (-(I * ((Real.pi / 4 : ℝ) : ℂ))) *
        Complex.exp (I * ((Real.pi / 4 : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    have hsqrt_t₀ :
        t₀ * Real.sqrt (Real.pi / (t₀ / 2)) / (2 * Real.pi) = (m : ℝ) ^ (1 / 2 : ℝ) := by
      have hdiv : Real.pi / (t₀ / 2) = (m : ℝ)⁻¹ := by
        dsimp only [t₀]; field_simp [Real.pi_ne_zero, hm_pos.ne']
      rw [hdiv, Real.sqrt_inv, Real.sqrt_eq_rpow]
      have ht₀_div : t₀ / (2 * Real.pi) = (m : ℝ) := by dsimp only [t₀]; field_simp [h2pi_pos.ne']
      rw [mul_div_right_comm, ht₀_div, ← Real.rpow_neg hm_pos.le,
        show (m : ℝ) * (m : ℝ) ^ (-(1 / 2 : ℝ)) = (m : ℝ) ^ (1 : ℝ) * (m : ℝ) ^ (-(1 / 2 : ℝ)) by
          rw [Real.rpow_one], ← Real.rpow_add hm_pos]
      congr 1; norm_num
    have hmc : (m : ℝ) ^ (c - 1 / 2) * (m : ℝ) ^ (1 / 2 : ℝ) = (m : ℝ) ^ c := by
      rw [← Real.rpow_add hm_pos]; congr 1; ring
    calc (1 / (2 * Real.pi : ℂ)) * ((spWeight c k t₀ : ℂ) *
            Complex.exp (-(I * ((Real.pi / 4 : ℝ) : ℂ))) * (t₀ : ℂ) *
            (((Real.sqrt (Real.pi / (t₀ / 2)) : ℝ) : ℂ) *
              Complex.exp (I * ((Real.pi / 4 : ℝ) : ℂ))))
        = (spWeight c k t₀ : ℂ) *
            (((t₀ * Real.sqrt (Real.pi / (t₀ / 2)) / (2 * Real.pi) : ℝ) : ℂ)) *
            (Complex.exp (-(I * ((Real.pi / 4 : ℝ) : ℂ))) *
              Complex.exp (I * ((Real.pi / 4 : ℝ) : ℂ))) := by push_cast; ring
      _ = (((m : ℝ) ^ (c - 1 / 2) * (Real.log (m : ℝ)) ^ k : ℝ) : ℂ) *
            (((m : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * 1 := by
          rw [hwt₀_eq, hsqrt_t₀, hexp_cancel]
      _ = (((m : ℝ) ^ c * (Real.log (m : ℝ)) ^ k : ℝ) : ℂ) := by
          rw [mul_one, ← Complex.ofReal_mul]; congr 1
          linear_combination (Real.log (m : ℝ)) ^ k * hmc
  have hva_le0 : v a ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (Real.log_nonpos (div_nonneg (hT₀_pos.le.trans hT₀_a) ht₀_pos.le)
        ((div_le_one ht₀_pos).mpr ha_t₀)) (Real.sqrt_nonneg _)
  have hvb_ge0 : 0 ≤ v b :=
    mul_nonneg (Real.log_nonneg ((one_le_div ht₀_pos).mpr ht₀_b)) (Real.sqrt_nonneg _)
  have hfres_split : ∫ u in (v a)..(v b), Complex.exp (I * ((t₀ / 2 : ℝ) : ℂ) * (u : ℂ) ^ 2) =
      (∫ u in (0 : ℝ)..(-v a), Complex.exp (I * ((t₀ / 2 : ℝ) : ℂ) * (u : ℂ) ^ 2)) +
      (∫ u in (0 : ℝ)..(v b), Complex.exp (I * ((t₀ / 2 : ℝ) : ℂ) * (u : ℂ) ^ 2)) := by
    have hc_f : Continuous (fun u : ℝ ↦ Complex.exp (I * ((t₀ / 2 : ℝ) : ℂ) * (u : ℂ) ^ 2)) := by
      fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc_f.intervalIntegrable (v a) 0)
      (hc_f.intervalIntegrable 0 (v b))]
    congr 1
    have hneg := intervalIntegral.integral_comp_neg
      (f := fun u : ℝ ↦ Complex.exp (I * ((t₀ / 2 : ℝ) : ℂ) * (u : ℂ) ^ 2)) (a := (0 : ℝ))
      (b := -v a)
    simp only [neg_zero, neg_neg, Complex.ofReal_neg, neg_sq] at hneg
    exact hneg.symm
  have hA_pos : 0 < t₀ / 2 := by linarith
  have hleft_fres := norm_fresnel_left_window_le ht₀_pos hT₀_pos ht₀_lo
  have hright_fres := norm_fresnel_right_window_le ht₀_pos ht₀_hi
  -- Combine all pieces inside `1 / (2 * π)`
  have h2pi_norm : ‖(1 / (2 * Real.pi : ℂ))‖ ≤ 1 := by
    rw [one_div, norm_inv, show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg h2pi_pos.le]
    exact inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])
  have hfres_tot :
      ‖(spWeight c k t₀ : ℂ) * Complex.exp (-(I * ((Real.pi / 4 : ℝ) : ℂ))) * (t₀ : ℂ) *
          (∫ u in (v a)..(v b), Complex.exp (I * ((t₀ / 2 : ℝ) : ℂ) * (u : ℂ) ^ 2)) -
        (spWeight c k t₀ : ℂ) * Complex.exp (-(I * ((Real.pi / 4 : ℝ) : ℂ))) * (t₀ : ℂ) *
          (((Real.sqrt (Real.pi / (t₀ / 2)) : ℝ) : ℂ) *
            Complex.exp (I * ((Real.pi / 4 : ℝ) : ℂ)))‖ ≤
        spWeight c k t₀ * (48 +
          (if (3 / 4) * T < t₀ then
            (4 * Real.sqrt 2 + 4) *
              (if t₀ < T then min (Real.sqrt T) (T / (T - t₀)) else Real.sqrt T) else 0) +
          (if t₀ < (4 / 3) * T₀ then 4 * Real.sqrt 2 * Real.sqrt t₀ else 0)) := by
    set E₁ : ℂ := (t₀ : ℂ) * ((∫ u in (0 : ℝ)..(-v a),
        Complex.exp (I * ((t₀ / 2 : ℝ) : ℂ) * (u : ℂ) ^ 2)) -
      ((Real.sqrt (Real.pi / (t₀ / 2)) / 2 : ℝ) : ℂ) * Complex.exp (I * ((Real.pi / 4 : ℝ) : ℂ)))
    set E₂ : ℂ := (t₀ : ℂ) * ((∫ u in (0 : ℝ)..(v b),
        Complex.exp (I * ((t₀ / 2 : ℝ) : ℂ) * (u : ℂ) ^ 2)) -
      ((Real.sqrt (Real.pi / (t₀ / 2)) / 2 : ℝ) : ℂ) * Complex.exp (I * ((Real.pi / 4 : ℝ) : ℂ)))
    have hfac :
        (spWeight c k t₀ : ℂ) * Complex.exp (-(I * ((Real.pi / 4 : ℝ) : ℂ))) * (t₀ : ℂ) *
            (∫ u in (v a)..(v b), Complex.exp (I * ((t₀ / 2 : ℝ) : ℂ) * (u : ℂ) ^ 2)) -
          (spWeight c k t₀ : ℂ) * Complex.exp (-(I * ((Real.pi / 4 : ℝ) : ℂ))) * (t₀ : ℂ) *
            (((Real.sqrt (Real.pi / (t₀ / 2)) : ℝ) : ℂ) *
              Complex.exp (I * ((Real.pi / 4 : ℝ) : ℂ))) =
        (spWeight c k t₀ : ℂ) * Complex.exp (-(I * ((Real.pi / 4 : ℝ) : ℂ))) * (E₁ + E₂) := by
      rw [hfres_split]; dsimp only [E₁, E₂]; push_cast; ring
    rw [hfac, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hwt₀_pos.le,
      show -(I * ((Real.pi / 4 : ℝ) : ℂ)) = ((-(Real.pi / 4) : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    have hL' : ‖E₁‖ ≤ 32 + (if t₀ < (4 / 3) * T₀ then 4 * Real.sqrt 2 * Real.sqrt t₀ else 0) :=
      hleft_fres
    have hR' : ‖E₂‖ ≤ 16 + (if (3 / 4) * T < t₀ then
        (4 * Real.sqrt 2 + 4) *
          (if t₀ < T then min (Real.sqrt T) (T / (T - t₀)) else Real.sqrt T) else 0) :=
      hright_fres
    refine mul_le_mul_of_nonneg_left ((norm_add_le E₁ E₂).trans ?_) hwt₀_pos.le
    linarith [hL', hR']
  have herr_eq : stationaryPhaseSingleErr c k T₀ T m =
      spWeight c k T + spWeight c k t₀ +
        (if (3 / 4) * T < t₀ then
          spWeight c k t₀ * (if t₀ < T then min (Real.sqrt T) (T / (T - t₀)) else Real.sqrt T)
        else 0) +
        (if t₀ < (4 / 3) * T₀ then spWeight c k t₀ * Real.sqrt t₀ else 0) := by
    rw [stationaryPhaseSingleErr_def]
    have hnot1 : ¬(t₀ ≤ T₀ / 2 ∨ 2 * T ≤ t₀) := by push Not; exact ⟨by linarith, by linarith⟩
    have hnot2 : ¬(t₀ < T₀) := not_lt.mpr ht₀_lo
    rw [← hwt₀_eq]
    simp only [t₀] at hnot1 hnot2 ht₀_hi ⊢
    simp only [hnot1, hnot2, ht₀_hi, ↓reduceIte]
  have hdecomp :
      (1 / (2 * Real.pi : ℂ)) *
          (∫ t in T₀..T, (spWeight c k t : ℂ) * Complex.exp (I * (spPhase m t : ℂ))) -
        (((m : ℝ) ^ c * (Real.log (m : ℝ)) ^ k : ℝ) : ℂ) =
      (1 / (2 * Real.pi : ℂ)) * (
        (∫ t in T₀..a, (spWeight c k t : ℂ) * Complex.exp (I * (spPhase m t : ℂ))) +
        ((∫ t in a..b, (spWeight c k t : ℂ) * Complex.exp (I * (spPhase m t : ℂ))) -
          (spWeight c k t₀ : ℂ) * Complex.exp (-(I * ((Real.pi / 4 : ℝ) : ℂ))) * (t₀ : ℂ) *
            (∫ u in (v a)..(v b), Complex.exp (I * ((t₀ / 2 : ℝ) : ℂ) * (u : ℂ) ^ 2))) +
        ((spWeight c k t₀ : ℂ) * Complex.exp (-(I * ((Real.pi / 4 : ℝ) : ℂ))) * (t₀ : ℂ) *
            (∫ u in (v a)..(v b), Complex.exp (I * ((t₀ / 2 : ℝ) : ℂ) * (u : ℂ) ^ 2)) -
          (spWeight c k t₀ : ℂ) * Complex.exp (-(I * ((Real.pi / 4 : ℝ) : ℂ))) * (t₀ : ℂ) *
            (((Real.sqrt (Real.pi / (t₀ / 2)) : ℝ) : ℂ) *
              Complex.exp (I * ((Real.pi / 4 : ℝ) : ℂ)))) +
        (∫ t in b..T, (spWeight c k t : ℂ) * Complex.exp (I * (spPhase m t : ℂ)))) := by
    rw [← hmain_eq, hsplit_int]; ring
  rw [hdecomp, norm_mul, herr_eq]
  have hsum_le :
      ‖(∫ t in T₀..a, (spWeight c k t : ℂ) * Complex.exp (I * (spPhase m t : ℂ))) +
        ((∫ t in a..b, (spWeight c k t : ℂ) * Complex.exp (I * (spPhase m t : ℂ))) -
          (spWeight c k t₀ : ℂ) * Complex.exp (-(I * ((Real.pi / 4 : ℝ) : ℂ))) * (t₀ : ℂ) *
            (∫ u in (v a)..(v b), Complex.exp (I * ((t₀ / 2 : ℝ) : ℂ) * (u : ℂ) ^ 2))) +
        ((spWeight c k t₀ : ℂ) * Complex.exp (-(I * ((Real.pi / 4 : ℝ) : ℂ))) * (t₀ : ℂ) *
            (∫ u in (v a)..(v b), Complex.exp (I * ((t₀ / 2 : ℝ) : ℂ) * (u : ℂ) ^ 2)) -
          (spWeight c k t₀ : ℂ) * Complex.exp (-(I * ((Real.pi / 4 : ℝ) : ℂ))) * (t₀ : ℂ) *
            (((Real.sqrt (Real.pi / (t₀ / 2)) : ℝ) : ℂ) *
              Complex.exp (I * ((Real.pi / 4 : ℝ) : ℂ)))) +
        (∫ t in b..T, (spWeight c k t : ℂ) * Complex.exp (I * (spPhase m t : ℂ)))‖ ≤
      C_tot * (spWeight c k T + spWeight c k t₀ +
        (if (3 / 4) * T < t₀ then
          spWeight c k t₀ * (if t₀ < T then min (Real.sqrt T) (T / (T - t₀)) else Real.sqrt T)
        else 0) +
        (if t₀ < (4 / 3) * T₀ then spWeight c k t₀ * Real.sqrt t₀ else 0)) := by
    have htri :
        ‖(∫ t in T₀..a, (spWeight c k t : ℂ) * Complex.exp (I * (spPhase m t : ℂ))) +
          ((∫ t in a..b, (spWeight c k t : ℂ) * Complex.exp (I * (spPhase m t : ℂ))) -
            (spWeight c k t₀ : ℂ) * Complex.exp (-(I * ((Real.pi / 4 : ℝ) : ℂ))) * (t₀ : ℂ) *
              (∫ u in (v a)..(v b), Complex.exp (I * ((t₀ / 2 : ℝ) : ℂ) * (u : ℂ) ^ 2))) +
          ((spWeight c k t₀ : ℂ) * Complex.exp (-(I * ((Real.pi / 4 : ℝ) : ℂ))) * (t₀ : ℂ) *
              (∫ u in (v a)..(v b), Complex.exp (I * ((t₀ / 2 : ℝ) : ℂ) * (u : ℂ) ^ 2)) -
            (spWeight c k t₀ : ℂ) * Complex.exp (-(I * ((Real.pi / 4 : ℝ) : ℂ))) * (t₀ : ℂ) *
              (((Real.sqrt (Real.pi / (t₀ / 2)) : ℝ) : ℂ) *
                Complex.exp (I * ((Real.pi / 4 : ℝ) : ℂ)))) +
          (∫ t in b..T, (spWeight c k t : ℂ) * Complex.exp (I * (spPhase m t : ℂ)))‖ ≤
        ‖∫ t in T₀..a, (spWeight c k t : ℂ) * Complex.exp (I * (spPhase m t : ℂ))‖ +
        ‖(∫ t in a..b, (spWeight c k t : ℂ) * Complex.exp (I * (spPhase m t : ℂ))) -
          (spWeight c k t₀ : ℂ) * Complex.exp (-(I * ((Real.pi / 4 : ℝ) : ℂ))) * (t₀ : ℂ) *
            (∫ u in (v a)..(v b), Complex.exp (I * ((t₀ / 2 : ℝ) : ℂ) * (u : ℂ) ^ 2))‖ +
        ‖(spWeight c k t₀ : ℂ) * Complex.exp (-(I * ((Real.pi / 4 : ℝ) : ℂ))) * (t₀ : ℂ) *
            (∫ u in (v a)..(v b), Complex.exp (I * ((t₀ / 2 : ℝ) : ℂ) * (u : ℂ) ^ 2)) -
          (spWeight c k t₀ : ℂ) * Complex.exp (-(I * ((Real.pi / 4 : ℝ) : ℂ))) * (t₀ : ℂ) *
            (((Real.sqrt (Real.pi / (t₀ / 2)) : ℝ) : ℂ) *
              Complex.exp (I * ((Real.pi / 4 : ℝ) : ℂ)))‖ +
        ‖∫ t in b..T, (spWeight c k t : ℂ) * Complex.exp (I * (spPhase m t : ℂ))‖ := by
      refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    refine htri.trans ?_
    set P₁ : ℝ := if (3 / 4) * T < t₀ then
        spWeight c k t₀ * (if t₀ < T then min (Real.sqrt T) (T / (T - t₀)) else Real.sqrt T)
      else 0
    set P₂ : ℝ := if t₀ < (4 / 3) * T₀ then spWeight c k t₀ * Real.sqrt t₀ else 0
    have hP₁_nn : 0 ≤ P₁ := by
      dsimp only [P₁]
      split_ifs with h1 h2
      · exact mul_nonneg hwt₀_pos.le
          (le_min (Real.sqrt_nonneg _) (div_nonneg hT_pos.le (by linarith)))
      · exact mul_nonneg hwt₀_pos.le (Real.sqrt_nonneg _)
      · exact le_rfl
    have hP₂_nn : 0 ≤ P₂ := by dsimp only [P₂]; split_ifs <;> positivity
    have hP₁_mul : spWeight c k t₀ * (if (3 / 4) * T < t₀ then
        (4 * Real.sqrt 2 + 4) *
          (if t₀ < T then min (Real.sqrt T) (T / (T - t₀)) else Real.sqrt T) else 0) =
        (4 * Real.sqrt 2 + 4) * P₁ := by
      dsimp only [P₁]; split_ifs <;> ring
    have hP₂_mul : spWeight c k t₀ * (if t₀ < (4 / 3) * T₀ then
        4 * Real.sqrt 2 * Real.sqrt t₀ else 0) = 4 * Real.sqrt 2 * P₂ := by
      dsimp only [P₂]; split_ifs <;> ring
    have hfr' : spWeight c k t₀ * (48 +
          (if (3 / 4) * T < t₀ then (4 * Real.sqrt 2 + 4) *
            (if t₀ < T then min (Real.sqrt T) (T / (T - t₀)) else Real.sqrt T) else 0) +
          (if t₀ < (4 / 3) * T₀ then 4 * Real.sqrt 2 * Real.sqrt t₀ else 0)) =
        48 * spWeight c k t₀ + (4 * Real.sqrt 2 + 4) * P₁ + 4 * Real.sqrt 2 * P₂ := by
      rw [mul_add, mul_add, hP₁_mul, hP₂_mul]; ring
    have h1 := add_le_add
      (add_le_add (add_le_add hleft_bd hwin) (hfres_tot.trans_eq hfr')) hright_bd
    have hKV1 : 1 ≤ K_V := by
      have : 0 ≤ (B + 2 * |(k : ℝ)|) * spWeightIntConst k :=
        mul_nonneg (by linarith [abs_nonneg (k : ℝ)]) (spWeightIntConst_pos k).le
      dsimp only [K_V]; linarith
    have hCout8 : 8 ≤ C_out := by dsimp only [C_out]; linarith
    have h4s_le : 4 * Real.sqrt 2 + 4 ≤ C_tot := by
      have hp : 0 ≤ C_out * (2 : ℝ) ^ k.natAbs :=
        mul_nonneg (by positivity) (pow_nonneg zero_le_two _)
      dsimp only [C_tot]; linarith
    have h4_le : 4 * Real.sqrt 2 ≤ C_tot :=
      (le_add_of_nonneg_right zero_le_four).trans h4s_le
    have hm1 : (C_out * (2 : ℝ) ^ k.natAbs + C_W + 48) * spWeight c k t₀ ≤
        C_tot * spWeight c k t₀ := by
      have hle : C_out * (2 : ℝ) ^ k.natAbs + C_W + 48 ≤ C_tot := by
        dsimp only [C_tot]; linarith [Real.sqrt_nonneg 2]
      exact mul_le_mul_of_nonneg_right hle hwt₀_pos.le
    have hm2 : C_out * spWeight c k T ≤ C_tot * spWeight c k T := by
      have hle : C_out ≤ C_tot := by
        have hp : 0 ≤ C_out * (2 : ℝ) ^ k.natAbs :=
          mul_nonneg (by positivity) (pow_nonneg zero_le_two _)
        dsimp only [C_tot]; linarith [Real.sqrt_nonneg 2]
      exact mul_le_mul_of_nonneg_right hle hwT_pos.le
    have hm3 : (4 * Real.sqrt 2 + 4) * P₁ ≤ C_tot * P₁ :=
      mul_le_mul_of_nonneg_right h4s_le hP₁_nn
    have hm4 : 4 * Real.sqrt 2 * P₂ ≤ C_tot * P₂ :=
      mul_le_mul_of_nonneg_right h4_le hP₂_nn
    have h1' :
        ‖∫ t in T₀..a, (spWeight c k t : ℂ) * Complex.exp (I * (spPhase m t : ℂ))‖ +
        ‖(∫ t in a..b, (spWeight c k t : ℂ) * Complex.exp (I * (spPhase m t : ℂ))) -
          (spWeight c k t₀ : ℂ) * Complex.exp (-(I * ((Real.pi / 4 : ℝ) : ℂ))) * (t₀ : ℂ) *
            (∫ u in (v a)..(v b), Complex.exp (I * ((t₀ / 2 : ℝ) : ℂ) * (u : ℂ) ^ 2))‖ +
        ‖(spWeight c k t₀ : ℂ) * Complex.exp (-(I * ((Real.pi / 4 : ℝ) : ℂ))) * (t₀ : ℂ) *
            (∫ u in (v a)..(v b), Complex.exp (I * ((t₀ / 2 : ℝ) : ℂ) * (u : ℂ) ^ 2)) -
          (spWeight c k t₀ : ℂ) * Complex.exp (-(I * ((Real.pi / 4 : ℝ) : ℂ))) * (t₀ : ℂ) *
            (((Real.sqrt (Real.pi / (t₀ / 2)) : ℝ) : ℂ) *
              Complex.exp (I * ((Real.pi / 4 : ℝ) : ℂ)))‖ +
        ‖∫ t in b..T, (spWeight c k t : ℂ) * Complex.exp (I * (spPhase m t : ℂ))‖ ≤
        C_out * spWeight c k T + (C_out * (2 : ℝ) ^ k.natAbs + C_W + 48) * spWeight c k t₀ +
          (4 * Real.sqrt 2 + 4) * P₁ + 4 * Real.sqrt 2 * P₂ := by
      have ht₀_eq' : spWeight c k (2 * Real.pi * (m : ℝ)) = spWeight c k t₀ := rfl
      linarith
    have hsum_rhs : C_out * spWeight c k T +
          (C_out * (2 : ℝ) ^ k.natAbs + C_W + 48) * spWeight c k t₀ +
          (4 * Real.sqrt 2 + 4) * P₁ + 4 * Real.sqrt 2 * P₂ ≤
        C_tot * (spWeight c k T + spWeight c k t₀ + P₁ + P₂) := by
      linarith
    exact h1'.trans hsum_rhs
  calc ‖(1 / (2 * Real.pi : ℂ))‖ * _
      ≤ 1 * _ := mul_le_mul h2pi_norm hsum_le (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

/-- **Uniform single-term stationary phase theorem**: for every `B ≥ 1` and `k : ℤ`, there exists
`C > 0` such that for all `c ∈ [1, B]`, `T₀ ≥ 4 * π`, `T ≥ 2 * T₀`, and `m ≥ 1`,
`‖stationaryPhaseTerm c k T₀ T m - stationaryPhaseMainTerm c k T₀ T m‖ ≤
  C * stationaryPhaseSingleErr c k T₀ T m`. -/
theorem exists_norm_single_term_stationaryPhase_le {B : ℝ} (hB : 1 ≤ B) (k : ℤ) :
    ∃ C > 0, ∀ c ∈ Set.Icc (1 : ℝ) B, ∀ T₀ T : ℝ, 4 * Real.pi ≤ T₀ → 2 * T₀ ≤ T →
      ∀ m : ℕ, 1 ≤ m →
      ‖stationaryPhaseTerm c k T₀ T m - stationaryPhaseMainTerm c k T₀ T m‖ ≤
        C * stationaryPhaseSingleErr c k T₀ T m := by
  obtain ⟨C_R, hC_R_pos, hC_R⟩ := norm_stirling_remainder_integral_le hB k
  obtain ⟨C_S, hC_S_pos, hC_S⟩ := norm_spMain_stationary_le hB k
  set K_V : ℝ := 1 + (B + 2 * |(k : ℝ)|) * spWeightIntConst k
  have hK_V_pos : 0 < K_V := by have := spWeightIntConst_pos k; positivity
  set C_V : ℝ := (4 + 4 * Real.sqrt 2) * K_V
  refine ⟨C_R + C_S + C_V, by positivity, fun c hc T₀ T hT₀ hT m hm ↦ ?_⟩
  have hT₀T : T₀ ≤ T := by linarith [Real.pi_pos]
  have hT₀_pos : 0 < T₀ := by linarith [Real.pi_pos]
  have hT_pos : 0 < T := by linarith
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have h2pi_norm : ‖(1 / (2 * Real.pi : ℂ))‖ ≤ 1 := by
    rw [one_div, norm_inv, show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg h2pi_pos.le]
    exact inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])
  set I_main : ℂ := (1 / (2 * Real.pi : ℂ)) *
    ∫ t in T₀..T, (spWeight c k t : ℂ) * Complex.exp (I * (spPhase m t : ℂ))
  have hrem := hC_R c hc T₀ T hT₀ hT₀T m hm
  have hrem_err : C_R * spWeight c k T ≤ C_R * stationaryPhaseSingleErr c k T₀ T m :=
    mul_le_mul_of_nonneg_left (stationaryPhaseSingleErr_ge_wT hT₀ hT) hC_R_pos.le
  have htri : ‖stationaryPhaseTerm c k T₀ T m - stationaryPhaseMainTerm c k T₀ T m‖ ≤
      ‖stationaryPhaseTerm c k T₀ T m - I_main‖ +
        ‖I_main - stationaryPhaseMainTerm c k T₀ T m‖ := by
    have heq : stationaryPhaseTerm c k T₀ T m - stationaryPhaseMainTerm c k T₀ T m =
        (stationaryPhaseTerm c k T₀ T m - I_main) + (I_main - stationaryPhaseMainTerm c k T₀ T m) :=
      by ring
    rw [heq]; exact norm_add_le _ _
  have herr_nn : 0 ≤ stationaryPhaseSingleErr c k T₀ T m :=
    (spWeight_pos (by linarith)).le.trans (stationaryPhaseSingleErr_ge_wT hT₀ hT)
  refine htri.trans ?_
  set t₀ : ℝ := 2 * Real.pi * (m : ℝ)
  have ht₀_pos : 0 < t₀ := by dsimp only [t₀]; positivity
  -- Split into the 4 regimes of `t₀`
  by_cases h1 : t₀ ≤ T₀ / 2 ∨ 2 * T ≤ t₀
  · have hmain0 : stationaryPhaseMainTerm c k T₀ T m = 0 := by
      rw [stationaryPhaseMainTerm_def]
      have hn : ¬(T₀ ≤ 2 * Real.pi * (m : ℝ) ∧ 2 * Real.pi * (m : ℝ) ≤ T) := fun ⟨hlo, hhi⟩ ↦ by
        rcases h1 with h1a | h1b <;> linarith
      simp only [hn, ↓reduceIte]
    have herr : stationaryPhaseSingleErr c k T₀ T m = spWeight c k T := by
      rw [stationaryPhaseSingleErr_def]; dsimp only
      simp only [t₀] at h1; simp only [h1, ↓reduceIte]
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := log_two_gt_half.le
    have hphase_ge : (∀ t ∈ Set.Icc T₀ T, (1 / 2 : ℝ) ≤ Real.log (t / t₀)) ∨
        (∀ t ∈ Set.Icc T₀ T, Real.log (t / t₀) ≤ -(1 / 2 : ℝ)) := by
      rcases h1 with h1a | h1b
      · left; intro t ht
        have h2 : (2 : ℝ) ≤ t / t₀ := (le_div_iff₀ ht₀_pos).mpr (by linarith [ht.1])
        exact hlog2.trans (Real.log_le_log zero_lt_two h2)
      · right; intro t ht
        have ht_pos : 0 < t := hT₀_pos.trans_le ht.1
        have h2 : (2 : ℝ) ≤ t₀ / t := (le_div_iff₀ ht_pos).mpr (by linarith [ht.2])
        have hlg := hlog2.trans (Real.log_le_log zero_lt_two h2)
        rw [Real.log_div ht₀_pos.ne' ht_pos.ne'] at hlg
        rw [Real.log_div ht_pos.ne' ht₀_pos.ne']; linarith
    have hvdc := norm_spIntegral_vdc_first (k := k) hc.1 hc.2 hm hT₀ hT₀T (by norm_num) hphase_ge
    have hImain : ‖I_main - stationaryPhaseMainTerm c k T₀ T m‖ ≤ C_V * spWeight c k T := by
      rw [hmain0, sub_zero]; dsimp only [I_main]; rw [norm_mul]
      have hwT_nn : 0 ≤ spWeight c k T := (spWeight_pos (by linarith)).le
      have h4_le : 4 * K_V ≤ C_V := by dsimp only [C_V]; nlinarith [Real.sqrt_nonneg 2]
      calc ‖(1 / (2 * Real.pi : ℂ))‖ * _
          ≤ 1 * ((2 / (1 / 2 : ℝ)) * K_V * spWeight c k T) :=
            mul_le_mul h2pi_norm hvdc (norm_nonneg _) zero_le_one
        _ = 4 * K_V * spWeight c k T := by ring
        _ ≤ C_V * spWeight c k T := mul_le_mul_of_nonneg_right h4_le hwT_nn
    rw [herr] at hrem_err ⊢
    nlinarith [hrem, hImain, (spWeight_pos (c := c) (k := k) (by linarith : 4 * Real.pi ≤ T)).le]
  · by_cases h2 : t₀ < T₀
    · have hmain0 : stationaryPhaseMainTerm c k T₀ T m = 0 := by
        rw [stationaryPhaseMainTerm_def]
        have hn : ¬(T₀ ≤ 2 * Real.pi * (m : ℝ) ∧ 2 * Real.pi * (m : ℝ) ≤ T) := fun ⟨hlo, _⟩ ↦ by
          linarith
        simp only [hn, ↓reduceIte]
      have herr : stationaryPhaseSingleErr c k T₀ T m =
          spWeight c k T + Real.sqrt (2 * T₀) * spWeight c k (2 * T₀) := by
        rw [stationaryPhaseSingleErr_def]; dsimp only
        simp only [t₀] at h1 h2; simp only [h1, h2, ↓reduceIte]
      have hcont_all : ContinuousOn (fun t : ℝ ↦
          (spWeight c k t : ℂ) * Complex.exp (I * (spPhase m t : ℂ))) (Set.Icc T₀ T) :=
        continuousOn_spWeight_mul_exp_spPhase hT₀ hm
      have hsplit : ∫ t in T₀..T, (spWeight c k t : ℂ) * Complex.exp (I * (spPhase m t : ℂ)) =
          (∫ t in T₀..(2 * T₀), (spWeight c k t : ℂ) * Complex.exp (I * (spPhase m t : ℂ))) +
          (∫ t in (2 * T₀)..T, (spWeight c k t : ℂ) * Complex.exp (I * (spPhase m t : ℂ))) := by
        have hi1 : IntervalIntegrable (fun t : ℝ ↦
            (spWeight c k t : ℂ) * Complex.exp (I * (spPhase m t : ℂ))) volume T₀ (2 * T₀) :=
          (hcont_all.mono
            (Set.Icc_subset_Icc_right hT)).intervalIntegrable_of_Icc (by linarith)
        have hi2 : IntervalIntegrable (fun t : ℝ ↦
            (spWeight c k t : ℂ) * Complex.exp (I * (spPhase m t : ℂ))) volume (2 * T₀) T :=
          (hcont_all.mono
            (Set.Icc_subset_Icc_left (by linarith))).intervalIntegrable_of_Icc hT
        exact (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
      have hvdc1 := norm_spIntegral_vdc_second (k := k) hc.1 hc.2 hm hT₀ (by linarith : T₀ ≤ 2 * T₀)
      have hvdc2 : ‖∫ t in (2 * T₀)..T,
          (spWeight c k t : ℂ) * Complex.exp (I * (spPhase m t : ℂ))‖ ≤
          (2 / (1 / 2 : ℝ)) * K_V * spWeight c k T := by
        refine norm_spIntegral_vdc_first hc.1 hc.2 hm (by linarith) hT (by norm_num)
          (Or.inl fun t ht ↦ ?_)
        have h2le : (2 : ℝ) ≤ t / t₀ := (le_div_iff₀ ht₀_pos).mpr (by linarith [ht.1])
        exact log_two_gt_half.le.trans (Real.log_le_log zero_lt_two h2le)
      have hImain : ‖I_main - stationaryPhaseMainTerm c k T₀ T m‖ ≤
          C_V * (spWeight c k T + Real.sqrt (2 * T₀) * spWeight c k (2 * T₀)) := by
        rw [hmain0, sub_zero]; dsimp only [I_main]; rw [norm_mul, hsplit]
        refine (mul_le_mul h2pi_norm ((norm_add_le _ _).trans (add_le_add hvdc1 hvdc2))
          (norm_nonneg _) zero_le_one).trans ?_
        have hwT_nn : 0 ≤ spWeight c k T := (spWeight_pos (by linarith)).le
        have hw2T₀_nn : 0 ≤ Real.sqrt (2 * T₀) * spWeight c k (2 * T₀) :=
          mul_nonneg (Real.sqrt_nonneg _) (spWeight_pos (by linarith)).le
        have h4_le : 4 * K_V ≤ C_V := by dsimp only [C_V]; nlinarith [Real.sqrt_nonneg 2]
        have h4s_le : 4 * Real.sqrt 2 * K_V ≤ C_V := by
          dsimp only [C_V]; nlinarith [Real.sqrt_nonneg 2]
        have h1 : 4 * Real.sqrt 2 * Real.sqrt (2 * T₀) * K_V * spWeight c k (2 * T₀) ≤
            C_V * (Real.sqrt (2 * T₀) * spWeight c k (2 * T₀)) := by
          have := mul_le_mul_of_nonneg_right h4s_le hw2T₀_nn
          linarith
        have h2' : 2 / (1 / 2 : ℝ) * K_V * spWeight c k T ≤ C_V * spWeight c k T := by
          have := mul_le_mul_of_nonneg_right h4_le hwT_nn
          linarith
        linarith
      rw [herr] at hrem_err ⊢
      nlinarith [hrem, hImain, herr_nn]
    · by_cases h3 : t₀ ≤ T
      · have hmain_eq : stationaryPhaseMainTerm c k T₀ T m =
            (((m : ℝ) ^ c * (Real.log (m : ℝ)) ^ k : ℝ) : ℂ) := by
          rw [stationaryPhaseMainTerm_def]
          have hy : T₀ ≤ 2 * Real.pi * (m : ℝ) ∧ 2 * Real.pi * (m : ℝ) ≤ T := ⟨not_lt.mp h2, h3⟩
          simp only [hy, and_self, ↓reduceIte]
        rw [hmain_eq]
        have hst : ‖I_main - (((m : ℝ) ^ c * (Real.log (m : ℝ)) ^ k : ℝ) : ℂ)‖ ≤
            C_S * stationaryPhaseSingleErr c k T₀ T m := hC_S c hc T₀ T hT₀ hT m (not_lt.mp h2) h3
        have hrem' : ‖stationaryPhaseTerm c k T₀ T m - I_main‖ ≤
            C_R * stationaryPhaseSingleErr c k T₀ T m := hrem.trans hrem_err
        have hC_V_nn : 0 ≤ C_V := by dsimp only [C_V]; positivity
        nlinarith [hrem', hst, herr_nn, hC_V_nn]
      · have hmain0 : stationaryPhaseMainTerm c k T₀ T m = 0 := by
          rw [stationaryPhaseMainTerm_def]
          have hn : ¬(T₀ ≤ 2 * Real.pi * (m : ℝ) ∧ 2 * Real.pi * (m : ℝ) ≤ T) := fun ⟨_, hhi⟩ ↦
            h3 hhi
          simp only [hn, ↓reduceIte]
        have ht₀_gt : T < t₀ := not_le.mp h3
        have ht₀_lt2T : t₀ < 2 * T := by push Not at h1; exact h1.2
        have herr : stationaryPhaseSingleErr c k T₀ T m =
            spWeight c k T + spWeight c k T * min (Real.sqrt T) (T / (t₀ - T)) := by
          rw [stationaryPhaseSingleErr_def]; dsimp only
          simp only [t₀] at h1 h2 h3 ⊢; simp only [h1, h2, h3, ↓reduceIte]
        have hvdc1 : ‖∫ t in T₀..T, (spWeight c k t : ℂ) * Complex.exp (I * (spPhase m t : ℂ))‖ ≤
            (4 * K_V) * (spWeight c k T * (T / (t₀ - T))) := by
          have hlam_pos : 0 < (t₀ - T) / (2 * T) := div_pos (by linarith) (by positivity)
          have hge : ∀ t ∈ Set.Icc T₀ T, Real.log (t / t₀) ≤ -((t₀ - T) / (2 * T)) := fun t ht ↦ by
            have ht_pos : 0 < t := hT₀_pos.trans_le ht.1
            have h1 : Real.log (t / t₀) ≤ t / t₀ - 1 :=
              Real.log_le_sub_one_of_pos (div_pos ht_pos ht₀_pos)
            have h2 : t / t₀ - 1 ≤ T / t₀ - 1 := by
              have := div_le_div_of_nonneg_right ht.2 ht₀_pos.le; linarith
            have h3 : T / t₀ - 1 = -((t₀ - T) / t₀) := by field_simp [ht₀_pos.ne']; ring
            have h4 : (t₀ - T) / (2 * T) ≤ (t₀ - T) / t₀ :=
              div_le_div_of_nonneg_left (by linarith) ht₀_pos ht₀_lt2T.le
            linarith
          have hb := norm_spIntegral_vdc_first (k := k) hc.1 hc.2 hm hT₀ hT₀T hlam_pos (Or.inr hge)
          refine hb.trans_eq ?_
          field_simp [hT_pos.ne', (by linarith : t₀ - T ≠ 0)]
          ring
        have hvdc2 : ‖∫ t in T₀..T, (spWeight c k t : ℂ) * Complex.exp (I * (spPhase m t : ℂ))‖ ≤
            (4 * Real.sqrt 2 * K_V) * (spWeight c k T * Real.sqrt T) := by
          have hb := norm_spIntegral_vdc_second (k := k) hc.1 hc.2 hm hT₀ hT₀T
          exact hb.trans_eq (by ring)
        have hImain : ‖I_main - stationaryPhaseMainTerm c k T₀ T m‖ ≤
            C_V * (spWeight c k T * min (Real.sqrt T) (T / (t₀ - T))) := by
          rw [hmain0, sub_zero]; dsimp only [I_main]; rw [norm_mul]
          have hmin : ‖∫ t in T₀..T, (spWeight c k t : ℂ) * Complex.exp (I * (spPhase m t : ℂ))‖ ≤
              C_V * (spWeight c k T * min (Real.sqrt T) (T / (t₀ - T))) := by
            rw [mul_min_of_nonneg _ _ (spWeight_pos (by linarith)).le,
              mul_min_of_nonneg _ _ (by positivity)]
            refine le_min ?_ ?_
            · refine hvdc2.trans ?_
              have hnn : 0 ≤ spWeight c k T * Real.sqrt T :=
                mul_nonneg (spWeight_pos (by linarith)).le (Real.sqrt_nonneg _)
              have hc : 4 * Real.sqrt 2 * K_V ≤ C_V := by
                dsimp only [C_V]; nlinarith [Real.sqrt_nonneg 2]
              exact mul_le_mul_of_nonneg_right hc hnn
            · refine hvdc1.trans ?_
              have hnn : 0 ≤ spWeight c k T * (T / (t₀ - T)) :=
                mul_nonneg (spWeight_pos (by linarith)).le (div_nonneg hT_pos.le (by linarith))
              have hc : 4 * K_V ≤ C_V := by
                dsimp only [C_V]; nlinarith [Real.sqrt_nonneg 2]
              exact mul_le_mul_of_nonneg_right hc hnn
          exact (mul_le_mul h2pi_norm hmin (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
        rw [herr] at hrem_err ⊢
        have hwT_nn : 0 ≤ spWeight c k T := (spWeight_pos (by linarith)).le
        have hmin_nn : 0 ≤ spWeight c k T * min (Real.sqrt T) (T / (t₀ - T)) :=
          mul_nonneg hwT_nn (le_min (Real.sqrt_nonneg _) (div_nonneg hT_pos.le (by linarith)))
        have hrem' : ‖stationaryPhaseTerm c k T₀ T m - I_main‖ ≤
            C_R * (spWeight c k T + spWeight c k T * min (Real.sqrt T) (T / (t₀ - T))) :=
          hrem.trans hrem_err
        have hImain' : ‖I_main - stationaryPhaseMainTerm c k T₀ T m‖ ≤
            C_V * (spWeight c k T + spWeight c k T * min (Real.sqrt T) (T / (t₀ - T))) :=
          hImain.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
        have hC_S_nn : 0 ≤ C_S := hC_S_pos.le
        nlinarith [hrem', hImain', hwT_nn, hmin_nn, hC_S_nn]

end Papers.arxiv_2411_05573
