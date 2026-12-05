module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chuxiao Liu, Xiao Zhang, "Spherically
   symmetric Einstein-scalar-field equations for slowly particle-like decaying null infinity",
   arXiv:2404.19493 (v1), https://arxiv.org/abs/2404.19493. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2404.19493/README.md.
-/

public import Papers.arxiv_2404_19493.LinearizedStep
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Main Iteration Estimates (`Lemma 2.1`)

Establishes the weighted amplitude bound `\eqref{f}`, radial derivative bound `\eqref{2-16}`, and
the main linearized `X`-norm estimate `Lemma 2.1` (`\label{l1}`) inside
`Papers.«arxiv-2404.19493»`.

## Main declarations

- `abs_charCoeffP_le`, `integral_one_add_rpow_neg_two_eps_sub_one_le`,
  `exp_integral_charCoeffP_le`, `one_add_rpow_div_incomingChar_le`
- `linearizedStep_yPointwise_le`, `linearizedStep_deriv_r_le`, `lemma_2_1`,
  `lemma_2_1_of_le_one`

## Source correspondence

Formalizes Section 2 (`\eqref{2-7}`–`\eqref{2-16}` and Lemma `\ref{l1}`, lines 329–472 and
490–533) of Chuxiao Liu and Xiao Zhang, *Spherically symmetric Einstein-scalar-field equations for
slowly particle-like decaying null infinity*,
`sesf-lz241221-final.tex` (`arXiv:2404.19493v1`, `CC0 1.0`), under
standard Lean axioms.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2404_19493

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff Interval NNReal

/-! ### Main iteration bounds (`\eqref{f}`, `\eqref{2-16}`, and `Lemma 2.1`) -/

/-- Decay estimate `|charCoeffP hn u r| ≤ c₁ x² / (2 (1 + u)^(2ε + 1))` on `[0, ∞) × [0, ∞)`. -/
theorem abs_charCoeffP_le {ε x : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {hn : ℝ → ℝ → ℝ} (hh : InSpaceX ε hn) (hx : xNorm ε hn ≤ x)
    {u r : ℝ} (hu : 0 ≤ u) (hr : 0 ≤ r) :
    |charCoeffP hn u r| ≤ estC1 ε * x ^ 2 / (2 * (1 + u) ^ (2 * ε + 1)) := by
  have hx0 : 0 ≤ x := (xNorm_nonneg ε hn).trans hx
  have hxsq : xNorm ε hn ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (xNorm_nonneg ε hn) hx 2
  have hc1 := (estC1_pos hε₀ hε₁).le
  have hnn : 0 ≤ metricG hn u r - metricQ hn u r :=
    sub_nonneg.mpr (metricQ_le_metricG (integrableOn_metricIntegrand_of_inSpaceX hε₀ hε₁ hh hu) hr)
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · rw [charCoeffP_def, divRadius_zero, zero_div, abs_zero]
    exact div_nonneg (by positivity) (by positivity)
  · rw [charCoeffP_def, divRadius_of_ne_zero hr_pos.ne', abs_div, abs_div,
      abs_of_nonneg hnn, abs_of_pos hr_pos, abs_of_pos two_pos]
    exact ((div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
      ((metricG_sub_metricQ_le hε₀ hε₁ hh hu hr).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxsq hc1) hr)
        (Real.rpow_nonneg (by linarith) _))) hr_pos.le) zero_le_two
      ).trans_eq (by field_simp [hr_pos.ne']))

/-- Time-decay integral bound `∫ u in a..b, (1 + u)^(-(2ε + 1)) ≤ 1 / (2ε)` for `0 ≤ a ≤ b`. -/
theorem integral_one_add_rpow_neg_two_eps_sub_one_le {ε a b : ℝ}
    (hε₀ : 0 < ε) (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ u in a..b, (1 + u) ^ (-(2 * ε + 1)) ≤ 1 / (2 * ε) := by
  have hdom := integrableOn_and_integral_rpow_Ioi (a := (1 : ℝ)) (p := 2 * ε)
    zero_lt_one (by positivity)
  have hIoc_sub : Ioc a b ⊆ Ioi 0 := fun s hs ↦ lt_of_le_of_lt ha hs.1
  have hint_pos : ∫ u in a..b, (1 + u) ^ (-(2 * ε + 1)) ≤ ∫ s in Ioi (0 : ℝ),
      (1 + s) ^ (-(1 + 2 * ε)) := by
    rw [intervalIntegral.integral_of_le hab]
    refine (setIntegral_mono_set (hdom.1.congr_fun (fun s _ ↦ by ring_nf) measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦
        Real.rpow_nonneg (by linarith [mem_Ioi.mp hs]) _) hIoc_sub.eventuallySubset).trans_eq ?_
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by ring_nf
  exact hint_pos.trans_eq (by simpa using hdom.2)

/-- Characteristic integrating factor bound
`exp(∫ θ in u..u₁, charCoeffP hn θ (incomingChar hn u₁ r₁ θ)) ≤ exp(c₁ x² / (4ε))`. -/
theorem exp_integral_charCoeffP_le {ε x : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {hn : ℝ → ℝ → ℝ} (hh : InSpaceX ε hn) (hx : xNorm ε hn ≤ x)
    {u u₁ r₁ : ℝ} (hu : 0 ≤ u) (hu₁ : u ≤ u₁) (hr₁ : 0 ≤ r₁) :
    Real.exp (∫ θ in u..u₁, charCoeffP hn θ (incomingChar hn u₁ r₁ θ)) ≤
      Real.exp (estC1 ε * x ^ 2 / (4 * ε)) := by
  rw [Real.exp_le_exp]
  have hcont_P := continuousOn_charCoeffP hε₀ hε₁ hh
  have hχ_c : Continuous (fun θ ↦ incomingChar hn u₁ r₁ θ) :=
    continuous_incomingChar_comp hε₀ hε₁ hh continuous_const continuous_const continuous_id
  have hcont : ContinuousOn (fun θ ↦ charCoeffP hn θ (incomingChar hn u₁ r₁ θ)) (Icc u u₁) :=
    hcont_P.comp (continuous_id.prodMk hχ_c).continuousOn fun θ hθ ↦
      ⟨hu.trans hθ.1, incomingChar_nonneg hε₀ hε₁ hh (hu.trans hθ.1) hθ.2 hr₁⟩
  have hdom_c : ContinuousOn (fun θ : ℝ ↦ (estC1 ε * x ^ 2 / 2) * (1 + θ) ^ (-(2 * ε + 1)))
      (Icc u u₁) :=
    continuousOn_const.mul ((continuous_const.add continuous_id).continuousOn.rpow_const
      fun s hs ↦ Or.inl (by dsimp; linarith [hs.1]))
  have hmono := intervalIntegral.integral_mono_on hu₁
    (hcont.intervalIntegrable_of_Icc (μ := volume) hu₁)
    (hdom_c.intervalIntegrable_of_Icc (μ := volume) hu₁) fun θ hθ ↦ by
      have hθ0 := hu.trans hθ.1
      have hχ0 := incomingChar_nonneg hε₀ hε₁ hh hθ0 hθ.2 hr₁
      refine (le_abs_self _).trans ((abs_charCoeffP_le hε₀ hε₁ hh hx hθ0 hχ0).trans_eq ?_)
      rw [Real.rpow_neg (by linarith)]; ring
  rw [intervalIntegral.integral_const_mul] at hmono
  have hx0 : 0 ≤ x := (xNorm_nonneg ε hn).trans hx; have hc1 := (estC1_pos hε₀ hε₁).le
  exact hmono.trans ((mul_le_mul_of_nonneg_left
    (integral_one_add_rpow_neg_two_eps_sub_one_le hε₀ hu hu₁) (by positivity)).trans_eq (by ring))

/-- Weight ratio bound along an incoming null characteristic:
`(1 + u₁ + r₁)^p / (1 + u + incomingChar hn u₁ r₁ u)^p ≤ 2^p / estK ε x ^ p`. -/
theorem one_add_rpow_div_incomingChar_le {ε x : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {hn : ℝ → ℝ → ℝ} (hh : InSpaceX ε hn) (hx : xNorm ε hn ≤ x)
    {u u₁ r₁ : ℝ} (hu : 0 ≤ u) (hu₁ : u ≤ u₁) (hr₁ : 0 ≤ r₁) {p : ℝ} (hp : 0 ≤ p) :
    (1 + u₁ + r₁) ^ p / (1 + u + incomingChar hn u₁ r₁ u) ^ p ≤
      (2 : ℝ) ^ p / estK ε x ^ p := by
  have hk := estK_pos ε x
  have h1 := one_add_add_incomingChar_ge hε₀ hε₁ hh hx hu hu₁ hr₁
  have hus : 0 < 1 + u₁ + r₁ := by linarith
  have hχu : 0 < 1 + u + incomingChar hn u₁ r₁ u := by
    linarith [incomingChar_nonneg hε₀ hε₁ hh hu hu₁ hr₁]
  have hdiv : (1 + u₁ + r₁) / (1 + u + incomingChar hn u₁ r₁ u) ≤ 2 / estK ε x := by
    rw [div_le_div_iff₀ hχu hk]; linarith
  calc (1 + u₁ + r₁) ^ p / (1 + u + incomingChar hn u₁ r₁ u) ^ p
      = ((1 + u₁ + r₁) / (1 + u + incomingChar hn u₁ r₁ u)) ^ p :=
        (Real.div_rpow hus.le hχu.le p).symm
    _ ≤ (2 / estK ε x) ^ p := Real.rpow_le_rpow (div_nonneg hus.le hχu.le) hdiv hp
    _ = (2 : ℝ) ^ p / estK ε x ^ p := Real.div_rpow zero_le_two hk.le p

private lemma inv_rpow_incomingChar_le {ε x : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {hn : ℝ → ℝ → ℝ} (hh : InSpaceX ε hn) (hx : xNorm ε hn ≤ x)
    {u u₁ r₁ : ℝ} (hu : 0 ≤ u) (hu₁ : u ≤ u₁) (hr₁ : 0 ≤ r₁) {p : ℝ} (hp : 0 ≤ p) :
    1 / (1 + u + incomingChar hn u₁ r₁ u) ^ p ≤
      (2 : ℝ) ^ p / (estK ε x ^ p * (1 + u₁ + r₁) ^ p) := by
  have hk := estK_pos ε x
  have hus_p := Real.rpow_pos_of_pos (by linarith : 0 < 1 + u₁ + r₁) p
  have hχ_p := Real.rpow_pos_of_pos
    (by linarith [incomingChar_nonneg hε₀ hε₁ hh hu hu₁ hr₁] :
      0 < 1 + u + incomingChar hn u₁ r₁ u) p
  have h := one_add_rpow_div_incomingChar_le hε₀ hε₁ hh hx hu hu₁ hr₁ hp
  rw [div_le_div_iff₀ hχ_p (mul_pos (Real.rpow_pos_of_pos hk p) hus_p)]
  rw [div_le_div_iff₀ hχ_p (Real.rpow_pos_of_pos hk p)] at h
  linarith

/-- Weighted amplitude estimate `\eqref{f}` for the linearized step `h_{n+1}`. -/
theorem linearizedStep_yPointwise_le {ε d x : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h₀ : ℝ → ℝ} (_hh₀ : ContDiffOn ℝ 1 h₀ (Ici 0))
    (hbdd₀ : BddAbove { v | ∃ r ≥ 0, v = initSlicePointwise ε h₀ 1 r })
    (hd : initScaleNorm ε h₀ 1 ≤ d)
    {hn hn1 : ℝ → ℝ → ℝ} (hh : InSpaceX ε hn) (hx : xNorm ε hn ≤ x)
    (hstep : IsLinearizedStep h₀ hn hn1) {u₁ r₁ : ℝ} (hu₁ : 0 ≤ u₁) (hr₁ : 0 ≤ r₁) :
    (1 + u₁ + r₁) ^ ε * |hn1 u₁ r₁| ≤
      estC2 ε x * (d + x ^ 3) * Real.exp (estC2 ε x * x ^ 2) := by
  have hx0 : 0 ≤ x := (xNorm_nonneg ε hn).trans hx
  have hd0 : 0 ≤ d := (initScaleNorm_nonneg ε h₀ zero_le_one).trans hd
  have hc1 := (estC1_pos hε₀ hε₁).le; have hc2 := (estC2_pos hε₀ hε₁ x).le
  have hk := estK_pos ε x; have h1e : 0 < 1 - ε := sub_pos.mpr hε₁
  have hus : 0 < 1 + u₁ + r₁ := by linarith
  have hus_p := Real.rpow_pos_of_pos hus ε
  rw [linearizedStep_eq_char_integral hε₀ hε₁ hh hstep hu₁ hr₁, linearizedStepFormula_def]
  have hχ0 := incomingChar_nonneg hε₀ hε₁ hh le_rfl hu₁ hr₁
  have h0_le : |h₀ (incomingChar hn u₁ r₁ 0)| ≤ d / (1 + incomingChar hn u₁ r₁ 0) ^ ε := by
    have hs := (le_csSup hbdd₀ ⟨incomingChar hn u₁ r₁ 0, hχ0, rfl⟩).trans hd
    rw [initSlicePointwise_def, div_one] at hs
    have hamp : (1 + incomingChar hn u₁ r₁ 0) ^ ε * |h₀ (incomingChar hn u₁ r₁ 0)| ≤ d :=
      (le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg (by linarith) _) (abs_nonneg _))).trans
        hs
    exact (le_div_iff₀ (Real.rpow_pos_of_pos (by linarith) ε)).mpr (by linarith)
  have hexp_le : Real.exp (estC1 ε * x ^ 2 / (4 * ε)) ≤ Real.exp (estC2 ε x * x ^ 2) :=
    Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (estC1_div_four_eps_le_estC2 hε₀ hε₁ x)
      (sq_nonneg x)).trans_eq' (by ring))
  have ht1 : (1 + u₁ + r₁) ^ ε *
      |h₀ (incomingChar hn u₁ r₁ 0) *
        Real.exp (∫ θ in (0 : ℝ)..u₁, charCoeffP hn θ (incomingChar hn u₁ r₁ θ))| ≤
      estC2 ε x * d * Real.exp (estC2 ε x * x ^ 2) := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have hbase := mul_le_mul h0_le (exp_integral_charCoeffP_le hε₀ hε₁ hh hx le_rfl hu₁ hr₁)
      (Real.exp_pos _).le (by positivity)
    have hmul : (1 + u₁ + r₁) ^ ε *
        (|h₀ (incomingChar hn u₁ r₁ 0)| *
          Real.exp (∫ θ in (0 : ℝ)..u₁, charCoeffP hn θ (incomingChar hn u₁ r₁ θ))) ≤
        ((1 + u₁ + r₁) ^ ε / (1 + 0 + incomingChar hn u₁ r₁ 0) ^ ε * d) *
          Real.exp (estC1 ε * x ^ 2 / (4 * ε)) := by
      refine (mul_le_mul_of_nonneg_left hbase hus_p.le).trans_eq ?_
      rw [add_zero]; ring
    have hpow : (1 + u₁ + r₁) ^ ε / (1 + 0 + incomingChar hn u₁ r₁ 0) ^ ε ≤
        estC2 ε x := (one_add_rpow_div_incomingChar_le hε₀ hε₁ hh hx le_rfl hu₁ hr₁ hε₀.le).trans
      (two_rpow_div_estK_rpow_le_estC2 hε₀ hε₁ x)
    exact hmul.trans (mul_le_mul (mul_le_mul_of_nonneg_right hpow hd0) hexp_le (Real.exp_pos _).le
      (by positivity))
  have hχ_c : Continuous (fun u ↦ incomingChar hn u₁ r₁ u) :=
    continuous_incomingChar_comp hε₀ hε₁ hh continuous_const continuous_const continuous_id
  have hS_c : ContinuousOn (fun u ↦ linearizedSourceS hn u (incomingChar hn u₁ r₁ u) *
      Real.exp (∫ θ in u..u₁, charCoeffP hn θ (incomingChar hn u₁ r₁ θ))) (Icc 0 u₁) := by
    have hp : ContinuousOn (fun p : ℝ × ℝ ↦ linearizedSourceS hn p.1 p.2) (Ici 0 ×ˢ Ici 0) :=
      (((continuousOn_charCoeffP hε₀ hε₁ hh).neg).mul (continuousOn_radialAvg_slice hh)).congr
        fun p _ ↦ by simp [linearizedSourceS_def, uncurry]
    have hs1 : ContinuousOn (fun u ↦ linearizedSourceS hn u (incomingChar hn u₁ r₁ u))
        (Icc 0 u₁) :=
      hp.comp (continuous_id.prodMk hχ_c).continuousOn fun u (hu : u ∈ Icc 0 u₁) ↦
        ⟨hu.1, incomingChar_nonneg hε₀ hε₁ hh hu.1 hu.2 hr₁⟩
    have hexp_c : ContinuousOn
        (fun u ↦ Real.exp (∫ θ in u..u₁, charCoeffP hn θ (incomingChar hn u₁ r₁ θ)))
        (Icc 0 u₁) :=
      (continuousOn_exp_integral_charCoeffP hε₀ hε₁ hh (u₁ := u₁) hr₁ 1).congr fun u _ ↦ by simp
    exact hs1.mul hexp_c
  let K_dom : ℝ :=
    (estC1 ε * x ^ 3 / (2 ^ (1 - ε) * estK ε x ^ ε * (1 - ε) * (1 + u₁ + r₁) ^ ε)) *
      Real.exp (estC1 ε * x ^ 2 / (4 * ε))
  have hdom_c : ContinuousOn (fun u : ℝ ↦ K_dom * (1 + u) ^ (-(2 * ε + 1))) (Icc 0 u₁) :=
    continuousOn_const.mul ((continuous_const.add continuous_id).continuousOn.rpow_const
      fun s hs ↦ Or.inl (by dsimp; linarith [hs.1]))
  have hint_le : |∫ u in (0 : ℝ)..u₁, linearizedSourceS hn u (incomingChar hn u₁ r₁ u) *
      Real.exp (∫ θ in u..u₁, charCoeffP hn θ (incomingChar hn u₁ r₁ θ))| ≤
      K_dom * (1 / (2 * ε)) := by
    have hmono := (intervalIntegral.abs_integral_le_integral_abs hu₁).trans <|
      intervalIntegral.integral_mono_on hu₁ (hS_c.abs.intervalIntegrable_of_Icc hu₁)
        (hdom_c.intervalIntegrable_of_Icc (μ := volume) hu₁) fun u (hu : u ∈ Icc 0 u₁) ↦ by
        have hu0 := hu.1; have hu_u1 := hu.2
        have hχu := incomingChar_nonneg hε₀ hε₁ hh hu0 hu_u1 hr₁
        rw [abs_mul, abs_of_pos (Real.exp_pos _), linearizedSourceS_def, neg_mul, abs_neg, abs_mul]
        have hp_b := abs_charCoeffP_le hε₀ hε₁ hh hx hu0 hχu
        have havg_b : |radialAvg (hn u) (incomingChar hn u₁ r₁ u)| ≤
            x / ((1 - ε) * (1 + u + incomingChar hn u₁ r₁ u) ^ ε) :=
          (abs_radialAvg_le_of_inSpaceX hε₀ hε₁ hh hu0 hχu).trans
            (div_le_div_of_nonneg_right hx (by positivity))
        have h1_div : 1 / (1 + u + incomingChar hn u₁ r₁ u) ^ ε ≤
            (2 : ℝ) ^ ε / (estK ε x ^ ε * (1 + u₁ + r₁) ^ ε) :=
          inv_rpow_incomingChar_le hε₀ hε₁ hh hx hu0 hu_u1 hr₁ hε₀.le
        have hprod := mul_le_mul (mul_le_mul hp_b havg_b (abs_nonneg _) (by positivity))
          (exp_integral_charCoeffP_le hε₀ hε₁ hh hx hu0 hu_u1 hr₁) (Real.exp_pos _).le
          (by positivity)
        have hstep1 : estC1 ε * x ^ 2 / (2 * (1 + u) ^ (2 * ε + 1)) *
            (x / ((1 - ε) * (1 + u + incomingChar hn u₁ r₁ u) ^ ε)) ≤
            estC1 ε * x ^ 3 / (2 ^ (1 - ε) * estK ε x ^ ε * (1 - ε) * (1 + u₁ + r₁) ^ ε) *
              (1 + u) ^ (-(2 * ε + 1)) := by
          have h2e : (2 : ℝ) ^ (1 - ε) * (2 : ℝ) ^ ε = 2 := by
            rw [← Real.rpow_add two_pos]; norm_num
          have hden_pos1 : 0 < (1 + u) ^ (2 * ε + 1) := by positivity
          have hden_pos2 : 0 < (1 + u + incomingChar hn u₁ r₁ u) ^ ε := by positivity
          calc estC1 ε * x ^ 2 / (2 * (1 + u) ^ (2 * ε + 1)) *
                (x / ((1 - ε) * (1 + u + incomingChar hn u₁ r₁ u) ^ ε))
              = (estC1 ε * x ^ 3 / (2 * (1 - ε))) *
                  (1 / (1 + u + incomingChar hn u₁ r₁ u) ^ ε) / (1 + u) ^ (2 * ε + 1) := by
                  field_simp [h1e.ne', hden_pos1.ne', hden_pos2.ne']
            _ ≤ (estC1 ε * x ^ 3 / (2 * (1 - ε))) *
                  ((2 : ℝ) ^ ε / (estK ε x ^ ε * (1 + u₁ + r₁) ^ ε)) /
                    (1 + u) ^ (2 * ε + 1) := by gcongr
            _ = estC1 ε * x ^ 3 / (2 ^ (1 - ε) * estK ε x ^ ε * (1 - ε) * (1 + u₁ + r₁) ^ ε) *
                  (1 + u) ^ (-(2 * ε + 1)) := by
                rw [Real.rpow_neg (by linarith [hu.1])]
                have h2mul : (2 : ℝ) * (1 - ε) = (2 : ℝ) ^ (1 - ε) * (2 : ℝ) ^ ε * (1 - ε) := by
                  rw [h2e]
                conv_lhs => rw [h2mul]
                field_simp [(Real.rpow_pos_of_pos two_pos (1 - ε)).ne',
                  (Real.rpow_pos_of_pos two_pos ε).ne',
                  (Real.rpow_pos_of_pos hk ε).ne', h1e.ne', hus_p.ne', hden_pos1.ne']
        exact hprod.trans ((mul_le_mul_of_nonneg_right hstep1 (Real.exp_pos _).le).trans_eq
          (by dsimp [K_dom]; ring))
    rw [intervalIntegral.integral_const_mul] at hmono
    exact hmono.trans (mul_le_mul_of_nonneg_left
      (integral_one_add_rpow_neg_two_eps_sub_one_le hε₀ le_rfl hu₁) (by dsimp [K_dom]; positivity))
  have ht2 : (1 + u₁ + r₁) ^ ε *
      |∫ u in (0 : ℝ)..u₁, linearizedSourceS hn u (incomingChar hn u₁ r₁ u) *
        Real.exp (∫ θ in u..u₁, charCoeffP hn θ (incomingChar hn u₁ r₁ θ))| ≤
      estC2 ε x * x ^ 3 * Real.exp (estC2 ε x * x ^ 2) := by
    have h2e : (2 : ℝ) ^ (2 - ε) = 2 * (2 : ℝ) ^ (1 - ε) := by
      rw [show (2 - ε : ℝ) = 1 + (1 - ε) from by ring, Real.rpow_add two_pos, Real.rpow_one]
    have hrew : (1 + u₁ + r₁) ^ ε * (K_dom * (1 / (2 * ε))) =
        estC2 ε x * x ^ 3 * Real.exp (estC1 ε * x ^ 2 / (4 * ε)) := by
      dsimp [K_dom]; rw [estC2_def, h2e]
      field_simp [hε₀.ne', h1e.ne', (Real.rpow_pos_of_pos two_pos (1 - ε)).ne',
        (Real.rpow_pos_of_pos hk ε).ne', hus_p.ne']
    refine ((mul_le_mul_of_nonneg_left hint_le hus_p.le).trans_eq hrew).trans ?_
    exact mul_le_mul_of_nonneg_left hexp_le (by positivity)
  calc (1 + u₁ + r₁) ^ ε *
        |h₀ (incomingChar hn u₁ r₁ 0) *
          Real.exp (∫ θ in (0 : ℝ)..u₁, charCoeffP hn θ (incomingChar hn u₁ r₁ θ)) +
        ∫ u in (0 : ℝ)..u₁, linearizedSourceS hn u (incomingChar hn u₁ r₁ u) *
          Real.exp (∫ θ in u..u₁, charCoeffP hn θ (incomingChar hn u₁ r₁ θ))|
      ≤ (1 + u₁ + r₁) ^ ε *
          (|h₀ (incomingChar hn u₁ r₁ 0) *
            Real.exp (∫ θ in (0 : ℝ)..u₁, charCoeffP hn θ (incomingChar hn u₁ r₁ θ))| +
          |∫ u in (0 : ℝ)..u₁, linearizedSourceS hn u (incomingChar hn u₁ r₁ u) *
            Real.exp (∫ θ in u..u₁, charCoeffP hn θ (incomingChar hn u₁ r₁ θ))|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) hus_p.le
    _ ≤ estC2 ε x * d * Real.exp (estC2 ε x * x ^ 2) +
          estC2 ε x * x ^ 3 * Real.exp (estC2 ε x * x ^ 2) := by
        rw [mul_add]; exact add_le_add ht1 ht2
    _ = estC2 ε x * (d + x ^ 3) * Real.exp (estC2 ε x * x ^ 2) := by ring

/-- Weighted radial derivative estimate `\eqref{2-16}` for the linearized step `h_{n+1}`. -/
theorem linearizedStep_deriv_r_le {ε d x : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h₀ : ℝ → ℝ} (hh₀ : ContDiffOn ℝ 1 h₀ (Ici 0))
    (hbdd₀ : BddAbove { v | ∃ r ≥ 0, v = initSlicePointwise ε h₀ 1 r })
    (hd : initScaleNorm ε h₀ 1 ≤ d)
    {hn hn1 : ℝ → ℝ → ℝ} (hh : InSpaceX ε hn) (hx : xNorm ε hn ≤ x)
    (hstep : IsLinearizedStep h₀ hn hn1) {u₁ r₁ : ℝ} (hu₁ : 0 ≤ u₁) (hr₁ : 0 ≤ r₁) :
    (1 + u₁ + r₁) ^ (1 + ε) * |derivWithin (hn1 u₁) (Ici 0) r₁| ≤
      estC5 ε x * (d + x ^ 3) * (1 + x ^ 2) * Real.exp (estC5 ε x * x ^ 2) := by
  have hx0 : 0 ≤ x := (xNorm_nonneg ε hn).trans hx
  have hd0 : 0 ≤ d := (initScaleNorm_nonneg ε h₀ zero_le_one).trans hd
  have hc0 := (estC_pos hε₀ hε₁).le; have hc1 := (estC1_pos hε₀ hε₁).le
  have hc2 := (estC2_pos hε₀ hε₁ x).le; have hc4 := (estC4_pos hε₀ hε₁ x).le
  have hc5 := (estC5_pos hε₀ hε₁ x).le; have hk := estK_pos ε x
  have h1e : 0 < 1 - ε := sub_pos.mpr hε₁
  have hus : 0 < 1 + u₁ + r₁ := by linarith
  have hus_p := Real.rpow_pos_of_pos hus (1 + ε)
  rw [derivWithin_linearizedStep_r_eq_integral hε₀ hε₁ hh₀ hh hstep hu₁ hr₁]
  have hχ0 := incomingChar_nonneg hε₀ hε₁ hh le_rfl hu₁ hr₁
  have hd0_le : |derivWithin h₀ (Ici 0) (incomingChar hn u₁ r₁ 0)| ≤
      d / (1 + incomingChar hn u₁ r₁ 0) ^ (1 + ε) := by
    have hs := (le_csSup hbdd₀ ⟨incomingChar hn u₁ r₁ 0, hχ0, rfl⟩).trans hd
    rw [initSlicePointwise_def, div_one, one_mul] at hs
    have hamp : (1 + incomingChar hn u₁ r₁ 0) ^ (1 + ε) *
        |derivWithin h₀ (Ici 0) (incomingChar hn u₁ r₁ 0)| ≤ d :=
      (le_add_of_nonneg_left (mul_nonneg (Real.rpow_nonneg (by linarith) _) (abs_nonneg _))).trans
        hs
    exact (le_div_iff₀ (Real.rpow_pos_of_pos (by linarith) (1 + ε))).mpr (by linarith)
  have hexp2 : ∀ u, 0 ≤ u → u ≤ u₁ →
      Real.exp (∫ θ in u..u₁, 2 * charCoeffP hn θ (incomingChar hn u₁ r₁ θ)) ≤
        Real.exp (estC1 ε * x ^ 2 / (2 * ε)) := fun u hu huu ↦ by
    have h1 := exp_integral_charCoeffP_le hε₀ hε₁ hh hx hu huu hr₁
    have hsq := mul_le_mul h1 h1 (Real.exp_pos _).le (Real.exp_pos _).le
    rw [← Real.exp_add, ← Real.exp_add, ← two_mul, ← intervalIntegral.integral_const_mul] at hsq
    exact hsq.trans_eq (by congr 1; ring)
  have hc1_c5 : estC1 ε / (2 * ε) ≤ estC5 ε x :=
    (le_add_of_nonneg_left hc2).trans (estC2_add_estC1_div_two_eps_le_estC5 hε₀ hε₁ x)
  have ht1 : (1 + u₁ + r₁) ^ (1 + ε) *
      |derivWithin h₀ (Ici 0) (incomingChar hn u₁ r₁ 0) *
        Real.exp (∫ θ in (0 : ℝ)..u₁, 2 * charCoeffP hn θ (incomingChar hn u₁ r₁ θ))| ≤
      estC5 ε x * d * Real.exp (estC5 ε x * x ^ 2) := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have hbase := mul_le_mul hd0_le (hexp2 0 le_rfl hu₁) (Real.exp_pos _).le (by positivity)
    have hmul : (1 + u₁ + r₁) ^ (1 + ε) *
        (|derivWithin h₀ (Ici 0) (incomingChar hn u₁ r₁ 0)| *
          Real.exp (∫ θ in (0 : ℝ)..u₁, 2 * charCoeffP hn θ (incomingChar hn u₁ r₁ θ))) ≤
        ((1 + u₁ + r₁) ^ (1 + ε) / (1 + 0 + incomingChar hn u₁ r₁ 0) ^ (1 + ε) * d) *
          Real.exp (estC1 ε * x ^ 2 / (2 * ε)) := by
      refine (mul_le_mul_of_nonneg_left hbase hus_p.le).trans_eq ?_
      rw [add_zero]; ring
    have hpow := (one_add_rpow_div_incomingChar_le hε₀ hε₁ hh hx le_rfl hu₁ hr₁
      (by linarith)).trans (two_rpow_one_add_div_estK_le_estC5 hε₀ hε₁ x)
    have hexp_c5 : Real.exp (estC1 ε * x ^ 2 / (2 * ε)) ≤ Real.exp (estC5 ε x * x ^ 2) :=
      Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right hc1_c5 (sq_nonneg x)).trans_eq' (by ring))
    exact hmul.trans (mul_le_mul (mul_le_mul_of_nonneg_right hpow hd0) hexp_c5 (Real.exp_pos _).le
      (by positivity))
  have hF1_bound : ∀ u, 0 ≤ u → u ≤ u₁ →
      |linearizedStepSourceF1 hn hn1 u (incomingChar hn u₁ r₁ u)| ≤
        estC4 ε x * x ^ 2 * (d + x + x ^ 3) * Real.exp (estC2 ε x * x ^ 2) /
          ((1 + u) ^ (2 * ε + 1) * (1 + u + incomingChar hn u₁ r₁ u) ^ (1 + ε)) := fun u hu huu ↦ by
    have hχu := incomingChar_nonneg hε₀ hε₁ hh hu huu hr₁
    have hu1 : 0 < 1 + u := by linarith
    have huχ : 0 < 1 + u + incomingChar hn u₁ r₁ u := by linarith
    have huχ_p := Real.rpow_pos_of_pos huχ ε
    have hq2 : |metricQSecondDerivFormula hn u (incomingChar hn u₁ r₁ u)| ≤
        (2 * estC1 ε + 4 * Real.pi * estC ε ^ 2) * x ^ 2 /
          ((1 + u) ^ (2 * ε + 1) * (1 + u + incomingChar hn u₁ r₁ u)) := by
      rw [← (hasDerivWithinAt_derivWithin_metricQ hε₀ hε₁ hh hu hχu).derivWithin
        (uniqueDiffOn_Ici 0 _ hχu)]
      refine (abs_secondDeriv_metricQ_le hε₀ hε₁ hh hu hχu).trans ?_
      have hxsq : xNorm ε hn ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (xNorm_nonneg ε hn) hx 2
      have := Real.pi_pos.le; gcongr
    have hsub_avg :
        |hn1 u (incomingChar hn u₁ r₁ u) - radialAvg (hn u) (incomingChar hn u₁ r₁ u)| ≤
          (estC2 ε x / (1 - ε)) * (d + x + x ^ 3) * Real.exp (estC2 ε x * x ^ 2) /
            (1 + u + incomingChar hn u₁ r₁ u) ^ ε := by
      have h1 := linearizedStep_yPointwise_le hε₀ hε₁ hh₀ hbdd₀ hd hh hx hstep hu hχu
      have h1' : |hn1 u (incomingChar hn u₁ r₁ u)| ≤
          estC2 ε x * (d + x ^ 3) * Real.exp (estC2 ε x * x ^ 2) /
            (1 + u + incomingChar hn u₁ r₁ u) ^ ε :=
        (le_div_iff₀ huχ_p).mpr (by linarith)
      have h2 : |radialAvg (hn u) (incomingChar hn u₁ r₁ u)| ≤
          x / ((1 - ε) * (1 + u + incomingChar hn u₁ r₁ u) ^ ε) :=
        (abs_radialAvg_le_of_inSpaceX hε₀ hε₁ hh hu hχu).trans
          (div_le_div_of_nonneg_right hx (by positivity))
      have h1'' : estC2 ε x * (d + x ^ 3) * Real.exp (estC2 ε x * x ^ 2) /
            (1 + u + incomingChar hn u₁ r₁ u) ^ ε ≤
          (estC2 ε x / (1 - ε)) * (d + x ^ 3) * Real.exp (estC2 ε x * x ^ 2) /
            (1 + u + incomingChar hn u₁ r₁ u) ^ ε := by
        have : estC2 ε x ≤ estC2 ε x / (1 - ε) := le_div_self hc2 h1e (by linarith)
        gcongr
      have h2'' : x / ((1 - ε) * (1 + u + incomingChar hn u₁ r₁ u) ^ ε) ≤
          (estC2 ε x / (1 - ε)) * x * Real.exp (estC2 ε x * x ^ 2) /
            (1 + u + incomingChar hn u₁ r₁ u) ^ ε := by
        have hc2_1 := one_le_estC2 hε₀ hε₁ x
        have hexp1 : 1 ≤ Real.exp (estC2 ε x * x ^ 2) := Real.one_le_exp (by positivity)
        have hmul : x ≤ estC2 ε x * x * Real.exp (estC2 ε x * x ^ 2) := by
          calc x = 1 * x * 1 := by ring
            _ ≤ estC2 ε x * x * Real.exp (estC2 ε x * x ^ 2) := by gcongr
        refine (div_le_div_of_nonneg_right hmul (mul_nonneg h1e.le huχ_p.le)).trans_eq ?_
        field_simp [h1e.ne', huχ_p.ne']
      refine (abs_sub _ _).trans ((add_le_add (h1'.trans h1'') (h2.trans h2'')).trans_eq ?_)
      ring
    have ha_t1 : |(1 / 2) * metricQSecondDerivFormula hn u (incomingChar hn u₁ r₁ u) *
        (hn1 u (incomingChar hn u₁ r₁ u) - radialAvg (hn u) (incomingChar hn u₁ r₁ u))| ≤
        estC3 ε x * x ^ 2 * (d + x + x ^ 3) * Real.exp (estC2 ε x * x ^ 2) /
          ((1 + u) ^ (2 * ε + 1) * (1 + u + incomingChar hn u₁ r₁ u) ^ (1 + ε)) := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
      have hpow : (1 + u + incomingChar hn u₁ r₁ u) * (1 + u + incomingChar hn u₁ r₁ u) ^ ε =
          (1 + u + incomingChar hn u₁ r₁ u) ^ (1 + ε) := by
        rw [add_comm 1 ε, Real.rpow_add huχ, Real.rpow_one, mul_comm]
      refine (mul_le_mul (mul_le_mul_of_nonneg_left hq2 (by norm_num)) hsub_avg (abs_nonneg _)
        (by positivity)).trans_eq ?_
      rw [estC3_def, ← hpow]
      field_simp [h1e.ne', huχ.ne', (Real.rpow_pos_of_pos hu1 _).ne', huχ_p.ne']; ring
    have hrslope : |radialSlope hn u (incomingChar hn u₁ r₁ u)| ≤
        estC ε * x / (1 + u + incomingChar hn u₁ r₁ u) ^ (1 + ε) := by
      rcases eq_or_lt_of_le hχu with hr0 | hr_pos
      · rw [← hr0, radialSlope_def]
        have hid : ∫ t in (0 : ℝ)..1, t = 1 / 2 := by
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ t * t / 2)
            (fun t _ ↦ by
              simpa [two_mul] using ((hasDerivAt_id t).fun_mul (hasDerivAt_id t)).div_const 2)
            (continuous_id.intervalIntegrable 0 1)
          norm_num at hftc; exact hftc
        simp only [mul_zero, intervalIntegral.integral_mul_const, hid]
        have hd0 := (abs_derivWithin_le_of_inSpaceX hh hu le_rfl).trans
          (div_le_div_of_nonneg_right hx (Real.rpow_nonneg (by linarith) _))
        rw [add_zero] at hd0
        have := twenty_le_estC hε₀ hε₁
        calc |(1 / 2 : ℝ) * derivWithin (hn u) (Ici 0) 0|
            = (1 / 2) * |derivWithin (hn u) (Ici 0) 0| := by rw [abs_mul, abs_of_pos (by norm_num)]
          _ ≤ (1 / 2) * (x / (1 + u) ^ (1 + ε)) := mul_le_mul_of_nonneg_left hd0 (by norm_num)
          _ ≤ estC ε * x / (1 + u + 0) ^ (1 + ε) := by
              rw [add_zero]
              exact (mul_le_mul_of_nonneg_right (by linarith : (1 / 2 : ℝ) ≤ estC ε)
                (div_nonneg hx0 (by positivity))).trans_eq (by ring)
      · have havg := (abs_sub_radialAvg_le hε₀ hε₁ hh hu hχu).trans
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hx hc0) hχu) (Real.rpow_nonneg huχ.le _))
        have heq := (hasDerivWithinAt_radialAvg_eq_integral
          (contDiffOn_slice_of_inSpaceX hh hu) hχu).derivWithin (uniqueDiffOn_Ici 0 _ hχu)
        have heq2 := (hasDerivWithinAt_radialAvg_Ici
          (contDiffOn_slice_of_inSpaceX hh hu) hχu).derivWithin (uniqueDiffOn_Ici 0 _ hχu)
        simp only [hr_pos.ne', ↓reduceIte] at heq2
        rw [← radialSlope_def] at heq
        rw [← heq, heq2, abs_div, abs_of_pos hr_pos, div_le_iff₀ hr_pos]
        exact havg.trans_eq (by ring)
    have ha_t2 : |charCoeffP hn u (incomingChar hn u₁ r₁ u) *
        radialSlope hn u (incomingChar hn u₁ r₁ u)| ≤
        (estC ε * estC1 ε / 2) * x ^ 2 * (d + x + x ^ 3) * Real.exp (estC2 ε x * x ^ 2) /
          ((1 + u) ^ (2 * ε + 1) * (1 + u + incomingChar hn u₁ r₁ u) ^ (1 + ε)) := by
      rw [abs_mul]
      have hmul := mul_le_mul (abs_charCoeffP_le hε₀ hε₁ hh hx hu hχu) hrslope (abs_nonneg _)
        (by positivity)
      have hexp1 : 1 ≤ Real.exp (estC2 ε x * x ^ 2) := Real.one_le_exp (by positivity)
      have hnum : x ^ 3 ≤ x ^ 2 * (d + x + x ^ 3) * Real.exp (estC2 ε x * x ^ 2) := by
        have h1 : x ^ 3 = x ^ 2 * x * 1 := by ring
        have h2 : x ≤ d + x + x ^ 3 := by linarith [pow_nonneg hx0 3]
        calc x ^ 3 = x ^ 2 * x * 1 := h1
          _ ≤ x ^ 2 * (d + x + x ^ 3) * Real.exp (estC2 ε x * x ^ 2) := by gcongr
      have hdiv_le : (estC ε * estC1 ε / 2) * x ^ 3 /
          ((1 + u) ^ (2 * ε + 1) * (1 + u + incomingChar hn u₁ r₁ u) ^ (1 + ε)) ≤
          (estC ε * estC1 ε / 2) * x ^ 2 * (d + x + x ^ 3) * Real.exp (estC2 ε x * x ^ 2) /
            ((1 + u) ^ (2 * ε + 1) * (1 + u + incomingChar hn u₁ r₁ u) ^ (1 + ε)) := by
        refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum (by positivity))
          (by positivity)).trans_eq (by ring)
      refine hmul.trans (le_trans (le_of_eq (by ring)) hdiv_le)
    rw [linearizedStepSourceF1_def, estC4_def]
    exact (abs_sub _ _).trans ((add_le_add ha_t1 ha_t2).trans_eq (by ring))
  have hχ_c : Continuous (fun u ↦ incomingChar hn u₁ r₁ u) :=
    continuous_incomingChar_comp hε₀ hε₁ hh continuous_const continuous_const continuous_id
  have hF1_c : ContinuousOn (fun u ↦ linearizedStepSourceF1 hn hn1 u (incomingChar hn u₁ r₁ u) *
      Real.exp (∫ θ in u..u₁, 2 * charCoeffP hn θ (incomingChar hn u₁ r₁ θ))) (Icc 0 u₁) := by
    have hmap : ContinuousOn (fun u ↦ (u, incomingChar hn u₁ r₁ u)) (Icc 0 u₁) :=
      (continuous_id.prodMk hχ_c).continuousOn
    have hmem : ∀ u ∈ Icc 0 u₁, (u, incomingChar hn u₁ r₁ u) ∈ Ici 0 ×ˢ Ici 0 :=
      fun _ hu ↦ ⟨hu.1, incomingChar_nonneg hε₀ hε₁ hh hu.1 hu.2 hr₁⟩
    have hm := (continuousOn_metricQSecondDerivFormula hε₀ hε₁ hh).comp hmap hmem
    have hhn1 := ((isLinearizedStep_iff _ _ _).mp hstep).1.continuousOn.comp hmap hmem
    have havg := (continuousOn_radialAvg_slice hh).comp hmap hmem
    have hcp := (continuousOn_charCoeffP hε₀ hε₁ hh).comp hmap hmem
    have hrsl := (continuousOn_radialSlope hh).comp hmap hmem
    have hs1 : ContinuousOn (fun u ↦ linearizedStepSourceF1 hn hn1 u (incomingChar hn u₁ r₁ u))
        (Icc 0 u₁) :=
      (((continuousOn_const (c := (1 / 2 : ℝ))).mul hm).mul (hhn1.sub havg)).sub
        (hcp.mul hrsl) |>.congr fun _ _ ↦ by simp [linearizedStepSourceF1_def, uncurry]
    exact hs1.mul (continuousOn_exp_integral_charCoeffP hε₀ hε₁ hh (u₁ := u₁) hr₁ 2)
  let K_dom : ℝ := ((2 : ℝ) ^ (1 + ε) * estC4 ε x * x ^ 2 * (d + x + x ^ 3) /
      (estK ε x ^ (1 + ε) * (1 + u₁ + r₁) ^ (1 + ε))) *
    Real.exp ((estC2 ε x + estC1 ε / (2 * ε)) * x ^ 2)
  have hdom_c : ContinuousOn (fun u : ℝ ↦ K_dom * (1 + u) ^ (-(2 * ε + 1))) (Icc 0 u₁) :=
    continuousOn_const.mul ((continuous_const.add continuous_id).continuousOn.rpow_const
      fun s hs ↦ Or.inl (by dsimp; linarith [hs.1]))
  have hint_le : |∫ u in (0 : ℝ)..u₁, linearizedStepSourceF1 hn hn1 u (incomingChar hn u₁ r₁ u) *
      Real.exp (∫ θ in u..u₁, 2 * charCoeffP hn θ (incomingChar hn u₁ r₁ θ))| ≤
      K_dom * (1 / (2 * ε)) := by
    have hmono := (intervalIntegral.abs_integral_le_integral_abs hu₁).trans <|
      intervalIntegral.integral_mono_on hu₁ (hF1_c.abs.intervalIntegrable_of_Icc hu₁)
        (hdom_c.intervalIntegrable_of_Icc (μ := volume) hu₁) fun u (hu : u ∈ Icc 0 u₁) ↦ by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        have h1_div : 1 / (1 + u + incomingChar hn u₁ r₁ u) ^ (1 + ε) ≤
            (2 : ℝ) ^ (1 + ε) / (estK ε x ^ (1 + ε) * (1 + u₁ + r₁) ^ (1 + ε)) :=
          inv_rpow_incomingChar_le hε₀ hε₁ hh hx hu.1 hu.2 hr₁ (by linarith)
        have hχu := incomingChar_nonneg hε₀ hε₁ hh hu.1 hu.2 hr₁
        have hprod := mul_le_mul (hF1_bound u hu.1 hu.2) (hexp2 u hu.1 hu.2) (Real.exp_pos _).le
          (by have := hu.1; positivity)
        have h_eq : estC4 ε x * x ^ 2 * (d + x + x ^ 3) * Real.exp (estC2 ε x * x ^ 2) /
              ((1 + u) ^ (2 * ε + 1) * (1 + u + incomingChar hn u₁ r₁ u) ^ (1 + ε)) *
              Real.exp (estC1 ε * x ^ 2 / (2 * ε)) =
            (estC4 ε x * x ^ 2 * (d + x + x ^ 3)) *
              (1 / (1 + u + incomingChar hn u₁ r₁ u) ^ (1 + ε)) *
              Real.exp ((estC2 ε x + estC1 ε / (2 * ε)) * x ^ 2) * (1 + u) ^ (-(2 * ε + 1)) := by
          rw [Real.rpow_neg (by linarith [hu.1]), show (estC2 ε x + estC1 ε / (2 * ε)) * x ^ 2 =
            estC2 ε x * x ^ 2 + estC1 ε * x ^ 2 / (2 * ε) from by ring, Real.exp_add]
          ring
        refine hprod.trans ?_; rw [h_eq]
        have hstep1 := mul_le_mul_of_nonneg_left h1_div (by positivity : 0 ≤ estC4 ε x * x ^ 2 *
          (d + x + x ^ 3))
        have hstep2 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hstep1
            (Real.exp_pos ((estC2 ε x + estC1 ε / (2 * ε)) * x ^ 2)).le)
          (Real.rpow_nonneg (by linarith [hu.1] : 0 ≤ 1 + u) (-(2 * ε + 1)))
        exact hstep2.trans_eq (by dsimp [K_dom]; ring)
    rw [intervalIntegral.integral_const_mul] at hmono
    exact hmono.trans (mul_le_mul_of_nonneg_left
      (integral_one_add_rpow_neg_two_eps_sub_one_le hε₀ le_rfl hu₁) (by dsimp [K_dom]; positivity))
  have ht2 : (1 + u₁ + r₁) ^ (1 + ε) *
      |∫ u in (0 : ℝ)..u₁, linearizedStepSourceF1 hn hn1 u (incomingChar hn u₁ r₁ u) *
        Real.exp (∫ θ in u..u₁, 2 * charCoeffP hn θ (incomingChar hn u₁ r₁ θ))| ≤
      estC5 ε x * (x ^ 2 * (d + x + x ^ 3)) * Real.exp (estC5 ε x * x ^ 2) := by
    have hc4_c5 : (2 : ℝ) ^ ε * estC4 ε x / (ε * estK ε x ^ (1 + ε)) ≤ estC5 ε x := by
      rw [estC5_def]; exact le_max_right _ _
    have hexp_c5 : Real.exp ((estC2 ε x + estC1 ε / (2 * ε)) * x ^ 2) ≤
        Real.exp (estC5 ε x * x ^ 2) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (estC2_add_estC1_div_two_eps_le_estC5 hε₀ hε₁ x) (sq_nonneg x))
    have h2p : (2 : ℝ) ^ (1 + ε) = 2 * (2 : ℝ) ^ ε := by
      rw [Real.rpow_add two_pos, Real.rpow_one]
    have hrew : (1 + u₁ + r₁) ^ (1 + ε) * (K_dom * (1 / (2 * ε))) =
        ((2 : ℝ) ^ ε * estC4 ε x / (ε * estK ε x ^ (1 + ε))) * (x ^ 2 * (d + x + x ^ 3)) *
          Real.exp ((estC2 ε x + estC1 ε / (2 * ε)) * x ^ 2) := by
      dsimp [K_dom]; rw [h2p]
      field_simp [hε₀.ne', (Real.rpow_pos_of_pos hk (1 + ε)).ne', hus_p.ne']
    refine ((mul_le_mul_of_nonneg_left hint_le hus_p.le).trans_eq hrew).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_right hc4_c5 (by positivity)) hexp_c5
      (Real.exp_pos _).le (by positivity)
  calc (1 + u₁ + r₁) ^ (1 + ε) *
        |derivWithin h₀ (Ici 0) (incomingChar hn u₁ r₁ 0) *
          Real.exp (∫ θ in (0 : ℝ)..u₁, 2 * charCoeffP hn θ (incomingChar hn u₁ r₁ θ)) +
        ∫ u in (0 : ℝ)..u₁, linearizedStepSourceF1 hn hn1 u (incomingChar hn u₁ r₁ u) *
          Real.exp (∫ θ in u..u₁, 2 * charCoeffP hn θ (incomingChar hn u₁ r₁ θ))|
      ≤ (1 + u₁ + r₁) ^ (1 + ε) *
          (|derivWithin h₀ (Ici 0) (incomingChar hn u₁ r₁ 0) *
            Real.exp (∫ θ in (0 : ℝ)..u₁, 2 * charCoeffP hn θ (incomingChar hn u₁ r₁ θ))| +
          |∫ u in (0 : ℝ)..u₁, linearizedStepSourceF1 hn hn1 u (incomingChar hn u₁ r₁ u) *
            Real.exp (∫ θ in u..u₁, 2 * charCoeffP hn θ (incomingChar hn u₁ r₁ θ))|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) hus_p.le
    _ ≤ estC5 ε x * d * Real.exp (estC5 ε x * x ^ 2) +
          estC5 ε x * (x ^ 2 * (d + x + x ^ 3)) * Real.exp (estC5 ε x * x ^ 2) := by
        rw [mul_add]; exact add_le_add ht1 ht2
    _ = estC5 ε x * (d + x ^ 3) * (1 + x ^ 2) * Real.exp (estC5 ε x * x ^ 2) := by ring

/-- **Lemma 2.1 (`\label{l1}`)** of Liu–Zhang: weighted `C¹` estimate
`‖h_{n+1}‖_X ≤ C (d + x³)(2 + x²) exp(C x²)` for the linearized step `h_{n+1}` with
constant `C = estCMain ε x` independent of `n`. -/
theorem lemma_2_1 {ε d x : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h₀ : ℝ → ℝ} (hh₀ : ContDiffOn ℝ 1 h₀ (Ici 0))
    (hbdd₀ : BddAbove { v | ∃ r ≥ 0, v = initSlicePointwise ε h₀ 1 r })
    (hd : initScaleNorm ε h₀ 1 ≤ d)
    {hn hn1 : ℝ → ℝ → ℝ} (hh : InSpaceX ε hn) (hx : xNorm ε hn ≤ x)
    (hstep : IsLinearizedStep h₀ hn hn1) :
    InSpaceX ε hn1 ∧
      xNorm ε hn1 ≤ estCMain ε x * (d + x ^ 3) * (2 + x ^ 2) * Real.exp (estCMain ε x * x ^ 2) := by
  have hx0 : 0 ≤ x := (xNorm_nonneg ε hn).trans hx
  have hd0 : 0 ≤ d := (initScaleNorm_nonneg ε h₀ zero_le_one).trans hd
  have hpt : ∀ u ≥ 0, ∀ r ≥ 0, xPointwise ε hn1 u r ≤
      estCMain ε x * (d + x ^ 3) * (2 + x ^ 2) * Real.exp (estCMain ε x * x ^ 2) := by
    intro u hu r hr
    have hc2_c5 : estC2 ε x ≤ estC5 ε x := by
      have hc2 := (estC2_pos hε₀ hε₁ x).le
      rw [estC5_def]; exact (by linarith : estC2 ε x ≤ 2 * estC2 ε x).trans (le_max_left _ _)
    have hc5_M : estC5 ε x ≤ estCMain ε x / 2 := by
      rw [estCMain_def]; have := le_max_left (estC5 ε x) (estC2 ε x ^ 2); linarith
    have hc2_M : estC2 ε x ≤ estCMain ε x / 2 := hc2_c5.trans hc5_M
    have hM0 := (estCMain_pos hε₀ hε₁ x).le
    have hC_ge : estC5 ε x ≤ estCMain ε x := hc5_M.trans (by linarith)
    have hc2_ge : estC2 ε x ≤ estCMain ε x := hc2_c5.trans hC_ge
    have h1 := linearizedStep_yPointwise_le hε₀ hε₁ hh₀ hbdd₀ hd hh hx hstep hu hr
    have h2 := linearizedStep_deriv_r_le hε₀ hε₁ hh₀ hbdd₀ hd hh hx hstep hu hr
    have h1' : (1 + u + r) ^ ε * |hn1 u r| ≤
        (estCMain ε x / 2) * (d + x ^ 3) * (2 + x ^ 2) * Real.exp (estCMain ε x * x ^ 2) := by
      refine h1.trans ?_
      have h1x : 1 ≤ 2 + x ^ 2 := by nlinarith [sq_nonneg x]
      have hexp : Real.exp (estC2 ε x * x ^ 2) ≤ Real.exp (estCMain ε x * x ^ 2) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc2_ge (sq_nonneg x))
      calc estC2 ε x * (d + x ^ 3) * Real.exp (estC2 ε x * x ^ 2)
          = estC2 ε x * (d + x ^ 3) * 1 * Real.exp (estC2 ε x * x ^ 2) := by ring
        _ ≤ (estCMain ε x / 2) * (d + x ^ 3) * (2 + x ^ 2) *
              Real.exp (estCMain ε x * x ^ 2) := by gcongr
    have h2' : (1 + u + r) ^ (1 + ε) * |derivWithin (hn1 u) (Ici 0) r| ≤
        (estCMain ε x / 2) * (d + x ^ 3) * (2 + x ^ 2) * Real.exp (estCMain ε x * x ^ 2) := by
      refine h2.trans ?_
      have h12 : 1 + x ^ 2 ≤ 2 + x ^ 2 := by linarith
      have hexp : Real.exp (estC5 ε x * x ^ 2) ≤ Real.exp (estCMain ε x * x ^ 2) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hC_ge (sq_nonneg x))
      gcongr
    rw [xPointwise_def]
    linarith [show
      (estCMain ε x / 2) * (d + x ^ 3) * (2 + x ^ 2) * Real.exp (estCMain ε x * x ^ 2) +
        (estCMain ε x / 2) * (d + x ^ 3) * (2 + x ^ 2) * Real.exp (estCMain ε x * x ^ 2) =
      estCMain ε x * (d + x ^ 3) * (2 + x ^ 2) * Real.exp (estCMain ε x * x ^ 2) from by ring]
  have hbdd1 : BddAbove { v | ∃ u ≥ 0, ∃ r ≥ 0, v = xPointwise ε hn1 u r } :=
    ⟨estCMain ε x * (d + x ^ 3) * (2 + x ^ 2) * Real.exp (estCMain ε x * x ^ 2),
      fun _ ⟨u, hu, r, hr, hv⟩ ↦ hv ▸ hpt u hu r hr⟩
  refine ⟨⟨((isLinearizedStep_iff _ _ _).mp hstep).1, hbdd1⟩, ?_⟩
  refine csSup_le ⟨xPointwise ε hn1 0 0, 0, le_rfl, 0, le_rfl, rfl⟩ ?_
  rintro _ ⟨u, hu, r, hr, rfl⟩; exact hpt u hu r hr

/-- Uniform `x ≤ 1` specialization of `Lemma 2.1` using the `x`-independent constant
`estCMain ε 1`. -/
theorem lemma_2_1_of_le_one {ε d x : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h₀ : ℝ → ℝ} (hh₀ : ContDiffOn ℝ 1 h₀ (Ici 0))
    (hbdd₀ : BddAbove { v | ∃ r ≥ 0, v = initSlicePointwise ε h₀ 1 r })
    (hd : initScaleNorm ε h₀ 1 ≤ d)
    {hn hn1 : ℝ → ℝ → ℝ} (hh : InSpaceX ε hn) (hx : xNorm ε hn ≤ x) (hx1 : x ≤ 1)
    (hstep : IsLinearizedStep h₀ hn hn1) :
    InSpaceX ε hn1 ∧
      xNorm ε hn1 ≤ estCMain ε 1 * (d + x ^ 3) * (2 + x ^ 2) * Real.exp (estCMain ε 1 * x ^ 2) := by
  obtain ⟨hin, hle⟩ := lemma_2_1 hε₀ hε₁ hh₀ hbdd₀ hd hh hx hstep
  have hx0 : 0 ≤ x := (xNorm_nonneg ε hn).trans hx
  have hd0 : 0 ≤ d := (initScaleNorm_nonneg ε h₀ zero_le_one).trans hd
  have hC := estCMain_le_estCMain_one hε₀ hε₁ hx0 hx1
  refine ⟨hin, hle.trans ?_⟩
  have hM0 := (estCMain_pos hε₀ hε₁ x).le
  have hM1 := (estCMain_pos hε₀ hε₁ 1).le
  have hpos_fac : 0 ≤ estCMain ε 1 * (d + x ^ 3) * (2 + x ^ 2) := by positivity
  have hexp : Real.exp (estCMain ε x * x ^ 2) ≤ Real.exp (estCMain ε 1 * x ^ 2) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hC (sq_nonneg x))
  gcongr

end Papers.arxiv_2404_19493
