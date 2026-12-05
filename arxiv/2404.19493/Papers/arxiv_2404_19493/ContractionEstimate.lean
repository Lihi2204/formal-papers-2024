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

public import Papers.arxiv_2404_19493.MainEstimates
public import Papers.arxiv_2404_19493.MetricDifferenceEstimates
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Linearized Difference Contraction in Space $Y$ (`Lemma 3.1`)

Establishes the linearized difference transport equation `\eqref{3-1}`, source estimate
`\eqref{3-12}`, and the contraction inequality `‖h_{n+1} - h_n‖_Y ≤ F(x) ‖h_n - h_{n-1}‖_Y` with
`0 < F(x) < 1 / 2` (`Lemma 3.1`, `\label{l2}`) inside `Papers.«arxiv-2404.19493»`.

## Main declarations

- `diffSourceF2`, `diffSourceF2_def`, `linearizedStep_diff_eq`, `continuousOn_diffSourceF2`
- `abs_diffSourceF2_le`, `lemma_3_1_bound`, `lemma_3_1`

## Source correspondence

Formalizes Lemma `\ref{l2}` and `\eqref{3-1}`, `\eqref{3-8}`–`\eqref{3-12}` in Section 3 (lines
547–567 and 609–658) of Chuxiao Liu and Xiao Zhang, *Spherically symmetric Einstein-scalar-field
equations for slowly particle-like decaying null infinity*,
`sesf-lz241221-final.tex` (`arXiv:2404.19493v1`, `CC0 1.0`), under
standard Lean axioms.

-/

public section

namespace Papers.arxiv_2404_19493

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff Interval NNReal

/-! ### Difference transport equation and contraction (`Lemma 3.1`) -/

/-- Source term `f₂` in the linearized difference transport equation `\eqref{3-1}`. -/
noncomputable def diffSourceF2 (hn hnm1 : ℝ → ℝ → ℝ) (u r : ℝ) : ℝ :=
  ((metricQ hn u r - metricQ hnm1 u r) / 2) * derivWithin (hn u) (Ici 0) r -
    (divRadius (fun s ↦ metricG hn u s - metricQ hn u s) r / 2) *
      (radialAvg (hn u) r - radialAvg (hnm1 u) r) +
    (divRadius (fun s ↦ (metricG hn u s - metricQ hn u s) -
      (metricG hnm1 u s - metricQ hnm1 u s)) r / 2) * (hn u r - radialAvg (hnm1 u) r)

/-- Unconditional defining equation for `diffSourceF2`. -/
theorem diffSourceF2_def (hn hnm1 : ℝ → ℝ → ℝ) (u r : ℝ) :
    diffSourceF2 hn hnm1 u r =
      ((metricQ hn u r - metricQ hnm1 u r) / 2) * derivWithin (hn u) (Ici 0) r -
        (divRadius (fun s ↦ metricG hn u s - metricQ hn u s) r / 2) *
          (radialAvg (hn u) r - radialAvg (hnm1 u) r) +
        (divRadius (fun s ↦ (metricG hn u s - metricQ hn u s) -
          (metricG hnm1 u s - metricQ hnm1 u s)) r / 2) *
          (hn u r - radialAvg (hnm1 u) r) := by rw [diffSourceF2]

/-- Exact linearized difference transport equation `\eqref{3-1}` for `h_{n+1} - h_n`. -/
theorem linearizedStep_diff_eq {h₀ : ℝ → ℝ} {hnm1 hn hn1 : ℝ → ℝ → ℝ}
    (hstep1 : IsLinearizedStep h₀ hnm1 hn) (hstep2 : IsLinearizedStep h₀ hn hn1)
    {u r : ℝ} (hu : 0 ≤ u) (hr : 0 ≤ r) :
    incomingDeriv (metricQ hn) (hn1 - hn) u r -
      (divRadius (fun s ↦ metricG hn u s - metricQ hn u s) r / 2) * (hn1 - hn) u r =
      diffSourceF2 hn hnm1 u r := by
  rw [isLinearizedStep_iff] at hstep1 hstep2
  have hpde1 := hstep1.2.2 u hu r hr; have hpde2 := hstep2.2.2 u hu r hr
  have hdu : derivWithin (fun u' ↦ (hn1 - hn) u' r) (Ici 0) u =
      derivWithin (fun u' ↦ hn1 u' r) (Ici 0) u - derivWithin (fun u' ↦ hn u' r) (Ici 0) u :=
    derivWithin_sub
      ((hstep2.1.comp ((contDiff_id.prodMk contDiff_const).of_le le_top).contDiffOn
        fun _ hu' ↦ ⟨hu', hr⟩).differentiableOn one_ne_zero u hu)
      ((hstep1.1.comp ((contDiff_id.prodMk contDiff_const).of_le le_top).contDiffOn
        fun _ hu' ↦ ⟨hu', hr⟩).differentiableOn one_ne_zero u hu)
  have hdr : derivWithin ((hn1 - hn) u) (Ici 0) r =
      derivWithin (hn1 u) (Ici 0) r - derivWithin (hn u) (Ici 0) r :=
    derivWithin_sub
      ((hstep2.1.comp ((contDiff_const.prodMk contDiff_id).of_le le_top).contDiffOn
        fun _ hr' ↦ ⟨hu, hr'⟩).differentiableOn one_ne_zero r hr)
      ((hstep1.1.comp ((contDiff_const.prodMk contDiff_id).of_le le_top).contDiffOn
        fun _ hr' ↦ ⟨hu, hr'⟩).differentiableOn one_ne_zero r hr)
  have hdiv_sub : divRadius (fun s ↦ (metricG hn u s - metricQ hn u s) -
      (metricG hnm1 u s - metricQ hnm1 u s)) r =
      divRadius (fun s ↦ metricG hn u s - metricQ hn u s) r -
        divRadius (fun s ↦ metricG hnm1 u s - metricQ hnm1 u s) r := by
    by_cases hr0 : r = 0 <;> simp [divRadius_def, hr0, sub_div]
  rw [incomingDeriv_def] at hpde1 hpde2 ⊢
  rw [hdu, hdr, diffSourceF2_def, hdiv_sub]
  simp only [Pi.sub_apply]; linarith

private lemma continuousOn_metricQ_prod {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) :
    ContinuousOn (uncurry (metricQ h)) (Ici 0 ×ˢ Ici 0) := by
  refine (continuousOn_unit_param_integral (fun p t ↦ metricG h p.1 (t * p.2))
    ((continuousOn_metricG hε₀ hε₁ hh).comp continuousOn_scale_prod
      fun _ hq ↦ ⟨hq.1.1, mul_nonneg hq.2.1 hq.1.2⟩)).congr fun p (hp : p ∈ Ici 0 ×ˢ Ici 0) ↦ ?_
  have hg_c : ContinuousOn (metricG h p.1) (Icc 0 p.2) :=
    (continuousOn_metricG hε₀ hε₁ hh).comp
      (continuous_const.prodMk continuous_id).continuousOn fun _ hs ↦ ⟨hp.1, hs.1⟩
  exact radialAvg_eq_integral_unit_of_nonneg hp.2 hg_c

/-- Joint continuity of the difference source `diffSourceF2 hn hnm1` on `[0, ∞) × [0, ∞)` when
`hnm1, hn ∈ InSpaceX ε`. -/
theorem continuousOn_diffSourceF2 {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {hn hnm1 : ℝ → ℝ → ℝ} (hhnm1 : InSpaceX ε hnm1) (hhn : InSpaceX ε hn) :
    ContinuousOn (uncurry (diffSourceF2 hn hnm1)) (Ici 0 ×ˢ Ici 0) := by
  have hq_n := continuousOn_metricQ_prod hε₀ hε₁ hhn
  have hq_nm1 := continuousOn_metricQ_prod hε₀ hε₁ hhnm1
  have hcp_n := continuousOn_charCoeffP hε₀ hε₁ hhn
  have hcp_nm1 := continuousOn_charCoeffP hε₀ hε₁ hhnm1
  have havg_n := continuousOn_radialAvg_slice hhn
  have havg_nm1 := continuousOn_radialAvg_slice hhnm1
  have hdr_n := continuousOn_derivWithin_slice hhn
  have ht1 : ContinuousOn (fun p : ℝ × ℝ ↦
      ((metricQ hn p.1 p.2 - metricQ hnm1 p.1 p.2) / 2) * derivWithin (hn p.1) (Ici 0) p.2)
      (Ici 0 ×ˢ Ici 0) :=
    ((hq_n.sub hq_nm1).div_const 2).mul hdr_n
  have ht2 : ContinuousOn (fun p : ℝ × ℝ ↦
      charCoeffP hn p.1 p.2 * (radialAvg (hn p.1) p.2 - radialAvg (hnm1 p.1) p.2))
      (Ici 0 ×ˢ Ici 0) :=
    hcp_n.mul (havg_n.sub havg_nm1)
  have ht3 : ContinuousOn (fun p : ℝ × ℝ ↦
      (charCoeffP hn p.1 p.2 - charCoeffP hnm1 p.1 p.2) * (hn p.1 p.2 - radialAvg (hnm1 p.1) p.2))
      (Ici 0 ×ˢ Ici 0) :=
    (hcp_n.sub hcp_nm1).mul (hhn.1.continuousOn.sub havg_nm1)
  have hdiv_sub : ∀ p : ℝ × ℝ,
      divRadius (fun s ↦ (metricG hn p.1 s - metricQ hn p.1 s) -
        (metricG hnm1 p.1 s - metricQ hnm1 p.1 s)) p.2 / 2 =
      divRadius (fun s ↦ metricG hn p.1 s - metricQ hn p.1 s) p.2 / 2 -
        divRadius (fun s ↦ metricG hnm1 p.1 s - metricQ hnm1 p.1 s) p.2 / 2 := by
    intro p; by_cases hr0 : p.2 = 0 <;> simp [divRadius_def, hr0, sub_div]
  refine ((ht1.sub ht2).add ht3).congr fun p _ ↦ ?_
  change diffSourceF2 hn hnm1 p.1 p.2 = _
  simp only [diffSourceF2_def, Pi.sub_apply, Pi.add_apply, charCoeffP_def, hdiv_sub p]

/-- Pointwise decay bound `\eqref{3-12}` for the difference source `diffSourceF2`. -/
theorem abs_diffSourceF2_le {ε x : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {hn hnm1 : ℝ → ℝ → ℝ} (hhnm1 : InSpaceX ε hnm1) (hhn : InSpaceX ε hn)
    (hxnm1 : xNorm ε hnm1 ≤ x) (hxn : xNorm ε hn ≤ x)
    {u r : ℝ} (hu : 0 ≤ u) (hr : 0 ≤ r) :
    |diffSourceF2 hn hnm1 u r| ≤
      diffConstC8 ε * (x * (x + x ^ 3)) * yNorm ε (hn - hnm1) /
        ((1 + u) ^ (2 * ε + 1) * (1 + u + r) ^ ε) := by
  have hx0 : 0 ≤ x := (xNorm_nonneg ε hn).trans hxn; have h1e : 0 < 1 - ε := sub_pos.mpr hε₁
  have hyn0 := yNorm_nonneg ε (hn - hnm1)
  have hu_pos : 0 < 1 + u := by linarith
  have hur_pos : 0 < 1 + u + r := by linarith
  have hc0 := (diffConstC_pos hε₀ hε₁).le; have hc1 := (diffConstC1_pos hε₀ hε₁).le
  have hc7 := (diffConstC7_pos hε₀ hε₁).le
  have hx2_le : x ^ 2 ≤ x * (x + x ^ 3) := by nlinarith [pow_nonneg hx0 4]
  have hdr_n : |derivWithin (hn u) (Ici 0) r| ≤ x / (1 + u + r) ^ (1 + ε) :=
    (abs_derivWithin_le_of_inSpaceX hhn hu hr).trans (by gcongr)
  have ht1 : |((metricQ hn u r - metricQ hnm1 u r) / 2) * derivWithin (hn u) (Ici 0) r| ≤
      (8 * Real.pi * diffConstC ε / (ε * (1 - ε))) * x ^ 2 * yNorm ε (hn - hnm1) /
        ((1 + u) ^ (2 * ε + 1) * (1 + u + r) ^ ε) := by
    rw [abs_mul, abs_div, show |(2 : ℝ)| = 2 from abs_of_pos two_pos]
    have hmul := mul_le_mul (div_le_div_of_nonneg_right
      (abs_metricQ_sub_le hε₀ hε₁ hhnm1 hhn hxnm1 hxn hu hr) zero_le_two)
      hdr_n (abs_nonneg _) (by positivity)
    have hden : (1 + u) ^ (2 * ε + 1) * (1 + u + r) ^ ε ≤
        (1 + u) ^ (2 * ε) * (1 + u + r) ^ (1 + ε) := by
      rw [Real.rpow_add hu_pos, Real.rpow_one, Real.rpow_add hur_pos, Real.rpow_one]
      have : 0 ≤ (1 + u) ^ (2 * ε) * (1 + u + r) ^ ε := by positivity
      nlinarith
    refine (hmul.trans_eq ?_).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
    field_simp [hε₀.ne', h1e.ne', (Real.rpow_pos_of_pos hu_pos _).ne',
      (Real.rpow_pos_of_pos hur_pos _).ne']; ring
  have hdiv_gq : |divRadius (fun s ↦ metricG hn u s - metricQ hn u s) r / 2| ≤
      (diffConstC1 ε / 2) * x ^ 2 / (1 + u) ^ (2 * ε + 1) := by
    have hnn : 0 ≤ metricG hn u r - metricQ hn u r := sub_nonneg.mpr
      (metricQ_le_metricG (integrableOn_metricIntegrand_of_inSpaceX hε₀ hε₁ hhn hu) hr)
    have hgq_b : metricG hn u r - metricQ hn u r ≤ diffConstC1 ε * x ^ 2 * r /
        (1 + u) ^ (2 * ε + 1) := by
      have h0 := metricG_sub_metricQ_le hε₀ hε₁ hhn hu hr
      rw [← diffConstC1_eq_estC1] at h0
      have hxsq : xNorm ε hn ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (xNorm_nonneg ε hn) hxn 2
      exact h0.trans (by gcongr)
    rcases eq_or_lt_of_le hr with rfl | hr_pos
    · rw [divRadius_zero, zero_div, abs_zero]; positivity
    · rw [divRadius_of_ne_zero hr_pos.ne', abs_div, abs_div,
        show |(2 : ℝ)| = 2 from abs_of_pos two_pos, abs_of_pos hr_pos, abs_of_nonneg hnn]
      exact ((div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hgq_b hr_pos.le) zero_le_two
        ).trans_eq (by field_simp [hr_pos.ne']))
  have ht2 : |(divRadius (fun s ↦ metricG hn u s - metricQ hn u s) r / 2) *
      (radialAvg (hn u) r - radialAvg (hnm1 u) r)| ≤
      (diffConstC1 ε / (1 - ε)) * x ^ 2 * yNorm ε (hn - hnm1) /
        ((1 + u) ^ (2 * ε + 1) * (1 + u + r) ^ ε) := by
    rw [abs_mul]
    have hmul : _ ≤ (diffConstC1 ε / 2) * x ^ 2 * yNorm ε (hn - hnm1) /
        ((1 + u) ^ (2 * ε + 1) * (1 - ε) * (1 + u + r) ^ ε) :=
      (mul_le_mul hdiv_gq (abs_radialAvg_sub_le_of_inSpaceY hε₀ hε₁ hhn.1.continuousOn
        hhnm1.1.continuousOn (inSpaceY_sub hhn.inSpaceY hhnm1.inSpaceY) hu hr) (abs_nonneg _)
        (by positivity)).trans_eq (by
          field_simp [h1e.ne', (Real.rpow_pos_of_pos hu_pos _).ne',
            (Real.rpow_pos_of_pos hur_pos _).ne'])
    have hhalf : diffConstC1 ε / 2 ≤ diffConstC1 ε := by linarith
    calc |divRadius (fun s ↦ metricG hn u s - metricQ hn u s) r / 2| *
          |radialAvg (hn u) r - radialAvg (hnm1 u) r|
        ≤ (diffConstC1 ε / 2) * x ^ 2 * yNorm ε (hn - hnm1) /
            ((1 + u) ^ (2 * ε + 1) * (1 - ε) * (1 + u + r) ^ ε) := hmul
      _ ≤ diffConstC1 ε * x ^ 2 * yNorm ε (hn - hnm1) /
            ((1 + u) ^ (2 * ε + 1) * (1 - ε) * (1 + u + r) ^ ε) := by gcongr
      _ = (diffConstC1 ε / (1 - ε)) * x ^ 2 * yNorm ε (hn - hnm1) /
            ((1 + u) ^ (2 * ε + 1) * (1 + u + r) ^ ε) := by
          field_simp [h1e.ne', (Real.rpow_pos_of_pos hu_pos _).ne',
            (Real.rpow_pos_of_pos hur_pos _).ne']
  have hhn_bar : |hn u r - radialAvg (hnm1 u) r| ≤ 2 * x / ((1 - ε) * (1 + u + r) ^ ε) := by
    have h1 : |hn u r| ≤ x / ((1 - ε) * (1 + u + r) ^ ε) :=
      ((abs_apply_le_of_inSpaceX hhn hu hr).trans (by gcongr)).trans <|
        div_le_div_of_nonneg_left hx0 (mul_pos h1e (Real.rpow_pos_of_pos hur_pos _))
          (mul_le_of_le_one_left (Real.rpow_nonneg hur_pos.le ε) (by linarith))
    have h2 : |radialAvg (hnm1 u) r| ≤ x / ((1 - ε) * (1 + u + r) ^ ε) :=
      (abs_radialAvg_le_of_inSpaceX hε₀ hε₁ hhnm1 hu hr).trans (by gcongr)
    exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
  have ht3 : |(divRadius (fun s ↦ (metricG hn u s - metricQ hn u s) -
        (metricG hnm1 u s - metricQ hnm1 u s)) r / 2) * (hn u r - radialAvg (hnm1 u) r)| ≤
      (4 * diffConstC7 ε / (1 - ε)) * (x * (x + x ^ 3)) * yNorm ε (hn - hnm1) /
        ((1 + u) ^ (2 * ε + 1) * (1 + u + r) ^ ε) := by
    rw [abs_mul, abs_div, show |(2 : ℝ)| = 2 from abs_of_pos two_pos]
    refine (mul_le_mul
      (abs_divRadius_metricG_sub_metricQ_diff_le hε₀ hε₁ hhnm1 hhn hxnm1 hxn hu hr)
      hhn_bar (abs_nonneg _) (by positivity)).trans_eq ?_
    field_simp [h1e.ne', (Real.rpow_pos_of_pos hu_pos _).ne',
      (Real.rpow_pos_of_pos hur_pos _).ne']; ring
  rw [diffSourceF2_def, diffConstC8_def]
  have ht1' : _ ≤ (8 * Real.pi * diffConstC ε / (ε * (1 - ε))) * (x * (x + x ^ 3)) *
      yNorm ε (hn - hnm1) / ((1 + u) ^ (2 * ε + 1) * (1 + u + r) ^ ε) := ht1.trans (by gcongr)
  have ht2' : _ ≤ (diffConstC1 ε / (1 - ε)) * (x * (x + x ^ 3)) * yNorm ε (hn - hnm1) /
      ((1 + u) ^ (2 * ε + 1) * (1 + u + r) ^ ε) := ht2.trans (by gcongr)
  refine (abs_add_le _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add ht1' ht2'))
    ht3).trans_eq ?_); ring

/-- Contraction bound `‖h_{n+1} - h_n‖_Y ≤ contractionFactor ε x * ‖h_n - h_{n-1}‖_Y`
for any `x ≥ max ‖h_{n-1}‖_X ‖h_n‖_X`. -/
theorem lemma_3_1_bound {ε x : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) {h₀ : ℝ → ℝ}
    {hnm1 hn hn1 : ℝ → ℝ → ℝ} (hhnm1 : InSpaceX ε hnm1) (hhn : InSpaceX ε hn)
    (hxnm1 : xNorm ε hnm1 ≤ x) (hxn : xNorm ε hn ≤ x)
    (hstep1 : IsLinearizedStep h₀ hnm1 hn) (hstep2 : IsLinearizedStep h₀ hn hn1) :
    InSpaceY ε (hn1 - hn) ∧
      yNorm ε (hn1 - hn) ≤ contractionFactor ε x * yNorm ε (hn - hnm1) := by
  have hx0 : 0 ≤ x := (xNorm_nonneg ε hn).trans hxn
  have hyn0 := yNorm_nonneg ε (hn - hnm1)
  have hc8 := (diffConstC8_pos hε₀ hε₁).le
  have hk := diffConstK_pos ε x
  have hsep_nn : 0 ≤ charSepConst ε x := zero_le_one.trans (one_le_charSepConst hε₀ hε₁ x)
  have hF_nn : 0 ≤ contractionFactor ε x * yNorm ε (hn - hnm1) := by
    rw [contractionFactor_def]; positivity
  have hdiff_c1 : ContDiffOn ℝ 1 (uncurry (hn1 - hn)) (Ici 0 ×ˢ Ici 0) :=
    (hstep2.1.sub hstep1.1).congr fun _ _ ↦ rfl
  have hpt : ∀ u₁ ≥ 0, ∀ r₁ ≥ 0, yPointwise ε (hn1 - hn) u₁ r₁ ≤
      contractionFactor ε x * yNorm ε (hn - hnm1) := fun u₁ hu₁ r₁ hr₁ ↦ by
    have hus : 0 < 1 + u₁ + r₁ := by linarith
    have hus_p := Real.rpow_pos_of_pos hus ε
    have hsol_eq := transport_eq_char_integral hε₀ hε₁ hhn hdiff_c1
      (continuousOn_diffSourceF2 hε₀ hε₁ hhnm1 hhn)
      (fun u hu r hr ↦ by
        rw [charCoeffP_def]
        exact linearizedStep_diff_eq hstep1 hstep2 hu hr) hu₁ hr₁
    have h0_eq : (hn1 - hn) 0 (incomingChar hn u₁ r₁ 0) = 0 := by
      have hχ0 := incomingChar_nonneg hε₀ hε₁ hhn le_rfl hu₁ hr₁
      simp [Pi.sub_apply, hstep1.2.1 _ hχ0, hstep2.2.1 _ hχ0]
    rw [h0_eq, zero_mul, zero_add] at hsol_eq
    have hχ_c : Continuous (fun u ↦ incomingChar hn u₁ r₁ u) :=
      continuous_incomingChar_comp hε₀ hε₁ hhn continuous_const continuous_const continuous_id
    have hS_c : ContinuousOn (fun u ↦ diffSourceF2 hn hnm1 u (incomingChar hn u₁ r₁ u) *
        Real.exp (∫ θ in u..u₁, charCoeffP hn θ (incomingChar hn u₁ r₁ θ))) (Icc 0 u₁) :=
      ((continuousOn_diffSourceF2 hε₀ hε₁ hhnm1 hhn).comp
        (continuous_id.prodMk hχ_c).continuousOn fun u (hu : u ∈ Icc 0 u₁) ↦
          ⟨hu.1, incomingChar_nonneg hε₀ hε₁ hhn hu.1 hu.2 hr₁⟩).mul
        (continuousOn_exp_integral_charCoeffP hε₀ hε₁ hhn (u₁ := u₁) hr₁ 1 |>.congr
          fun _ _ ↦ by simp)
    let K_dom : ℝ := (2 : ℝ) ^ ε * diffConstC8 ε * (x * (x + x ^ 3)) * yNorm ε (hn - hnm1) *
      charSepConst ε x / (diffConstK ε x ^ ε * (1 + u₁ + r₁) ^ ε)
    have hdom_c : ContinuousOn (fun u : ℝ ↦ K_dom * (1 + u) ^ (-(2 * ε + 1))) (Icc 0 u₁) :=
      continuousOn_const.mul ((continuous_const.add continuous_id).continuousOn.rpow_const
        fun s hs ↦ Or.inl (by dsimp; linarith [hs.1]))
    have hint_le : |∫ u in (0 : ℝ)..u₁, diffSourceF2 hn hnm1 u (incomingChar hn u₁ r₁ u) *
        Real.exp (∫ θ in u..u₁, charCoeffP hn θ (incomingChar hn u₁ r₁ θ))| ≤
        K_dom * (1 / (2 * ε)) := by
      have hmono := (intervalIntegral.abs_integral_le_integral_abs hu₁).trans <|
        intervalIntegral.integral_mono_on hu₁ (hS_c.abs.intervalIntegrable_of_Icc hu₁)
          (hdom_c.intervalIntegrable_of_Icc (μ := volume) hu₁) fun u (hu : u ∈ Icc 0 u₁) ↦ by
          have hχu := incomingChar_nonneg hε₀ hε₁ hhn hu.1 hu.2 hr₁
          have hχ_p := Real.rpow_pos_of_pos
            (by linarith [hu.1, hχu] : 0 < 1 + u + incomingChar hn u₁ r₁ u) ε
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          have hpow := one_add_rpow_div_incomingChar_le hε₀ hε₁ hhn hxn hu.1 hu.2 hr₁ hε₀.le
          rw [← diffConstK_eq_estK] at hpow
          have h1_div : 1 / (1 + u + incomingChar hn u₁ r₁ u) ^ ε ≤
              (2 : ℝ) ^ ε / (diffConstK ε x ^ ε * (1 + u₁ + r₁) ^ ε) := by
            rw [div_le_div_iff₀ hχ_p (mul_pos (Real.rpow_pos_of_pos hk ε) hus_p)]
            rw [div_le_div_iff₀ hχ_p (Real.rpow_pos_of_pos hk ε)] at hpow
            linarith
          have hexp : Real.exp (∫ θ in u..u₁, charCoeffP hn θ (incomingChar hn u₁ r₁ θ)) ≤
              charSepConst ε x := by
            have he0 := exp_integral_charCoeffP_le hε₀ hε₁ hhn hxn hu.1 hu.2 hr₁
            rwa [← diffConstC1_eq_estC1, ← charSepConst_def] at he0
          have hprod := mul_le_mul (abs_diffSourceF2_le hε₀ hε₁ hhnm1 hhn hxnm1 hxn hu.1 hχu) hexp
            (Real.exp_pos _).le (div_nonneg (by positivity)
              (mul_nonneg (Real.rpow_nonneg (by linarith [hu.1]) _) hχ_p.le))
          have h_eq : diffConstC8 ε * (x * (x + x ^ 3)) * yNorm ε (hn - hnm1) /
                ((1 + u) ^ (2 * ε + 1) * (1 + u + incomingChar hn u₁ r₁ u) ^ ε) *
                charSepConst ε x =
              diffConstC8 ε * (x * (x + x ^ 3)) * yNorm ε (hn - hnm1) *
                (1 / (1 + u + incomingChar hn u₁ r₁ u) ^ ε) * charSepConst ε x *
                (1 + u) ^ (-(2 * ε + 1)) := by
            rw [Real.rpow_neg (by linarith [hu.1])]
            field_simp [(Real.rpow_pos_of_pos (by linarith [hu.1] : 0 < 1 + u) (2 * ε + 1)).ne',
              hχ_p.ne']
          refine hprod.trans ?_; rw [h_eq]
          have h1 := mul_le_mul_of_nonneg_left h1_div
            (by positivity : 0 ≤ diffConstC8 ε * (x * (x + x ^ 3)) * yNorm ε (hn - hnm1))
          have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hsep_nn)
            (Real.rpow_nonneg (by linarith [hu.1] : 0 ≤ 1 + u) (-(2 * ε + 1)))
          exact h2.trans_eq (by dsimp [K_dom]; ring)
      rw [intervalIntegral.integral_const_mul] at hmono
      exact hmono.trans (mul_le_mul_of_nonneg_left
        (integral_one_add_rpow_neg_two_eps_sub_one_le hε₀ le_rfl hu₁)
        (by dsimp [K_dom]; positivity))
    rw [yPointwise_def, hsol_eq]
    refine (mul_le_mul_of_nonneg_left hint_le hus_p.le).trans_eq ?_
    dsimp [K_dom]; rw [contractionFactor_def]
    field_simp [hε₀.ne', (Real.rpow_pos_of_pos hk ε).ne', hus_p.ne']
  refine ⟨⟨hdiff_c1.continuousOn,
    ⟨contractionFactor ε x * yNorm ε (hn - hnm1), fun _ ⟨u, hu, r, hr, hv⟩ ↦
      hv ▸ hpt u hu r hr⟩⟩, ?_⟩
  refine csSup_le ⟨yPointwise ε (hn1 - hn) 0 0, 0, le_rfl, 0, le_rfl, rfl⟩ ?_
  rintro _ ⟨u, hu, r, hr, rfl⟩; exact hpt u hu r hr

/-- **Lemma 3.1 (`\label{l2}`)** of Liu–Zhang: for `0 < x < xTilde ε` with `‖h_{n-1}‖_X ≤ x` and
`‖h_n‖_X ≤ x`, the contraction factor `F = contractionFactor ε x` satisfies `0 < F < 1 / 2` and
`‖h_{n+1} - h_n‖_Y ≤ F * ‖h_n - h_{n-1}‖_Y`. -/
theorem lemma_3_1 {ε x : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) (hx₀ : 0 < x) (hx_lt : x < xTilde ε)
    {h₀ : ℝ → ℝ} {hnm1 hn hn1 : ℝ → ℝ → ℝ} (hhnm1 : InSpaceX ε hnm1) (hhn : InSpaceX ε hn)
    (hxnm1 : xNorm ε hnm1 ≤ x) (hxn : xNorm ε hn ≤ x)
    (hstep1 : IsLinearizedStep h₀ hnm1 hn) (hstep2 : IsLinearizedStep h₀ hn hn1) :
    0 < contractionFactor ε x ∧ contractionFactor ε x < 1 / 2 ∧
      InSpaceY ε (hn1 - hn) ∧
      yNorm ε (hn1 - hn) ≤ contractionFactor ε x * yNorm ε (hn - hnm1) := by
  obtain ⟨hF₀, hF_half⟩ := contractionFactor_mem_Ioo_of_mem_Ioo_xTilde hε₀ hε₁ ⟨hx₀, hx_lt⟩
  obtain ⟨hY, hbd⟩ := lemma_3_1_bound hε₀ hε₁ hhnm1 hhn hxnm1 hxn hstep1 hstep2
  exact ⟨hF₀, hF_half, hY, hbd⟩

end Papers.arxiv_2404_19493
