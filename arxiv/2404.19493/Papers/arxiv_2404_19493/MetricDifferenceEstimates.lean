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

public import Papers.arxiv_2404_19493.ContractionConstants
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Metric and Radial Average Difference Estimates in Space $Y$

Establishes the weighted $Y$-norm difference estimates `\eqref{3-3}`–`\eqref{3-7}` and `(621)` for
`radialAvg`, `metricG`, and `metricQ` across consecutive iterates in `InSpaceX ε`, inside
`Papers.«arxiv-2404.19493»`.

## Main declarations

- `inSpaceY_sub`, `abs_radialAvg_sub_le_of_inSpaceY`, `abs_sub_radialAvg_diff_le`
- `abs_sq_sub_radialAvg_diff_le_two_regime`, `abs_sq_sub_radialAvg_diff_le`
- `integrableOn_and_integral_Ioi_one_add_rpow`, `abs_metricG_sub_le`, `abs_metricQ_sub_le`
- `abs_divRadius_metricG_sub_metricQ_diff_le`, `abs_metricG_sub_metricQ_diff_le`

## Source correspondence

Formalizes lines 568–628 (`\eqref{3-3}`–`\eqref{3-7}` and `(621)`) of Chuxiao Liu and Xiao Zhang,
*Spherically symmetric Einstein-scalar-field equations for slowly particle-like decaying null
infinity*, `sesf-lz241221-final.tex` (`arXiv:2404.19493v1`,
`CC0 1.0`), under standard Lean axioms.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2404_19493

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff Interval NNReal

/-! ### Difference estimates in space $Y$ (`\eqref{3-3}`–`\eqref{3-7}` and `(621)`) -/

/-- The weighted continuous space `InSpaceY ε` is closed under pointwise subtraction. -/
theorem inSpaceY_sub {ε : ℝ} {h₁ h₂ : ℝ → ℝ → ℝ}
    (hh₁ : InSpaceY ε h₁) (hh₂ : InSpaceY ε h₂) : InSpaceY ε (h₁ - h₂) := by
  rw [inSpaceY_iff] at hh₁ hh₂ ⊢
  obtain ⟨M₁, hM₁⟩ := hh₁.2; obtain ⟨M₂, hM₂⟩ := hh₂.2
  refine ⟨hh₁.1.sub hh₂.1, ⟨M₁ + M₂, ?_⟩⟩
  rintro _ ⟨u, hu, r, hr, rfl⟩
  have htri : yPointwise ε (h₁ - h₂) u r ≤ yPointwise ε h₁ u r + yPointwise ε h₂ u r := by
    simp only [yPointwise_def, Pi.sub_apply, ← mul_add]
    exact mul_le_mul_of_nonneg_left (abs_sub _ _) (Real.rpow_nonneg (by linarith) _)
  exact htri.trans (add_le_add (hM₁ ⟨u, hu, r, hr, rfl⟩) (hM₂ ⟨u, hu, r, hr, rfl⟩))

/-- Radial average difference bound in space `Y`:
`|\bar h_n(u, r) - \bar h_{n-1}(u, r)| ≤ ‖h_n - h_{n-1}‖_Y / ((1 - ε) * (1 + u + r)^ε)`. -/
theorem abs_radialAvg_sub_le_of_inSpaceY {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {hn hnm1 : ℝ → ℝ → ℝ} (hhn : ContinuousOn (uncurry hn) (Ici 0 ×ˢ Ici 0))
    (hhnm1 : ContinuousOn (uncurry hnm1) (Ici 0 ×ˢ Ici 0))
    (hdiff : InSpaceY ε (hn - hnm1)) {u r : ℝ} (hu : 0 ≤ u) (hr : 0 ≤ r) :
    |radialAvg (hn u) r - radialAvg (hnm1 u) r| ≤
      yNorm ε (hn - hnm1) / ((1 - ε) * (1 + u + r) ^ ε) := by
  have hcn : ContinuousOn (hn u) (Icc 0 r) :=
    hhn.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hs ↦ ⟨hu, hs.1⟩
  have hcnm1 : ContinuousOn (hnm1 u) (Icc 0 r) :=
    hhnm1.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hs ↦ ⟨hu, hs.1⟩
  rw [← radialAvg_sub (hcn.intervalIntegrable_of_Icc hr) (hcnm1.intervalIntegrable_of_Icc hr)]
  exact abs_radialAvg_le_of_inSpaceY hε₀ hε₁ hdiff hu hr

/-- Difference bound `\eqref{3-3}` for `|(h_n - \bar h_n) - (h_{n-1} - \bar h_{n-1})|`. -/
theorem abs_sub_radialAvg_diff_le {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {hn hnm1 : ℝ → ℝ → ℝ} (hhn : ContinuousOn (uncurry hn) (Ici 0 ×ˢ Ici 0))
    (hhnm1 : ContinuousOn (uncurry hnm1) (Ici 0 ×ˢ Ici 0))
    (hdiff : InSpaceY ε (hn - hnm1)) {u r : ℝ} (hu : 0 ≤ u) (hr : 0 ≤ r) :
    |(hn u r - radialAvg (hn u) r) - (hnm1 u r - radialAvg (hnm1 u) r)| ≤
      2 * yNorm ε (hn - hnm1) / ((1 - ε) * (1 + u + r) ^ ε) := by
  have h1e : 0 < 1 - ε := sub_pos.mpr hε₁
  have hur_pos : 0 < (1 + u + r) ^ ε := Real.rpow_pos_of_pos (by linarith) ε
  have h1 := abs_apply_le_of_inSpaceY hdiff hu hr; simp only [Pi.sub_apply] at h1
  have h2 := abs_radialAvg_sub_le_of_inSpaceY hε₀ hε₁ hhn hhnm1 hdiff hu hr
  have htri : |(hn u r - radialAvg (hn u) r) - (hnm1 u r - radialAvg (hnm1 u) r)| ≤
      |hn u r - hnm1 u r| + |radialAvg (hn u) r - radialAvg (hnm1 u) r| := by
    rw [show (hn u r - radialAvg (hn u) r) - (hnm1 u r - radialAvg (hnm1 u) r) =
      (hn u r - hnm1 u r) - (radialAvg (hn u) r - radialAvg (hnm1 u) r) from by ring]
    exact abs_sub _ _
  have h1' : yNorm ε (hn - hnm1) / (1 + u + r) ^ ε ≤
      yNorm ε (hn - hnm1) / ((1 - ε) * (1 + u + r) ^ ε) := by
    rw [div_le_div_iff₀ hur_pos (mul_pos h1e hur_pos)]
    nlinarith [mul_nonneg (yNorm_nonneg ε (hn - hnm1)) hur_pos.le]
  linarith [show yNorm ε (hn - hnm1) / ((1 - ε) * (1 + u + r) ^ ε) +
    yNorm ε (hn - hnm1) / ((1 - ε) * (1 + u + r) ^ ε) =
    2 * yNorm ε (hn - hnm1) / ((1 - ε) * (1 + u + r) ^ ε) from by ring]

private lemma sq_sub_radialAvg_diff_mul_bound {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {hn hnm1 : ℝ → ℝ → ℝ} (hhnm1 : InSpaceX ε hnm1) (hhn : InSpaceX ε hn)
    {u r B : ℝ} (hu : 0 ≤ u) (hr : 0 ≤ r)
    (hnB : |hn u r - radialAvg (hn u) r| ≤ B) (hnmB : |hnm1 u r - radialAvg (hnm1 u) r| ≤ B) :
    |(hn u r - radialAvg (hn u) r) ^ 2 - (hnm1 u r - radialAvg (hnm1 u) r) ^ 2| ≤
      2 * yNorm ε (hn - hnm1) / ((1 - ε) * (1 + u + r) ^ ε) * (2 * B) := by
  have hsub := abs_sub_radialAvg_diff_le hε₀ hε₁ hhn.1.continuousOn hhnm1.1.continuousOn
    (inSpaceY_sub hhn.inSpaceY hhnm1.inSpaceY) hu hr
  have hfac : |(hn u r - radialAvg (hn u) r) ^ 2 - (hnm1 u r - radialAvg (hnm1 u) r) ^ 2| ≤
      |(hn u r - radialAvg (hn u) r) - (hnm1 u r - radialAvg (hnm1 u) r)| *
        (|hn u r - radialAvg (hn u) r| + |hnm1 u r - radialAvg (hnm1 u) r|) := by
    rw [sq_sub_sq, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)
  exact hfac.trans (mul_le_mul hsub ((add_le_add hnB hnmB).trans_eq (by ring))
    (add_nonneg (abs_nonneg _) (abs_nonneg _))
    (div_nonneg (mul_nonneg zero_le_two (yNorm_nonneg ε _))
      (mul_nonneg (sub_pos.mpr hε₁).le (Real.rpow_nonneg (by linarith) _))))

/-- Two-regime quadratic difference bound `\eqref{3-5}` for
`|(h_n - \bar h_n)² - (h_{n-1} - \bar h_{n-1})²|` in space `Y`. -/
theorem abs_sq_sub_radialAvg_diff_le_two_regime {ε x : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {hn hnm1 : ℝ → ℝ → ℝ} (hhnm1 : InSpaceX ε hnm1) (hhn : InSpaceX ε hn)
    (hxnm1 : xNorm ε hnm1 ≤ x) (hxn : xNorm ε hn ≤ x)
    {u r : ℝ} (hu : 0 ≤ u) (hr : 0 ≤ r) :
    |(hn u r - radialAvg (hn u) r) ^ 2 - (hnm1 u r - radialAvg (hnm1 u) r) ^ 2| ≤
      if r ≤ 1 + u then
        4 * diffConstC ε * x * r * (1 + u) ^ (1 - ε) * yNorm ε (hn - hnm1) /
          ((1 - ε) * (1 + u + r) ^ (2 + ε))
      else
        4 * diffConstC ε * x * r * yNorm ε (hn - hnm1) /
          ((1 - ε) * (1 + u + r) ^ (1 + 2 * ε)) := by
  have hx0 : 0 ≤ x := (xNorm_nonneg ε hn).trans hxn
  have hc0 := (diffConstC_pos hε₀ hε₁).le
  have hur : 0 < 1 + u + r := by linarith
  have hu1 : 0 < 1 + u := by linarith
  have h1e : (1 - ε) ≠ 0 := (sub_pos.mpr hε₁).ne'
  have he1 : (1 + u + r) ^ ε ≠ 0 := (Real.rpow_pos_of_pos hur _).ne'
  obtain ⟨hn_le, hn_ge⟩ := abs_sub_radialAvg_le_two_regime hε₀ hε₁ hhn hu hr
  obtain ⟨hnm_le, hnm_ge⟩ := abs_sub_radialAvg_le_two_regime hε₀ hε₁ hhnm1 hu hr
  rw [← diffConstC_eq_estC] at hn_le hn_ge hnm_le hnm_ge
  split_ifs with hru
  · let B : ℝ := diffConstC ε * x * r * (1 + u) ^ (1 - ε) / (1 + u + r) ^ 2
    have hb1 : |hn u r - radialAvg (hn u) r| ≤ B := (hn_le hru).trans (by dsimp [B]; gcongr)
    have hb2 : |hnm1 u r - radialAvg (hnm1 u) r| ≤ B :=
      (hnm_le hru).trans (by dsimp [B]; gcongr)
    refine (sq_sub_radialAvg_diff_mul_bound hε₀ hε₁ hhnm1 hhn hu hr hb1 hb2).trans_eq ?_
    have hpow : (1 + u + r) ^ ε * (1 + u + r) ^ 2 = (1 + u + r) ^ (2 + ε) := by
      rw [show (2 + ε : ℝ) = ε + 2 from by ring, Real.rpow_add hur, Real.rpow_two]
    dsimp [B]; rw [← hpow]; field_simp [h1e, he1, (sq_pos_of_pos hur).ne']; ring_nf
  · have hru_ge : 1 + u ≤ r := le_of_not_ge hru
    let B : ℝ := diffConstC ε * x * r / (1 + u + r) ^ (1 + ε)
    have hb1 : |hn u r - radialAvg (hn u) r| ≤ B := (hn_ge hru_ge).trans (by dsimp [B]; gcongr)
    have hb2 : |hnm1 u r - radialAvg (hnm1 u) r| ≤ B :=
      (hnm_ge hru_ge).trans (by dsimp [B]; gcongr)
    refine (sq_sub_radialAvg_diff_mul_bound hε₀ hε₁ hhnm1 hhn hu hr hb1 hb2).trans_eq ?_
    have hpow : (1 + u + r) ^ ε * (1 + u + r) ^ (1 + ε) = (1 + u + r) ^ (1 + 2 * ε) := by
      rw [← Real.rpow_add hur]; congr 1; ring
    dsimp [B]; rw [← hpow]; field_simp [h1e, he1, (Real.rpow_pos_of_pos hur (1 + ε)).ne']; ring_nf

/-- Unified quadratic difference bound valid for all `r ≥ 0`:
`|(h_n - \bar h_n)² - (h_{n-1} - \bar h_{n-1})²| ≤
4 * c * x * r * ‖h_n - h_{n-1}‖_Y / ((1 - ε) * (1 + u + r)^(1 + 2 * ε))`. -/
theorem abs_sq_sub_radialAvg_diff_le {ε x : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {hn hnm1 : ℝ → ℝ → ℝ} (hhnm1 : InSpaceX ε hnm1) (hhn : InSpaceX ε hn)
    (hxnm1 : xNorm ε hnm1 ≤ x) (hxn : xNorm ε hn ≤ x)
    {u r : ℝ} (hu : 0 ≤ u) (hr : 0 ≤ r) :
    |(hn u r - radialAvg (hn u) r) ^ 2 - (hnm1 u r - radialAvg (hnm1 u) r) ^ 2| ≤
      4 * diffConstC ε * x * r * yNorm ε (hn - hnm1) /
        ((1 - ε) * (1 + u + r) ^ (1 + 2 * ε)) := by
  have htwo := abs_sq_sub_radialAvg_diff_le_two_regime hε₀ hε₁ hhnm1 hhn hxnm1 hxn hu hr
  split_ifs at htwo with hru
  · refine htwo.trans ?_
    have hx0 : 0 ≤ x := (xNorm_nonneg ε hn).trans hxn; have hc0 := (diffConstC_pos hε₀ hε₁).le
    have hyn0 := yNorm_nonneg ε (hn - hnm1); have h1e : 0 < 1 - ε := sub_pos.mpr hε₁
    have hu1 : 0 < 1 + u := by linarith
    have hur : 0 < 1 + u + r := by linarith
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hu1.le (by linarith : 1 + u ≤ 1 + u + r) (sub_nonneg.mpr hε₁.le))
      (by positivity)) hyn0) (by positivity)).trans_eq ?_
    rw [div_eq_div_iff (mul_pos h1e (Real.rpow_pos_of_pos hur _)).ne'
      (mul_pos h1e (Real.rpow_pos_of_pos hur _)).ne']
    have hpow : (1 + u + r) ^ (1 - ε) * (1 + u + r) ^ (1 + 2 * ε) = (1 + u + r) ^ (2 + ε) := by
      rw [← Real.rpow_add hur, show (1 - ε) + (1 + 2 * ε) = 2 + ε from by ring]
    linear_combination 4 * diffConstC ε * x * r * yNorm ε (hn - hnm1) * (1 - ε) * hpow
  · exact htwo

private lemma abs_exp_neg_sub_exp_neg_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm (Real.exp (-a)), abs_sub_comm a]; exact this hb ha (le_of_not_ge hab)
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))),
    abs_sub_comm a, abs_of_nonneg (sub_nonneg.mpr hab),
    show Real.exp (-a) - Real.exp (-b) = Real.exp (-a) * (1 - Real.exp (-(b - a))) from by
      rw [mul_sub, mul_one, ← Real.exp_add]; ring_nf]
  have h1 : 1 - Real.exp (-(b - a)) ≤ b - a := by linarith [Real.add_one_le_exp (-(b - a))]
  exact (mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by linarith))
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))).trans (by linarith)

/-- Improper integrability and exact integral of `(1 + u + s)^(-1 - p)` on `(r, ∞)` for `p > 0`
and `u, r ≥ 0`. -/
theorem integrableOn_and_integral_Ioi_one_add_rpow {p u r : ℝ}
    (hp : 0 < p) (hu : 0 ≤ u) (hr : 0 ≤ r) :
    IntegrableOn (fun s ↦ (1 + u + s) ^ (-1 - p)) (Ioi r) ∧
      (∫ s in Ioi r, (1 + u + s) ^ (-1 - p)) = 1 / (p * (1 + u + r) ^ p) := by
  let G : ℝ → ℝ := fun s ↦ -((1 + u + s) ^ (-p) / p)
  have hderiv : ∀ s ∈ Ici r, HasDerivAt G ((1 + u + s) ^ (-1 - p)) s := fun s hs ↦ by
    have hpos : 0 < 1 + u + s := by linarith [mem_Ici.mp hs]
    refine (((((hasDerivAt_id s).const_add (1 + u)).rpow_const (p := -p)
      (Or.inl hpos.ne')).div_const p).fun_neg).congr_deriv ?_
    dsimp only [id_eq]; rw [show -p - 1 = -1 - p from by ring]; field_simp [hp.ne']
  have hnonneg : ∀ s ∈ Ioi r, 0 ≤ (1 + u + s) ^ (-1 - p) := fun _ hs ↦
    Real.rpow_nonneg (by linarith [mem_Ioi.mp hs]) _
  have htend : Tendsto G atTop (𝓝 0) := by
    simpa [G] using (((tendsto_rpow_neg_atTop hp).comp
      (tendsto_atTop_add_const_left _ (1 + u) tendsto_id)).div_const p).neg
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hnonneg htend, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg htend]; dsimp only [G]
  have hur_pos : 0 < 1 + u + r := by linarith
  rw [sub_neg_eq_add, zero_add, Real.rpow_neg hur_pos.le]
  field_simp [hp.ne', (Real.rpow_pos_of_pos hur_pos p).ne']

/-- Pointwise difference bound `\eqref{3-6}` for the Bondi metric factor `metricG`:
`|g_n(u, r) - g_{n-1}(u, r)| ≤ 16 * π * c * x * ‖h_n - h_{n-1}‖_Y /
(ε * (1 - ε) * (1 + u + r)^(2 * ε))`. -/
theorem abs_metricG_sub_le {ε x : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {hn hnm1 : ℝ → ℝ → ℝ} (hhnm1 : InSpaceX ε hnm1) (hhn : InSpaceX ε hn)
    (hxnm1 : xNorm ε hnm1 ≤ x) (hxn : xNorm ε hn ≤ x)
    {u r : ℝ} (hu : 0 ≤ u) (hr : 0 ≤ r) :
    |metricG hn u r - metricG hnm1 u r| ≤
      16 * Real.pi * diffConstC ε * x * yNorm ε (hn - hnm1) /
        (ε * (1 - ε) * (1 + u + r) ^ (2 * ε)) := by
  have hint_n := (integrableOn_metricIntegrand_of_inSpaceX hε₀ hε₁ hhn hu).mono_set
    (Ioi_subset_Ioi hr)
  have hint_nm1 := (integrableOn_metricIntegrand_of_inSpaceX hε₀ hε₁ hhnm1 hu).mono_set
    (Ioi_subset_Ioi hr)
  have hnn_int (h : ℝ → ℝ → ℝ) : 0 ≤ 4 * Real.pi * ∫ s in Ioi r, metricIntegrand h u s :=
    mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun s hs ↦ by
      rw [metricIntegrand_def, divRadius_of_ne_zero (lt_of_le_of_lt hr hs).ne']
      exact div_nonneg (sq_nonneg _) (lt_of_le_of_lt hr hs).le)
  have hexp := abs_exp_neg_sub_exp_neg_le (hnn_int hn) (hnn_int hnm1)
  rw [show Real.exp (-(4 * Real.pi * ∫ s in Ioi r, metricIntegrand hn u s)) = metricG hn u r by
      rw [metricG_def]; congr 1; ring,
    show Real.exp (-(4 * Real.pi * ∫ s in Ioi r, metricIntegrand hnm1 u s)) =
      metricG hnm1 u r by rw [metricG_def]; congr 1; ring,
    ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 4 * Real.pi),
    ← integral_sub hint_n hint_nm1] at hexp
  have hx0 : 0 ≤ x := (xNorm_nonneg ε hn).trans hxn; have hc0 := (diffConstC_pos hε₀ hε₁).le
  have hyn0 := yNorm_nonneg ε (hn - hnm1); have h1e : 0 < 1 - ε := sub_pos.mpr hε₁
  let K : ℝ := 4 * diffConstC ε * x * yNorm ε (hn - hnm1) / (1 - ε)
  have hmaj := integrableOn_and_integral_Ioi_one_add_rpow (p := 2 * ε) (by positivity) hu hr
  have hint_le := setIntegral_mono_on (hint_n.sub hint_nm1).norm (hmaj.1.const_mul K)
    measurableSet_Ioi fun s hs ↦ by
      have hs0 : 0 < s := lt_of_le_of_lt hr hs; simp only [Real.norm_eq_abs, Pi.sub_apply]
      rw [metricIntegrand_def, metricIntegrand_def, divRadius_of_ne_zero hs0.ne',
        divRadius_of_ne_zero hs0.ne', ← sub_div, abs_div, abs_of_pos hs0]
      refine (div_le_div_of_nonneg_right
        (abs_sq_sub_radialAvg_diff_le hε₀ hε₁ hhnm1 hhn hxnm1 hxn hu hs0.le) hs0.le).trans_eq ?_
      dsimp only [K]
      rw [show -1 - 2 * ε = -(1 + 2 * ε) from by ring, Real.rpow_neg (by linarith)]
      field_simp [hs0.ne', h1e.ne', (Real.rpow_pos_of_pos (by linarith : 0 < 1 + u + s) _).ne']
  rw [integral_const_mul, hmaj.2] at hint_le
  have habs_int : |∫ s in Ioi r, (metricIntegrand hn u s - metricIntegrand hnm1 u s)| ≤
      ∫ s in Ioi r, |metricIntegrand hn u s - metricIntegrand hnm1 u s| := by
    simpa [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (fun s ↦ metricIntegrand hn u s - metricIntegrand hnm1 u s)
  refine (hexp.trans (mul_le_mul_of_nonneg_left (habs_int.trans hint_le) (by positivity))).trans ?_
  rw [show 4 * Real.pi * (K * (1 / (2 * ε * (1 + u + r) ^ (2 * ε)))) =
    8 * Real.pi * diffConstC ε * x * yNorm ε (hn - hnm1) /
      (ε * (1 - ε) * (1 + u + r) ^ (2 * ε)) from by
    dsimp only [K]; field_simp [hε₀.ne', h1e.ne']; ring]
  exact div_le_div_of_nonneg_right
    (by linarith [show 0 ≤ Real.pi * diffConstC ε * x * yNorm ε (hn - hnm1) by positivity])
    (by positivity)

/-- Pointwise difference bound `\eqref{3-7}` for the averaged metric factor `metricQ`:
`|\bar g_n(u, r) - \bar g_{n-1}(u, r)| ≤ 16 * π * c * x * ‖h_n - h_{n-1}‖_Y /
(ε * (1 - ε) * (1 + u)^(2 * ε))`. -/
theorem abs_metricQ_sub_le {ε x : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {hn hnm1 : ℝ → ℝ → ℝ} (hhnm1 : InSpaceX ε hnm1) (hhn : InSpaceX ε hn)
    (hxnm1 : xNorm ε hnm1 ≤ x) (hxn : xNorm ε hn ≤ x)
    {u r : ℝ} (hu : 0 ≤ u) (hr : 0 ≤ r) :
    |metricQ hn u r - metricQ hnm1 u r| ≤
      16 * Real.pi * diffConstC ε * x * yNorm ε (hn - hnm1) /
        (ε * (1 - ε) * (1 + u) ^ (2 * ε)) := by
  let M : ℝ := 16 * Real.pi * diffConstC ε * x * yNorm ε (hn - hnm1) /
    (ε * (1 - ε) * (1 + u) ^ (2 * ε))
  have hpt : ∀ s ≥ 0, |metricG hn u s - metricG hnm1 u s| ≤ M := fun s hs ↦ by
    refine (abs_metricG_sub_le hε₀ hε₁ hhnm1 hhn hxnm1 hxn hu hs).trans ?_
    have hx0 : 0 ≤ x := (xNorm_nonneg ε hn).trans hxn; have hc0 := (diffConstC_pos hε₀ hε₁).le
    have hyn0 := yNorm_nonneg ε (hn - hnm1); have h1e : 0 < 1 - ε := sub_pos.mpr hε₁
    exact div_le_div_of_nonneg_left (by positivity)
      (mul_pos (mul_pos hε₀ h1e) (Real.rpow_pos_of_pos (by linarith) _))
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) (by linarith) (by positivity))
        (by positivity))
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simpa [metricQ_def] using hpt 0 le_rfl
  · have hint (h : ℝ → ℝ → ℝ) (hh : InSpaceX ε h) : IntervalIntegrable (metricG h u) volume 0 r :=
      ((monotoneOn_metricG (integrableOn_metricIntegrand_of_inSpaceX hε₀ hε₁ hh hu)).mono
        (by rw [uIcc_of_le hr_pos.le]; exact Icc_subset_Ici_self)).intervalIntegrable
    rw [metricQ_def, metricQ_def, ← radialAvg_sub (hint hn hhn) (hint hnm1 hhnm1),
      radialAvg_of_ne_zero hr_pos.ne', abs_div, abs_of_pos hr_pos, div_le_iff₀ hr_pos]
    have hmono := intervalIntegral.integral_mono_on hr_pos.le
      (((hint hn hhn).sub (hint hnm1 hhnm1)).abs) intervalIntegrable_const fun s hs ↦ hpt s hs.1
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] at hmono
    exact (intervalIntegral.abs_integral_le_integral_abs hr_pos.le).trans hmono

private lemma continuousOn_metricIntegrand_slice {ε : ℝ} {h : ℝ → ℝ → ℝ}
    (hh : InSpaceX ε h) {u : ℝ} (hu : 0 ≤ u) :
    ContinuousOn (metricIntegrand h u) (Ici 0) := by
  have hs := contDiffOn_slice_of_inSpaceX hh hu
  exact ((hs.continuousOn.sub (continuousOn_radialAvg_Ici hs.continuousOn)).mul
    (continuousOn_divRadius_sub_radialAvg hs)).congr fun r _ ↦ by
      by_cases hr0 : r = 0
      · simp [hr0, metricIntegrand_def]
      · simp [metricIntegrand_def, Function.update_of_ne hr0, divRadius_of_ne_zero hr0]; ring

private lemma derivWithin_metricG_Ici {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) {u r : ℝ} (hu : 0 ≤ u) (hr : 0 ≤ r) :
    derivWithin (metricG h u) (Ici 0) r = 4 * Real.pi * metricIntegrand h u r * metricG h u r := by
  have hint := integrableOn_metricIntegrand_of_inSpaceX hε₀ hε₁ hh hu
  have hf_cont := continuousOn_metricIntegrand_slice hh hu
  have hsplit : ∀ s ≥ (0 : ℝ), ∫ τ in Ioi s, metricIntegrand h u τ =
      (∫ τ in Ioi (0 : ℝ), metricIntegrand h u τ) - ∫ τ in (0 : ℝ)..s, metricIntegrand h u τ :=
    fun s hs ↦ by
      have hu_s := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hs))
      rw [Ioc_union_Ioi_eq_Ioi hs, ← intervalIntegral.integral_of_le hs] at hu_s; linarith
  have hprim : HasDerivWithinAt (fun s ↦ ∫ τ in (0 : ℝ)..s, metricIntegrand h u τ)
      (metricIntegrand h u r) (Ici 0) r := by
    rcases eq_or_lt_of_le hr with rfl | hr_pos
    · rw [hasDerivWithinAt_iff_tendsto_slope,
        show Ici (0 : ℝ) \ ({0} : Set ℝ) = Ioi 0 from
          ext fun x ↦ by simp [lt_iff_le_and_ne, eq_comm],
        ← radialAvg_zero (metricIntegrand h u)]
      refine ((continuousOn_radialAvg_Ici hf_cont 0 self_mem_Ici).mono_left
        (nhdsWithin_mono 0 Ioi_subset_Ici_self)).congr'
        (eventually_nhdsWithin_of_forall fun s (hs : 0 < s) ↦ by
          simp [slope_def_field, radialAvg_of_ne_zero hs.ne'])
    · exact (intervalIntegral.integral_hasDerivAt_right
        ((hf_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hr_pos.le)
        ((hf_cont.mono (Ioo_subset_Icc_self.trans Icc_subset_Ici_self)).stronglyMeasurableAtFilter
          isOpen_Ioo r ⟨hr_pos, lt_add_one r⟩)
        (hf_cont.continuousAt (Ici_mem_nhds hr_pos))).hasDerivWithinAt
  have hexp := (((hasDerivWithinAt_const r (Ici 0)
    (∫ s in Ioi (0 : ℝ), metricIntegrand h u s)).sub hprim).const_mul (-4 * Real.pi)).exp
  dsimp only [Pi.sub_apply] at hexp
  have hd_eq : HasDerivWithinAt (metricG h u)
      (Real.exp (-4 * Real.pi * ((∫ s in Ioi (0 : ℝ), metricIntegrand h u s) -
        ∫ τ in (0 : ℝ)..r, metricIntegrand h u τ)) * (-4 * Real.pi * (0 - metricIntegrand h u r)))
      (Ici 0) r :=
    hexp.congr_of_mem (fun s hs ↦ by rw [metricG_def, hsplit s hs]) hr
  rw [hd_eq.derivWithin (uniqueDiffOn_Ici 0 r hr),
    (show Real.exp (-4 * Real.pi * ((∫ s in Ioi (0 : ℝ), metricIntegrand h u s) -
      ∫ τ in (0 : ℝ)..r, metricIntegrand h u τ)) = metricG h u r from by
        rw [metricG_def, hsplit r hr])]
  ring

private lemma abs_derivWithin_metricG_diff_le {ε x : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {hn hnm1 : ℝ → ℝ → ℝ} (hhnm1 : InSpaceX ε hnm1) (hhn : InSpaceX ε hn)
    (hxnm1 : xNorm ε hnm1 ≤ x) (hxn : xNorm ε hn ≤ x)
    {u s : ℝ} (hu : 0 ≤ u) (hs : 0 ≤ s) :
    |derivWithin (metricG hn u - metricG hnm1 u) (Ici 0) s| ≤
      64 * Real.pi ^ 2 * diffConstC ε ^ 3 * (x + x ^ 3) * yNorm ε (hn - hnm1) /
        (ε * (1 - ε) * (1 + u) ^ (1 + 2 * ε)) := by
  have hx0 : 0 ≤ x := (xNorm_nonneg ε hn).trans hxn; have hu_pos : 0 < 1 + u := by linarith
  have hc0 := diffConstC_pos hε₀ hε₁; have h1e : 0 < 1 - ε := sub_pos.mpr hε₁
  have hyn0 := yNorm_nonneg ε (hn - hnm1)
  have hgn := contDiffOn_metricG_Ici hε₀ hε₁ hhn hu
  have hgnm1 := contDiffOn_metricG_Ici hε₀ hε₁ hhnm1 hu
  rw [derivWithin_sub (hgn.differentiableOn one_ne_zero _ hs)
      (hgnm1.differentiableOn one_ne_zero _ hs),
    derivWithin_metricG_Ici hε₀ hε₁ hhn hu hs,
    derivWithin_metricG_Ici hε₀ hε₁ hhnm1 hu hs]
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simp only [metricIntegrand_def, divRadius_zero, mul_zero, zero_mul, sub_self, abs_zero]
    positivity
  · have hus_pos : 0 < 1 + u + s := by linarith
    have hus_ge : (1 + u) ^ (1 + 2 * ε) ≤ (1 + u + s) ^ (1 + 2 * ε) :=
      Real.rpow_le_rpow hu_pos.le (by linarith) (by positivity)
    rw [metricIntegrand_def, metricIntegrand_def, divRadius_of_ne_zero hs_pos.ne',
      divRadius_of_ne_zero hs_pos.ne',
      show 4 * Real.pi * ((hn u s - radialAvg (hn u) s) ^ 2 / s) * metricG hn u s -
        4 * Real.pi * ((hnm1 u s - radialAvg (hnm1 u) s) ^ 2 / s) * metricG hnm1 u s =
        4 * Real.pi * metricG hn u s *
          (((hn u s - radialAvg (hn u) s) ^ 2 - (hnm1 u s - radialAvg (hnm1 u) s) ^ 2) / s) +
        4 * Real.pi * (metricG hn u s - metricG hnm1 u s) *
          ((hnm1 u s - radialAvg (hnm1 u) s) ^ 2 / s) from by ring]
    have ht1 : |4 * Real.pi * metricG hn u s * (((hn u s - radialAvg (hn u) s) ^ 2 -
        (hnm1 u s - radialAvg (hnm1 u) s) ^ 2) / s)| ≤
        16 * Real.pi * diffConstC ε * x * yNorm ε (hn - hnm1) /
          ((1 - ε) * (1 + u) ^ (1 + 2 * ε)) := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 4 * Real.pi),
        abs_of_pos (metricG_pos hn u _), abs_div, abs_of_pos hs_pos]
      have hq1 := div_le_div_of_nonneg_right
        (abs_sq_sub_radialAvg_diff_le hε₀ hε₁ hhnm1 hhn hxnm1 hxn hu hs) hs_pos.le
      have hq2 : 4 * diffConstC ε * x * s * yNorm ε (hn - hnm1) /
          ((1 - ε) * (1 + u + s) ^ (1 + 2 * ε)) / s ≤
          4 * diffConstC ε * x * yNorm ε (hn - hnm1) / ((1 - ε) * (1 + u) ^ (1 + 2 * ε)) :=
        (div_le_div_of_nonneg_right (div_le_div_of_nonneg_left (by positivity)
          (mul_pos h1e (Real.rpow_pos_of_pos hu_pos _)) (mul_le_mul_of_nonneg_left hus_ge h1e.le))
          hs_pos.le).trans_eq (by
            field_simp [hs_pos.ne', h1e.ne', (Real.rpow_pos_of_pos hu_pos _).ne'])
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (metricG_le_one hn u hs) (by positivity))
        (hq1.trans hq2) (by positivity) (by positivity)).trans_eq (by ring)
    have ht2 : |4 * Real.pi * (metricG hn u s - metricG hnm1 u s) *
        ((hnm1 u s - radialAvg (hnm1 u) s) ^ 2 / s)| ≤
        64 * Real.pi ^ 2 * diffConstC ε ^ 3 * x ^ 3 * yNorm ε (hn - hnm1) /
          (ε * (1 - ε) * (1 + u) ^ (1 + 2 * ε)) := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 4 * Real.pi),
        abs_div, abs_of_pos hs_pos,
        abs_of_nonneg (sq_nonneg (hnm1 u s - radialAvg (hnm1 u) s))]
      have hsub_nm1 : |hnm1 u s - radialAvg (hnm1 u) s| ≤
          diffConstC ε * x * s / (1 + u + s) ^ (1 + ε) := by
        have h0 := abs_sub_radialAvg_le hε₀ hε₁ hhnm1 hu hs
        rw [← diffConstC_eq_estC] at h0; exact h0.trans (by gcongr)
      have hsq_nm1 : (hnm1 u s - radialAvg (hnm1 u) s) ^ 2 ≤
          (diffConstC ε * x * s / (1 + u + s) ^ (1 + ε)) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hsub_nm1 2
      have hstep := mul_le_mul (mul_le_mul_of_nonneg_left
        (abs_metricG_sub_le hε₀ hε₁ hhnm1 hhn hxnm1 hxn hu hs) (by positivity : 0 ≤ 4 * Real.pi))
        (div_le_div_of_nonneg_right hsq_nm1 hs_pos.le) (by positivity) (by positivity)
      have hden : (1 + u + s) ^ (2 * ε) * ((1 + u + s) ^ (1 + ε)) ^ 2 =
          (1 + u + s) ^ (2 + 4 * ε) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hus_pos.le, ← Real.rpow_add hus_pos]
        congr 1; push_cast; ring
      have hrew2 : 4 * Real.pi * (16 * Real.pi * diffConstC ε * x * yNorm ε (hn - hnm1) /
          (ε * (1 - ε) * (1 + u + s) ^ (2 * ε))) *
          ((diffConstC ε * x * s / (1 + u + s) ^ (1 + ε)) ^ 2 / s) =
          64 * Real.pi ^ 2 * diffConstC ε ^ 3 * x ^ 3 * yNorm ε (hn - hnm1) /
            (ε * (1 - ε)) * (s / (1 + u + s) ^ (2 + 4 * ε)) := by
        rw [div_pow, mul_pow, mul_pow, ← div_mul_div_comm]
        field_simp [hs_pos.ne', hε₀.ne', h1e.ne', (Real.rpow_pos_of_pos hus_pos _).ne', hden]
        rw [← hden]; ring_nf
      have hratio : s / (1 + u + s) ^ (2 + 4 * ε) ≤ 1 / (1 + u) ^ (1 + 2 * ε) := by
        have h2 : (1 + u) ^ (1 + 2 * ε) * (1 + u + s) ≤ (1 + u + s) ^ (2 + 4 * ε) := by
          have ha : (1 + u + s) ^ (1 + 2 * ε) * (1 + u + s) ≤ (1 + u + s) ^ (2 + 4 * ε) := by
            conv_lhs => rhs; rw [← Real.rpow_one (1 + u + s)]
            rw [← Real.rpow_add hus_pos]
            exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          exact (mul_le_mul_of_nonneg_right hus_ge (by linarith)).trans ha
        rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hus_pos _) (Real.rpow_pos_of_pos hu_pos _)]
        simpa [one_mul] using ((mul_le_mul_of_nonneg_right (by linarith : s ≤ 1 + u + s)
          (Real.rpow_nonneg hu_pos.le _)).trans_eq (mul_comm _ _)).trans h2
      refine ((hstep.trans_eq hrew2).trans (mul_le_mul_of_nonneg_left hratio
        (by positivity))).trans_eq ?_
      field_simp [hε₀.ne', h1e.ne', (Real.rpow_pos_of_pos hu_pos _).ne']
    have hc_ge := diffConstC_ge_twenty hε₀ hε₁; have : 1 < Real.pi := by linarith [Real.two_le_pi]
    have hcoeff_le : 16 * Real.pi * diffConstC ε ≤ 64 * Real.pi ^ 2 * diffConstC ε ^ 3 / ε :=
      (le_div_iff₀ hε₀).mpr ((mul_le_of_le_one_right (by positivity) hε₁.le).trans
        (by nlinarith [show 1 ≤ Real.pi * diffConstC ε ^ 2 by nlinarith]))
    have h1 : 16 * Real.pi * diffConstC ε * x * yNorm ε (hn - hnm1) /
        ((1 - ε) * (1 + u) ^ (1 + 2 * ε)) ≤ (64 * Real.pi ^ 2 * diffConstC ε ^ 3 / ε) *
        x * yNorm ε (hn - hnm1) / ((1 - ε) * (1 + u) ^ (1 + 2 * ε)) := by gcongr
    refine ((abs_add_le _ _).trans (add_le_add ht1 ht2)).trans
      ((add_le_add h1 le_rfl).trans_eq ?_)
    field_simp [hε₀.ne', h1e.ne', (Real.rpow_pos_of_pos hu_pos _).ne']

/-- Difference quotient bound `(621)` for `(g_n - g_{n-1}) - (\bar g_n - \bar g_{n-1})`:
`|divRadius (fun s ↦ (g_n - \bar g_n) - (g_{n-1} - \bar g_{n-1})) r| / 2 ≤
2 * c₇ * (x + x³) * ‖h_n - h_{n-1}‖_Y / (1 + u)^(2 * ε + 1)`. -/
theorem abs_divRadius_metricG_sub_metricQ_diff_le {ε x : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {hn hnm1 : ℝ → ℝ → ℝ} (hhnm1 : InSpaceX ε hnm1) (hhn : InSpaceX ε hn)
    (hxnm1 : xNorm ε hnm1 ≤ x) (hxn : xNorm ε hn ≤ x)
    {u r : ℝ} (hu : 0 ≤ u) (hr : 0 ≤ r) :
    |divRadius (fun s ↦ (metricG hn u s - metricQ hn u s) -
        (metricG hnm1 u s - metricQ hnm1 u s)) r| / 2 ≤
      2 * diffConstC7 ε * (x + x ^ 3) * yNorm ε (hn - hnm1) / (1 + u) ^ (2 * ε + 1) := by
  have hx0 : 0 ≤ x := (xNorm_nonneg ε hn).trans hxn; have hu_pos : 0 < 1 + u := by linarith
  have hc0 := diffConstC_pos hε₀ hε₁; have hc7 := diffConstC7_pos hε₀ hε₁
  have h1e : 0 < 1 - ε := sub_pos.mpr hε₁; have hyn0 := yNorm_nonneg ε (hn - hnm1)
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · rw [divRadius_zero, abs_zero, zero_div]; positivity
  · rw [divRadius_of_ne_zero hr_pos.ne']
    have hgn := contDiffOn_metricG_Ici hε₀ hε₁ hhn hu
    have hgnm1 := contDiffOn_metricG_Ici hε₀ hε₁ hhnm1 hu
    have hrew : (metricG hn u r - metricQ hn u r) - (metricG hnm1 u r - metricQ hnm1 u r) =
        r * ∫ t in (0 : ℝ)..1,
          t * derivWithin (metricG hn u - metricG hnm1 u) (Ici 0) (t * r) := by
      have hsub := radialAvg_sub
        ((hgn.continuousOn.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hr_pos.le)
        ((hgnm1.continuousOn.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hr_pos.le)
      have hd1 := (hasDerivWithinAt_radialAvg_Ici (hgn.sub hgnm1) hr_pos.le).derivWithin
        (uniqueDiffOn_Ici 0 r hr_pos.le)
      have hd2 := (hasDerivWithinAt_radialAvg_eq_integral (hgn.sub hgnm1) hr_pos.le).derivWithin
        (uniqueDiffOn_Ici 0 r hr_pos.le)
      simp only [hr_pos.ne', ↓reduceIte] at hd1
      have hint_eq := (div_eq_iff hr_pos.ne').mp (hd1.symm.trans hd2)
      rw [metricQ_def, metricQ_def]
      change radialAvg (fun s ↦ metricG hn u s - metricG hnm1 u s) r =
        radialAvg (metricG hn u) r - radialAvg (metricG hnm1 u) r at hsub
      change (metricG hn u r - metricG hnm1 u r) -
        radialAvg (fun s ↦ metricG hn u s - metricG hnm1 u s) r =
        (∫ t in (0 : ℝ)..1,
          t * derivWithin (metricG hn u - metricG hnm1 u) (Ici 0) (t * r)) * r at hint_eq
      linarith [hsub, hint_eq]
    let C : ℝ := 64 * Real.pi ^ 2 * diffConstC ε ^ 3 * (x + x ^ 3) * yNorm ε (hn - hnm1) /
      (ε * (1 - ε) * (1 + u) ^ (1 + 2 * ε))
    have hd_sub_c := ((hgn.sub hgnm1).continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl).comp
      (continuous_id.mul continuous_const).continuousOn (s := Icc 0 1) fun _ ht ↦
        mul_nonneg ht.1 hr_pos.le
    have hle := intervalIntegral.integral_mono_on zero_le_one
      ((continuousOn_id.mul hd_sub_c).abs.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
      ((continuousOn_id.mul (continuousOn_const (c := C))).intervalIntegrable_of_Icc
        (μ := volume) zero_le_one) fun t ht ↦ by
        simp only [Pi.mul_apply, Function.comp_apply, id_eq, abs_mul, abs_of_nonneg ht.1]
        exact mul_le_mul_of_nonneg_left
          (abs_derivWithin_metricG_diff_le hε₀ hε₁ hhnm1 hhn hxnm1 hxn hu
            (mul_nonneg ht.1 hr_pos.le)) ht.1
    change _ ≤ ∫ t in (0 : ℝ)..1, t * C at hle
    have hid : ∫ t in (0 : ℝ)..1, t = 1 / 2 := by
      have hftc : ∫ t in (0 : ℝ)..1, t = (1 : ℝ) * 1 / 2 - 0 * 0 / 2 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ t * t / 2)
          (fun t _ ↦ by
            simpa [two_mul] using ((hasDerivAt_id t).fun_mul (hasDerivAt_id t)).div_const 2)
          (continuous_id.intervalIntegrable 0 1)
      linarith
    rw [intervalIntegral.integral_mul_const, hid] at hle
    have htot : |∫ t in (0 : ℝ)..1,
        t * derivWithin (metricG hn u - metricG hnm1 u) (Ici 0) (t * r)| ≤ C / 2 :=
      (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
        (hle.trans_eq (by ring))
    rw [hrew, mul_div_cancel_left₀ _ hr_pos.ne']
    have hpow_u : (1 + u) ^ (1 + 2 * ε) = (1 + u) ^ (2 * ε + 1) := by ring_nf
    have hcoeff : 16 * Real.pi ^ 2 * diffConstC ε ^ 3 / (ε * (1 - ε)) ≤
        2 * (16 * Real.pi ^ 2 * diffConstC ε ^ 3 / (ε ^ 2 * (1 - ε))) := by
      have h1 : 16 * Real.pi ^ 2 * diffConstC ε ^ 3 / (ε * (1 - ε)) ≤
          16 * Real.pi ^ 2 * diffConstC ε ^ 3 / (ε ^ 2 * (1 - ε)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith [mul_pos hε₀ h1e])
      linarith [show (0 : ℝ) ≤ 16 * Real.pi ^ 2 * diffConstC ε ^ 3 / (ε ^ 2 * (1 - ε)) by
        positivity]
    refine (div_le_div_of_nonneg_right htot zero_le_two).trans ?_
    rw [diffConstC7_def]
    have hlhs : C / 2 / 2 =
        (16 * Real.pi ^ 2 * diffConstC ε ^ 3 / (ε * (1 - ε))) * (x + x ^ 3) *
          yNorm ε (hn - hnm1) / (1 + u) ^ (2 * ε + 1) := by
      dsimp only [C]; rw [hpow_u]
      field_simp [hε₀.ne', h1e.ne', (Real.rpow_pos_of_pos hu_pos (2 * ε + 1)).ne']; ring
    rw [hlhs]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff (by positivity)) hyn0)
      (Real.rpow_nonneg hu_pos.le _)

/-- Unscaled difference bound `|(g_n - \bar g_n) - (g_{n-1} - \bar g_{n-1})|` corresponding to
`(621)` multiplied by `2 * r`. -/
theorem abs_metricG_sub_metricQ_diff_le {ε x : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {hn hnm1 : ℝ → ℝ → ℝ} (hhnm1 : InSpaceX ε hnm1) (hhn : InSpaceX ε hn)
    (hxnm1 : xNorm ε hnm1 ≤ x) (hxn : xNorm ε hn ≤ x)
    {u r : ℝ} (hu : 0 ≤ u) (hr : 0 ≤ r) :
    |(metricG hn u r - metricQ hn u r) - (metricG hnm1 u r - metricQ hnm1 u r)| ≤
      4 * diffConstC7 ε * (x + x ^ 3) * r * yNorm ε (hn - hnm1) / (1 + u) ^ (2 * ε + 1) := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp [metricQ_def]
  · have hq := abs_divRadius_metricG_sub_metricQ_diff_le hε₀ hε₁ hhnm1 hhn hxnm1 hxn hu hr
    rw [divRadius_of_ne_zero hr_pos.ne', abs_div, abs_of_pos hr_pos] at hq
    exact ((mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 2 * r)).trans_eq
      (by ring)).trans_eq' (by field_simp [hr_pos.ne'])

end Papers.arxiv_2404_19493
