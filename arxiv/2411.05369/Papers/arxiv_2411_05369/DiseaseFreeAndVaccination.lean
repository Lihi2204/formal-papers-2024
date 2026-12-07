module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andras Balogh, Tamer Oraby, "Stochastic
   games of parental vaccination decision making and bounded rationality", arXiv:2411.05369,
   https://arxiv.org/abs/2411.05369v3. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_05369.Defs

import PaperLib.Analysis.Asymptotics.LogIntegralComparison
import PaperLib.Probability.Martingale.ContinuousStrongLaw
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Disease-Free Exponential Stability and Vaccination Logistic Stability (`arXiv:2411.05369`)

This module formalizes the stochastic disease-extinction and vaccination logistic stability
theorems from Balogh and Oraby (`arXiv:2411.05369`, `main_2.tex`, Section 3.1.1):

1. **Itô log-formula for `I` and Theorem `\ref{thm:diseasefree}` (`main_2.tex:269-355`)**:
   applying the open-domain `C²` Itô formula (`IsItoProcess.comp_contDiffOn_indist`) to
   `log (I t)` on `(0, ∞)` and the continuous local-martingale strong law
   (`ae_tendsto_localItoIntegral_div_id_zero_of_bdd`), together with the two extinction regimes
   `(C.I)` (`p.σ₁ ^ 2 / p.β > max 1 (p.R₀ / 2)`) and `(C.II)` (`p.R₀s < 1 ∧ p.σ₁ ^ 2 ≤ p.β`).
2. **Itô log-odds formula and Theorem `\ref{thm:vax}` (`main_2.tex:370-400`)**:
   applying `IsItoProcess.comp_contDiffOn_indist` to `log (x / (1 - x))` on `(0, 1)` and the
   Brownian strong law (`ae_tendsto_brownian_div_id_zero`), yielding:
   - the repaired sharp Part 1 (`p.ω + p.κ * (p.σ₂ ^ 2 - p.σ₃ ^ 2) / 2 > I₀ + |p.δ|`),
     together with the `p.δ ≤ 0` specialization matching `max (I₀ - p.δ) p.δ`, and
   - Part 2 verbatim (`p.ω + p.κ * (p.σ₂ ^ 2 - p.σ₃ ^ 2) / 2 < min (I₀ - p.δ) p.δ`), proving
     almost sure logistic stability of `x` at `1` and `S(t), I(t) → 0` a.s. via the `S + I`
     differential identity and exponential-integral comparison
     (`Asymptotics.limsup_exp_neg_mul_integral_le`).

## Main declarations

* `Papers.arxiv_2411_05369.ae_log_I_eq`: Itô log-integral representation of `log I(t)` and
  strong law for the normalized martingale term.
* `Papers.arxiv_2411_05369.disease_free_case_one`,
  `Papers.arxiv_2411_05369.disease_free_case_two`,
  `Papers.arxiv_2411_05369.thm_disease_free`: Theorem `\ref{thm:diseasefree}` cases `(C.I)`
  and `(C.II)` and combined disease-extinction theorem.
* `Papers.arxiv_2411_05369.ae_logit_x_eq`: Itô log-odds representation for
  `log (x(t) / (1 - x(t)))`.
* `Papers.arxiv_2411_05369.thm_vax_part1_sharp`,
  `Papers.arxiv_2411_05369.thm_vax_part1_of_delta_nonpos`,
  `Papers.arxiv_2411_05369.thm_vax_part2`,
  `Papers.arxiv_2411_05369.thm_vax`: repaired Part 1, nonpositive-`δ` specialization, Part 2,
  and combined vaccination logistic stability theorem.

## Source correspondence

* `main_2.tex` (`arXiv:2411.05369`):
  * Theorem `\ref{thm:diseasefree}` (`main_2.tex:269-355`): `ae_log_I_eq`,
    `disease_free_case_one`, `disease_free_case_two`, `thm_disease_free`.
  * Theorem `\ref{thm:vax}` (`main_2.tex:370-400`): `ae_logit_x_eq`, `thm_vax_part1_sharp`,
    `thm_vax_part1_of_delta_nonpos`, `thm_vax_part2`, `thm_vax`.

## Formalization Notes

* In `main_2.tex:373` (Theorem `\ref{thm:vax}` Part 1), the stated threshold
  `ω + κ * (σ₂² - σ₃²) / 2 > max (I₀ - δ) δ` is insufficient when `δ > 0` because of the
  `+ 2 * δ * x(t)` term in `L(x, I₀)` along interior `E₅` equilibria (`xₑ ∈ (1/2, 1)`).
  The sharp sufficient threshold is `ω + κ * (σ₂² - σ₃²) / 2 > I₀ + |δ|` (`thm_vax_part1_sharp`),
  which coincides with `max (I₀ - δ) δ` whenever `δ ≤ 0` (`thm_vax_part1_of_delta_nonpos`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology intervalIntegral
open TauCeti TauCeti.Probability
open scoped NNReal ENNReal

namespace Papers.arxiv_2411_05369

/-! ### Private Calculus, Measure, and Time-Averaging Helpers -/

section Helpers

private lemma tendsto_nnreal_coe_atTop : Tendsto ((↑) : ℝ≥0 → ℝ) atTop atTop :=
  NNReal.tendsto_coe_atTop.mpr tendsto_id

private lemma tendsto_real_toNNReal_atTop : Tendsto Real.toNNReal atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦ ⟨(b : ℝ), fun _ ht ↦ by simpa using Real.toNNReal_le_toNNReal ht⟩

private lemma integral_Ioc_nnvolume_eq_intervalIntegral (f : ℝ≥0 → ℝ) (t : ℝ≥0) :
    ∫ s in Ioc 0 t, f s ∂nnvolume = ∫ s in (0 : ℝ)..(t : ℝ), f s.toNNReal := by
  have hsub : Ioc (0 : ℝ) (t : ℝ) ⊆ range ((↑) : ℝ≥0 → ℝ) := fun x hx ↦ ⟨⟨x, hx.1.le⟩, rfl⟩
  have hmap : (nnvolume.restrict (Ioc 0 t)).map ((↑) : ℝ≥0 → ℝ) =
      volume.restrict (Ioc (0 : ℝ) (t : ℝ)) := by
    rw [nnvolume_def, ← NNReal.comap_volume_restrict_Ioc,
      NNReal.isClosedEmbedding_coe.measurableEmbedding.map_comap,
      Measure.restrict_restrict NNReal.isClosedEmbedding_coe.isClosed_range.measurableSet,
      inter_eq_right.mpr hsub]
  have h1 := NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map
    (μ := nnvolume.restrict (Ioc 0 t)) (g := fun s : ℝ ↦ f s.toNNReal)
  rw [hmap, ← intervalIntegral.integral_of_le t.coe_nonneg] at h1
  exact (MeasureTheory.integral_congr_ae (.of_forall fun s ↦ by simp)).trans h1.symm

private lemma integrableOn_Ioc_nnvolume_of_continuous {f : ℝ≥0 → ℝ} (hf : Continuous f)
    (t : ℝ≥0) : IntegrableOn f (Ioc 0 t) nnvolume :=
  (hf.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self

private lemma tendsto_timeAvg_toNNReal_of_tendsto {g : ℝ≥0 → ℝ} (hg : Continuous g) {L : ℝ}
    (hlim : Tendsto g atTop (𝓝 L)) :
    Tendsto (fun t : ℝ≥0 ↦ timeAvg (fun s ↦ g s.toNNReal) (t : ℝ)) atTop (𝓝 L) := by
  let f : ℝ → ℝ := fun s ↦ g s.toNNReal - L
  have hf : Continuous f := (hg.comp continuous_real_toNNReal).sub continuous_const
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp
    ((hlim.comp tendsto_real_toNNReal_atTop).eventually (Metric.ball_mem_nhds L (half_pos hε)))
  let T₁ : ℝ := max T₀ 1
  have hT₁_pos : 0 < T₁ := by positivity
  let C : ℝ := |∫ s in (0 : ℝ)..T₁, f s|
  refine (eventually_ge_atTop ⟨max T₁ (2 * (C + 1) / ε), by positivity⟩).mono fun t ht ↦ ?_
  have ht_ge : max T₁ (2 * (C + 1) / ε) ≤ (t : ℝ) := ht
  have hT₁_le : T₁ ≤ (t : ℝ) := (le_max_left _ _).trans ht_ge
  have ht_pos : (0 : ℝ) < (t : ℝ) := hT₁_pos.trans_le hT₁_le
  have h_int := (intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) 0 T₁) (hf.intervalIntegrable (μ := volume) T₁ t)).symm
  have h_tail : |∫ s in T₁..(t : ℝ), f s| ≤ (ε / 2) * ((t : ℝ) - T₁) := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (f := f) (a := T₁)
      (b := (t : ℝ)) (C := ε / 2) fun s hs ↦ by
      rw [uIoc_of_le hT₁_le] at hs
      simpa only [f, Real.norm_eq_abs, ← Real.dist_eq, Function.comp_apply] using
        (hT₀ s ((le_max_left _ _).trans hs.1.le)).le
    simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hT₁_le), mul_comm] using hnorm
  have h_eq : timeAvg (fun s ↦ g s.toNNReal) (t : ℝ) - L =
      (∫ s in (0 : ℝ)..(t : ℝ), f s) / (t : ℝ) := by
    have hint_g : IntervalIntegrable (fun s : ℝ ↦ g s.toNNReal) volume 0 (t : ℝ) :=
      (hg.comp continuous_real_toNNReal).intervalIntegrable (μ := volume) 0 t
    rw [timeAvg_def, show f = fun s ↦ g s.toNNReal - L from rfl,
      intervalIntegral.integral_sub hint_g (intervalIntegrable_const (μ := volume)),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    field_simp [ht_pos.ne']
  have h_diff : |timeAvg (fun s ↦ g s.toNNReal) (t : ℝ) - L| ≤
      C / (t : ℝ) + ((ε / 2) * ((t : ℝ) - T₁)) / (t : ℝ) := by
    rw [h_eq, abs_div, abs_of_pos ht_pos, h_int, ← add_div]
    exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add le_rfl h_tail)) ht_pos.le
  have hC_lt : C / (t : ℝ) < ε / 2 := by
    have h1 : 2 * (C + 1) / ε ≤ (t : ℝ) := (le_max_right _ _).trans ht_ge
    have h2 : (C + 1) / (t : ℝ) ≤ ε / 2 := by
      rw [div_le_iff₀ ht_pos]
      have hmul := mul_le_mul_of_nonneg_left h1 (half_pos hε).le
      have heq : (ε / 2) * (2 * (C + 1) / ε) = C + 1 := by field_simp [hε.ne']
      linarith
    exact (div_lt_div_of_pos_right (lt_add_one C) ht_pos).trans_le h2
  have htail_le : ((ε / 2) * ((t : ℝ) - T₁)) / (t : ℝ) ≤ ε / 2 := by
    rw [div_le_iff₀ ht_pos]; nlinarith [hT₁_pos]
  rw [Real.dist_eq]; linarith

private lemma timeAvg_toNNReal_mem_Icc {g : ℝ≥0 → ℝ} (hg : Continuous g)
    (h01 : ∀ s : ℝ≥0, g s ∈ Set.Icc (0 : ℝ) 1) {t : ℝ≥0} (ht : 0 < t) :
    timeAvg (fun s ↦ g s.toNNReal) (t : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr ht
  rw [timeAvg_def]
  have h_lo : 0 ≤ ∫ s in (0 : ℝ)..(t : ℝ), g s.toNNReal :=
    intervalIntegral.integral_nonneg ht_pos.le fun s _ ↦ (h01 s.toNNReal).1
  have h_hi : ∫ s in (0 : ℝ)..(t : ℝ), g s.toNNReal ≤ (t : ℝ) := by
    have hm := intervalIntegral.integral_mono_on ht_pos.le
      ((hg.comp continuous_real_toNNReal).intervalIntegrable (μ := volume) 0 t)
      intervalIntegrable_const fun s _ ↦ (h01 s.toNNReal).2
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
      Function.comp_apply] using hm
  refine ⟨mul_nonneg (one_div_nonneg.mpr ht_pos.le) h_lo, ?_⟩
  rw [one_div, inv_mul_le_one₀ ht_pos]; exact h_hi

private lemma contDiffOn_real_log_Ioi : ContDiffOn ℝ 2 Real.log (Set.Ioi 0) :=
  Real.contDiffOn_log.mono fun _ hx ↦ ne_of_gt hx

private lemma deriv2_real_log_of_pos {y : ℝ} (hy : 0 < y) :
    deriv (deriv Real.log) y = -(y ^ 2)⁻¹ := by
  rw [Real.deriv_log']
  exact (hasDerivAt_inv hy.ne').deriv

private lemma contDiffOn_logit_Ioo :
    ContDiffOn ℝ 2 (fun y : ℝ ↦ Real.log (y / (1 - y))) (Set.Ioo 0 1) :=
  ((contDiffOn_id (s := Set.Ioo (0 : ℝ) 1)).div (contDiffOn_const.sub contDiffOn_id)
    fun _ hy ↦ (sub_pos.mpr hy.2).ne').log fun _ hy ↦ (div_pos hy.1 (sub_pos.mpr hy.2)).ne'

private lemma deriv_logit_of_mem_Ioo {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (fun z : ℝ ↦ Real.log (z / (1 - z))) y = (y * (1 - y))⁻¹ := by
  have hy0 : y ≠ 0 := hy.1.ne'
  have hy1 : 1 - y ≠ 0 := (sub_pos.mpr hy.2).ne'
  have hev : (fun z : ℝ ↦ Real.log (z / (1 - z))) =ᶠ[𝓝 y]
      fun z : ℝ ↦ Real.log z - Real.log (1 - z) :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds hy) fun _ hz ↦
      Real.log_div hz.1.ne' (sub_pos.mpr hz.2).ne'
  have hd : HasDerivAt (fun z : ℝ ↦ Real.log z - Real.log (1 - z))
      (1 / id y - -1 / (1 - id y)) y :=
    ((hasDerivAt_id y).log hy0).sub (((hasDerivAt_id y).const_sub 1).log hy1)
  rw [hev.deriv_eq, hd.deriv]
  simp only [id_eq]; field_simp [hy0, hy1]; ring

private lemma deriv2_logit_of_mem_Ioo {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (deriv (fun z : ℝ ↦ Real.log (z / (1 - z)))) y = (2 * y - 1) / (y * (1 - y)) ^ 2 := by
  have hy0 : y ≠ 0 := hy.1.ne'
  have hy1 : 1 - y ≠ 0 := (sub_pos.mpr hy.2).ne'
  have hev : deriv (fun z : ℝ ↦ Real.log (z / (1 - z))) =ᶠ[𝓝 y] fun z : ℝ ↦ z⁻¹ + (1 - z)⁻¹ := by
    filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
    rw [deriv_logit_of_mem_Ioo hz]
    field_simp [hz.1.ne', (sub_pos.mpr hz.2).ne']; ring
  have hd2 : HasDerivAt (fun z : ℝ ↦ z⁻¹ + (1 - z)⁻¹)
      (-(y ^ 2)⁻¹ + -((1 - y) ^ 2)⁻¹ * -1) y :=
    (hasDerivAt_inv hy0).add ((hasDerivAt_inv hy1).comp y ((hasDerivAt_id y).const_sub 1))
  rw [hev.deriv_eq, hd2.deriv]; field_simp [hy0, hy1]; ring

private lemma limsup_ereal_le_of_eventually_le {u v : ℝ≥0 → ℝ} {a : ℝ}
    (hle : ∀ᶠ t : ℝ≥0 in atTop, u t ≤ v t) (hv : Tendsto v atTop (𝓝 a)) :
    Filter.limsup (fun t : ℝ≥0 ↦ ((u t : ℝ) : EReal)) atTop ≤ (a : EReal) :=
  (Filter.limsup_le_limsup (hle.mono fun _ ht ↦ EReal.coe_le_coe_iff.mpr ht)).trans_eq
    (EReal.tendsto_coe.mpr hv).limsup_eq

private lemma limsup_div_coe_lt_of_eventually_le {u v : ℝ≥0 → ℝ} {a : ℝ} (ha : a < 0)
    (hle : ∀ᶠ t : ℝ≥0 in atTop, u t / (t : ℝ) ≤ v t) (hv : Tendsto v atTop (𝓝 a)) :
    Filter.limsup (fun t : ℝ ↦ ((u t.toNNReal / t : ℝ) : EReal)) atTop < 0 := by
  have h_congr : Filter.limsup (fun t : ℝ ↦ ((u t.toNNReal / t : ℝ) : EReal)) atTop =
      Filter.limsup (fun t : ℝ ↦ ((u t.toNNReal / (t.toNNReal : ℝ) : ℝ) : EReal)) atTop :=
    limsup_congr ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by
      rw [Real.coe_toNNReal t ht])
  rw [h_congr]
  have hle' := (tendsto_real_toNNReal_atTop.eventually hle).mono fun _ ht ↦
    EReal.coe_le_coe_iff.mpr ht
  exact ((Filter.limsup_le_limsup hle').trans_eq
    (EReal.tendsto_coe.mpr (hv.comp tendsto_real_toNNReal_atTop)).limsup_eq).trans_lt
    (EReal.coe_lt_coe_iff.mpr ha)

private lemma liminf_div_coe_pos_of_eventually_ge {u v : ℝ≥0 → ℝ} {a : ℝ} (ha : 0 < a)
    (hge : ∀ᶠ t : ℝ≥0 in atTop, v t ≤ u t / (t : ℝ)) (hv : Tendsto v atTop (𝓝 a)) :
    0 < Filter.liminf (fun t : ℝ ↦ ((u t.toNNReal / t : ℝ) : EReal)) atTop := by
  have h_congr : Filter.liminf (fun t : ℝ ↦ ((u t.toNNReal / t : ℝ) : EReal)) atTop =
      Filter.liminf (fun t : ℝ ↦ ((u t.toNNReal / (t.toNNReal : ℝ) : ℝ) : EReal)) atTop :=
    liminf_congr ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by
      rw [Real.coe_toNNReal t ht])
  rw [h_congr]
  have hge' := (tendsto_real_toNNReal_atTop.eventually hge).mono fun _ ht ↦
    EReal.coe_le_coe_iff.mpr ht
  exact (EReal.coe_lt_coe_iff.mpr ha).trans_le
    ((EReal.tendsto_coe.mpr (hv.comp tendsto_real_toNNReal_atTop)).liminf_eq.symm.trans_le
      (Filter.liminf_le_liminf hge'))

end Helpers

/-! ### 1. Itô Log-Formula and Theorem `\ref{thm:diseasefree}` (`main_2.tex:269-355`) -/

section DiseaseFree

/-- **Itô log-formula for `I`**: if `(S, I, x)` is a coupled SIR-replicator solution with
`0 < I t ω` almost surely for all `t : ℝ≥0`, then up to `P`-indistinguishability,
$$\log I(t) - \log I(0) = \int_0^t \left(\beta S(s) - (\mu + \gamma) -
  \frac{1}{2}\sigma_1^2 S(s)^2\right)\,ds + \int_0^t \sigma_1 S(s)\,dW_1(s),$$
and the normalized martingale term vanishes almost surely as `t → ∞`. -/
theorem ae_log_I_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W₁ W₂ : ℝ≥0 → Ω → ℝ}
    {p : ModelParams} {S I x : ℝ≥0 → Ω → ℝ}
    (hsol : IsCoupledSIRSolution ℱ P W₁ W₂ p S I x)
    (hI_pos : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < I t ω) :
    (∀ᵐ ω ∂P, ∀ t : ℝ≥0, Real.log (I t ω) - Real.log (I 0 ω) =
      ∫ s in Ioc 0 t,
        (p.β * S s ω - (p.μ + p.γ) - (1 / 2) * p.σ₁ ^ 2 * (S s ω) ^ 2) ∂nnvolume +
        hsol.hW₁.localItoIntegral (fun s ω' ↦ p.σ₁ * S s ω') t ω) ∧
    (∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦
      hsol.hW₁.localItoIntegral (fun s ω' ↦ p.σ₁ * S s ω') t ω / (t : ℝ)) atTop (𝓝 0)) := by
  have := (hsol.hW₁.hasLaw_eval 0).isProbabilityMeasure
  have hito := hsol.hI_ito.comp_contDiffOn_indist isOpen_Ioi contDiffOn_real_log_Ioi hI_pos
  let H_bdd : ℝ≥0 → Ω → ℝ := fun s ω ↦ p.σ₁ * max 0 (min 1 (S s ω))
  let H_orig : ℝ≥0 → Ω → ℝ := fun s ω ↦
    deriv Real.log (I s ω) * p.sirDiffI (S s ω) (I s ω) (x s ω)
  let H_clean : ℝ≥0 → Ω → ℝ := fun s ω ↦ p.σ₁ * S s ω
  have hHbdd_pred : IsStronglyPredictable ℱ H_bdd :=
    (continuous_const.mul
      (continuous_const.max (continuous_const.min continuous_id))).comp_stronglyMeasurable
      hsol.hS_ito.isStronglyPredictable_X
  have hHbdd_bd : ∀ t ω, |H_bdd t ω| ≤ p.σ₁ := fun t ω ↦ by
    have h01 : 0 ≤ max 0 (min 1 (S t ω)) ∧ max 0 (min 1 (S t ω)) ≤ 1 :=
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    rw [abs_mul, abs_of_nonneg p.hσ₁, abs_of_nonneg h01.1]
    exact mul_le_of_le_one_right p.hσ₁ h01.2
  have hHbdd_loc : LocallyBrownianIntegrable ℱ P H_bdd := by
    refine ⟨hHbdd_pred, ?_⟩
    filter_upwards with ω T
    rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
    have : IsFiniteMeasure (nnvolume.restrict (Ioc 0 T)) :=
      ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
    exact MemLp.of_bound
      ((hHbdd_pred.mono ℱ.predictable_le_prod).measurable.comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      p.σ₁ (.of_forall fun s ↦ by simpa only [Real.norm_eq_abs] using hHbdd_bd s ω)
  have hHorig_pred : IsStronglyPredictable ℱ H_orig :=
    ((measurable_deriv Real.log).comp
      hsol.hI_ito.isStronglyPredictable_X.measurable).stronglyMeasurable.mul
      hsol.hI_ito.locallyBrownianIntegrable_diff.isStronglyPredictable
  have hHclean_pred : IsStronglyPredictable ℱ H_clean :=
    hsol.hS_ito.isStronglyPredictable_X.const_mul p.σ₁
  have heq_orig : hsol.hW₁.localItoIntegral H_bdd ≡ᵐ[P] hsol.hW₁.localItoIntegral H_orig := by
    refine hsol.hW₁.localItoIntegral_congr_indist hsol.hW₁_cont hHbdd_loc hHorig_pred fun T ↦ ?_
    filter_upwards [hsol.ae_in_simplex, hI_pos] with ω hsim hpos
    refine .of_forall fun s ↦ ?_
    have hs01 := mem_invariantSimplex_iff.mp (hsim s)
    dsimp only [H_bdd, H_orig]
    rw [min_eq_right (by linarith [hs01.2.2.1]), max_eq_right hs01.1,
      Real.deriv_log, ModelParams.sirDiffI_def]
    field_simp [(hpos s).ne']
  have heq_clean : hsol.hW₁.localItoIntegral H_bdd ≡ᵐ[P] hsol.hW₁.localItoIntegral H_clean := by
    refine hsol.hW₁.localItoIntegral_congr_indist hsol.hW₁_cont hHbdd_loc hHclean_pred fun T ↦ ?_
    filter_upwards [hsol.ae_in_simplex] with ω hsim
    refine .of_forall fun s ↦ ?_
    have hs01 := mem_invariantSimplex_iff.mp (hsim s)
    dsimp only [H_bdd, H_clean]
    rw [min_eq_right (by linarith [hs01.2.2.1]), max_eq_right hs01.1]
  have hslln_bdd : ∀ᵐ ω ∂P,
      Tendsto (fun t : ℝ≥0 ↦ hsol.hW₁.localItoIntegral H_bdd t ω / (t : ℝ)) atTop (𝓝 0) :=
    ae_tendsto_localItoIntegral_div_id_zero_of_bdd hsol.hW₁ hsol.hW₁_cont hHbdd_pred
      ⟨p.σ₁, hHbdd_bd⟩
  refine ⟨?_, ?_⟩
  · filter_upwards [hito, hI_pos, heq_orig, heq_clean] with ω hω hpos ho hc t
    have h1 := hω t
    have hInt : ∫ s in Ioc 0 t,
        (deriv Real.log (I s ω) * p.sirDriftI (S s ω) (I s ω) (x s ω) +
          (1 / 2) * deriv (deriv Real.log) (I s ω) *
            (p.sirDiffI (S s ω) (I s ω) (x s ω)) ^ 2) ∂nnvolume =
        ∫ s in Ioc 0 t,
          (p.β * S s ω - (p.μ + p.γ) - (1 / 2) * p.σ₁ ^ 2 * (S s ω) ^ 2) ∂nnvolume := by
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      rw [Real.deriv_log, deriv2_real_log_of_pos (hpos s),
        ModelParams.sirDriftI_def, ModelParams.sirDiffI_def]
      field_simp [(hpos s).ne']; ring
    have hM_eq : hsol.hW₁.localItoIntegral H_orig t ω = hsol.hW₁.localItoIntegral H_clean t ω :=
      (ho t).symm.trans (hc t)
    dsimp only [H_orig, H_clean] at hM_eq
    rw [hInt, hM_eq] at h1
    linarith
  · exact (hslln_bdd.and heq_clean).mono fun ω ⟨hlim, hc⟩ ↦ hlim.congr fun t ↦ by rw [hc t]

private lemma ae_asymptotic_I_of_drift_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W₁ W₂ : ℝ≥0 → Ω → ℝ}
    {p : ModelParams} {S I x : ℝ≥0 → Ω → ℝ}
    (hsol : IsCoupledSIRSolution ℱ P W₁ W₂ p S I x)
    (hI_pos : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < I t ω) {c : ℝ} (hc : 0 < c)
    (hbound : ∀ᵐ ω ∂P, ∀ s : ℝ≥0,
      p.β * S s ω - (p.μ + p.γ) - (1 / 2) * p.σ₁ ^ 2 * (S s ω) ^ 2 ≤ -c) :
    (∀ᵐ ω ∂P, Filter.limsup
      (fun t : ℝ≥0 ↦ ((Real.log (I t ω) / (t : ℝ) : ℝ) : EReal)) atTop ≤ (-c : EReal)) ∧
    IsASExponentiallyStableAtZero P I ∧
    (∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ I t ω) atTop (𝓝 0)) := by
  obtain ⟨hlog_eq, hM_zero⟩ := ae_log_I_eq hsol hI_pos
  have hboth : ∀ᵐ ω ∂P,
      Filter.limsup (fun t : ℝ≥0 ↦ ((Real.log (I t ω) / (t : ℝ) : ℝ) : EReal)) atTop ≤
        (-c : EReal) ∧
      Tendsto (fun t : ℝ≥0 ↦ I t ω) atTop (𝓝 0) := by
    filter_upwards [hlog_eq, hM_zero, hbound, hsol.hS_ito.ae_continuous_X, hI_pos]
      with ω hω hM hbd hcS hpos
    let M : ℝ≥0 → ℝ := fun t ↦ hsol.hW₁.localItoIntegral (fun s ω' ↦ p.σ₁ * S s ω') t ω
    have h_ev : ∀ᶠ t : ℝ≥0 in atTop, Real.log (I t ω) / (t : ℝ) ≤
        -c + (Real.log (I 0 ω) + M t) / (t : ℝ) := by
      refine (eventually_ge_atTop (1 : ℝ≥0)).mono fun t ht ↦ ?_
      have ht_pos : (0 : ℝ) < (t : ℝ) := lt_of_lt_of_le zero_lt_one (by exact_mod_cast ht)
      have hc_int : Continuous (fun s : ℝ≥0 ↦
          p.β * S s ω - (p.μ + p.γ) - (1 / 2) * p.σ₁ ^ 2 * (S s ω) ^ 2) :=
        ((continuous_const.mul hcS).sub continuous_const).sub
          (continuous_const.mul (hcS.pow 2))
      have h_mono := setIntegral_mono_on (integrableOn_Ioc_nnvolume_of_continuous hc_int t)
        (integrableOn_Ioc_nnvolume_of_continuous continuous_const t) measurableSet_Ioc
        fun s _ ↦ hbd s
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero,
        ENNReal.coe_toReal] at h_mono
      have h_div := div_le_div_of_nonneg_right (by linarith [hω t] :
        Real.log (I t ω) ≤ Real.log (I 0 ω) + (t : ℝ) * (-c) + M t) ht_pos.le
      have h_eq : (Real.log (I 0 ω) + (t : ℝ) * (-c) + M t) / (t : ℝ) =
          -c + (Real.log (I 0 ω) + M t) / (t : ℝ) := by field_simp [ht_pos.ne']; ring
      linarith
    have h_tendsto : Tendsto (fun t : ℝ≥0 ↦ -c + (Real.log (I 0 ω) + M t) / (t : ℝ))
        atTop (𝓝 (-c)) := by
      have h1 : Tendsto (fun t : ℝ≥0 ↦ (Real.log (I 0 ω) + M t) / (t : ℝ)) atTop (𝓝 0) := by
        simpa [add_div] using
          (tendsto_const_nhds.div_atTop tendsto_nnreal_coe_atTop).add hM
      simpa using tendsto_const_nhds.add h1
    have hx_real := Asymptotics.tendsto_zero_of_limsup_log_div_lt_zero
      (.of_forall fun t ↦ hpos t.toNNReal)
      (limsup_div_coe_lt_of_eventually_le (u := fun t ↦ Real.log (I t ω))
        (neg_lt_zero.mpr hc) h_ev h_tendsto)
    exact ⟨limsup_ereal_le_of_eventually_le h_ev h_tendsto,
      (hx_real.comp tendsto_nnreal_coe_atTop).congr fun t ↦ by simp⟩
  have hlimsup := hboth.mono fun _ h ↦ h.1
  exact ⟨hlimsup, ⟨c, hc, hlimsup⟩, hboth.mono fun _ h ↦ h.2⟩

/-- **Theorem `\ref{thm:diseasefree}`, Case `(C.I)` (`\eqref{limsup1}`)**:
if `p.σ₁ ^ 2 / p.β > max 1 (p.R₀ / 2)` and `0 < I t ω` almost surely for all `t : ℝ≥0`, then
`limsup_{t → ∞} log(I(t)) / t ≤ -(β(μ + γ) / σ₁²) (σ₁² / β - R₀ / 2) < 0` almost surely,
so `I` is almost surely exponentially stable at `0` and `I(t) → 0` almost surely. -/
theorem disease_free_case_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W₁ W₂ : ℝ≥0 → Ω → ℝ}
    {p : ModelParams} {S I x : ℝ≥0 → Ω → ℝ}
    (hsol : IsCoupledSIRSolution ℱ P W₁ W₂ p S I x)
    (hI_pos : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < I t ω)
    (hcond : p.σ₁ ^ 2 / p.β > max 1 (p.R₀ / 2)) :
    (∀ᵐ ω ∂P, Filter.limsup (fun t : ℝ≥0 ↦ ((Real.log (I t ω) / (t : ℝ) : ℝ) : EReal)) atTop ≤
      (-(p.β * (p.μ + p.γ) / p.σ₁ ^ 2 * (p.σ₁ ^ 2 / p.β - p.R₀ / 2)) : EReal)) ∧
    0 < p.β * (p.μ + p.γ) / p.σ₁ ^ 2 * (p.σ₁ ^ 2 / p.β - p.R₀ / 2) ∧
    IsASExponentiallyStableAtZero P I ∧
    (∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ I t ω) atTop (𝓝 0)) := by
  have h1 : 1 < p.σ₁ ^ 2 / p.β := (le_max_left 1 (p.R₀ / 2)).trans_lt hcond
  have hσ₁_sq_pos : 0 < p.σ₁ ^ 2 := by have := (one_lt_div p.hβ).mp h1; linarith [p.hβ]
  have hσ₁_ne : p.σ₁ ≠ 0 := by intro h0; simp [h0] at hσ₁_sq_pos
  have hμγ_pos : 0 < p.μ + p.γ := add_pos_of_pos_of_nonneg p.hμ p.hγ
  let c : ℝ := p.β * (p.μ + p.γ) / p.σ₁ ^ 2 * (p.σ₁ ^ 2 / p.β - p.R₀ / 2)
  have hc_pos : 0 < c := by
    have hdiff : 0 < p.σ₁ ^ 2 / p.β - p.R₀ / 2 :=
      sub_pos.mpr ((le_max_right 1 (p.R₀ / 2)).trans_lt hcond)
    have := p.hβ; dsimp only [c]; positivity
  have hc_eq : c = (p.μ + p.γ) - p.β ^ 2 / (2 * p.σ₁ ^ 2) := by
    dsimp only [c]; rw [ModelParams.R₀_def]; field_simp [p.hβ.ne', hμγ_pos.ne', hσ₁_sq_pos.ne']
  have hbd : ∀ᵐ ω ∂P, ∀ s : ℝ≥0,
      p.β * S s ω - (p.μ + p.γ) - (1 / 2) * p.σ₁ ^ 2 * (S s ω) ^ 2 ≤ -c := by
    filter_upwards with ω s
    have hsq : 0 ≤ (p.σ₁ * S s ω - p.β / p.σ₁) ^ 2 := sq_nonneg _
    have h_id : p.β ^ 2 / (2 * p.σ₁ ^ 2) - (p.β * S s ω - (1 / 2) * p.σ₁ ^ 2 * (S s ω) ^ 2) =
        (1 / 2) * (p.σ₁ * S s ω - p.β / p.σ₁) ^ 2 := by field_simp [hσ₁_ne]; ring
    linarith [hc_eq]
  obtain ⟨hlim, hstab, hzero⟩ := ae_asymptotic_I_of_drift_le hsol hI_pos hc_pos hbd
  exact ⟨hlim, hc_pos, hstab, hzero⟩

/-- **Theorem `\ref{thm:diseasefree}`, Case `(C.II)` (`\eqref{limsup2}`)**:
if `p.R₀s < 1`, `p.σ₁ ^ 2 ≤ p.β`, and `0 < I t ω` almost surely for all `t : ℝ≥0`, then
`limsup_{t → ∞} log(I(t)) / t ≤ -(μ + γ + σ₁² / 2) (1 - R₀^s) < 0` almost surely,
so `I` is almost surely exponentially stable at `0` and `I(t) → 0` almost surely. -/
theorem disease_free_case_two {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W₁ W₂ : ℝ≥0 → Ω → ℝ}
    {p : ModelParams} {S I x : ℝ≥0 → Ω → ℝ}
    (hsol : IsCoupledSIRSolution ℱ P W₁ W₂ p S I x)
    (hI_pos : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < I t ω)
    (hR0s : p.R₀s < 1) (hσ₁ : p.σ₁ ^ 2 ≤ p.β) :
    (∀ᵐ ω ∂P, Filter.limsup (fun t : ℝ≥0 ↦ ((Real.log (I t ω) / (t : ℝ) : ℝ) : EReal)) atTop ≤
      (-((p.μ + p.γ + (1 / 2) * p.σ₁ ^ 2) * (1 - p.R₀s)) : EReal)) ∧
    0 < (p.μ + p.γ + (1 / 2) * p.σ₁ ^ 2) * (1 - p.R₀s) ∧
    IsASExponentiallyStableAtZero P I ∧
    (∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ I t ω) atTop (𝓝 0)) := by
  have hden_pos : 0 < p.μ + p.γ + (1 / 2) * p.σ₁ ^ 2 := by
    have := p.hμ; have := p.hγ; positivity
  let c : ℝ := (p.μ + p.γ + (1 / 2) * p.σ₁ ^ 2) * (1 - p.R₀s)
  have hc_pos : 0 < c := mul_pos hden_pos (sub_pos.mpr hR0s)
  have hc_eq : c = p.μ + p.γ + (1 / 2) * p.σ₁ ^ 2 - p.β := by
    dsimp only [c]; rw [ModelParams.R₀s_def, mul_sub, mul_one, mul_div_cancel₀ _ hden_pos.ne']
  have hbd : ∀ᵐ ω ∂P, ∀ s : ℝ≥0,
      p.β * S s ω - (p.μ + p.γ) - (1 / 2) * p.σ₁ ^ 2 * (S s ω) ^ 2 ≤ -c := by
    filter_upwards [hsol.ae_in_simplex] with ω hsim s
    have hs := mem_invariantSimplex_iff.mp (hsim s)
    have h_id : (p.β - (1 / 2) * p.σ₁ ^ 2) -
        (p.β * S s ω - (1 / 2) * p.σ₁ ^ 2 * (S s ω) ^ 2) =
        (1 - S s ω) * (p.β - (1 / 2) * p.σ₁ ^ 2 * (1 + S s ω)) := by ring
    have hfac1 : 0 ≤ 1 - S s ω := by linarith [hs.2.1, hs.2.2.1]
    have hfac2 : 0 ≤ p.β - (1 / 2) * p.σ₁ ^ 2 * (1 + S s ω) := by
      have : 1 + S s ω ≤ 2 := by linarith [hs.2.1, hs.2.2.1]
      nlinarith [sq_nonneg p.σ₁, hs.1]
    linarith [mul_nonneg hfac1 hfac2, hc_eq]
  obtain ⟨hlim, hstab, hzero⟩ := ae_asymptotic_I_of_drift_le hsol hI_pos hc_pos hbd
  exact ⟨hlim, hc_pos, hstab, hzero⟩

/-- **Theorem `\ref{thm:diseasefree}`**: if either `R₀^s < 1 ∧ σ₁² ≤ β` or
`σ₁² / β > max 1 (R₀ / 2)`, then `I` is almost surely exponentially stable at `0` and
`I(t) → 0` almost surely as `t → ∞`. -/
theorem thm_disease_free {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W₁ W₂ : ℝ≥0 → Ω → ℝ}
    {p : ModelParams} {S I x : ℝ≥0 → Ω → ℝ}
    (hsol : IsCoupledSIRSolution ℱ P W₁ W₂ p S I x)
    (hI_pos : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < I t ω)
    (hcond : (p.R₀s < 1 ∧ p.σ₁ ^ 2 ≤ p.β) ∨ p.σ₁ ^ 2 / p.β > max 1 (p.R₀ / 2)) :
    IsASExponentiallyStableAtZero P I ∧
    (∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ I t ω) atTop (𝓝 0)) := by
  rcases hcond with ⟨hR0s, hσ₁⟩ | hC1
  · obtain ⟨-, -, hstab, hzero⟩ := disease_free_case_two hsol hI_pos hR0s hσ₁
    exact ⟨hstab, hzero⟩
  · obtain ⟨-, -, hstab, hzero⟩ := disease_free_case_one hsol hI_pos hC1
    exact ⟨hstab, hzero⟩

end DiseaseFree

/-! ### 2. Log-Odds Itô Formula and Theorem `\ref{thm:vax}` (`main_2.tex:370-400`) -/

section Vaccination

/-- **Itô log-odds formula for `x`**: if `(S, I, x)` is a coupled SIR-replicator solution with
`x t ω ∈ (0, 1)` almost surely for all `t : ℝ≥0`, then up to `P`-indistinguishability,
$$\log \frac{x(t)}{1 - x(t)} - \log \frac{x(0)}{1 - x(0)} =
  \int_0^t \kappa \left(-\kappa \frac{\sigma_2^2 - \sigma_3^2}{2} - \delta - \omega +
    2\delta x(s) + I(s)\right)\,ds + \kappa\sqrt{\sigma_2^2 + \sigma_3^2}\,(W_2(t) - W_2(0)),$$
and the normalized Brownian term vanishes almost surely as `t → ∞`. -/
theorem ae_logit_x_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W₁ W₂ : ℝ≥0 → Ω → ℝ}
    {p : ModelParams} {S I x : ℝ≥0 → Ω → ℝ}
    (hsol : IsCoupledSIRSolution ℱ P W₁ W₂ p S I x)
    (hx_in : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, x t ω ∈ Set.Ioo (0 : ℝ) 1) :
    (∀ᵐ ω ∂P, ∀ t : ℝ≥0, Real.log (x t ω / (1 - x t ω)) - Real.log (x 0 ω / (1 - x 0 ω)) =
      ∫ s in Ioc 0 t, p.κ *
        (-p.κ * (p.σ₂ ^ 2 - p.σ₃ ^ 2) / 2 - p.δ - p.ω + 2 * p.δ * x s ω + I s ω) ∂nnvolume +
        p.κ * Real.sqrt (p.σ₂ ^ 2 + p.σ₃ ^ 2) * (W₂ t ω - W₂ 0 ω)) ∧
    (∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦
      (p.κ * Real.sqrt (p.σ₂ ^ 2 + p.σ₃ ^ 2) * (W₂ t ω - W₂ 0 ω)) / (t : ℝ)) atTop (𝓝 0)) := by
  have := (hsol.hW₂.hasLaw_eval 0).isProbabilityMeasure
  have hito := hsol.hx_ito.comp_contDiffOn_indist isOpen_Ioo contDiffOn_logit_Ioo hx_in
  let logit : ℝ → ℝ := fun y ↦ Real.log (y / (1 - y))
  let c_diff : ℝ := p.κ * Real.sqrt (p.σ₂ ^ 2 + p.σ₃ ^ 2)
  let H_const : ℝ≥0 → Ω → ℝ := fun _ _ ↦ c_diff
  let H_orig : ℝ≥0 → Ω → ℝ := fun s ω ↦
    deriv logit (x s ω) * p.sirDiffX (S s ω) (I s ω) (x s ω)
  have hHconst_loc : LocallyBrownianIntegrable ℱ P H_const :=
    (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const
  have hHorig_pred : IsStronglyPredictable ℱ H_orig :=
    ((measurable_deriv logit).comp
      hsol.hx_ito.isStronglyPredictable_X.measurable).stronglyMeasurable.mul
      hsol.hx_ito.locallyBrownianIntegrable_diff.isStronglyPredictable
  have heq_const : hsol.hW₂.localItoIntegral H_const ≡ᵐ[P] hsol.hW₂.localItoIntegral H_orig := by
    refine hsol.hW₂.localItoIntegral_congr_indist hsol.hW₂_cont hHconst_loc hHorig_pred fun T ↦ ?_
    filter_upwards [hx_in] with ω hxω
    refine .of_forall fun s ↦ ?_
    dsimp only [H_const, H_orig, c_diff, logit]
    rw [deriv_logit_of_mem_Ioo (hxω s), ModelParams.sirDiffX_def]
    field_simp [(hxω s).1.ne', (sub_pos.mpr (hxω s).2).ne']
  have hconst_bm : hsol.hW₂.localItoIntegral H_const ≡ᵐ[P]
      fun t ω ↦ c_diff * (W₂ t ω - W₂ 0 ω) :=
    hsol.hW₂.localItoIntegral_const_indist hsol.hW₂_cont (ξ := fun _ ↦ c_diff)
      stronglyMeasurable_const
  have hW₂_zero := ae_tendsto_brownian_div_id_zero hsol.hW₂ hsol.hW₂_cont
  refine ⟨?_, ?_⟩
  · filter_upwards [hito, hx_in, heq_const, hconst_bm] with ω hω hxω hc hbm t
    have h1 := hω t
    have hInt : ∫ s in Ioc 0 t,
        (deriv logit (x s ω) * p.sirDriftX (S s ω) (I s ω) (x s ω) +
          (1 / 2) * deriv (deriv logit) (x s ω) *
            (p.sirDiffX (S s ω) (I s ω) (x s ω)) ^ 2) ∂nnvolume =
        ∫ s in Ioc 0 t, p.κ *
          (-p.κ * (p.σ₂ ^ 2 - p.σ₃ ^ 2) / 2 - p.δ - p.ω + 2 * p.δ * x s ω + I s ω)
          ∂nnvolume := by
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      have hxs := hxω s
      have hsq : Real.sqrt (p.σ₂ ^ 2 + p.σ₃ ^ 2) ^ 2 = p.σ₂ ^ 2 + p.σ₃ ^ 2 :=
        Real.sq_sqrt (by positivity)
      dsimp only [logit]
      rw [deriv_logit_of_mem_Ioo hxs, deriv2_logit_of_mem_Ioo hxs,
        ModelParams.sirDriftX_def, ModelParams.sirDiffX_def]
      calc (x s ω * (1 - x s ω))⁻¹ * (p.κ * x s ω * (1 - x s ω) *
            (-p.ω + I s ω + p.δ * (2 * x s ω - 1) +
              p.κ * (p.σ₃ ^ 2 - (p.σ₂ ^ 2 + p.σ₃ ^ 2) * x s ω))) +
            (1 / 2) * ((2 * x s ω - 1) / (x s ω * (1 - x s ω)) ^ 2) *
              (p.κ * Real.sqrt (p.σ₂ ^ 2 + p.σ₃ ^ 2) * x s ω * (1 - x s ω)) ^ 2
          = p.κ * (-p.ω + I s ω + p.δ * (2 * x s ω - 1) +
              p.κ * (p.σ₃ ^ 2 - (p.σ₂ ^ 2 + p.σ₃ ^ 2) * x s ω)) +
              (1 / 2) * (2 * x s ω - 1) * p.κ ^ 2 *
                Real.sqrt (p.σ₂ ^ 2 + p.σ₃ ^ 2) ^ 2 := by
            field_simp [hxs.1.ne', (sub_pos.mpr hxs.2).ne']
        _ = p.κ * (-p.κ * (p.σ₂ ^ 2 - p.σ₃ ^ 2) / 2 -
            p.δ - p.ω + 2 * p.δ * x s ω + I s ω) := by
            rw [hsq]; ring
    have hM_eq : hsol.hW₂.localItoIntegral H_orig t ω = c_diff * (W₂ t ω - W₂ 0 ω) :=
      (hc t).symm.trans (hbm t)
    dsimp only [H_orig, logit] at hM_eq
    change Real.log (x t ω / (1 - x t ω)) = _ at h1
    rw [hInt, hM_eq] at h1; linarith
  · filter_upwards [hW₂_zero] with ω hW₂
    have hsub : Tendsto (fun t : ℝ≥0 ↦ c_diff * (W₂ t ω / (t : ℝ) - W₂ 0 ω / (t : ℝ)))
        atTop (𝓝 0) := by
      simpa using (hW₂.sub (tendsto_const_nhds.div_atTop tendsto_nnreal_coe_atTop)).const_mul c_diff
    exact hsub.congr fun t ↦ by ring

private lemma ae_logit_x_div_id_formula {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W₁ W₂ : ℝ≥0 → Ω → ℝ}
    {p : ModelParams} {S I x : ℝ≥0 → Ω → ℝ}
    (hsol : IsCoupledSIRSolution ℱ P W₁ W₂ p S I x)
    (hx_in : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, x t ω ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t →
      Real.log (x t ω / (1 - x t ω)) / (t : ℝ) =
        Real.log (x 0 ω / (1 - x 0 ω)) / (t : ℝ) +
          p.κ * (-p.κ * (p.σ₂ ^ 2 - p.σ₃ ^ 2) / 2 - p.δ - p.ω +
            2 * p.δ * timeAvg (fun s ↦ x s.toNNReal ω) (t : ℝ) +
            timeAvg (fun s ↦ I s.toNNReal ω) (t : ℝ)) +
          (p.κ * Real.sqrt (p.σ₂ ^ 2 + p.σ₃ ^ 2) * (W₂ t ω - W₂ 0 ω)) / (t : ℝ) := by
  obtain ⟨hlog, -⟩ := ae_logit_x_eq hsol hx_in
  filter_upwards [hlog, hsol.hx_ito.ae_continuous_X, hsol.hI_ito.ae_continuous_X]
    with ω hω hcx hcI t ht
  have ht_pos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr ht
  let c₀ : ℝ := -p.κ * (p.σ₂ ^ 2 - p.σ₃ ^ 2) / 2 - p.δ - p.ω
  have h1 : IntervalIntegrable (fun _ : ℝ ↦ c₀) volume 0 (t : ℝ) := intervalIntegrable_const
  have h2 : IntervalIntegrable (fun s : ℝ ↦ 2 * p.δ * x s.toNNReal ω) volume 0 (t : ℝ) :=
    (continuous_const.mul (hcx.comp continuous_real_toNNReal)).intervalIntegrable 0 t
  have h3 : IntervalIntegrable (fun s : ℝ ↦ I s.toNNReal ω) volume 0 (t : ℝ) :=
    (hcI.comp continuous_real_toNNReal).intervalIntegrable 0 t
  have hInt : ∫ s in Ioc 0 t, p.κ * (c₀ + 2 * p.δ * x s ω + I s ω) ∂nnvolume =
      (t : ℝ) * (p.κ * (c₀ + 2 * p.δ * timeAvg (fun s ↦ x s.toNNReal ω) (t : ℝ) +
        timeAvg (fun s ↦ I s.toNNReal ω) (t : ℝ))) := by
    rw [integral_Ioc_nnvolume_eq_intervalIntegral
      (fun s : ℝ≥0 ↦ p.κ * (c₀ + 2 * p.δ * x s ω + I s ω)) t,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_add (h1.add h2) h3,
      intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul, intervalIntegral.integral_const_mul, timeAvg_def, timeAvg_def]
    field_simp [ht_pos.ne']
  have h_eq := hω t
  change Real.log (x t ω / (1 - x t ω)) - Real.log (x 0 ω / (1 - x 0 ω)) =
    (∫ s in Ioc 0 t, p.κ * (c₀ + 2 * p.δ * x s ω + I s ω) ∂nnvolume) +
      p.κ * Real.sqrt (p.σ₂ ^ 2 + p.σ₃ ^ 2) * (W₂ t ω - W₂ 0 ω) at h_eq
  rw [hInt] at h_eq
  have h_eq' : Real.log (x t ω / (1 - x t ω)) = Real.log (x 0 ω / (1 - x 0 ω)) +
      (t : ℝ) * (p.κ * (c₀ + 2 * p.δ * timeAvg (fun s ↦ x s.toNNReal ω) (t : ℝ) +
        timeAvg (fun s ↦ I s.toNNReal ω) (t : ℝ))) +
      p.κ * Real.sqrt (p.σ₂ ^ 2 + p.σ₃ ^ 2) * (W₂ t ω - W₂ 0 ω) := by linarith
  rw [h_eq', add_div, add_div, mul_div_cancel_left₀ _ ht_pos.ne']

private lemma ae_tendsto_logit_div_id_of_limits {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W₁ W₂ : ℝ≥0 → Ω → ℝ}
    {p : ModelParams} {S I x : ℝ≥0 → Ω → ℝ}
    (hsol : IsCoupledSIRSolution ℱ P W₁ W₂ p S I x)
    (hx_in : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, x t ω ∈ Set.Ioo (0 : ℝ) 1) {x_lim I_lim : ℝ}
    (hx_lim : ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ x t ω) atTop (𝓝 x_lim))
    (hI_lim : ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ timeAvg (fun s ↦ I s.toNNReal ω) (t : ℝ))
      atTop (𝓝 I_lim)) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ Real.log (x t ω / (1 - x t ω)) / (t : ℝ)) atTop
      (𝓝 (p.κ * (-p.κ * (p.σ₂ ^ 2 - p.σ₃ ^ 2) / 2 - p.δ - p.ω +
        2 * p.δ * x_lim + I_lim))) := by
  obtain ⟨-, hW₂_zero⟩ := ae_logit_x_eq hsol hx_in
  filter_upwards [ae_logit_x_div_id_formula hsol hx_in, hW₂_zero, hx_lim, hI_lim,
    hsol.hx_ito.ae_continuous_X] with ω hω hW₂ hxω hIω hcx
  have hx_avg := tendsto_timeAvg_toNNReal_of_tendsto hcx hxω
  have h0 : Tendsto (fun t : ℝ≥0 ↦ Real.log (x 0 ω / (1 - x 0 ω)) / (t : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_nnreal_coe_atTop
  have hmid : Tendsto (fun t : ℝ≥0 ↦ p.κ * (-p.κ * (p.σ₂ ^ 2 - p.σ₃ ^ 2) / 2 - p.δ - p.ω +
      2 * p.δ * timeAvg (fun s ↦ x s.toNNReal ω) (t : ℝ) +
      timeAvg (fun s ↦ I s.toNNReal ω) (t : ℝ))) atTop
      (𝓝 (p.κ * (-p.κ * (p.σ₂ ^ 2 - p.σ₃ ^ 2) / 2 - p.δ - p.ω + 2 * p.δ * x_lim + I_lim))) :=
    ((tendsto_const_nhds.add (hx_avg.const_mul (2 * p.δ))).add hIω).const_mul p.κ
  have hrhs := (h0.add hmid).add hW₂
  rw [zero_add, add_zero] at hrhs
  exact hrhs.congr' ((eventually_ge_atTop (1 : ℝ≥0)).mono fun t ht ↦
    (hω t (lt_of_lt_of_le zero_lt_one ht)).symm)

private lemma ae_tendsto_S_I_zero_of_ae_tendsto_x_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W₁ W₂ : ℝ≥0 → Ω → ℝ}
    {p : ModelParams} {S I x : ℝ≥0 → Ω → ℝ}
    (hsol : IsCoupledSIRSolution ℱ P W₁ W₂ p S I x)
    (hx_one : ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ x t ω) atTop (𝓝 1)) :
    (∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ I t ω) atTop (𝓝 0)) ∧
    (∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ S t ω) atTop (𝓝 0)) := by
  have hSI := hsol.hS_ito.add hsol.hI_ito
  have hdiff0 : ((fun t ω ↦ p.sirDiffS (S t ω) (I t ω) (x t ω)) +
      fun t ω ↦ p.sirDiffI (S t ω) (I t ω) (x t ω)) = 0 := by
    ext t ω; simp [ModelParams.sirDiffS_def, ModelParams.sirDiffI_def]
  have hSI_eq : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, S t ω + I t ω = S 0 ω + I 0 ω +
      ∫ s in Ioc 0 t, (p.μ * (1 - x s ω) - p.μ * (S s ω + I s ω) - p.γ * I s ω) ∂nnvolume := by
    filter_upwards [hSI.eq_indist, hSI.isFilteredPreBrownian.localItoIntegral_zero_indist
      hsol.hW₁_cont] with ω hω hz t
    have ht := hω t
    simp only [Pi.add_apply] at ht
    have hzt : hSI.isFilteredPreBrownian.localItoIntegral
        ((fun t ω ↦ p.sirDiffS (S t ω) (I t ω) (x t ω)) +
          fun t ω ↦ p.sirDiffI (S t ω) (I t ω) (x t ω)) t ω = 0 := by
      have h1 := congrArg (fun g ↦ hSI.isFilteredPreBrownian.localItoIntegral g t ω) hdiff0
      simpa using h1.trans (hz t)
    rw [hzt, add_zero] at ht
    have hInt : ∫ s in Ioc 0 t,
        (p.sirDriftS (S s ω) (I s ω) (x s ω) +
          p.sirDriftI (S s ω) (I s ω) (x s ω)) ∂nnvolume =
        ∫ s in Ioc 0 t,
          (p.μ * (1 - x s ω) - p.μ * (S s ω + I s ω) - p.γ * I s ω) ∂nnvolume :=
      setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by
        rw [ModelParams.sirDriftS_def, ModelParams.sirDriftI_def]; ring
    rwa [hInt] at ht
  have hboth : ∀ᵐ ω ∂P,
      Tendsto (fun t : ℝ≥0 ↦ I t ω) atTop (𝓝 0) ∧
      Tendsto (fun t : ℝ≥0 ↦ S t ω) atTop (𝓝 0) := by
    filter_upwards [hSI_eq, hx_one, hsol.ae_in_simplex, hsol.hS_ito.ae_continuous_X,
      hsol.hI_ito.ae_continuous_X, hsol.hx_ito.ae_continuous_X]
      with ω hω hx1 hsim hcS hcI hcx
    let f : ℝ → ℝ := fun s ↦ p.μ * (1 - x s.toNNReal ω) -
      p.μ * (S s.toNNReal ω + I s.toNNReal ω) - p.γ * I s.toNNReal ω
    have hf_cont : Continuous f :=
      ((continuous_const.mul (continuous_const.sub (hcx.comp continuous_real_toNNReal))).sub
        (continuous_const.mul ((hcS.comp continuous_real_toNNReal).add
          (hcI.comp continuous_real_toNNReal)))).sub
        (continuous_const.mul (hcI.comp continuous_real_toNNReal))
    let Y_ext : ℝ → ℝ := fun t ↦ S 0 ω + I 0 ω + ∫ s in (0 : ℝ)..t, f s
    have hY_eq : ∀ t : ℝ, 0 ≤ t → Y_ext t = S t.toNNReal ω + I t.toNNReal ω := fun t ht ↦ by
      have h1 := hω t.toNNReal
      rw [integral_Ioc_nnvolume_eq_intervalIntegral] at h1
      simpa only [Y_ext, f, Real.toNNReal_coe, Real.coe_toNNReal t ht] using h1.symm
    have hY_deriv : ∀ t : ℝ, HasDerivAt Y_ext (f t) t := fun t ↦
      (intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable 0 t)
        (hf_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hf_cont.continuousAt).const_add _
    have hY_cont : Continuous Y_ext :=
      continuous_const.add (intervalIntegral.continuous_primitive
        (fun a b ↦ hf_cont.intervalIntegrable a b) 0)
    let Z : ℝ → ℝ := fun t ↦ Real.exp (p.μ * t) * Y_ext t
    let Z' : ℝ → ℝ := fun t ↦ Real.exp (p.μ * t) * (p.μ * Y_ext t + f t)
    have hZ_deriv : ∀ t : ℝ, HasDerivAt Z (Z' t) t := fun t ↦ by
      have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (p.μ * s)) (p.μ * Real.exp (p.μ * t)) t := by
        simpa [mul_comm] using ((hasDerivAt_id t).const_mul p.μ).exp
      convert hexp.mul (hY_deriv t) using 1; dsimp only [Z']; ring
    have hZ'_cont : Continuous Z' :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        ((continuous_const.mul hY_cont).add hf_cont)
    let h : ℝ → ℝ := fun s ↦ 1 - x s.toNNReal ω
    have hh_cont : Continuous h := continuous_const.sub (hcx.comp continuous_real_toNNReal)
    let E : ℝ → ℝ := fun t ↦ Real.exp (-p.μ * t) * ∫ s in (0 : ℝ)..t, Real.exp (p.μ * s) * h s
    have hY_bound : ∀ t : ℝ, 0 ≤ t →
        S t.toNNReal ω + I t.toNNReal ω ≤ Real.exp (-p.μ * t) * (S 0 ω + I 0 ω) + p.μ * E t := by
      intro t ht
      have hftc := (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hZ_deriv s)
        (hZ'_cont.intervalIntegrable 0 t)).symm
      have hint_rhs : IntervalIntegrable (fun s : ℝ ↦ Real.exp (p.μ * s) * (p.μ * h s))
          volume 0 t :=
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          (continuous_const.mul hh_cont)).intervalIntegrable 0 t
      have hmono : ∫ s in (0 : ℝ)..t, Z' s ≤
          ∫ s in (0 : ℝ)..t, Real.exp (p.μ * s) * (p.μ * h s) := by
        refine intervalIntegral.integral_mono_on ht (hZ'_cont.intervalIntegrable 0 t) hint_rhs
          fun s hs ↦ ?_
        dsimp only [Z', h, f]; rw [hY_eq s hs.1]
        have hIs : 0 ≤ I s.toNNReal ω := (mem_invariantSimplex_iff.mp (hsim s.toNNReal)).2.1
        exact mul_le_mul_of_nonneg_left (by nlinarith [p.hγ]) (Real.exp_pos _).le
      have hZ0 : Z 0 = S 0 ω + I 0 ω := by
        simp only [Z, mul_zero, Real.exp_zero, one_mul, hY_eq 0 le_rfl, Real.toNNReal_zero]
      have hZt : Z t = Real.exp (p.μ * t) * (S t.toNNReal ω + I t.toNNReal ω) := by
        simp only [Z, hY_eq t ht]
      have hInt_mul : ∫ s in (0 : ℝ)..t, Real.exp (p.μ * s) * (p.μ * h s) =
          p.μ * ∫ s in (0 : ℝ)..t, Real.exp (p.μ * s) * h s := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun s _ ↦ by ring
      have hZ_le : Real.exp (p.μ * t) * (S t.toNNReal ω + I t.toNNReal ω) ≤
          (S 0 ω + I 0 ω) + p.μ * ∫ s in (0 : ℝ)..t, Real.exp (p.μ * s) * h s := by linarith
      have hexp_inv : Real.exp (-p.μ * t) * Real.exp (p.μ * t) = 1 := by
        rw [← Real.exp_add]; simp
      calc S t.toNNReal ω + I t.toNNReal ω
          = Real.exp (-p.μ * t) * (Real.exp (p.μ * t) * (S t.toNNReal ω + I t.toNNReal ω)) := by
            rw [← mul_assoc, hexp_inv, one_mul]
        _ ≤ Real.exp (-p.μ * t) * ((S 0 ω + I 0 ω) +
              p.μ * ∫ s in (0 : ℝ)..t, Real.exp (p.μ * s) * h s) :=
            mul_le_mul_of_nonneg_left hZ_le (Real.exp_pos _).le
        _ = Real.exp (-p.μ * t) * (S 0 ω + I 0 ω) + p.μ * E t := by dsimp only [E]; ring
    have hE_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ E t := fun t ht ↦
      mul_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg ht fun s _ ↦
        mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr
          (mem_invariantSimplex_iff.mp (hsim s.toNNReal)).2.2.2.2))
    have hh_zero : Tendsto h atTop (𝓝 0) := by
      simpa [h] using (tendsto_const_nhds (x := (1 : ℝ))).sub (hx1.comp tendsto_real_toNNReal_atTop)
    have hE_limsup : Filter.limsup (fun t : ℝ ↦ ((E t : ℝ) : EReal)) atTop ≤ 0 := by
      have h1 := Asymptotics.limsup_exp_neg_mul_integral_le hh_cont p.hμ
      have hh_lim : Filter.limsup (fun t : ℝ ↦ ((h t : ℝ) : EReal)) atTop = 0 :=
        (EReal.tendsto_coe.mpr hh_zero).limsup_eq
      have hdiv0 : (0 : EReal) / (p.μ : EReal) = 0 := by
        rw [← EReal.coe_zero, ← EReal.coe_div, zero_div]
      rwa [hh_lim, hdiv0] at h1
    have hE_zero : Tendsto E atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [eventually_ge_atTop (0 : ℝ),
        eventually_lt_of_limsup_lt (hE_limsup.trans_lt (EReal.coe_lt_coe_iff.mpr hε))]
        with t ht hEt
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hE_nn t ht)]
      exact EReal.coe_lt_coe_iff.mp hEt
    have h0_zero : Tendsto (fun t : ℝ ↦ Real.exp (-p.μ * t) * (S 0 ω + I 0 ω)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr p.hμ))).mul_const (S 0 ω + I 0 ω)
    have hSI_zero : Tendsto (fun t : ℝ≥0 ↦ S t ω + I t ω) atTop (𝓝 0) := by
      have hreal : Tendsto (fun t : ℝ ↦ S t.toNNReal ω + I t.toNNReal ω) atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
          (by simpa using h0_zero.add (hE_zero.const_mul p.μ))
          (.of_forall fun t ↦ add_nonneg (mem_invariantSimplex_iff.mp (hsim t.toNNReal)).1
            (mem_invariantSimplex_iff.mp (hsim t.toNNReal)).2.1)
          ((eventually_ge_atTop (0 : ℝ)).mono hY_bound)
      exact (hreal.comp tendsto_nnreal_coe_atTop).congr fun t ↦ by simp
    refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hSI_zero
        (fun t ↦ (mem_invariantSimplex_iff.mp (hsim t)).2.1)
        (fun t ↦ le_add_of_nonneg_left (mem_invariantSimplex_iff.mp (hsim t)).1),
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hSI_zero
        (fun t ↦ (mem_invariantSimplex_iff.mp (hsim t)).1)
        (fun t ↦ le_add_of_nonneg_right (mem_invariantSimplex_iff.mp (hsim t)).2.1)⟩
  exact ⟨hboth.mono fun _ h ↦ h.1, hboth.mono fun _ h ↦ h.2⟩

/-- **Repaired Theorem `\ref{thm:vax}`, Part 1**: if `timeAvg I → I₀` almost surely and
`ω + κ (σ₂² - σ₃²) / 2 > I₀ + |δ|`, then `x` has an almost sure logistically stable equilibrium
at `0` and `x(t) → 0` almost surely as `t → ∞`. -/
theorem thm_vax_part1_sharp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W₁ W₂ : ℝ≥0 → Ω → ℝ}
    {p : ModelParams} {S I x : ℝ≥0 → Ω → ℝ}
    (hsol : IsCoupledSIRSolution ℱ P W₁ W₂ p S I x)
    (hx_in : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, x t ω ∈ Set.Ioo (0 : ℝ) 1)
    {I₀ : ℝ}
    (hI_avg : ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ timeAvg (fun s ↦ I s.toNNReal ω) (t : ℝ))
      atTop (𝓝 I₀))
    (hcond : p.ω + p.κ * (p.σ₂ ^ 2 - p.σ₃ ^ 2) / 2 > I₀ + |p.δ|) :
    IsASLogisticallyStableAtZero P x ∧
    (∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ x t ω) atTop (𝓝 0)) := by
  obtain ⟨-, hW₂_zero⟩ := ae_logit_x_eq hsol hx_in
  have hformula := ae_logit_x_div_id_formula hsol hx_in
  let η : ℝ := p.ω + p.κ * (p.σ₂ ^ 2 - p.σ₃ ^ 2) / 2 - (I₀ + |p.δ|)
  have hc_neg_pos : 0 < p.κ * η := mul_pos p.hκ (sub_pos.mpr hcond)
  have hx_zero : ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ x t ω) atTop (𝓝 0) := by
    filter_upwards [hformula, hW₂_zero, hI_avg, hx_in, hsol.hx_ito.ae_continuous_X]
      with ω hω hW₂ hI hxω hcx
    let ub : ℝ≥0 → ℝ := fun t ↦ Real.log (x 0 ω / (1 - x 0 ω)) / (t : ℝ) +
      p.κ * (-p.κ * (p.σ₂ ^ 2 - p.σ₃ ^ 2) / 2 - p.ω + |p.δ| +
        timeAvg (fun s ↦ I s.toNNReal ω) (t : ℝ)) +
      (p.κ * Real.sqrt (p.σ₂ ^ 2 + p.σ₃ ^ 2) * (W₂ t ω - W₂ 0 ω)) / (t : ℝ)
    have h_ev : ∀ᶠ t : ℝ≥0 in atTop, Real.log (x t ω / (1 - x t ω)) / (t : ℝ) ≤ ub t := by
      refine (eventually_ge_atTop (1 : ℝ≥0)).mono fun t ht ↦ ?_
      have ht_pos : (0 : ℝ≥0) < t := lt_of_lt_of_le zero_lt_one ht
      have h_avg_mem := timeAvg_toNNReal_mem_Icc hcx
        (fun s ↦ ⟨(hxω s).1.le, (hxω s).2.le⟩) ht_pos
      have habs_le : |2 * timeAvg (fun s ↦ x s.toNNReal ω) (t : ℝ) - 1| ≤ 1 :=
        abs_le.mpr ⟨by linarith [h_avg_mem.1], by linarith [h_avg_mem.2]⟩
      have hδ_bd : p.δ * (2 * timeAvg (fun s ↦ x s.toNNReal ω) (t : ℝ) - 1) ≤ |p.δ| := by
        calc p.δ * (2 * timeAvg (fun s ↦ x s.toNNReal ω) (t : ℝ) - 1)
            ≤ |p.δ * (2 * timeAvg (fun s ↦ x s.toNNReal ω) (t : ℝ) - 1)| := le_abs_self _
          _ = |p.δ| * |2 * timeAvg (fun s ↦ x s.toNNReal ω) (t : ℝ) - 1| := abs_mul _ _
          _ ≤ |p.δ| * 1 := mul_le_mul_of_nonneg_left habs_le (abs_nonneg _)
          _ = |p.δ| := mul_one _
      have hmul := mul_le_mul_of_nonneg_left
        (show -p.κ * (p.σ₂ ^ 2 - p.σ₃ ^ 2) / 2 - p.δ - p.ω +
            2 * p.δ * timeAvg (fun s ↦ x s.toNNReal ω) (t : ℝ) +
            timeAvg (fun s ↦ I s.toNNReal ω) (t : ℝ) ≤
            -p.κ * (p.σ₂ ^ 2 - p.σ₃ ^ 2) / 2 - p.ω + |p.δ| +
              timeAvg (fun s ↦ I s.toNNReal ω) (t : ℝ) by linarith) p.hκ.le
      rw [hω t ht_pos]; dsimp only [ub]; linarith
    have hub_lim : Tendsto ub atTop (𝓝 (-(p.κ * η))) := by
      have h0 : Tendsto (fun t : ℝ≥0 ↦ Real.log (x 0 ω / (1 - x 0 ω)) / (t : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_nnreal_coe_atTop
      have hsum := (h0.add (((tendsto_const_nhds
        (x := -p.κ * (p.σ₂ ^ 2 - p.σ₃ ^ 2) / 2 - p.ω + |p.δ|)).add hI).const_mul p.κ)).add hW₂
      rw [zero_add, add_zero, show p.κ * (-p.κ * (p.σ₂ ^ 2 - p.σ₃ ^ 2) / 2 - p.ω + |p.δ| + I₀) =
        -(p.κ * η) by dsimp only [η]; ring] at hsum
      exact hsum
    have hx_real := Asymptotics.tendsto_zero_of_limsup_logit_div_lt_zero
      (.of_forall fun t ↦ hxω t.toNNReal)
      (limsup_div_coe_lt_of_eventually_le (u := fun t ↦ Real.log (x t ω / (1 - x t ω)))
        (neg_lt_zero.mpr hc_neg_pos) h_ev hub_lim)
    exact (hx_real.comp tendsto_nnreal_coe_atTop).congr fun t ↦ by simp
  let c₁ : ℝ := p.κ * (p.ω + p.κ * (p.σ₂ ^ 2 - p.σ₃ ^ 2) / 2 + p.δ - I₀)
  have hc₁_pos : 0 < c₁ := by have := neg_le_abs p.δ; exact mul_pos p.hκ (by linarith)
  have hrate := ae_tendsto_logit_div_id_of_limits hsol hx_in hx_zero hI_avg
  refine ⟨⟨c₁, hc₁_pos, hrate.mono fun ω hω ↦ ?_⟩, hx_zero⟩
  rwa [show p.κ * (-p.κ * (p.σ₂ ^ 2 - p.σ₃ ^ 2) / 2 - p.δ - p.ω + 2 * p.δ * 0 + I₀) = -c₁ by
    dsimp only [c₁]; ring] at hω

/-- **Nonpositive peer-pressure specialization of Theorem `\ref{thm:vax}`, Part 1**: when `p.δ ≤ 0`,
`I₀ + |p.δ| = max (I₀ - p.δ) p.δ`, so the threshold `ω + κ (σ₂² - σ₃²) / 2 > max (I₀ - δ) δ`
yields almost sure logistic stability of `x` at `0`. -/
theorem thm_vax_part1_of_delta_nonpos {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W₁ W₂ : ℝ≥0 → Ω → ℝ}
    {p : ModelParams} {S I x : ℝ≥0 → Ω → ℝ}
    (hsol : IsCoupledSIRSolution ℱ P W₁ W₂ p S I x)
    (hx_in : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, x t ω ∈ Set.Ioo (0 : ℝ) 1)
    {I₀ : ℝ}
    (hI_avg : ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ timeAvg (fun s ↦ I s.toNNReal ω) (t : ℝ))
      atTop (𝓝 I₀))
    (hδ : p.δ ≤ 0)
    (hcond : p.ω + p.κ * (p.σ₂ ^ 2 - p.σ₃ ^ 2) / 2 > max (I₀ - p.δ) p.δ) :
    IsASLogisticallyStableAtZero P x ∧
    (∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ x t ω) atTop (𝓝 0)) := by
  have := (hsol.hW₁.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨ω, hIω, hsim, hcI⟩ :=
    (hI_avg.and (hsol.ae_in_simplex.and hsol.hI_ito.ae_continuous_X)).exists
  have hI₀_nn : 0 ≤ I₀ := ge_of_tendsto hIω ((eventually_ge_atTop (1 : ℝ≥0)).mono fun t ht ↦
    (timeAvg_toNNReal_mem_Icc hcI (fun s ↦ by
      have hm := mem_invariantSimplex_iff.mp (hsim s)
      exact ⟨hm.2.1, by linarith [hm.1, hm.2.2.1]⟩) (lt_of_lt_of_le zero_lt_one ht)).1)
  have hmax : I₀ + |p.δ| = max (I₀ - p.δ) p.δ := by
    rw [abs_of_nonpos hδ, max_eq_left (by linarith : p.δ ≤ I₀ - p.δ)]; ring
  exact thm_vax_part1_sharp hsol hx_in hI_avg (hmax ▸ hcond)

/-- **Theorem `\ref{thm:vax}`, Part 2**: if `timeAvg I → I₀` almost surely and
`ω + κ (σ₂² - σ₃²) / 2 < min (I₀ - δ) δ`, then `x` has an almost sure logistically stable
equilibrium at `1`, `x(t) → 1` a.s., `I(t) → 0` a.s., and `S(t) → 0` a.s. -/
theorem thm_vax_part2 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W₁ W₂ : ℝ≥0 → Ω → ℝ}
    {p : ModelParams} {S I x : ℝ≥0 → Ω → ℝ}
    (hsol : IsCoupledSIRSolution ℱ P W₁ W₂ p S I x)
    (hx_in : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, x t ω ∈ Set.Ioo (0 : ℝ) 1)
    {I₀ : ℝ}
    (hI_avg : ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ timeAvg (fun s ↦ I s.toNNReal ω) (t : ℝ))
      atTop (𝓝 I₀))
    (hcond : p.ω + p.κ * (p.σ₂ ^ 2 - p.σ₃ ^ 2) / 2 < min (I₀ - p.δ) p.δ) :
    IsASLogisticallyStableAtOne P x ∧
    (∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ x t ω) atTop (𝓝 1)) ∧
    (∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ I t ω) atTop (𝓝 0)) ∧
    (∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ S t ω) atTop (𝓝 0)) := by
  obtain ⟨-, hW₂_zero⟩ := ae_logit_x_eq hsol hx_in
  have hformula := ae_logit_x_div_id_formula hsol hx_in
  have hlt1 := hcond.trans_le (min_le_left _ _)
  have hlt2 := hcond.trans_le (min_le_right _ _)
  have hx_one : ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ x t ω) atTop (𝓝 1) := by
    filter_upwards [hformula, hW₂_zero, hI_avg, hx_in, hsol.ae_in_simplex,
      hsol.hx_ito.ae_continuous_X, hsol.hI_ito.ae_continuous_X]
      with ω hω hW₂ hI hxω hsim hcx hcI
    have h0 : Tendsto (fun t : ℝ≥0 ↦ Real.log (x 0 ω / (1 - x 0 ω)) / (t : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_nnreal_coe_atTop
    have hliminf : 0 < Filter.liminf (fun t : ℝ ↦
        ((Real.log (x t.toNNReal ω / (1 - x t.toNNReal ω)) / (t : ℝ) : ℝ) : EReal)) atTop := by
      by_cases hδ_nn : 0 ≤ p.δ
      · let a₁ : ℝ := p.κ * ((I₀ - p.δ) - (p.ω + p.κ * (p.σ₂ ^ 2 - p.σ₃ ^ 2) / 2))
        let lb : ℝ≥0 → ℝ := fun t ↦ Real.log (x 0 ω / (1 - x 0 ω)) / (t : ℝ) +
          p.κ * (-p.κ * (p.σ₂ ^ 2 - p.σ₃ ^ 2) / 2 - p.δ - p.ω +
            timeAvg (fun s ↦ I s.toNNReal ω) (t : ℝ)) +
          (p.κ * Real.sqrt (p.σ₂ ^ 2 + p.σ₃ ^ 2) * (W₂ t ω - W₂ 0 ω)) / (t : ℝ)
        have h_ev : ∀ᶠ t : ℝ≥0 in atTop, lb t ≤ Real.log (x t ω / (1 - x t ω)) / (t : ℝ) := by
          refine (eventually_ge_atTop (1 : ℝ≥0)).mono fun t ht ↦ ?_
          have ht_pos : (0 : ℝ≥0) < t := lt_of_lt_of_le zero_lt_one ht
          have hx_nn := (timeAvg_toNNReal_mem_Icc hcx
            (fun s ↦ ⟨(hxω s).1.le, (hxω s).2.le⟩) ht_pos).1
          have hmul := mul_le_mul_of_nonneg_left
            (show -p.κ * (p.σ₂ ^ 2 - p.σ₃ ^ 2) / 2 - p.δ - p.ω +
                timeAvg (fun s ↦ I s.toNNReal ω) (t : ℝ) ≤
                -p.κ * (p.σ₂ ^ 2 - p.σ₃ ^ 2) / 2 - p.δ - p.ω +
                  2 * p.δ * timeAvg (fun s ↦ x s.toNNReal ω) (t : ℝ) +
                  timeAvg (fun s ↦ I s.toNNReal ω) (t : ℝ) by nlinarith) p.hκ.le
          rw [hω t ht_pos]; dsimp only [lb]; linarith
        have hsum : Tendsto lb atTop (𝓝 a₁) := by
          have h1 := (h0.add (((tendsto_const_nhds
            (x := -p.κ * (p.σ₂ ^ 2 - p.σ₃ ^ 2) / 2 - p.δ - p.ω)).add hI).const_mul p.κ)).add hW₂
          rw [zero_add, add_zero, show p.κ * (-p.κ * (p.σ₂ ^ 2 - p.σ₃ ^ 2) / 2 - p.δ - p.ω + I₀) =
            a₁ by dsimp only [a₁]; ring] at h1
          exact h1
        exact liminf_div_coe_pos_of_eventually_ge (u := fun t ↦ Real.log (x t ω / (1 - x t ω)))
          (mul_pos p.hκ (sub_pos.mpr hlt1)) h_ev hsum
      · push Not at hδ_nn
        let a₂ : ℝ := p.κ * (p.δ - (p.ω + p.κ * (p.σ₂ ^ 2 - p.σ₃ ^ 2) / 2))
        let lb : ℝ≥0 → ℝ := fun t ↦ Real.log (x 0 ω / (1 - x 0 ω)) / (t : ℝ) + a₂ +
          (p.κ * Real.sqrt (p.σ₂ ^ 2 + p.σ₃ ^ 2) * (W₂ t ω - W₂ 0 ω)) / (t : ℝ)
        have h_ev : ∀ᶠ t : ℝ≥0 in atTop, lb t ≤ Real.log (x t ω / (1 - x t ω)) / (t : ℝ) := by
          refine (eventually_ge_atTop (1 : ℝ≥0)).mono fun t ht ↦ ?_
          have ht_pos : (0 : ℝ≥0) < t := lt_of_lt_of_le zero_lt_one ht
          have hx_le := (timeAvg_toNNReal_mem_Icc hcx
            (fun s ↦ ⟨(hxω s).1.le, (hxω s).2.le⟩) ht_pos).2
          have hI_nn := (timeAvg_toNNReal_mem_Icc hcI (fun s ↦ by
            have hm := mem_invariantSimplex_iff.mp (hsim s)
            exact ⟨hm.2.1, by linarith [hm.1, hm.2.2.1]⟩) ht_pos).1
          have hmul := mul_le_mul_of_nonneg_left
            (show p.δ - (p.ω + p.κ * (p.σ₂ ^ 2 - p.σ₃ ^ 2) / 2) ≤
                -p.κ * (p.σ₂ ^ 2 - p.σ₃ ^ 2) / 2 - p.δ - p.ω +
                  2 * p.δ * timeAvg (fun s ↦ x s.toNNReal ω) (t : ℝ) +
                  timeAvg (fun s ↦ I s.toNNReal ω) (t : ℝ) by nlinarith) p.hκ.le
          rw [hω t ht_pos]; dsimp only [lb, a₂]; linarith
        have hsum : Tendsto lb atTop (𝓝 a₂) := by
          have h1 := (h0.add (tendsto_const_nhds (x := a₂))).add hW₂
          rw [zero_add, add_zero] at h1
          exact h1
        exact liminf_div_coe_pos_of_eventually_ge (u := fun t ↦ Real.log (x t ω / (1 - x t ω)))
          (mul_pos p.hκ (sub_pos.mpr hlt2)) h_ev hsum
    have hx_real := Asymptotics.tendsto_one_of_liminf_logit_div_pos
      (.of_forall fun t ↦ hxω t.toNNReal) hliminf
    exact (hx_real.comp tendsto_nnreal_coe_atTop).congr fun t ↦ by simp
  obtain ⟨hI_zero, hS_zero⟩ := ae_tendsto_S_I_zero_of_ae_tendsto_x_one hsol hx_one
  have hI_avg0 : ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ timeAvg (fun s ↦ I s.toNNReal ω) (t : ℝ))
      atTop (𝓝 0) :=
    (hI_zero.and hsol.hI_ito.ae_continuous_X).mono fun _ ⟨hI0, hcI⟩ ↦
      tendsto_timeAvg_toNNReal_of_tendsto hcI hI0
  let c₂ : ℝ := p.κ * (p.δ - p.ω - p.κ * (p.σ₂ ^ 2 - p.σ₃ ^ 2) / 2)
  have hc₂_pos : 0 < c₂ := mul_pos p.hκ (by linarith)
  have hrate := ae_tendsto_logit_div_id_of_limits hsol hx_in hx_one hI_avg0
  refine ⟨⟨c₂, hc₂_pos, hrate.mono fun ω hω ↦ ?_⟩, hx_one, hI_zero, hS_zero⟩
  rwa [show p.κ * (-p.κ * (p.σ₂ ^ 2 - p.σ₃ ^ 2) / 2 - p.δ - p.ω + 2 * p.δ * 1 + 0) = c₂ by
    dsimp only [c₂]; ring] at hω

/-- **Theorem `\ref{thm:vax}` (repaired Part 1 and Part 2)**:
assuming `x t ω ∈ (0, 1)` a.s. and `timeAvg I → I₀` a.s.:
1. If `ω + κ (σ₂² - σ₃²) / 2 > I₀ + |δ|`, then `x` is almost surely logistically stable at `0`
   and `x(t) → 0` a.s.
2. If `ω + κ (σ₂² - σ₃²) / 2 < min (I₀ - δ) δ`, then `x` is almost surely logistically stable
   at `1`, `x(t) → 1` a.s., `I(t) → 0` a.s., and `S(t) → 0` a.s. -/
theorem thm_vax {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W₁ W₂ : ℝ≥0 → Ω → ℝ}
    {p : ModelParams} {S I x : ℝ≥0 → Ω → ℝ}
    (hsol : IsCoupledSIRSolution ℱ P W₁ W₂ p S I x)
    (hx_in : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, x t ω ∈ Set.Ioo (0 : ℝ) 1)
    {I₀ : ℝ}
    (hI_avg : ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ timeAvg (fun s ↦ I s.toNNReal ω) (t : ℝ))
      atTop (𝓝 I₀)) :
    (p.ω + p.κ * (p.σ₂ ^ 2 - p.σ₃ ^ 2) / 2 > I₀ + |p.δ| →
      IsASLogisticallyStableAtZero P x ∧
        (∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ x t ω) atTop (𝓝 0))) ∧
    (p.ω + p.κ * (p.σ₂ ^ 2 - p.σ₃ ^ 2) / 2 < min (I₀ - p.δ) p.δ →
      IsASLogisticallyStableAtOne P x ∧
        (∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ x t ω) atTop (𝓝 1)) ∧
        (∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ I t ω) atTop (𝓝 0)) ∧
        (∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ S t ω) atTop (𝓝 0))) :=
  ⟨fun h1 ↦ thm_vax_part1_sharp hsol hx_in hI_avg h1,
    fun h2 ↦ thm_vax_part2 hsol hx_in hI_avg h2⟩

end Vaccination

end Papers.arxiv_2411_05369

end
end
