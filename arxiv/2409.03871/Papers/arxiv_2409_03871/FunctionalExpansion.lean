module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Weber, Bahman Gharesifard, Christian
   Ebenbauer, "Inferring Global Exponential Stability Properties using Lie-bracket
   Approximations", arXiv:2409.03871, https://arxiv.org/abs/2409.03871. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_03871.ExpansionDefs

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Mollified Carathéodory Chain Rule and Functional Expansion of `(S)`

Establishes the Carathéodory chain rule along global trajectories $x_{\omega_1}$ of `(S)` for
time-varying locally/globally Lipschitz vector fields via spatial Friedrichs mollification and
Rademacher integration by parts, proves the symmetric product identity for iterated dither
integrals $V_{ij} + V_{ji} = V_i V_j$, derives the single-step third-order Chen–Fliess expansion,
and telescopes over complete dither periods to obtain the multi-period functional expansion for
`arXiv:2409.03871v1`.

## Main declarations

* `Papers.arxiv_2409_03871.AssumptionUi.doubleIntegral_add_swap`: symmetric product rule
  $V_{ij}(t_s, t_e) + V_{ji}(t_s, t_e) = V_i(t_s, t_e) V_j(t_s, t_e)$.
* `Papers.arxiv_2409_03871.esTrajectory_sub_eq_step_expansion`: single-interval third-order
  functional expansion of $x_{\omega_1}(t_e) - x_{\omega_1}(t_s)$.
* `Papers.arxiv_2409_03871.functional_expansion`: multi-period functional expansion of
  $x_{\omega_1}(t_1; t_0, x_0)$.

## Source correspondence

* `src/assumptions/mixed.tex`:
  `\label{ass:functional-expansion}`,
  `\label{eqn:functional-expansion:R}`–`\label{eqn:functional-expansion:RL1}`.
* `src/lemmata/new-functional-expansion.tex`:
  `\label{lemma:functional-expansion}`, `\label{eqn:functional-expansion:main}`.

## Formalization Notes

* `\label{eqn:functional-expansion:main}` is proved with the repaired `termQV2` / `termRT1`
  summing over all $1 \le i \le l$; see `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2409_03871

open Filter Function MeasureTheory Metric Set
open scoped BigOperators NNReal Topology

noncomputable section

/-! ### 1. Continuity, integrability, and mollified Carathéodory chain rule -/

private lemma continuous_comp_of_cont_time_lip {n : ℕ}
    {H : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {L : ℝ}
    (hL : 0 ≤ L) (hcont : ∀ y, Continuous (fun t ↦ H t y))
    (hlip : ∀ t y z, ‖H t y - H t z‖ ≤ L * ‖y - z‖)
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hγ : Continuous γ) :
    Continuous (fun t ↦ H t (γ t)) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  have h1 : ∀ᶠ t in 𝓝 t₀, ‖H t (γ t₀) - H t₀ (γ t₀)‖ < ε / 2 := by
    have hc := (hcont (γ t₀)).continuousAt (x := t₀)
    exact (tendsto_iff_norm_sub_tendsto_zero.mp hc).eventually (gt_mem_nhds (half_pos hε))
  have h2 : ∀ᶠ t in 𝓝 t₀, ‖γ t - γ t₀‖ < ε / (2 * (L + 1)) := by
    have hc := hγ.continuousAt (x := t₀)
    exact (tendsto_iff_norm_sub_tendsto_zero.mp hc).eventually
      (gt_mem_nhds (div_pos hε (by positivity)))
  obtain ⟨δ, hδ, hmem⟩ := Metric.eventually_nhds_iff.mp (h1.and h2)
  refine ⟨δ, hδ, fun {t} ht ↦ ?_⟩
  obtain ⟨ht1, ht2⟩ := hmem ht
  rw [dist_eq_norm]
  calc ‖H t (γ t) - H t₀ (γ t₀)‖
    _ ≤ ‖H t (γ t) - H t (γ t₀)‖ + ‖H t (γ t₀) - H t₀ (γ t₀)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ L * ‖γ t - γ t₀‖ + ‖H t (γ t₀) - H t₀ (γ t₀)‖ := by gcongr; exact hlip t _ _
    _ ≤ (L + 1) * ‖γ t - γ t₀‖ + ‖H t (γ t₀) - H t₀ (γ t₀)‖ := by
        gcongr; linarith [norm_nonneg (γ t - γ t₀)]
    _ < (L + 1) * (ε / (2 * (L + 1))) + ε / 2 := by
        refine add_lt_add (mul_lt_mul_of_pos_left ht2 (by positivity)) ht1
    _ = ε := by
        have hL1 : L + 1 ≠ 0 := by linarith
        field_simp [hL1]; ring

private lemma intervalIntegrable_smul_continuous {n : ℕ} {φ : ℝ → ℝ}
    {ψ : ℝ → EuclideanSpace ℝ (Fin n)} {C : ℝ} (hC : 0 ≤ C)
    (hφ_meas : Measurable φ) (hφ_bdd : ∀ t, |φ t| ≤ C)
    (hψ : Continuous ψ) (a b : ℝ) :
    IntervalIntegrable (fun t ↦ φ t • ψ t) volume a b := by
  rw [intervalIntegrable_iff]
  obtain ⟨M, hM⟩ := isCompact_uIcc.exists_bound_of_continuousOn (hψ.continuousOn (s := uIcc a b))
  refine Integrable.mono'
    (integrableOn_const (C := C * max M 0) measure_Ioc_lt_top.ne)
    (hφ_meas.aestronglyMeasurable.smul hψ.measurable.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul (hφ_bdd t) ((hM t (uIoc_subset_uIcc ht)).trans (le_max_left M 0))
    (norm_nonneg _) hC

private lemma intervalIntegrable_finsetSum {ι E : Type*} [NormedAddCommGroup E]
    (s : Finset ι) {g : ι → ℝ → E} {a b : ℝ}
    (hg : ∀ i ∈ s, IntervalIntegrable (g i) volume a b) :
    IntervalIntegrable (fun t ↦ ∑ i ∈ s, g i t) volume a b := by
  have h : (fun t ↦ ∑ i ∈ s, g i t) = ∑ i ∈ s, g i := by
    funext t; simp
  rw [h]
  exact IntervalIntegrable.sum s hg

private lemma measurable_extInput_comp {l : ℕ} {u : Fin l → ℝ → ℝ} (hu : AssumptionUi u)
    (j : Fin (l + 1)) (ω : ℝ) : Measurable (fun t ↦ extInput u j (ω * t)) := by
  refine Fin.cases ?_ ?_ j
  · simp only [extInput_zero]; exact measurable_const
  · intro i; simp only [extInput_succ]; exact (hu.measurable i).comp (measurable_const_mul ω)

private lemma abs_extInput_le_one {l : ℕ} {u : Fin l → ℝ → ℝ} (hu : AssumptionUi u)
    (j : Fin (l + 1)) (s : ℝ) : |extInput u j s| ≤ 1 := by
  refine Fin.cases ?_ ?_ j
  · simp
  · intro i; rw [extInput_succ]; exact hu.abs_le_one i s

private lemma measurable_scaledInput {l : ℕ} {u : Fin l → ℝ → ℝ} (hu : AssumptionUi u)
    (p : Fin l → ℝ) (ω : ℝ) (j : Fin (l + 1)) : Measurable (scaledInput u p ω j) := by
  rw [funext (scaledInput_def u p ω j)]
  exact measurable_const.mul (measurable_extInput_comp hu j ω)

private lemma abs_scaledInput_le {l : ℕ} {u : Fin l → ℝ → ℝ} (hu : AssumptionUi u)
    (p : Fin l → ℝ) {ω : ℝ} (hω : 0 < ω) (j : Fin (l + 1)) (t : ℝ) :
    |scaledInput u p ω j t| ≤ ω ^ extPower p j := by
  rw [scaledInput_def, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hω _)]
  exact mul_le_of_le_one_right (Real.rpow_pos_of_pos hω _).le (abs_extInput_le_one hu j _)

private def mollifierBump (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) :=
  ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩

private def mollifier (n : ℕ) {ε : ℝ} (hε : 0 < ε) : EuclideanSpace ℝ (Fin n) → ℝ :=
  (mollifierBump n hε).normed volume

private lemma mollifier_nonneg {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    (z : EuclideanSpace ℝ (Fin n)) : 0 ≤ mollifier n hε z :=
  (mollifierBump n hε).nonneg_normed z

private lemma integrable_mollifier {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    Integrable (mollifier n hε) volume :=
  (mollifierBump n hε).integrable_normed (μ := volume)

private lemma continuous_mollifier {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    Continuous (mollifier n hε) :=
  (mollifierBump n hε).continuous_normed

private lemma integral_mollifier {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ∫ z, mollifier n hε z = 1 :=
  (mollifierBump n hε).integral_normed (μ := volume)

private lemma mollifier_zero_of_le {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    {z : EuclideanSpace ℝ (Fin n)} (hz : ε ≤ ‖z‖) : mollifier n hε z = 0 := by
  by_contra hne
  have hmem : z ∈ Function.support (mollifier n hε) := hne
  rw [mollifier, (mollifierBump n hε).support_normed_eq, mem_ball, dist_zero_right] at hmem
  change ‖z‖ < ε at hmem
  exact not_lt_of_ge hz hmem

private lemma mollifier_mul_norm_le {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    (z : EuclideanSpace ℝ (Fin n)) :
    mollifier n hε z * ‖z‖ ≤ mollifier n hε z * ε := by
  by_cases hz : ‖z‖ < ε
  · exact mul_le_mul_of_nonneg_left hz.le (mollifier_nonneg hε z)
  · rw [mollifier_zero_of_le hε (not_lt.mp hz), zero_mul, zero_mul]

private lemma integrable_mollifier_smul {n : ℕ} {ε L : ℝ} (hε : 0 < ε) (hL : 0 ≤ L)
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hlip : ∀ y z, ‖h y - h z‖ ≤ L * ‖y - z‖) (hzero : h 0 = 0)
    (y : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun z ↦ mollifier n hε z • h (y - z)) volume := by
  have hcont : Continuous h :=
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal L) fun a b ↦ by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hL]; exact hlip a b).continuous
  refine ((integrable_mollifier hε).mul_const (L * (‖y‖ + ε))).mono'
    (((continuous_mollifier hε).smul
      (hcont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable) ?_
  filter_upwards with z
  rw [norm_smul, Real.norm_of_nonneg (mollifier_nonneg hε z)]
  by_cases hz : ‖z‖ < ε
  · have hnorm : ‖h (y - z)‖ ≤ L * (‖y‖ + ε) := by
      calc ‖h (y - z)‖ = ‖h (y - z) - h 0‖ := by rw [hzero, sub_zero]
        _ ≤ L * ‖y - z - 0‖ := hlip (y - z) 0
        _ ≤ L * (‖y‖ + ‖z‖) := by rw [sub_zero]; gcongr; exact norm_sub_le y z
        _ ≤ L * (‖y‖ + ε) := by gcongr
    exact mul_le_mul_of_nonneg_left hnorm (mollifier_nonneg hε z)
  · rw [mollifier_zero_of_le hε (not_lt.mp hz), zero_mul, zero_mul]

private lemma norm_integral_mollifier_smul_sub_le {n : ℕ} {ε L : ℝ} (hε : 0 < ε) (hL : 0 ≤ L)
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hlip : ∀ y z, ‖h y - h z‖ ≤ L * ‖y - z‖) (hzero : h 0 = 0)
    (y : EuclideanSpace ℝ (Fin n)) :
    ‖(∫ z, mollifier n hε z • h (y - z)) - h y‖ ≤ L * ε := by
  have hint1 := integrable_mollifier_smul hε hL hlip hzero y
  have hint2 : Integrable (fun z ↦ mollifier n hε z • h y) volume :=
    (integrable_mollifier hε).smul_const (h y)
  have hunit : ∫ z, mollifier n hε z • h y = h y := by
    rw [integral_smul_const, integral_mollifier hε, one_smul]
  rw [← hunit, ← integral_sub hint1 hint2]
  have hdom : Integrable (fun z ↦ mollifier n hε z * (L * ε)) volume :=
    (integrable_mollifier hε).mul_const (L * ε)
  refine (norm_integral_le_of_norm_le hdom ?_).trans_eq ?_
  · filter_upwards with z
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (mollifier_nonneg hε z)]
    calc mollifier n hε z * ‖h (y - z) - h y‖
      _ ≤ mollifier n hε z * (L * ‖y - z - y‖) :=
          mul_le_mul_of_nonneg_left (hlip _ _) (mollifier_nonneg hε z)
      _ = L * (mollifier n hε z * ‖z‖) := by rw [sub_sub_cancel_left, norm_neg]; ring
      _ ≤ L * (mollifier n hε z * ε) :=
          mul_le_mul_of_nonneg_left (mollifier_mul_norm_le hε z) hL
      _ = mollifier n hε z * (L * ε) := by ring
  · rw [integral_mul_const, integral_mollifier hε, one_mul]

private def mollify {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    (G : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ∫ z, mollifier n hε z • G t (y - z)

private lemma mollify_eq_swap {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    (G : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    mollify hε G t y = ∫ z, mollifier n hε (y - z) • G t z := by
  rw [mollify]
  simpa only [sub_sub_cancel] using MeasureTheory.integral_sub_left_eq_self
    (fun z ↦ mollifier n hε (y - z) • G t z) volume y

private lemma norm_mollify_sub_space {n : ℕ} {ε L : ℝ} (hε : 0 < ε) (hL : 0 ≤ L)
    {G : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hlip : ∀ t y z, ‖G t y - G t z‖ ≤ L * ‖y - z‖) (hzero : ∀ t, G t 0 = 0)
    (t : ℝ) (y₁ y₂ : EuclideanSpace ℝ (Fin n)) :
    ‖mollify hε G t y₁ - mollify hε G t y₂‖ ≤ L * ‖y₁ - y₂‖ := by
  rw [mollify, mollify, ← integral_sub (integrable_mollifier_smul hε hL (hlip t) (hzero t) y₁)
    (integrable_mollifier_smul hε hL (hlip t) (hzero t) y₂)]
  refine (norm_integral_le_of_norm_le ((integrable_mollifier hε).mul_const (L * ‖y₁ - y₂‖))
    ?_).trans_eq ?_
  · filter_upwards with z
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (mollifier_nonneg hε z)]
    calc mollifier n hε z * ‖G t (y₁ - z) - G t (y₂ - z)‖
      _ ≤ mollifier n hε z * (L * ‖(y₁ - z) - (y₂ - z)‖) :=
          mul_le_mul_of_nonneg_left (hlip t _ _) (mollifier_nonneg hε z)
      _ = mollifier n hε z * (L * ‖y₁ - y₂‖) := by rw [sub_sub_sub_cancel_right]
  · rw [integral_mul_const, integral_mollifier hε, one_mul]

private lemma norm_time_sub_le {n : ℕ} {L : ℝ}
    {G : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hdiff : ∀ t y, DifferentiableAt ℝ (fun s ↦ G s y) t)
    (hdG_lip : ∀ t y z, ‖timePartial G t y - timePartial G t z‖ ≤ L * ‖y - z‖)
    (hdG_zero : ∀ t, timePartial G t 0 = 0)
    (t₁ t₂ : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    ‖G t₁ y - G t₂ y‖ ≤ (L * ‖y‖) * ‖t₁ - t₂‖ :=
  convex_univ.norm_image_sub_le_of_norm_deriv_le (fun s _ ↦ hdiff s y)
    (fun s _ ↦ by
      rw [← timePartial_def]
      simpa [hdG_zero s] using hdG_lip s y 0) trivial trivial

private lemma norm_mollify_sub_time {n : ℕ} {ε L : ℝ} (hε : 0 < ε) (hL : 0 ≤ L)
    {G : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hlip : ∀ t y z, ‖G t y - G t z‖ ≤ L * ‖y - z‖) (hzero : ∀ t, G t 0 = 0)
    (hdiff : ∀ t y, DifferentiableAt ℝ (fun s ↦ G s y) t)
    (hdG_lip : ∀ t y z, ‖timePartial G t y - timePartial G t z‖ ≤ L * ‖y - z‖)
    (hdG_zero : ∀ t, timePartial G t 0 = 0)
    (t₁ t₂ : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    ‖mollify hε G t₁ y - mollify hε G t₂ y‖ ≤ L * (‖y‖ + ε) * ‖t₁ - t₂‖ := by
  rw [mollify, mollify, ← integral_sub (integrable_mollifier_smul hε hL (hlip t₁) (hzero t₁) y)
    (integrable_mollifier_smul hε hL (hlip t₂) (hzero t₂) y)]
  refine (norm_integral_le_of_norm_le
    ((integrable_mollifier hε).mul_const (L * (‖y‖ + ε) * ‖t₁ - t₂‖)) ?_).trans_eq ?_
  · filter_upwards with z
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (mollifier_nonneg hε z)]
    by_cases hz : ‖z‖ < ε
    · have hb : ‖G t₁ (y - z) - G t₂ (y - z)‖ ≤ L * (‖y‖ + ε) * ‖t₁ - t₂‖ := by
        refine (norm_time_sub_le hdiff hdG_lip hdG_zero t₁ t₂ (y - z)).trans ?_
        gcongr
        exact (norm_sub_le y z).trans (by linarith)
      exact mul_le_mul_of_nonneg_left hb (mollifier_nonneg hε z)
    · rw [mollifier_zero_of_le hε (not_lt.mp hz), zero_mul, zero_mul]
  · rw [integral_mul_const, integral_mollifier hε, one_mul]

private lemma hasDerivAt_mollify_time {n : ℕ} {ε L : ℝ} (hε : 0 < ε) (hL : 0 ≤ L)
    {G : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hlip : ∀ t y z, ‖G t y - G t z‖ ≤ L * ‖y - z‖) (hzero : ∀ t, G t 0 = 0)
    (hdiff : ∀ t y, DifferentiableAt ℝ (fun s ↦ G s y) t)
    (hdG_lip : ∀ t y z, ‖timePartial G t y - timePartial G t z‖ ≤ L * ‖y - z‖)
    (hdG_zero : ∀ t, timePartial G t 0 = 0)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun s ↦ mollify hε G s y) (mollify hε (timePartial G) t y) t := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ)
    (F := fun s z ↦ mollifier n hε z • G s (y - z))
    (F' := fun s z ↦ mollifier n hε z • timePartial G s (y - z))
    (bound := fun z ↦ mollifier n hε z * (L * (‖y‖ + ε)))
    univ_mem ?_ (integrable_mollifier_smul hε hL (hlip t) (hzero t) y)
    (integrable_mollifier_smul hε hL (hdG_lip t) (hdG_zero t) y).aestronglyMeasurable
    ?_ ((integrable_mollifier hε).mul_const _) ?_).2
  · exact Eventually.of_forall fun s ↦
      (integrable_mollifier_smul hε hL (hlip s) (hzero s) y).aestronglyMeasurable
  · refine Eventually.of_forall fun z s _ ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (mollifier_nonneg hε z)]
    by_cases hz : ‖z‖ < ε
    · have hb : ‖timePartial G s (y - z)‖ ≤ L * (‖y‖ + ε) := by
        calc ‖timePartial G s (y - z)‖
          _ ≤ L * ‖y - z‖ := by simpa [hdG_zero s] using hdG_lip s (y - z) 0
          _ ≤ L * (‖y‖ + ε) := mul_le_mul_of_nonneg_left
              ((norm_sub_le y z).trans (by linarith)) hL
      exact mul_le_mul_of_nonneg_left hb (mollifier_nonneg hε z)
    · rw [mollifier_zero_of_le hε (not_lt.mp hz), zero_mul, zero_mul]
  · refine Eventually.of_forall fun z s _ ↦ ?_
    rw [timePartial_def]
    exact (hdiff s (y - z)).hasDerivAt.const_smul (mollifier n hε z)

private lemma fderiv_mollifier_zero_of_le {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    {w : EuclideanSpace ℝ (Fin n)} (hw : ε < ‖w‖) :
    fderiv ℝ (mollifier n hε) w = 0 := by
  have hnot : w ∉ tsupport (mollifier n hε) := by
    rw [mollifier, (mollifierBump n hε).tsupport_normed_eq, mem_closedBall, dist_zero_right]
    change ¬ ‖w‖ ≤ ε
    linarith
  have hev : mollifier n hε =ᶠ[𝓝 w] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
  exact ((hasFDerivAt_const (0 : ℝ) w).congr_of_eventuallyEq hev).fderiv

private lemma aestronglyMeasurable_fderiv_apply {n : ℕ} {K : ℝ≥0}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hh_lip : LipschitzWith K h)
    (v : EuclideanSpace ℝ (Fin n)) :
    AEStronglyMeasurable (fun z ↦ fderiv ℝ h z v) volume := by
  have hrad := hh_lip.ae_differentiableAt (μ := volume)
  have hsum : (fun z ↦ fderiv ℝ h z v) = fun z ↦
      ∑ idx : Fin n, (EuclideanSpace.proj (𝕜 := ℝ) idx (fderiv ℝ h z v)) •
        EuclideanSpace.single idx (1 : ℝ) := by
    ext z j
    simp [Pi.single_apply]
  rw [hsum]
  refine Finset.aestronglyMeasurable_fun_sum _ fun idx _ ↦ ?_
  let p_idx := EuclideanSpace.proj (𝕜 := ℝ) idx
  have hf_lip : LipschitzWith (‖p_idx‖₊ * K) (fun z ↦ p_idx (h z)) :=
    p_idx.lipschitzWith.comp hh_lip
  have hae : (fun z ↦ lineDeriv ℝ (fun w ↦ p_idx (h w)) z v) =ᵐ[volume]
      (fun z ↦ p_idx (fderiv ℝ h z v)) := by
    filter_upwards [hrad] with z hz
    have hd : HasFDerivAt (fun w ↦ p_idx (h w)) (p_idx.comp (fderiv ℝ h z)) z :=
      p_idx.hasFDerivAt.comp z hz.hasFDerivAt
    rw [hd.differentiableAt.lineDeriv_eq_fderiv, hd.fderiv]; rfl
  exact ((aestronglyMeasurable_lineDeriv hf_lip.continuous volume).congr hae).smul_const _

private lemma hasFDerivAt_mollify_and_apply {n : ℕ} {ε L : ℝ} (hε : 0 < ε) (hL : 0 ≤ L)
    {G : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hlip : ∀ t y z, ‖G t y - G t z‖ ≤ L * ‖y - z‖) (hzero : ∀ t, G t 0 = 0)
    (t : ℝ) (y₀ : EuclideanSpace ℝ (Fin n)) :
    DifferentiableAt ℝ (mollify hε G t) y₀ ∧
      ∀ v : EuclideanSpace ℝ (Fin n),
        fderiv ℝ (mollify hε G t) y₀ v =
          ∫ z, mollifier n hε (y₀ - z) • fderiv ℝ (G t) z v := by
  let φ := mollifierBump n hε
  let ρ : EuclideanSpace ℝ (Fin n) → ℝ := mollifier n hε
  have hρ_c1 : ContDiff ℝ 1 ρ := φ.contDiff_normed
  have hρ_diff : Differentiable ℝ ρ := hρ_c1.differentiable one_ne_zero
  have hGt_lip : LipschitzWith (Real.toNNReal L) (G t) :=
    LipschitzWith.of_dist_le_mul fun a b ↦ by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hL]; exact hlip t a b
  obtain ⟨M, hM⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) ε).exists_bound_of_continuousOn
      (hρ_c1.continuous_fderiv one_ne_zero).continuousOn
  have hfρ_le : ∀ w : EuclideanSpace ℝ (Fin n), ‖fderiv ℝ ρ w‖ ≤ max M 0 := fun w ↦ by
    by_cases hw : ‖w‖ ≤ ε
    · exact (hM w (mem_closedBall_zero_iff.mpr hw)).trans (le_max_left M 0)
    · rw [fderiv_mollifier_zero_of_le hε (not_le.mp hw), norm_zero]; exact le_max_right M 0
  let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun y z ↦ ρ (y - z) • G t z
  let F' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    fun y z ↦ (fderiv ℝ ρ (y - z)).smulRight (G t z)
  let K : Set (EuclideanSpace ℝ (Fin n)) := closedBall y₀ (1 + ε)
  let C_K : ℝ := max M 0 * (L * (‖y₀‖ + 1 + ε))
  let bound : EuclideanSpace ℝ (Fin n) → ℝ := K.indicator fun _ ↦ C_K
  have hbound_int : Integrable bound volume :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const measure_closedBall_lt_top.ne)
  have hF_meas : ∀ y, AEStronglyMeasurable (F y) volume := fun y ↦
    (((continuous_mollifier hε).comp (continuous_const.sub continuous_id)).smul
      hGt_lip.continuous).aestronglyMeasurable
  have hF_int : Integrable (F y₀) volume := by
    have heq : F y₀ = fun z ↦ (fun w ↦ ρ w • G t (y₀ - w)) (y₀ - z) := by
      funext z; simp [F, sub_sub_cancel]
    rw [heq]
    exact (integrable_mollifier_smul hε hL (hlip t) (hzero t) y₀).comp_sub_left y₀
  have hF'_meas : AEStronglyMeasurable (F' y₀) volume := by
    have hcont : Continuous (F' y₀) := by
      have hc1 : Continuous (fun z ↦ fderiv ℝ ρ (y₀ - z)) :=
        (hρ_c1.continuous_fderiv one_ne_zero).comp (continuous_const.sub continuous_id)
      exact ((ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin n))).continuous.comp hc1).clm_apply hGt_lip.continuous
    exact hcont.aestronglyMeasurable
  have hF'_le : ∀ z, ∀ y ∈ ball y₀ 1, ‖F' y z‖ ≤ bound z := by
    intro z y hy
    by_cases hz : z ∈ K
    · dsimp only [F', bound]
      rw [indicator_of_mem hz, ContinuousLinearMap.norm_smulRight_apply]
      have hz_norm : ‖G t z‖ ≤ L * (‖y₀‖ + 1 + ε) := by
        calc ‖G t z‖ ≤ L * ‖z‖ := by simpa [hzero t] using hlip t z 0
          _ ≤ L * (‖y₀‖ + 1 + ε) := by
              gcongr
              have h1 : ‖z - y₀‖ ≤ 1 + ε := mem_closedBall_iff_norm.mp hz
              linarith [norm_sub_norm_le z y₀]
      exact mul_le_mul (hfρ_le _) hz_norm (norm_nonneg _) (le_max_right M 0)
    · have hw : ε < ‖y - z‖ := by
        rw [mem_closedBall_iff_norm, not_le] at hz
        have hy' : ‖y - y₀‖ < 1 := mem_ball_iff_norm.mp hy
        have htri : ‖z - y₀‖ ≤ ‖z - y‖ + ‖y - y₀‖ :=
          norm_sub_le_norm_sub_add_norm_sub z y y₀
        rw [norm_sub_rev z y] at htri
        linarith
      simp only [F', bound, indicator_of_notMem hz, ρ, fderiv_mollifier_zero_of_le hε hw,
        ContinuousLinearMap.zero_smulRight, norm_zero, le_rfl]
  have hF_diff : ∀ z y, HasFDerivAt (fun w ↦ F w z) (F' y z) y := by
    intro z y
    have hsub : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ w - z)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) y :=
      (hasFDerivAt_id y).sub_const z
    have hρy : HasFDerivAt (fun w ↦ ρ (w - z))
        ((fderiv ℝ ρ (y - z)).comp (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))) y :=
      (hρ_diff (y - z)).hasFDerivAt.comp y hsub
    rw [ContinuousLinearMap.comp_id] at hρy
    exact hρy.smul_const (G t z)
  have hFD_swap : HasFDerivAt (fun y ↦ ∫ z, F y z) (∫ z, F' y₀ z) y₀ :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds y₀ zero_lt_one)
      (Eventually.of_forall hF_meas) hF_int hF'_meas
      (Eventually.of_forall hF'_le) hbound_int (Eventually.of_forall fun z y _ ↦ hF_diff z y)
  have hFD : HasFDerivAt (mollify hε G t) (∫ z, F' y₀ z) y₀ :=
    hFD_swap.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ (mollify_eq_swap hε G t y))
  have hF'_int : Integrable (F' y₀) volume :=
    hbound_int.mono' hF'_meas
      (Eventually.of_forall fun z ↦ hF'_le z y₀ (mem_ball_self zero_lt_one))
  refine ⟨hFD.differentiableAt, fun v ↦ ?_⟩
  rw [hFD.fderiv, ContinuousLinearMap.integral_apply hF'_int v]
  simp only [F', ContinuousLinearMap.smulRight_apply]
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ ρ (y₀ - z)
  have hg_c1 : ContDiff ℝ 1 g := hρ_c1.comp (contDiff_const.sub contDiff_id)
  have hg_comp : HasCompactSupport g := by
    rw [hasCompactSupport_def]
    refine IsCompact.of_isClosed_subset (isCompact_closedBall y₀ ε) isClosed_closure ?_
    refine closure_minimal (fun z hz ↦ ?_) isClosed_closedBall
    by_contra hnot
    rw [mem_closedBall_iff_norm, not_le, norm_sub_rev] at hnot
    exact hz (mollifier_zero_of_le hε hnot.le)
  obtain ⟨D, hg_lip⟩ :=
    ContDiff.lipschitzWith_of_hasCompactSupport hg_comp hg_c1 one_ne_zero
  have hg_line : ∀ z, lineDeriv ℝ g z (-v) = fderiv ℝ ρ (y₀ - z) v := fun z ↦ by
    have hsub : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ y₀ - w)
        (0 - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) z :=
      (hasFDerivAt_const y₀ z).sub (hasFDerivAt_id z)
    rw [zero_sub] at hsub
    have hgd : HasFDerivAt g
        ((fderiv ℝ ρ (y₀ - z)).comp (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))) z :=
      (hρ_diff (y₀ - z)).hasFDerivAt.comp z hsub
    rw [hgd.differentiableAt.lineDeriv_eq_fderiv, hgd.fderiv]
    simp
  have hrad := hGt_lip.ae_differentiableAt (μ := volume)
  have hmeas_fd := aestronglyMeasurable_fderiv_apply hGt_lip v
  have hint_rhs : Integrable (fun z ↦ g z • fderiv ℝ (G t) z v) volume := by
    refine (((integrable_mollifier hε).comp_sub_left y₀).mul_const (L * ‖v‖)).mono'
      (hg_c1.continuous.aestronglyMeasurable.smul hmeas_fd) ?_
    filter_upwards with z
    rw [norm_smul, Real.norm_of_nonneg (mollifier_nonneg hε (y₀ - z))]
    refine mul_le_mul_of_nonneg_left ?_ (mollifier_nonneg hε (y₀ - z))
    calc ‖fderiv ℝ (G t) z v‖ ≤ ‖fderiv ℝ (G t) z‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (Real.toNNReal L : ℝ) * ‖v‖ := by
          gcongr; exact norm_fderiv_le_of_lipschitz ℝ hGt_lip
      _ = L * ‖v‖ := by rw [Real.coe_toNNReal _ hL]
  have hint_lhs : Integrable (fun z ↦ (fderiv ℝ ρ (y₀ - z) v) • G t z) volume := by
    simpa [F'] using hF'_int.apply_continuousLinearMap v
  ext idx
  let p_idx := EuclideanSpace.proj (𝕜 := ℝ) idx
  change p_idx (∫ z, (fderiv ℝ ρ (y₀ - z) v) • G t z) = p_idx (∫ z, g z • fderiv ℝ (G t) z v)
  rw [← p_idx.integral_comp_comm hint_lhs, ← p_idx.integral_comp_comm hint_rhs]
  have hf_lip : LipschitzWith (‖p_idx‖₊ * Real.toNNReal L) (fun z ↦ p_idx (G t z)) :=
    p_idx.lipschitzWith.comp hGt_lip
  have hibp := LipschitzWith.integral_lineDeriv_mul_eq hf_lip hg_lip hg_comp v (μ := volume)
  have hlhs_eq : (fun z ↦ p_idx ((fderiv ℝ ρ (y₀ - z) v) • G t z)) =
      fun z ↦ lineDeriv ℝ g z (-v) * p_idx (G t z) := by
    funext z; rw [map_smul, smul_eq_mul, hg_line z]
  have hrhs_ae : (fun z ↦ p_idx (g z • fderiv ℝ (G t) z v)) =ᵐ[volume]
      fun z ↦ lineDeriv ℝ (fun w ↦ p_idx (G t w)) z v * g z := by
    filter_upwards [hrad] with z hz
    have hd : HasFDerivAt (fun w ↦ p_idx (G t w)) (p_idx.comp (fderiv ℝ (G t) z)) z :=
      p_idx.hasFDerivAt.comp z hz.hasFDerivAt
    rw [map_smul, smul_eq_mul, mul_comm, hd.differentiableAt.lineDeriv_eq_fderiv, hd.fderiv]
    rfl
  rw [hlhs_eq, ← hibp, integral_congr_ae hrhs_ae]

private lemma norm_fderiv_mollify_sub_lieDeriv_le {n l : ℕ} {ε L : ℝ} (hε : 0 < ε)
    {f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : AssumptionFiWith f L)
    {G : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hG_lip : ∀ t y z, ‖G t y - G t z‖ ≤ L * ‖y - z‖) (hG_zero : ∀ t, G t 0 = 0)
    (hlie_ae : ∀ (k : Fin (l + 1)) (t : ℝ),
      (fun y ↦ fderiv ℝ (G t) y (f k t y)) =ᵐ[volume] lieDeriv (f k) G t)
    (hlie_lip : ∀ (k : Fin (l + 1)) (t : ℝ) (y z : EuclideanSpace ℝ (Fin n)),
      ‖lieDeriv (f k) G t y - lieDeriv (f k) G t z‖ ≤ L * ‖y - z‖)
    (k : Fin (l + 1)) (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    ‖fderiv ℝ (mollify hε G t) y (f k t y) - lieDeriv (f k) G t y‖ ≤ (L ^ 2 + L) * ε := by
  have hL : 0 ≤ L := hf.L_pos.le
  have hGt_lip : LipschitzWith (Real.toNNReal L) (G t) :=
    LipschitzWith.of_dist_le_mul fun a b ↦ by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hL]; exact hG_lip t a b
  rw [(hasFDerivAt_mollify_and_apply hε hL hG_lip hG_zero t y).2 (f k t y)]
  have hρ_int : Integrable (fun z ↦ mollifier n hε (y - z)) volume :=
    (integrable_mollifier hε).comp_sub_left y
  have hρ_one : ∫ z, mollifier n hε (y - z) = 1 := by
    rw [MeasureTheory.integral_sub_left_eq_self _ volume y]
    exact integral_mollifier hε
  have hunit : ∫ z, mollifier n hε (y - z) • lieDeriv (f k) G t y = lieDeriv (f k) G t y := by
    rw [integral_smul_const, hρ_one, one_smul]
  have hint_fd : Integrable
      (fun z ↦ mollifier n hε (y - z) • fderiv ℝ (G t) z (f k t y)) volume := by
    have hmeas := aestronglyMeasurable_fderiv_apply hGt_lip (f k t y)
    refine (hρ_int.mul_const (L * ‖f k t y‖)).mono'
      ((((continuous_mollifier hε).comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable).smul hmeas) ?_
    filter_upwards with z
    rw [norm_smul, Real.norm_of_nonneg (mollifier_nonneg hε (y - z))]
    refine mul_le_mul_of_nonneg_left ?_ (mollifier_nonneg hε (y - z))
    calc ‖fderiv ℝ (G t) z (f k t y)‖ ≤ ‖fderiv ℝ (G t) z‖ * ‖f k t y‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (Real.toNNReal L : ℝ) * ‖f k t y‖ := by
          gcongr; exact norm_fderiv_le_of_lipschitz ℝ hGt_lip
      _ = L * ‖f k t y‖ := by rw [Real.coe_toNNReal _ hL]
  rw [← hunit, ← integral_sub hint_fd (hρ_int.smul_const _)]
  refine (norm_integral_le_of_norm_le (hρ_int.mul_const ((L ^ 2 + L) * ε)) ?_).trans_eq ?_
  · filter_upwards [hlie_ae k t] with z hz
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (mollifier_nonneg hε (y - z))]
    have hsplit : fderiv ℝ (G t) z (f k t y) - lieDeriv (f k) G t y =
        fderiv ℝ (G t) z (f k t y - f k t z) +
          (lieDeriv (f k) G t z - lieDeriv (f k) G t y) := by
      rw [map_sub, hz]; abel
    have hnorm_fd : ‖fderiv ℝ (G t) z‖ ≤ L := by
      simpa [Real.coe_toNNReal _ hL] using norm_fderiv_le_of_lipschitz ℝ hGt_lip (x₀ := z)
    have hpt : ‖fderiv ℝ (G t) z (f k t y) - lieDeriv (f k) G t y‖ ≤
        (L ^ 2 + L) * ‖y - z‖ := by
      rw [hsplit]
      calc ‖fderiv ℝ (G t) z (f k t y - f k t z) +
              (lieDeriv (f k) G t z - lieDeriv (f k) G t y)‖
        _ ≤ ‖fderiv ℝ (G t) z (f k t y - f k t z)‖ +
              ‖lieDeriv (f k) G t z - lieDeriv (f k) G t y‖ := norm_add_le _ _
        _ ≤ (‖fderiv ℝ (G t) z‖ * ‖f k t y - f k t z‖) + L * ‖z - y‖ :=
            add_le_add (ContinuousLinearMap.le_opNorm _ _) (hlie_lip k t z y)
        _ ≤ L * (L * ‖y - z‖) + L * ‖y - z‖ := by
            rw [norm_sub_rev z y]
            exact add_le_add (mul_le_mul hnorm_fd (hf.lip_f k t y z) (norm_nonneg _) hL) le_rfl
        _ = (L ^ 2 + L) * ‖y - z‖ := by ring
    calc mollifier n hε (y - z) * ‖fderiv ℝ (G t) z (f k t y) - lieDeriv (f k) G t y‖
      _ ≤ mollifier n hε (y - z) * ((L ^ 2 + L) * ‖y - z‖) :=
          mul_le_mul_of_nonneg_left hpt (mollifier_nonneg hε _)
      _ = (L ^ 2 + L) * (mollifier n hε (y - z) * ‖y - z‖) := by ring
      _ ≤ (L ^ 2 + L) * (mollifier n hε (y - z) * ε) :=
          mul_le_mul_of_nonneg_left (mollifier_mul_norm_le hε (y - z)) (by positivity)
      _ = mollifier n hε (y - z) * ((L ^ 2 + L) * ε) := by ring
  · rw [integral_mul_const, hρ_one, one_mul]

private lemma hasDerivAt_mollify_comp {n : ℕ} {ε L : ℝ} (hε : 0 < ε) (hL : 0 ≤ L)
    {G : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hG_lip : ∀ t y z, ‖G t y - G t z‖ ≤ L * ‖y - z‖) (hG_zero : ∀ t, G t 0 = 0)
    (hG_diff : ∀ t y, DifferentiableAt ℝ (fun s ↦ G s y) t)
    (hdG_lip : ∀ t y z, ‖timePartial G t y - timePartial G t z‖ ≤ L * ‖y - z‖)
    (hdG_zero : ∀ t, timePartial G t 0 = 0)
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} {σ : ℝ} {v : EuclideanSpace ℝ (Fin n)}
    (hγ : HasDerivAt γ v σ) :
    HasDerivAt (fun s ↦ mollify hε G s (γ s))
      (mollify hε (timePartial G) σ (γ σ) + fderiv ℝ (mollify hε G σ) (γ σ) v) σ := by
  let ρ : EuclideanSpace ℝ (Fin n) → ℝ := mollifier n hε
  have hd_t : HasDerivAt (fun s ↦ mollify hε G s (γ σ))
      (mollify hε (timePartial G) σ (γ σ)) σ :=
    hasDerivAt_mollify_time hε hL hG_lip hG_zero hG_diff hdG_lip hdG_zero σ (γ σ)
  have hd_x : HasDerivAt (fun s ↦ mollify hε G σ (γ s))
      (fderiv ℝ (mollify hε G σ) (γ σ) v) σ :=
    (hasFDerivAt_mollify_and_apply hε hL hG_lip hG_zero σ (γ σ)).1.hasFDerivAt.comp_hasDerivAt σ hγ
  let R : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦
    (mollify hε G s (γ s) - mollify hε G σ (γ s)) -
      (mollify hε G s (γ σ) - mollify hε G σ (γ σ))
  suffices hR : HasDerivAt R 0 σ by
    have hsum := ((hd_t.add hd_x).sub (hasDerivAt_const σ (mollify hε G σ (γ σ)))).add hR
    refine (hsum.congr_deriv (by abel)).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
    dsimp [R]; abel
  have hρ_comp : HasCompactSupport ρ := (mollifierBump n hε).hasCompactSupport_normed
  have hρ_c1 : ContDiff ℝ 1 ρ := (mollifierBump n hε).contDiff_normed
  obtain ⟨D, hρ_lip⟩ :=
    ContDiff.lipschitzWith_of_hasCompactSupport hρ_comp hρ_c1 one_ne_zero
  have hR0 : R σ = 0 := by simp [R]
  rw [hasDerivAt_iff_tendsto]
  simp only [hR0, sub_zero, smul_zero]
  let B : Set (EuclideanSpace ℝ (Fin n)) := closedBall (γ σ) (1 + ε)
  let K_const : ℝ := (D : ℝ) * (L * (‖γ σ‖ + 1 + ε))
  have hK_nonneg : 0 ≤ K_const := by dsimp [K_const]; positivity
  have hnear : ∀ᶠ s in 𝓝 σ, ‖γ s - γ σ‖ < 1 := by
    have hc := hγ.continuousAt
    exact (tendsto_iff_norm_sub_tendsto_zero.mp hc).eventually (gt_mem_nhds zero_lt_one)
  have hbound : ∀ᶠ s in 𝓝 σ, ‖s - σ‖⁻¹ * ‖R s‖ ≤
      (volume.real B * K_const) * ‖γ s - γ σ‖ := by
    filter_upwards [hnear] with s hs
    have hRs_eq : R s = ∫ z, (ρ (γ s - z) - ρ (γ σ - z)) • (G s z - G σ z) := by
      have hi1 :=
        (integrable_mollifier_smul hε hL (hG_lip s) (hG_zero s) (γ s)).comp_sub_left (γ s)
      have hi2 :=
        (integrable_mollifier_smul hε hL (hG_lip σ) (hG_zero σ) (γ s)).comp_sub_left (γ s)
      have hi3 :=
        (integrable_mollifier_smul hε hL (hG_lip s) (hG_zero s) (γ σ)).comp_sub_left (γ σ)
      have hi4 :=
        (integrable_mollifier_smul hε hL (hG_lip σ) (hG_zero σ) (γ σ)).comp_sub_left (γ σ)
      simp only [sub_sub_cancel] at hi1 hi2 hi3 hi4
      have hi12 : Integrable (fun z ↦
          mollifier n hε (γ s - z) • G s z - mollifier n hε (γ s - z) • G σ z) volume :=
        hi1.sub hi2
      have hi34 : Integrable (fun z ↦
          mollifier n hε (γ σ - z) • G s z - mollifier n hε (γ σ - z) • G σ z) volume :=
        hi3.sub hi4
      dsimp only [R]
      rw [mollify_eq_swap hε G s (γ s), mollify_eq_swap hε G σ (γ s),
        mollify_eq_swap hε G s (γ σ), mollify_eq_swap hε G σ (γ σ),
        ← integral_sub hi1 hi2, ← integral_sub hi3 hi4, ← integral_sub hi12 hi34]
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      simp only [sub_smul, smul_sub]; abel
    have hRs_norm : ‖R s‖ ≤ (volume.real B * K_const) * ‖γ s - γ σ‖ * ‖s - σ‖ := by
      rw [hRs_eq]
      let dom : EuclideanSpace ℝ (Fin n) → ℝ :=
        B.indicator fun _ ↦ K_const * ‖γ s - γ σ‖ * ‖s - σ‖
      have hdom_int : Integrable dom volume :=
        (integrable_indicator_iff measurableSet_closedBall).mpr
          (integrableOn_const measure_closedBall_lt_top.ne)
      refine (norm_integral_le_of_norm_le hdom_int ?_).trans_eq ?_
      · filter_upwards with z
        by_cases hz : z ∈ B
        · dsimp only [dom]
          rw [indicator_of_mem hz, norm_smul, Real.norm_eq_abs]
          have hdρ : |ρ (γ s - z) - ρ (γ σ - z)| ≤ (D : ℝ) * ‖γ s - γ σ‖ := by
            simpa [Real.dist_eq, dist_eq_norm, sub_sub_sub_cancel_right] using
              hρ_lip.dist_le_mul (γ s - z) (γ σ - z)
          have hGz : ‖G s z - G σ z‖ ≤ (L * (‖γ σ‖ + 1 + ε)) * ‖s - σ‖ := by
            refine (norm_time_sub_le hG_diff hdG_lip hdG_zero s σ z).trans ?_
            gcongr
            have h1 : ‖z - γ σ‖ ≤ 1 + ε := mem_closedBall_iff_norm.mp hz
            linarith [norm_sub_norm_le z (γ σ)]
          calc |ρ (γ s - z) - ρ (γ σ - z)| * ‖G s z - G σ z‖
            _ ≤ ((D : ℝ) * ‖γ s - γ σ‖) * ((L * (‖γ σ‖ + 1 + ε)) * ‖s - σ‖) :=
                mul_le_mul hdρ hGz (norm_nonneg _) (by positivity)
            _ = K_const * ‖γ s - γ σ‖ * ‖s - σ‖ := by dsimp [K_const]; ring
        · have hz_out : 1 + ε < ‖z - γ σ‖ := by
            rwa [mem_closedBall_iff_norm, not_le] at hz
          have h1 : ε ≤ ‖γ σ - z‖ := by rw [norm_sub_rev]; linarith
          have h2 : ε ≤ ‖γ s - z‖ := by
            have htri : ‖z - γ σ‖ ≤ ‖z - γ s‖ + ‖γ s - γ σ‖ :=
              norm_sub_le_norm_sub_add_norm_sub z (γ s) (γ σ)
            rw [norm_sub_rev z (γ s)] at htri
            linarith
          simp only [dom, indicator_of_notMem hz, ρ, mollifier_zero_of_le hε h1,
            mollifier_zero_of_le hε h2, sub_self, zero_smul, norm_zero, le_rfl]
      · dsimp only [dom]
        rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul]
        ring
    by_cases hsσ : s = σ
    · subst hsσ; simp
    · have hpos : 0 < ‖s - σ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hsσ)
      calc ‖s - σ‖⁻¹ * ‖R s‖
        _ ≤ ‖s - σ‖⁻¹ * ((volume.real B * K_const) * ‖γ s - γ σ‖ * ‖s - σ‖) :=
            mul_le_mul_of_nonneg_left hRs_norm (inv_nonneg.mpr hpos.le)
        _ = (volume.real B * K_const) * ‖γ s - γ σ‖ * (‖s - σ‖⁻¹ * ‖s - σ‖) := by ring
        _ = (volume.real B * K_const) * ‖γ s - γ σ‖ := by rw [inv_mul_cancel₀ hpos.ne', mul_one]
  have htend0 : Tendsto (fun s ↦ (volume.real B * K_const) * ‖γ s - γ σ‖) (𝓝 σ) (𝓝 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hγ.continuousAt).const_mul
      (volume.real B * K_const)
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) hbound htend0

private lemma absolutelyContinuousOnInterval_of_dist_le {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {x : ℝ → X} {g : ℝ → Y} {a b C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hx : AbsolutelyContinuousOnInterval x a b)
    (hdist : ∀ s₁ ∈ uIcc a b, ∀ s₂ ∈ uIcc a b,
      dist (g s₁) (g s₂) ≤ C₁ * dist (x s₁) (x s₂) + C₂ * dist s₁ s₂) :
    AbsolutelyContinuousOnInterval g a b := by
  rw [absolutelyContinuousOnInterval_iff] at hx ⊢
  intro η hη
  obtain ⟨δ₁, hδ₁, hxδ⟩ := hx (η / (2 * (C₁ + 1))) (div_pos hη (by linarith))
  let δ₂ : ℝ := η / (2 * (C₂ + 1))
  have hδ₂ : 0 < δ₂ := div_pos hη (by linarith)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun E hE hlen ↦ ?_⟩
  have hsum_x := hxδ E hE (hlen.trans_le (min_le_left _ _))
  have hlen₂ : ∑ i ∈ Finset.range E.1, dist (E.2 i).1 (E.2 i).2 < δ₂ :=
    hlen.trans_le (min_le_right _ _)
  have hle : ∑ i ∈ Finset.range E.1, dist (g (E.2 i).1) (g (E.2 i).2) ≤
      (C₁ + 1) * (∑ i ∈ Finset.range E.1, dist (x (E.2 i).1) (x (E.2 i).2)) +
      (C₂ + 1) * (∑ i ∈ Finset.range E.1, dist (E.2 i).1 (E.2 i).2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hmem := hE.1 i hi
    calc dist (g (E.2 i).1) (g (E.2 i).2)
      _ ≤ C₁ * dist (x (E.2 i).1) (x (E.2 i).2) + C₂ * dist (E.2 i).1 (E.2 i).2 :=
          hdist _ hmem.1 _ hmem.2
      _ ≤ (C₁ + 1) * dist (x (E.2 i).1) (x (E.2 i).2) +
            (C₂ + 1) * dist (E.2 i).1 (E.2 i).2 := by
          gcongr <;> linarith [dist_nonneg (x := x (E.2 i).1) (y := x (E.2 i).2),
            dist_nonneg (x := (E.2 i).1) (y := (E.2 i).2)]
  calc ∑ i ∈ Finset.range E.1, dist (g (E.2 i).1) (g (E.2 i).2)
    _ ≤ (C₁ + 1) * (∑ i ∈ Finset.range E.1, dist (x (E.2 i).1) (x (E.2 i).2)) +
          (C₂ + 1) * (∑ i ∈ Finset.range E.1, dist (E.2 i).1 (E.2 i).2) := hle
    _ < (C₁ + 1) * (η / (2 * (C₁ + 1))) + (C₂ + 1) * δ₂ := by
        refine add_lt_add (mul_lt_mul_of_pos_left hsum_x (by linarith))
          (mul_lt_mul_of_pos_left hlen₂ (by linarith))
    _ = η := by
        dsimp [δ₂]
        have h1 : C₁ + 1 ≠ 0 := by linarith
        have h2 : C₂ + 1 ≠ 0 := by linarith
        field_simp [h1, h2]; ring

private lemma chain_rule_esTrajectory {n l : ℕ}
    {f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : Fin l → ℝ → ℝ} (p : Fin l → ℝ) {L ω₁ : ℝ}
    (hu : AssumptionUi u) (hf : AssumptionFiWith f L) (hω : 0 < ω₁)
    (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    {G : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hG_lip : ∀ t y z, ‖G t y - G t z‖ ≤ L * ‖y - z‖)
    (hG_zero : ∀ t, G t 0 = 0)
    (hG_diff : ∀ t y, DifferentiableAt ℝ (fun s ↦ G s y) t)
    (hdG_cont : ∀ y, Continuous (fun t ↦ timePartial G t y))
    (hdG_lip : ∀ t y z, ‖timePartial G t y - timePartial G t z‖ ≤ L * ‖y - z‖)
    (hdG_zero : ∀ t, timePartial G t 0 = 0)
    (hlie_ae : ∀ (k : Fin (l + 1)) (t : ℝ),
      (fun y ↦ fderiv ℝ (G t) y (f k t y)) =ᵐ[volume] lieDeriv (f k) G t)
    (hlie_cont : ∀ (k : Fin (l + 1)) (y : EuclideanSpace ℝ (Fin n)),
      Continuous (fun t ↦ lieDeriv (f k) G t y))
    (hlie_lip : ∀ (k : Fin (l + 1)) (t : ℝ) (y z : EuclideanSpace ℝ (Fin n)),
      ‖lieDeriv (f k) G t y - lieDeriv (f k) G t z‖ ≤ L * ‖y - z‖)
    (ts τ : ℝ) :
    G τ (esTrajectory f u p ω₁ t₀ x₀ τ) - G ts (esTrajectory f u p ω₁ t₀ x₀ ts) =
      ∫ σ in ts..τ,
        (timePartial G σ (esTrajectory f u p ω₁ t₀ x₀ σ) +
          ∑ k : Fin (l + 1),
            scaledInput u p ω₁ k σ • lieDeriv (f k) G σ (esTrajectory f u p ω₁ t₀ x₀ σ)) := by
  let x := esTrajectory f u p ω₁ t₀ x₀
  have hf_ex : AssumptionFi f := ⟨L, hf⟩
  have hL : 0 ≤ L := hf.L_pos.le
  have htraj := isGlobalTrajectory_esTrajectory p hu hf_ex hω t₀ x₀
  have hx_eq : x = fun s ↦ x ts + ∫ r in ts..s, esVectorField f u p ω₁ r (x r) := by
    funext s
    have hsub := esTrajectory_sub_esTrajectory p hu hf_ex hω t₀ x₀ ts s
    dsimp only [x]
    rw [← hsub]
    abel
  have hx_ac : AbsolutelyContinuousOnInterval x ts τ := by
    have hac := ((LipschitzWith.const (x ts)).lipschitzOnWith.absolutelyContinuousOnInterval).add
      ((htraj.2.1 ts τ).absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc)
    exact hac.congr fun s _ ↦ (congrFun hx_eq s).symm
  have hx_deriv : ∀ᵐ σ, σ ∈ uIoc ts τ → HasDerivAt x (esVectorField f u p ω₁ σ (x σ)) σ := by
    filter_upwards [(htraj.2.1 ts τ).ae_hasDerivAt_integral] with σ hσ hmem
    have hd := (hσ (uIoc_subset_uIcc hmem) ts left_mem_uIcc).const_add (x ts)
    rwa [← hx_eq] at hd
  let V : ℝ → EuclideanSpace ℝ (Fin n) := fun σ ↦
    timePartial G σ (x σ) +
      ∑ k : Fin (l + 1), scaledInput u p ω₁ k σ • lieDeriv (f k) G σ (x σ)
  have hV_int : IntervalIntegrable V volume ts τ := by
    refine ((continuous_comp_of_cont_time_lip hL hdG_cont hdG_lip htraj.1).intervalIntegrable
      ts τ).add (intervalIntegrable_finsetSum Finset.univ fun k _ ↦ ?_)
    exact intervalIntegrable_smul_continuous (Real.rpow_pos_of_pos hω _).le
      (measurable_scaledInput hu p ω₁ k) (abs_scaledInput_le hu p hω k)
      (continuous_comp_of_cont_time_lip hL (hlie_cont k) (hlie_lip k) htraj.1) ts τ
  obtain ⟨M_x, hMx⟩ := isCompact_uIcc.exists_bound_of_continuousOn
    (htraj.1.continuousOn (s := uIcc ts τ))
  let R_x : ℝ := max M_x 0
  have hRx_nonneg : 0 ≤ R_x := le_max_right M_x 0
  let C_V : ℝ := L + (∑ k : Fin (l + 1), ω₁ ^ extPower p k) * (L ^ 2 + L)
  let K_tot : ℝ := 2 * L + C_V * |τ - ts|
  have hCV_nonneg : 0 ≤ C_V := add_nonneg hL (mul_nonneg
    (Finset.sum_nonneg fun k _ ↦ (Real.rpow_pos_of_pos hω _).le)
    (add_nonneg (sq_nonneg L) hL))
  have hK_nonneg : 0 ≤ K_tot :=
    add_nonneg (by linarith) (mul_nonneg hCV_nonneg (abs_nonneg _))
  have hK_pos : 0 < K_tot + 1 := by linarith
  let Δ := (G τ (x τ) - G ts (x ts)) - ∫ σ in ts..τ, V σ
  suffices hΔ_bound : ∀ ε : ℝ, 0 < ε → ‖Δ‖ ≤ K_tot * ε by
    suffices hΔ0 : Δ = 0 from sub_eq_zero.mp hΔ0
    by_contra hne
    have hpos : 0 < ‖Δ‖ := norm_pos_iff.mpr hne
    have hε : 0 < ‖Δ‖ / (2 * (K_tot + 1)) := div_pos hpos (mul_pos zero_lt_two hK_pos)
    have hle := hΔ_bound (‖Δ‖ / (2 * (K_tot + 1))) hε
    have hlt : K_tot * (‖Δ‖ / (2 * (K_tot + 1))) < ‖Δ‖ := by
      calc K_tot * (‖Δ‖ / (2 * (K_tot + 1)))
        _ < (K_tot + 1) * (‖Δ‖ / (2 * (K_tot + 1))) :=
            mul_lt_mul_of_pos_right (lt_add_one _) hε
        _ = ‖Δ‖ / 2 := by
            have hne' : K_tot + 1 ≠ 0 := hK_pos.ne'
            field_simp [hne']
        _ < ‖Δ‖ := half_lt_self hpos
    exact not_lt_of_ge hle hlt
  intro ε hε
  let Gε := mollify hε G
  let Vε : ℝ → EuclideanSpace ℝ (Fin n) := fun σ ↦
    mollify hε (timePartial G) σ (x σ) +
      fderiv ℝ (Gε σ) (x σ) (esVectorField f u p ω₁ σ (x σ))
  have hGε_ac : AbsolutelyContinuousOnInterval (fun σ ↦ Gε σ (x σ)) ts τ := by
    refine absolutelyContinuousOnInterval_of_dist_le (C₁ := L) (C₂ := L * (R_x + ε))
      hL (mul_nonneg hL (by linarith)) hx_ac fun s₁ _ s₂ hs₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, Real.dist_eq, ← Real.norm_eq_abs]
    have hx₂ : ‖x s₂‖ ≤ R_x := (hMx s₂ hs₂).trans (le_max_left M_x 0)
    calc ‖Gε s₁ (x s₁) - Gε s₂ (x s₂)‖
      _ ≤ ‖Gε s₁ (x s₁) - Gε s₁ (x s₂)‖ + ‖Gε s₁ (x s₂) - Gε s₂ (x s₂)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ L * ‖x s₁ - x s₂‖ + L * (‖x s₂‖ + ε) * ‖s₁ - s₂‖ :=
          add_le_add (norm_mollify_sub_space hε hL hG_lip hG_zero s₁ (x s₁) (x s₂))
            (norm_mollify_sub_time hε hL hG_lip hG_zero hG_diff hdG_lip hdG_zero s₁ s₂ (x s₂))
      _ ≤ L * ‖x s₁ - x s₂‖ + L * (R_x + ε) * ‖s₁ - s₂‖ := by gcongr
  have hGε_deriv : ∀ᵐ σ, σ ∈ uIoc ts τ → HasDerivAt (fun s ↦ Gε s (x s)) (Vε σ) σ := by
    filter_upwards [hx_deriv] with σ hσ hmem
    exact hasDerivAt_mollify_comp hε hL hG_lip hG_zero hG_diff hdG_lip hdG_zero (hσ hmem)
  have hFTC : ∫ σ in ts..τ, Vε σ = Gε τ (x τ) - Gε ts (x ts) :=
    hGε_ac.integral_eq_sub_of_ae_hasDerivAt hGε_deriv
  have hVε_int : IntervalIntegrable Vε volume ts τ :=
    hGε_ac.intervalIntegrable_of_ae_hasDerivAt hGε_deriv
  have hV_diff : ∀ σ : ℝ, ‖Vε σ - V σ‖ ≤ C_V * ε := fun σ ↦ by
    have hes : fderiv ℝ (Gε σ) (x σ) (esVectorField f u p ω₁ σ (x σ)) =
        ∑ k : Fin (l + 1),
          scaledInput u p ω₁ k σ • fderiv ℝ (Gε σ) (x σ) (f k σ (x σ)) := by
      rw [esVectorField_eq_sum_ext, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← scaledInput_def, map_smul]
    dsimp only [Vε, V]
    rw [hes, add_sub_add_comm, ← Finset.sum_sub_distrib]
    calc ‖(mollify hε (timePartial G) σ (x σ) - timePartial G σ (x σ)) +
            ∑ k : Fin (l + 1), (scaledInput u p ω₁ k σ • fderiv ℝ (Gε σ) (x σ) (f k σ (x σ)) -
              scaledInput u p ω₁ k σ • lieDeriv (f k) G σ (x σ))‖
      _ ≤ ‖mollify hε (timePartial G) σ (x σ) - timePartial G σ (x σ)‖ +
            ∑ k : Fin (l + 1), ‖scaledInput u p ω₁ k σ •
              (fderiv ℝ (Gε σ) (x σ) (f k σ (x σ)) - lieDeriv (f k) G σ (x σ))‖ := by
          refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
          simpa [smul_sub] using norm_sum_le Finset.univ
            (fun k : Fin (l + 1) ↦ scaledInput u p ω₁ k σ •
              (fderiv ℝ (Gε σ) (x σ) (f k σ (x σ)) - lieDeriv (f k) G σ (x σ)))
      _ ≤ L * ε + ∑ k : Fin (l + 1), ω₁ ^ extPower p k * ((L ^ 2 + L) * ε) := by
          refine add_le_add (norm_integral_mollifier_smul_sub_le hε hL (hdG_lip σ) (hdG_zero σ) _)
            (Finset.sum_le_sum fun k _ ↦ ?_)
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul (abs_scaledInput_le hu p hω k σ)
            (norm_fderiv_mollify_sub_lieDeriv_le hε hf hG_lip hG_zero hlie_ae hlie_lip k σ (x σ))
            (norm_nonneg _) (Real.rpow_pos_of_pos hω _).le
      _ = C_V * ε := by rw [← Finset.sum_mul]; dsimp [C_V]; ring
  have hint_err : ‖(∫ σ in ts..τ, Vε σ) - ∫ σ in ts..τ, V σ‖ ≤ C_V * ε * |τ - ts| := by
    rw [← intervalIntegral.integral_sub hVε_int hV_int]
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun σ _ ↦ hV_diff σ
  have hΔ_eq : Δ = (G τ (x τ) - Gε τ (x τ)) + (Gε ts (x ts) - G ts (x ts)) +
      ((∫ σ in ts..τ, Vε σ) - ∫ σ in ts..τ, V σ) := by
    dsimp only [Δ]; rw [hFTC]; abel
  rw [hΔ_eq]
  calc ‖(G τ (x τ) - Gε τ (x τ)) + (Gε ts (x ts) - G ts (x ts)) +
          ((∫ σ in ts..τ, Vε σ) - ∫ σ in ts..τ, V σ)‖
    _ ≤ ‖G τ (x τ) - Gε τ (x τ)‖ + ‖Gε ts (x ts) - G ts (x ts)‖ +
          ‖(∫ σ in ts..τ, Vε σ) - ∫ σ in ts..τ, V σ‖ := norm_add₃_le
    _ ≤ L * ε + L * ε + C_V * ε * |τ - ts| := by
        rw [norm_sub_rev (G τ (x τ))]
        exact add_le_add (add_le_add
          (norm_integral_mollifier_smul_sub_le hε hL (hG_lip τ) (hG_zero τ) (x τ))
          (norm_integral_mollifier_smul_sub_le hε hL (hG_lip ts) (hG_zero ts) (x ts))) hint_err
    _ = K_tot * ε := by dsimp [K_tot]; ring

/-! ### 2. Iterated dither integral symmetry and one-step expansion -/

/-- Symmetric product rule for iterated dither integrals:
$V_{ij}(t_s, t_e) + V_{ji}(t_s, t_e) = V_i(t_s, t_e) V_j(t_s, t_e)$. -/
theorem AssumptionUi.doubleIntegral_add_swap {l : ℕ} {u : Fin l → ℝ → ℝ}
    (hu : AssumptionUi u) (p : Fin l → ℝ) (ω : ℝ) (i j : Fin (l + 1)) (ts te : ℝ) :
    doubleIntegral u p ω i j ts te + doubleIntegral u p ω j i ts te =
      singleIntegral u p ω i ts te * singleIntegral u p ω j ts te := by
  let A : ℝ → ℝ := fun θ ↦ singleIntegral u p ω i ts θ
  let B : ℝ → ℝ := fun θ ↦ singleIntegral u p ω j ts θ
  have hA_eq : A = fun θ ↦ ∫ v in ts..θ, scaledInput u p ω i v :=
    funext (singleIntegral_def u p ω i ts)
  have hB_eq : B = fun θ ↦ ∫ v in ts..θ, scaledInput u p ω j v :=
    funext (singleIntegral_def u p ω j ts)
  have hi := hu.intervalIntegrable_scaledInput p ω i ts te
  have hj := hu.intervalIntegrable_scaledInput p ω j ts te
  have hA_ac : AbsolutelyContinuousOnInterval A ts te := by
    rw [hA_eq]
    exact hi.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
  have hB_ac : AbsolutelyContinuousOnInterval B ts te := by
    rw [hB_eq]
    exact hj.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
  have hder : ∀ᵐ θ, θ ∈ uIoc ts te → HasDerivAt (A * B)
      (scaledInput u p ω i θ * B θ + scaledInput u p ω j θ * A θ) θ := by
    filter_upwards [hi.ae_hasDerivAt_integral, hj.ae_hasDerivAt_integral] with θ hθi hθj hmem
    have h1 : HasDerivAt A (scaledInput u p ω i θ) θ := by
      rw [hA_eq]; exact hθi (uIoc_subset_uIcc hmem) ts left_mem_uIcc
    have h2 : HasDerivAt B (scaledInput u p ω j θ) θ := by
      rw [hB_eq]; exact hθj (uIoc_subset_uIcc hmem) ts left_mem_uIcc
    exact (h1.mul h2).congr_deriv (by ring)
  have hFTC := (hA_ac.mul hB_ac).integral_eq_sub_of_ae_hasDerivAt hder
  have hA0 : A ts = 0 := by
    dsimp [A]; rw [singleIntegral_def, intervalIntegral.integral_same]
  simp only [Pi.mul_apply, hA0, zero_mul, sub_zero] at hFTC
  have hint1 : IntervalIntegrable (fun θ ↦ scaledInput u p ω i θ * B θ) volume ts te :=
    hi.mul_continuousOn (hu.continuous_singleIntegral p ω j ts).continuousOn
  have hint2 : IntervalIntegrable (fun θ ↦ scaledInput u p ω j θ * A θ) volume ts te :=
    hj.mul_continuousOn (hu.continuous_singleIntegral p ω i ts).continuousOn
  rw [intervalIntegral.integral_add hint1 hint2] at hFTC
  rw [doubleIntegral_def, doubleIntegral_def]
  exact hFTC

private lemma doubleIntegral_self {l : ℕ} {u : Fin l → ℝ → ℝ}
    (hu : AssumptionUi u) (p : Fin l → ℝ) (ω : ℝ) (i : Fin (l + 1)) (ts te : ℝ) :
    doubleIntegral u p ω i i ts te = (1 / 2 : ℝ) * singleIntegral u p ω i ts te ^ 2 := by
  have h := hu.doubleIntegral_add_swap p ω i i ts te
  linarith [sq (singleIntegral u p ω i ts te)]

private lemma sum_prod_eq_upperPairs_add_diag {l : ℕ} {E : Type*} [AddCommGroup E]
    (Φ : Fin l → Fin l → E) :
    ∑ i : Fin l, ∑ j : Fin l, Φ i j =
      (∑ ij ∈ upperPairs l, (Φ ij.1 ij.2 + Φ ij.2 ij.1)) + ∑ i : Fin l, Φ i i := by
  rw [← Fintype.sum_prod_type']
  have h1 := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin l × Fin l))
    (fun ij : Fin l × Fin l ↦ ij.1 < ij.2) (fun ij ↦ Φ ij.1 ij.2)).symm
  have hup : Finset.univ.filter (fun ij : Fin l × Fin l ↦ ij.1 < ij.2) = upperPairs l :=
    (upperPairs_def l).symm
  rw [hup] at h1
  let S_ge := Finset.univ.filter (fun ij : Fin l × Fin l ↦ ¬ ij.1 < ij.2)
  have h2 := (Finset.sum_filter_add_sum_filter_not S_ge
    (fun ij : Fin l × Fin l ↦ ij.1 = ij.2) (fun ij ↦ Φ ij.1 ij.2)).symm
  have heq_diag : (∑ ij ∈ S_ge.filter (fun ij ↦ ij.1 = ij.2), Φ ij.1 ij.2) =
      ∑ i : Fin l, Φ i i := by
    refine (Finset.sum_bij (fun (i : Fin l) _ ↦ (i, i)) ?_ ?_ ?_ ?_).symm
    · intro i _; simp [S_ge]
    · intro a _ b _ h; exact Prod.ext_iff.mp h |>.1
    · intro ij hij
      simp only [S_ge, Finset.mem_filter, Finset.mem_univ, true_and] at hij
      exact ⟨ij.1, Finset.mem_univ _, Prod.ext rfl hij.2⟩
    · intro i _; rfl
  have heq_lower : (∑ ij ∈ S_ge.filter (fun ij ↦ ¬ ij.1 = ij.2), Φ ij.1 ij.2) =
      ∑ ij ∈ upperPairs l, Φ ij.2 ij.1 := by
    refine (Finset.sum_bij (fun (ij : Fin l × Fin l) _ ↦ (ij.2, ij.1)) ?_ ?_ ?_ ?_).symm
    · intro ij hij
      rw [mem_upperPairs] at hij
      simp only [S_ge, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨not_lt.mpr hij.le, hij.ne'⟩
    · intro a _ b _ h
      obtain ⟨h2, h1'⟩ := Prod.ext_iff.mp h
      exact Prod.ext h1' h2
    · intro ij hij
      simp only [S_ge, Finset.mem_filter, Finset.mem_univ, true_and] at hij
      have hgt : ij.2 < ij.1 := lt_of_le_of_ne (not_lt.mp hij.1) (Ne.symm hij.2)
      exact ⟨(ij.2, ij.1), mem_upperPairs.mpr hgt, rfl⟩
    · intro ij _; rfl
  rw [h1, h2, heq_diag, heq_lower, Finset.sum_add_distrib]
  abel

/-- Single-interval third-order Chen–Fliess functional expansion of `esTrajectory` between any
$t_s, t_e \in \mathbb{R}$. -/
theorem esTrajectory_sub_eq_step_expansion {n l : ℕ}
    {f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : Fin l → ℝ → ℝ} {p : Fin l → ℝ}
    (hu : AssumptionUi u) (hf : AssumptionFi f) {ω₁ : ℝ} (hω : 0 < ω₁)
    (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (ts te : ℝ) :
    esTrajectory f u p ω₁ t₀ x₀ te - esTrajectory f u p ω₁ t₀ x₀ ts =
      (∫ θ in ts..te, f 0 θ (esTrajectory f u p ω₁ t₀ x₀ θ)) +
      termQV1 f u p ω₁ t₀ x₀ ts te +
      termQV2 f u p ω₁ t₀ x₀ ts te +
      termQ1 f u p ω₁ t₀ x₀ ts te +
      termQ1T f u p ω₁ t₀ x₀ ts te +
      termH f u p ω₁ t₀ x₀ ts te +
      termR f u p ω₁ t₀ x₀ ts te := by
  obtain ⟨L, hfL⟩ := hf
  have hL : 0 ≤ L := hfL.L_pos.le
  let x := esTrajectory f u p ω₁ t₀ x₀
  have hx_cont : Continuous x := continuous_esTrajectory p hu ⟨L, hfL⟩ hω t₀ x₀
  have hf_cont : ∀ k : Fin (l + 1), Continuous (fun s ↦ f k s (x s)) := fun k ↦
    continuous_comp_of_cont_time_lip hL (hfL.cont_f k) (hfL.lip_f k) hx_cont
  have hdf_cont : ∀ i : Fin l, Continuous (fun s ↦ timePartial (f i.succ) s (x s)) := fun i ↦
    continuous_comp_of_cont_time_lip hL (hfL.cont_df i.succ) (hfL.lip_df i.succ) hx_cont
  have hlie1_cont : ∀ (i : Fin l) (j : Fin (l + 1)),
      Continuous (fun s ↦ lieDeriv (f j) (f i.succ) s (x s)) := fun i j ↦
    continuous_comp_of_cont_time_lip hL (hfL.cont_lie1 i.succ j) (hfL.lip_lie1 i.succ j) hx_cont
  have hdlie1_cont : ∀ (i : Fin l) (j : Fin (l + 1)),
      Continuous (fun s ↦ timePartial (lieDeriv (f j) (f i.succ)) s (x s)) := fun i j ↦
    continuous_comp_of_cont_time_lip hL (hfL.cont_dlie1 i.succ j) (hfL.lip_dlie1 i.succ j) hx_cont
  have hlie2_cont : ∀ (i : Fin l) (j m : Fin (l + 1)),
      Continuous (fun s ↦ lieDeriv (f m) (lieDeriv (f j) (f i.succ)) s (x s)) := fun i j m ↦
    continuous_comp_of_cont_time_lip hL (hfL.cont_lie2 i.succ j m) (hfL.lip_lie2 i.succ j m) hx_cont
  have hv_smul_int : ∀ (j : Fin (l + 1)) {ψ : ℝ → EuclideanSpace ℝ (Fin n)},
      Continuous ψ → ∀ a b, IntervalIntegrable (fun s ↦ scaledInput u p ω₁ j s • ψ s) volume a b :=
    fun j {_} hψ a b ↦ intervalIntegrable_smul_continuous (Real.rpow_pos_of_pos hω _).le
      (measurable_scaledInput hu p ω₁ j) (abs_scaledInput_le hu p hω j) hψ a b
  -- Step 0: Split drift `f 0` and dither channels `i.succ`
  have hstep0 : x te - x ts = (∫ θ in ts..te, f 0 θ (x θ)) +
      ∑ i : Fin l, ∫ θ in ts..te, scaledInput u p ω₁ i.succ θ • f i.succ θ (x θ) := by
    rw [esTrajectory_sub_esTrajectory p hu ⟨L, hfL⟩ hω t₀ x₀ ts te]
    have heq : (fun s ↦ esVectorField f u p ω₁ s (x s)) = fun s ↦
        f 0 s (x s) + ∑ i : Fin l, scaledInput u p ω₁ i.succ s • f i.succ s (x s) := by
      funext s; rw [esVectorField_def]; simp_rw [scaledInput_succ]
    rw [heq, intervalIntegral.integral_add ((hf_cont 0).intervalIntegrable ts te)
      (intervalIntegrable_finsetSum Finset.univ fun i _ ↦
        hv_smul_int i.succ (hf_cont i.succ) ts te),
      intervalIntegral.integral_finsetSum fun i _ ↦ hv_smul_int i.succ (hf_cont i.succ) ts te]
  -- Step 1: Expand `f i.succ θ (x θ)` via `chain_rule_esTrajectory`
  have hexp1 : ∀ (i : Fin l) (θ : ℝ), f i.succ θ (x θ) = f i.succ ts (x ts) +
      (∫ τ in ts..θ, timePartial (f i.succ) τ (x τ)) +
      ∑ j : Fin (l + 1), ∫ τ in ts..θ,
        scaledInput u p ω₁ j τ • lieDeriv (f j) (f i.succ) τ (x τ) := by
    intro i θ
    have hcr := chain_rule_esTrajectory p hu hfL hω t₀ x₀ (hfL.lip_f i.succ) (hfL.zero_f i.succ)
      (hfL.diff_time_f i.succ) (hfL.cont_df i.succ) (hfL.lip_df i.succ) (hfL.zero_df i.succ)
      (fun k t ↦ hfL.ae_eq_lie1 i.succ k t) (fun k y ↦ hfL.cont_lie1 i.succ k y)
      (fun k t y z ↦ hfL.lip_lie1 i.succ k t y z) ts θ
    rw [eq_add_of_sub_eq' hcr, intervalIntegral.integral_add ((hdf_cont i).intervalIntegrable ts θ)
      (intervalIntegrable_finsetSum Finset.univ fun j _ ↦ hv_smul_int j (hlie1_cont i j) ts θ),
      intervalIntegral.integral_finsetSum fun j _ ↦ hv_smul_int j (hlie1_cont i j) ts θ,
      add_assoc]
  -- Step 2: Expand `lieDeriv (f j) (f i.succ) τ (x τ)` via `chain_rule_esTrajectory`
  have hexp2 : ∀ (i : Fin l) (j : Fin (l + 1)) (τ : ℝ),
      lieDeriv (f j) (f i.succ) τ (x τ) = lieDeriv (f j) (f i.succ) ts (x ts) +
        (∫ σ in ts..τ, timePartial (lieDeriv (f j) (f i.succ)) σ (x σ)) +
        ∑ m : Fin (l + 1), ∫ σ in ts..τ,
          scaledInput u p ω₁ m σ • lieDeriv (f m) (lieDeriv (f j) (f i.succ)) σ (x σ) := by
    intro i j τ
    have hcr := chain_rule_esTrajectory p hu hfL hω t₀ x₀ (hfL.lip_lie1 i.succ j)
      (hfL.zero_lie1 i.succ j) (hfL.diff_time_lie1 i.succ j) (hfL.cont_dlie1 i.succ j)
      (hfL.lip_dlie1 i.succ j) (hfL.zero_dlie1 i.succ j)
      (fun m t ↦ hfL.ae_eq_lie2 i.succ j m t) (fun m y ↦ hfL.cont_lie2 i.succ j m y)
      (fun m t y z ↦ hfL.lip_lie2 i.succ j m t y z) ts τ
    rw [eq_add_of_sub_eq' hcr, intervalIntegral.integral_add
      ((hdlie1_cont i j).intervalIntegrable ts τ)
      (intervalIntegrable_finsetSum Finset.univ fun m _ ↦ hv_smul_int m (hlie2_cont i j m) ts τ),
      intervalIntegral.integral_finsetSum fun m _ ↦ hv_smul_int m (hlie2_cont i j m) ts τ,
      add_assoc]
  -- Evaluate each channel `i` in Step 1
  have hchan1 : (∑ i : Fin l, ∫ θ in ts..te, scaledInput u p ω₁ i.succ θ • f i.succ θ (x θ)) =
      (∑ i : Fin l, singleIntegral u p ω₁ i.succ ts te • f i.succ ts (x ts)) +
      termQV1 f u p ω₁ t₀ x₀ ts te +
      ∑ i : Fin l, ∑ j : Fin (l + 1), ∫ θ in ts..te, scaledInput u p ω₁ i.succ θ •
        ∫ τ in ts..θ, scaledInput u p ω₁ j τ • lieDeriv (f j) (f i.succ) τ (x τ) := by
    have hprim_df : ∀ i : Fin l,
        Continuous (fun θ ↦ ∫ τ in ts..θ, timePartial (f i.succ) τ (x τ)) :=
      fun i ↦ intervalIntegral.continuous_primitive
        (fun a b ↦ (hdf_cont i).intervalIntegrable a b) ts
    have hprim_lie1 : ∀ (i : Fin l) (j : Fin (l + 1)), Continuous (fun θ ↦
        ∫ τ in ts..θ, scaledInput u p ω₁ j τ • lieDeriv (f j) (f i.succ) τ (x τ)) :=
      fun i j ↦ intervalIntegral.continuous_primitive (hv_smul_int j (hlie1_cont i j)) ts
    have hterm : ∀ i : Fin l,
        (∫ θ in ts..te, scaledInput u p ω₁ i.succ θ • f i.succ θ (x θ)) =
          singleIntegral u p ω₁ i.succ ts te • f i.succ ts (x ts) +
          (ω₁ ^ p i • ∫ θ in ts..te, ∫ τ in ts..θ,
            u i (ω₁ * θ) • timePartial (f i.succ) τ (x τ)) +
          ∑ j : Fin (l + 1), ∫ θ in ts..te, scaledInput u p ω₁ i.succ θ •
            ∫ τ in ts..θ, scaledInput u p ω₁ j τ • lieDeriv (f j) (f i.succ) τ (x τ) := by
      intro i
      have hcongr1 : (fun θ ↦ scaledInput u p ω₁ i.succ θ • f i.succ θ (x θ)) = fun θ ↦
          (scaledInput u p ω₁ i.succ θ • f i.succ ts (x ts) +
            scaledInput u p ω₁ i.succ θ • ∫ τ in ts..θ, timePartial (f i.succ) τ (x τ)) +
          ∑ j : Fin (l + 1), scaledInput u p ω₁ i.succ θ •
            ∫ τ in ts..θ, scaledInput u p ω₁ j τ • lieDeriv (f j) (f i.succ) τ (x τ) := by
        funext θ
        rw [hexp1 i θ, smul_add, smul_add, Finset.smul_sum]
      rw [hcongr1]
      have hi_c : IntervalIntegrable
          (fun θ ↦ scaledInput u p ω₁ i.succ θ • f i.succ ts (x ts)) volume ts te :=
        hv_smul_int i.succ continuous_const ts te
      have hi_df := hv_smul_int i.succ (hprim_df i) ts te
      have hi_sum := intervalIntegrable_finsetSum Finset.univ fun j _ ↦
        hv_smul_int i.succ (hprim_lie1 i j) ts te
      have hqv : (fun θ ↦ scaledInput u p ω₁ i.succ θ •
          ∫ τ in ts..θ, timePartial (f i.succ) τ (x τ)) = fun θ ↦
          ω₁ ^ p i • ∫ τ in ts..θ, u i (ω₁ * θ) • timePartial (f i.succ) τ (x τ) := by
        funext θ
        rw [scaledInput_succ, mul_smul, ← intervalIntegral.integral_smul]
      rw [intervalIntegral.integral_add (hi_c.add hi_df) hi_sum,
        intervalIntegral.integral_add hi_c hi_df,
        intervalIntegral.integral_finsetSum fun j _ ↦ hv_smul_int i.succ (hprim_lie1 i j) ts te,
        intervalIntegral.integral_smul_const, ← singleIntegral_def, hqv,
        intervalIntegral.integral_smul]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, termQV1_def]
  -- Evaluate the double sum over `i, j` using Step 2
  have hchan2 : (∑ i : Fin l, ∑ j : Fin (l + 1), ∫ θ in ts..te, scaledInput u p ω₁ i.succ θ •
      ∫ τ in ts..θ, scaledInput u p ω₁ j τ • lieDeriv (f j) (f i.succ) τ (x τ)) =
      (∑ i : Fin l, ∑ j : Fin (l + 1),
        doubleIntegral u p ω₁ i.succ j ts te • lieDeriv (f j) (f i.succ) ts (x ts)) +
      termQV2 f u p ω₁ t₀ x₀ ts te +
      termR f u p ω₁ t₀ x₀ ts te := by
    have hp_dlie : ∀ (i : Fin l) (j : Fin (l + 1)), Continuous (fun τ ↦
        ∫ σ in ts..τ, timePartial (lieDeriv (f j) (f i.succ)) σ (x σ)) :=
      fun i j ↦ intervalIntegral.continuous_primitive
        (fun a b ↦ (hdlie1_cont i j).intervalIntegrable a b) ts
    have hp_lie2 : ∀ (i : Fin l) (j m : Fin (l + 1)), Continuous (fun τ ↦
        ∫ σ in ts..τ, scaledInput u p ω₁ m σ •
          lieDeriv (f m) (lieDeriv (f j) (f i.succ)) σ (x σ)) :=
      fun i j m ↦ intervalIntegral.continuous_primitive (hv_smul_int m (hlie2_cont i j m)) ts
    have hinner : ∀ (i : Fin l) (j : Fin (l + 1)) (θ : ℝ),
        (∫ τ in ts..θ, scaledInput u p ω₁ j τ • lieDeriv (f j) (f i.succ) τ (x τ)) =
          singleIntegral u p ω₁ j ts θ • lieDeriv (f j) (f i.succ) ts (x ts) +
          (∫ τ in ts..θ, scaledInput u p ω₁ j τ •
            ∫ σ in ts..τ, timePartial (lieDeriv (f j) (f i.succ)) σ (x σ)) +
          ∑ m : Fin (l + 1), ∫ τ in ts..θ, scaledInput u p ω₁ j τ •
            ∫ σ in ts..τ, scaledInput u p ω₁ m σ •
              lieDeriv (f m) (lieDeriv (f j) (f i.succ)) σ (x σ) := by
      intro i j θ
      have hcongr2 : (fun τ ↦ scaledInput u p ω₁ j τ • lieDeriv (f j) (f i.succ) τ (x τ)) =
          fun τ ↦
            (scaledInput u p ω₁ j τ • lieDeriv (f j) (f i.succ) ts (x ts) +
              scaledInput u p ω₁ j τ •
                ∫ σ in ts..τ, timePartial (lieDeriv (f j) (f i.succ)) σ (x σ)) +
            ∑ m : Fin (l + 1), scaledInput u p ω₁ j τ •
              ∫ σ in ts..τ, scaledInput u p ω₁ m σ •
                lieDeriv (f m) (lieDeriv (f j) (f i.succ)) σ (x σ) := by
        funext τ
        rw [hexp2 i j τ, smul_add, smul_add, Finset.smul_sum]
      rw [hcongr2]
      have hj_c : IntervalIntegrable
          (fun τ ↦ scaledInput u p ω₁ j τ • lieDeriv (f j) (f i.succ) ts (x ts)) volume ts θ :=
        hv_smul_int j continuous_const ts θ
      have hj_d := hv_smul_int j (hp_dlie i j) ts θ
      have hj_s := intervalIntegrable_finsetSum Finset.univ fun m _ ↦
        hv_smul_int j (hp_lie2 i j m) ts θ
      rw [intervalIntegral.integral_add (hj_c.add hj_d) hj_s,
        intervalIntegral.integral_add hj_c hj_d,
        intervalIntegral.integral_finsetSum fun m _ ↦ hv_smul_int j (hp_lie2 i j m) ts θ,
        intervalIntegral.integral_smul_const, ← singleIntegral_def]
    have houter : ∀ (i : Fin l) (j : Fin (l + 1)),
        (∫ θ in ts..te, scaledInput u p ω₁ i.succ θ •
          ∫ τ in ts..θ, scaledInput u p ω₁ j τ • lieDeriv (f j) (f i.succ) τ (x τ)) =
        doubleIntegral u p ω₁ i.succ j ts te • lieDeriv (f j) (f i.succ) ts (x ts) +
        (ω₁ ^ (p i + extPower p j) • ∫ θ in ts..te, u i (ω₁ * θ) •
          ∫ τ in ts..θ, extInput u j (ω₁ * τ) •
            ∫ σ in ts..τ, timePartial (lieDeriv (f j) (f i.succ)) σ (x σ)) +
        ∑ m : Fin (l + 1), ω₁ ^ (p i + extPower p j + extPower p m) •
          ∫ θ in ts..te, u i (ω₁ * θ) • ∫ τ in ts..θ, extInput u j (ω₁ * τ) •
            ∫ σ in ts..τ, extInput u m (ω₁ * σ) •
              lieDeriv (f m) (lieDeriv (f j) (f i.succ)) σ (x σ) := by
      intro i j
      have hcongr_out : (fun θ ↦ scaledInput u p ω₁ i.succ θ •
          ∫ τ in ts..θ, scaledInput u p ω₁ j τ • lieDeriv (f j) (f i.succ) τ (x τ)) = fun θ ↦
          (scaledInput u p ω₁ i.succ θ •
              (singleIntegral u p ω₁ j ts θ • lieDeriv (f j) (f i.succ) ts (x ts)) +
            scaledInput u p ω₁ i.succ θ •
              ∫ τ in ts..θ, scaledInput u p ω₁ j τ •
                ∫ σ in ts..τ, timePartial (lieDeriv (f j) (f i.succ)) σ (x σ)) +
          ∑ m : Fin (l + 1), scaledInput u p ω₁ i.succ θ •
            ∫ τ in ts..θ, scaledInput u p ω₁ j τ •
              ∫ σ in ts..τ, scaledInput u p ω₁ m σ •
                lieDeriv (f m) (lieDeriv (f j) (f i.succ)) σ (x σ) := by
        funext θ
        rw [hinner i j θ, smul_add, smul_add, Finset.smul_sum]
      rw [hcongr_out]
      have hc_1 : Continuous (fun θ ↦
          singleIntegral u p ω₁ j ts θ • lieDeriv (f j) (f i.succ) ts (x ts)) :=
        (hu.continuous_singleIntegral p ω₁ j ts).smul continuous_const
      have hc_2 : Continuous (fun θ ↦ ∫ τ in ts..θ, scaledInput u p ω₁ j τ •
          ∫ σ in ts..τ, timePartial (lieDeriv (f j) (f i.succ)) σ (x σ)) :=
        intervalIntegral.continuous_primitive (hv_smul_int j (hp_dlie i j)) ts
      have hc_3 : ∀ m : Fin (l + 1), Continuous (fun θ ↦ ∫ τ in ts..θ, scaledInput u p ω₁ j τ •
          ∫ σ in ts..τ, scaledInput u p ω₁ m σ •
            lieDeriv (f m) (lieDeriv (f j) (f i.succ)) σ (x σ)) :=
        fun m ↦ intervalIntegral.continuous_primitive (hv_smul_int j (hp_lie2 i j m)) ts
      have hi_1 := hv_smul_int i.succ hc_1 ts te
      have hi_2 := hv_smul_int i.succ hc_2 ts te
      have hi_3 := intervalIntegrable_finsetSum Finset.univ fun m _ ↦
        hv_smul_int i.succ (hc_3 m) ts te
      have heq1 : (∫ θ in ts..te, scaledInput u p ω₁ i.succ θ •
          (singleIntegral u p ω₁ j ts θ • lieDeriv (f j) (f i.succ) ts (x ts))) =
          doubleIntegral u p ω₁ i.succ j ts te • lieDeriv (f j) (f i.succ) ts (x ts) := by
        simp_rw [smul_smul]
        rw [intervalIntegral.integral_smul_const, ← doubleIntegral_def]
      have heq2 : (fun θ ↦ scaledInput u p ω₁ i.succ θ • ∫ τ in ts..θ, scaledInput u p ω₁ j τ •
          ∫ σ in ts..τ, timePartial (lieDeriv (f j) (f i.succ)) σ (x σ)) = fun θ ↦
          ω₁ ^ (p i + extPower p j) • (u i (ω₁ * θ) • ∫ τ in ts..θ, extInput u j (ω₁ * τ) •
            ∫ σ in ts..τ, timePartial (lieDeriv (f j) (f i.succ)) σ (x σ)) := by
        funext θ
        have h_in : (∫ τ in ts..θ, scaledInput u p ω₁ j τ •
            ∫ σ in ts..τ, timePartial (lieDeriv (f j) (f i.succ)) σ (x σ)) =
            ω₁ ^ extPower p j • ∫ τ in ts..θ, extInput u j (ω₁ * τ) •
              ∫ σ in ts..τ, timePartial (lieDeriv (f j) (f i.succ)) σ (x σ) := by
          simp_rw [scaledInput_def, mul_smul]
          exact intervalIntegral.integral_smul _ _
        rw [h_in, scaledInput_succ, mul_smul, smul_comm (u i (ω₁ * θ)),
          ← mul_smul, ← Real.rpow_add hω]
      have heq3 : ∀ m : Fin (l + 1),
          (∫ θ in ts..te, scaledInput u p ω₁ i.succ θ • ∫ τ in ts..θ, scaledInput u p ω₁ j τ •
            ∫ σ in ts..τ, scaledInput u p ω₁ m σ •
              lieDeriv (f m) (lieDeriv (f j) (f i.succ)) σ (x σ)) =
          ω₁ ^ (p i + extPower p j + extPower p m) •
            ∫ θ in ts..te, u i (ω₁ * θ) • ∫ τ in ts..θ, extInput u j (ω₁ * τ) •
              ∫ σ in ts..τ, extInput u m (ω₁ * σ) •
                lieDeriv (f m) (lieDeriv (f j) (f i.succ)) σ (x σ) := fun m ↦ by
        have hfn : (fun θ ↦ scaledInput u p ω₁ i.succ θ • ∫ τ in ts..θ, scaledInput u p ω₁ j τ •
            ∫ σ in ts..τ, scaledInput u p ω₁ m σ •
              lieDeriv (f m) (lieDeriv (f j) (f i.succ)) σ (x σ)) = fun θ ↦
            ω₁ ^ (p i + extPower p j + extPower p m) •
              (u i (ω₁ * θ) • ∫ τ in ts..θ, extInput u j (ω₁ * τ) •
                ∫ σ in ts..τ, extInput u m (ω₁ * σ) •
                  lieDeriv (f m) (lieDeriv (f j) (f i.succ)) σ (x σ)) := by
          funext θ
          have h_in2 : ∀ τ, (∫ σ in ts..τ, scaledInput u p ω₁ m σ •
              lieDeriv (f m) (lieDeriv (f j) (f i.succ)) σ (x σ)) =
              ω₁ ^ extPower p m • ∫ σ in ts..τ, extInput u m (ω₁ * σ) •
                lieDeriv (f m) (lieDeriv (f j) (f i.succ)) σ (x σ) := fun τ ↦ by
            simp_rw [scaledInput_def, mul_smul]
            exact intervalIntegral.integral_smul _ _
          have h_in1 : (∫ τ in ts..θ, scaledInput u p ω₁ j τ •
              ∫ σ in ts..τ, scaledInput u p ω₁ m σ •
                lieDeriv (f m) (lieDeriv (f j) (f i.succ)) σ (x σ)) =
              (ω₁ ^ extPower p j * ω₁ ^ extPower p m) •
                ∫ τ in ts..θ, extInput u j (ω₁ * τ) • ∫ σ in ts..τ, extInput u m (ω₁ * σ) •
                  lieDeriv (f m) (lieDeriv (f j) (f i.succ)) σ (x σ) := by
            simp_rw [h_in2, scaledInput_def, mul_smul,
              smul_comm (extInput u j _) (ω₁ ^ extPower p m), intervalIntegral.integral_smul]
          rw [h_in1, scaledInput_succ, mul_smul, smul_comm (u i (ω₁ * θ)),
            ← mul_smul, ← Real.rpow_add hω, ← Real.rpow_add hω, add_assoc]
        rw [hfn, intervalIntegral.integral_smul]
      rw [intervalIntegral.integral_add (hi_1.add hi_2) hi_3,
        intervalIntegral.integral_add hi_1 hi_2,
        intervalIntegral.integral_finsetSum fun m _ ↦ hv_smul_int i.succ (hc_3 m) ts te,
        heq1, heq2, intervalIntegral.integral_smul]
      simp_rw [heq3]
    simp_rw [houter, Finset.sum_add_distrib]
    rw [termQV2_def, termR_def]
  -- Split `j = 0` (`termQ1`) and `j = k.succ` (`termQ1T` + Lie-bracket part of `termH`)
  have hconst_split :
      (∑ i : Fin l, singleIntegral u p ω₁ i.succ ts te • f i.succ ts (x ts)) +
      (∑ i : Fin l, ∑ j : Fin (l + 1),
        doubleIntegral u p ω₁ i.succ j ts te • lieDeriv (f j) (f i.succ) ts (x ts)) =
      termQ1 f u p ω₁ t₀ x₀ ts te + termQ1T f u p ω₁ t₀ x₀ ts te +
        termH f u p ω₁ t₀ x₀ ts te := by
    simp_rw [Fin.sum_univ_succ (f := fun j ↦
      doubleIntegral u p ω₁ _ j ts te • lieDeriv (f j) _ ts (x ts))]
    rw [Finset.sum_add_distrib]
    have hprod := sum_prod_eq_upperPairs_add_diag (fun i j : Fin l ↦
      doubleIntegral u p ω₁ i.succ j.succ ts te • lieDeriv (f j.succ) (f i.succ) ts (x ts))
    have hpair : ∀ ij ∈ upperPairs l,
        doubleIntegral u p ω₁ ij.1.succ ij.2.succ ts te •
          lieDeriv (f ij.2.succ) (f ij.1.succ) ts (x ts) +
        doubleIntegral u p ω₁ ij.2.succ ij.1.succ ts te •
          lieDeriv (f ij.1.succ) (f ij.2.succ) ts (x ts) =
        (singleIntegral u p ω₁ ij.1.succ ts te * singleIntegral u p ω₁ ij.2.succ ts te) •
          lieDeriv (f ij.2.succ) (f ij.1.succ) ts (x ts) +
        doubleIntegral u p ω₁ ij.2.succ ij.1.succ ts te •
          lieBracketField (f ij.1.succ) (f ij.2.succ) ts (x ts) := by
      intro ij _
      have hsym := eq_sub_of_add_eq (hu.doubleIntegral_add_swap p ω₁ ij.1.succ ij.2.succ ts te)
      rw [hsym, sub_smul, lieBracketField_def, smul_sub]
      abel
    have hdiag : (∑ i : Fin l,
        doubleIntegral u p ω₁ i.succ i.succ ts te • lieDeriv (f i.succ) (f i.succ) ts (x ts)) =
        (1 / 2 : ℝ) • ∑ i : Fin l,
          (singleIntegral u p ω₁ i.succ ts te ^ 2) •
            lieDeriv (f i.succ) (f i.succ) ts (x ts) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [doubleIntegral_self hu p ω₁ i.succ ts te, mul_smul]
    rw [hprod, Finset.sum_congr rfl hpair, Finset.sum_add_distrib, hdiag,
      termQ1_def, termQ1T_def, termH_def]
    abel
  rw [hstep0, hchan1, hchan2]
  have hrearr : (∫ θ in ts..te, f 0 θ (x θ)) +
      ((∑ i : Fin l, singleIntegral u p ω₁ i.succ ts te • f i.succ ts (x ts)) +
        termQV1 f u p ω₁ t₀ x₀ ts te +
        ((∑ i : Fin l, ∑ j : Fin (l + 1),
            doubleIntegral u p ω₁ i.succ j ts te • lieDeriv (f j) (f i.succ) ts (x ts)) +
          termQV2 f u p ω₁ t₀ x₀ ts te + termR f u p ω₁ t₀ x₀ ts te)) =
      (∫ θ in ts..te, f 0 θ (x θ)) + termQV1 f u p ω₁ t₀ x₀ ts te +
        termQV2 f u p ω₁ t₀ x₀ ts te +
        ((∑ i : Fin l, singleIntegral u p ω₁ i.succ ts te • f i.succ ts (x ts)) +
          ∑ i : Fin l, ∑ j : Fin (l + 1),
            doubleIntegral u p ω₁ i.succ j ts te • lieDeriv (f j) (f i.succ) ts (x ts)) +
        termR f u p ω₁ t₀ x₀ ts te := by abel
  rw [hrearr, hconst_split]
  abel

/-! ### 3. Full-period cancellations and multi-period functional expansion -/

private lemma termQ1T_add_ditherPeriod_eq_zero {n l : ℕ}
    {f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : Fin l → ℝ → ℝ} (p : Fin l → ℝ) (hu : AssumptionUi u) {ω₁ : ℝ} (hω : 0 < ω₁)
    (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (ts : ℝ) :
    termQ1T f u p ω₁ t₀ x₀ ts (ts + ditherPeriod ω₁) = 0 := by
  rw [termQ1T_def]
  simp [hu.singleIntegral_add_ditherPeriod_eq_zero p hω]

private lemma termH_add_ditherPeriod_eq_termI_add_termRL1 {n l : ℕ}
    {f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : Fin l → ℝ → ℝ} (p : Fin l → ℝ) (hu : AssumptionUi u) (hf : AssumptionFi f)
    {ω₁ : ℝ} (hω : 0 < ω₁) (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (ts : ℝ) :
    termH f u p ω₁ t₀ x₀ ts (ts + ditherPeriod ω₁) =
      termI f u p ω₁ t₀ x₀ ts (ts + ditherPeriod ω₁) +
        termRL1 f u p ω₁ t₀ x₀ ts (ts + ditherPeriod ω₁) := by
  obtain ⟨L, hfL⟩ := hf
  let x := esTrajectory f u p ω₁ t₀ x₀
  let te := ts + ditherPeriod ω₁
  have hx_cont : Continuous x := continuous_esTrajectory p hu ⟨L, hfL⟩ hω t₀ x₀
  have hbr_cont : ∀ ij : Fin l × Fin l,
      Continuous (fun θ ↦ lieBracketField (f ij.1.succ) (f ij.2.succ) θ (x θ)) := fun ij ↦ by
    simp_rw [lieBracketField_def]
    exact (continuous_comp_of_cont_time_lip hfL.L_pos.le (hfL.cont_lie1 ij.2.succ ij.1.succ)
      (hfL.lip_lie1 ij.2.succ ij.1.succ) hx_cont).sub
      (continuous_comp_of_cont_time_lip hfL.L_pos.le (hfL.cont_lie1 ij.1.succ ij.2.succ)
        (hfL.lip_lie1 ij.1.succ ij.2.succ) hx_cont)
  have hH : termH f u p ω₁ t₀ x₀ ts te = ∑ ij ∈ upperPairs l,
      (ditherPeriod ω₁ * gammaCoeff u p ij.1 ij.2 ω₁) •
        lieBracketField (f ij.1.succ) (f ij.2.succ) ts (x ts) := by
    rw [termH_def]
    dsimp only [x]
    simp_rw [te, hu.singleIntegral_add_ditherPeriod_eq_zero p hω, zero_smul,
      Finset.sum_const_zero, zero_add, hu.doubleIntegral_add_ditherPeriod_eq_gammaCoeff p hω]
  have hI : termI f u p ω₁ t₀ x₀ ts te = ∑ ij ∈ upperPairs l,
      gammaCoeff u p ij.1 ij.2 ω₁ •
        ∫ θ in ts..te, lieBracketField (f ij.1.succ) (f ij.2.succ) θ (x θ) := by
    rw [termI_def, intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun ij _ ↦ intervalIntegral.integral_smul _ _
    · intro ij _
      exact ((hbr_cont ij).const_smul (gammaCoeff u p ij.1 ij.2 ω₁)).intervalIntegrable ts te
  rw [hH, hI, termRL1_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  rw [← smul_add, ← intervalIntegral.integral_add]
  · have hcancel : (fun θ ↦ lieBracketField (f ij.1.succ) (f ij.2.succ) θ (x θ) +
        (lieBracketField (f ij.1.succ) (f ij.2.succ) ts (x ts) -
          lieBracketField (f ij.1.succ) (f ij.2.succ) θ (x θ))) =
        fun _ ↦ lieBracketField (f ij.1.succ) (f ij.2.succ) ts (x ts) := by
      funext θ; abel
    dsimp only [x] at hcancel ⊢
    rw [hcancel, intervalIntegral.integral_const]
    have hsub : te - ts = ditherPeriod ω₁ := by dsimp [te]; ring
    rw [hsub, smul_smul, mul_comm]
  · exact (hbr_cont ij).intervalIntegrable ts te
  · exact intervalIntegrable_const.sub ((hbr_cont ij).intervalIntegrable ts te)

private lemma sum_range_intervalIntegral_gridTime {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Φ : ℝ → E} (hΦ : ∀ a b, IntervalIntegrable Φ volume a b)
    (t₀ ω₁ : ℝ) (r : ℕ) :
    (∑ q ∈ Finset.range r, ∫ θ in gridTime t₀ ω₁ q..gridTime t₀ ω₁ (q + 1), Φ θ) =
      ∫ θ in t₀..gridTime t₀ ω₁ r, Φ θ := by
  induction r with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, ih,
        intervalIntegral.integral_add_adjacent_intervals (hΦ t₀ (gridTime t₀ ω₁ k))
          (hΦ (gridTime t₀ ω₁ k) (gridTime t₀ ω₁ (k + 1)))]

/-- Multi-period functional expansion of $x_{\omega_1}(t_1; t_0, x_0)$ on $[t_0, t_1]$. -/
theorem functional_expansion {n l : ℕ}
    {f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : Fin l → ℝ → ℝ} {p : Fin l → ℝ}
    {t₀ t₁ ω₁ Lambda1 : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hu : AssumptionUi u) (hf : AssumptionFi f)
    (hfe : AssumptionFunctionalExpansion f u p t₀ t₁ ω₁ Lambda1 x₀) :
    esTrajectory f u p ω₁ t₀ x₀ t₁ =
      x₀ +
      (∫ θ in t₀..t₁,
        (f 0 θ (esTrajectory f u p ω₁ t₀ x₀ θ) +
          ∑ ij ∈ upperPairs l,
            gammaCoeff u p ij.1 ij.2 ω₁ •
              lieBracketField (f ij.1.succ) (f ij.2.succ) θ
                (esTrajectory f u p ω₁ t₀ x₀ θ))) +
      (∑ q ∈ Finset.range (periodCount t₀ t₁ ω₁),
        termR f u p ω₁ t₀ x₀ (gridTime t₀ ω₁ q) (gridTime t₀ ω₁ (q + 1))) +
      termR f u p ω₁ t₀ x₀ (gridTime t₀ ω₁ (periodCount t₀ t₁ ω₁)) t₁ +
      termRT1 f u p ω₁ t₀ x₀ t₁ := by
  have hω : 0 < ω₁ := hfe.ω₁_pos
  obtain ⟨L, hfL⟩ := hf
  have hf_ex : AssumptionFi f := ⟨L, hfL⟩
  let x := esTrajectory f u p ω₁ t₀ x₀
  let r := periodCount t₀ t₁ ω₁
  let tq : ℕ → ℝ := gridTime t₀ ω₁
  have hx_cont : Continuous x := continuous_esTrajectory p hu hf_ex hω t₀ x₀
  let Φ₁ : ℝ → EuclideanSpace ℝ (Fin n) := fun θ ↦ f 0 θ (x θ)
  let Φ₂ : ℝ → EuclideanSpace ℝ (Fin n) := fun θ ↦ ∑ ij ∈ upperPairs l,
    gammaCoeff u p ij.1 ij.2 ω₁ • lieBracketField (f ij.1.succ) (f ij.2.succ) θ (x θ)
  have hΦ₁_int : ∀ a b, IntervalIntegrable Φ₁ volume a b := fun a b ↦
    (continuous_comp_of_cont_time_lip hfL.L_pos.le (hfL.cont_f 0) (hfL.lip_f 0)
      hx_cont).intervalIntegrable a b
  have hΦ₂_int : ∀ a b, IntervalIntegrable Φ₂ volume a b := fun a b ↦ by
    refine intervalIntegrable_finsetSum (upperPairs l) fun ij _ ↦ ?_
    have hc : Continuous (fun θ ↦ lieBracketField (f ij.1.succ) (f ij.2.succ) θ (x θ)) := by
      simp_rw [lieBracketField_def]
      exact (continuous_comp_of_cont_time_lip hfL.L_pos.le (hfL.cont_lie1 ij.2.succ ij.1.succ)
        (hfL.lip_lie1 ij.2.succ ij.1.succ) hx_cont).sub
        (continuous_comp_of_cont_time_lip hfL.L_pos.le (hfL.cont_lie1 ij.1.succ ij.2.succ)
          (hfL.lip_lie1 ij.1.succ ij.2.succ) hx_cont)
    exact (hc.const_smul (gammaCoeff u p ij.1 ij.2 ω₁)).intervalIntegrable a b
  have htel : x t₁ = x₀ + (∑ q ∈ Finset.range r, (x (tq (q + 1)) - x (tq q))) +
      (x t₁ - x (tq r)) := by
    rw [Finset.sum_range_sub (fun q ↦ x (tq q)) r]
    have hx0 : x (tq 0) = x₀ := by
      dsimp [tq]; rw [gridTime_zero]; exact esTrajectory_init p hu hf_ex hω t₀ x₀
    rw [hx0]; abel
  have hstep_q : ∀ q : ℕ, x (tq (q + 1)) - x (tq q) =
      (∫ θ in tq q..tq (q + 1), Φ₁ θ) +
      termI f u p ω₁ t₀ x₀ (tq q) (tq (q + 1)) +
      termR f u p ω₁ t₀ x₀ (tq q) (tq (q + 1)) +
      (termQV1 f u p ω₁ t₀ x₀ (tq q) (tq (q + 1)) +
        termQV2 f u p ω₁ t₀ x₀ (tq q) (tq (q + 1)) +
        termQ1 f u p ω₁ t₀ x₀ (tq q) (tq (q + 1)) +
        termRL1 f u p ω₁ t₀ x₀ (tq q) (tq (q + 1))) := by
    intro q
    have hexp := esTrajectory_sub_eq_step_expansion (p := p) hu hf_ex hω t₀ x₀ (tq q) (tq (q + 1))
    have hsucc : tq (q + 1) = tq q + ditherPeriod ω₁ := gridTime_succ t₀ ω₁ q
    have hQ1T : termQ1T f u p ω₁ t₀ x₀ (tq q) (tq (q + 1)) = 0 := by
      rw [hsucc]; exact termQ1T_add_ditherPeriod_eq_zero p hu hω t₀ x₀ (tq q)
    have hH : termH f u p ω₁ t₀ x₀ (tq q) (tq (q + 1)) =
        termI f u p ω₁ t₀ x₀ (tq q) (tq (q + 1)) +
          termRL1 f u p ω₁ t₀ x₀ (tq q) (tq (q + 1)) := by
      rw [hsucc]; exact termH_add_ditherPeriod_eq_termI_add_termRL1 p hu hf_ex hω t₀ x₀ (tq q)
    dsimp only [x, Φ₁]
    rw [hexp, hQ1T, hH]
    abel
  have hsum_Φ₁ : (∑ q ∈ Finset.range r, ∫ θ in tq q..tq (q + 1), Φ₁ θ) +
      (∫ θ in tq r..t₁, Φ₁ θ) = ∫ θ in t₀..t₁, Φ₁ θ := by
    rw [sum_range_intervalIntegral_gridTime hΦ₁_int t₀ ω₁ r,
      intervalIntegral.integral_add_adjacent_intervals (hΦ₁_int t₀ (tq r)) (hΦ₁_int (tq r) t₁)]
  have hsum_I : (∑ q ∈ Finset.range r, termI f u p ω₁ t₀ x₀ (tq q) (tq (q + 1))) =
      (∫ θ in t₀..t₁, Φ₂ θ) - termI f u p ω₁ t₀ x₀ (tq r) t₁ := by
    have h1 : (∑ q ∈ Finset.range r, termI f u p ω₁ t₀ x₀ (tq q) (tq (q + 1))) =
        ∫ θ in t₀..tq r, Φ₂ θ := by
      simp_rw [termI_def]
      exact sum_range_intervalIntegral_gridTime hΦ₂_int t₀ ω₁ r
    have h2 : (∫ θ in t₀..tq r, Φ₂ θ) + termI f u p ω₁ t₀ x₀ (tq r) t₁ =
        ∫ θ in t₀..t₁, Φ₂ θ := by
      rw [termI_def]
      exact intervalIntegral.integral_add_adjacent_intervals
        (hΦ₂_int t₀ (tq r)) (hΦ₂_int (tq r) t₁)
    rw [h1, eq_sub_of_add_eq h2]
  have htail := esTrajectory_sub_eq_step_expansion (p := p) hu hf_ex hω t₀ x₀ (tq r) t₁
  have hint_comb : (∫ θ in t₀..t₁, (Φ₁ θ + Φ₂ θ)) =
      (∫ θ in t₀..t₁, Φ₁ θ) + ∫ θ in t₀..t₁, Φ₂ θ :=
    intervalIntegral.integral_add (hΦ₁_int t₀ t₁) (hΦ₂_int t₀ t₁)
  change x t₁ = _
  rw [htel]
  simp_rw [hstep_q]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, termRT1_def]
  dsimp only [x, r, tq, Φ₁, Φ₂] at htail hint_comb hsum_Φ₁ hsum_I ⊢
  rw [htail, hint_comb, ← hsum_Φ₁, hsum_I]
  abel

end

end Papers.arxiv_2409_03871
