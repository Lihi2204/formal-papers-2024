module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Gerstenberg, Ralph Neininger, Denis
   Spiegel, "On Policy Evaluation Algorithms in Distributional Reinforcement Learning",
   arXiv:2407.14175 (v1), https://arxiv.org/abs/2407.14175. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_14175.MetricsContraction

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Stieltjes
import TauCeti.MeasureTheory.Integral.LayerCake

/-!
# Birnbaum–Orlicz Metric Domains and Counterexamples for Metric Regularity and Convexity

This module formalizes the moment-inclusion characterization of the Birnbaum–Orlicz spaces
$\mathscr{P}_{\ell_\beta}(\mathbb{R})$ for $\beta \in [1, \infty)$ together with explicit
continuous-CDF probability measures witnessing strictness of both inclusions for every
$\beta \in (1, \infty)$, and establishes counterexamples clarifying two metric hypotheses in the
contraction analysis:

1. For every $\beta \in (0, 1)$, the quantile-integral functional `wQuant β` fails convolution
   regularity (`IsRegularMetric`) and fails to make the Distributional Bellman Operator a
   $\gamma^\beta$-contraction on a finite-state MDP (whereas the Kantorovich optimal-transport
   metric `wOT β` satisfies both).
2. For every finite $p \in (0, \infty)$, the $\infty$-Wasserstein metric `wInfty` fails
   $p$-convexity (`IsPConvex p`), and hence fails `IsConvexMetric` (whereas `wInfty` satisfies
   $\infty$-convexity `IsInfConvex`, under which contraction holds).

## Main declarations

- `Papers.«arxiv-2407.14175».inMetricSpace_lBeta_one_iff`,
  `Papers.«arxiv-2407.14175».lBeta_diracProb_zero_rpow`,
  `Papers.«arxiv-2407.14175».inMetricSpace_lBeta_of_hasFiniteMoment`,
  `Papers.«arxiv-2407.14175».hasFiniteMoment_of_inMetricSpace_lBeta`: moment bounds and radial
  tail characterization of $\mathscr{P}_{\ell_\beta}(\mathbb{R})$ for $\beta \in [1, \infty)$.
- `Papers.«arxiv-2407.14175».exists_inMetricSpace_lBeta_not_hasFiniteMoment`,
  `Papers.«arxiv-2407.14175».exists_forall_hasFiniteMoment_not_inMetricSpace_lBeta`: strictness of
  both inclusions $\mathscr{P}_{1/\beta}(\mathbb{R}) \subsetneq \mathscr{P}_{\ell_\beta}(\mathbb{R})
  \subsetneq \bigcap_{0 < \varepsilon < 1/\beta} \mathscr{P}_{1/\beta - \varepsilon}(\mathbb{R})$
  for every $\beta \in (1, \infty)$.
- `Papers.«arxiv-2407.14175».not_isRegularMetric_wQuant`,
  `Papers.«arxiv-2407.14175».exists_mdp_not_contraction_wQuant`: counterexamples showing that
  `wQuant β` ($\beta \in (0, 1)$) is neither convolution-regular nor $\gamma^\beta$-contractive for
  the Distributional Bellman Operator.
- `Papers.«arxiv-2407.14175».not_isPConvex_wInfty`,
  `Papers.«arxiv-2407.14175».not_isConvexMetric_wInfty`: counterexample showing that `wInfty` fails
  $p$-convexity for all finite $p > 0$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2407.14175v1`):
- Section 3 (`\label{sec:metrics}`, `\label{eq:lb-domain}`) and Appendix A.1
  (`\label{app:spaces}`, `\label{prop:lb-space}`): `inMetricSpace_lBeta_one_iff`,
  `lBeta_diracProb_zero_rpow`, `inMetricSpace_lBeta_of_hasFiniteMoment`,
  `hasFiniteMoment_of_inMetricSpace_lBeta`, `exists_inMetricSpace_lBeta_not_hasFiniteMoment`,
  `exists_forall_hasFiniteMoment_not_inMetricSpace_lBeta`.
- Section 3.1 (`\label{thm:hom}`, lines 361–363) and Appendix A.2 (`\label{def:properties}`):
  `not_isRegularMetric_wQuant`, `exists_mdp_not_contraction_wQuant`, `not_isPConvex_wInfty`,
  `not_isConvexMetric_wInfty`.

## Formalization notes

1. Section 3 (p. 6) defines $w_\beta(\mu, \nu) = \int_0^1 |F_\mu^{-1}(u) - F_\nu^{-1}(u)|^\beta\,du$
   for $\beta \in (0, 1)$ (`wQuant β`), and Section 3.1 (lines 361–363) lists $w_\beta$ for
   $\beta \in (0, \infty]$ among the regular, convex metrics covered by `\label{thm:hom}`. For
   $\beta \in (0, 1)$, this quantile-integral functional fails convolution regularity
   (`not_isRegularMetric_wQuant`) and fails $\gamma^\beta$-contractivity of $\mathcal{T}$
   (`exists_mdp_not_contraction_wQuant`); the Kantorovich optimal-transport formulation `wOT β`
   satisfies all hypotheses and contraction bounds (`MetricsContraction.lean`).
2. Appendix A.2 (`\label{def:properties}`, p. 25) defines `convex` via existence of a finite
   $p \in [1, \infty)$ such that $d$ is $p$-convex, while Section 3.1 (line 363) applies
   `\label{thm:hom}` to $w_\infty$. For every finite $p > 0$, $w_\infty$ fails $p$-convexity
   (`not_isPConvex_wInfty`, `not_isConvexMetric_wInfty`), whereas $w_\infty$ satisfies the natural
   $p = \infty$ quasi-convexity condition `IsInfConvex` under which `\label{thm:hom}` holds.
3. In the proof of `\label{prop:lb-space}` (Appendix A.1, line 899), the left-tail term in
   $\ell_\beta(\mu, \delta_0)^\beta$ is written $\mathbb{P}[X < x]^\beta$ rather than
   $F_\mu(-x)^\beta = \mathbb{P}[X \le -x]^\beta$ (`lBeta_diracProb_zero_rpow`), and the Hölder
   estimate on line 911 integrates $x^{(1/\beta - \varepsilon - 1)\beta/(\beta - 1)}$ over
   $(0, \infty)$ rather than splitting $(0, 1] \cup (1, \infty)$
   (`hasFiniteMoment_of_inMetricSpace_lBeta`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2407_14175

/-! ### 1. Characterization of Birnbaum–Orlicz Spaces for $\beta \in [1, \infty)$ -/

/-- For $\beta = 1$, membership in $\mathscr{P}_{\ell_1}(\mathbb{R})$ is equivalent to finite first
moment $\mathscr{P}_1(\mathbb{R})$. -/
theorem inMetricSpace_lBeta_one_iff (μ : ProbabilityMeasure ℝ) :
    inMetricSpace (lBeta 1) μ ↔ TauCeti.HasFiniteMoment 1 (μ : Measure ℝ) := by
  rw [inMetricSpace_iff, lBeta_one_eq_wOT_one, ← inMetricSpace_iff,
    inMetricSpace_wOT_iff zero_lt_one, ENNReal.ofReal_one]

/-- Exact positive-half-line integral representation of $\ell_\beta(\mu, \delta_0)^\beta$ for
$\beta \in [1, \infty)$ in terms of the left tail $F_\mu(-x)$ and right tail $1 - F_\mu(x)$. -/
theorem lBeta_diracProb_zero_rpow {β : ℝ} (hβ1 : 1 ≤ β) (μ : ProbabilityMeasure ℝ) :
    lBeta β μ (diracProb 0) ^ β =
      ∫⁻ x in Set.Ioi (0 : ℝ),
        ‖cdf (μ : Measure ℝ) (-x)‖ₑ ^ β + ‖1 - cdf (μ : Measure ℝ) x‖ₑ ^ β := by
  have hβ0 : 0 < β := zero_lt_one.trans_le hβ1
  rw [lBeta_of_one_le hβ1, ← ENNReal.rpow_mul, one_div_mul_cancel hβ0.ne', ENNReal.rpow_one,
    coe_diracProb]
  let f : ℝ → ℝ≥0∞ := fun x ↦ ‖cdf (μ : Measure ℝ) x - cdf (Measure.dirac 0) x‖ₑ ^ β
  have hsplit : (∫⁻ x : ℝ, f x) = (∫⁻ x in Iio (0 : ℝ), f x) + ∫⁻ x in Ioi (0 : ℝ), f x := by
    rw [← lintegral_add_compl f measurableSet_Iic, compl_Iic, restrict_Iio_eq_restrict_Iic]
  have hleft : (∫⁻ x in Iio (0 : ℝ), f x) =
      ∫⁻ x in Ioi (0 : ℝ), ‖cdf (μ : Measure ℝ) (-x)‖ₑ ^ β := by
    have hcongr : (∫⁻ x in Iio (0 : ℝ), f x) =
        ∫⁻ x in Iio (0 : ℝ), ‖cdf (μ : Measure ℝ) x‖ₑ ^ β := by
      refine setLIntegral_congr_fun measurableSet_Iio fun x hx ↦ ?_
      have hc0 : cdf (Measure.dirac (0 : ℝ)) x = 0 := by
        rw [cdf_eq_real, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic]
        simp [not_le.mpr (mem_Iio.mp hx)]
      simp [f, hc0]
    rw [hcongr, ← lintegral_indicator measurableSet_Iio,
      ← lintegral_neg_eq_self (f := (Iio (0 : ℝ)).indicator
        (fun x ↦ ‖cdf (μ : Measure ℝ) x‖ₑ ^ β)),
      ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : 0 < x
    · have hnx : -x < 0 := neg_lt_zero.mpr hx
      simp [mem_Iio.mpr hnx, mem_Ioi.mpr hx]
    · have hnx : ¬ (-x < 0) := by linarith
      simp [mem_Iio, mem_Ioi, hx, hnx]
  have hright : (∫⁻ x in Ioi (0 : ℝ), f x) =
      ∫⁻ x in Ioi (0 : ℝ), ‖1 - cdf (μ : Measure ℝ) x‖ₑ ^ β := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hc1 : cdf (Measure.dirac (0 : ℝ)) x = 1 := by
      rw [cdf_eq_real, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic]
      simp [(mem_Ioi.mp hx).le]
    simp only [f, hc1, eNorm_sub_rev]
  have hmeas : Measurable (fun x : ℝ ↦ ‖cdf (μ : Measure ℝ) (-x)‖ₑ ^ β) :=
    (((monotone_cdf _).measurable.comp measurable_neg).eNorm).pow_const β
  rw [hsplit, hleft, hright, ← lintegral_add_left hmeas]

private lemma hasFiniteMoment_iff_integrable_abs_rpow {α : ℝ} (hα : 0 < α) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] :
    TauCeti.HasFiniteMoment (ENNReal.ofReal α) ν ↔ Integrable (fun y : ℝ ↦ |y| ^ α) ν := by
  have hp0 : ENNReal.ofReal α ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hα
  have hptop : ENNReal.ofReal α ≠ ∞ := ENNReal.ofReal_ne_top
  rw [TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top hp0 hptop (0 : ℝ),
    ENNReal.toReal_ofReal hα.le]
  have hmeas : AEStronglyMeasurable (fun y : ℝ ↦ |y| ^ α) ν := by fun_prop
  have heq : (∫⁻ y : ℝ, edist (0 : ℝ) y ^ α ∂ν) = ∫⁻ y : ℝ, ‖|y| ^ α‖ₑ ∂ν := by
    refine lintegral_congr fun y ↦ ?_
    rw [edist_dist, Real.dist_eq, zero_sub, abs_neg,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg y) hα.le, Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg y) _)]
  rw [heq]
  exact ⟨fun h ↦ ⟨hmeas, h.lt_top⟩, fun h ↦ h.2.ne⟩

private lemma inMetricSpace_lBeta_iff_lintegral_tail_ne_top {β : ℝ} (hβ1 : 1 ≤ β)
    (μ : ProbabilityMeasure ℝ) :
    inMetricSpace (lBeta β) μ ↔
      (∫⁻ x in Ioi (0 : ℝ), (μ : Measure ℝ) {y : ℝ | x < |y|} ^ β) ≠ ∞ := by
  have hβ0 : 0 < β := zero_lt_one.trans_le hβ1
  let ν : Measure ℝ := (μ : Measure ℝ)
  have hrpow_top : lBeta β μ (diracProb 0) ≠ ∞ ↔ lBeta β μ (diracProb 0) ^ β ≠ ∞ := by
    simp [ENNReal.rpow_eq_top_iff, hβ0, hβ0.le]
  rw [inMetricSpace_iff, hrpow_top, lBeta_diracProb_zero_rpow hβ1 μ]
  have hterm : ∀ x ∈ Ioi (0 : ℝ),
      ‖cdf ν (-x)‖ₑ ^ β + ‖1 - cdf ν x‖ₑ ^ β = ν (Iic (-x)) ^ β + ν (Ioi x) ^ β := by
    intro x _
    have h1 : ‖cdf ν (-x)‖ₑ = ν (Iic (-x)) := by
      rw [Real.eNorm_eq_ofReal (cdf_nonneg ν (-x)), ofReal_cdf]
    have h2 : ‖1 - cdf ν x‖ₑ = ν (Ioi x) := by
      have hnn : 0 ≤ 1 - cdf ν x := sub_nonneg.mpr (cdf_le_one ν x)
      rw [Real.eNorm_eq_ofReal hnn, ← ν.measureReal_Ioi_eq_one_sub_cdf x,
        measureReal_def, ENNReal.ofReal_toReal (measure_ne_top ν _)]
    rw [h1, h2]
  rw [setLIntegral_congr_fun measurableSet_Ioi hterm]
  have hsub_lt : ∀ x : ℝ, 0 < x → ν {y : ℝ | x < |y|} ≤ ν (Iic (-x)) + ν (Ioi x) := by
    intro x _
    refine (measure_mono ?_).trans (measure_union_le (Iic (-x)) (Ioi x))
    intro y hy
    simp only [Set.mem_ofPred_eq] at hy
    rcases lt_or_ge y 0 with hneg | hnn
    · left
      rw [abs_of_neg hneg] at hy
      exact mem_Iic.mpr (by linarith)
    · right
      rw [abs_of_nonneg hnn] at hy
      exact mem_Ioi.mpr hy
  have hsub_le : ∀ x : ℝ, 0 < x → ν (Iic (-x)) + ν (Ioi x) ≤ ν {y : ℝ | x ≤ |y|} := by
    intro x hx
    have hdisj : Disjoint (Iic (-x)) (Ioi x) :=
      disjoint_left.mpr fun y hy1 hy2 ↦ by linarith [mem_Iic.mp hy1, mem_Ioi.mp hy2]
    rw [← measure_union hdisj measurableSet_Ioi]
    refine measure_mono fun y hy ↦ ?_
    rcases hy with hy1 | hy2
    · have hyn : y < 0 := by linarith [mem_Iic.mp hy1]
      simp only [Set.mem_ofPred_eq, abs_of_neg hyn]
      linarith [mem_Iic.mp hy1]
    · have hyp : 0 < y := hx.trans (mem_Ioi.mp hy2)
      simp only [Set.mem_ofPred_eq, abs_of_pos hyp]
      exact (mem_Ioi.mp hy2).le
  have hae_eq : (fun x : ℝ ↦ ν {y : ℝ | x ≤ |y|} ^ β) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun x : ℝ ↦ ν {y : ℝ | x < |y|} ^ β := by
    filter_upwards [meas_le_ae_eq_meas_lt ν (volume.restrict (Ioi (0 : ℝ))) (fun y : ℝ ↦ |y|)]
      with x hx
    rw [hx]
  constructor
  · intro hfin
    have hbound : (∫⁻ x in Ioi (0 : ℝ), ν {y : ℝ | x < |y|} ^ β) ≤
        (2 : ℝ≥0∞) ^ β * ∫⁻ x in Ioi (0 : ℝ), (ν (Iic (-x)) ^ β + ν (Ioi x) ^ β) := by
      rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hβ0.le ENNReal.ofNat_ne_top)]
      refine setLIntegral_mono' measurableSet_Ioi fun x hx ↦ ?_
      have h1 := ENNReal.rpow_le_rpow (hsub_lt x hx) hβ0.le
      refine h1.trans ?_
      rcases le_total (ν (Iic (-x))) (ν (Ioi x)) with hab | hba
      · calc (ν (Iic (-x)) + ν (Ioi x)) ^ β
            ≤ (2 * ν (Ioi x)) ^ β := by
              gcongr
              simpa [two_mul] using add_le_add_left hab (ν (Ioi x))
          _ = (2 : ℝ≥0∞) ^ β * ν (Ioi x) ^ β := ENNReal.mul_rpow_of_nonneg _ _ hβ0.le
          _ ≤ (2 : ℝ≥0∞) ^ β * (ν (Iic (-x)) ^ β + ν (Ioi x) ^ β) :=
              mul_le_mul_right le_add_self _
      · calc (ν (Iic (-x)) + ν (Ioi x)) ^ β
            ≤ (2 * ν (Iic (-x))) ^ β := by
              gcongr
              simpa [two_mul] using add_le_add_right hba (ν (Iic (-x)))
          _ = (2 : ℝ≥0∞) ^ β * ν (Iic (-x)) ^ β := ENNReal.mul_rpow_of_nonneg _ _ hβ0.le
          _ ≤ (2 : ℝ≥0∞) ^ β * (ν (Iic (-x)) ^ β + ν (Ioi x) ^ β) :=
              mul_le_mul_right le_self_add _
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg hβ0.le ENNReal.ofNat_ne_top) hfin) hbound
  · intro hfin
    have hbound : (∫⁻ x in Ioi (0 : ℝ), (ν (Iic (-x)) ^ β + ν (Ioi x) ^ β)) ≤
        2 * ∫⁻ x in Ioi (0 : ℝ), ν {y : ℝ | x < |y|} ^ β := by
      rw [← lintegral_congr_ae hae_eq, ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
      refine setLIntegral_mono' measurableSet_Ioi fun x hx ↦ ?_
      have ha : ν (Iic (-x)) ^ β ≤ (ν (Iic (-x)) + ν (Ioi x)) ^ β :=
        ENNReal.rpow_le_rpow le_self_add hβ0.le
      have hb : ν (Ioi x) ^ β ≤ (ν (Iic (-x)) + ν (Ioi x)) ^ β :=
        ENNReal.rpow_le_rpow le_add_self hβ0.le
      calc ν (Iic (-x)) ^ β + ν (Ioi x) ^ β
          ≤ 2 * (ν (Iic (-x)) + ν (Ioi x)) ^ β := by
            rw [two_mul]
            exact add_le_add ha hb
        _ ≤ 2 * ν {y : ℝ | x ≤ |y|} ^ β :=
            mul_le_mul_right (ENNReal.rpow_le_rpow (hsub_le x hx) hβ0.le) _
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hfin) hbound

/-- First inclusion
$\mathscr{P}_{1/\beta}(\mathbb{R}) \subseteq \mathscr{P}_{\ell_\beta}(\mathbb{R})$ for
$\beta \in [1, \infty)$: every probability measure with finite $(1/\beta)$-th moment has finite
$\ell_\beta$-distance to $\delta_0$. -/
theorem inMetricSpace_lBeta_of_hasFiniteMoment {β : ℝ} (hβ1 : 1 ≤ β) {μ : ProbabilityMeasure ℝ}
    (hfin : TauCeti.HasFiniteMoment (ENNReal.ofReal (1 / β)) (μ : Measure ℝ)) :
    inMetricSpace (lBeta β) μ := by
  have hβ0 : 0 < β := zero_lt_one.trans_le hβ1
  have hα0 : 0 < 1 / β := one_div_pos.mpr hβ0
  let ν : Measure ℝ := (μ : Measure ℝ)
  have hint : Integrable (fun y : ℝ ↦ |y| ^ (1 / β)) ν :=
    (hasFiniteMoment_iff_integrable_abs_rpow hα0 ν).mp hfin
  have hM_ne : (∫⁻ y : ℝ, ENNReal.ofReal (|y| ^ (1 / β)) ∂ν) ≠ ∞ :=
    (lintegral_ofReal_ne_top_iff_integrable hint.aestronglyMeasurable
      (.of_forall fun y ↦ Real.rpow_nonneg (abs_nonneg y) _)).mpr hint
  have htail_int : IntegrableOn (fun x : ℝ ↦ ν.real {y : ℝ | x < |y|} * x ^ (1 / β - 1))
      (Ioi 0) :=
    (TauCeti.integrable_rpow_iff_integrableOn_weighted_tail (μ := ν)
      continuous_abs.measurable.aemeasurable (.of_forall abs_nonneg) hα0).mp hint
  have hI_ne : (∫⁻ x in Ioi (0 : ℝ),
      ENNReal.ofReal (ν.real {y : ℝ | x < |y|} * x ^ (1 / β - 1))) ≠ ∞ :=
    (lintegral_ofReal_ne_top_iff_integrable htail_int.aestronglyMeasurable
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        exact mul_nonneg measureReal_nonneg (Real.rpow_nonneg (mem_Ioi.mp hx).le _))).mpr
      htail_int
  rw [inMetricSpace_lBeta_iff_lintegral_tail_ne_top hβ1 μ]
  set M : ℝ≥0∞ := ∫⁻ y : ℝ, ENNReal.ofReal (|y| ^ (1 / β)) ∂ν
  have hMpow_ne : M ^ (β - 1) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hβ1) hM_ne
  have hle : (∫⁻ x in Ioi (0 : ℝ), ν {y : ℝ | x < |y|} ^ β) ≤
      M ^ (β - 1) * ∫⁻ x in Ioi (0 : ℝ),
        ENNReal.ofReal (ν.real {y : ℝ | x < |y|} * x ^ (1 / β - 1)) := by
    rw [← lintegral_const_mul' _ _ hMpow_ne]
    refine setLIntegral_mono' measurableSet_Ioi fun x hx ↦ ?_
    have hx0 : 0 < x := mem_Ioi.mp hx
    have hmarkov : ν {y : ℝ | x < |y|} ≤ M * ENNReal.ofReal (x ^ (-(1 / β))) := by
      have hsub : {y : ℝ | x < |y|} ⊆
          {y : ℝ | ENNReal.ofReal (x ^ (1 / β)) ≤ ENNReal.ofReal (|y| ^ (1 / β))} := by
        intro y hy
        simp only [Set.mem_ofPred_eq] at hy ⊢
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hx0.le hy.le hα0.le)
      have hxpow_pos : 0 < x ^ (1 / β) := Real.rpow_pos_of_pos hx0 _
      have hmeas_g : AEMeasurable (fun y : ℝ ↦ ENNReal.ofReal (|y| ^ (1 / β))) ν := by fun_prop
      refine (measure_mono hsub).trans ((meas_ge_le_lintegral_div hmeas_g
        (ENNReal.ofReal_ne_zero_iff.mpr hxpow_pos) ENNReal.ofReal_ne_top).trans_eq ?_)
      rw [div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos hxpow_pos, ← Real.rpow_neg hx0.le]
    rcases eq_or_ne (ν {y : ℝ | x < |y|}) 0 with hz | hnz
    · simp [hz, ENNReal.zero_rpow_of_pos hβ0]
    · have hz_top : ν {y : ℝ | x < |y|} ≠ ∞ := measure_ne_top ν _
      have hsplit : ν {y : ℝ | x < |y|} ^ β =
          ν {y : ℝ | x < |y|} ^ (β - 1) * ν {y : ℝ | x < |y|} := by
        conv_lhs => rw [show β = (β - 1) + 1 by ring]
        rw [ENNReal.rpow_add (β - 1) 1 hnz hz_top, ENNReal.rpow_one]
      have hpow_le : ν {y : ℝ | x < |y|} ^ (β - 1) ≤
          M ^ (β - 1) * ENNReal.ofReal (x ^ (1 / β - 1)) := by
        calc ν {y : ℝ | x < |y|} ^ (β - 1)
            ≤ (M * ENNReal.ofReal (x ^ (-(1 / β)))) ^ (β - 1) :=
              ENNReal.rpow_le_rpow hmarkov (sub_nonneg.mpr hβ1)
          _ = M ^ (β - 1) * ENNReal.ofReal (x ^ (-(1 / β))) ^ (β - 1) :=
              ENNReal.mul_rpow_of_nonneg _ _ (sub_nonneg.mpr hβ1)
          _ = M ^ (β - 1) * ENNReal.ofReal (x ^ (1 / β - 1)) := by
              rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hx0 _), ← Real.rpow_mul hx0.le]
              have hexp : -(1 / β) * (β - 1) = 1 / β - 1 := by
                field_simp [hβ0.ne']
                ring
              rw [hexp]
      calc ν {y : ℝ | x < |y|} ^ β
          = ν {y : ℝ | x < |y|} ^ (β - 1) * ν {y : ℝ | x < |y|} := hsplit
        _ ≤ (M ^ (β - 1) * ENNReal.ofReal (x ^ (1 / β - 1))) * ν {y : ℝ | x < |y|} :=
            mul_le_mul_left hpow_le _
        _ = M ^ (β - 1) *
              ENNReal.ofReal (ν.real {y : ℝ | x < |y|} * x ^ (1 / β - 1)) := by
            rw [ENNReal.ofReal_mul measureReal_nonneg, measureReal_def,
              ENNReal.ofReal_toReal hz_top]
            ac_rfl
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hMpow_ne hI_ne) hle

/-- Second inclusion
$\mathscr{P}_{\ell_\beta}(\mathbb{R}) \subseteq \mathscr{P}_{1/\beta - \varepsilon}(\mathbb{R})$
for $\beta \in [1, \infty)$ and $\varepsilon \in (0, 1/\beta)$: every probability measure with
finite $\ell_\beta$-distance to $\delta_0$ has finite $(1/\beta - \varepsilon)$-th moment. -/
theorem hasFiniteMoment_of_inMetricSpace_lBeta {β : ℝ} (hβ1 : 1 ≤ β) {μ : ProbabilityMeasure ℝ}
    (hfin : inMetricSpace (lBeta β) μ) {ε : ℝ} (hε0 : 0 < ε) (hεlt : ε < 1 / β) :
    TauCeti.HasFiniteMoment (ENNReal.ofReal (1 / β - ε)) (μ : Measure ℝ) := by
  have hβ0 : 0 < β := zero_lt_one.trans_le hβ1
  let α : ℝ := 1 / β - ε
  have hα0 : 0 < α := sub_pos.mpr hεlt
  let ν : Measure ℝ := (μ : Measure ℝ)
  rw [hasFiniteMoment_iff_integrable_abs_rpow hα0 ν,
    TauCeti.integrable_rpow_iff_integrableOn_weighted_tail (μ := ν)
      continuous_abs.measurable.aemeasurable (.of_forall abs_nonneg) hα0]
  have hu : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hu]
  refine IntegrableOn.union
    (TauCeti.integrableOn_weighted_tail_Ioc (μ := ν) (fun y : ℝ ↦ |y|) hα0 (b := 1)) ?_
  have htail_fin : (∫⁻ x in Ioi (0 : ℝ), ν {y : ℝ | x < |y|} ^ β) ≠ ∞ :=
    (inMetricSpace_lBeta_iff_lintegral_tail_ne_top hβ1 μ).mp hfin
  have hmeas_w : AEStronglyMeasurable
      (fun x : ℝ ↦ ν.real {y : ℝ | x < |y|} * x ^ (α - 1)) (volume.restrict (Ioi 1)) :=
    (TauCeti.measurable_weighted_tail (μ := ν) (fun y : ℝ ↦ |y|) α).aestronglyMeasurable
  have hnn_w : 0 ≤ᵐ[volume.restrict (Ioi (1 : ℝ))]
      fun x : ℝ ↦ ν.real {y : ℝ | x < |y|} * x ^ (α - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact mul_nonneg measureReal_nonneg (Real.rpow_nonneg (zero_lt_one.trans hx).le _)
  refine (lintegral_ofReal_ne_top_iff_integrable hmeas_w hnn_w).mp ?_
  rcases hβ1.eq_or_lt with rfl | hβgt
  · have hle : (∫⁻ x in Ioi (1 : ℝ), ENNReal.ofReal (ν.real {y : ℝ | x < |y|} * x ^ (α - 1))) ≤
        ∫⁻ x in Ioi (0 : ℝ), ν {y : ℝ | x < |y|} ^ (1 : ℝ) := by
      refine (setLIntegral_mono' measurableSet_Ioi fun x hx ↦ ?_).trans
        (lintegral_mono_set (Ioi_subset_Ioi zero_le_one))
      have hx1 : 1 ≤ x := (mem_Ioi.mp hx).le
      have hexp_le : α - 1 ≤ 0 := by dsimp [α]; linarith
      have hrpow_le : x ^ (α - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 hexp_le
      rw [ENNReal.rpow_one, ENNReal.ofReal_mul measureReal_nonneg, measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top ν _)]
      calc ν {y : ℝ | x < |y|} * ENNReal.ofReal (x ^ (α - 1))
          ≤ ν {y : ℝ | x < |y|} * ENNReal.ofReal 1 :=
            mul_le_mul_right (ENNReal.ofReal_le_ofReal hrpow_le) _
        _ = ν {y : ℝ | x < |y|} := by simp
    exact ne_top_of_le_ne_top htail_fin hle
  · let p : ℝ := β / (β - 1)
    have hp1 : 1 < p := by
      dsimp [p]
      rw [one_lt_div (sub_pos.mpr hβgt)]
      linarith
    have hp0 : 0 < p := zero_lt_one.trans hp1
    have hpq : p.HolderConjugate β := by
      rw [Real.holderConjugate_iff]
      refine ⟨hp1, ?_⟩
      dsimp [p]
      have : β - 1 ≠ 0 := (sub_pos.mpr hβgt).ne'
      field_simp
      ring
    have hm1 : AEMeasurable (fun x : ℝ ↦ ENNReal.ofReal (x ^ (α - 1)))
        (volume.restrict (Ioi 1)) := by fun_prop
    have hm2 : AEMeasurable (fun x : ℝ ↦ ν {y : ℝ | x < |y|})
        (volume.restrict (Ioi 1)) := by
      have hmeas_t := (TauCeti.measurable_weighted_tail (μ := ν) (fun y : ℝ ↦ |y|) 1)
      have heq : (fun x : ℝ ↦ ν {y : ℝ | x < |y|}) =
          fun x : ℝ ↦ ENNReal.ofReal (ν.real {y : ℝ | x < |y|} * x ^ ((1 : ℝ) - 1)) := by
        ext x
        simp [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top ν _)]
      rw [heq]
      exact hmeas_t.ennreal_ofReal.aemeasurable
    have hcongr : (∫⁻ x in Ioi (1 : ℝ), ENNReal.ofReal (ν.real {y : ℝ | x < |y|} * x ^ (α - 1))) =
        ∫⁻ x in Ioi (1 : ℝ), ENNReal.ofReal (x ^ (α - 1)) * ν {y : ℝ | x < |y|} := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      rw [ENNReal.ofReal_mul measureReal_nonneg, measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top ν _), mul_comm]
    rw [hcongr]
    have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioi (1 : ℝ))) hpq hm1 hm2
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ?_ ?_) hhold
    · have hexp_lt : (α - 1) * p < -1 := by
        dsimp [α, p]
        have hsub_pos : 0 < β - 1 := sub_pos.mpr hβgt
        have hcalc : (1 / β - ε - 1) * (β / (β - 1)) = -1 - ε * β / (β - 1) := by
          field_simp [hβ0.ne', hsub_pos.ne']
          ring
        rw [hcalc]
        have : 0 < ε * β / (β - 1) := by positivity
        linarith
      have hint_p : IntegrableOn (fun x : ℝ ↦ x ^ ((α - 1) * p)) (Ioi 1) :=
        integrableOn_Ioi_rpow_of_lt hexp_lt zero_lt_one
      have hli_eq : (∫⁻ x in Ioi (1 : ℝ), ENNReal.ofReal (x ^ (α - 1)) ^ p) =
          ∫⁻ x in Ioi (1 : ℝ), ENNReal.ofReal (x ^ ((α - 1) * p)) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
        have hx0 : 0 < x := zero_lt_one.trans (mem_Ioi.mp hx)
        rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hx0 _), ← Real.rpow_mul hx0.le]
      rw [hli_eq]
      refine ENNReal.rpow_ne_top_of_nonneg (by positivity) ?_
      exact (lintegral_ofReal_ne_top_iff_integrable hint_p.aestronglyMeasurable
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
          exact Real.rpow_nonneg (zero_lt_one.trans hx).le _)).mpr hint_p
    · refine ENNReal.rpow_ne_top_of_nonneg (by positivity) ?_
      exact ne_top_of_le_ne_top htail_fin (lintegral_mono_set (Ioi_subset_Ioi zero_le_one))

/-! ### 2. Strictness of Both Domain Inclusions for $\beta \in (1, \infty)$ -/

private def logTailCdfFun (β c : ℝ) (x : ℝ) : ℝ :=
  if x ≤ Real.exp 1 then 0
  else 1 - (x / Real.exp 1) ^ (-(1 / β)) * (Real.log x) ^ (-c)

private lemma continuous_logTailCdfFun {β c : ℝ} : Continuous (logTailCdfFun β c) := by
  have heq : logTailCdfFun β c = fun x : ℝ ↦
      if x ≤ Real.exp 1 then (0 : ℝ)
      else 1 - (max x (Real.exp 1) / Real.exp 1) ^ (-(1 / β)) *
        (Real.log (max x (Real.exp 1))) ^ (-c) := by
    ext x
    unfold logTailCdfFun
    split_ifs with hx
    · rfl
    · rw [max_eq_left (not_le.mp hx).le]
  rw [heq]
  have hcont_g : Continuous (fun x : ℝ ↦
      1 - (max x (Real.exp 1) / Real.exp 1) ^ (-(1 / β)) *
        (Real.log (max x (Real.exp 1))) ^ (-c)) := by
    have hmax_cont : Continuous (fun x : ℝ ↦ max x (Real.exp 1)) :=
      continuous_id.max continuous_const
    refine continuous_const.sub (Continuous.mul ?_ ?_)
    · refine Continuous.rpow_const (hmax_cont.div_const _) fun x ↦ Or.inl ?_
      have hm : 0 < max x (Real.exp 1) := (Real.exp_pos 1).trans_le (le_max_right _ _)
      exact (div_pos hm (Real.exp_pos 1)).ne'
    · refine Continuous.rpow_const ?_ fun x ↦ Or.inl ?_
      · exact hmax_cont.log fun x ↦ ((Real.exp_pos 1).trans_le (le_max_right _ _)).ne'
      · have hlog1 : 1 ≤ Real.log (max x (Real.exp 1)) := by
          simpa [Real.log_exp] using
            Real.log_le_log (Real.exp_pos 1) (le_max_right x (Real.exp 1))
        linarith
  refine Continuous.if_le continuous_const hcont_g continuous_id continuous_const ?_
  intro x hx
  simp [hx]

private lemma monotone_logTailCdfFun {β c : ℝ} (hβ : 0 < β) (hc : 0 < c) :
    Monotone (logTailCdfFun β c) := by
  intro x y hxy
  unfold logTailCdfFun
  split_ifs with hx hy hy
  · exact le_rfl
  · have hy_gt : Real.exp 1 < y := not_le.mp hy
    have hdiv1 : 1 ≤ y / Real.exp 1 := (one_le_div (Real.exp_pos 1)).mpr hy_gt.le
    have hlog1 : 1 ≤ Real.log y := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hy_gt.le
    have hp1 : (y / Real.exp 1) ^ (-(1 / β)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hdiv1 (neg_nonpos.mpr (one_div_nonneg.mpr hβ.le))
    have hp2 : (Real.log y) ^ (-c) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hlog1 (neg_nonpos.mpr hc.le)
    have hmul : (y / Real.exp 1) ^ (-(1 / β)) * (Real.log y) ^ (-c) ≤ 1 := by
      calc (y / Real.exp 1) ^ (-(1 / β)) * (Real.log y) ^ (-c)
          ≤ 1 * 1 := mul_le_mul hp1 hp2 (Real.rpow_nonneg (by linarith) _) zero_le_one
        _ = 1 := mul_one 1
    linarith
  · exfalso; linarith
  · have hx_gt : Real.exp 1 < x := not_le.mp hx
    have hx_pos : 0 < x := (Real.exp_pos 1).trans hx_gt
    have hdiv_pos : 0 < x / Real.exp 1 := div_pos hx_pos (Real.exp_pos 1)
    have hlog_x : 1 ≤ Real.log x := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hx_gt.le
    have h1 : (y / Real.exp 1) ^ (-(1 / β)) ≤ (x / Real.exp 1) ^ (-(1 / β)) :=
      Real.rpow_le_rpow_of_nonpos hdiv_pos (div_le_div_of_nonneg_right hxy (Real.exp_pos 1).le)
        (neg_nonpos.mpr (one_div_nonneg.mpr hβ.le))
    have h2 : (Real.log y) ^ (-c) ≤ (Real.log x) ^ (-c) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) (Real.log_le_log hx_pos hxy)
        (neg_nonpos.mpr hc.le)
    have hlog_y_nn : 0 ≤ Real.log y :=
      (zero_le_one.trans hlog_x).trans (Real.log_le_log hx_pos hxy)
    have hmul : (y / Real.exp 1) ^ (-(1 / β)) * (Real.log y) ^ (-c) ≤
        (x / Real.exp 1) ^ (-(1 / β)) * (Real.log x) ^ (-c) :=
      mul_le_mul h1 h2 (Real.rpow_nonneg hlog_y_nn _) (Real.rpow_nonneg hdiv_pos.le _)
    linarith

private lemma tendsto_logTailCdfFun_atBot (β c : ℝ) :
    Tendsto (logTailCdfFun β c) atBot (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_le_atBot (Real.exp 1)] with x hx
  simp [logTailCdfFun, hx]

private lemma tendsto_logTailCdfFun_atTop {β c : ℝ} (hβ : 0 < β) (hc : 0 < c) :
    Tendsto (logTailCdfFun β c) atTop (𝓝 1) := by
  have h1 : Tendsto (fun x : ℝ ↦ (x / Real.exp 1) ^ (-(1 / β))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (one_div_pos.mpr hβ)).comp
      (tendsto_id.atTop_div_const (Real.exp_pos 1))
  have h2 : Tendsto (fun x : ℝ ↦ (Real.log x) ^ (-c)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hc).comp Real.tendsto_log_atTop
  have hsub : Tendsto
      (fun x : ℝ ↦ 1 - (x / Real.exp 1) ^ (-(1 / β)) * (Real.log x) ^ (-c)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (h1.mul h2)
  refine hsub.congr' ?_
  filter_upwards [eventually_gt_atTop (Real.exp 1)] with x hx
  simp [logTailCdfFun, not_le.mpr hx]

private def logTailProb (β c : ℝ) (hβ : 0 < β) (hc : 0 < c) : ProbabilityMeasure ℝ :=
  let S : StieltjesFunction ℝ :=
    ⟨logTailCdfFun β c, monotone_logTailCdfFun hβ hc,
      fun _ ↦ continuous_logTailCdfFun.continuousAt.continuousWithinAt⟩
  ⟨S.measure, S.isProbabilityMeasure (tendsto_logTailCdfFun_atBot β c)
    (tendsto_logTailCdfFun_atTop hβ hc)⟩

private lemma cdf_logTailProb {β c : ℝ} (hβ : 0 < β) (hc : 0 < c) (x : ℝ) :
    cdf (logTailProb β c hβ hc : Measure ℝ) x = logTailCdfFun β c x := by
  let S : StieltjesFunction ℝ :=
    ⟨logTailCdfFun β c, monotone_logTailCdfFun hβ hc,
      fun _ ↦ continuous_logTailCdfFun.continuousAt.continuousWithinAt⟩
  have hcdf : cdf S.measure = S :=
    cdf_measure_stieltjesFunction S (tendsto_logTailCdfFun_atBot β c)
      (tendsto_logTailCdfFun_atTop hβ hc)
  exact congrArg (fun f : StieltjesFunction ℝ ↦ f x) hcdf

private lemma measure_tail_logTailProb_of_pos {β c : ℝ} (hβ : 0 < β) (hc : 0 < c) {x : ℝ}
    (hx : 0 < x) :
    (logTailProb β c hβ hc : Measure ℝ) {y : ℝ | x < |y|} =
      ENNReal.ofReal (1 - logTailCdfFun β c x) := by
  let ν : Measure ℝ := (logTailProb β c hβ hc : Measure ℝ)
  have hIic0 : ν (Iic 0) = 0 := by
    rw [← ofReal_cdf, cdf_logTailProb hβ hc 0]
    have hle : (0 : ℝ) ≤ Real.exp 1 := (Real.exp_pos 1).le
    simp [logTailCdfFun, hle]
  have hIio_neg : ν (Iio (-x)) = 0 :=
    measure_mono_null (fun y hy ↦ (mem_Iio.mp hy).le.trans (by linarith)) hIic0
  have hset : {y : ℝ | x < |y|} = Iio (-x) ∪ Ioi x := by
    ext y
    simp only [Set.mem_ofPred_eq, mem_union, mem_Iio, mem_Ioi]
    rcases lt_or_ge y 0 with hyn | hyp
    · rw [abs_of_neg hyn]
      constructor
      · intro h; left; linarith
      · rintro (h | h) <;> linarith
    · rw [abs_of_nonneg hyp]
      constructor
      · intro h; right; exact h
      · rintro (h | h)
        · linarith
        · exact h
  have hdisj : Disjoint (Iio (-x)) (Ioi x) :=
    disjoint_left.mpr fun y hy1 hy2 ↦ by linarith [mem_Iio.mp hy1, mem_Ioi.mp hy2]
  rw [hset, measure_union hdisj measurableSet_Ioi, hIio_neg, zero_add,
    ← ENNReal.ofReal_toReal (measure_ne_top ν (Ioi x)), ← measureReal_def,
    ν.measureReal_Ioi_eq_one_sub_cdf x, cdf_logTailProb hβ hc x]

private lemma div_exp_one_rpow_neg_mul_rpow {β α x : ℝ} (hx : 0 < x) :
    (x / Real.exp 1) ^ (-(1 / β)) * x ^ (α - 1) =
      Real.exp 1 ^ (1 / β) * x ^ (α - 1 / β - 1) := by
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  rw [div_eq_mul_inv, Real.mul_rpow hx.le (inv_nonneg.mpr he_pos.le),
    ← Real.rpow_neg_one (Real.exp 1), ← Real.rpow_mul he_pos.le, neg_one_mul, neg_neg,
    mul_comm (x ^ (-(1 / β))), mul_assoc, ← Real.rpow_add hx]
  congr 2
  ring

private lemma lintegral_Ioi_exp_one_inv_mul_log_rpow_ne_top_iff {p : ℝ} :
    (∫⁻ x in Ioi (Real.exp 1), ENNReal.ofReal (x⁻¹ * (Real.log x) ^ (-p))) ≠ ∞ ↔ 1 < p := by
  have himg : Real.exp '' Ioi (1 : ℝ) = Ioi (Real.exp 1) := by
    ext x
    simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact Real.exp_lt_exp.mpr hu
    · intro hx
      have hx_pos : 0 < x := (Real.exp_pos 1).trans hx
      refine ⟨Real.log x, ?_, Real.exp_log hx_pos⟩
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hx
  have hderiv : ∀ u ∈ Ioi (1 : ℝ), HasDerivWithinAt Real.exp (Real.exp u) (Ioi 1) u :=
    fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt
  have hchg := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv
    Real.exp_injective.injOn (fun x : ℝ ↦ ENNReal.ofReal (x⁻¹ * (Real.log x) ^ (-p)))
  rw [himg] at hchg
  have hsimp : (∫⁻ u in Ioi (1 : ℝ), ENNReal.ofReal |Real.exp u| *
      ENNReal.ofReal ((Real.exp u)⁻¹ * (Real.log (Real.exp u)) ^ (-p))) =
      ∫⁻ u in Ioi (1 : ℝ), ENNReal.ofReal (u ^ (-p)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    have hexp_pos : 0 < Real.exp u := Real.exp_pos u
    rw [abs_of_pos hexp_pos, ← ENNReal.ofReal_mul hexp_pos.le, Real.log_exp,
      ← mul_assoc, mul_inv_cancel₀ hexp_pos.ne', one_mul]
  rw [hchg, hsimp]
  have hmeas : AEStronglyMeasurable (fun u : ℝ ↦ u ^ (-p)) (volume.restrict (Ioi 1)) := by
    fun_prop
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (1 : ℝ))] fun u : ℝ ↦ u ^ (-p) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact Real.rpow_nonneg (zero_lt_one.trans hu).le _
  have hiff : (∫⁻ u in Ioi (1 : ℝ), ENNReal.ofReal (u ^ (-p))) ≠ ∞ ↔
      IntegrableOn (fun u : ℝ ↦ u ^ (-p)) (Ioi 1) :=
    lintegral_ofReal_ne_top_iff_integrable hmeas hnn
  rw [hiff, integrableOn_Ioi_rpow_iff zero_lt_one]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Strictness of the first inclusion
$\mathscr{P}_{1/\beta}(\mathbb{R}) \subsetneq \mathscr{P}_{\ell_\beta}(\mathbb{R})$ for every
$\beta \in (1, \infty)$: there exists a probability measure belonging to
$\mathscr{P}_{\ell_\beta}(\mathbb{R})$ whose $(1/\beta)$-th moment is infinite. -/
theorem exists_inMetricSpace_lBeta_not_hasFiniteMoment {β : ℝ} (hβ : 1 < β) :
    ∃ μ : ProbabilityMeasure ℝ,
      inMetricSpace (lBeta β) μ ∧
        ¬ TauCeti.HasFiniteMoment (ENNReal.ofReal (1 / β)) (μ : Measure ℝ) := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  let μ := logTailProb β 1 hβ0 zero_lt_one
  refine ⟨μ, ?_, ?_⟩
  · rw [inMetricSpace_lBeta_iff_lintegral_tail_ne_top hβ.le μ]
    have hsplit : Ioi (0 : ℝ) = Ioc 0 (Real.exp 1) ∪ Ioi (Real.exp 1) :=
      (Ioc_union_Ioi_eq_Ioi (Real.exp_pos 1).le).symm
    rw [hsplit]
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨?_, ?_⟩)
      (lintegral_union_le _ (Ioc 0 (Real.exp 1)) (Ioi (Real.exp 1)))
    · have hle : (∫⁻ x in Ioc 0 (Real.exp 1), (μ : Measure ℝ) {y : ℝ | x < |y|} ^ β) ≤
          ∫⁻ _ in Ioc (0 : ℝ) (Real.exp 1), (1 : ℝ≥0∞) := by
        refine setLIntegral_mono' measurableSet_Ioc fun x _ ↦ ?_
        calc (μ : Measure ℝ) {y : ℝ | x < |y|} ^ β
            ≤ (1 : ℝ≥0∞) ^ β := ENNReal.rpow_le_rpow prob_le_one hβ0.le
          _ = 1 := ENNReal.one_rpow β
      refine ne_top_of_le_ne_top ?_ hle
      simp [Real.volume_Ioc]
    · have heq : (∫⁻ x in Ioi (Real.exp 1), (μ : Measure ℝ) {y : ℝ | x < |y|} ^ β) =
          ENNReal.ofReal (Real.exp 1) *
            ∫⁻ x in Ioi (Real.exp 1), ENNReal.ofReal (x⁻¹ * (Real.log x) ^ (-β)) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
        have hx_gt : Real.exp 1 < x := mem_Ioi.mp hx
        have hx_pos : 0 < x := (Real.exp_pos 1).trans hx_gt
        have hlog_pos : 0 < Real.log x := by
          have : 1 < Real.log x := by
            simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hx_gt
          linarith
        rw [measure_tail_logTailProb_of_pos hβ0 zero_lt_one hx_pos]
        have h1sub : 1 - logTailCdfFun β 1 x =
            (x / Real.exp 1) ^ (-(1 / β)) * (Real.log x) ^ (-(1 : ℝ)) := by
          simp [logTailCdfFun, not_le.mpr hx_gt]
        have hdiv_pos : 0 < x / Real.exp 1 := div_pos hx_pos (Real.exp_pos 1)
        have hprod_nn : 0 ≤ (x / Real.exp 1) ^ (-(1 / β)) * (Real.log x) ^ (-(1 : ℝ)) :=
          mul_nonneg (Real.rpow_nonneg hdiv_pos.le _) (Real.rpow_nonneg hlog_pos.le _)
        rw [h1sub, ENNReal.ofReal_rpow_of_nonneg hprod_nn hβ0.le,
          ← ENNReal.ofReal_mul (Real.exp_pos 1).le]
        congr 1
        rw [Real.mul_rpow (Real.rpow_nonneg hdiv_pos.le _) (Real.rpow_nonneg hlog_pos.le _),
          ← Real.rpow_mul hdiv_pos.le, ← Real.rpow_mul hlog_pos.le]
        have hexp1 : -(1 / β) * β = -1 := by field_simp [hβ0.ne']
        rw [hexp1, neg_one_mul, Real.rpow_neg_one, inv_div, div_eq_mul_inv]
        ring
      rw [heq]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (lintegral_Ioi_exp_one_inv_mul_log_rpow_ne_top_iff.mpr hβ)
  · intro hfin
    have hα0 : 0 < 1 / β := one_div_pos.mpr hβ0
    have hint := (hasFiniteMoment_iff_integrable_abs_rpow hα0 (μ : Measure ℝ)).mp hfin
    have htail := (TauCeti.integrable_rpow_iff_integrableOn_weighted_tail (μ := (μ : Measure ℝ))
      continuous_abs.measurable.aemeasurable (.of_forall abs_nonneg) hα0).mp hint
    have htail_e : IntegrableOn
        (fun x : ℝ ↦ (μ : Measure ℝ).real {y : ℝ | x < |y|} * x ^ (1 / β - 1))
        (Ioi (Real.exp 1)) :=
      htail.mono_set (Ioi_subset_Ioi (Real.exp_pos 1).le)
    have hli_ne : (∫⁻ x in Ioi (Real.exp 1),
        ENNReal.ofReal ((μ : Measure ℝ).real {y : ℝ | x < |y|} * x ^ (1 / β - 1))) ≠ ∞ :=
      (lintegral_ofReal_ne_top_iff_integrable htail_e.aestronglyMeasurable
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
          exact mul_nonneg measureReal_nonneg
            (Real.rpow_nonneg ((Real.exp_pos 1).trans hx).le _))).mpr htail_e
    have heq : (∫⁻ x in Ioi (Real.exp 1),
        ENNReal.ofReal ((μ : Measure ℝ).real {y : ℝ | x < |y|} * x ^ (1 / β - 1))) =
        ENNReal.ofReal (Real.exp 1 ^ (1 / β)) *
          ∫⁻ x in Ioi (Real.exp 1), ENNReal.ofReal (x⁻¹ * (Real.log x) ^ (-(1 : ℝ))) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      have hx_gt : Real.exp 1 < x := mem_Ioi.mp hx
      have hx_pos : 0 < x := (Real.exp_pos 1).trans hx_gt
      have hlog_pos : 0 < Real.log x := by
        have : 1 < Real.log x := by
          simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hx_gt
        linarith
      have hdiv_pos : 0 < x / Real.exp 1 := div_pos hx_pos (Real.exp_pos 1)
      have hm_eq := congrArg ENNReal.toReal
        (measure_tail_logTailProb_of_pos hβ0 zero_lt_one hx_pos)
      have h1sub : 1 - logTailCdfFun β 1 x =
          (x / Real.exp 1) ^ (-(1 / β)) * (Real.log x) ^ (-(1 : ℝ)) := by
        simp [logTailCdfFun, not_le.mpr hx_gt]
      have hprod_nn : 0 ≤ (x / Real.exp 1) ^ (-(1 / β)) * (Real.log x) ^ (-(1 : ℝ)) :=
        mul_nonneg (Real.rpow_nonneg hdiv_pos.le _) (Real.rpow_nonneg hlog_pos.le _)
      rw [← measureReal_def, h1sub, ENNReal.toReal_ofReal hprod_nn] at hm_eq
      have hc_nn : 0 ≤ Real.exp 1 ^ (1 / β) := Real.rpow_nonneg (Real.exp_pos 1).le _
      rw [hm_eq, ← ENNReal.ofReal_mul hc_nn]
      congr 1
      calc (x / Real.exp 1) ^ (-(1 / β)) * Real.log x ^ (-(1 : ℝ)) * x ^ (1 / β - 1)
          = ((x / Real.exp 1) ^ (-(1 / β)) * x ^ (1 / β - 1)) * Real.log x ^ (-(1 : ℝ)) := by
            ring
        _ = Real.exp 1 ^ (1 / β) * (x⁻¹ * Real.log x ^ (-(1 : ℝ))) := by
            rw [div_exp_one_rpow_neg_mul_rpow hx_pos, sub_self, zero_sub,
              Real.rpow_neg_one, mul_assoc]
    rw [heq] at hli_ne
    have hc_ne : ENNReal.ofReal (Real.exp 1 ^ (1 / β)) ≠ 0 :=
      ENNReal.ofReal_ne_zero_iff.mpr (Real.rpow_pos_of_pos (Real.exp_pos 1) _)
    have hdiv_ne : (∫⁻ x in Ioi (Real.exp 1),
        ENNReal.ofReal (x⁻¹ * (Real.log x) ^ (-(1 : ℝ)))) ≠ ∞ :=
      fun htop ↦ hli_ne (by rw [htop, ENNReal.mul_top hc_ne])
    exact (lt_irrefl (1 : ℝ)) (lintegral_Ioi_exp_one_inv_mul_log_rpow_ne_top_iff.mp hdiv_ne)

/-- Strictness of the second inclusion
$\mathscr{P}_{\ell_\beta}(\mathbb{R}) \subsetneq
\bigcap_{0 < \varepsilon < 1/\beta} \mathscr{P}_{1/\beta - \varepsilon}(\mathbb{R})$ for every
$\beta \in (1, \infty)$: there exists a probability measure with finite
$(1/\beta - \varepsilon)$-th moment for every $\varepsilon \in (0, 1/\beta)$ that does not belong
to $\mathscr{P}_{\ell_\beta}(\mathbb{R})$. -/
theorem exists_forall_hasFiniteMoment_not_inMetricSpace_lBeta {β : ℝ} (hβ : 1 < β) :
    ∃ μ : ProbabilityMeasure ℝ,
      (∀ ε : ℝ, 0 < ε → ε < 1 / β →
        TauCeti.HasFiniteMoment (ENNReal.ofReal (1 / β - ε)) (μ : Measure ℝ)) ∧
      ¬ inMetricSpace (lBeta β) μ := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hc0 : 0 < 1 / β := one_div_pos.mpr hβ0
  let μ := logTailProb β (1 / β) hβ0 hc0
  refine ⟨μ, ?_, ?_⟩
  · intro ε hε0 hεlt
    let α : ℝ := 1 / β - ε
    have hα0 : 0 < α := sub_pos.mpr hεlt
    rw [hasFiniteMoment_iff_integrable_abs_rpow hα0 (μ : Measure ℝ),
      TauCeti.integrable_rpow_iff_integrableOn_weighted_tail (μ := (μ : Measure ℝ))
        continuous_abs.measurable.aemeasurable (.of_forall abs_nonneg) hα0]
    have hsplit : Ioi (0 : ℝ) = Ioc 0 (Real.exp 1) ∪ Ioi (Real.exp 1) :=
      (Ioc_union_Ioi_eq_Ioi (Real.exp_pos 1).le).symm
    rw [hsplit]
    refine IntegrableOn.union
      (TauCeti.integrableOn_weighted_tail_Ioc (μ := (μ : Measure ℝ))
        (fun y : ℝ ↦ |y|) hα0 (b := Real.exp 1)) ?_
    have hexp_lt : α - 1 / β - 1 < -1 := by dsimp [α]; linarith
    have hdom : IntegrableOn
        (fun x : ℝ ↦ Real.exp 1 ^ (1 / β) * x ^ (α - 1 / β - 1)) (Ioi (Real.exp 1)) :=
      (integrableOn_Ioi_rpow_of_lt hexp_lt (Real.exp_pos 1)).const_mul _
    have hmeas_w : AEStronglyMeasurable
        (fun x : ℝ ↦ (μ : Measure ℝ).real {y : ℝ | x < |y|} * x ^ (α - 1))
        (volume.restrict (Ioi (Real.exp 1))) :=
      (TauCeti.measurable_weighted_tail (μ := (μ : Measure ℝ))
        (fun y : ℝ ↦ |y|) α).aestronglyMeasurable
    refine hdom.mono' hmeas_w ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx_gt : Real.exp 1 < x := mem_Ioi.mp hx
    have hx_pos : 0 < x := (Real.exp_pos 1).trans hx_gt
    have hlog1 : 1 ≤ Real.log x := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hx_gt.le
    have hdiv_pos : 0 < x / Real.exp 1 := div_pos hx_pos (Real.exp_pos 1)
    have hm_eq := congrArg ENNReal.toReal (measure_tail_logTailProb_of_pos hβ0 hc0 hx_pos)
    have h1sub : 1 - logTailCdfFun β (1 / β) x =
        (x / Real.exp 1) ^ (-(1 / β)) * (Real.log x) ^ (-(1 / β)) := by
      simp [logTailCdfFun, not_le.mpr hx_gt]
    have hprod_nn : 0 ≤ (x / Real.exp 1) ^ (-(1 / β)) * (Real.log x) ^ (-(1 / β)) :=
      mul_nonneg (Real.rpow_nonneg hdiv_pos.le _) (Real.rpow_nonneg (zero_le_one.trans hlog1) _)
    rw [← measureReal_def, h1sub, ENNReal.toReal_ofReal hprod_nn] at hm_eq
    rw [Real.norm_of_nonneg (mul_nonneg measureReal_nonneg (Real.rpow_nonneg hx_pos.le _)), hm_eq]
    have hlog_le : (Real.log x) ^ (-(1 / β)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hlog1 (neg_nonpos.mpr hc0.le)
    calc (x / Real.exp 1) ^ (-(1 / β)) * Real.log x ^ (-(1 / β)) * x ^ (α - 1)
        = ((x / Real.exp 1) ^ (-(1 / β)) * x ^ (α - 1)) * Real.log x ^ (-(1 / β)) := by ring
      _ ≤ ((x / Real.exp 1) ^ (-(1 / β)) * x ^ (α - 1)) * 1 :=
          mul_le_mul_of_nonneg_left hlog_le
            (mul_nonneg (Real.rpow_nonneg hdiv_pos.le _) (Real.rpow_nonneg hx_pos.le _))
      _ = Real.exp 1 ^ (1 / β) * x ^ (α - 1 / β - 1) := by
          rw [mul_one, div_exp_one_rpow_neg_mul_rpow hx_pos]
  · intro hfin
    have htail_fin : (∫⁻ x in Ioi (0 : ℝ), (μ : Measure ℝ) {y : ℝ | x < |y|} ^ β) ≠ ∞ :=
      (inMetricSpace_lBeta_iff_lintegral_tail_ne_top hβ.le μ).mp hfin
    have htail_e : (∫⁻ x in Ioi (Real.exp 1), (μ : Measure ℝ) {y : ℝ | x < |y|} ^ β) ≠ ∞ :=
      ne_top_of_le_ne_top htail_fin (lintegral_mono_set (Ioi_subset_Ioi (Real.exp_pos 1).le))
    have heq : (∫⁻ x in Ioi (Real.exp 1), (μ : Measure ℝ) {y : ℝ | x < |y|} ^ β) =
        ENNReal.ofReal (Real.exp 1) *
          ∫⁻ x in Ioi (Real.exp 1), ENNReal.ofReal (x⁻¹ * (Real.log x) ^ (-(1 : ℝ))) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      have hx_gt : Real.exp 1 < x := mem_Ioi.mp hx
      have hx_pos : 0 < x := (Real.exp_pos 1).trans hx_gt
      have hlog_pos : 0 < Real.log x := by
        have : 1 < Real.log x := by
          simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hx_gt
        linarith
      have hdiv_pos : 0 < x / Real.exp 1 := div_pos hx_pos (Real.exp_pos 1)
      rw [measure_tail_logTailProb_of_pos hβ0 hc0 hx_pos]
      have h1sub : 1 - logTailCdfFun β (1 / β) x =
          (x / Real.exp 1) ^ (-(1 / β)) * (Real.log x) ^ (-(1 / β)) := by
        simp [logTailCdfFun, not_le.mpr hx_gt]
      have hprod_nn : 0 ≤ (x / Real.exp 1) ^ (-(1 / β)) * (Real.log x) ^ (-(1 / β)) :=
        mul_nonneg (Real.rpow_nonneg hdiv_pos.le _) (Real.rpow_nonneg hlog_pos.le _)
      rw [h1sub, ENNReal.ofReal_rpow_of_nonneg hprod_nn hβ0.le,
        ← ENNReal.ofReal_mul (Real.exp_pos 1).le]
      congr 1
      rw [Real.mul_rpow (Real.rpow_nonneg hdiv_pos.le _) (Real.rpow_nonneg hlog_pos.le _),
        ← Real.rpow_mul hdiv_pos.le, ← Real.rpow_mul hlog_pos.le]
      have hexp1 : -(1 / β) * β = -1 := by field_simp [hβ0.ne']
      rw [hexp1, Real.rpow_neg_one, inv_div, div_eq_mul_inv]
      ring
    rw [heq] at htail_e
    have hc_ne : ENNReal.ofReal (Real.exp 1) ≠ 0 :=
      ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos 1)
    have hdiv_ne : (∫⁻ x in Ioi (Real.exp 1),
        ENNReal.ofReal (x⁻¹ * (Real.log x) ^ (-(1 : ℝ)))) ≠ ∞ :=
      fun htop ↦ htail_e (by rw [htop, ENNReal.mul_top hc_ne])
    exact (lt_irrefl (1 : ℝ)) (lintegral_Ioi_exp_one_inv_mul_log_rpow_ne_top_iff.mp hdiv_ne)

/-! ### 3. Counterexamples to Regularity and Contraction of `wQuant β` for $\beta \in (0, 1)$ -/

private lemma quantile_eq_of_cdf_bounds (ρ : Measure ℝ) {u v : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (hle : u ≤ cdf ρ v) (hlt : ∀ x < v, cdf ρ x < u) :
    ρ.quantile u = v := by
  apply le_antisymm ((ρ.quantile_le_iff hu0 hu1).mpr hle)
  by_contra! hqv
  exact lt_irrefl _ ((ρ.lt_quantile_iff hu0 hu1).mpr (hlt _ hqv))

private def twoPointProb (a b : ℝ) : ProbabilityMeasure ℝ :=
  ⟨ENNReal.ofReal (1 / 2) • Measure.dirac a + ENNReal.ofReal (1 / 2) • Measure.dirac b, by
    refine ⟨?_⟩
    simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      indicator_of_mem (mem_univ _), Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    norm_num⟩

private lemma coe_twoPointProb (a b : ℝ) :
    (twoPointProb a b : Measure ℝ) =
      ENNReal.ofReal (1 / 2) • Measure.dirac a + ENNReal.ofReal (1 / 2) • Measure.dirac b := rfl

private lemma cdf_twoPointProb (a b x : ℝ) :
    cdf (twoPointProb a b : Measure ℝ) x =
      (if a ≤ x then (1 / 2 : ℝ) else 0) + (if b ≤ x then (1 / 2 : ℝ) else 0) := by
  rw [cdf_eq_real, measureReal_def, coe_twoPointProb]
  simp only [add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ measurableSet_Iic, indicator_apply, mem_Iic, Pi.one_apply]
  have h1 : (ENNReal.ofReal (1 / 2) * if a ≤ x then (1 : ℝ≥0∞) else 0) ≠ ∞ := by
    split_ifs <;> simp
  have h2 : (ENNReal.ofReal (1 / 2) * if b ≤ x then (1 : ℝ≥0∞) else 0) ≠ ∞ := by
    split_ifs <;> simp
  rw [ENNReal.toReal_add h1 h2]
  congr 1 <;> split_ifs <;> norm_num

private lemma quantile_twoPointProb_left {a b u : ℝ} (hab : a < b) (hu0 : 0 < u)
    (hu1 : u ≤ 1 / 2) :
    (twoPointProb a b : Measure ℝ).quantile u = a := by
  refine quantile_eq_of_cdf_bounds _ hu0 (by linarith) ?_ ?_
  · rw [cdf_twoPointProb]
    simp only [le_rfl, ↓reduceIte, not_le.mpr hab, add_zero]
    exact hu1
  · intro x hxa
    rw [cdf_twoPointProb]
    simp [not_le.mpr hxa, not_le.mpr (hxa.trans hab), hu0]

private lemma quantile_twoPointProb_right {a b u : ℝ} (hab : a < b) (hu0 : 1 / 2 < u)
    (hu1 : u < 1) :
    (twoPointProb a b : Measure ℝ).quantile u = b := by
  refine quantile_eq_of_cdf_bounds _ (by linarith) hu1 ?_ ?_
  · rw [cdf_twoPointProb]
    simp only [hab.le, ↓reduceIte, le_rfl]
    linarith
  · intro x hxb
    rw [cdf_twoPointProb]
    split_ifs <;> linarith

private lemma wQuant_twoPointProb_zero {β a b : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (ha : 0 < a) (hb : 0 < b) :
    wQuant β (twoPointProb 0 a) (twoPointProb 0 b) = ENNReal.ofReal (|a - b| ^ β / 2) := by
  rw [wQuant_of_lt_one hβ1]
  have hpart : Ioo (0 : ℝ) 1 = Ioc 0 (1 / 2) ∪ Ioo (1 / 2) 1 := by
    ext u
    simp only [mem_Ioo, mem_union, mem_Ioc]
    exact ⟨fun ⟨h0, h1⟩ ↦ (le_or_gt u (1 / 2)).imp (fun h ↦ ⟨h0, h⟩) (fun h ↦ ⟨h, h1⟩),
      fun h ↦ h.elim (fun ⟨h0, h1⟩ ↦ ⟨h0, by linarith⟩) (fun ⟨h0, h1⟩ ↦ ⟨by linarith, h1⟩)⟩
  have hdisj : Disjoint (Ioc (0 : ℝ) (1 / 2)) (Ioo (1 / 2) 1) :=
    disjoint_left.mpr fun u hu1 hu2 ↦ by linarith [hu1.2, hu2.1]
  rw [hpart, lintegral_union measurableSet_Ioo hdisj]
  have h1 : (∫⁻ u in Ioc (0 : ℝ) (1 / 2),
      ‖(twoPointProb 0 a : Measure ℝ).quantile u -
        (twoPointProb 0 b : Measure ℝ).quantile u‖ₑ ^ β) = 0 := by
    have hcongr : (∫⁻ u in Ioc (0 : ℝ) (1 / 2),
        ‖(twoPointProb 0 a : Measure ℝ).quantile u -
          (twoPointProb 0 b : Measure ℝ).quantile u‖ₑ ^ β) =
        ∫⁻ _ in Ioc (0 : ℝ) (1 / 2), 0 := by
      refine setLIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
      rw [quantile_twoPointProb_left ha hu.1 hu.2, quantile_twoPointProb_left hb hu.1 hu.2]
      simp [ENNReal.zero_rpow_of_pos hβ0]
    rw [hcongr, lintegral_zero]
  have h2 : (∫⁻ u in Ioo (1 / 2 : ℝ) 1,
      ‖(twoPointProb 0 a : Measure ℝ).quantile u -
        (twoPointProb 0 b : Measure ℝ).quantile u‖ₑ ^ β) =
      ENNReal.ofReal (|a - b| ^ β / 2) := by
    have hcongr : (∫⁻ u in Ioo (1 / 2 : ℝ) 1,
        ‖(twoPointProb 0 a : Measure ℝ).quantile u -
          (twoPointProb 0 b : Measure ℝ).quantile u‖ₑ ^ β) =
        ∫⁻ _ in Ioo (1 / 2 : ℝ) 1, ENNReal.ofReal (|a - b| ^ β) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      rw [quantile_twoPointProb_right ha hu.1 hu.2, quantile_twoPointProb_right hb hu.1 hu.2,
        Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hβ0.le]
    rw [hcongr, setLIntegral_const, Real.volume_Ioo,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _)]
    congr 1
    ring
  rw [h1, zero_add, h2]

private def fourPointMeasure (x₀ x₁ x₂ x₃ : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 / 4) • Measure.dirac x₀ + ENNReal.ofReal (1 / 4) • Measure.dirac x₁ +
    ENNReal.ofReal (1 / 4) • Measure.dirac x₂ + ENNReal.ofReal (1 / 4) • Measure.dirac x₃

private lemma conv_twoPointProb_eq_fourPointMeasure (a b c d : ℝ) :
    (convProb (twoPointProb a b) (twoPointProb c d) : Measure ℝ) =
      fourPointMeasure (a + c) (a + d) (b + c) (b + d) := by
  have hsf : ∀ x : ℝ, SFinite (ENNReal.ofReal (1 / 2) • Measure.dirac x) := fun x ↦ by
    have : IsFiniteMeasure (ENNReal.ofReal (1 / 2) • Measure.dirac x) := by
      refine ⟨?_⟩
      simp [smul_apply, smul_eq_mul]
    infer_instance
  have hcomm_smul : ∀ (μ ν : Measure ℝ) [SFinite μ] [SFinite ν] (r : ℝ≥0∞),
      μ ∗ (r • ν) = r • (μ ∗ ν) := fun μ ν _ _ r ↦ by
    rw [Measure.conv_comm, Measure.conv_smul_left, Measure.conv_comm]
  have h24 : ENNReal.ofReal (1 / 2) * ENNReal.ofReal (1 / 2) = ENNReal.ofReal (1 / 4) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    norm_num
  rw [coe_convProb, coe_twoPointProb, coe_twoPointProb, Measure.add_conv,
    Measure.conv_add, Measure.conv_add]
  simp only [Measure.conv_smul_left, hcomm_smul, Measure.dirac_conv_dirac, smul_smul, h24,
    fourPointMeasure]
  ac_rfl

private lemma cdf_of_eq_fourPointMeasure {ρ : ProbabilityMeasure ℝ} {x₀ x₁ x₂ x₃ : ℝ}
    (hρ : (ρ : Measure ℝ) = fourPointMeasure x₀ x₁ x₂ x₃) (x : ℝ) :
    cdf (ρ : Measure ℝ) x =
      (if x₀ ≤ x then (1 / 4 : ℝ) else 0) + (if x₁ ≤ x then (1 / 4 : ℝ) else 0) +
        (if x₂ ≤ x then (1 / 4 : ℝ) else 0) + (if x₃ ≤ x then (1 / 4 : ℝ) else 0) := by
  have hne : ∀ y : ℝ, (ENNReal.ofReal (1 / 4) * if y ≤ x then (1 : ℝ≥0∞) else 0) ≠ ∞ := by
    intro y; split_ifs <;> simp
  rw [cdf_eq_real, measureReal_def, hρ, fourPointMeasure]
  simp only [add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ measurableSet_Iic, indicator_apply, mem_Iic, Pi.one_apply]
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hne x₀, hne x₁⟩, hne x₂⟩)
      (hne x₃),
    ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hne x₀, hne x₁⟩) (hne x₂),
    ENNReal.toReal_add (hne x₀) (hne x₁)]
  congr 1
  · congr 1
    · congr 1 <;> split_ifs <;> norm_num
    · split_ifs <;> norm_num
  · split_ifs <;> norm_num

private lemma quantile_fourPointMeasure {ρ : ProbabilityMeasure ℝ} {x₀ x₁ x₂ x₃ : ℝ}
    (hρ : (ρ : Measure ℝ) = fourPointMeasure x₀ x₁ x₂ x₃)
    (h01 : x₀ < x₁) (h12 : x₁ < x₂) (h23 : x₂ < x₃) :
    (∀ u ∈ Ioc (0 : ℝ) (1 / 4), (ρ : Measure ℝ).quantile u = x₀) ∧
    (∀ u ∈ Ioc (1 / 4 : ℝ) (1 / 2), (ρ : Measure ℝ).quantile u = x₁) ∧
    (∀ u ∈ Ioc (1 / 2 : ℝ) (3 / 4), (ρ : Measure ℝ).quantile u = x₂) ∧
    (∀ u ∈ Ioo (3 / 4 : ℝ) 1, (ρ : Measure ℝ).quantile u = x₃) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u ⟨hu0, hu1⟩
    refine quantile_eq_of_cdf_bounds _ hu0 (by linarith) ?_ ?_
    · rw [cdf_of_eq_fourPointMeasure hρ]; split_ifs <;> linarith
    · intro x hx; rw [cdf_of_eq_fourPointMeasure hρ]; split_ifs <;> linarith
  · intro u ⟨hu0, hu1⟩
    refine quantile_eq_of_cdf_bounds _ (by linarith) (by linarith) ?_ ?_
    · rw [cdf_of_eq_fourPointMeasure hρ]; split_ifs <;> linarith
    · intro x hx; rw [cdf_of_eq_fourPointMeasure hρ]; split_ifs <;> linarith
  · intro u ⟨hu0, hu1⟩
    refine quantile_eq_of_cdf_bounds _ (by linarith) (by linarith) ?_ ?_
    · rw [cdf_of_eq_fourPointMeasure hρ]; split_ifs <;> linarith
    · intro x hx; rw [cdf_of_eq_fourPointMeasure hρ]; split_ifs <;> linarith
  · intro u ⟨hu0, hu1⟩
    refine quantile_eq_of_cdf_bounds _ (by linarith) hu1 ?_ ?_
    · rw [cdf_of_eq_fourPointMeasure hρ]; split_ifs <;> linarith
    · intro x hx; rw [cdf_of_eq_fourPointMeasure hρ]; split_ifs <;> linarith

private lemma wQuant_convProb_counterexample {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    wQuant β (convProb (twoPointProb 0 1) (twoPointProb 0 2))
      (convProb (twoPointProb 0 3) (twoPointProb 0 2)) =
      ENNReal.ofReal (1 / 2 + 2 ^ β / 4) := by
  let ρ₁ := convProb (twoPointProb 0 1) (twoPointProb 0 2)
  let ρ₂ := convProb (twoPointProb 0 3) (twoPointProb 0 2)
  have hρ₁ : (ρ₁ : Measure ℝ) = fourPointMeasure 0 1 2 3 := by
    dsimp [ρ₁]
    rw [conv_twoPointProb_eq_fourPointMeasure 0 1 0 2]
    norm_num [fourPointMeasure]
    ac_rfl
  have hρ₂ : (ρ₂ : Measure ℝ) = fourPointMeasure 0 2 3 5 := by
    dsimp [ρ₂]
    rw [conv_twoPointProb_eq_fourPointMeasure 0 3 0 2]
    norm_num [fourPointMeasure]
  obtain ⟨hq₁0, hq₁1, hq₁2, hq₁3⟩ :=
    quantile_fourPointMeasure hρ₁ (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hq₂0, hq₂1, hq₂2, hq₂3⟩ :=
    quantile_fourPointMeasure hρ₂ (by norm_num) (by norm_num) (by norm_num)
  rw [wQuant_of_lt_one hβ1]
  let g : ℝ → ℝ≥0∞ := fun u ↦ ‖(ρ₁ : Measure ℝ).quantile u - (ρ₂ : Measure ℝ).quantile u‖ₑ ^ β
  have hp1 : Ioo (0 : ℝ) 1 = Ioc 0 (3 / 4) ∪ Ioo (3 / 4) 1 := by
    ext u; simp only [mem_Ioo, mem_union, mem_Ioc]
    exact ⟨fun ⟨h0, h1⟩ ↦ (le_or_gt u (3 / 4)).imp (fun h ↦ ⟨h0, h⟩) (fun h ↦ ⟨h, h1⟩),
      fun h ↦ h.elim (fun ⟨h0, h1⟩ ↦ ⟨h0, by linarith⟩) (fun ⟨h0, h1⟩ ↦ ⟨by linarith, h1⟩)⟩
  have hp2 : Ioc (0 : ℝ) (3 / 4) = Ioc 0 (1 / 2) ∪ Ioc (1 / 2) (3 / 4) :=
    (Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)).symm
  have hp3 : Ioc (0 : ℝ) (1 / 2) = Ioc 0 (1 / 4) ∪ Ioc (1 / 4) (1 / 2) :=
    (Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)).symm
  have hd1 : Disjoint (Ioc (0 : ℝ) (3 / 4)) (Ioo (3 / 4) 1) :=
    disjoint_left.mpr fun u hu1 hu2 ↦ by linarith [hu1.2, hu2.1]
  have hd2 : Disjoint (Ioc (0 : ℝ) (1 / 2)) (Ioc (1 / 2) (3 / 4)) :=
    disjoint_left.mpr fun u hu1 hu2 ↦ by linarith [hu1.2, hu2.1]
  have hd3 : Disjoint (Ioc (0 : ℝ) (1 / 4)) (Ioc (1 / 4) (1 / 2)) :=
    disjoint_left.mpr fun u hu1 hu2 ↦ by linarith [hu1.2, hu2.1]
  change (∫⁻ u in Ioo (0 : ℝ) 1, g u) = ENNReal.ofReal (1 / 2 + 2 ^ β / 4)
  rw [hp1, lintegral_union measurableSet_Ioo hd1, hp2, lintegral_union measurableSet_Ioc hd2,
    hp3, lintegral_union measurableSet_Ioc hd3]
  have hi0 : (∫⁻ u in Ioc (0 : ℝ) (1 / 4), g u) = 0 := by
    have hc : (∫⁻ u in Ioc (0 : ℝ) (1 / 4), g u) = ∫⁻ _ in Ioc (0 : ℝ) (1 / 4), 0 :=
      setLIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by
        simp [g, hq₁0 u hu, hq₂0 u hu, ENNReal.zero_rpow_of_pos hβ0]
    rw [hc, lintegral_zero]
  have hi1 : (∫⁻ u in Ioc (1 / 4 : ℝ) (1 / 2), g u) = ENNReal.ofReal (1 / 4) := by
    have hc : (∫⁻ u in Ioc (1 / 4 : ℝ) (1 / 2), g u) = ∫⁻ _ in Ioc (1 / 4 : ℝ) (1 / 2), 1 :=
      setLIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by
        rw [ show g u = ‖(1 : ℝ) - 2‖ₑ ^ β by simp [g, hq₁1 u hu, hq₂1 u hu],
          Real.eNorm_eq_ofReal_abs]
        norm_num
    rw [hc, setLIntegral_const, one_mul, Real.volume_Ioc]
    norm_num
  have hi2 : (∫⁻ u in Ioc (1 / 2 : ℝ) (3 / 4), g u) = ENNReal.ofReal (1 / 4) := by
    have hc : (∫⁻ u in Ioc (1 / 2 : ℝ) (3 / 4), g u) = ∫⁻ _ in Ioc (1 / 2 : ℝ) (3 / 4), 1 :=
      setLIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by
        rw [show g u = ‖(2 : ℝ) - 3‖ₑ ^ β by simp [g, hq₁2 u hu, hq₂2 u hu],
          Real.eNorm_eq_ofReal_abs]
        norm_num
    rw [hc, setLIntegral_const, one_mul, Real.volume_Ioc]
    norm_num
  have hi3 : (∫⁻ u in Ioo (3 / 4 : ℝ) 1, g u) = ENNReal.ofReal (2 ^ β / 4) := by
    have hc : (∫⁻ u in Ioo (3 / 4 : ℝ) 1, g u) =
        ∫⁻ _ in Ioo (3 / 4 : ℝ) 1, ENNReal.ofReal (2 ^ β) :=
      setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
        rw [show g u = ‖(3 : ℝ) - 5‖ₑ ^ β by simp [g, hq₁3 u hu, hq₂3 u hu],
          Real.eNorm_eq_ofReal_abs, show |(3 : ℝ) - 5| = 2 by norm_num,
          ENNReal.ofReal_rpow_of_pos zero_lt_two]
    rw [hc, setLIntegral_const, Real.volume_Ioo,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _)]
    congr 1
    ring
  rw [hi0, zero_add, hi1, hi2, hi3, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-- For every $\beta \in (0, 1)$, the quantile-integral functional `wQuant β` fails convolution
regularity (`IsRegularMetric`). -/
theorem not_isRegularMetric_wQuant {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ¬ IsRegularMetric (wQuant β) := by
  rw [isRegularMetric_def]
  intro hreg
  have hle := hreg (twoPointProb 0 1) (twoPointProb 0 3) (twoPointProb 0 2)
  rw [wQuant_convProb_counterexample hβ0 hβ1,
    wQuant_twoPointProb_zero hβ0 hβ1 zero_lt_one (by norm_num),
    show |(1 : ℝ) - 3| = 2 by norm_num] at hle
  have h2lt : (2 : ℝ) ^ β < 2 := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (x := (2 : ℝ)) one_lt_two hβ1
  have hstrict : ENNReal.ofReal (2 ^ β / 2) < ENNReal.ofReal (1 / 2 + 2 ^ β / 4) :=
    ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr (by linarith)
  exact not_lt_of_ge hle hstrict

/-- For every $\beta \in (0, 1)$, there exists a finite-state Distributional MDP and probability
vectors $\eta, \eta'$ for which the Distributional Bellman Operator strictly violates the
$\gamma^\beta$-contraction bound under `wQuant β`. -/
theorem exists_mdp_not_contraction_wQuant {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ (mdp : DistributionalMDP Unit Unit) (η η' : Unit → ProbabilityMeasure ℝ),
      ENNReal.ofReal (mdp.γ ^ β) * stateSupDist (wQuant β) η η' <
        stateSupDist (wQuant β) (mdp.dbo η) (mdp.dbo η') := by
  let ϑ : ProbabilityMeasure ℝ := twoPointProb 0 2
  let mdp : DistributionalMDP Unit Unit :=
    { p := fun _ _ ↦ PMF.pure ()
      π := fun _ ↦ PMF.pure ()
      γ := 1 / 2
      γ_pos := by norm_num
      γ_lt_one := by norm_num
      r := fun _ _ _ ↦ ϑ }
  let η : Unit → ProbabilityMeasure ℝ := fun _ ↦ twoPointProb 0 2
  let η' : Unit → ProbabilityMeasure ℝ := fun _ ↦ twoPointProb 0 6
  refine ⟨mdp, η, η', ?_⟩
  have hsup_eq : ∀ ρ₁ ρ₂ : Unit → ProbabilityMeasure ℝ,
      stateSupDist (wQuant β) ρ₁ ρ₂ = wQuant β (ρ₁ ()) (ρ₂ ()) := by
    intro ρ₁ ρ₂
    rw [stateSupDist_def, Finset.univ_unique, Finset.sup_singleton]
  have hmap : ∀ c : ℝ,
      (twoPointProb 0 c : Measure ℝ).map (fun y : ℝ ↦ (1 / 2 : ℝ) * y) =
        (twoPointProb 0 (c / 2) : Measure ℝ) := by
    intro c
    rw [coe_twoPointProb, coe_twoPointProb, Measure.map_add _ _ (by fun_prop),
      Measure.map_smul _ (by fun_prop), Measure.map_smul _ (by fun_prop),
      Measure.map_dirac' (by fun_prop), Measure.map_dirac' (by fun_prop)]
    congr 2 <;> ring
  have hdbo_η : mdp.dbo η () = convProb (twoPointProb 0 1) ϑ := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [mdp.dbo_apply_measure, coe_convProb, Fintype.sum_unique, Fintype.sum_unique,
      mdp.transitionEWeight_def]
    simp only [mdp, η, PMF.pure_apply, ↓reduceIte, mul_one, one_smul]
    rw [hmap 2, show (2 : ℝ) / 2 = 1 by norm_num, Measure.conv_comm]
  have hdbo_η' : mdp.dbo η' () = convProb (twoPointProb 0 3) ϑ := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [mdp.dbo_apply_measure, coe_convProb, Fintype.sum_unique, Fintype.sum_unique,
      mdp.transitionEWeight_def]
    simp only [mdp, η', PMF.pure_apply, ↓reduceIte, mul_one, one_smul]
    rw [hmap 6, show (6 : ℝ) / 2 = 3 by norm_num, Measure.conv_comm]
  rw [hsup_eq η η', hsup_eq (mdp.dbo η) (mdp.dbo η'), hdbo_η, hdbo_η',
    wQuant_convProb_counterexample hβ0 hβ1,
    wQuant_twoPointProb_zero hβ0 hβ1 zero_lt_two (by norm_num),
    show |(2 : ℝ) - 6| = 4 by norm_num]
  have hlhs : ENNReal.ofReal (mdp.γ ^ β) * ENNReal.ofReal ((4 : ℝ) ^ β / 2) =
      ENNReal.ofReal (2 ^ β / 2) := by
    change ENNReal.ofReal ((1 / 2 : ℝ) ^ β) * ENNReal.ofReal ((4 : ℝ) ^ β / 2) =
      ENNReal.ofReal (2 ^ β / 2)
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
    congr 1
    rw [← mul_div_assoc, ← Real.mul_rpow (by positivity) (by positivity)]
    norm_num
  rw [hlhs]
  have h2lt : (2 : ℝ) ^ β < 2 := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (x := (2 : ℝ)) one_lt_two hβ1
  exact ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr (by linarith)

/-! ### 4. Counterexamples to Finite-$p$ Convexity of `wInfty` -/

/-- For every finite $p \in (0, \infty)$, the $\infty$-Wasserstein metric `wInfty` fails
$p$-convexity (`IsPConvex p`). -/
theorem not_isPConvex_wInfty {p : ℝ} (hp : 0 < p) : ¬ IsPConvex p wInfty := by
  rw [isPConvex_def]
  intro hpconv
  let α : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hα_nn : ∀ i : Fin 2, 0 ≤ α i := fun _ ↦ by norm_num [α]
  have hα_sum : ∑ i : Fin 2, α i = 1 := by simp [α]
  let μ : Fin 2 → ProbabilityMeasure ℝ := fun _ ↦ diracProb 0
  let ν : Fin 2 → ProbabilityMeasure ℝ := ![diracProb 0, diracProb 1]
  have hineq := hpconv 2 α hα_nn hα_sum μ ν
  have hmix_μ : mixProb α hα_nn hα_sum μ = diracProb 0 := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [coe_mixProb, coe_diracProb, Fin.sum_univ_two]
    simp only [α, μ, coe_diracProb, ← add_smul]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    norm_num
  have h1_le : (1 : ℝ≥0∞) ≤ wInfty (diracProb 0) (mixProb α hα_nn hα_sum ν) := by
    let ρ := mixProb α hα_nn hα_sum ν
    rw [wInfty_def, TauCeti.wassersteinEDist_comm measurable_edist ∞, coe_diracProb,
      TauCeti.wassersteinEDist_dirac_right measurable_edist ∞,
      eLpNorm_exponent_top measurable_edist_left.aestronglyMeasurable]
    by_contra! hlt
    have hae := ae_le_eLpNormEssSup (f := fun x : ℝ ↦ edist x (0 : ℝ)) (μ := (ρ : Measure ℝ))
    have hnull : (ρ : Measure ℝ)
        {x : ℝ | ¬ edist x (0 : ℝ) ≤
          eLpNormEssSup (fun y : ℝ ↦ edist y 0) (ρ : Measure ℝ)} = 0 :=
      ae_iff.mp hae
    have hsub : ({1} : Set ℝ) ⊆
        {x : ℝ | ¬ edist x (0 : ℝ) ≤
          eLpNormEssSup (fun y : ℝ ↦ edist y 0) (ρ : Measure ℝ)} := by
      intro x hx
      rw [mem_singleton_iff.mp hx]
      have hed1 : edist (1 : ℝ) 0 = 1 := by simp [edist_dist]
      simp only [Set.mem_ofPred_eq, hed1]
      exact not_le.mpr hlt
    have h0 : (ρ : Measure ℝ) {1} = 0 := measure_mono_null hsub hnull
    have hpos : (ρ : Measure ℝ) {1} = ENNReal.ofReal (1 / 2) := by
      rw [coe_mixProb, Fin.sum_univ_two]
      simp [α, ν]
    rw [hpos] at h0
    exact (ENNReal.ofReal_ne_zero_iff.mpr (by positivity)) h0
  have hd00 : wInfty (diracProb 0) (diracProb 0) = 0 := by
    rw [wInfty_def, TauCeti.wassersteinEDist_self]
  have hd01 : wInfty (diracProb 0) (diracProb 1) ≤ 1 := by
    rw [wInfty_def, coe_diracProb, coe_diracProb,
      TauCeti.wassersteinEDist_dirac_right measurable_edist ∞,
      eLpNorm_exponent_top measurable_edist_left.aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
    have hmeas_d : Measurable (fun x : ℝ ↦ edist x (1 : ℝ)) := by fun_prop
    filter_upwards [ae_eq_dirac' hmeas_d (a := (0 : ℝ))] with x hx
    simp only [eNorm_eq_self]
    rw [hx]
    simp
  have hlhs : (1 : ℝ≥0∞) ≤ wInfty (mixProb α hα_nn hα_sum μ) (mixProb α hα_nn hα_sum ν) ^ p := by
    rw [hmix_μ, ← ENNReal.one_rpow p]
    exact ENNReal.rpow_le_rpow h1_le hp.le
  have hrhs : (∑ i : Fin 2, ENNReal.ofReal (α i) * wInfty (μ i) (ν i) ^ p) ≤
      ENNReal.ofReal (1 / 2) := by
    rw [Fin.sum_univ_two]
    simp only [α, μ, ν, Matrix.cons_val_zero, Matrix.cons_val_one, hd00,
      ENNReal.zero_rpow_of_pos hp, mul_zero, zero_add]
    calc ENNReal.ofReal (1 / 2) * wInfty (diracProb 0) (diracProb 1) ^ p
        ≤ ENNReal.ofReal (1 / 2) * (1 : ℝ≥0∞) ^ p :=
          mul_le_mul_right (ENNReal.rpow_le_rpow hd01 hp.le) _
      _ = ENNReal.ofReal (1 / 2) := by simp
  have h1_le_half : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 / 2) := hlhs.trans (hineq.trans hrhs)
  have hhalf_lt_1 : ENNReal.ofReal (1 / 2) < (1 : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr (by norm_num)
  exact not_lt_of_ge h1_le_half hhalf_lt_1

/-- The $\infty$-Wasserstein metric `wInfty` is not `IsConvexMetric` (finite-$p$ convex for any
$p \in [1, \infty)$). -/
theorem not_isConvexMetric_wInfty : ¬ IsConvexMetric wInfty := by
  rw [isConvexMetric_def]
  rintro ⟨p, hp1, hpconv⟩
  exact not_isPConvex_wInfty (zero_lt_one.trans_le hp1) hpconv

end Papers.arxiv_2407_14175
