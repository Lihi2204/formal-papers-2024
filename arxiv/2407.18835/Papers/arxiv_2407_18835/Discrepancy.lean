module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Welz, Patrick Mair, Andreas Alfons,
   "Robust Estimation of Polychoric Correlation", arXiv:2407.18835 (v5),
   https://arxiv.org/abs/2407.18835, DOI: https://doi.org/10.1017/psy.2025.10066. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import TauCeti.Probability.Distributions.Categorical.Basic

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.InformationTheory.KullbackLeibler.KLFun
import Mathlib.Topology.UniformSpace.Compact
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Pearson Residuals, Robust Discrepancy Function, and Contingency-Table Minimum-Discrepancy Loss

This module formalizes the scalar and contingency-table discrepancy theory underlying robust
minimum-discrepancy (`C`-estimator) estimation of polychoric correlation: Pearson residuals on
`[-1, ∞)`, the one-sided robust discrepancy family `discrepancyFun` over $c \in [0, \infty]$
(`c : ℝ≥0∞`) unifying `mleDiscrepancy` ($c = \top$) with finite-cutoff linear downweighting, its
tangent lower bound, convexity, `C¹` derivative `discrepancyDeriv`, knot non-smoothness at finite
$z = c$, branch `C²` regularity, and the contingency-table objective `tableDiscrepancyLoss`
(piecewise form, compact-box uniform continuity, Kullback–Leibler and multinomial log-likelihood
equivalence at $c = \top$, global nonnegativity, simplex Fisher consistency $L_c(p, f) = 0 \iff
f = p$ for all $c \in [0, \infty]$, and two-cell opposite-sign disagreement).

## Main declarations

- `Papers.«arxiv-2407.18835».pearsonResidual`, `Papers.«arxiv-2407.18835».mleDiscrepancy`,
  `Papers.«arxiv-2407.18835».discrepancyFun`, `Papers.«arxiv-2407.18835».discrepancyDeriv`.
- `Papers.«arxiv-2407.18835».sub_le_discrepancyFun`,
  `Papers.«arxiv-2407.18835».discrepancyFun_eq_self_iff`,
  `Papers.«arxiv-2407.18835».hasDerivAt_discrepancyFun`,
  `Papers.«arxiv-2407.18835».convexOn_discrepancyFun`,
  `Papers.«arxiv-2407.18835».not_differentiableAt_discrepancyDeriv_coe`.
- `Papers.«arxiv-2407.18835».tableDiscrepancyLoss`,
  `Papers.«arxiv-2407.18835».klDiv_categoricalMeasure_eq_ofReal_tableDiscrepancyLoss_top`,
  `Papers.«arxiv-2407.18835».tableDiscrepancyLoss_top_eq_neg_logLikelihood`,
  `Papers.«arxiv-2407.18835».tableDiscrepancyLoss_nonneg`,
  `Papers.«arxiv-2407.18835».tableDiscrepancyLoss_eq_zero_iff`,
  `Papers.«arxiv-2407.18835».exists_ne_pair_of_sum_eq_of_ne`.

## Source correspondence

Formalizes `robpolycor.tex` (`arXiv:2407.18835v5`) under standard
Lean axioms: Section 5.1 (`\label{sec:estimator}`, Footnote 4 on line 454, `(eq:loss)` on line 456,
Pearson residual on line 467, `(eq:phifun)` on line 471, ML reduction on lines 463 and 488, and
sign properties on line 479), Section 5.2.1 (piecewise loss and global zero-loss rigidity on lines
511–531, and Kullback–Leibler correspondence in Footnote 5 on line 541), and Appendix A.1 (failure
of second-order differentiability of $\varphi_c$ at finite cutoff $z = c$ on line 1145).
-/

public section

namespace Papers.arxiv_2407_18835

open Filter InformationTheory MeasureTheory Set Topology
open scoped ENNReal NNReal

/-! ### 1. Pearson residual -/

/-- The Pearson residual $f / p - 1$ comparing a cell frequency `f` to a model probability `p`. -/
noncomputable def pearsonResidual (f p : ℝ) : ℝ := f / p - 1

theorem pearsonResidual_def (f p : ℝ) : pearsonResidual f p = f / p - 1 := by rfl

/-- For nonnegative `f` and positive `p`, the Pearson residual lies in `[-1, ∞)`. -/
theorem neg_one_le_pearsonResidual {f p : ℝ} (hf : 0 ≤ f) (hp : 0 < p) :
    -1 ≤ pearsonResidual f p := by rw [pearsonResidual_def]; linarith [div_nonneg hf hp.le]

theorem pearsonResidual_eq_neg_one_iff {f p : ℝ} (hp : 0 < p) :
    pearsonResidual f p = -1 ↔ f = 0 := by
  rw [pearsonResidual_def, sub_eq_neg_self, div_eq_zero_iff, or_iff_left hp.ne']

theorem pearsonResidual_eq_zero_iff {f p : ℝ} (hp : 0 < p) :
    pearsonResidual f p = 0 ↔ f = p := by
  rw [pearsonResidual_def, sub_eq_zero, div_eq_one_iff_eq hp.ne']

@[simp] theorem pearsonResidual_self {p : ℝ} (hp : 0 < p) : pearsonResidual p p = 0 :=
  (pearsonResidual_eq_zero_iff hp).mpr rfl

theorem pearsonResidual_pos_iff {f p : ℝ} (hp : 0 < p) : 0 < pearsonResidual f p ↔ p < f := by
  rw [pearsonResidual_def, sub_pos, one_lt_div hp]

theorem pearsonResidual_neg_iff {f p : ℝ} (hp : 0 < p) : pearsonResidual f p < 0 ↔ f < p := by
  rw [pearsonResidual_def, sub_neg, div_lt_one hp]

@[simp] theorem pearsonResidual_add_one (f p : ℝ) : pearsonResidual f p + 1 = f / p :=
  sub_add_cancel (f / p) 1

theorem pearsonResidual_add_one_mul {f p : ℝ} (hp : 0 < p) :
    (pearsonResidual f p + 1) * p = f := by rw [pearsonResidual_add_one, div_mul_cancel₀ f hp.ne']

theorem pearsonResidual_mul_eq_sub {f p : ℝ} (hp : 0 < p) :
    pearsonResidual f p * p = f - p := by
  rw [pearsonResidual_def, sub_mul, div_mul_cancel₀ f hp.ne', one_mul]

/-! ### 2. Maximum-likelihood and robust discrepancy functions -/

/-- The maximum-likelihood discrepancy function $\varphi^{\mathrm{MLE}}(z) = (z + 1) \log(z + 1)$.
-/
noncomputable def mleDiscrepancy (z : ℝ) : ℝ := (z + 1) * Real.log (z + 1)

theorem mleDiscrepancy_def (z : ℝ) : mleDiscrepancy z = (z + 1) * Real.log (z + 1) := by rfl
@[simp] theorem mleDiscrepancy_neg_one : mleDiscrepancy (-1) = 0 := by simp [mleDiscrepancy]
@[simp] theorem mleDiscrepancy_zero : mleDiscrepancy 0 = 0 := by simp [mleDiscrepancy]

private lemma mleDiscrepancy_sub_self (z : ℝ) : mleDiscrepancy z - z = klFun (z + 1) := by
  rw [mleDiscrepancy_def, klFun_apply]; ring

/-- The one-sided robust discrepancy function $\varphi_c : [-1, \infty) \to \mathbb{R}$ for tuning
constant $c \in [0, \infty]$ (`c : ℝ≥0∞`), equal to $(z + 1) \log(z + 1)$ for $z \le c$ and
continuing linearly with slope $\log(c + 1) + 1$ for $z > c$. -/
noncomputable def discrepancyFun (c : ℝ≥0∞) (z : ℝ) : ℝ :=
  if ENNReal.ofReal z ≤ c then (z + 1) * Real.log (z + 1)
  else (z + 1) * (Real.log (c.toReal + 1) + 1) - c.toReal - 1

theorem discrepancyFun_def (c : ℝ≥0∞) (z : ℝ) :
    discrepancyFun c z =
      if ENNReal.ofReal z ≤ c then (z + 1) * Real.log (z + 1)
      else (z + 1) * (Real.log (c.toReal + 1) + 1) - c.toReal - 1 := by rfl

private lemma ofReal_le_ofReal_iff_of_nonneg {c₀ z : ℝ} (hc₀ : 0 ≤ c₀) :
    ENNReal.ofReal z ≤ ENNReal.ofReal c₀ ↔ z ≤ c₀ := ENNReal.ofReal_le_ofReal_iff hc₀

private lemma ofReal_le_iff_le_toReal {c : ℝ≥0∞} (hc : c ≠ ⊤) {z : ℝ} :
    ENNReal.ofReal z ≤ c ↔ z ≤ c.toReal := by
  conv_lhs => rw [← ENNReal.ofReal_toReal hc]
  exact ofReal_le_ofReal_iff_of_nonneg ENNReal.toReal_nonneg

private lemma lt_ofReal_iff_toReal_lt {c : ℝ≥0∞} {z : ℝ} :
    c < ENNReal.ofReal z ↔ c ≠ ⊤ ∧ c.toReal < z := by
  by_cases hc : c = ⊤ <;> simp [hc, ← not_le, ofReal_le_iff_le_toReal]

private lemma toReal_lt_of_ofReal_lt {c : ℝ≥0∞} (hc : c ≠ ⊤) {z : ℝ}
    (h : ENNReal.ofReal z < c) : z < c.toReal :=
  lt_of_not_ge fun hge ↦ not_lt_of_ge (ENNReal.ofReal_toReal hc ▸ ENNReal.ofReal_le_ofReal hge) h

/-- Setting $c = \top$ ($+\infty$) recovers `mleDiscrepancy` everywhere. -/
@[simp] theorem discrepancyFun_top (z : ℝ) : discrepancyFun ⊤ z = mleDiscrepancy z := by
  simp [discrepancyFun, mleDiscrepancy]

theorem discrepancyFun_of_le {c : ℝ≥0∞} {z : ℝ} (hz : ENNReal.ofReal z ≤ c) :
    discrepancyFun c z = (z + 1) * Real.log (z + 1) := ite_eq_left_iff.mpr fun h ↦ absurd hz h

theorem discrepancyFun_of_gt {c : ℝ≥0∞} {z : ℝ} (hz : c < ENNReal.ofReal z) :
    discrepancyFun c z = (z + 1) * (Real.log (c.toReal + 1) + 1) - c.toReal - 1 :=
  ite_eq_right_iff.mpr fun h ↦ absurd hz (not_lt_of_ge h)

theorem discrepancyFun_coe_of_le {c₀ : ℝ≥0} {z : ℝ} (hz : z ≤ c₀) :
    discrepancyFun c₀ z = (z + 1) * Real.log (z + 1) :=
  discrepancyFun_of_le ((ofReal_le_iff_le_toReal ENNReal.coe_ne_top).mpr (by simpa using hz))

theorem discrepancyFun_coe_of_gt {c₀ : ℝ≥0} {z : ℝ} (hz : (c₀ : ℝ) < z) :
    discrepancyFun c₀ z = (z + 1) * (Real.log (c₀ + 1) + 1) - c₀ - 1 := by
  have hgt : (c₀ : ℝ≥0∞) < ENNReal.ofReal z :=
    lt_ofReal_iff_toReal_lt.mpr ⟨ENNReal.coe_ne_top, by simpa using hz⟩
  simpa [ENNReal.coe_toReal] using discrepancyFun_of_gt hgt

theorem discrepancyFun_of_nonpos {c : ℝ≥0∞} {z : ℝ} (hz : z ≤ 0) :
    discrepancyFun c z = mleDiscrepancy z :=
  discrepancyFun_of_le (by simp [ENNReal.ofReal_of_nonpos hz])

@[simp] theorem discrepancyFun_zero_cutoff_of_pos {z : ℝ} (hz : 0 < z) :
    discrepancyFun 0 z = z := by rw [discrepancyFun_of_gt (ENNReal.ofReal_pos.mpr hz)]; simp

@[simp] theorem discrepancyFun_zero_arg (c : ℝ≥0∞) : discrepancyFun c 0 = 0 := by
  rw [discrepancyFun_of_nonpos le_rfl, mleDiscrepancy_zero]

@[simp] theorem discrepancyFun_neg_one (c : ℝ≥0∞) : discrepancyFun c (-1) = 0 := by
  rw [discrepancyFun_of_nonpos (by norm_num), mleDiscrepancy_neg_one]

/-- For every $c \in [0, \infty]$, `discrepancyFun c` takes strictly negative values on $(-1, 0)$
(attaining $-e^{-1} < 0$ at $z = e^{-1} - 1$). -/
theorem exists_discrepancyFun_neg (c : ℝ≥0∞) :
    ∃ z ∈ Set.Ioo (-1 : ℝ) 0, discrepancyFun c z < 0 := by
  have hexp : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  refine ⟨Real.exp (-1) - 1, ⟨by linarith [Real.exp_pos (-1)], by linarith⟩, ?_⟩
  rw [discrepancyFun_of_nonpos (by linarith), mleDiscrepancy_def]
  have hval : (Real.exp (-1) - 1 + 1) * Real.log (Real.exp (-1) - 1 + 1) = -Real.exp (-1) := by
    simp [Real.log_exp]
  linarith [Real.exp_pos (-1)]

private lemma linearBranch_sub_self (c₀ z : ℝ) :
    (z + 1) * (Real.log (c₀ + 1) + 1) - c₀ - 1 - z =
      klFun (c₀ + 1) + (z - c₀) * Real.log (c₀ + 1) := by rw [klFun_apply]; ring

/-- Global tangent lower bound: $z \le \varphi_c(z)$ for all $z \ge -1$ and $c \in [0, \infty]$. -/
theorem sub_le_discrepancyFun {c : ℝ≥0∞} {z : ℝ} (hz : -1 ≤ z) : z ≤ discrepancyFun c z := by
  by_cases hle : ENNReal.ofReal z ≤ c
  · rw [discrepancyFun_of_le hle, ← mleDiscrepancy_def]
    linarith [mleDiscrepancy_sub_self z, klFun_nonneg (x := z + 1) (by linarith)]
  · obtain ⟨_, hlt⟩ := lt_ofReal_iff_toReal_lt.mp (not_le.mp hle)
    rw [discrepancyFun_of_gt (not_le.mp hle)]
    have hc₀ : 0 ≤ c.toReal := ENNReal.toReal_nonneg
    have hmul : 0 ≤ (z - c.toReal) * Real.log (c.toReal + 1) :=
      mul_nonneg (by linarith) (Real.log_nonneg (by linarith))
    linarith [linearBranch_sub_self c.toReal z, klFun_nonneg (x := c.toReal + 1) (by linarith)]

/-- For $c > 0$ and $z \ge -1$, $\varphi_c(z) = z$ holds iff $z = 0$. -/
theorem discrepancyFun_eq_self_iff_of_pos {c : ℝ≥0∞} (hc : 0 < c) {z : ℝ} (hz : -1 ≤ z) :
    discrepancyFun c z = z ↔ z = 0 := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by simp [h]⟩
  by_cases hle : ENNReal.ofReal z ≤ c
  · rw [discrepancyFun_of_le hle, ← mleDiscrepancy_def] at heq
    have hz1 : z + 1 = 1 :=
      (klFun_eq_zero_iff (by linarith)).mp (by linarith [mleDiscrepancy_sub_self z])
    linarith
  · obtain ⟨hctop, hlt⟩ := lt_ofReal_iff_toReal_lt.mp (not_le.mp hle)
    rw [discrepancyFun_of_gt (not_le.mp hle)] at heq
    have hc_pos : 0 < c.toReal := ENNReal.toReal_pos hc.ne' hctop
    have hmul : 0 < (z - c.toReal) * Real.log (c.toReal + 1) :=
      mul_pos (by linarith) (Real.log_pos (by linarith))
    linarith [linearBranch_sub_self c.toReal z, klFun_nonneg (x := c.toReal + 1) (by linarith)]

/-- At cutoff $c = 0$ and $z \ge -1$, $\varphi_0(z) = z$ iff $z \ge 0$. -/
theorem discrepancyFun_zero_cutoff_eq_self_iff {z : ℝ} (hz : -1 ≤ z) :
    discrepancyFun 0 z = z ↔ 0 ≤ z := by
  refine ⟨fun heq ↦ ?_, fun hz0 ↦ ?_⟩
  · by_contra hneg; push Not at hneg
    rw [discrepancyFun_of_nonpos hneg.le] at heq
    have hz1 : z + 1 = 1 :=
      (klFun_eq_zero_iff (by linarith)).mp (by linarith [mleDiscrepancy_sub_self z])
    linarith
  · rcases hz0.eq_or_lt with rfl | hpos
    · simp
    · exact discrepancyFun_zero_cutoff_of_pos hpos

/-- Complete characterization of $\varphi_c(z) = z$ on $[-1, \infty)$ for $c \in [0, \infty]$:
equality holds iff either $z = 0$ or ($c = 0$ and $z \ge 0$). -/
theorem discrepancyFun_eq_self_iff {c : ℝ≥0∞} {z : ℝ} (hz : -1 ≤ z) :
    discrepancyFun c z = z ↔ z = 0 ∨ (c = 0 ∧ 0 ≤ z) := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [discrepancyFun_zero_cutoff_eq_self_iff hz]
    exact ⟨fun h ↦ Or.inr ⟨rfl, h⟩, fun h ↦ h.elim (fun h0 ↦ le_of_eq h0.symm) And.right⟩
  · rw [discrepancyFun_eq_self_iff_of_pos (pos_iff_ne_zero.mpr hc) hz]; simp [hc]

/-- On $[-1, 0)$, $\varphi_c(z)$ is strictly larger than $z$ for every $c \in [0, \infty]$. -/
theorem lt_discrepancyFun_of_neg (c : ℝ≥0∞) {z : ℝ} (hz : -1 ≤ z) (hneg : z < 0) :
    z < discrepancyFun c z := by
  refine (sub_le_discrepancyFun hz).lt_of_ne fun heq ↦ ?_
  rcases (discrepancyFun_eq_self_iff hz).mp heq.symm with rfl | ⟨_, hnonneg⟩ <;> linarith

/-! ### 3. Regularity, convexity, and finite-cutoff knot non-smoothness -/

/-- `discrepancyFun c` is continuous on all of `ℝ`. -/
@[fun_prop] theorem continuous_discrepancyFun (c : ℝ≥0∞) : Continuous (discrepancyFun c) := by
  have hmle_cont : Continuous fun z : ℝ ↦ (z + 1) * Real.log (z + 1) :=
    Real.continuous_mul_log.comp (continuous_id.add continuous_const)
  by_cases hc : c = ⊤
  · subst hc
    rwa [show discrepancyFun ⊤ = fun z : ℝ ↦ (z + 1) * Real.log (z + 1) from
      funext fun z ↦ by rw [discrepancyFun_top, mleDiscrepancy_def]]
  · rw [show discrepancyFun c = fun z : ℝ ↦ if z ≤ c.toReal then (z + 1) * Real.log (z + 1)
        else (z + 1) * (Real.log (c.toReal + 1) + 1) - c.toReal - 1 from
      funext fun z ↦ by simp [discrepancyFun_def, ofReal_le_iff_le_toReal hc]]
    refine Continuous.if_le hmle_cont (by fun_prop) continuous_id continuous_const fun z hz ↦ ?_
    subst hz; ring

/-- `discrepancyFun c` is continuous on `[-1, ∞)`. -/
theorem continuousOn_discrepancyFun (c : ℝ≥0∞) :
    ContinuousOn (discrepancyFun c) (Set.Ici (-1)) := (continuous_discrepancyFun c).continuousOn

/-- First derivative $\varphi_c'(z)$ on $(-1, \infty)$, equal to $\log(z + 1) + 1$ for $z \le c$
and $\log(c + 1) + 1$ for $z > c$. -/
noncomputable def discrepancyDeriv (c : ℝ≥0∞) (z : ℝ) : ℝ :=
  if ENNReal.ofReal z ≤ c then Real.log (z + 1) + 1 else Real.log (c.toReal + 1) + 1

theorem discrepancyDeriv_def (c : ℝ≥0∞) (z : ℝ) :
    discrepancyDeriv c z =
      if ENNReal.ofReal z ≤ c then Real.log (z + 1) + 1
      else Real.log (c.toReal + 1) + 1 := by rfl

@[simp] theorem discrepancyDeriv_top (z : ℝ) : discrepancyDeriv ⊤ z = Real.log (z + 1) + 1 := by
  simp [discrepancyDeriv]

private lemma discrepancyDeriv_eq_min {c : ℝ≥0∞} (hc : c ≠ ⊤) (z : ℝ) :
    discrepancyDeriv c z = Real.log (min z c.toReal + 1) + 1 := by
  simp only [discrepancyDeriv_def, ofReal_le_iff_le_toReal hc]
  rcases le_total z c.toReal with hle | hge
  · simp [hle]
  · by_cases heq : z = c.toReal
    · simp [heq]
    · simp [not_le.mpr (hge.lt_of_ne' heq), min_eq_right hge]

/-- `discrepancyDeriv c` is continuous on $(-1, \infty)$ for all $c \in [0, \infty]$. -/
theorem continuousOn_discrepancyDeriv (c : ℝ≥0∞) :
    ContinuousOn (discrepancyDeriv c) (Set.Ioi (-1)) := by
  intro z hz; rw [Set.mem_Ioi] at hz; refine ContinuousAt.continuousWithinAt ?_
  by_cases hc : c = ⊤
  · subst hc; rw [funext discrepancyDeriv_top]
    exact (((continuous_id.add continuous_const).continuousAt).log
      (by dsimp; linarith)).add continuousAt_const
  · rw [funext (discrepancyDeriv_eq_min hc)]
    have hmin : -1 < min z c.toReal := lt_min hz (by linarith [ENNReal.toReal_nonneg (a := c)])
    exact ((((continuous_id.min continuous_const).add continuous_const).continuousAt).log
      (by linarith : min z c.toReal + 1 ≠ 0)).add continuousAt_const

private lemma monotoneOn_discrepancyDeriv (c : ℝ≥0∞) :
    MonotoneOn (discrepancyDeriv c) (Set.Ioi (-1)) := by
  intro x hx y hy hxy; rw [Set.mem_Ioi] at hx hy
  by_cases hc : c = ⊤
  · subst hc; simp only [discrepancyDeriv_top, add_le_add_iff_right]
    exact Real.log_le_log (by linarith) (by linarith)
  · rw [discrepancyDeriv_eq_min hc x, discrepancyDeriv_eq_min hc y]
    have hmin : -1 < min x c.toReal := lt_min hx (by linarith [ENNReal.toReal_nonneg (a := c)])
    exact add_le_add_left (Real.log_le_log (by linarith)
      (add_le_add_left (min_le_min_right c.toReal hxy) 1)) 1

private lemma hasDerivAt_mleDiscrepancy {z : ℝ} (hz : -1 < z) :
    HasDerivAt mleDiscrepancy (Real.log (z + 1) + 1) z := by
  rw [funext mleDiscrepancy_def]
  simpa [Function.comp_def] using
    (Real.hasDerivAt_mul_log (by linarith : z + 1 ≠ 0)).comp z ((hasDerivAt_id' z).add_const 1)

private lemma hasDerivAt_linearBranch (c₀ z : ℝ) :
    HasDerivAt (fun w : ℝ ↦ (w + 1) * (Real.log (c₀ + 1) + 1) - c₀ - 1)
      (Real.log (c₀ + 1) + 1) z := by
  simpa using ((((hasDerivAt_id' z).add_const 1).mul_const
    (Real.log (c₀ + 1) + 1)).sub_const c₀).sub_const 1

/-- `discrepancyFun c` is differentiable on $(-1, \infty)$ with continuous derivative
`discrepancyDeriv c`, including across any finite cutoff knot $z = c$. -/
theorem hasDerivAt_discrepancyFun (c : ℝ≥0∞) {z : ℝ} (hz : -1 < z) :
    HasDerivAt (discrepancyFun c) (discrepancyDeriv c z) z := by
  by_cases hc : c = ⊤
  · subst hc; rw [funext discrepancyFun_top, discrepancyDeriv_top]
    exact hasDerivAt_mleDiscrepancy hz
  · rcases lt_trichotomy z c.toReal with hlt | rfl | hgt
    · have hle : ENNReal.ofReal z ≤ c := (ofReal_le_iff_le_toReal hc).mpr hlt.le
      rw [discrepancyDeriv_def, ite_eq_left_iff.mpr fun h ↦ absurd hle h]
      refine (hasDerivAt_mleDiscrepancy hz).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hlt] with w hw
      exact discrepancyFun_of_le ((ofReal_le_iff_le_toReal hc).mpr hw.le)
    · have hle : ENNReal.ofReal c.toReal ≤ c := (ofReal_le_iff_le_toReal hc).mpr le_rfl
      rw [discrepancyDeriv_def, ite_eq_left_iff.mpr fun h ↦ absurd hle h]
      have hleft := (hasDerivAt_mleDiscrepancy hz).hasDerivWithinAt.congr (s := Set.Iic c.toReal)
        (fun w hw ↦ discrepancyFun_of_le ((ofReal_le_iff_le_toReal hc).mpr hw))
        (discrepancyFun_of_le hle)
      have hright : HasDerivWithinAt (discrepancyFun c) (Real.log (c.toReal + 1) + 1)
          (Set.Ici c.toReal) c.toReal := by
        refine (hasDerivAt_linearBranch c.toReal c.toReal).hasDerivWithinAt.congr
          (fun w hw ↦ ?_) (by rw [discrepancyFun_of_le hle]; ring)
        rcases hw.eq_or_lt with rfl | hwlt
        · rw [discrepancyFun_of_le hle]; ring
        · exact discrepancyFun_of_gt (lt_ofReal_iff_toReal_lt.mpr ⟨hc, hwlt⟩)
      exact (hleft.union hright).hasDerivAt (by simp [Set.Iic_union_Ici])
    · have hgt' : c < ENNReal.ofReal z := lt_ofReal_iff_toReal_lt.mpr ⟨hc, hgt⟩
      rw [discrepancyDeriv_def, ite_eq_right_iff.mpr fun h ↦ absurd hgt' (not_lt_of_ge h)]
      refine (hasDerivAt_linearBranch c.toReal z).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hgt] with w hw
      exact discrepancyFun_of_gt (lt_ofReal_iff_toReal_lt.mpr ⟨hc, hw⟩)

/-- `discrepancyFun c` is convex on `[-1, ∞)` for every $c \in [0, \infty]$. -/
theorem convexOn_discrepancyFun (c : ℝ≥0∞) : ConvexOn ℝ (Set.Ici (-1)) (discrepancyFun c) := by
  refine MonotoneOn.convexOn_of_deriv (convex_Ici (-1)) (continuousOn_discrepancyFun c) ?_ ?_
  · rw [interior_Ici]
    exact fun z hz ↦ (hasDerivAt_discrepancyFun c hz).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    exact (monotoneOn_discrepancyDeriv c).congr fun z hz ↦
      (hasDerivAt_discrepancyFun c hz).deriv.symm

/-- Left derivative of `discrepancyDeriv c₀` at finite cutoff `c₀ : ℝ≥0` equals `(c₀ + 1)⁻¹ > 0`.
-/
theorem hasDerivWithinAt_discrepancyDeriv_Iic (c₀ : ℝ≥0) :
    HasDerivWithinAt (discrepancyDeriv c₀) (((c₀ : ℝ) + 1)⁻¹) (Set.Iic (c₀ : ℝ)) (c₀ : ℝ) := by
  have hlog0 : HasDerivAt (fun w : ℝ ↦ Real.log (w + 1)) (((c₀ : ℝ) + 1)⁻¹) (c₀ : ℝ) := by
    simpa using ((hasDerivAt_id' (c₀ : ℝ)).add_const 1).log (by positivity : (c₀ : ℝ) + 1 ≠ 0)
  have hle0 : ENNReal.ofReal (c₀ : ℝ) ≤ (c₀ : ℝ≥0∞) := by simp
  refine (hlog0.add_const 1).hasDerivWithinAt.congr
    (fun w hw ↦ ?_) (ite_eq_left_iff.mpr fun h ↦ absurd hle0 h)
  have hle := (ofReal_le_iff_le_toReal ENNReal.coe_ne_top (c := c₀)).mpr (by simpa using hw)
  exact ite_eq_left_iff.mpr fun h ↦ absurd hle h

/-- Right derivative of `discrepancyDeriv c₀` at finite cutoff `c₀ : ℝ≥0` equals `0`. -/
theorem hasDerivWithinAt_discrepancyDeriv_Ici (c₀ : ℝ≥0) :
    HasDerivWithinAt (discrepancyDeriv c₀) 0 (Set.Ici (c₀ : ℝ)) (c₀ : ℝ) := by
  refine (hasDerivAt_const (c₀ : ℝ) (Real.log ((c₀ : ℝ) + 1) + 1)).hasDerivWithinAt.congr
    (fun w hw ↦ ?_) (by rw [discrepancyDeriv_eq_min ENNReal.coe_ne_top]; simp [ENNReal.coe_toReal])
  rw [discrepancyDeriv_eq_min ENNReal.coe_ne_top]; simp [ENNReal.coe_toReal, min_eq_right hw]

/-- Failure of second-order differentiability at any finite cutoff $z = c_0$: `discrepancyDeriv c₀`
has left derivative $(c_0 + 1)^{-1} > 0$ and right derivative $0$, so it is not differentiable at
`c₀`. -/
theorem not_differentiableAt_discrepancyDeriv_coe (c₀ : ℝ≥0) :
    ¬ DifferentiableAt ℝ (discrepancyDeriv (c₀ : ℝ≥0)) (c₀ : ℝ) := by
  intro hd
  have hleft := ((hasDerivWithinAt_discrepancyDeriv_Iic c₀).mono
    Set.Iio_subset_Iic_self).derivWithin (uniqueDiffWithinAt_Iio (c₀ : ℝ))
  have hright := ((hasDerivWithinAt_discrepancyDeriv_Ici c₀).mono
    Set.Ioi_subset_Ici_self).derivWithin (uniqueDiffWithinAt_Ioi (c₀ : ℝ))
  have hd_left := (hd.hasDerivAt.hasDerivWithinAt (s := Set.Iio (c₀ : ℝ))).derivWithin
    (uniqueDiffWithinAt_Iio (c₀ : ℝ))
  have hd_right := (hd.hasDerivAt.hasDerivWithinAt (s := Set.Ioi (c₀ : ℝ))).derivWithin
    (uniqueDiffWithinAt_Ioi (c₀ : ℝ))
  linarith [inv_pos.mpr (by positivity : (0 : ℝ) < (c₀ : ℝ) + 1)]

/-- Second derivative on the lower open branch `ENNReal.ofReal z < c`: `discrepancyDeriv c` has
derivative `(z + 1)⁻¹`. -/
theorem hasDerivAt_discrepancyDeriv_of_lt {c : ℝ≥0∞} {z : ℝ} (hz : -1 < z)
    (hzc : ENNReal.ofReal z < c) : HasDerivAt (discrepancyDeriv c) (z + 1)⁻¹ z := by
  have hlog0 : HasDerivAt (fun w : ℝ ↦ Real.log (w + 1)) (z + 1)⁻¹ z := by
    simpa using ((hasDerivAt_id' z).add_const 1).log (by linarith : z + 1 ≠ 0)
  by_cases hc : c = ⊤
  · subst hc; rw [funext discrepancyDeriv_top]; exact hlog0.add_const 1
  · refine (hlog0.add_const 1).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds (toReal_lt_of_ofReal_lt hc hzc)] with w hw
    have hle : ENNReal.ofReal w ≤ c := (ofReal_le_iff_le_toReal hc).mpr hw.le
    exact ite_eq_left_iff.mpr fun h ↦ absurd hle h

/-- Second derivative on the upper open branch `c < ENNReal.ofReal z`: `discrepancyDeriv c` is
locally constant with derivative `0`. -/
theorem hasDerivAt_discrepancyDeriv_of_gt {c : ℝ≥0∞} {z : ℝ} (hzc : c < ENNReal.ofReal z) :
    HasDerivAt (discrepancyDeriv c) 0 z := by
  obtain ⟨hc, hgt⟩ := lt_ofReal_iff_toReal_lt.mp hzc
  refine (hasDerivAt_const z (Real.log (c.toReal + 1) + 1)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hgt] with w hw
  have hgt' : c < ENNReal.ofReal w := lt_ofReal_iff_toReal_lt.mpr ⟨hc, hw⟩
  exact ite_eq_right_iff.mpr fun h ↦ absurd hgt' (not_lt_of_ge h)

/-- Local `C²` smoothness of `discrepancyFun c` at every `z > -1` with `ENNReal.ofReal z ≠ c`. -/
theorem contDiffAt_two_discrepancyFun {c : ℝ≥0∞} {z : ℝ} (hz : -1 < z)
    (hzc : ENNReal.ofReal z ≠ c) : ContDiffAt ℝ 2 (discrepancyFun c) z := by
  rcases hzc.lt_or_gt with hlt | hgt
  · have h1 : ContDiffAt ℝ 2 (fun w : ℝ ↦ w + 1) z := contDiffAt_id.add contDiffAt_const
    by_cases hc : c = ⊤
    · subst hc
      simpa [show discrepancyFun ⊤ = fun w : ℝ ↦ (w + 1) * Real.log (w + 1) from
        funext fun w ↦ by rw [discrepancyFun_top, mleDiscrepancy_def]] using
        h1.mul (h1.log (by linarith))
    · refine (h1.mul (h1.log (by linarith))).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds (toReal_lt_of_ofReal_lt hc hlt)] with w hw
      exact discrepancyFun_of_le ((ofReal_le_iff_le_toReal hc).mpr hw.le)
  · obtain ⟨hc, hgt_real⟩ := lt_ofReal_iff_toReal_lt.mp hgt
    have hlin : ContDiffAt ℝ 2
        (fun w : ℝ ↦ (w + 1) * (Real.log (c.toReal + 1) + 1) - c.toReal - 1) z :=
      (((contDiffAt_id.add contDiffAt_const).mul contDiffAt_const).sub contDiffAt_const).sub
        contDiffAt_const
    refine hlin.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt_real] with w hw
    exact discrepancyFun_of_gt (lt_ofReal_iff_toReal_lt.mpr ⟨hc, hw⟩)

/-! ### 4. Contingency-table discrepancy loss -/

/-- The finite contingency-table discrepancy loss
$L_c(p, f) = \sum_i \varphi_c(f_i / p_i - 1) p_i$ over a finite cell index type `ι`. -/
noncomputable def tableDiscrepancyLoss {ι : Type*} [Fintype ι] (c : ℝ≥0∞) (p f : ι → ℝ) : ℝ :=
  ∑ i : ι, discrepancyFun c (pearsonResidual (f i) (p i)) * p i

theorem tableDiscrepancyLoss_def {ι : Type*} [Fintype ι] (c : ℝ≥0∞) (p f : ι → ℝ) :
    tableDiscrepancyLoss c p f =
      ∑ i : ι, discrepancyFun c (pearsonResidual (f i) (p i)) * p i := by rfl

/-- Single-cell piecewise expansion of $\varphi_c(f / p - 1) p$ for `p > 0`. -/
theorem discrepancyFun_pearsonResidual_mul {c : ℝ≥0∞} {f p : ℝ} (hp : 0 < p) :
    discrepancyFun c (pearsonResidual f p) * p =
      if ENNReal.ofReal (pearsonResidual f p) ≤ c then f * Real.log (f / p)
      else f * (Real.log (c.toReal + 1) + 1) - p * (c.toReal + 1) := by
  by_cases hle : ENNReal.ofReal (pearsonResidual f p) ≤ c
  · rw [discrepancyFun_of_le hle, ite_eq_left_iff.mpr fun h ↦ absurd hle h,
      pearsonResidual_add_one]
    have hcancel : f / p * Real.log (f / p) * p = (f / p * p) * Real.log (f / p) := by ring
    rw [hcancel, div_mul_cancel₀ f hp.ne']
  · have hgt : c < ENNReal.ofReal (pearsonResidual f p) := not_le.mp hle
    rw [discrepancyFun_of_gt hgt, ite_eq_right_iff.mpr fun h ↦ absurd hgt (not_lt_of_ge h)]
    have hlin : ((pearsonResidual f p + 1) * (Real.log (c.toReal + 1) + 1) - c.toReal - 1) * p =
        ((pearsonResidual f p + 1) * p) * (Real.log (c.toReal + 1) + 1) - p * (c.toReal + 1) := by
      ring
    rw [hlin, pearsonResidual_add_one_mul hp]

/-- Piecewise sum decomposition of `tableDiscrepancyLoss c p f` across cells inside vs. above `c`.
-/
theorem tableDiscrepancyLoss_eq_sum_pieces {ι : Type*} [Fintype ι] (c : ℝ≥0∞) {p f : ι → ℝ}
    (hp : ∀ i, 0 < p i) :
    tableDiscrepancyLoss c p f =
      ∑ i : ι, if ENNReal.ofReal (pearsonResidual (f i) (p i)) ≤ c then f i * Real.log (f i / p i)
      else f i * (Real.log (c.toReal + 1) + 1) - p i * (c.toReal + 1) := by
  rw [tableDiscrepancyLoss_def]
  exact Finset.sum_congr rfl fun i _ ↦ discrepancyFun_pearsonResidual_mul (hp i)

/-- Joint continuity of `(p, f) ↦ tableDiscrepancyLoss c p f` whenever `∀ i, 0 < p i`. -/
theorem continuousAt_tableDiscrepancyLoss {ι : Type*} [Fintype ι] (c : ℝ≥0∞) {p f : ι → ℝ}
    (hp : ∀ i, 0 < p i) :
    ContinuousAt (fun q : (ι → ℝ) × (ι → ℝ) ↦ tableDiscrepancyLoss c q.1 q.2) (p, f) := by
  have hterm : ∀ i : ι, ContinuousAt
      (fun q : (ι → ℝ) × (ι → ℝ) ↦ discrepancyFun c (pearsonResidual (q.2 i) (q.1 i)) * q.1 i)
      (p, f) := fun i ↦ by
    have hp_at := (((continuous_apply i).comp continuous_fst).continuousAt (x := (p, f)))
    have hf_at := (((continuous_apply i).comp continuous_snd).continuousAt (x := (p, f)))
    have hpr : ContinuousAt (fun q : (ι → ℝ) × (ι → ℝ) ↦ pearsonResidual (q.2 i) (q.1 i))
        (p, f) := by
      rw [ContinuousAt, pearsonResidual_def]
      exact ((hf_at.tendsto.div hp_at.tendsto (hp i).ne').sub tendsto_const_nhds).congr
        fun _ ↦ (pearsonResidual_def _ _).symm
    exact ((continuous_discrepancyFun c).continuousAt.comp hpr).tendsto.mul hp_at.tendsto
  suffices ∀ s : Finset ι, ContinuousAt (fun q : (ι → ℝ) × (ι → ℝ) ↦
      ∑ i ∈ s, discrepancyFun c (pearsonResidual (q.2 i) (q.1 i)) * q.1 i) (p, f) from
    (this Finset.univ).congr (Eventually.of_forall fun _ ↦ (tableDiscrepancyLoss_def _ _ _).symm)
  intro s; induction s using Finset.cons_induction with
  | empty => simp [ContinuousAt]
  | cons i s hi ih =>
      rw [ContinuousAt]; simpa only [Finset.sum_cons hi] using (hterm i).tendsto.add ih.tendsto

/-- Uniform continuity of `tableDiscrepancyLoss c` on the compact box
`{p | ∀ i, δ ≤ p i ∧ p i ≤ 1} ×ˢ {f | ∀ i, 0 ≤ f i ∧ f i ≤ 1}` for any `δ > 0`. -/
theorem uniformContinuousOn_tableDiscrepancyLoss_box {ι : Type*} [Fintype ι] (c : ℝ≥0∞)
    {δ : ℝ} (hδ : 0 < δ) :
    UniformContinuousOn (fun q : (ι → ℝ) × (ι → ℝ) ↦ tableDiscrepancyLoss c q.1 q.2)
      ({p : ι → ℝ | ∀ i, δ ≤ p i ∧ p i ≤ 1} ×ˢ {f : ι → ℝ | ∀ i, 0 ≤ f i ∧ f i ≤ 1}) := by
  have hK : IsCompact {p : ι → ℝ | ∀ i, δ ≤ p i ∧ p i ≤ 1} := by
    convert isCompact_univ_pi fun _ : ι ↦ isCompact_Icc (a := δ) (b := 1) using 1
    ext p; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Icc]
  have hF : IsCompact {f : ι → ℝ | ∀ i, 0 ≤ f i ∧ f i ≤ 1} := by
    convert isCompact_univ_pi fun _ : ι ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1) using 1
    ext f; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Icc]
  exact (hK.prod hF).uniformContinuousOn_of_continuous fun q hq ↦
    (continuousAt_tableDiscrepancyLoss c fun i ↦ hδ.trans_le (hq.1 i).1).continuousWithinAt

/-! ### 5. MLE, Kullback–Leibler divergence, and multinomial log-likelihood at `c = ⊤` -/

/-- At $c = \top$, `tableDiscrepancyLoss ⊤ p f` reduces to $\sum_i f_i \log(f_i / p_i)$. -/
theorem tableDiscrepancyLoss_top {ι : Type*} [Fintype ι] {p f : ι → ℝ} (hp : ∀ i, 0 < p i) :
    tableDiscrepancyLoss ⊤ p f = ∑ i : ι, f i * Real.log (f i / p i) := by
  simp [tableDiscrepancyLoss_eq_sum_pieces ⊤ hp]

/-- For probability vectors `f, p : Convexity.StdSimplex ℝ≥0 ι` with strictly positive `p`,
`klDiv (categoricalMeasure f) (categoricalMeasure p)` equals `ENNReal.ofReal` of
`tableDiscrepancyLoss ⊤`. -/
theorem klDiv_categoricalMeasure_eq_ofReal_tableDiscrepancyLoss_top {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (p f : Convexity.StdSimplex ℝ≥0 ι) (hp : ∀ i, 0 < p.weights i) :
    klDiv (TauCeti.Probability.categoricalMeasure f)
        (TauCeti.Probability.categoricalMeasure p) =
      ENNReal.ofReal (tableDiscrepancyLoss ⊤
        (fun i ↦ (p.weights i : ℝ)) (fun i ↦ (f.weights i : ℝ))) := by
  have hne : ∀ i : ι, TauCeti.Probability.categoricalMeasure p {i} ≠ 0 := fun i ↦ by
    rw [TauCeti.Probability.categoricalMeasure_singleton]
    exact ENNReal.coe_ne_zero.mpr (hp i).ne'
  rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hne,
    tableDiscrepancyLoss_top (fun i ↦ NNReal.coe_pos.mpr (hp i))]
  simp [TauCeti.Probability.categoricalMeasure_real_singleton]

/-- Affine identity linking `tableDiscrepancyLoss ⊤ p f` for empirical frequencies
`f i = N i / ∑ j, N j` (`∑ j, N j ≥ 1`) to the scaled negative multinomial log-likelihood. -/
theorem tableDiscrepancyLoss_top_eq_neg_logLikelihood {ι : Type*} [Fintype ι] {p : ι → ℝ}
    (hp : ∀ i, 0 < p i) (N : ι → ℕ) (hn : 1 ≤ ∑ i : ι, N i) :
    let n : ℝ := ∑ j : ι, (N j : ℝ)
    let f : ι → ℝ := fun i ↦ (N i : ℝ) / n
    tableDiscrepancyLoss ⊤ p f =
      (∑ i : ι, f i * Real.log (f i)) - n⁻¹ * ∑ i : ι, (N i : ℝ) * Real.log (p i) := by
  intro n f
  have hn_pos : 0 < n := by
    change (0 : ℝ) < ∑ j : ι, (N j : ℝ)
    exact_mod_cast Nat.pos_of_ne_zero (by omega : ∑ j : ι, N j ≠ 0)
  rw [tableDiscrepancyLoss_top hp, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hNi : N i = 0
  · simp [f, hNi]
  · have hNi_pos : 0 < (N i : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hNi)
    rw [Real.log_div (div_ne_zero hNi_pos.ne' hn_pos.ne') (hp i).ne']; dsimp [f]; ring

/-- Minimizing `p ↦ tableDiscrepancyLoss ⊤ p f` over a model family `S` of positive probability
vectors is equivalent to maximizing the multinomial log-likelihood `p ↦ ∑ i, N i * log (p i)`. -/
theorem isMinOn_tableDiscrepancyLoss_top_iff_isMaxOn_logLikelihood {ι : Type*} [Fintype ι]
    {S : Set (ι → ℝ)} (hS : ∀ p ∈ S, ∀ i, 0 < p i) {p₀ : ι → ℝ} (hp₀ : p₀ ∈ S)
    (N : ι → ℕ) (hn : 1 ≤ ∑ i : ι, N i) :
    IsMinOn (fun p ↦ tableDiscrepancyLoss ⊤ p (fun i ↦ (N i : ℝ) / ∑ j : ι, (N j : ℝ))) S p₀ ↔
      IsMaxOn (fun p ↦ ∑ i : ι, (N i : ℝ) * Real.log (p i)) S p₀ := by
  have hn_pos : (0 : ℝ) < ∑ j : ι, (N j : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (by omega : ∑ j : ι, N j ≠ 0)
  have hinv_pos : 0 < (∑ j : ι, (N j : ℝ))⁻¹ := inv_pos.mpr hn_pos
  simp only [IsMinOn, IsMaxOn, IsMinFilter, IsMaxFilter, eventually_principal]
  refine forall₂_congr fun p hp ↦ ?_
  rw [tableDiscrepancyLoss_top_eq_neg_logLikelihood (hS p₀ hp₀) N hn,
    tableDiscrepancyLoss_top_eq_neg_logLikelihood (hS p hp) N hn]
  exact ⟨fun h ↦ (mul_le_mul_iff_right₀ hinv_pos).mp (by linarith),
    fun h ↦ by linarith [(mul_le_mul_iff_right₀ hinv_pos).mpr h]⟩

/-! ### 6. Global nonnegativity, Fisher-consistency rigidity, and two-cell disagreement -/

/-- Exact decomposition subtracting the weighted Pearson residual sum `(∑ i, f i) - (∑ i, p i)`. -/
theorem tableDiscrepancyLoss_eq_sum_sub_pearsonResidual {ι : Type*} [Fintype ι] (c : ℝ≥0∞)
    {p f : ι → ℝ} (hp : ∀ i, 0 < p i) :
    tableDiscrepancyLoss c p f =
      (∑ i : ι,
          (discrepancyFun c (pearsonResidual (f i) (p i)) - pearsonResidual (f i) (p i)) * p i) +
        (∑ i : ι, f i) - ∑ i : ι, p i := by
  have hsub : ∑ i : ι, pearsonResidual (f i) (p i) * p i = (∑ i : ι, f i) - ∑ i : ι, p i := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ pearsonResidual_mul_eq_sub (hp i)
  calc
    tableDiscrepancyLoss c p f
      = ∑ i : ι, ((discrepancyFun c (pearsonResidual (f i) (p i)) -
          pearsonResidual (f i) (p i)) * p i + pearsonResidual (f i) (p i) * p i) := by
        rw [tableDiscrepancyLoss_def]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = (∑ i : ι, (discrepancyFun c (pearsonResidual (f i) (p i)) -
          pearsonResidual (f i) (p i)) * p i) + (∑ i : ι, f i) - ∑ i : ι, p i := by
        rw [Finset.sum_add_distrib, hsub, add_sub_assoc]

/-- Global nonnegativity $L_c(p, f) \ge 0$ for all probability vectors `p > 0`, `f ≥ 0` summing to
`1` and all $c \in [0, \infty]$. -/
theorem tableDiscrepancyLoss_nonneg {ι : Type*} [Fintype ι] (c : ℝ≥0∞) {p f : ι → ℝ}
    (hp : ∀ i, 0 < p i) (hf : ∀ i, 0 ≤ f i)
    (hp_sum : ∑ i : ι, p i = 1) (hf_sum : ∑ i : ι, f i = 1) :
    0 ≤ tableDiscrepancyLoss c p f := by
  rw [tableDiscrepancyLoss_eq_sum_sub_pearsonResidual c hp, hf_sum, hp_sum, add_sub_cancel_right]
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg ?_ (hp i).le
  linarith [sub_le_discrepancyFun (c := c) (neg_one_le_pearsonResidual (hf i) (hp i))]

/-- Real-valued `(klDiv (categoricalMeasure f) (categoricalMeasure p)).toReal` coincides with
`tableDiscrepancyLoss ⊤`. -/
theorem toReal_klDiv_categoricalMeasure_eq_tableDiscrepancyLoss_top {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (p f : Convexity.StdSimplex ℝ≥0 ι) (hp : ∀ i, 0 < p.weights i) :
    (klDiv (TauCeti.Probability.categoricalMeasure f)
        (TauCeti.Probability.categoricalMeasure p)).toReal =
      tableDiscrepancyLoss ⊤ (fun i ↦ (p.weights i : ℝ)) (fun i ↦ (f.weights i : ℝ)) := by
  rw [klDiv_categoricalMeasure_eq_ofReal_tableDiscrepancyLoss_top p f hp]
  refine ENNReal.toReal_ofReal (tableDiscrepancyLoss_nonneg ⊤
    (fun i ↦ NNReal.coe_pos.mpr (hp i)) (fun i ↦ NNReal.coe_nonneg _) ?_ ?_)
  · exact_mod_cast p.total_of_fintype
  · exact_mod_cast f.total_of_fintype

/-- Self-discrepancy vanishes identically whenever `∀ i, 0 < p i`. -/
@[simp] theorem tableDiscrepancyLoss_self {ι : Type*} [Fintype ι] (c : ℝ≥0∞) {p : ι → ℝ}
    (hp : ∀ i, 0 < p i) : tableDiscrepancyLoss c p p = 0 := by
  rw [tableDiscrepancyLoss_def]
  exact Finset.sum_eq_zero fun i _ ↦ by simp [pearsonResidual_self (hp i)]

/-- Global zero-loss simplex rigidity: for EVERY tuning constant $c \in [0, \infty]$ (including
$c = 0$ and $c = \top$), if `p > 0` and `f ≥ 0` both sum to `1`, then
`tableDiscrepancyLoss c p f = 0` holds if and only if `f = p`. -/
theorem tableDiscrepancyLoss_eq_zero_iff {ι : Type*} [Fintype ι] (c : ℝ≥0∞) {p f : ι → ℝ}
    (hp : ∀ i, 0 < p i) (hf : ∀ i, 0 ≤ f i)
    (hp_sum : ∑ i : ι, p i = 1) (hf_sum : ∑ i : ι, f i = 1) :
    tableDiscrepancyLoss c p f = 0 ↔ f = p := by
  refine ⟨fun hzero ↦ ?_, ?_⟩
  · rw [tableDiscrepancyLoss_eq_sum_sub_pearsonResidual c hp, hf_sum, hp_sum,
      add_sub_cancel_right] at hzero
    have hnonneg : ∀ i ∈ (Finset.univ : Finset ι),
        0 ≤ (discrepancyFun c (pearsonResidual (f i) (p i)) -
          pearsonResidual (f i) (p i)) * p i := fun i _ ↦ by
      refine mul_nonneg ?_ (hp i).le
      linarith [sub_le_discrepancyFun (c := c) (neg_one_le_pearsonResidual (hf i) (hp i))]
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hzero
    have hle : ∀ i ∈ (Finset.univ : Finset ι), p i ≤ f i := fun i hi ↦ by
      have hsub : discrepancyFun c (pearsonResidual (f i) (p i)) = pearsonResidual (f i) (p i) := by
        rcases mul_eq_zero.mp (hall i hi) with h0 | hp0
        · linarith
        · exact absurd hp0 (hp i).ne'
      have hz := neg_one_le_pearsonResidual (hf i) (hp i)
      have hz_nonneg : 0 ≤ pearsonResidual (f i) (p i) := by
        by_contra hneg; push Not at hneg
        exact (lt_discrepancyFun_of_neg c hz hneg).ne' hsub
      rwa [pearsonResidual_def, sub_nonneg, one_le_div (hp i)] at hz_nonneg
    have heq := (Finset.sum_eq_sum_iff_of_le hle).mp (hp_sum.trans hf_sum.symm)
    exact funext fun i ↦ (heq i (Finset.mem_univ i)).symm
  · rintro rfl; exact tableDiscrepancyLoss_self c hp

/-- Two-cell opposite-sign disagreement: if `∑ i, f i = ∑ i, p i` and `f ≠ p`, then there exist
`i ≠ j` with `f i < p i` and `p j < f j`. -/
theorem exists_ne_pair_of_sum_eq_of_ne {ι : Type*} [Fintype ι] {f p : ι → ℝ}
    (hsum : ∑ i : ι, f i = ∑ i : ι, p i) (hne : f ≠ p) :
    ∃ i j : ι, i ≠ j ∧ f i < p i ∧ p j < f j := by
  have hex_lt : ∃ i : ι, f i < p i := by
    by_contra hall; push Not at hall
    have heq := (Finset.sum_eq_sum_iff_of_le (fun i _ ↦ hall i)).mp hsum.symm
    exact hne (funext fun i ↦ (heq i (Finset.mem_univ i)).symm)
  have hex_gt : ∃ j : ι, p j < f j := by
    by_contra hall; push Not at hall
    have heq := (Finset.sum_eq_sum_iff_of_le (fun j _ ↦ hall j)).mp hsum
    exact hne (funext fun j ↦ heq j (Finset.mem_univ j))
  obtain ⟨i, hi⟩ := hex_lt; obtain ⟨j, hj⟩ := hex_gt
  exact ⟨i, j, fun hij ↦ lt_asymm hi (hij ▸ hj), hi, hj⟩

end Papers.arxiv_2407_18835
