module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Sanz, Rafael Bravo de la Parra, Marcos
   Marvá, Eva Sánchez, "Non-linear population discrete models with two time scales: re-scaling
   of part of the slow process", arXiv:2402.04803, https://arxiv.org/abs/2402.04803, DOI:
   https://doi.org/10.1186/s13662-019-2303-1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Interval.Set.Basic
public import Papers.arxiv_2402_04803.ThreeStageDefs

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Fast Dispersal Effects and Slow- vs Fast-Survival Comparisons

Formalization of Sections 4.1 and 4.2 (`\label{sec41}`, lines 1292–1716) of
Sanz, Bravo de la Parra, Marvá, and Sánchez, *Non-linear population discrete models with two time
scales: re-scaling of part of the slow process* (`arXiv:2402.04803v1`, DOI
`10.1186/s13662-019-2303-1`), together with concrete intended-domain parameter instantiations from
Figures 2, 3, and 10.

## Main declarations

- `Papers.arxiv_2402_04803.slowR0_eq_fastR0_of_homogeneous_survival`,
  `Papers.arxiv_2402_04803.r0_eq_of_homogeneous_survival_fecundity`,
  `Papers.arxiv_2402_04803.aBarMinus_eq_homogeneous`,
  `Papers.arxiv_2402_04803.aTildeMinus_eq_s2_mul_aBarMinus`: homogeneous-patch identities
  (`\eqref{inh21}`, `\eqref{pr5-3}`, and `\tilde{a}_- = s_2 \bar{a}_-`).
- `Papers.arxiv_2402_04803.sTilde_le_sBar`, `Papers.arxiv_2402_04803.sTilde_lt_sBar_iff`,
  `Papers.arxiv_2402_04803.fastR0_le_slowR0_of_eq_survival23`: weighted AM–GM comparisons.
- `Papers.arxiv_2402_04803.prop3_local_extinction_to_global_survival`,
  `Papers.arxiv_2402_04803.prop4_local_survival_to_global_extinction` and concrete witnesses
  `prop3WitnessRates`, `prop4WitnessRates`: Propositions 3 and 4.
- `Papers.arxiv_2402_04803.prop5_global_asynchrony_exists`,
  `Papers.arxiv_2402_04803.max_ratio_le`, `Papers.arxiv_2402_04803.max_ratio_attained`,
  `Papers.arxiv_2402_04803.prop6_global_synchrony_iff`: Propositions 5 and 6.
- `Papers.arxiv_2402_04803.prop7_fastR0_le_slowR0`,
  `Papers.arxiv_2402_04803.prop7_fastR0_lt_slowR0_iff`,
  `Papers.arxiv_2402_04803.prop7_exists_interval_fastR0_lt_one_lt_slowR0`,
  `Papers.arxiv_2402_04803.prop7CounterexampleRates`,
  `Papers.arxiv_2402_04803.prop7_counterexample_homogeneous_survival`: sharp repaired
  Proposition 7 and compiling counterexample when all stage
  survivals coincide across patches.
- `Papers.arxiv_2402_04803.reversal_example_diff_formula`,
  `Papers.arxiv_2402_04803.reversal_example_slowR0_lt_fastR0`,
  `Papers.arxiv_2402_04803.reversalRates`,
  `Papers.arxiv_2402_04803.reversal_example_exists_slowR0_lt_one_lt_fastR0`: reversal example
  with `\bar{R}_0 < 1 < \tilde{R}_0`.
- `Papers.arxiv_2402_04803.fig2Rates`, `Papers.arxiv_2402_04803.fig3Rates`,
  `Papers.arxiv_2402_04803.fig10Rates` and associated verification theorems: concrete
  instantiations from Figures 2, 3, and 10.

## Source correspondence

Corresponds to `ADE2019.tex`, Section 4.1 (`\label{sec41}`,
lines 1292–1628), Section 4.2 (`\label{sec42}`, lines 1632–1716), and Figure 10 (lines 1277–1290).

## Formalization Notes

1. Proposition 7 (`\label{pr7}`, lines 1651–1687 of `arXiv:2402.04803v1`) states that
   `\phi^1 = \phi^2` alone implies strict inequality `\tilde{R}_0 < \bar{R}_0` and the existence
   of an interval `I` with `\tilde{R}_0 < 1 < \bar{R}_0`. When all stage survival probabilities
   coincide across patches (`s_i^1 = s_i^2` for `i = 1, 2, 3`), `\tilde{R}_0 = \bar{R}_0`
   (as already noted at lines 1641–1645). `prop7_counterexample_homogeneous_survival` gives an
   explicit counterexample; `prop7_fastR0_lt_slowR0_iff` and
   `prop7_exists_interval_fastR0_lt_one_lt_slowR0` establish the sharp repaired characterization
   requiring `∃ i : Fin 3, p.s i 0 ≠ p.s i 1`.
2. In the reversal example at line 1693, `$s_1^2 = 0.7$` is a typographical misprint for
   `$s_2^1 = 0.7$`, as confirmed by `$s_2^2 = 0.5$` and the subsequent exact formula involving
   `\sqrt{35} = 10 \sqrt{0.7 \cdot 0.5}` and `52/100 = 1 - 0.6 \cdot 0.8`.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_04803

/-! ### 1. Homogeneous-patch identities and weighted AM–GM comparisons -/

/-- When stage-`i` survival is patch-independent, `\bar{s}_i = s_i^1`. -/
theorem sBar_eq_of_homogeneous_survival (p : ThreeStageTwoPatchRates) {i : Fin 3}
    (hs : p.s i 0 = p.s i 1) : sBar p i = p.s i 0 := by
  rw [sBar_def, ← hs]
  linear_combination p.s i 0 * p.hv_sum i

/-- When stage-`i` survival is patch-independent, `\tilde{s}_i = s_i^1`. -/
theorem sTilde_eq_of_homogeneous_survival (p : ThreeStageTwoPatchRates) {i : Fin 3}
    (hs : p.s i 0 = p.s i 1) : sTilde p i = p.s i 0 := by
  rw [sTilde_def, ← hs, ← Real.rpow_add (p.hs_pos i 0), p.hv_sum i, Real.rpow_one]

/-- When all stage survivals are patch-independent, `\tilde{R}_0 = \bar{R}_0` (lines 1641–1645). -/
theorem slowR0_eq_fastR0_of_homogeneous_survival (p : ThreeStageTwoPatchRates)
    (hs : ∀ i, p.s i 0 = p.s i 1) : fastR0 p = slowR0 p := by
  have hsB : ∀ i, sBar p i = p.s i 0 := fun i => sBar_eq_of_homogeneous_survival p (hs i)
  have hsT : ∀ i, sTilde p i = p.s i 0 := fun i => sTilde_eq_of_homogeneous_survival p (hs i)
  have hb : bTilde p = bBar p := by
    rw [bTilde_def, bBar_def, hsT 1, ← hs 1]; ring
  rw [fastR0_def, slowR0_def, hb, hsT 0, hsT 1, hsT 2, hsB 0, hsB 1, hsB 2]

/-- Equation `\eqref{inh21}` (lines 1364–1365): homogeneous survival and fecundity equalize all
four inherent net reproduction numbers `R_0^1 = R_0^2 = \bar{R}_0 = \tilde{R}_0`. -/
theorem r0_eq_of_homogeneous_survival_fecundity (p : ThreeStageTwoPatchRates)
    (hs : ∀ i, p.s i 0 = p.s i 1) (hphi : p.phi 0 = p.phi 1) :
    localR0 p 0 = localR0 p 1 ∧ localR0 p 1 = slowR0 p ∧ slowR0 p = fastR0 p := by
  have hsB : ∀ i, sBar p i = p.s i 0 := fun i => sBar_eq_of_homogeneous_survival p (hs i)
  have hb : bBar p = p.phi 0 * p.s 1 0 := by
    rw [bBar_def, ← hphi, ← hs 1]
    linear_combination (p.phi 0 * p.s 1 0) * p.hv_sum 1
  have h01 : localR0 p 0 = localR0 p 1 := by
    rw [localR0_def, localR0_def, hs 0, hs 1, hs 2, hphi]
  have h0s : localR0 p 0 = slowR0 p := by
    rw [localR0_def, slowR0_def, hb, hsB 0, hsB 1, hsB 2]; ring
  exact ⟨h01, h01.symm.trans h0s, (slowR0_eq_fastR0_of_homogeneous_survival p hs).symm⟩

/-- Equation `\eqref{pr5-3}` (lines 1500–1502): closed-form `\bar{a}_-` under fully homogeneous
patch demographics `\eqref{pr5-1}`. -/
theorem aBarMinus_eq_homogeneous (p : ThreeStageTwoPatchRates)
    (hs : ∀ i, p.s i 0 = p.s i 1) (hphi : p.phi 0 = p.phi 1)
    (hc : p.c 0 = p.c 1) (hd : p.d 0 = p.d 1) :
    aBarMinus p =
      p.s 0 0 * p.s 1 0 * p.s 2 0 * (1 - p.s 2 0) * p.d 0 *
          (p.v 1 0 * p.v 2 0 + (1 - p.v 1 0) * (1 - p.v 2 0)) -
        (1 - p.s 1 0 * p.s 2 0) * p.s 0 0 * p.c 0 *
          (p.v 1 0 ^ 2 + (1 - p.v 1 0) ^ 2) := by
  have hsB : ∀ i, sBar p i = p.s i 0 := fun i => sBar_eq_of_homogeneous_survival p (hs i)
  have hb : bBar p = p.phi 0 * p.s 1 0 := by
    rw [bBar_def, ← hphi, ← hs 1]
    linear_combination (p.phi 0 * p.s 1 0) * p.hv_sum 1
  rw [aBarMinus_eq, hb, hsB 0, hsB 1, hsB 2, ← hphi, ← hs 1, ← hs 2, ← hc, ← hd,
    p.hv_one_eq 1, p.hv_one_eq 2]
  have hphi0 : p.phi 0 ≠ 0 := p.hphi_ne_zero 0
  have hs10 : p.s 1 0 ≠ 0 := p.hs_ne_zero 1 0
  field_simp
  ring

/-- Line 1505 identity `\tilde{a}_- = s_2 \bar{a}_-` whenever stage survivals are
patch-independent (in particular under homogeneous conditions `\eqref{pr5-1}`). -/
theorem aTildeMinus_eq_s2_mul_aBarMinus (p : ThreeStageTwoPatchRates)
    (hs : ∀ i, p.s i 0 = p.s i 1) :
    aTildeMinus p = p.s 1 0 * aBarMinus p := by
  have hsB : ∀ i, sBar p i = p.s i 0 := fun i => sBar_eq_of_homogeneous_survival p (hs i)
  have hsT : ∀ i, sTilde p i = p.s i 0 := fun i => sTilde_eq_of_homogeneous_survival p (hs i)
  have hb : bTilde p = bBar p := by
    rw [bTilde_def, bBar_def, hsT 1, ← hs 1]; ring
  rw [aTildeMinus_eq, aBarMinus_eq, hb, hsT 0, hsT 1, hsT 2, hsB 0, hsB 1, hsB 2,
    ← hs 1, ← hs 2]
  ring

/-- Weighted AM–GM inequality `\tilde{s}_i \le \bar{s}_i` for each stage `i`. -/
theorem sTilde_le_sBar (p : ThreeStageTwoPatchRates) (i : Fin 3) : sTilde p i ≤ sBar p i := by
  rw [sTilde_def, sBar_def]
  have h := Real.geom_mean_le_arith_mean2_weighted (p.hv_nonneg i 0) (p.hv_nonneg i 1)
    (p.hs_nonneg i 0) (p.hs_nonneg i 1) (p.hv_sum i)
  linarith

/-- Strict weighted AM–GM characterization `\tilde{s}_i < \bar{s}_i \iff s_i^1 \ne s_i^2`. -/
theorem sTilde_lt_sBar_iff (p : ThreeStageTwoPatchRates) (i : Fin 3) :
    sTilde p i < sBar p i ↔ p.s i 0 ≠ p.s i 1 := by
  rw [sTilde_def, sBar_def]
  have h := Real.geom_mean_lt_arith_mean2_weighted_iff_of_pos (p.hv_pos i 0) (p.hv_pos i 1)
    (p.hs_nonneg i 0) (p.hs_nonneg i 1) (p.hv_sum i)
  simpa [mul_comm] using h

/-- When adult survivals `s_2, s_3` coincide across patches, `\tilde{R}_0 \le \bar{R}_0`. -/
theorem fastR0_le_slowR0_of_eq_survival23 (p : ThreeStageTwoPatchRates)
    (hs₂ : p.s 1 0 = p.s 1 1) (hs₃ : p.s 2 0 = p.s 2 1) : fastR0 p ≤ slowR0 p := by
  have hsB1 := sBar_eq_of_homogeneous_survival p hs₂
  have hsT1 := sTilde_eq_of_homogeneous_survival p hs₂
  have hsB2 := sBar_eq_of_homogeneous_survival p hs₃
  have hsT2 := sTilde_eq_of_homogeneous_survival p hs₃
  have hb : bTilde p = bBar p := by
    rw [bTilde_def, bBar_def, hsT1, ← hs₂]; ring
  have hden : 0 < 1 - p.s 1 0 * p.s 2 0 := by
    nlinarith [p.hs_pos 1 0, p.hs_lt_one 1 0, p.hs_pos 2 0, p.hs_lt_one 2 0]
  rw [fastR0_def, slowR0_def, hb, hsT1, hsT2, hsB1, hsB2]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sTilde_le_sBar p 0) (bBar_pos p).le) hden.le

/-! ### 2. Continuity helper and Propositions 3 & 4 -/

private lemma exists_subintervals_of_continuousAt_gt {F : ℝ × ℝ → ℝ} {x₀ y₀ c : ℝ}
    (hx₀ : 0 ≤ x₀) (hx₁ : x₀ ≤ 1) (hy₀ : 0 ≤ y₀) (hy₁ : y₀ ≤ 1)
    (hcont : ContinuousAt F (x₀, y₀)) (hlt : c < F (x₀, y₀)) :
    ∃ a₁ b₁ a₂ b₂ : ℝ, 0 ≤ a₁ ∧ a₁ < b₁ ∧ b₁ ≤ 1 ∧ 0 ≤ a₂ ∧ a₂ < b₂ ∧ b₂ ≤ 1 ∧
      ∀ x ∈ Set.Ioo a₁ b₁, ∀ y ∈ Set.Ioo a₂ b₂, c < F (x, y) := by
  obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp hcont (F (x₀, y₀) - c) (sub_pos.mpr hlt)
  refine ⟨max 0 (x₀ - δ), min 1 (x₀ + δ), max 0 (y₀ - δ), min 1 (y₀ + δ),
    le_max_left _ _, ?_, min_le_left _ _, le_max_left _ _, ?_, min_le_left _ _, ?_⟩
  · exact max_lt_iff.mpr ⟨lt_min zero_lt_one (by linarith),
      lt_min (by linarith) (by linarith)⟩
  · exact max_lt_iff.mpr ⟨lt_min zero_lt_one (by linarith),
      lt_min (by linarith) (by linarith)⟩
  · intro x hx y hy
    have hdx : dist x x₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      have hx1 : x₀ - δ < x := lt_of_le_of_lt (le_max_right _ _) hx.1
      have hx2 : x < x₀ + δ := lt_of_lt_of_le hx.2 (min_le_right _ _)
      constructor <;> linarith
    have hdy : dist y y₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      have hy1 : y₀ - δ < y := lt_of_le_of_lt (le_max_right _ _) hy.1
      have hy2 : y < y₀ + δ := lt_of_lt_of_le hy.2 (min_le_right _ _)
      constructor <;> linarith
    have hd : dist (x, y) (x₀, y₀) < δ := by
      rw [Prod.dist_eq]; exact max_lt hdx hdy
    have hF := hδ hd
    rw [Real.dist_eq, abs_lt] at hF
    linarith

private lemma exists_subintervals_of_continuousAt_lt {F : ℝ × ℝ → ℝ} {x₀ y₀ c : ℝ}
    (hx₀ : 0 ≤ x₀) (hx₁ : x₀ ≤ 1) (hy₀ : 0 ≤ y₀) (hy₁ : y₀ ≤ 1)
    (hcont : ContinuousAt F (x₀, y₀)) (hlt : F (x₀, y₀) < c) :
    ∃ a₁ b₁ a₂ b₂ : ℝ, 0 ≤ a₁ ∧ a₁ < b₁ ∧ b₁ ≤ 1 ∧ 0 ≤ a₂ ∧ a₂ < b₂ ∧ b₂ ≤ 1 ∧
      ∀ x ∈ Set.Ioo a₁ b₁, ∀ y ∈ Set.Ioo a₂ b₂, F (x, y) < c := by
  obtain ⟨a₁, b₁, a₂, b₂, ha₁, hab₁, hb₁, ha₂, hab₂, hb₂, h⟩ :=
    exists_subintervals_of_continuousAt_gt (F := fun q => -F q) (c := -c)
      hx₀ hx₁ hy₀ hy₁ hcont.neg (neg_lt_neg hlt)
  exact ⟨a₁, b₁, a₂, b₂, ha₁, hab₁, hb₁, ha₂, hab₂, hb₂, fun x hx y hy => by linarith [h x hx y hy]⟩

private lemma fastR0_withDispersal_eq_of_eq_survival23 (p : ThreeStageTwoPatchRates)
    (hs₂ : p.s 1 0 = p.s 1 1) (hs₃ : p.s 2 0 = p.s 2 1)
    {v₁ v₂ v₃ : ℝ} (hv₁₀ : 0 < v₁) (hv₁₁ : v₁ < 1) (hv₂₀ : 0 < v₂) (hv₂₁ : v₂ < 1)
    (hv₃₀ : 0 < v₃) (hv₃₁ : v₃ < 1) :
    fastR0 (withDispersal p v₁ v₂ v₃ hv₁₀ hv₁₁ hv₂₀ hv₂₁ hv₃₀ hv₃₁) =
      p.s 1 0 / (1 - p.s 1 0 * p.s 2 0) *
        (p.s 0 0 ^ v₁ * p.s 0 1 ^ (1 - v₁)) * (p.phi 0 * v₂ + p.phi 1 * (1 - v₂)) := by
  let q := withDispersal p v₁ v₂ v₃ hv₁₀ hv₁₁ hv₂₀ hv₂₁ hv₃₀ hv₃₁
  have hqs₂ : q.s 1 0 = q.s 1 1 := by simpa [q] using hs₂
  have hqs₃ : q.s 2 0 = q.s 2 1 := by simpa [q] using hs₃
  have hsT1 : sTilde q 1 = p.s 1 0 := by
    rw [sTilde_eq_of_homogeneous_survival q hqs₂]; simp [q]
  have hsT2 : sTilde q 2 = p.s 2 0 := by
    rw [sTilde_eq_of_homogeneous_survival q hqs₃]; simp [q]
  rw [fastR0_def, bTilde_def, hsT1, hsT2, sTilde_def]
  simp only [withDispersal_s, withDispersal_phi, withDispersal_v_zero_zero,
    withDispersal_v_zero_one, withDispersal_v_one_zero, withDispersal_v_one_one]
  ring

private lemma slowR0_withDispersal_eq_of_eq_survival23 (p : ThreeStageTwoPatchRates)
    (hs₂ : p.s 1 0 = p.s 1 1) (hs₃ : p.s 2 0 = p.s 2 1)
    {v₁ v₂ v₃ : ℝ} (hv₁₀ : 0 < v₁) (hv₁₁ : v₁ < 1) (hv₂₀ : 0 < v₂) (hv₂₁ : v₂ < 1)
    (hv₃₀ : 0 < v₃) (hv₃₁ : v₃ < 1) :
    slowR0 (withDispersal p v₁ v₂ v₃ hv₁₀ hv₁₁ hv₂₀ hv₂₁ hv₃₀ hv₃₁) =
      p.s 1 0 / (1 - p.s 1 0 * p.s 2 0) *
        (p.s 0 0 * v₁ + p.s 0 1 * (1 - v₁)) * (p.phi 0 * v₂ + p.phi 1 * (1 - v₂)) := by
  let q := withDispersal p v₁ v₂ v₃ hv₁₀ hv₁₁ hv₂₀ hv₂₁ hv₃₀ hv₃₁
  have hqs₂ : q.s 1 0 = q.s 1 1 := by simpa [q] using hs₂
  have hqs₃ : q.s 2 0 = q.s 2 1 := by simpa [q] using hs₃
  have hsB1 : sBar q 1 = p.s 1 0 := by
    rw [sBar_eq_of_homogeneous_survival q hqs₂]; simp [q]
  have hsB2 : sBar q 2 = p.s 2 0 := by
    rw [sBar_eq_of_homogeneous_survival q hqs₃]; simp [q]
  rw [slowR0_def, bBar_def, hsB1, hsB2, sBar_def]
  simp only [withDispersal_s, withDispersal_phi, withDispersal_v_zero_zero,
    withDispersal_v_zero_one, withDispersal_v_one_zero, withDispersal_v_one_one]
  rw [← hs₂]
  ring

/-- Proposition 3 (`\label{pr3}`, lines 1377–1407): under common adult survival rates
`s_2^1 = s_2^2`, `s_3^1 = s_3^2`, if `\max\{s_1^1 \phi^2, s_1^2 \phi^1\} > (1 - s_2 s_3) / s_2`,
then there exist nonempty open subintervals `I_1, I_2 \subseteq (0, 1)` on which both `\bar{R}_0`
and `\tilde{R}_0` exceed `1`. Note that the ecological context `R_0^1 < 1, R_0^2 < 1` from the
paper is not needed for this implication (generalizing Proposition 3); see
`prop3_witness_local_extinction_global_survival` for a concrete witness with `R_0^1, R_0^2 < 1`. -/
theorem prop3_local_extinction_to_global_survival (p : ThreeStageTwoPatchRates)
    (hs₂ : p.s 1 0 = p.s 1 1) (hs₃ : p.s 2 0 = p.s 2 1)
    (hmax : (1 - p.s 1 0 * p.s 2 0) / p.s 1 0 < max (p.s 0 0 * p.phi 1) (p.s 0 1 * p.phi 0)) :
    ∃ a₁ b₁ a₂ b₂ : ℝ, 0 ≤ a₁ ∧ a₁ < b₁ ∧ b₁ ≤ 1 ∧ 0 ≤ a₂ ∧ a₂ < b₂ ∧ b₂ ≤ 1 ∧
      ∀ v₁ v₂ v₃ (hv₁₀ : 0 < v₁) (hv₁₁ : v₁ < 1) (hv₂₀ : 0 < v₂) (hv₂₁ : v₂ < 1)
        (hv₃₀ : 0 < v₃) (hv₃₁ : v₃ < 1),
        v₁ ∈ Set.Ioo a₁ b₁ → v₂ ∈ Set.Ioo a₂ b₂ →
          1 < slowR0 (withDispersal p v₁ v₂ v₃ hv₁₀ hv₁₁ hv₂₀ hv₂₁ hv₃₀ hv₃₁) ∧
          1 < fastR0 (withDispersal p v₁ v₂ v₃ hv₁₀ hv₁₁ hv₂₀ hv₂₁ hv₃₀ hv₃₁) := by
  let F : ℝ × ℝ → ℝ := fun q =>
    p.s 1 0 / (1 - p.s 1 0 * p.s 2 0) *
      (p.s 0 0 ^ q.1 * p.s 0 1 ^ (1 - q.1)) * (p.phi 0 * q.2 + p.phi 1 * (1 - q.2))
  have hF_cont : ∀ q : ℝ × ℝ, ContinuousAt F q := fun q => by
    have h1 : ContinuousAt (fun z : ℝ × ℝ => p.s 0 0 ^ z.1) q :=
      continuousAt_const.rpow continuousAt_fst (Or.inl (p.hs_ne_zero 0 0))
    have h2 : ContinuousAt (fun z : ℝ × ℝ => p.s 0 1 ^ (1 - z.1)) q :=
      continuousAt_const.rpow (continuousAt_const.sub continuousAt_fst) (Or.inl (p.hs_ne_zero 0 1))
    have h3 : ContinuousAt (fun z : ℝ × ℝ => p.phi 0 * z.2 + p.phi 1 * (1 - z.2)) q :=
      (continuousAt_const.mul continuousAt_snd).add
        (continuousAt_const.mul (continuousAt_const.sub continuousAt_snd))
    exact (continuousAt_const.mul (h1.mul h2)).mul h3
  have hden : 0 < 1 - p.s 1 0 * p.s 2 0 := by
    nlinarith [p.hs_pos 1 0, p.hs_lt_one 1 0, p.hs_pos 2 0, p.hs_lt_one 2 0]
  have hpoint : ∃ x₀ y₀ : ℝ, 0 ≤ x₀ ∧ x₀ ≤ 1 ∧ 0 ≤ y₀ ∧ y₀ ≤ 1 ∧ 1 < F (x₀, y₀) := by
    rcases lt_max_iff.mp hmax with h01 | h10
    · refine ⟨1, 0, zero_le_one, le_rfl, le_rfl, zero_le_one, ?_⟩
      have hval : F (1, 0) = p.s 1 0 / (1 - p.s 1 0 * p.s 2 0) * (p.s 0 0 * p.phi 1) := by
        simp [F]; ring
      rw [hval]
      have hmul := (div_lt_iff₀ (p.hs_pos 1 0)).mp h01
      rw [← mul_div_right_comm, one_lt_div hden]
      linarith
    · refine ⟨0, 1, le_rfl, zero_le_one, zero_le_one, le_rfl, ?_⟩
      have hval : F (0, 1) = p.s 1 0 / (1 - p.s 1 0 * p.s 2 0) * (p.s 0 1 * p.phi 0) := by
        simp [F]; ring
      rw [hval]
      have hmul := (div_lt_iff₀ (p.hs_pos 1 0)).mp h10
      rw [← mul_div_right_comm, one_lt_div hden]
      linarith
  obtain ⟨x₀, y₀, hx₀, hx₁, hy₀, hy₁, hlt⟩ := hpoint
  obtain ⟨a₁, b₁, a₂, b₂, ha₁, hab₁, hb₁, ha₂, hab₂, hb₂, hI⟩ :=
    exists_subintervals_of_continuousAt_gt hx₀ hx₁ hy₀ hy₁ (hF_cont (x₀, y₀)) hlt
  refine ⟨a₁, b₁, a₂, b₂, ha₁, hab₁, hb₁, ha₂, hab₂, hb₂,
    fun v₁ v₂ v₃ hv₁₀ hv₁₁ hv₂₀ hv₂₁ hv₃₀ hv₃₁ hv₁ hv₂ => ?_⟩
  have hfast : 1 < fastR0 (withDispersal p v₁ v₂ v₃ hv₁₀ hv₁₁ hv₂₀ hv₂₁ hv₃₀ hv₃₁) := by
    rw [fastR0_withDispersal_eq_of_eq_survival23 p hs₂ hs₃]
    exact hI v₁ hv₁ v₂ hv₂
  have hle : fastR0 (withDispersal p v₁ v₂ v₃ hv₁₀ hv₁₁ hv₂₀ hv₂₁ hv₃₀ hv₃₁) ≤
      slowR0 (withDispersal p v₁ v₂ v₃ hv₁₀ hv₁₁ hv₂₀ hv₂₁ hv₃₀ hv₃₁) :=
    fastR0_le_slowR0_of_eq_survival23 _ (by simpa using hs₂) (by simpa using hs₃)
  exact ⟨lt_of_lt_of_le hfast hle, hfast⟩

/-- Proposition 4 (`\label{pr4}`, lines 1419–1431): under common adult survival rates
`s_2^1 = s_2^2`, `s_3^1 = s_3^2`, if `\min\{s_1^1 \phi^2, s_1^2 \phi^1\} < (1 - s_2 s_3) / s_2`,
then there exist nonempty open subintervals `I_1, I_2 \subseteq (0, 1)` on which both `\bar{R}_0`
and `\tilde{R}_0` are strictly less than `1`. Note that `R_0^1 > 1, R_0^2 > 1` is not needed for
this implication (generalizing Proposition 4); see
`prop4_witness_local_survival_global_extinction` for a concrete witness with `R_0^1, R_0^2 > 1`. -/
theorem prop4_local_survival_to_global_extinction (p : ThreeStageTwoPatchRates)
    (hs₂ : p.s 1 0 = p.s 1 1) (hs₃ : p.s 2 0 = p.s 2 1)
    (hmin : min (p.s 0 0 * p.phi 1) (p.s 0 1 * p.phi 0) < (1 - p.s 1 0 * p.s 2 0) / p.s 1 0) :
    ∃ a₁ b₁ a₂ b₂ : ℝ, 0 ≤ a₁ ∧ a₁ < b₁ ∧ b₁ ≤ 1 ∧ 0 ≤ a₂ ∧ a₂ < b₂ ∧ b₂ ≤ 1 ∧
      ∀ v₁ v₂ v₃ (hv₁₀ : 0 < v₁) (hv₁₁ : v₁ < 1) (hv₂₀ : 0 < v₂) (hv₂₁ : v₂ < 1)
        (hv₃₀ : 0 < v₃) (hv₃₁ : v₃ < 1),
        v₁ ∈ Set.Ioo a₁ b₁ → v₂ ∈ Set.Ioo a₂ b₂ →
          slowR0 (withDispersal p v₁ v₂ v₃ hv₁₀ hv₁₁ hv₂₀ hv₂₁ hv₃₀ hv₃₁) < 1 ∧
          fastR0 (withDispersal p v₁ v₂ v₃ hv₁₀ hv₁₁ hv₂₀ hv₂₁ hv₃₀ hv₃₁) < 1 := by
  let F : ℝ × ℝ → ℝ := fun q =>
    p.s 1 0 / (1 - p.s 1 0 * p.s 2 0) *
      (p.s 0 0 * q.1 + p.s 0 1 * (1 - q.1)) * (p.phi 0 * q.2 + p.phi 1 * (1 - q.2))
  have hF_cont : ∀ q : ℝ × ℝ, ContinuousAt F q := fun q => by
    have h1 : ContinuousAt (fun z : ℝ × ℝ => p.s 0 0 * z.1 + p.s 0 1 * (1 - z.1)) q :=
      (continuousAt_const.mul continuousAt_fst).add
        (continuousAt_const.mul (continuousAt_const.sub continuousAt_fst))
    have h2 : ContinuousAt (fun z : ℝ × ℝ => p.phi 0 * z.2 + p.phi 1 * (1 - z.2)) q :=
      (continuousAt_const.mul continuousAt_snd).add
        (continuousAt_const.mul (continuousAt_const.sub continuousAt_snd))
    exact (continuousAt_const.mul h1).mul h2
  have hden : 0 < 1 - p.s 1 0 * p.s 2 0 := by
    nlinarith [p.hs_pos 1 0, p.hs_lt_one 1 0, p.hs_pos 2 0, p.hs_lt_one 2 0]
  have hpoint : ∃ x₀ y₀ : ℝ, 0 ≤ x₀ ∧ x₀ ≤ 1 ∧ 0 ≤ y₀ ∧ y₀ ≤ 1 ∧ F (x₀, y₀) < 1 := by
    rcases min_lt_iff.mp hmin with h01 | h10
    · refine ⟨1, 0, zero_le_one, le_rfl, le_rfl, zero_le_one, ?_⟩
      have hval : F (1, 0) = p.s 1 0 / (1 - p.s 1 0 * p.s 2 0) * (p.s 0 0 * p.phi 1) := by
        simp [F]; ring
      rw [hval]
      have hmul := (lt_div_iff₀ (p.hs_pos 1 0)).mp h01
      rw [← mul_div_right_comm, div_lt_one hden]
      linarith
    · refine ⟨0, 1, le_rfl, zero_le_one, zero_le_one, le_rfl, ?_⟩
      have hval : F (0, 1) = p.s 1 0 / (1 - p.s 1 0 * p.s 2 0) * (p.s 0 1 * p.phi 0) := by
        simp [F]; ring
      rw [hval]
      have hmul := (lt_div_iff₀ (p.hs_pos 1 0)).mp h10
      rw [← mul_div_right_comm, div_lt_one hden]
      linarith
  obtain ⟨x₀, y₀, hx₀, hx₁, hy₀, hy₁, hlt⟩ := hpoint
  obtain ⟨a₁, b₁, a₂, b₂, ha₁, hab₁, hb₁, ha₂, hab₂, hb₂, hI⟩ :=
    exists_subintervals_of_continuousAt_lt hx₀ hx₁ hy₀ hy₁ (hF_cont (x₀, y₀)) hlt
  refine ⟨a₁, b₁, a₂, b₂, ha₁, hab₁, hb₁, ha₂, hab₂, hb₂,
    fun v₁ v₂ v₃ hv₁₀ hv₁₁ hv₂₀ hv₂₁ hv₃₀ hv₃₁ hv₁ hv₂ => ?_⟩
  have hslow : slowR0 (withDispersal p v₁ v₂ v₃ hv₁₀ hv₁₁ hv₂₀ hv₂₁ hv₃₀ hv₃₁) < 1 := by
    rw [slowR0_withDispersal_eq_of_eq_survival23 p hs₂ hs₃]
    exact hI v₁ hv₁ v₂ hv₂
  have hle : fastR0 (withDispersal p v₁ v₂ v₃ hv₁₀ hv₁₁ hv₂₀ hv₂₁ hv₃₀ hv₃₁) ≤
      slowR0 (withDispersal p v₁ v₂ v₃ hv₁₀ hv₁₁ hv₂₀ hv₂₁ hv₃₀ hv₃₁) :=
    fastR0_le_slowR0_of_eq_survival23 _ (by simpa using hs₂) (by simpa using hs₃)
  exact ⟨hslow, lt_of_le_of_lt hle hslow⟩

/-! ### 3. Propositions 5 & 6 -/

private lemma aBarMinus_withDispersal_homogeneous (p : ThreeStageTwoPatchRates)
    (hs : ∀ i, p.s i 0 = p.s i 1) (hphi : p.phi 0 = p.phi 1)
    (hc : p.c 0 = p.c 1) (hd : p.d 0 = p.d 1)
    {v₁ v₂ v₃ : ℝ} (hv₁₀ : 0 < v₁) (hv₁₁ : v₁ < 1) (hv₂₀ : 0 < v₂) (hv₂₁ : v₂ < 1)
    (hv₃₀ : 0 < v₃) (hv₃₁ : v₃ < 1) :
    aBarMinus (withDispersal p v₁ v₂ v₃ hv₁₀ hv₁₁ hv₂₀ hv₂₁ hv₃₀ hv₃₁) =
      p.s 0 0 * p.s 1 0 * p.s 2 0 * (1 - p.s 2 0) * p.d 0 *
          (v₂ * v₃ + (1 - v₂) * (1 - v₃)) -
        (1 - p.s 1 0 * p.s 2 0) * p.s 0 0 * p.c 0 * (v₂ ^ 2 + (1 - v₂) ^ 2) := by
  let q := withDispersal p v₁ v₂ v₃ hv₁₀ hv₁₁ hv₂₀ hv₂₁ hv₃₀ hv₃₁
  have hqs : ∀ i, q.s i 0 = q.s i 1 := fun i => by simpa [q] using hs i
  have hqphi : q.phi 0 = q.phi 1 := by simpa [q] using hphi
  have hqc : q.c 0 = q.c 1 := by simpa [q] using hc
  have hqd : q.d 0 = q.d 1 := by simpa [q] using hd
  rw [aBarMinus_eq_homogeneous q hqs hqphi hqc hqd]
  simp only [q, withDispersal_s, withDispersal_c, withDispersal_d,
    withDispersal_v_one_zero, withDispersal_v_two_zero]

/-- Proposition 5 (`\label{pr5}`, lines 1520–1531): under homogeneous patch demographics
`\eqref{pr5-1}`, there always exist nonempty open subintervals `I_2, I_3 \subseteq (0, 1)` on
which both `\bar{a}_- < 0` and `\tilde{a}_- < 0` (global reproductive asynchrony). -/
theorem prop5_global_asynchrony_exists (p : ThreeStageTwoPatchRates)
    (hs : ∀ i, p.s i 0 = p.s i 1) (hphi : p.phi 0 = p.phi 1)
    (hc : p.c 0 = p.c 1) (hd : p.d 0 = p.d 1) :
    ∃ a₂ b₂ a₃ b₃ : ℝ, 0 ≤ a₂ ∧ a₂ < b₂ ∧ b₂ ≤ 1 ∧ 0 ≤ a₃ ∧ a₃ < b₃ ∧ b₃ ≤ 1 ∧
      ∀ v₁ v₂ v₃ (hv₁₀ : 0 < v₁) (hv₁₁ : v₁ < 1) (hv₂₀ : 0 < v₂) (hv₂₁ : v₂ < 1)
        (hv₃₀ : 0 < v₃) (hv₃₁ : v₃ < 1),
        v₂ ∈ Set.Ioo a₂ b₂ → v₃ ∈ Set.Ioo a₃ b₃ →
          aBarMinus (withDispersal p v₁ v₂ v₃ hv₁₀ hv₁₁ hv₂₀ hv₂₁ hv₃₀ hv₃₁) < 0 ∧
          aTildeMinus (withDispersal p v₁ v₂ v₃ hv₁₀ hv₁₁ hv₂₀ hv₂₁ hv₃₀ hv₃₁) < 0 := by
  let A := p.s 0 0 * p.s 1 0 * p.s 2 0 * (1 - p.s 2 0) * p.d 0
  let B := (1 - p.s 1 0 * p.s 2 0) * p.s 0 0 * p.c 0
  let F : ℝ × ℝ → ℝ := fun q =>
    A * (q.1 * q.2 + (1 - q.1) * (1 - q.2)) - B * (q.1 ^ 2 + (1 - q.1) ^ 2)
  have hF_cont : ContinuousAt F (1, 0) := by
    have h1 : ContinuousAt (fun z : ℝ × ℝ => z.1 * z.2 + (1 - z.1) * (1 - z.2)) (1, 0) :=
      (continuousAt_fst.mul continuousAt_snd).add
        ((continuousAt_const.sub continuousAt_fst).mul (continuousAt_const.sub continuousAt_snd))
    have h2 : ContinuousAt (fun z : ℝ × ℝ => z.1 ^ 2 + (1 - z.1) ^ 2) (1, 0) :=
      (continuousAt_fst.pow 2).add ((continuousAt_const.sub continuousAt_fst).pow 2)
    exact (continuousAt_const.mul h1).sub (continuousAt_const.mul h2)
  have hBpos : 0 < B := by
    have hden : 0 < 1 - p.s 1 0 * p.s 2 0 := by
      nlinarith [p.hs_pos 1 0, p.hs_lt_one 1 0, p.hs_pos 2 0, p.hs_lt_one 2 0]
    exact mul_pos (mul_pos hden (p.hs_pos 0 0)) (p.hc_pos 0)
  have hF10 : F (1, 0) < 0 := by
    have hval : F (1, 0) = -B := by simp [F]
    linarith
  obtain ⟨a₂, b₂, a₃, b₃, ha₂, hab₂, hb₂, ha₃, hab₃, hb₃, hI⟩ :=
    exists_subintervals_of_continuousAt_lt zero_le_one le_rfl le_rfl zero_le_one hF_cont hF10
  refine ⟨a₂, b₂, a₃, b₃, ha₂, hab₂, hb₂, ha₃, hab₃, hb₃,
    fun v₁ v₂ v₃ hv₁₀ hv₁₁ hv₂₀ hv₂₁ hv₃₀ hv₃₁ hv₂ hv₃ => ?_⟩
  let q := withDispersal p v₁ v₂ v₃ hv₁₀ hv₁₁ hv₂₀ hv₂₁ hv₃₀ hv₃₁
  have hqs : ∀ i, q.s i 0 = q.s i 1 := fun i => by simpa [q] using hs i
  have hbar : aBarMinus q < 0 := by
    rw [aBarMinus_withDispersal_homogeneous p hs hphi hc hd]
    exact hI v₂ hv₂ v₃ hv₃
  have htilde : aTildeMinus q < 0 := by
    rw [aTildeMinus_eq_s2_mul_aBarMinus q hqs]
    exact mul_neg_of_pos_of_neg (q.hs_pos 1 0) hbar
  exact ⟨hbar, htilde⟩

/-- Exact upper bound `(x y + (1 - x)(1 - y)) / (x^2 + (1 - x)^2) \le (1 + \sqrt{2}) / 2` on
`[0, 1] \times [0, 1]` (Proposition 6, lines 1598–1599). -/
theorem max_ratio_le {x y : ℝ} (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    (x * y + (1 - x) * (1 - y)) / (x ^ 2 + (1 - x) ^ 2) ≤ (1 + Real.sqrt 2) / 2 := by
  have hden : 0 < x ^ 2 + (1 - x) ^ 2 := by nlinarith [sq_nonneg (2 * x - 1)]
  rw [div_le_iff₀ hden]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt_pos : 0 < 1 + Real.sqrt 2 := by positivity
  by_cases hx : 1 - x ≤ x
  · have hlin : x * y + (1 - x) * (1 - y) ≤ x := by nlinarith
    have hid : (1 + Real.sqrt 2) / 2 * (x ^ 2 + (1 - x) ^ 2) - x =
        (1 + Real.sqrt 2) / 4 * (2 * x - Real.sqrt 2) ^ 2 := by
      nlinarith [hsq2]
    have hnonneg : 0 ≤ (1 + Real.sqrt 2) / 4 * (2 * x - Real.sqrt 2) ^ 2 := by positivity
    linarith
  · have hlin : x * y + (1 - x) * (1 - y) ≤ 1 - x := by nlinarith
    have hid : (1 + Real.sqrt 2) / 2 * (x ^ 2 + (1 - x) ^ 2) - (1 - x) =
        (1 + Real.sqrt 2) / 4 * (2 * (1 - x) - Real.sqrt 2) ^ 2 := by
      nlinarith [hsq2]
    have hnonneg : 0 ≤ (1 + Real.sqrt 2) / 4 * (2 * (1 - x) - Real.sqrt 2) ^ 2 := by positivity
    linarith

/-- The maximum `(1 + \sqrt{2}) / 2` in `max_ratio_le` is attained at
`(x, y) = (1 - \sqrt{2} / 2, 0)`. -/
theorem max_ratio_attained :
    let x := 1 - Real.sqrt 2 / 2
    let y : ℝ := 0
    (x * y + (1 - x) * (1 - y)) / (x ^ 2 + (1 - x) ^ 2) = (1 + Real.sqrt 2) / 2 := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hden : (1 - Real.sqrt 2 / 2) ^ 2 + (1 - (1 - Real.sqrt 2 / 2)) ^ 2 ≠ 0 := by
    have : 0 < (1 - Real.sqrt 2 / 2) ^ 2 + (1 - (1 - Real.sqrt 2 / 2)) ^ 2 := by
      nlinarith [sq_nonneg (1 - Real.sqrt 2)]
    exact this.ne'
  rw [div_eq_iff hden]
  nlinarith [hsq2]

/-- Proposition 6 (`\label{pr6}`, lines 1560–1600): under homogeneous patch demographics
`\eqref{pr5-1}`, there exist nonempty open subintervals `I_2, I_3 \subseteq (0, 1)` on which
`\bar{a}_- > 0` (global reproductive synchrony) if and only if
`(1 - s_2 s_3) s_1 c < ((1 + \sqrt{2}) / 2) s_1 s_2 s_3 (1 - s_3) d`. Note that the ecological
context `a_- < 0` from the paper is not needed for either direction (generalizing Proposition 6);
see `fig3_local_asynchrony_to_global_synchrony` for a concrete witness with `a_- < 0`. -/
theorem prop6_global_synchrony_iff (p : ThreeStageTwoPatchRates)
    (hs : ∀ i, p.s i 0 = p.s i 1) (hphi : p.phi 0 = p.phi 1)
    (hc : p.c 0 = p.c 1) (hd : p.d 0 = p.d 1) :
    (∃ a₂ b₂ a₃ b₃ : ℝ, 0 ≤ a₂ ∧ a₂ < b₂ ∧ b₂ ≤ 1 ∧ 0 ≤ a₃ ∧ a₃ < b₃ ∧ b₃ ≤ 1 ∧
      ∀ v₁ v₂ v₃ (hv₁₀ : 0 < v₁) (hv₁₁ : v₁ < 1) (hv₂₀ : 0 < v₂) (hv₂₁ : v₂ < 1)
        (hv₃₀ : 0 < v₃) (hv₃₁ : v₃ < 1),
        v₂ ∈ Set.Ioo a₂ b₂ → v₃ ∈ Set.Ioo a₃ b₃ →
          0 < aBarMinus (withDispersal p v₁ v₂ v₃ hv₁₀ hv₁₁ hv₂₀ hv₂₁ hv₃₀ hv₃₁)) ↔
      (1 - p.s 1 0 * p.s 2 0) * p.s 0 0 * p.c 0 <
        (1 + Real.sqrt 2) / 2 * (p.s 0 0 * p.s 1 0 * p.s 2 0 * (1 - p.s 2 0) * p.d 0) := by
  let A := p.s 0 0 * p.s 1 0 * p.s 2 0 * (1 - p.s 2 0) * p.d 0
  let B := (1 - p.s 1 0 * p.s 2 0) * p.s 0 0 * p.c 0
  have hApos : 0 < A :=
    mul_pos (mul_pos (mul_pos (mul_pos (p.hs_pos 0 0) (p.hs_pos 1 0)) (p.hs_pos 2 0))
      (sub_pos.mpr (p.hs_lt_one 2 0))) (p.hd_pos 0)
  constructor
  · rintro ⟨a₂, b₂, a₃, b₃, ha₂, hab₂, hb₂, ha₃, hab₃, hb₃, hI⟩
    let v₂ := (a₂ + b₂) / 2
    let v₃ := (a₃ + b₃) / 2
    have hv₂I : v₂ ∈ Set.Ioo a₂ b₂ := ⟨by dsimp [v₂]; linarith, by dsimp [v₂]; linarith⟩
    have hv₃I : v₃ ∈ Set.Ioo a₃ b₃ := ⟨by dsimp [v₃]; linarith, by dsimp [v₃]; linarith⟩
    have hv₂₀ : 0 < v₂ := lt_of_le_of_lt ha₂ hv₂I.1
    have hv₂₁ : v₂ < 1 := lt_of_lt_of_le hv₂I.2 hb₂
    have hv₃₀ : 0 < v₃ := lt_of_le_of_lt ha₃ hv₃I.1
    have hv₃₁ : v₃ < 1 := lt_of_lt_of_le hv₃I.2 hb₃
    have hpos := hI (1 / 2) v₂ v₃ (by norm_num) (by norm_num) hv₂₀ hv₂₁ hv₃₀ hv₃₁ hv₂I hv₃I
    rw [aBarMinus_withDispersal_homogeneous p hs hphi hc hd] at hpos
    have hden : 0 < v₂ ^ 2 + (1 - v₂) ^ 2 := by nlinarith [sq_nonneg (2 * v₂ - 1)]
    have hrat := max_ratio_le (x := v₂) hv₃₀.le hv₃₁.le
    have hmul : v₂ * v₃ + (1 - v₂) * (1 - v₃) ≤
        (1 + Real.sqrt 2) / 2 * (v₂ ^ 2 + (1 - v₂) ^ 2) := (div_le_iff₀ hden).mp hrat
    have hAB : B * (v₂ ^ 2 + (1 - v₂) ^ 2) <
        (1 + Real.sqrt 2) / 2 * A * (v₂ ^ 2 + (1 - v₂) ^ 2) := by
      have h1 : B * (v₂ ^ 2 + (1 - v₂) ^ 2) < A * (v₂ * v₃ + (1 - v₂) * (1 - v₃)) := by
        dsimp only [A, B]; linarith
      have h2 : A * (v₂ * v₃ + (1 - v₂) * (1 - v₃)) ≤
          A * ((1 + Real.sqrt 2) / 2 * (v₂ ^ 2 + (1 - v₂) ^ 2)) :=
        mul_le_mul_of_nonneg_left hmul hApos.le
      nlinarith
    exact lt_of_mul_lt_mul_right hAB hden.le
  · intro hlt
    let F : ℝ × ℝ → ℝ := fun q =>
      A * (q.1 * q.2 + (1 - q.1) * (1 - q.2)) - B * (q.1 ^ 2 + (1 - q.1) ^ 2)
    let x₀ := 1 - Real.sqrt 2 / 2
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hsqrt2_lt2 : Real.sqrt 2 < 2 := by nlinarith
    have hx₀ : 0 ≤ x₀ := by dsimp only [x₀]; linarith
    have hx₁ : x₀ ≤ 1 := by dsimp only [x₀]; linarith
    have hF_cont : ContinuousAt F (x₀, 0) := by
      have h1 : ContinuousAt (fun z : ℝ × ℝ => z.1 * z.2 + (1 - z.1) * (1 - z.2)) (x₀, 0) :=
        (continuousAt_fst.mul continuousAt_snd).add
          ((continuousAt_const.sub continuousAt_fst).mul (continuousAt_const.sub continuousAt_snd))
      have h2 : ContinuousAt (fun z : ℝ × ℝ => z.1 ^ 2 + (1 - z.1) ^ 2) (x₀, 0) :=
        (continuousAt_fst.pow 2).add ((continuousAt_const.sub continuousAt_fst).pow 2)
      exact (continuousAt_const.mul h1).sub (continuousAt_const.mul h2)
    have hFx₀ : 0 < F (x₀, 0) := by
      have hid : F (x₀, 0) = (2 - Real.sqrt 2) * ((1 + Real.sqrt 2) / 2 * A - B) := by
        dsimp only [F, x₀]
        linear_combination ((A - B) / 2) * hsq2
      rw [hid]
      exact mul_pos (by linarith) (by dsimp only [A, B]; linarith)
    obtain ⟨a₂, b₂, a₃, b₃, ha₂, hab₂, hb₂, ha₃, hab₃, hb₃, hI⟩ :=
      exists_subintervals_of_continuousAt_gt hx₀ hx₁ le_rfl zero_le_one hF_cont hFx₀
    refine ⟨a₂, b₂, a₃, b₃, ha₂, hab₂, hb₂, ha₃, hab₃, hb₃,
      fun v₁ v₂ v₃ hv₁₀ hv₁₁ hv₂₀ hv₂₁ hv₃₀ hv₃₁ hv₂ hv₃ => ?_⟩
    rw [aBarMinus_withDispersal_homogeneous p hs hphi hc hd]
    exact hI v₂ hv₂ v₃ hv₃

/-! ### 4. Proposition 7 (`\label{pr7}`, repaired) and counterexample -/

private lemma fastR0_eq_phi_mul_of_eq_phi (p : ThreeStageTwoPatchRates)
    (hphi : p.phi 0 = p.phi 1) :
    fastR0 p = p.phi 0 * (sTilde p 0 * sTilde p 1 / (1 - sTilde p 1 * sTilde p 2)) := by
  have hb : bTilde p = p.phi 0 * sTilde p 1 := by
    rw [bTilde_def, ← hphi]
    have hsum : p.phi 0 * p.v 1 0 + p.phi 0 * p.v 1 1 = p.phi 0 := by
      linear_combination p.phi 0 * p.hv_sum 1
    rw [hsum, mul_comm]
  rw [fastR0_def, hb]; ring

private lemma slowR0_eq_phi_mul_of_eq_phi (p : ThreeStageTwoPatchRates)
    (hphi : p.phi 0 = p.phi 1) :
    slowR0 p = p.phi 0 * (sBar p 0 * sBar p 1 / (1 - sBar p 1 * sBar p 2)) := by
  have hb : bBar p = p.phi 0 * sBar p 1 := by
    rw [bBar_def, sBar_def, ← hphi]; ring
  rw [slowR0_def, hb]; ring

/-- Non-strict Proposition 7: equal patch fecundities `\phi^1 = \phi^2` always
imply `\tilde{R}_0 \le \bar{R}_0`. -/
theorem prop7_fastR0_le_slowR0 (p : ThreeStageTwoPatchRates) (hphi : p.phi 0 = p.phi 1) :
    fastR0 p ≤ slowR0 p := by
  rw [fastR0_eq_phi_mul_of_eq_phi p hphi, slowR0_eq_phi_mul_of_eq_phi p hphi]
  refine mul_le_mul_of_nonneg_left ?_ (p.hphi_pos 0).le
  have hnum : sTilde p 0 * sTilde p 1 ≤ sBar p 0 * sBar p 1 :=
    mul_le_mul (sTilde_le_sBar p 0) (sTilde_le_sBar p 1) (sTilde_pos p 1).le (sBar_pos p 0).le
  have hdenB : 0 < 1 - sBar p 1 * sBar p 2 := by
    nlinarith [sBar_pos p 1, sBar_lt_one p 1, sBar_pos p 2, sBar_lt_one p 2]
  have hden : 1 - sBar p 1 * sBar p 2 ≤ 1 - sTilde p 1 * sTilde p 2 := by
    have hprod : sTilde p 1 * sTilde p 2 ≤ sBar p 1 * sBar p 2 :=
      mul_le_mul (sTilde_le_sBar p 1) (sTilde_le_sBar p 2) (sTilde_pos p 2).le (sBar_pos p 1).le
    linarith
  exact div_le_div₀ (mul_pos (sBar_pos p 0) (sBar_pos p 1)).le hnum hdenB hden

/-- Sharp characterization of strict inequality in Proposition 7: when
`\phi^1 = \phi^2`, `\tilde{R}_0 < \bar{R}_0` holds if and only if survival differs across patches
in at least one stage. -/
theorem prop7_fastR0_lt_slowR0_iff (p : ThreeStageTwoPatchRates) (hphi : p.phi 0 = p.phi 1) :
    fastR0 p < slowR0 p ↔ ∃ i : Fin 3, p.s i 0 ≠ p.s i 1 := by
  constructor
  · intro hlt
    by_contra h
    push Not at h
    exact hlt.ne (slowR0_eq_fastR0_of_homogeneous_survival p h)
  · rintro ⟨i, hi⟩
    rw [fastR0_eq_phi_mul_of_eq_phi p hphi, slowR0_eq_phi_mul_of_eq_phi p hphi]
    refine mul_lt_mul_of_pos_left ?_ (p.hphi_pos 0)
    have hst : sTilde p i < sBar p i := (sTilde_lt_sBar_iff p i).mpr hi
    have hdenB : 0 < 1 - sBar p 1 * sBar p 2 := by
      nlinarith [sBar_pos p 1, sBar_lt_one p 1, sBar_pos p 2, sBar_lt_one p 2]
    have hdenT : 0 < 1 - sTilde p 1 * sTilde p 2 := by
      nlinarith [sTilde_pos p 1, sTilde_lt_one p 1, sTilde_pos p 2, sTilde_lt_one p 2]
    have hle0 := sTilde_le_sBar p 0
    have hle1 := sTilde_le_sBar p 1
    have hle2 := sTilde_le_sBar p 2
    have hnum_le : sTilde p 0 * sTilde p 1 ≤ sBar p 0 * sBar p 1 :=
      mul_le_mul hle0 hle1 (sTilde_pos p 1).le (sBar_pos p 0).le
    have hden_le : 1 - sBar p 1 * sBar p 2 ≤ 1 - sTilde p 1 * sTilde p 2 := by
      have hprod : sTilde p 1 * sTilde p 2 ≤ sBar p 1 * sBar p 2 :=
        mul_le_mul hle1 hle2 (sTilde_pos p 2).le (sBar_pos p 1).le
      linarith
    rw [div_lt_div_iff₀ hdenT hdenB]
    fin_cases i
    · change sTilde p 0 < sBar p 0 at hst
      have hnum_lt : sTilde p 0 * sTilde p 1 < sBar p 0 * sBar p 1 :=
        lt_of_lt_of_le (mul_lt_mul_of_pos_right hst (sTilde_pos p 1))
          (mul_le_mul_of_nonneg_left hle1 (sBar_pos p 0).le)
      exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hnum_lt hdenB)
        (mul_le_mul_of_nonneg_left hden_le (mul_pos (sBar_pos p 0) (sBar_pos p 1)).le)
    · change sTilde p 1 < sBar p 1 at hst
      have hnum_lt : sTilde p 0 * sTilde p 1 < sBar p 0 * sBar p 1 :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_right hle0 (sTilde_pos p 1).le)
          (mul_lt_mul_of_pos_left hst (sBar_pos p 0))
      exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hnum_lt hdenB)
        (mul_le_mul_of_nonneg_left hden_le (mul_pos (sBar_pos p 0) (sBar_pos p 1)).le)
    · change sTilde p 2 < sBar p 2 at hst
      have hprod_lt : sTilde p 1 * sTilde p 2 < sBar p 1 * sBar p 2 :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_right hle1 (sTilde_pos p 2).le)
          (mul_lt_mul_of_pos_left hst (sBar_pos p 1))
      have hden_lt : 1 - sBar p 1 * sBar p 2 < 1 - sTilde p 1 * sTilde p 2 := by linarith
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hnum_le hdenB.le)
        (mul_lt_mul_of_pos_left hden_lt (mul_pos (sBar_pos p 0) (sBar_pos p 1)))

/-- Repaired Proposition 7 (`\label{pr7}`, lines 1651–1687): when
`\phi^1 = \phi^2` and survival differs across patches in at least one stage,
`\tilde{R}_0 < \bar{R}_0` and there exists a nonempty open interval `I \subseteq (0, \infty)`
such that every common fecundity `\phi \in I` yields `\tilde{R}_0 < 1 < \bar{R}_0`. -/
theorem prop7_exists_interval_fastR0_lt_one_lt_slowR0 (p : ThreeStageTwoPatchRates)
    (hphi : p.phi 0 = p.phi 1) (hhet : ∃ i : Fin 3, p.s i 0 ≠ p.s i 1) :
    fastR0 p < slowR0 p ∧
      ∃ a b : ℝ, 0 < a ∧ a < b ∧
        ∀ (φ : ℝ) (hφ : 0 < φ), φ ∈ Set.Ioo a b →
          fastR0 (withCommonFecundity p φ hφ) < 1 ∧ 1 < slowR0 (withCommonFecundity p φ hφ) := by
  have hlt : fastR0 p < slowR0 p := (prop7_fastR0_lt_slowR0_iff p hphi).mpr hhet
  refine ⟨hlt, ?_⟩
  let cT := sTilde p 0 * sTilde p 1 / (1 - sTilde p 1 * sTilde p 2)
  let cB := sBar p 0 * sBar p 1 / (1 - sBar p 1 * sBar p 2)
  have hcT_pos : 0 < cT := div_pos (mul_pos (sTilde_pos p 0) (sTilde_pos p 1))
    (by nlinarith [sTilde_pos p 1, sTilde_lt_one p 1, sTilde_pos p 2, sTilde_lt_one p 2])
  have hcT_lt_cB : cT < cB := by
    rw [fastR0_eq_phi_mul_of_eq_phi p hphi, slowR0_eq_phi_mul_of_eq_phi p hphi] at hlt
    exact lt_of_mul_lt_mul_left hlt (p.hphi_pos 0).le
  have hcB_pos : 0 < cB := lt_trans hcT_pos hcT_lt_cB
  refine ⟨1 / cB, 1 / cT, one_div_pos.mpr hcB_pos, one_div_lt_one_div_of_lt hcT_pos hcT_lt_cB,
    fun φ hφ hφI => ?_⟩
  rw [fastR0_withCommonFecundity, slowR0_withCommonFecundity]
  constructor
  · exact (lt_div_iff₀ hcT_pos).mp hφI.2
  · exact (div_lt_iff₀ hcB_pos).mp hφI.1

/-- Concrete parameter set with equal survivals (`s_i^\alpha = 1/2`) and equal fecundities
(`\phi^\alpha = 1`) serving as a counterexample to the literal unguarded statement of
Proposition 7. -/
def prop7CounterexampleRates : ThreeStageTwoPatchRates where
  s _ _ := 1 / 2
  hs_pos _ _ := by norm_num
  hs_lt_one _ _ := by norm_num
  phi _ := 1
  hphi_pos _ := by norm_num
  c _ := 1
  hc_pos _ := by norm_num
  d _ := 1
  hd_pos _ := by norm_num
  v _ _ := 1 / 2
  hv_pos _ _ := by norm_num
  hv_sum _ := by norm_num

/-- Counterexample to the literal unguarded statement of Proposition 7 (`arXiv:2402.04803v1`,
lines 1651–1663): `prop7CounterexampleRates` satisfies all standing assumptions and
`\phi^1 = \phi^2`, yet `\tilde{R}_0 = \bar{R}_0` and no `\phi > 0` yields
`\tilde{R}_0 < 1 < \bar{R}_0`. -/
theorem prop7_counterexample_homogeneous_survival :
    prop7CounterexampleRates.phi 0 = prop7CounterexampleRates.phi 1 ∧
    fastR0 prop7CounterexampleRates = slowR0 prop7CounterexampleRates ∧
    ¬ (fastR0 prop7CounterexampleRates < slowR0 prop7CounterexampleRates) ∧
    ∀ (φ : ℝ) (hφ : 0 < φ),
      ¬ (fastR0 (withCommonFecundity prop7CounterexampleRates φ hφ) < 1 ∧
         1 < slowR0 (withCommonFecundity prop7CounterexampleRates φ hφ)) := by
  have hs : ∀ i, prop7CounterexampleRates.s i 0 = prop7CounterexampleRates.s i 1 := fun _ => rfl
  have heq := slowR0_eq_fastR0_of_homogeneous_survival prop7CounterexampleRates hs
  refine ⟨rfl, heq, heq.not_lt, fun φ hφ h => ?_⟩
  have hsφ : ∀ i, (withCommonFecundity prop7CounterexampleRates φ hφ).s i 0 =
      (withCommonFecundity prop7CounterexampleRates φ hφ).s i 1 := fun i => by simpa using hs i
  have heqφ := slowR0_eq_fastR0_of_homogeneous_survival
    (withCommonFecundity prop7CounterexampleRates φ hφ) hsφ
  linarith [h.1, h.2, heqφ]

/-! ### 5. Reversal example (`\bar{R}_0 < 1 < \tilde{R}_0`, lines 1692–1708) -/

/-- Exact formula for `\tilde{R}_0 - \bar{R}_0` in the reversal example of Section 4.2
(lines 1692–1700, correcting the typographical misprint `s_1^2 = 0.7` to `s_2^1 = 0.7`). -/
theorem reversal_example_diff_formula (p : ThreeStageTwoPatchRates) {s₁ φ α : ℝ}
    (hs00 : p.s 0 0 = s₁) (hs01 : p.s 0 1 = s₁)
    (hs10 : p.s 1 0 = 7 / 10) (hs11 : p.s 1 1 = 1 / 2)
    (hs20 : p.s 2 0 = 4 / 5) (hs21 : p.s 2 1 = 4 / 5)
    (hv10 : p.v 1 0 = 1 / 2)
    (hphi0 : p.phi 0 = φ) (hphi1 : p.phi 1 = α * φ) :
    fastR0 p - slowR0 p =
      s₁ * φ *
        ((5 * Real.sqrt 35 / (100 - 8 * Real.sqrt 35) - 25 / 52) * α +
          (5 * Real.sqrt 35 / (100 - 8 * Real.sqrt 35) - 35 / 52)) := by
  have hv11 : p.v 1 1 = 1 / 2 := by linarith [p.hv_sum 1]
  have hsB0 : sBar p 0 = s₁ := by
    rw [sBar_eq_of_homogeneous_survival p (hs00.trans hs01.symm), hs00]
  have hsT0 : sTilde p 0 = s₁ := by
    rw [sTilde_eq_of_homogeneous_survival p (hs00.trans hs01.symm), hs00]
  have hsB2 : sBar p 2 = 4 / 5 := by
    rw [sBar_eq_of_homogeneous_survival p (hs20.trans hs21.symm), hs20]
  have hsT2 : sTilde p 2 = 4 / 5 := by
    rw [sTilde_eq_of_homogeneous_survival p (hs20.trans hs21.symm), hs20]
  have hsB1 : sBar p 1 = 3 / 5 := by rw [sBar_def, hs10, hs11, hv10, hv11]; norm_num
  have hsT1 : sTilde p 1 = Real.sqrt 35 / 10 := by
    rw [sTilde_def, hs10, hs11, hv10, hv11, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
      ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 7 / 10)]
    have h35 : (7 : ℝ) / 10 * (1 / 2) = 35 / 100 := by norm_num
    rw [h35, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 35)]
    have h100 : Real.sqrt 100 = 10 := by
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h100]
  have hden_pos : 0 < (100 : ℝ) - 8 * Real.sqrt 35 := by
    have hsq : Real.sqrt 35 ^ 2 = 35 := Real.sq_sqrt (by norm_num)
    have hpos : 0 ≤ Real.sqrt 35 := Real.sqrt_nonneg 35
    nlinarith
  have hden_ne : (100 : ℝ) - 8 * Real.sqrt 35 ≠ 0 := hden_pos.ne'
  have hbB : bBar p = φ * (7 / 20 + α / 4) := by
    rw [bBar_def, hphi0, hphi1, hs10, hs11, hv10, hv11]; ring
  have hbT : bTilde p = Real.sqrt 35 / 20 * φ * (1 + α) := by
    rw [bTilde_def, hsT1, hphi0, hphi1, hv10, hv11]; ring
  rw [fastR0_def, slowR0_def, hbT, hbB, hsT0, hsT1, hsT2, hsB0, hsB1, hsB2]
  have h1 : 1 - Real.sqrt 35 / 10 * (4 / 5) = (100 - 8 * Real.sqrt 35) / 100 := by ring
  rw [h1]
  field_simp [hden_ne]
  ring

/-- Reversal inequality `\bar{R}_0 < \tilde{R}_0` for `\alpha > (65 \sqrt{35} + 14) / 289`
(lines 1701–1702). -/
theorem reversal_example_slowR0_lt_fastR0 (p : ThreeStageTwoPatchRates) {s₁ φ α : ℝ}
    (hs00 : p.s 0 0 = s₁) (hs01 : p.s 0 1 = s₁)
    (hs10 : p.s 1 0 = 7 / 10) (hs11 : p.s 1 1 = 1 / 2)
    (hs20 : p.s 2 0 = 4 / 5) (hs21 : p.s 2 1 = 4 / 5)
    (hv10 : p.v 1 0 = 1 / 2)
    (hphi0 : p.phi 0 = φ) (hphi1 : p.phi 1 = α * φ)
    (hα : (65 * Real.sqrt 35 + 14) / 289 < α) :
    slowR0 p < fastR0 p := by
  have hdiff := reversal_example_diff_formula p hs00 hs01 hs10 hs11 hs20 hs21 hv10 hphi0 hphi1
  have hs₁_pos : 0 < s₁ := hs00 ▸ p.hs_pos 0 0
  have hφ_pos : 0 < φ := hphi0 ▸ p.hphi_pos 0
  have hsq : Real.sqrt 35 ^ 2 = 35 := Real.sq_sqrt (by norm_num)
  have hsr_pos : 0 < Real.sqrt 35 := Real.sqrt_pos.mpr (by norm_num)
  have hden_pos : 0 < 100 - 8 * Real.sqrt 35 := by nlinarith
  have hden_ne : (100 : ℝ) - 8 * Real.sqrt 35 ≠ 0 := hden_pos.ne'
  have hidA : 5 * Real.sqrt 35 / (100 - 8 * Real.sqrt 35) - 25 / 52 =
      (115 * Real.sqrt 35 - 625) / (13 * (100 - 8 * Real.sqrt 35)) := by
    rw [div_sub_div _ _ hden_ne (by norm_num : (52 : ℝ) ≠ 0)]
    rw [div_eq_div_iff (mul_ne_zero hden_ne (by norm_num)) (mul_ne_zero (by norm_num) hden_ne)]
    ring
  have hidB : 5 * Real.sqrt 35 / (100 - 8 * Real.sqrt 35) - 35 / 52 =
      (135 * Real.sqrt 35 - 875) / (13 * (100 - 8 * Real.sqrt 35)) := by
    rw [div_sub_div _ _ hden_ne (by norm_num : (52 : ℝ) ≠ 0)]
    rw [div_eq_div_iff (mul_ne_zero hden_ne (by norm_num)) (mul_ne_zero (by norm_num) hden_ne)]
    ring
  have hcoeff_pos : 0 < 5 * Real.sqrt 35 / (100 - 8 * Real.sqrt 35) - 25 / 52 := by
    have hnum : 0 < 115 * Real.sqrt 35 - 625 := by nlinarith
    rw [hidA]
    exact div_pos hnum (by positivity)
  have hfactor :
      (5 * Real.sqrt 35 / (100 - 8 * Real.sqrt 35) - 25 / 52) * α +
        (5 * Real.sqrt 35 / (100 - 8 * Real.sqrt 35) - 35 / 52) =
      (5 * Real.sqrt 35 / (100 - 8 * Real.sqrt 35) - 25 / 52) *
        (α - (65 * Real.sqrt 35 + 14) / 289) := by
    rw [hidA, hidB]
    have hpoly :
        (115 * Real.sqrt 35 - 625) * (65 * Real.sqrt 35 + 14) +
          289 * (135 * Real.sqrt 35 - 875) = 0 := by
      linear_combination 7475 * hsq
    have h13 : (13 * (100 - 8 * Real.sqrt 35)) ≠ 0 := mul_ne_zero (by norm_num) hden_ne
    have hsub :
        (115 * Real.sqrt 35 - 625) / (13 * (100 - 8 * Real.sqrt 35)) * α +
          (135 * Real.sqrt 35 - 875) / (13 * (100 - 8 * Real.sqrt 35)) -
        (115 * Real.sqrt 35 - 625) / (13 * (100 - 8 * Real.sqrt 35)) *
          (α - (65 * Real.sqrt 35 + 14) / 289) =
        ((115 * Real.sqrt 35 - 625) * (65 * Real.sqrt 35 + 14) +
          289 * (135 * Real.sqrt 35 - 875)) / (289 * (13 * (100 - 8 * Real.sqrt 35))) := by
      field_simp [h13]
      ring
    rw [hpoly, zero_div] at hsub
    linarith
  have hpos : 0 < fastR0 p - slowR0 p := by
    rw [hdiff, hfactor]
    exact mul_pos (mul_pos hs₁_pos hφ_pos) (mul_pos hcoeff_pos (sub_pos.mpr hα))
  linarith

/-- Concrete family of parameter sets for the Section 4.2 reversal example (lines 1692–1708). -/
def reversalRates (s₁ : ℝ) (hs₁₀ : 0 < s₁) (hs₁₁ : s₁ < 1)
    (φ : ℝ) (hφ : 0 < φ) (α : ℝ) (hα : 0 < α) : ThreeStageTwoPatchRates where
  s
    | 0, _ => s₁
    | 1, 0 => 7 / 10
    | 1, 1 => 1 / 2
    | 2, _ => 4 / 5
  hs_pos i β := by fin_cases i <;> fin_cases β <;> dsimp only <;> linarith
  hs_lt_one i β := by fin_cases i <;> fin_cases β <;> dsimp only <;> linarith
  phi
    | 0 => φ
    | 1 => α * φ
  hphi_pos β := by
    fin_cases β
    · exact hφ
    · exact mul_pos hα hφ
  c _ := 1
  hc_pos _ := by norm_num
  d _ := 1
  hd_pos _ := by norm_num
  v _ _ := 1 / 2
  hv_pos _ _ := by norm_num
  hv_sum _ := by norm_num

/-- Reversal survival/extinction gap (lines 1702–1708): for any `s_1 \in (0, 1)` and
`\alpha > (65 \sqrt{35} + 14) / 289`, there exists a nonempty open interval of fecundity values
`\phi > 0` for which `\bar{R}_0 < 1 < \tilde{R}_0`. -/
theorem reversal_example_exists_slowR0_lt_one_lt_fastR0 {s₁ α : ℝ}
    (hs₁₀ : 0 < s₁) (hs₁₁ : s₁ < 1) (hα : (65 * Real.sqrt 35 + 14) / 289 < α) :
    ∃ (hα_pos : 0 < α) (a b : ℝ), 0 < a ∧ a < b ∧
      ∀ (φ : ℝ) (hφ : 0 < φ), φ ∈ Set.Ioo a b →
        slowR0 (reversalRates s₁ hs₁₀ hs₁₁ φ hφ α hα_pos) < 1 ∧
        1 < fastR0 (reversalRates s₁ hs₁₀ hs₁₁ φ hφ α hα_pos) := by
  have hα_pos : 0 < α := lt_trans (by positivity) hα
  let p1 := reversalRates s₁ hs₁₀ hs₁₁ 1 one_pos α hα_pos
  have hlt1 : slowR0 p1 < fastR0 p1 :=
    reversal_example_slowR0_lt_fastR0 p1 rfl rfl rfl rfl rfl rfl rfl rfl
      (by simp [p1, reversalRates]) hα
  have hs_pos : 0 < slowR0 p1 := slowR0_pos p1
  have hf_pos : 0 < fastR0 p1 := fastR0_pos p1
  refine ⟨hα_pos, 1 / fastR0 p1, 1 / slowR0 p1, one_div_pos.mpr hf_pos,
    one_div_lt_one_div_of_lt hs_pos hlt1, fun φ hφ hφI => ?_⟩
  have hscaleS : slowR0 (reversalRates s₁ hs₁₀ hs₁₁ φ hφ α hα_pos) = φ * slowR0 p1 := by
    simp only [slowR0_def, bBar_def, sBar_def, p1, reversalRates]; ring
  have hscaleF : fastR0 (reversalRates s₁ hs₁₀ hs₁₁ φ hφ α hα_pos) = φ * fastR0 p1 := by
    simp only [fastR0_def, bTilde_def, sTilde_def, p1, reversalRates]; ring
  rw [hscaleS, hscaleF]
  exact ⟨(lt_div_iff₀ hs_pos).mp hφI.2, (div_lt_iff₀ hf_pos).mp hφI.1⟩

/-! ### 6. Concrete intended-domain witnesses (Propositions 3–4 and Figures 2, 3, 10) -/

/-- Concrete intended-domain parameter set demonstrating Proposition 3: both isolated patches are
extinct (`R_0^1 = R_0^2 = 8/15 < 1`), while fast dispersal sustains both reduced models
(`1 < \tilde{R}_0 \le \bar{R}_0`). -/
def prop3WitnessRates : ThreeStageTwoPatchRates where
  s
    | 0, 0 => 4 / 5
    | 0, 1 => 1 / 5
    | _, _ => 1 / 2
  hs_pos i α := by fin_cases i <;> fin_cases α <;> norm_num
  hs_lt_one i α := by fin_cases i <;> fin_cases α <;> norm_num
  phi
    | 0 => 1
    | 1 => 4
  hphi_pos α := by fin_cases α <;> norm_num
  c _ := 1
  hc_pos _ := by norm_num
  d _ := 1
  hd_pos _ := by norm_num
  v
    | 0, 0 => 3 / 4
    | 0, 1 => 1 / 4
    | 1, 0 => 1 / 4
    | 1, 1 => 3 / 4
    | 2, _ => 1 / 2
  hv_pos i α := by fin_cases i <;> fin_cases α <;> norm_num
  hv_sum i := by fin_cases i <;> norm_num

/-- Non-vacuity witness for Proposition 3: `R_0^1 < 1` and `R_0^2 < 1`, yet
`1 < \tilde{R}_0` and `1 < \bar{R}_0`. -/
theorem prop3_witness_local_extinction_global_survival :
    localR0 prop3WitnessRates 0 < 1 ∧ localR0 prop3WitnessRates 1 < 1 ∧
    1 < fastR0 prop3WitnessRates ∧ 1 < slowR0 prop3WitnessRates := by
  have hR0 : localR0 prop3WitnessRates 0 < 1 := by
    rw [localR0_def]; simp only [prop3WitnessRates]; norm_num
  have hR1 : localR0 prop3WitnessRates 1 < 1 := by
    rw [localR0_def]; simp only [prop3WitnessRates]; norm_num
  have hsT0 : (1 / 2 : ℝ) < sTilde prop3WitnessRates 0 := by
    have hpow : (sTilde prop3WitnessRates 0) ^ (4 : ℕ) = 64 / 625 := by
      rw [sTilde_def, mul_pow]
      simp only [prop3WitnessRates]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4 / 5),
        ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 5)]
      norm_num
    have hlt : ((1 / 2 : ℝ)) ^ (4 : ℕ) < (sTilde prop3WitnessRates 0) ^ (4 : ℕ) := by
      rw [hpow]; norm_num
    by_contra h
    push Not at h
    have hle := pow_le_pow_left₀ (sTilde_pos prop3WitnessRates 0).le h 4
    linarith
  have hsT1 : sTilde prop3WitnessRates 1 = 1 / 2 :=
    sTilde_eq_of_homogeneous_survival prop3WitnessRates rfl
  have hsT2 : sTilde prop3WitnessRates 2 = 1 / 2 :=
    sTilde_eq_of_homogeneous_survival prop3WitnessRates rfl
  have hfast : 1 < fastR0 prop3WitnessRates := by
    rw [fastR0_def, bTilde_def, hsT1, hsT2]
    have hval : (1 / 2 : ℝ) *
        (prop3WitnessRates.phi 0 * prop3WitnessRates.v 1 0 +
          prop3WitnessRates.phi 1 * prop3WitnessRates.v 1 1) = 13 / 8 := by
      simp only [prop3WitnessRates]; norm_num
    rw [hval, one_lt_div (by norm_num : (0 : ℝ) < 1 - 1 / 2 * (1 / 2))]
    linarith
  have hslow : 1 < slowR0 prop3WitnessRates :=
    lt_of_lt_of_le hfast (fastR0_le_slowR0_of_eq_survival23 prop3WitnessRates rfl rfl)
  exact ⟨hR0, hR1, hfast, hslow⟩

/-- Concrete intended-domain parameter set demonstrating Proposition 4: both isolated patches are
viable (`R_0^1 = R_0^2 = 32/15 > 1`), while fast dispersal drives both reduced models to
extinction (`\tilde{R}_0 \le \bar{R}_0 < 1`). -/
def prop4WitnessRates : ThreeStageTwoPatchRates where
  s
    | 0, 0 => 4 / 5
    | 0, 1 => 1 / 5
    | _, _ => 1 / 2
  hs_pos i α := by fin_cases i <;> fin_cases α <;> norm_num
  hs_lt_one i α := by fin_cases i <;> fin_cases α <;> norm_num
  phi
    | 0 => 4
    | 1 => 16
  hphi_pos α := by fin_cases α <;> norm_num
  c _ := 1
  hc_pos _ := by norm_num
  d _ := 1
  hd_pos _ := by norm_num
  v
    | 0, 0 => 1 / 10
    | 0, 1 => 9 / 10
    | 1, 0 => 9 / 10
    | 1, 1 => 1 / 10
    | 2, _ => 1 / 2
  hv_pos i α := by fin_cases i <;> fin_cases α <;> norm_num
  hv_sum i := by fin_cases i <;> norm_num

/-- Non-vacuity witness for Proposition 4: `1 < R_0^1` and `1 < R_0^2`, yet
`\tilde{R}_0 < 1` and `\bar{R}_0 < 1`. -/
theorem prop4_witness_local_survival_global_extinction :
    1 < localR0 prop4WitnessRates 0 ∧ 1 < localR0 prop4WitnessRates 1 ∧
    fastR0 prop4WitnessRates < 1 ∧ slowR0 prop4WitnessRates < 1 := by
  have hR0 : 1 < localR0 prop4WitnessRates 0 := by
    rw [localR0_def]; simp only [prop4WitnessRates]; norm_num
  have hR1 : 1 < localR0 prop4WitnessRates 1 := by
    rw [localR0_def]; simp only [prop4WitnessRates]; norm_num
  have hslow : slowR0 prop4WitnessRates < 1 := by
    rw [slowR0_def, bBar_def, sBar_def, sBar_def, sBar_def]
    simp only [prop4WitnessRates]; norm_num
  have hfast : fastR0 prop4WitnessRates < 1 :=
    lt_of_le_of_lt (fastR0_le_slowR0_of_eq_survival23 prop4WitnessRates rfl rfl) hslow
  exact ⟨hR0, hR1, hfast, hslow⟩

/-- Parameter instantiation from Figure 2 (lines 1547–1549): `s_1 = s_2 = s_3 = 0.5`, `c = 1`,
`d = 10`, `\phi = 3.1`, `v_1^1 = 0.3`, `v_2^1 = 7/8`, `v_3^1 = 1/8`. -/
def fig2Rates : ThreeStageTwoPatchRates where
  s _ _ := 1 / 2
  hs_pos _ _ := by norm_num
  hs_lt_one _ _ := by norm_num
  phi _ := 31 / 10
  hphi_pos _ := by norm_num
  c _ := 1
  hc_pos _ := by norm_num
  d _ := 10
  hd_pos _ := by norm_num
  v
    | 0, 0 => 3 / 10
    | 0, 1 => 7 / 10
    | 1, 0 => 7 / 8
    | 1, 1 => 1 / 8
    | 2, 0 => 1 / 8
    | 2, 1 => 7 / 8
  hv_pos i α := by fin_cases i <;> fin_cases α <;> norm_num
  hv_sum i := by fin_cases i <;> norm_num

/-- Figure 2 verification (Proposition 5): `\bar{R}_0 > 1` (viable population), local reproductive
synchrony (`a_-^1 > 0`), and global reproductive asynchrony (`\bar{a}_- < 0`,
`\tilde{a}_- < 0`). -/
theorem fig2_local_synchrony_to_global_asynchrony :
    1 < slowR0 fig2Rates ∧ 0 < localAMinus fig2Rates 0 ∧
    aBarMinus fig2Rates < 0 ∧ aTildeMinus fig2Rates < 0 := by
  have hs : ∀ i, fig2Rates.s i 0 = fig2Rates.s i 1 := fun _ => rfl
  have hR : 1 < slowR0 fig2Rates := by
    rw [slowR0_def, bBar_def, sBar_def, sBar_def, sBar_def]
    simp only [fig2Rates]; norm_num
  have hloc : 0 < localAMinus fig2Rates 0 := by
    rw [localAMinus_def]; simp only [fig2Rates]; norm_num
  have hbar : aBarMinus fig2Rates < 0 := by
    rw [aBarMinus_eq_homogeneous fig2Rates hs rfl rfl rfl]
    simp only [fig2Rates]; norm_num
  have htilde : aTildeMinus fig2Rates < 0 := by
    rw [aTildeMinus_eq_s2_mul_aBarMinus fig2Rates hs]
    exact mul_neg_of_pos_of_neg (fig2Rates.hs_pos 1 0) hbar
  exact ⟨hR, hloc, hbar, htilde⟩

/-- Parameter instantiation from Figure 3 (lines 1614–1616): `s_1 = s_2 = s_3 = 0.5`, `c = 1`,
`d = 5.5`, `\phi = 3.0003`, `v_1^1 = 0.3`, `v_2^1 = 3/8`, `v_3^1 = 1/8`. -/
def fig3Rates : ThreeStageTwoPatchRates where
  s _ _ := 1 / 2
  hs_pos _ _ := by norm_num
  hs_lt_one _ _ := by norm_num
  phi _ := 30003 / 10000
  hphi_pos _ := by norm_num
  c _ := 1
  hc_pos _ := by norm_num
  d _ := 11 / 2
  hd_pos _ := by norm_num
  v
    | 0, 0 => 3 / 10
    | 0, 1 => 7 / 10
    | 1, 0 => 3 / 8
    | 1, 1 => 5 / 8
    | 2, 0 => 1 / 8
    | 2, 1 => 7 / 8
  hv_pos i α := by fin_cases i <;> fin_cases α <;> norm_num
  hv_sum i := by fin_cases i <;> norm_num

/-- Figure 3 verification (Proposition 6): `\bar{R}_0 > 1` (viable population), local reproductive
asynchrony (`a_-^1 < 0`), and global reproductive synchrony (`\bar{a}_- > 0`,
`\tilde{a}_- > 0`). -/
theorem fig3_local_asynchrony_to_global_synchrony :
    1 < slowR0 fig3Rates ∧ localAMinus fig3Rates 0 < 0 ∧
    0 < aBarMinus fig3Rates ∧ 0 < aTildeMinus fig3Rates := by
  have hs : ∀ i, fig3Rates.s i 0 = fig3Rates.s i 1 := fun _ => rfl
  have hR : 1 < slowR0 fig3Rates := by
    rw [slowR0_def, bBar_def, sBar_def, sBar_def, sBar_def]
    simp only [fig3Rates]; norm_num
  have hloc : localAMinus fig3Rates 0 < 0 := by
    rw [localAMinus_def]; simp only [fig3Rates]; norm_num
  have hbar : 0 < aBarMinus fig3Rates := by
    rw [aBarMinus_eq_homogeneous fig3Rates hs rfl rfl rfl]
    simp only [fig3Rates]; norm_num
  have htilde : 0 < aTildeMinus fig3Rates := by
    rw [aTildeMinus_eq_s2_mul_aBarMinus fig3Rates hs]
    exact mul_pos (fig3Rates.hs_pos 1 0) hbar
  exact ⟨hR, hloc, hbar, htilde⟩

/-- Parameter instantiation from Figure 10 (lines 1285–1287): `s_1^1 = 0.3`, `s_2^1 = 0.47`,
`s_3^1 = 0.7`, `s_i^2 = 0.5`, `\phi^1 = 3.8`, `\phi^2 = 3.5`, `c = 1`, `d^1 = 5.3`, `d^2 = 5.6`,
`v_1^1 = 0.3`, `v_2^1 = 0.25`, `v_3^1 = 0.1`. -/
def fig10Rates : ThreeStageTwoPatchRates where
  s
    | 0, 0 => 3 / 10
    | 1, 0 => 47 / 100
    | 2, 0 => 7 / 10
    | 0, 1 => 1 / 2
    | 1, 1 => 1 / 2
    | 2, 1 => 1 / 2
  hs_pos i α := by fin_cases i <;> fin_cases α <;> norm_num
  hs_lt_one i α := by fin_cases i <;> fin_cases α <;> norm_num
  phi
    | 0 => 38 / 10
    | 1 => 35 / 10
  hphi_pos α := by fin_cases α <;> norm_num
  c _ := 1
  hc_pos _ := by norm_num
  d
    | 0 => 53 / 10
    | 1 => 56 / 10
  hd_pos α := by fin_cases α <;> norm_num
  v
    | 0, 0 => 3 / 10
    | 0, 1 => 7 / 10
    | 1, 0 => 1 / 4
    | 1, 1 => 3 / 4
    | 2, 0 => 1 / 10
    | 2, 1 => 9 / 10
  hv_pos i α := by fin_cases i <;> fin_cases α <;> norm_num
  hv_sum i := by fin_cases i <;> norm_num

private lemma lt_of_pow_lt_pow {a b : ℝ} {n : ℕ} (hb : 0 ≤ b) (h : a ^ n < b ^ n) : a < b := by
  by_contra hle
  push Not at hle
  exact h.not_ge (pow_le_pow_left₀ hb hle n)

/-- Figure 10 verification: the heterogeneous fast-survival parameter set satisfies both
`1 < \tilde{R}_0` and `0 < \tilde{a}_-` (supporting the synchronous 2-cycle illustrated in
Figure 10). -/
theorem fig10_survival_and_synchrony :
    1 < fastR0 fig10Rates ∧ 0 < aTildeMinus fig10Rates := by
  have hs0 : (3 / 7 : ℝ) < sTilde fig10Rates 0 := by
    apply lt_of_pow_lt_pow (n := 10) (sTilde_pos fig10Rates 0).le
    have hpow : (sTilde fig10Rates 0) ^ (10 : ℕ) = 27 / 128000 := by
      rw [sTilde_def, mul_pow]
      simp only [fig10Rates]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 10),
        ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      norm_num
    rw [hpow]; norm_num
  have hs1 : (49 / 100 : ℝ) < sTilde fig10Rates 1 := by
    apply lt_of_pow_lt_pow (n := 4) (sTilde_pos fig10Rates 1).le
    have hpow : (sTilde fig10Rates 1) ^ (4 : ℕ) = 47 / 800 := by
      rw [sTilde_def, mul_pow]
      simp only [fig10Rates]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 47 / 100),
        ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      norm_num
    rw [hpow]; norm_num
  have hs2_lo : (51 / 100 : ℝ) < sTilde fig10Rates 2 := by
    apply lt_of_pow_lt_pow (n := 10) (sTilde_pos fig10Rates 2).le
    have hpow : (sTilde fig10Rates 2) ^ (10 : ℕ) = 7 / 5120 := by
      rw [sTilde_def, mul_pow]
      simp only [fig10Rates]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 7 / 10),
        ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      norm_num
    rw [hpow]; norm_num
  have hs2_hi : sTilde fig10Rates 2 ≤ 52 / 100 := by
    have hbar : sBar fig10Rates 2 = 52 / 100 := by
      rw [sBar_def]; simp only [fig10Rates]; norm_num
    linarith [sTilde_le_sBar fig10Rates 2]
  have hs0_pos := sTilde_pos fig10Rates 0
  have hs1_pos := sTilde_pos fig10Rates 1
  have hs2_pos := sTilde_pos fig10Rates 2
  have hs1_lt1 := sTilde_lt_one fig10Rates 1
  have hs2_lt1 := sTilde_lt_one fig10Rates 2
  have hprod_lo : (2499 / 10000 : ℝ) < sTilde fig10Rates 1 * sTilde fig10Rates 2 := by nlinarith
  have hden_pos : 0 < 1 - sTilde fig10Rates 1 * sTilde fig10Rates 2 := by nlinarith
  have hbT : bTilde fig10Rates = sTilde fig10Rates 1 * (143 / 40) := by
    rw [bTilde_def]; simp only [fig10Rates]; ring
  constructor
  · rw [fastR0_def, hbT, one_lt_div hden_pos]
    nlinarith
  · rw [aTildeMinus_eq, hbT]
    have h1 :
        (fig10Rates.phi 0 * sTilde fig10Rates 1 ^ 2 * fig10Rates.c 0 * fig10Rates.v 1 0 ^ 2 +
          fig10Rates.phi 1 * sTilde fig10Rates 1 ^ 2 * fig10Rates.c 1 * fig10Rates.v 1 1 ^ 2) /
          (sTilde fig10Rates 1 * (143 / 40)) =
        sTilde fig10Rates 1 * (353 / 572) := by
      simp only [fig10Rates]
      field_simp [hs1_pos.ne']
      ring
    have h2 :
        fig10Rates.v 2 0 * fig10Rates.d 0 * fig10Rates.v 1 0 +
          fig10Rates.v 2 1 * fig10Rates.d 1 * fig10Rates.v 1 1 = 313 / 80 := by
      simp only [fig10Rates]; norm_num
    rw [h1, h2]
    have hfac :
        -(1 - sTilde fig10Rates 1 * sTilde fig10Rates 2) * sTilde fig10Rates 0 *
            (sTilde fig10Rates 1 * (353 / 572)) +
          sTilde fig10Rates 0 * sTilde fig10Rates 1 ^ 2 * sTilde fig10Rates 2 *
            (1 - sTilde fig10Rates 2) * (313 / 80) =
        sTilde fig10Rates 0 * sTilde fig10Rates 1 *
          (sTilde fig10Rates 1 * sTilde fig10Rates 2 * (1 - sTilde fig10Rates 2) * (313 / 80) -
            (1 - sTilde fig10Rates 1 * sTilde fig10Rates 2) * (353 / 572)) := by ring
    rw [hfac]
    refine mul_pos (mul_pos hs0_pos hs1_pos) ?_
    have hterm1 : (2499 / 10000 : ℝ) * (48 / 100) * (313 / 80) <
        sTilde fig10Rates 1 * sTilde fig10Rates 2 * (1 - sTilde fig10Rates 2) * (313 / 80) := by
      have h12 : (2499 / 10000 : ℝ) * (48 / 100) <
          (sTilde fig10Rates 1 * sTilde fig10Rates 2) * (1 - sTilde fig10Rates 2) := by
        nlinarith
      linarith
    linarith

end Papers.arxiv_2402_04803
