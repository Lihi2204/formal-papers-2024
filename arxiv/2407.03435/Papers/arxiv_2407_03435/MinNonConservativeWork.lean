module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Ríos-Monje, C. A. Plata, D.
   Guéry-Odelin, A. Prados, "Optimal synchronisation to a limit cycle", arXiv:2407.03435,
   https://arxiv.org/abs/2407.03435v2, DOI: https://doi.org/10.1063/5.0227287. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_03435.BoundaryLayer
public import Papers.arxiv_2407_03435.LimitCycleGeometry
public import TauCeti.MeasureTheory.Integral.IntervalIntegral.CauchySchwarz

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Topology.Order.IntermediateValue

/-!
# Minimum Non-Conservative Work, Transversality, Speed Limits, and Liénard Generalization

Formalization of Sections 2 (footnotes), 3.1 (branch connectivity), 3.3 (`T1`–`T3`
transversality), 3.4–3.5 (`x₁f^opt`, `W_nc^min`, small-damping limit, speed-limit
inequalities, achievability, `x₂₀`-independence, monotonicity, and asymptotics), and 4.1
(`lienardG` global FTC and driven Liénard generalization) of `arXiv:2407.03435v2`
(`RPGyP24-Chaos-v2.tex`), proved under standard Lean axioms:

1. Global differentiability `hasDerivAt_lienardG` of `lienardG h b` on all of `ℝ` (including
   at the dissipative boundaries `±b` and inside `|x| < b`), connected-branch IVT on
   `{|x₁| ≥ b}`, sign indefiniteness of `W_nc`, and fixed-endpoint equivalence of `W` and
   `W_nc`.
2. Global Cauchy–Schwarz lower bound `μ (g(x₁f) - g(x₁₀))² / t_f ≤ W_nc` for piecewise-`C¹`
   trajectories in `{|x₁| ≥ b}`, driven Liénard trajectories, and the van der Pol special case.
3. Transversality inner product and trichotomy (`T1`–`T3`) on variable limit-cycle endpoints.
4. Optimal endpoint `optFinalPosWnc`, minimal work `minWnc`, scaled work `minWncScaled`,
   small-damping limit `smallDampingMinWnc`, global optimality `minWnc ≤ W_nc`, time–work
   speed-limit inequalities, achievability on limit-cycle branches via `smoothedELTraj`, and
   exact EL attainment `nonConservativeWork_minWnc_EL`.
5. Qualitative behavior: `x₂₀`-independence of the infimal work, monotonicity and `s_f → ∞`
   decay, monotonicity in `|x₁₀|` on `[x_LC^{max}, ∞)`, and `|x₁₀| → ∞` divergence for the
   van der Pol oscillator.

## Main declarations

* `Papers.arxiv_2407_03435.hasDerivAt_lienardG`: global FTC `g'(x) = √(h(x))` on `ℝ`.
* `Papers.arxiv_2407_03435.conservativeOrbitHalfWork`,
  `conservativeOrbitHalfWork_eq_zero_imp_gt_root`, `four_mul_conservativeOrbitHalfWork_vanDerPol`:
  small-damping Liénard conservative closed-orbit work integral (Section 4.1, line 564).
* `Papers.arxiv_2407_03435.mem_same_branch_of_abs_ge_of_continuousOn`: branch connectivity.
* `Papers.arxiv_2407_03435.min_nonConservativeWork_le_of_dissipative`: Cauchy–Schwarz bound.
* `Papers.arxiv_2407_03435.transversality_T1_T2_T3`: transversality trichotomy.
* `Papers.arxiv_2407_03435.optFinalPosWnc`, `minWnc`, `minWncScaled`, `smallDampingMinWnc`.
* `Papers.arxiv_2407_03435.minWnc_le_nonConservativeWork`, `speedLimit_Wnc`, `speedLimit_time`.
* `Papers.arxiv_2407_03435.minWnc_achievable_on_limitCycle`, `nonConservativeWork_minWnc_EL`.
* `Papers.arxiv_2407_03435.sInf_nonConservativeWork_eq_minWnc`.

## Source correspondence

* `RPGyP24-Chaos-v2.tex` (`arXiv:2407.03435v2`):
  - Section 2 (`\label{sec:model-basic-eqs}`, lines 195, 206): Footnotes 1 & 2.
  - Section 3.1 (`\label{sec:EL-equation}`, line 319): connected branch `|x₁| ≥ 1`, `sgn(x₁₀)`.
  - Section 3.3 (`\label{sec:transvers-cond-var-endpoint}`, lines 377–394):
    `\eqref{eq:p1tf-trans}`, `\ref{item1}`–`\ref{item3}` (`T1`–`T3`).
  - Section 3.4 (`\label{sec:min-non-conserv-work}`, lines 403–437): `\eqref{eq:xf-opt}`,
    `\eqref{eq:W-min-unbounded}`, `\eqref{eq:W-min-unbounded-v2}`,
    `\eqref{eq:W-min-unbounded-small-mu}`.
  - Section 3.5 (`\label{sec:phys-interpret-1}`, lines 441–488): monotonicity, speed limits,
    branch achievability, `x₂₀`-independence, asymptotics.
  - Section 4.1 (`\label{sec:lienard-eq}`, lines 510–565): Liénard generalization.

## Formalization Notes

* Equations `\eqref{eq:W-min-unbounded}`, `\eqref{eq:W-min-unbounded-v2}`,
  `\eqref{eq:W-min-unbounded-small-mu}`, and the speed-limit displays (lines 422, 431, 435,
  477, 481, 485) propagate the spurious factor `4` in the denominator from `\eqref{eq:Wnc-min}`
  (line 405). With `g'(x) = √(h(x))`, Cauchy–Schwarz yields `[g(x_LC^{max}) - g(|x₁₀|)]² / s_f`
  with denominator coefficient `1`, repaired in `minWnc`, `minWncScaled`, `smallDampingMinWnc`,
  `speedLimit_Wnc`, and `speedLimit_time`.
-/

public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2407_03435

/-! ### 1. Global FTC for `lienardG`, Branch Connectivity, and Sign/Work Equivalence -/

section GlobalFTCAndConnectivity

private lemma even_eq_abs {h : ℝ → ℝ} (heven : Function.Even h) (x : ℝ) : h x = h |x| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_nonpos hx, heven x]

private lemma hasDerivAt_lienardG_root {h : ℝ → ℝ} {b : ℝ}
    (hh : Continuous h) (hb : HasUniquePositiveRoot h b) :
    HasDerivAt (lienardG h b) (Real.sqrt (h b)) b := by
  have hsqrt_b : Real.sqrt (h b) = 0 := by rw [hb.root, Real.sqrt_zero]
  rw [hsqrt_b, hasDerivAt_iff_tendsto_slope]
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hcont : ContinuousAt (fun s ↦ Real.sqrt (h s)) b :=
    (Real.continuous_sqrt.comp hh).continuousAt
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (half_pos hε)
  refine ⟨min δ₁ b, lt_min hδ₁ hb.pos, fun t ht_ne ht_ball ↦ ?_⟩
  rw [Real.dist_eq] at ht_ball ⊢
  rw [sub_zero]
  rcases lt_or_gt_of_ne ht_ne with hlt | hgt
  · have h_abs_le : |t| ≤ b :=
      abs_le.mpr ⟨by linarith [(abs_lt.mp ht_ball).1, min_le_right δ₁ b, hb.pos], hlt.le⟩
    rw [slope_def_field, lienardG_eq_zero_of_abs_le hb h_abs_le,
      lienardG_at_root hb.pos, sub_zero, zero_div, abs_zero]
    exact hε
  · have h_g : lienardG h b t = ∫ s in b..t, Real.sqrt (h s) :=
      lienardG_of_pos (hb.pos.trans hgt)
    have h_bd : ∀ s ∈ uIoc b t, ‖Real.sqrt (h s)‖ ≤ ε / 2 := fun s hs ↦ by
      rw [uIoc_of_le hgt.le] at hs
      have hdist : dist s b < δ₁ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]
        have htb : t - b < δ₁ := by
          rw [abs_of_pos (sub_pos.mpr hgt)] at ht_ball
          exact ht_ball.trans_le (min_le_left _ _)
        linarith [hs.2]
      have hres := hball hdist
      rw [Real.dist_eq, hsqrt_b, sub_zero, ← Real.norm_eq_abs] at hres
      exact hres.le
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const h_bd
    rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hgt)] at hnorm
    rw [slope_def_field, lienardG_at_root hb.pos, sub_zero, h_g, abs_div,
      abs_of_pos (sub_pos.mpr hgt), div_lt_iff₀ (sub_pos.mpr hgt)]
    exact hnorm.trans_lt (mul_lt_mul_of_pos_right (half_lt_self hε) (sub_pos.mpr hgt))

/-- **Global FTC for `lienardG`**: `g'(x) = √(h(x))` holds at every `x : ℝ`, including `±b`
and on the active interval `(-b, b)` where both `g(x) = 0` and `√(h(x)) = 0`. -/
theorem hasDerivAt_lienardG {h : ℝ → ℝ} {b : ℝ}
    (hh : Continuous h) (heven : Function.Even h) (hb : HasUniquePositiveRoot h b) (x : ℝ) :
    HasDerivAt (lienardG h b) (Real.sqrt (h x)) x := by
  rcases lt_trichotomy |x| b with hlt | heq | hgt
  · have h_neg : h x < 0 := by
      rw [even_eq_abs heven]
      exact (hasUniquePositiveRoot_iff.mp hb).2.2.1 |x| ⟨abs_nonneg x, hlt⟩
    have h_sqrt : Real.sqrt (h x) = 0 := Real.sqrt_eq_zero_of_nonpos h_neg.le
    rw [h_sqrt]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.mp hlt)] with t ht
    exact lienardG_eq_zero_of_abs_le hb (abs_le.mpr ⟨ht.1.le, ht.2.le⟩)
  · rcases eq_or_eq_neg_of_abs_eq heq with rfl | rfl
    · exact hasDerivAt_lienardG_root hh hb
    · have hroot : HasDerivAt (lienardG h b) (Real.sqrt (h b)) (-(-b)) := by
        simpa only [neg_neg] using hasDerivAt_lienardG_root hh hb
      have hcomp := hroot.scomp (-b) (hasDerivAt_neg (-b))
      refine (hcomp.fun_neg.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv
        (by rw [heven b]; ring)
      dsimp only [Function.comp_def]; rw [lienardG_neg, neg_neg]
  · exact hasDerivAt_lienardG_of_abs_gt hb.pos hh heven hgt

private lemma mem_same_branch_scalar {f : ℝ → ℝ} {b tf : ℝ}
    (htf : 0 ≤ tf) (hb : 0 < b) (hf_cont : ContinuousOn f (Icc 0 tf))
    (hdom : ∀ t ∈ Icc 0 tf, b ≤ |f t|) :
    (∀ t ∈ Icc 0 tf, b ≤ f t) ∨ (∀ t ∈ Icc 0 tf, f t ≤ -b) := by
  have h0_mem : (0 : ℝ) ∈ Icc 0 tf := ⟨le_rfl, htf⟩
  rcases le_abs'.mp (hdom 0 h0_mem) with h0_neg | h0_pos
  · right
    intro t ht
    by_contra hnot
    have h_ge : b ≤ f t := (le_abs'.mp (hdom t ht)).resolve_left hnot
    have h0_in : (0 : ℝ) ∈ Icc (f 0) (f t) := ⟨by linarith, by linarith⟩
    obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc ht.1
      (hf_cont.mono (Icc_subset_Icc_right ht.2)) h0_in
    have hsb := hdom s ⟨hs.1, hs.2.trans ht.2⟩
    rw [hs0, abs_zero] at hsb
    linarith
  · left
    intro t ht
    by_contra hnot
    have h_le : f t ≤ -b := (le_abs'.mp (hdom t ht)).resolve_right hnot
    have h0_in : (0 : ℝ) ∈ Icc (f t) (f 0) := ⟨by linarith, by linarith⟩
    obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' ht.1
      (hf_cont.mono (Icc_subset_Icc_right ht.2)) h0_in
    have hsb := hdom s ⟨hs.1, hs.2.trans ht.2⟩
    rw [hs0, abs_zero] at hsb
    linarith

/-- **Connected-branch IVT (`\label{sec:EL-equation}`, line 319)**: a continuous trajectory on
`[0, t_f]` remaining in the dissipative region `{|x₁| ≥ b}` cannot jump between the two
disconnected components `{x₁ ≥ b}` and `{x₁ ≤ -b}`. -/
theorem mem_same_branch_of_abs_ge_of_continuousOn {b tf : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (htf : 0 ≤ tf) (hb : 0 < b) (hx_cont : ContinuousOn (fun t ↦ x t 0) (Icc 0 tf))
    (hdom : ∀ t ∈ Icc 0 tf, b ≤ |x t 0|) :
    (∀ t ∈ Icc 0 tf, b ≤ x t 0) ∨ (∀ t ∈ Icc 0 tf, x t 0 ≤ -b) :=
  mem_same_branch_scalar htf hb hx_cont hdom

/-- Endpoint consequence of `mem_same_branch_of_abs_ge_of_continuousOn`:
`(b ≤ x 0 0 ∧ b ≤ x tf 0) ∨ (x 0 0 ≤ -b ∧ x tf 0 ≤ -b)`. -/
theorem endpoints_same_branch_of_abs_ge {b tf : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (htf : 0 ≤ tf) (hb : 0 < b) (hx_cont : ContinuousOn (fun t ↦ x t 0) (Icc 0 tf))
    (hdom : ∀ t ∈ Icc 0 tf, b ≤ |x t 0|) :
    (b ≤ x 0 0 ∧ b ≤ x tf 0) ∨ (x 0 0 ≤ -b ∧ x tf 0 ≤ -b) := by
  rcases mem_same_branch_of_abs_ge_of_continuousOn htf hb hx_cont hdom with hpos | hneg
  · exact Or.inl ⟨hpos 0 ⟨le_rfl, htf⟩, hpos tf ⟨htf, le_rfl⟩⟩
  · exact Or.inr ⟨hneg 0 ⟨le_rfl, htf⟩, hneg tf ⟨htf, le_rfl⟩⟩

/-- No continuous curve in `{|x₁| ≥ b}` crosses from `x₁(0) ≥ b` to `x₁(t_f) ≤ -b`. -/
theorem not_exists_dissipative_cross_branch {b tf : ℝ} (htf : 0 ≤ tf) (hb : 0 < b) :
    ¬ ∃ x : ℝ → EuclideanSpace ℝ (Fin 2),
      ContinuousOn (fun t ↦ x t 0) (Icc 0 tf) ∧ (∀ t ∈ Icc 0 tf, b ≤ |x t 0|) ∧
      b ≤ x 0 0 ∧ x tf 0 ≤ -b := by
  rintro ⟨x, hx_cont, hdom, hx0, hxf⟩
  rcases endpoints_same_branch_of_abs_ge htf hb hx_cont hdom with ⟨_, h1⟩ | ⟨h2, _⟩
  · linarith
  · linarith

/-- Footnote 1 (dissipative sign): `W_nc ≥ 0` on `{|x₁| ≥ b}` for `μ ≥ 0`, `t_f ≥ 0`. -/
theorem nonConservativeWork_nonneg_of_dissipative {μ : ℝ} {h : ℝ → ℝ} {b tf : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} (hμ : 0 ≤ μ) (htf : 0 ≤ tf) (heven : Function.Even h)
    (hb : HasUniquePositiveRoot h b) (hdom : ∀ t ∈ Icc 0 tf, b ≤ |x t 0|) :
    0 ≤ nonConservativeWork μ h tf x := by
  rw [nonConservativeWork_apply]
  refine mul_nonneg hμ (intervalIntegral.integral_nonneg htf fun t ht ↦ ?_)
  exact mul_nonneg ((hb.nonneg_iff heven).mpr (hdom t ht)) (sq_nonneg _)

/-- Footnote 1 (active sign): `W_nc ≤ 0` on `{|x₁| ≤ b}` for `μ ≥ 0`, `t_f ≥ 0`. -/
theorem nonConservativeWork_nonpos_of_active {μ : ℝ} {h : ℝ → ℝ} {b tf : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} (hμ : 0 ≤ μ) (htf : 0 ≤ tf) (heven : Function.Even h)
    (hb : HasUniquePositiveRoot h b) (hdom : ∀ t ∈ Icc 0 tf, |x t 0| ≤ b) :
    nonConservativeWork μ h tf x ≤ 0 := by
  rw [nonConservativeWork_apply]
  refine mul_nonpos_of_nonneg_of_nonpos hμ ?_
  rw [← neg_nonneg, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_nonneg htf fun t ht ↦ ?_
  have hle : h (x t 0) ≤ 0 := by
    by_contra hnot
    rw [not_le] at hnot
    exact ((hb.pos_iff heven).mp hnot).not_ge (hdom t ht)
  exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hle (sq_nonneg _))

/-- Footnote 1 (strictly active sign): `W_nc < 0` on `{|x₁| < b}` when `μ > 0`, `t_f > 0`,
and the velocity is not identically zero. -/
theorem nonConservativeWork_neg_of_strict_active {μ : ℝ} {h : ℝ → ℝ} {b tf : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} (hμ : 0 < μ) (htf : 0 < tf)
    (hh : Continuous h) (heven : Function.Even h) (hb : HasUniquePositiveRoot h b)
    (hx_cont : ContinuousOn x (Icc 0 tf)) (hdom : ∀ t ∈ Icc 0 tf, |x t 0| < b)
    (hvel : ∃ t₀ ∈ Icc 0 tf, x t₀ 1 ≠ 0) :
    nonConservativeWork μ h tf x < 0 := by
  rcases hvel with ⟨t₀, ht₀, hv₀⟩
  have hx0 := (ODE.continuousOn_iff_coord.mp hx_cont).1
  have hx1 := (ODE.continuousOn_iff_coord.mp hx_cont).2
  let f : ℝ → ℝ := fun t ↦ -(h (x t 0) * x t 1 ^ 2)
  have hf_cont : ContinuousOn f (Icc 0 tf) :=
    ((hh.comp_continuousOn hx0).mul (hx1.pow 2)).neg
  have h_neg : ∀ t ∈ Icc 0 tf, h (x t 0) < 0 := fun t ht ↦ by
    rw [even_eq_abs heven]
    exact (hasUniquePositiveRoot_iff.mp hb).2.2.1 |x t 0| ⟨abs_nonneg _, hdom t ht⟩
  have hf_nonneg : ∀ t ∈ Ioc 0 tf, 0 ≤ f t := fun t ht ↦
    neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (h_neg t ⟨ht.1.le, ht.2⟩).le (sq_nonneg _))
  have hf_pos : ∃ c ∈ Icc 0 tf, 0 < f c :=
    ⟨t₀, ht₀, neg_pos.mpr (mul_neg_of_neg_of_pos (h_neg t₀ ht₀) (sq_pos_iff.mpr hv₀))⟩
  have hint_pos : 0 < ∫ t in (0 : ℝ)..tf, f t :=
    intervalIntegral.integral_pos htf hf_cont hf_nonneg hf_pos
  have hint_neg : ∫ t in (0 : ℝ)..tf, h (x t 0) * x t 1 ^ 2 < 0 := by
    have heq : ∫ t in (0 : ℝ)..tf, f t = -∫ t in (0 : ℝ)..tf, h (x t 0) * x t 1 ^ 2 := by
      dsimp only [f]; exact intervalIntegral.integral_neg
    linarith
  rw [nonConservativeWork_apply]
  exact mul_neg_of_pos_of_neg hμ hint_neg

/-- Footnote 1 (sign indefiniteness): for `μ > 0` in the van der Pol system, `W_nc` takes both
strictly positive (`circOrbit 3`) and strictly negative (`circOrbit 1`) values. -/
theorem vanDerPol_Wnc_sign_indefinite {μ : ℝ} (hμ : 0 < μ) :
    0 < nonConservativeWork μ ODE.vanDerPolDamping (2 * Real.pi) (circOrbit 3) ∧
      nonConservativeWork μ ODE.vanDerPolDamping (2 * Real.pi) (circOrbit 1) < 0 := by
  rw [nonConservativeWork_circOrbit, nonConservativeWork_circOrbit]
  constructor
  · have hpi := Real.pi_pos; positivity
  · norm_num; have hpi := Real.pi_pos; nlinarith

/-- Footnote 2: for trajectories sharing fixed endpoints `(x 0, x t_f)`, the difference in total
work equals the difference in non-conservative work (`W[x] - W[y] = W_nc[x] - W_nc[y]`). -/
theorem fixed_endpoint_work_equiv {μ : ℝ} {h V F₁ F₂ : ℝ → ℝ} {tf : ℝ}
    {x y : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hx : IsDrivenLienardTraj μ h V F₁ tf x) (hy : IsDrivenLienardTraj μ h V F₂ tf y)
    (hV_diff : Differentiable ℝ V) (hx0 : x 0 = y 0) (hxf : x tf = y tf) :
    totalExternalWork F₁ tf x - totalExternalWork F₂ tf y =
      nonConservativeWork μ h tf x - nonConservativeWork μ h tf y := by
  rw [hx.totalExternalWork_eq hV_diff, hy.totalExternalWork_eq hV_diff, hx0, hxf]
  ring

/-- Endpoint-equivalence corollary of Footnote 2: minimizing total work `W` over fixed-endpoint
trajectories is equivalent to minimizing `W_nc`. -/
theorem fixed_endpoint_work_le_iff {μ : ℝ} {h V F₁ F₂ : ℝ → ℝ} {tf : ℝ}
    {x y : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hx : IsDrivenLienardTraj μ h V F₁ tf x) (hy : IsDrivenLienardTraj μ h V F₂ tf y)
    (hV_diff : Differentiable ℝ V) (hx0 : x 0 = y 0) (hxf : x tf = y tf) :
    totalExternalWork F₁ tf x ≤ totalExternalWork F₂ tf y ↔
      nonConservativeWork μ h tf x ≤ nonConservativeWork μ h tf y := by
  have h := fixed_endpoint_work_equiv hx hy hV_diff hx0 hxf
  constructor <;> intro hle <;> linarith

/-- Quadrant dissipative work integral `∫₀^A h(x) √(2 (V(A) - V(x))) dx` along a closed
conservative Liénard orbit `x₂² / 2 + V(x₁) = V(A)` (`E^{(0)} = V(A)`, Section 4.1, line 564). -/
noncomputable def conservativeOrbitHalfWork (h V : ℝ → ℝ) (A : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..A, h x * Real.sqrt (2 * (V A - V x))

theorem conservativeOrbitHalfWork_def (h V : ℝ → ℝ) (A : ℝ) :
    conservativeOrbitHalfWork h V A = ∫ x in (0 : ℝ)..A, h x * Real.sqrt (2 * (V A - V x)) := by
  unfold conservativeOrbitHalfWork; rfl

@[simp, grind =]
theorem conservativeOrbitHalfWork_apply (h V : ℝ → ℝ) (A : ℝ) :
    conservativeOrbitHalfWork h V A = ∫ x in (0 : ℝ)..A, h x * Real.sqrt (2 * (V A - V x)) := by
  unfold conservativeOrbitHalfWork; rfl

/-- Along any closed conservative orbit of amplitude `0 < A ≤ b` in the active region,
`conservativeOrbitHalfWork h V A < 0`. -/
theorem conservativeOrbitHalfWork_neg_of_le_root {μ : ℝ} {h V : ℝ → ℝ} {b A : ℝ}
    (hL : ODE.IsLienard μ h V) (hb : HasUniquePositiveRoot h b) (hA : 0 < A) (hle : A ≤ b) :
    conservativeOrbitHalfWork h V A < 0 := by
  let _ := hL
  let f : ℝ → ℝ := fun x ↦ -(h x * Real.sqrt (2 * (V A - V x)))
  have hf_cont : ContinuousOn f (Icc 0 A) :=
    (hL.contDiff_h.continuous.mul
      (Real.continuous_sqrt.comp
        (continuous_const.mul (continuous_const.sub hL.contDiff_V.continuous)))).neg.continuousOn
  have hf_nonneg : ∀ x ∈ Ioc 0 A, 0 ≤ f x := fun x hx ↦ by
    rcases eq_or_lt_of_le hx.2 with rfl | hlt
    · simp [f]
    · have hh_neg : h x < 0 :=
        (hasUniquePositiveRoot_iff.mp hb).2.2.1 x ⟨hx.1.le, hlt.trans_le hle⟩
      exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hh_neg.le (Real.sqrt_nonneg _))
  have hf_pos : ∃ c ∈ Icc 0 A, 0 < f c := by
    refine ⟨A / 2, ⟨(half_pos hA).le, (half_lt_self hA).le⟩, ?_⟩
    have hh_neg : h (A / 2) < 0 :=
      (hasUniquePositiveRoot_iff.mp hb).2.2.1 (A / 2)
        ⟨(half_pos hA).le, (half_lt_self hA).trans_le hle⟩
    have hV_lt : V (A / 2) < V A :=
      ODE.strictMonoOn_V_Ici μ h V (half_pos hA).le hA.le (half_lt_self hA)
    have hsq_pos : 0 < Real.sqrt (2 * (V A - V (A / 2))) :=
      Real.sqrt_pos.mpr (by linarith)
    exact neg_pos.mpr (mul_neg_of_neg_of_pos hh_neg hsq_pos)
  have hint_pos : 0 < ∫ x in (0 : ℝ)..A, f x :=
    intervalIntegral.integral_pos hA hf_cont hf_nonneg hf_pos
  have heq : ∫ x in (0 : ℝ)..A, f x = -conservativeOrbitHalfWork h V A := by
    dsimp only [f]; rw [conservativeOrbitHalfWork_apply]; exact intervalIntegral.integral_neg
  linarith

/-- Any positive small-damping conservative closed-orbit amplitude `A > 0` satisfying the vanishing
dissipative work criterion `conservativeOrbitHalfWork h V A = 0` (Section 4.1, line 564) must
strictly exceed the damping root `b`. -/
theorem conservativeOrbitHalfWork_eq_zero_imp_gt_root {μ : ℝ} {h V : ℝ → ℝ} {b A : ℝ}
    (hL : ODE.IsLienard μ h V) (hb : HasUniquePositiveRoot h b) (hA : 0 < A)
    (h0 : conservativeOrbitHalfWork h V A = 0) : b < A := by
  by_contra hle
  rw [not_lt] at hle
  exact (conservativeOrbitHalfWork_neg_of_le_root hL hb hA hle).ne h0

/-- For the van der Pol oscillator (`A ≥ 0`), four times `μ * conservativeOrbitHalfWork` equals the
full-period circular-orbit non-conservative work `nonConservativeWork ... (circOrbit A)`. -/
theorem four_mul_conservativeOrbitHalfWork_vanDerPol (μ : ℝ) {A : ℝ} (hA : 0 ≤ A) :
    4 * μ * conservativeOrbitHalfWork ODE.vanDerPolDamping ODE.vanDerPolPotential A =
      nonConservativeWork μ ODE.vanDerPolDamping (2 * Real.pi) (circOrbit A) := by
  rw [conservativeOrbitHalfWork_apply, nonConservativeWork_circOrbit]
  let g : ℝ → ℝ := fun x ↦
    ODE.vanDerPolDamping x * Real.sqrt (2 * (ODE.vanDerPolPotential A - ODE.vanDerPolPotential x))
  have hg_cont : Continuous g := by
    have hd_c : Continuous ODE.vanDerPolDamping := by
      rw [show ODE.vanDerPolDamping = fun s : ℝ ↦ s ^ 2 - 1 from funext ODE.vanDerPolDamping_apply]
      continuity
    have hp_c : Continuous ODE.vanDerPolPotential := by
      rw [show ODE.vanDerPolPotential = fun s : ℝ ↦ s ^ 2 / 2 from
        funext ODE.vanDerPolPotential_apply]
      continuity
    exact hd_c.mul (Real.continuous_sqrt.comp (continuous_const.mul (continuous_const.sub hp_c)))
  have hsub := intervalIntegral.integral_comp_mul_deriv
    (a := (0 : ℝ)) (b := Real.pi / 2)
    (f := fun θ : ℝ ↦ A * Real.sin θ) (f' := fun θ : ℝ ↦ A * Real.cos θ) (g := g)
    (fun θ _ ↦ ((Real.hasDerivAt_sin θ).const_mul A))
    ((Real.continuous_cos.const_mul A).continuousOn) hg_cont
  simp only [Real.sin_zero, mul_zero, Real.sin_pi_div_two, mul_one] at hsub
  change 4 * μ * ∫ x in (0 : ℝ)..A, g x = _
  rw [← hsub]
  have hpi2 : (0 : ℝ) ≤ Real.pi / 2 := by positivity [Real.pi_pos]
  have hcongr : EqOn (fun θ ↦ (g ∘ fun r ↦ A * Real.sin r) θ * (A * Real.cos θ))
      (fun θ ↦ A ^ 4 * (Real.sin θ ^ 2 * Real.cos θ ^ 2) - A ^ 2 * Real.cos θ ^ 2)
      (uIcc 0 (Real.pi / 2)) := fun θ hθ ↦ by
    rw [uIcc_of_le hpi2] at hθ
    have hcos_nn : 0 ≤ Real.cos θ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    dsimp only [g, Function.comp_def]
    rw [ODE.vanDerPolDamping_apply, ODE.vanDerPolPotential_apply, ODE.vanDerPolPotential_apply]
    have hrad : 2 * (A ^ 2 / 2 - (A * Real.sin θ) ^ 2 / 2) = (A * Real.cos θ) ^ 2 := by
      have hid := Real.sin_sq_add_cos_sq θ
      nlinarith
    rw [hrad, Real.sqrt_sq (mul_nonneg hA hcos_nn)]
    ring
  rw [intervalIntegral.integral_congr hcongr]
  have hF_d : ∀ θ ∈ uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt
        (fun s ↦ A ^ 4 * (s / 8 - Real.sin (4 * s) / 32) -
          A ^ 2 * (s / 2 + Real.sin (2 * s) / 4))
        (A ^ 4 * (Real.sin θ ^ 2 * Real.cos θ ^ 2) - A ^ 2 * Real.cos θ ^ 2) θ := fun θ _ ↦ by
    have h4 : HasDerivAt (fun s : ℝ ↦ 4 * s) 4 θ := by
      simpa using (hasDerivAt_id' θ).const_mul (4 : ℝ)
    have h2 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 θ := by
      simpa using (hasDerivAt_id' θ).const_mul (2 : ℝ)
    have hs4 : HasDerivAt (fun s ↦ Real.sin (4 * s) / 32) (Real.cos (4 * θ) * 4 / 32) θ := by
      simpa [Function.comp_def] using h4.sin.div_const 32
    have hs2 : HasDerivAt (fun s ↦ Real.sin (2 * s) / 4) (Real.cos (2 * θ) * 2 / 4) θ := by
      simpa [Function.comp_def] using h2.sin.div_const 4
    have hd1 := (((hasDerivAt_id' θ).div_const 8).sub hs4).const_mul (A ^ 4)
    have hd2 := (((hasDerivAt_id' θ).div_const 2).add hs2).const_mul (A ^ 2)
    refine (hd1.sub hd2).congr_deriv ?_
    have hcos4 : Real.cos (4 * θ) = 1 - 2 * Real.sin (2 * θ) ^ 2 := by
      rw [show (4 : ℝ) * θ = 2 * (2 * θ) by ring, Real.cos_two_mul (2 * θ)]
      linarith [Real.sin_sq_add_cos_sq (2 * θ)]
    have hcos2 : Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 - 1 := Real.cos_two_mul θ
    rw [hcos4, Real.sin_two_mul θ, hcos2]
    ring
  have hint : IntervalIntegrable
      (fun θ ↦ A ^ 4 * (Real.sin θ ^ 2 * Real.cos θ ^ 2) - A ^ 2 * Real.cos θ ^ 2)
      volume 0 (Real.pi / 2) :=
    ((((Real.continuous_sin.pow 2).mul (Real.continuous_cos.pow 2)).const_mul _).sub
      ((Real.continuous_cos.pow 2).const_mul _)).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_d hint
  have hsin2pi : Real.sin (4 * (Real.pi / 2)) = 0 := by
    rw [show 4 * (Real.pi / 2) = 2 * Real.pi by ring]; exact Real.sin_two_pi
  have hsinpi : Real.sin (2 * (Real.pi / 2)) = 0 := by
    rw [show 2 * (Real.pi / 2) = Real.pi by ring]; exact Real.sin_pi
  rw [hftc, hsin2pi, hsinpi]
  simp only [mul_zero, zero_div, Real.sin_zero, sub_zero, add_zero]
  ring

end GlobalFTCAndConnectivity

/-! ### 2. Global Cauchy–Schwarz Lower Bound -/

section CauchySchwarzLowerBound

/-- **Global Cauchy–Schwarz lower bound** (Sections 3.4 & 4.1): any piecewise-`C¹` trajectory
staying in the dissipative region `{|x₁| ≥ b}` satisfies
`μ (g(x₁(t_f)) - g(x₁(0)))² / t_f ≤ W_nc[x]`. -/
theorem min_nonConservativeWork_le_of_dissipative {μ : ℝ} {h : ℝ → ℝ} {b tf : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} {B : Finset ℝ}
    (hμ : 0 ≤ μ) (htf : 0 < tf) (hh : Continuous h) (heven : Function.Even h)
    (hb : HasUniquePositiveRoot h b)
    (hx0_cont : ContinuousOn (fun t ↦ x t 0) (Icc 0 tf))
    (hx1_cont : ContinuousOn (fun t ↦ x t 1) (Icc 0 tf))
    (hx_d : ∀ t ∈ Ioo 0 tf \ (B : Set ℝ), HasDerivAt (fun s ↦ x s 0) (x t 1) t)
    (hdom : ∀ t ∈ Icc 0 tf, b ≤ |x t 0|) :
    μ * (lienardG h b (x tf 0) - lienardG h b (x 0 0)) ^ 2 / tf ≤
      nonConservativeWork μ h tf x := by
  let k : ℝ → ℝ := fun t ↦ Real.sqrt (h (x t 0)) * x t 1
  have hk_cont : ContinuousOn k (Icc 0 tf) :=
    ((Real.continuous_sqrt.comp hh).comp_continuousOn hx0_cont).mul hx1_cont
  have hk_int : IntervalIntegrable k volume 0 tf := hk_cont.intervalIntegrable_of_Icc htf.le
  have hk2_int : IntervalIntegrable (fun t ↦ k t ^ 2) volume 0 tf :=
    (hk_cont.pow 2).intervalIntegrable_of_Icc htf.le
  have hg_cont : ContinuousOn (fun t ↦ lienardG h b (x t 0)) (uIcc 0 tf) := by
    rw [uIcc_of_le htf.le]
    exact (continuous_lienardG hh hb).comp_continuousOn hx0_cont
  have hg_deriv : ∀ t ∈ Ioo (min 0 tf) (max 0 tf) \ (B : Set ℝ),
      HasDerivAt (fun s ↦ lienardG h b (x s 0)) (k t) t := by
    rw [min_eq_left htf.le, max_eq_right htf.le]
    intro t ht
    exact (hasDerivAt_lienardG hh heven hb (x t 0)).comp t (hx_d t ht)
  have hftc : ∫ t in (0 : ℝ)..tf, k t = lienardG h b (x tf 0) - lienardG h b (x 0 0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset hg_cont hg_deriv hk_int
  have hcs_pos := TauCeti.integral_le_sqrt_mul_sqrt_integral_sq htf.le hk2_int
  have hcs_neg := TauCeti.integral_le_sqrt_mul_sqrt_integral_sq (g := fun t ↦ -k t) htf.le
    (by simpa only [neg_sq] using hk2_int)
  rw [intervalIntegral.integral_neg] at hcs_neg
  simp only [neg_sq] at hcs_neg
  have habs_int : |∫ t in (0 : ℝ)..tf, k t| ≤ √(tf - 0) * √(∫ t in (0 : ℝ)..tf, k t ^ 2) :=
    abs_le.mpr ⟨by linarith, hcs_pos⟩
  have hsq_int : (∫ t in (0 : ℝ)..tf, k t) ^ 2 ≤ tf * ∫ t in (0 : ℝ)..tf, k t ^ 2 := by
    have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..tf, k t ^ 2 :=
      intervalIntegral.integral_nonneg htf.le fun t _ ↦ sq_nonneg _
    have hsq : (∫ t in (0 : ℝ)..tf, k t) ^ 2 ≤
        (√(tf - 0) * √(∫ t in (0 : ℝ)..tf, k t ^ 2)) ^ 2 := by
      rw [sq_le_sq, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
      exact habs_int
    rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr htf.le), Real.sq_sqrt hnonneg, sub_zero] at hsq
    exact hsq
  have hk2_eq : ∫ t in (0 : ℝ)..tf, k t ^ 2 = ∫ t in (0 : ℝ)..tf, h (x t 0) * x t 1 ^ 2 := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le htf.le] at ht
    dsimp only [k]
    rw [mul_pow, Real.sq_sqrt ((hb.nonneg_iff heven).mpr (hdom t ht))]
  rw [hftc, hk2_eq] at hsq_int
  rw [nonConservativeWork_apply, div_le_iff₀ htf]
  calc μ * (lienardG h b (x tf 0) - lienardG h b (x 0 0)) ^ 2
      ≤ μ * (tf * ∫ t in (0 : ℝ)..tf, h (x t 0) * x t 1 ^ 2) :=
        mul_le_mul_of_nonneg_left hsq_int hμ
    _ = μ * (∫ t in (0 : ℝ)..tf, h (x t 0) * x t 1 ^ 2) * tf := by ring

/-- Driven-Liénard wrapper for `min_nonConservativeWork_le_of_dissipative`. -/
theorem min_nonConservativeWork_le_of_isDrivenLienardTraj {μ : ℝ} {h V F : ℝ → ℝ} {b tf : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hμ : 0 ≤ μ) (htf : 0 < tf) (hh : Continuous h) (heven : Function.Even h)
    (hb : HasUniquePositiveRoot h b)
    (htraj : IsDrivenLienardTraj μ h V F tf x)
    (hdom : ∀ t ∈ Icc 0 tf, b ≤ |x t 0|) :
    μ * (lienardG h b (x tf 0) - lienardG h b (x 0 0)) ^ 2 / tf ≤
      nonConservativeWork μ h tf x := by
  rcases isDrivenLienardTraj_iff.mp htraj with ⟨_, hx_cont, -, -, B, hode⟩
  have hx0 := (ODE.continuousOn_iff_coord.mp hx_cont).1
  have hx1 := (ODE.continuousOn_iff_coord.mp hx_cont).2
  refine min_nonConservativeWork_le_of_dissipative (B := B) hμ htf hh heven hb hx0 hx1
    (fun t ht ↦ ?_) hdom
  simpa only [ODE.drivenLienardField_zero_coord] using (ODE.hasDerivAt_iff_coord.mp (hode t ht)).1

/-- Van der Pol specialization of `min_nonConservativeWork_le_of_isDrivenLienardTraj`, expressed
in terms of `vanDerPolG`. -/
theorem min_nonConservativeWork_le_vanDerPol {μ : ℝ} {V F : ℝ → ℝ} {tf : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hμ : 0 ≤ μ) (htf : 0 < tf)
    (htraj : IsDrivenLienardTraj μ ODE.vanDerPolDamping V F tf x)
    (hdom : ∀ t ∈ Icc 0 tf, 1 ≤ |x t 0|) :
    μ * (vanDerPolG (x tf 0) - vanDerPolG (x 0 0)) ^ 2 / tf ≤
      nonConservativeWork μ ODE.vanDerPolDamping tf x := by
  have hh_cont : Continuous ODE.vanDerPolDamping := by
    rw [show ODE.vanDerPolDamping = fun s : ℝ ↦ s ^ 2 - 1 from funext ODE.vanDerPolDamping_apply]
    continuity
  have hh_even : Function.Even ODE.vanDerPolDamping := fun s ↦ by
    simp only [ODE.vanDerPolDamping_apply, neg_sq]
  have hle := min_nonConservativeWork_le_of_isDrivenLienardTraj hμ htf hh_cont hh_even
    hasUniquePositiveRoot_vanDerPol htraj hdom
  rwa [← vanDerPolG_eq_lienardG (hdom tf ⟨htf.le, le_rfl⟩),
    ← vanDerPolG_eq_lienardG (hdom 0 ⟨le_rfl, htf.le⟩)] at hle

end CauchySchwarzLowerBound

/-! ### 3. Transversality Condition and `T1`–`T3` Trichotomy (§3.3, §4.1) -/

section Transversality

/-- Inner product of the terminal momentum `(2 μ h(x₁⁻) x₂⁻, 0)` with the autonomous Liénard
vector field tangent to the limit cycle (`\eqref{eq:p1tf-trans}`, `\eqref{eq:p1tf-Lienard}`). -/
theorem transversality_nc_work_inner_eq (μ : ℝ) (h V : ℝ → ℝ) (x₁m x₂m x₁f x₂f : ℝ) :
    ⟪ODE.vec2 (2 * μ * h x₁m * x₂m) 0,
      ODE.classicalLienardField μ h V (ODE.vec2 x₁f x₂f)⟫_ℝ =
      2 * μ * h x₁m * x₂m * x₂f := by
  rw [ODE.inner_vec2, ODE.vec2_zero, ODE.vec2_one, ODE.lienardField_zero_coord, ODE.vec2_one,
    zero_mul, add_zero]

/-- **Transversality trichotomy (`T1`–`T3`, §3.3 & §4.1)**: along a limit cycle `γ` of an
`ODE.IsLienard` system, the transversality condition `2 μ h(x₁f) x₂⁻ x₂f = 0` paired with the
EL first integral `x₂⁻ √(h(x₁f)) = C₁` implies either:
* (**T1**) `x₂f = 0` at an extremal point `x₁f = x_LC^{max}` or `x₁f = x_LC^{min}`; or
* (**T2**/**T3**) `x₁f = x₁₀`, `C₁ = 0`, and the optimal trajectory rests at `x₁₀`. -/
theorem transversality_T1_T2_T3 {μ : ℝ} {h V : ℝ → ℝ} {b : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {T tf t_lc x₁₀ x₁f x₂f x₂m : ℝ}
    (hL : ODE.IsLienard μ h V) (hb : HasUniquePositiveRoot h b)
    (hγ : IsLienardLimitCycle μ h V γ T) (htf : 0 < tf)
    (hx1f : x₁f = γ t_lc 0) (hx2f : x₂f = γ t_lc 1)
    (hbranch : (b ≤ x₁₀ ∧ b ≤ x₁f) ∨ (x₁₀ ≤ -b ∧ x₁f ≤ -b))
    (hfi : x₂m * Real.sqrt (h x₁f) = elConstC1 h b x₁₀ x₁f tf)
    (htrans : 2 * μ * h x₁f * x₂m * x₂f = 0) :
    (x₂f = 0 ∧ (x₁f = limitCycleMaxAmp γ ∨ x₁f = limitCycleMinAmp γ)) ∨
      (x₁f = x₁₀ ∧ elConstC1 h b x₁₀ x₁f tf = 0 ∧
        ∀ t, optimalPos h b x₁₀ x₁f tf t = x₁₀) := by
  have hμ_ne : (2 : ℝ) * μ ≠ 0 := (mul_pos two_pos hL.mu_pos).ne'
  have hprod : h x₁f = 0 ∨ x₂m = 0 ∨ x₂f = 0 := by
    rcases mul_eq_zero.mp htrans with h1 | hx2f0
    · rcases mul_eq_zero.mp h1 with h2 | hx2m0
      · exact Or.inl ((mul_eq_zero.mp h2).resolve_left hμ_ne)
      · exact Or.inr (Or.inl hx2m0)
    · exact Or.inr (Or.inr hx2f0)
  have hconst_of_C1_zero : elConstC1 h b x₁₀ x₁f tf = 0 →
      x₁f = x₁₀ ∧ elConstC1 h b x₁₀ x₁f tf = 0 ∧
        ∀ t, optimalPos h b x₁₀ x₁f tf t = x₁₀ := by
    intro hC1
    have hg_eq : lienardG h b x₁f = lienardG h b x₁₀ := by
      rw [elConstC1_apply, div_eq_zero_iff] at hC1
      exact sub_eq_zero.mp (hC1.resolve_right htf.ne')
    have hh_cont := hL.contDiff_h.continuous
    have hh_pos := (hasUniquePositiveRoot_iff.mp hb).2.2.2
    have hxf_eq : x₁f = x₁₀ := by
      rcases hbranch with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact (strictMonoOn_lienardG_Ici hb.pos hh_cont hh_pos).injOn h2 h1 hg_eq
      · exact (strictMonoOn_lienardG_Iic hb.pos hh_cont hh_pos).injOn h2 h1 hg_eq
    refine ⟨hxf_eq, hC1, fun t ↦ ?_⟩
    subst hxf_eq
    exact optimalPos_const_of_eq hb.pos hh_cont hh_pos
      (hbranch.imp (fun h ↦ h.1) (fun h ↦ h.1))
  rcases hprod with hh0 | hx2m0 | hx2f0
  · right
    refine hconst_of_C1_zero ?_
    rw [← hfi, hh0, Real.sqrt_zero, mul_zero]
  · right
    refine hconst_of_C1_zero ?_
    rw [← hfi, hx2m0, zero_mul]
  · left
    refine ⟨hx2f0, ?_⟩
    rw [hx1f]
    exact (vel_eq_zero_iff_extremal hL hγ t_lc).mp (hx2f ▸ hx2f0)

/-- Inner-product corollary of `transversality_T1_T2_T3` matching `\eqref{eq:transvers-cond}`. -/
theorem transversality_T1_T2_T3_of_inner {μ : ℝ} {h V : ℝ → ℝ} {b : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {T tf t_lc x₁₀ x₂m : ℝ}
    (hL : ODE.IsLienard μ h V) (hb : HasUniquePositiveRoot h b)
    (hγ : IsLienardLimitCycle μ h V γ T) (htf : 0 < tf)
    (hbranch : (b ≤ x₁₀ ∧ b ≤ γ t_lc 0) ∨ (x₁₀ ≤ -b ∧ γ t_lc 0 ≤ -b))
    (hfi : x₂m * Real.sqrt (h (γ t_lc 0)) = elConstC1 h b x₁₀ (γ t_lc 0) tf)
    (hinner : ⟪ODE.vec2 (2 * μ * h (γ t_lc 0) * x₂m) 0,
      ODE.classicalLienardField μ h V (γ t_lc)⟫_ℝ = 0) :
    (γ t_lc 1 = 0 ∧ (γ t_lc 0 = limitCycleMaxAmp γ ∨ γ t_lc 0 = limitCycleMinAmp γ)) ∨
      (γ t_lc 0 = x₁₀ ∧ elConstC1 h b x₁₀ (γ t_lc 0) tf = 0 ∧
        ∀ t, optimalPos h b x₁₀ (γ t_lc 0) tf t = x₁₀) := by
  rw [← ODE.vec2_eta (γ t_lc), transversality_nc_work_inner_eq] at hinner
  exact transversality_T1_T2_T3 hL hb hγ htf rfl rfl hbranch hfi hinner

end Transversality

/-! ### 4. Optimal Endpoint, Minimum Work, Speed Limits, and Achievability (§3.4–§3.5) -/

section MinWorkAndSpeedLimits

/-- Optimal final limit-cycle position `x₁f^opt` minimizing `W_nc` (`\eqref{eq:xf-opt}`):
`x₁₀` when `|x₁₀| ≤ x_LC^{max}` and `sgn(x₁₀) x_LC^{max}` when `|x₁₀| > x_LC^{max}`. -/
noncomputable def optFinalPosWnc (xmax x₁₀ : ℝ) : ℝ :=
  if |x₁₀| ≤ xmax then x₁₀ else if 0 < x₁₀ then xmax else if x₁₀ < 0 then -xmax else 0

theorem optFinalPosWnc_def (xmax x₁₀ : ℝ) :
    optFinalPosWnc xmax x₁₀ =
      if |x₁₀| ≤ xmax then x₁₀ else if 0 < x₁₀ then xmax else if x₁₀ < 0 then -xmax else 0 := by
  unfold optFinalPosWnc; rfl

@[simp, grind =]
theorem optFinalPosWnc_apply (xmax x₁₀ : ℝ) :
    optFinalPosWnc xmax x₁₀ =
      if |x₁₀| ≤ xmax then x₁₀ else if 0 < x₁₀ then xmax else if x₁₀ < 0 then -xmax else 0 := by
  unfold optFinalPosWnc; rfl

theorem optFinalPosWnc_of_abs_le {xmax x₁₀ : ℝ} (hx : |x₁₀| ≤ xmax) :
    optFinalPosWnc xmax x₁₀ = x₁₀ := by
  rw [optFinalPosWnc_apply, ite_eq_left_iff.mpr (absurd hx)]

theorem optFinalPosWnc_of_gt {xmax x₁₀ : ℝ} (hxm : 0 ≤ xmax) (hx : xmax < x₁₀) :
    optFinalPosWnc xmax x₁₀ = xmax := by
  have hx_pos : 0 < x₁₀ := hxm.trans_lt hx
  have habs : ¬ |x₁₀| ≤ xmax := not_le.mpr (by rwa [abs_of_pos hx_pos])
  rw [optFinalPosWnc_apply, ite_eq_right_iff.mpr (absurd · habs),
    ite_eq_left_iff.mpr (absurd hx_pos)]

theorem optFinalPosWnc_of_lt_neg {xmax x₁₀ : ℝ} (hxm : 0 ≤ xmax) (hx : x₁₀ < -xmax) :
    optFinalPosWnc xmax x₁₀ = -xmax := by
  have hx_neg : x₁₀ < 0 := by linarith
  have habs : ¬ |x₁₀| ≤ xmax := not_le.mpr (by rw [abs_of_neg hx_neg]; linarith)
  rw [optFinalPosWnc_apply, ite_eq_right_iff.mpr (absurd · habs),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hx_neg.not_gt),
    ite_eq_left_iff.mpr (absurd hx_neg)]

theorem optFinalPosWnc_neg (xmax x₁₀ : ℝ) :
    optFinalPosWnc xmax (-x₁₀) = -optFinalPosWnc xmax x₁₀ := by
  rw [optFinalPosWnc_apply, optFinalPosWnc_apply, abs_neg]
  split_ifs <;> linarith

theorem optFinalPosWnc_abs_le {xmax x₁₀ : ℝ} (hxm : 0 ≤ xmax) :
    |optFinalPosWnc xmax x₁₀| ≤ xmax := by
  rcases le_or_gt |x₁₀| xmax with h | h
  · rwa [optFinalPosWnc_of_abs_le h]
  · have hx_ne : x₁₀ ≠ 0 := fun h0 ↦ by subst h0; rw [abs_zero] at h; linarith
    rcases lt_or_gt_of_ne hx_ne with hx_neg | hx_pos
    · rw [optFinalPosWnc_of_lt_neg hxm (by rwa [abs_of_neg hx_neg, lt_neg] at h),
        abs_neg, abs_of_nonneg hxm]
    · rw [optFinalPosWnc_of_gt hxm (by rwa [abs_of_pos hx_pos] at h), abs_of_nonneg hxm]

theorem optFinalPosWnc_same_branch {b xmax x₁₀ : ℝ} (hb : 0 < b) (hbm : b ≤ xmax)
    (hx : b ≤ |x₁₀|) :
    (b ≤ x₁₀ ∧ b ≤ optFinalPosWnc xmax x₁₀) ∨
      (x₁₀ ≤ -b ∧ optFinalPosWnc xmax x₁₀ ≤ -b) := by
  have hxm : 0 ≤ xmax := (hb.le).trans hbm
  rcases le_or_gt |x₁₀| xmax with hle | hgt
  · rw [optFinalPosWnc_of_abs_le hle]
    exact (le_abs'.mp hx).elim (fun h ↦ Or.inr ⟨h, h⟩) (fun h ↦ Or.inl ⟨h, h⟩)
  · rcases le_abs'.mp hx with hneg | hpos
    · exact Or.inr ⟨hneg,
        (optFinalPosWnc_of_lt_neg hxm
          (by rw [abs_of_neg (by linarith)] at hgt; linarith)).symm ▸ (neg_le_neg hbm)⟩
    · exact Or.inl ⟨hpos,
        (optFinalPosWnc_of_gt hxm (by rwa [abs_of_pos (hb.trans_le hpos)] at hgt)).symm ▸ hbm⟩

theorem optFinalPosWnc_strict_branch {b xmax x₁₀ : ℝ} (hb : 0 < b) (hbm : b < xmax)
    (hx : b < |x₁₀|) :
    (b < x₁₀ ∧ b < optFinalPosWnc xmax x₁₀) ∨
      (x₁₀ < -b ∧ optFinalPosWnc xmax x₁₀ < -b) := by
  have hxm : 0 ≤ xmax := (hb.trans hbm).le
  rcases le_or_gt |x₁₀| xmax with hle | hgt
  · rw [optFinalPosWnc_of_abs_le hle]
    rcases lt_or_ge x₁₀ 0 with hx0 | hx0
    · rw [abs_of_neg hx0] at hx; exact Or.inr ⟨by linarith, by linarith⟩
    · rw [abs_of_nonneg hx0] at hx; exact Or.inl ⟨hx, hx⟩
  · rcases lt_or_ge x₁₀ 0 with hx0 | hx0
    · rw [abs_of_neg hx0] at hgt
      rw [optFinalPosWnc_of_lt_neg hxm (by linarith)]
      exact Or.inr ⟨by linarith, by linarith⟩
    · rw [abs_of_nonneg hx0] at hgt
      rw [optFinalPosWnc_of_gt hxm hgt]
      exact Or.inl ⟨hbm.trans hgt, hbm⟩

theorem lienardG_optFinalPosWnc_sub_sq (h : ℝ → ℝ) (b : ℝ) {xmax : ℝ} (hxm : 0 ≤ xmax)
    (x₁₀ : ℝ) :
    (lienardG h b (optFinalPosWnc xmax x₁₀) - lienardG h b x₁₀) ^ 2 =
      (lienardG h b xmax - lienardG h b |x₁₀|) ^ 2 * heaviside (|x₁₀| - xmax) := by
  rcases le_or_gt |x₁₀| xmax with hle | hgt
  · rw [optFinalPosWnc_of_abs_le hle, sub_self, zero_pow two_ne_zero,
      heaviside_of_nonpos (sub_nonpos.mpr hle), mul_zero]
  · rw [heaviside_of_pos (sub_pos.mpr hgt), mul_one]
    rcases lt_or_ge x₁₀ 0 with hx0 | hx0
    · rw [abs_of_neg hx0] at hgt ⊢
      rw [optFinalPosWnc_of_lt_neg hxm (by linarith), lienardG_neg]
      have hneg : lienardG h b x₁₀ = -lienardG h b (-x₁₀) := by rw [lienardG_neg, neg_neg]
      rw [hneg]; ring
    · rw [abs_of_nonneg hx0] at hgt ⊢
      rw [optFinalPosWnc_of_gt hxm hgt]

/-- Minimum non-conservative work `W_nc^min` (`\eqref{eq:W-min-unbounded}`,
`\eqref{eq:W-min-unbounded-v2}`, `\eqref{eq:W-min-unbounded-small-mu}` without spurious `/ 4`):
`μ (g(x_LC^{max}) - g(|x₁₀|))² / t_f · H(|x₁₀| - x_LC^{max})`. -/
noncomputable def minWnc (μ : ℝ) (h : ℝ → ℝ) (b xmax tf x₁₀ : ℝ) : ℝ :=
  μ * (lienardG h b xmax - lienardG h b |x₁₀|) ^ 2 / tf * heaviside (|x₁₀| - xmax)

theorem minWnc_def (μ : ℝ) (h : ℝ → ℝ) (b xmax tf x₁₀ : ℝ) :
    minWnc μ h b xmax tf x₁₀ =
      μ * (lienardG h b xmax - lienardG h b |x₁₀|) ^ 2 / tf * heaviside (|x₁₀| - xmax) := by
  unfold minWnc; rfl

@[simp, grind =]
theorem minWnc_apply (μ : ℝ) (h : ℝ → ℝ) (b xmax tf x₁₀ : ℝ) :
    minWnc μ h b xmax tf x₁₀ =
      μ * (lienardG h b xmax - lienardG h b |x₁₀|) ^ 2 / tf * heaviside (|x₁₀| - xmax) := by
  unfold minWnc; rfl

theorem minWnc_of_abs_le {μ : ℝ} {h : ℝ → ℝ} {b xmax tf x₁₀ : ℝ} (hx : |x₁₀| ≤ xmax) :
    minWnc μ h b xmax tf x₁₀ = 0 := by
  rw [minWnc_apply, heaviside_of_nonpos (sub_nonpos.mpr hx), mul_zero]

theorem minWnc_of_abs_gt {μ : ℝ} {h : ℝ → ℝ} {b xmax tf x₁₀ : ℝ} (hx : xmax < |x₁₀|) :
    minWnc μ h b xmax tf x₁₀ = μ * (lienardG h b xmax - lienardG h b |x₁₀|) ^ 2 / tf := by
  rw [minWnc_apply, heaviside_of_pos (sub_pos.mpr hx), mul_one]

theorem minWnc_eq_optFinalPosWnc (μ : ℝ) (h : ℝ → ℝ) (b : ℝ) {xmax : ℝ} (hxm : 0 ≤ xmax)
    (tf x₁₀ : ℝ) :
    minWnc μ h b xmax tf x₁₀ =
      μ * (lienardG h b (optFinalPosWnc xmax x₁₀) - lienardG h b x₁₀) ^ 2 / tf := by
  rw [minWnc_apply, lienardG_optFinalPosWnc_sub_sq h b hxm]; ring

theorem minWnc_nonneg {μ : ℝ} (hμ : 0 ≤ μ) (h : ℝ → ℝ) (b xmax : ℝ)
    {tf : ℝ} (htf : 0 ≤ tf) (x₁₀ : ℝ) :
    0 ≤ minWnc μ h b xmax tf x₁₀ := by
  rw [minWnc_apply]
  exact mul_nonneg (div_nonneg (mul_nonneg hμ (sq_nonneg _)) htf) (heaviside_nonneg _)

theorem minWnc_abs (μ : ℝ) (h : ℝ → ℝ) (b xmax tf x₁₀ : ℝ) :
    minWnc μ h b xmax tf |x₁₀| = minWnc μ h b xmax tf x₁₀ := by
  simp only [minWnc_apply, abs_abs]

theorem minWnc_neg (μ : ℝ) (h : ℝ → ℝ) (b xmax tf x₁₀ : ℝ) :
    minWnc μ h b xmax tf (-x₁₀) = minWnc μ h b xmax tf x₁₀ := by
  simp only [minWnc_apply, abs_neg]

/-- Scaled-time minimum non-conservative work in terms of `s_f = t_f / μ`
(`\eqref{eq:W-min-unbounded-v2}`). -/
noncomputable def minWncScaled (h : ℝ → ℝ) (b xmax sf x₁₀ : ℝ) : ℝ :=
  (lienardG h b xmax - lienardG h b |x₁₀|) ^ 2 / sf * heaviside (|x₁₀| - xmax)

theorem minWncScaled_def (h : ℝ → ℝ) (b xmax sf x₁₀ : ℝ) :
    minWncScaled h b xmax sf x₁₀ =
      (lienardG h b xmax - lienardG h b |x₁₀|) ^ 2 / sf * heaviside (|x₁₀| - xmax) := by
  unfold minWncScaled; rfl

@[simp, grind =]
theorem minWncScaled_apply (h : ℝ → ℝ) (b xmax sf x₁₀ : ℝ) :
    minWncScaled h b xmax sf x₁₀ =
      (lienardG h b xmax - lienardG h b |x₁₀|) ^ 2 / sf * heaviside (|x₁₀| - xmax) := by
  unfold minWncScaled; rfl

theorem minWncScaled_of_abs_le {h : ℝ → ℝ} {b xmax sf x₁₀ : ℝ} (hx : |x₁₀| ≤ xmax) :
    minWncScaled h b xmax sf x₁₀ = 0 := by
  rw [minWncScaled_apply, heaviside_of_nonpos (sub_nonpos.mpr hx), mul_zero]

theorem minWncScaled_of_abs_gt {h : ℝ → ℝ} {b xmax sf x₁₀ : ℝ} (hx : xmax < |x₁₀|) :
    minWncScaled h b xmax sf x₁₀ = (lienardG h b xmax - lienardG h b |x₁₀|) ^ 2 / sf := by
  rw [minWncScaled_apply, heaviside_of_pos (sub_pos.mpr hx), mul_one]

theorem minWncScaled_nonneg (h : ℝ → ℝ) (b xmax : ℝ) {sf : ℝ} (hsf : 0 ≤ sf) (x₁₀ : ℝ) :
    0 ≤ minWncScaled h b xmax sf x₁₀ := by
  rw [minWncScaled_apply]
  exact mul_nonneg (div_nonneg (sq_nonneg _) hsf) (heaviside_nonneg _)

theorem minWnc_eq_minWncScaled (μ : ℝ) (h : ℝ → ℝ) (b xmax tf x₁₀ : ℝ) :
    minWnc μ h b xmax tf x₁₀ = minWncScaled h b xmax (tf / μ) x₁₀ := by
  rw [minWnc_apply, minWncScaled_apply, div_div_eq_mul_div, mul_comm _ μ]

/-- Small-damping van der Pol minimum non-conservative work `\widetilde{W}_nc^{min}`
(`\eqref{eq:W-min-unbounded-small-mu}` without spurious `/ 4`). -/
noncomputable def smallDampingMinWnc (sf x₁₀ : ℝ) : ℝ :=
  (vanDerPolG 2 - vanDerPolG |x₁₀|) ^ 2 / sf * heaviside (|x₁₀| - 2)

theorem smallDampingMinWnc_def (sf x₁₀ : ℝ) :
    smallDampingMinWnc sf x₁₀ =
      (vanDerPolG 2 - vanDerPolG |x₁₀|) ^ 2 / sf * heaviside (|x₁₀| - 2) := by
  unfold smallDampingMinWnc; rfl

@[simp, grind =]
theorem smallDampingMinWnc_apply (sf x₁₀ : ℝ) :
    smallDampingMinWnc sf x₁₀ =
      (vanDerPolG 2 - vanDerPolG |x₁₀|) ^ 2 / sf * heaviside (|x₁₀| - 2) := by
  unfold smallDampingMinWnc; rfl

theorem smallDampingMinWnc_of_abs_le {sf x₁₀ : ℝ} (hx : |x₁₀| ≤ 2) :
    smallDampingMinWnc sf x₁₀ = 0 := by
  rw [smallDampingMinWnc_apply, heaviside_of_nonpos (sub_nonpos.mpr hx), mul_zero]

theorem smallDampingMinWnc_of_abs_gt {sf x₁₀ : ℝ} (hx : 2 < |x₁₀|) :
    smallDampingMinWnc sf x₁₀ = (vanDerPolG 2 - vanDerPolG |x₁₀|) ^ 2 / sf := by
  rw [smallDampingMinWnc_apply, heaviside_of_pos (sub_pos.mpr hx), mul_one]

/-- Convergence of `minWncScaled` to `smallDampingMinWnc` as `x_LC^{max} → 2` for ALL
`1 ≤ |x₁₀|`, including at the jump point `|x₁₀| = 2` where the squared prefactor vanishes. -/
theorem minWncScaled_vanDerPol_tendsto (sf : ℝ) {x₁₀ : ℝ} (hx : 1 ≤ |x₁₀|) :
    Tendsto (fun xmax ↦ minWncScaled ODE.vanDerPolDamping 1 xmax sf x₁₀)
      (𝓝 2) (𝓝 (smallDampingMinWnc sf x₁₀)) := by
  have hh_cont : Continuous ODE.vanDerPolDamping := by
    rw [show ODE.vanDerPolDamping = fun s : ℝ ↦ s ^ 2 - 1 from funext ODE.vanDerPolDamping_apply]
    continuity
  have hg_cont : Continuous (lienardG ODE.vanDerPolDamping 1) :=
    continuous_lienardG hh_cont hasUniquePositiveRoot_vanDerPol
  have hpref : Tendsto (fun xmax ↦ (lienardG ODE.vanDerPolDamping 1 xmax -
      lienardG ODE.vanDerPolDamping 1 |x₁₀|) ^ 2 / sf)
      (𝓝 2) (𝓝 ((vanDerPolG 2 - vanDerPolG |x₁₀|) ^ 2 / sf)) := by
    rw [vanDerPolG_eq_lienardG (by norm_num : (1 : ℝ) ≤ |2|),
      vanDerPolG_eq_lienardG (by rwa [abs_abs])]
    exact (((hg_cont.continuousAt.sub tendsto_const_nhds).pow 2).div_const sf).tendsto
  rcases lt_trichotomy |x₁₀| 2 with hlt | heq | hgt
  · rw [smallDampingMinWnc_of_abs_le hlt.le]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioi_mem_nhds hlt] with xmax hxmax
    exact (minWncScaled_of_abs_le hxmax.le).symm
  · rw [smallDampingMinWnc_of_abs_le heq.le]
    have hpref0 : Tendsto (fun xmax ↦ ‖(lienardG ODE.vanDerPolDamping 1 xmax -
        lienardG ODE.vanDerPolDamping 1 |x₁₀|) ^ 2 / sf‖) (𝓝 2) (𝓝 0) := by
      have h0 : Tendsto (fun xmax ↦ (lienardG ODE.vanDerPolDamping 1 xmax -
          lienardG ODE.vanDerPolDamping 1 |x₁₀|) ^ 2 / sf) (𝓝 2) (𝓝 0) := by
        simpa [heq, sub_self] using hpref
      simpa [norm_zero] using h0.norm
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun xmax ↦ ?_) hpref0)
    rw [minWncScaled_apply, norm_mul, Real.norm_eq_abs]
    have h_le : |heaviside (|x₁₀| - xmax)| ≤ 1 := by
      rw [heaviside_def]; split_ifs <;> norm_num
    calc ‖(lienardG ODE.vanDerPolDamping 1 xmax -
          lienardG ODE.vanDerPolDamping 1 |x₁₀|) ^ 2 / sf‖ * |heaviside (|x₁₀| - xmax)|
        ≤ ‖(lienardG ODE.vanDerPolDamping 1 xmax -
            lienardG ODE.vanDerPolDamping 1 |x₁₀|) ^ 2 / sf‖ * 1 :=
          mul_le_mul_of_nonneg_left h_le (norm_nonneg _)
      _ = _ := mul_one _
  · rw [smallDampingMinWnc_of_abs_gt hgt]
    refine hpref.congr' ?_
    filter_upwards [Iio_mem_nhds hgt] with xmax hxmax
    exact (minWncScaled_of_abs_gt hxmax).symm

/-- **Global optimality lower bound**: every driven Liénard trajectory starting in `{|x₁| ≥ b}`
and reaching `γ t_lc` on a symmetric limit cycle while staying in `{|x₁| ≥ b}` satisfies
`W_nc^min ≤ W_nc[x]`. -/
theorem minWnc_le_nonConservativeWork {μ : ℝ} {h V F : ℝ → ℝ} {b : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {T tf t_lc : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hL : ODE.IsLienard μ h V) (hb : HasUniquePositiveRoot h b)
    (hγ : IsSymmLienardLimitCycle μ h V γ T) (htf : 0 < tf)
    (htraj : IsDrivenLienardTraj μ h V F tf x) (hxf : x tf = γ t_lc)
    (hdom : ∀ t ∈ Icc 0 tf, b ≤ |x t 0|) :
    minWnc μ h b (limitCycleMaxAmp γ) tf (x 0 0) ≤ nonConservativeWork μ h tf x := by
  set xmax := limitCycleMaxAmp γ
  rcases le_or_gt |x 0 0| xmax with hle | hgt
  · rw [minWnc_of_abs_le hle]
    exact nonConservativeWork_nonneg_of_dissipative hL.mu_pos.le htf.le hL.even_h hb hdom
  · have hh_cont := hL.contDiff_h.continuous
    have hh_pos := (hasUniquePositiveRoot_iff.mp hb).2.2.2
    have hcs := min_nonConservativeWork_le_of_isDrivenLienardTraj hL.mu_pos.le htf hh_cont
      hL.even_h hb htraj hdom
    refine le_trans ?_ hcs
    rw [minWnc_of_abs_gt hgt]
    refine div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left ?_ hL.mu_pos.le) htf.le
    have hx_cont := (ODE.continuousOn_iff_coord.mp (isDrivenLienardTraj_iff.mp htraj).2.1).1
    have hxf_bd := abs_coord_le_limitCycleMaxAmp hγ t_lc
    rw [← hxf] at hxf_bd
    have hbm : b < xmax := (root_lt_limitCycleMaxAmp_of_symm hL hb hγ).1
    rcases endpoints_same_branch_of_abs_ge htf.le hb.pos hx_cont hdom with
      ⟨h0b, hfb⟩ | ⟨h0b, hfb⟩
    · have h0_pos : 0 < x 0 0 := hb.pos.trans_le h0b
      rw [abs_of_pos h0_pos] at hgt ⊢
      have hsm := strictMonoOn_lienardG_Ici hb.pos hh_cont hh_pos
      have h1 : lienardG h b (x tf 0) ≤ lienardG h b xmax :=
        hsm.monotoneOn hfb hbm.le hxf_bd.2
      have h2 : lienardG h b xmax < lienardG h b (x 0 0) :=
        hsm hbm.le h0b hgt
      have hsub : 0 ≤ lienardG h b (x 0 0) - lienardG h b xmax ∧
          lienardG h b (x 0 0) - lienardG h b xmax ≤
            lienardG h b (x 0 0) - lienardG h b (x tf 0) := ⟨by linarith, by linarith⟩
      nlinarith [hsub.1, hsub.2]
    · have h0_neg : x 0 0 < 0 := by linarith [hb.pos]
      rw [abs_of_neg h0_neg] at hgt ⊢
      have hsm := strictMonoOn_lienardG_Iic hb.pos hh_cont hh_pos
      have h1 : lienardG h b (x 0 0) < lienardG h b (-xmax) :=
        hsm h0b (by linarith : -xmax ≤ -b) (by linarith)
      have h2 : lienardG h b (-xmax) ≤ lienardG h b (x tf 0) :=
        hsm.monotoneOn (by linarith : -xmax ≤ -b) hfb hxf_bd.1
      rw [lienardG_neg] at h1 h2
      have hneg0 : lienardG h b (-x 0 0) = -lienardG h b (x 0 0) := by
        rw [lienardG_neg]
      rw [hneg0]
      nlinarith [show 0 ≤ -lienardG h b xmax - lienardG h b (x 0 0) by linarith,
        show -lienardG h b xmax - lienardG h b (x 0 0) ≤
          lienardG h b (x tf 0) - lienardG h b (x 0 0) by linarith]

/-- **Work–time speed limit** (`s_f W_nc ≥ [g(x_LC^{max}) - g(|x₁₀|)]² H(|x₁₀| - x_LC^{max})`,
Section 3.5). -/
theorem speedLimit_Wnc {μ : ℝ} {h V F : ℝ → ℝ} {b : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {T tf t_lc : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hL : ODE.IsLienard μ h V) (hb : HasUniquePositiveRoot h b)
    (hγ : IsSymmLienardLimitCycle μ h V γ T) (htf : 0 < tf)
    (htraj : IsDrivenLienardTraj μ h V F tf x) (hxf : x tf = γ t_lc)
    (hdom : ∀ t ∈ Icc 0 tf, b ≤ |x t 0|) :
    (lienardG h b (limitCycleMaxAmp γ) - lienardG h b |x 0 0|) ^ 2 *
        heaviside (|x 0 0| - limitCycleMaxAmp γ) ≤
      (tf / μ) * nonConservativeWork μ h tf x := by
  have hmin := minWnc_le_nonConservativeWork hL hb hγ htf htraj hxf hdom
  rw [minWnc_eq_minWncScaled, minWncScaled_apply] at hmin
  have hsf : 0 < tf / μ := div_pos htf hL.mu_pos
  have hmul := mul_le_mul_of_nonneg_left hmin hsf.le
  calc (lienardG h b (limitCycleMaxAmp γ) - lienardG h b |x 0 0|) ^ 2 *
        heaviside (|x 0 0| - limitCycleMaxAmp γ)
      = (tf / μ) * ((lienardG h b (limitCycleMaxAmp γ) - lienardG h b |x 0 0|) ^ 2 / (tf / μ) *
          heaviside (|x 0 0| - limitCycleMaxAmp γ)) := by
        field_simp [htf.ne', hL.mu_pos.ne']
    _ ≤ (tf / μ) * nonConservativeWork μ h tf x := hmul

/-- **Minimum synchronization time speed limit** (`s_f ≥ s_f^{min}`, Section 3.5). -/
theorem speedLimit_time {μ : ℝ} {h V F : ℝ → ℝ} {b : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {T tf t_lc : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hL : ODE.IsLienard μ h V) (hb : HasUniquePositiveRoot h b)
    (hγ : IsSymmLienardLimitCycle μ h V γ T) (htf : 0 < tf)
    (htraj : IsDrivenLienardTraj μ h V F tf x) (hxf : x tf = γ t_lc)
    (hdom : ∀ t ∈ Icc 0 tf, b ≤ |x t 0|) (hW : 0 < nonConservativeWork μ h tf x) :
    (lienardG h b (limitCycleMaxAmp γ) - lienardG h b |x 0 0|) ^ 2 /
        nonConservativeWork μ h tf x * heaviside (|x 0 0| - limitCycleMaxAmp γ) ≤
      tf / μ := by
  have hsl := speedLimit_Wnc hL hb hγ htf htraj hxf hdom
  rw [div_mul_eq_mul_div, div_le_iff₀ hW]
  linarith

/-- Inside achievability (`b < |x₁₀| ≤ x_LC^{max}`): both the upper (`A_f`, `x₂ ≥ 0`) and lower
(`A'_f`, `x₂ ≤ 0`) limit-cycle branch points at `x₁ = x₁₀` are reached by smooth
`IsDrivenLienardTraj` regularizations staying strictly inside `{b < |x₁|}` with
`W_nc → 0 = W_nc^{min}`. -/
theorem minWnc_achievable_inside {μ : ℝ} {h V : ℝ → ℝ} {b : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {T tf x₁₀ x₂₀ : ℝ}
    (hL : ODE.IsLienard μ h V) (hb : HasUniquePositiveRoot h b)
    (hγ : IsSymmLienardLimitCycle μ h V γ T) (htf : 0 < tf)
    (hx_gt : b < |x₁₀|) (hx_le : |x₁₀| ≤ limitCycleMaxAmp γ) :
    ∃ t_up t_lo : ℝ,
      γ t_up 0 = x₁₀ ∧ 0 ≤ γ t_up 1 ∧
      γ t_lo 0 = x₁₀ ∧ γ t_lo 1 ≤ 0 ∧
      (|x₁₀| < limitCycleMaxAmp γ → 0 < γ t_up 1 ∧ γ t_lo 1 < 0) ∧
      minWnc μ h b (limitCycleMaxAmp γ) tf x₁₀ = 0 ∧
      (∀ t_lc ∈ ({t_up, t_lo} : Set ℝ),
        (∀ᶠ ε in 𝓝[>] 0,
          IsDrivenLienardTraj μ h V
            (smoothedELForce μ h V b x₁₀ x₂₀ x₁₀ (γ t_lc 1) tf ε) tf
            (smoothedELTraj h b x₁₀ x₂₀ x₁₀ (γ t_lc 1) tf ε) ∧
          smoothedELTraj h b x₁₀ x₂₀ x₁₀ (γ t_lc 1) tf ε 0 = ODE.vec2 x₁₀ x₂₀ ∧
          smoothedELTraj h b x₁₀ x₂₀ x₁₀ (γ t_lc 1) tf ε tf = γ t_lc ∧
          (∀ t ∈ Icc 0 tf, b < |smoothedELTraj h b x₁₀ x₂₀ x₁₀ (γ t_lc 1) tf ε t 0|)) ∧
        Tendsto (fun ε ↦ nonConservativeWork μ h tf
          (smoothedELTraj h b x₁₀ x₂₀ x₁₀ (γ t_lc 1) tf ε))
          (𝓝[>] 0) (𝓝 (minWnc μ h b (limitCycleMaxAmp γ) tf x₁₀))) := by
  have hγ_lc := (isSymmLienardLimitCycle_iff.mp hγ).1
  have hmin_amp := limitCycleMinAmp_eq_neg_maxAmp hγ
  have hx_mem : x₁₀ ∈ Icc (limitCycleMinAmp γ) (limitCycleMaxAmp γ) := by
    rw [hmin_amp]; exact abs_le.mp hx_le
  obtain ⟨t_up, htup0, htup1⟩ := exists_upper_branch_of_mem_Icc hL hγ_lc hx_mem
  obtain ⟨t_lo, htlo0, htlo1⟩ := exists_lower_branch_of_mem_Icc hL hγ_lc hx_mem
  have hstrict : (b < x₁₀ ∧ b < x₁₀) ∨ (x₁₀ < -b ∧ x₁₀ < -b) := by
    rcases lt_or_ge x₁₀ 0 with hx0 | hx0
    · rw [abs_of_neg hx0] at hx_gt; exact Or.inr ⟨by linarith, by linarith⟩
    · rw [abs_of_nonneg hx0] at hx_gt; exact Or.inl ⟨hx_gt, hx_gt⟩
  have hh_pos := (hasUniquePositiveRoot_iff.mp hb).2.2.2
  have hmin0 : minWnc μ h b (limitCycleMaxAmp γ) tf x₁₀ = 0 := minWnc_of_abs_le hx_le
  refine ⟨t_up, t_lo, htup0, htup1, htlo0, htlo1, fun hx_lt ↦ ?_, hmin0, fun t_lc htlc ↦ ?_⟩
  · have hx_ioo : x₁₀ ∈ Ioo (limitCycleMinAmp γ) (limitCycleMaxAmp γ) := by
      rw [hmin_amp]; exact abs_lt.mp hx_lt
    have hup_pos : 0 < γ t_up 1 := lt_of_le_of_ne htup1 fun h0 ↦ by
      rcases (vel_eq_zero_iff_extremal hL hγ_lc t_up).mp h0.symm with hM | hm
      · linarith [hx_ioo.2, htup0, hM]
      · linarith [hx_ioo.1, htup0, hm]
    have hlo_neg : γ t_lo 1 < 0 := lt_of_le_of_ne htlo1 fun h0 ↦ by
      rcases (vel_eq_zero_iff_extremal hL hγ_lc t_lo).mp h0 with hM | hm
      · linarith [hx_ioo.2, htlo0, hM]
      · linarith [hx_ioo.1, htlo0, hm]
    exact ⟨hup_pos, hlo_neg⟩
  · have hpos_eq : γ t_lc 0 = x₁₀ := by
      rcases htlc with rfl | rfl <;> assumption
    have hev_dom := smoothedELPos_strict_abs_gt (x₂₀ := x₂₀) (x₂f := γ t_lc 1)
      hb.pos hL.contDiff_h.continuous hL.even_h hh_pos hstrict htf
    have hlim : Tendsto (fun ε ↦ nonConservativeWork μ h tf
        (smoothedELTraj h b x₁₀ x₂₀ x₁₀ (γ t_lc 1) tf ε))
        (𝓝[>] 0) (𝓝 (minWnc μ h b (limitCycleMaxAmp γ) tf x₁₀)) := by
      rw [hmin0]
      simpa only [elConstC1_self, zero_pow two_ne_zero, mul_zero, zero_mul] using
        tendsto_nonConservativeWork_smoothedELTraj (μ := μ) (x₂₀ := x₂₀) (x₂f := γ t_lc 1)
          hb.pos hL.contDiff_h.continuous hL.even_h hh_pos (Or.inl hstrict) htf
    refine ⟨?_, hlim⟩
    filter_upwards [hev_dom, Ioo_mem_nhdsGT (half_pos htf)] with ε hdom hε
    refine ⟨isDrivenLienardTraj_smoothedELTraj hb.pos hL.contDiff_h hL.even_h hh_pos
        (hL.contDiff_V.of_le one_le_two) (Or.inl hstrict) htf hε.1 hε.2,
      smoothedELTraj_zero hε.1, ?_, fun t ht ↦ ?_⟩
    · rw [smoothedELTraj_tf hε.1 hε.2, ← hpos_eq, ODE.vec2_eta]
    · simpa only [smoothedELTraj_apply, ODE.vec2_zero] using hdom t ht

/-- Outside achievability (`x_LC^{max} < |x₁₀|`): the extremal limit-cycle point
`(x₁f^{opt}, 0)` is approached by smooth `IsDrivenLienardTraj` regularizations staying strictly
inside `{b < |x₁|}` with `W_nc → W_nc^{min}`. -/
theorem minWnc_achievable_outside {μ : ℝ} {h V : ℝ → ℝ} {b : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {T tf x₁₀ x₂₀ : ℝ}
    (hL : ODE.IsLienard μ h V) (hb : HasUniquePositiveRoot h b)
    (hγ : IsSymmLienardLimitCycle μ h V γ T) (htf : 0 < tf)
    (hx_gt : limitCycleMaxAmp γ < |x₁₀|) :
    ∃ t_opt : ℝ,
      γ t_opt = ODE.vec2 (optFinalPosWnc (limitCycleMaxAmp γ) x₁₀) 0 ∧
      (∀ᶠ ε in 𝓝[>] 0,
        IsDrivenLienardTraj μ h V
          (smoothedELForce μ h V b x₁₀ x₂₀ (optFinalPosWnc (limitCycleMaxAmp γ) x₁₀) 0 tf ε) tf
          (smoothedELTraj h b x₁₀ x₂₀ (optFinalPosWnc (limitCycleMaxAmp γ) x₁₀) 0 tf ε) ∧
        smoothedELTraj h b x₁₀ x₂₀
          (optFinalPosWnc (limitCycleMaxAmp γ) x₁₀) 0 tf ε 0 = ODE.vec2 x₁₀ x₂₀ ∧
        smoothedELTraj h b x₁₀ x₂₀
          (optFinalPosWnc (limitCycleMaxAmp γ) x₁₀) 0 tf ε tf = γ t_opt ∧
        (∀ t ∈ Icc 0 tf,
          b < |smoothedELTraj h b x₁₀ x₂₀
            (optFinalPosWnc (limitCycleMaxAmp γ) x₁₀) 0 tf ε t 0|)) ∧
      Tendsto (fun ε ↦ nonConservativeWork μ h tf
        (smoothedELTraj h b x₁₀ x₂₀ (optFinalPosWnc (limitCycleMaxAmp γ) x₁₀) 0 tf ε))
        (𝓝[>] 0) (𝓝 (minWnc μ h b (limitCycleMaxAmp γ) tf x₁₀)) := by
  set xmax := limitCycleMaxAmp γ
  set x₁f := optFinalPosWnc xmax x₁₀
  have hγ_lc := (isSymmLienardLimitCycle_iff.mp hγ).1
  have hbm : b < xmax := (root_lt_limitCycleMaxAmp_of_symm hL hb hγ).1
  have hx_b : b < |x₁₀| := hbm.trans hx_gt
  have hstrict := optFinalPosWnc_strict_branch hb.pos hbm hx_b
  have hh_pos := (hasUniquePositiveRoot_iff.mp hb).2.2.2
  have hex_topt : ∃ t_opt : ℝ, γ t_opt = ODE.vec2 x₁f 0 := by
    rcases lt_or_ge x₁₀ 0 with hx0 | hx0
    · obtain ⟨t_opt, ht0⟩ := exists_eq_limitCycleMinAmp hγ_lc
      rw [limitCycleMinAmp_eq_neg_maxAmp hγ] at ht0
      have hxf_eq : x₁f = -xmax := by
        refine optFinalPosWnc_of_lt_neg (hb.pos.trans hbm).le ?_
        rw [abs_of_neg hx0] at hx_gt; linarith
      have hv0 : γ t_opt 1 = 0 :=
        (vel_eq_zero_iff_symm_extremal hL hγ t_opt).mpr (Or.inr ht0)
      exact ⟨t_opt, ODE.vec2_ext_iff.mpr
        ⟨by rw [ht0, hxf_eq, ODE.vec2_zero], by rw [hv0, ODE.vec2_one]⟩⟩
    · obtain ⟨t_opt, ht0⟩ := exists_eq_limitCycleMaxAmp hγ_lc
      have hxf_eq : x₁f = xmax := by
        refine optFinalPosWnc_of_gt (hb.pos.trans hbm).le ?_
        rwa [abs_of_nonneg hx0] at hx_gt
      have hv0 : γ t_opt 1 = 0 :=
        (vel_eq_zero_iff_symm_extremal hL hγ t_opt).mpr (Or.inl ht0)
      exact ⟨t_opt, ODE.vec2_ext_iff.mpr
        ⟨by rw [ht0, hxf_eq, ODE.vec2_zero], by rw [hv0, ODE.vec2_one]⟩⟩
  obtain ⟨t_opt, ht_opt⟩ := hex_topt
  have hev_dom := smoothedELPos_strict_abs_gt (x₂₀ := x₂₀) (x₂f := 0)
    hb.pos hL.contDiff_h.continuous hL.even_h hh_pos hstrict htf
  have hlim : Tendsto (fun ε ↦ nonConservativeWork μ h tf
      (smoothedELTraj h b x₁₀ x₂₀ x₁f 0 tf ε))
      (𝓝[>] 0) (𝓝 (minWnc μ h b xmax tf x₁₀)) := by
    have hraw := tendsto_nonConservativeWork_smoothedELTraj (μ := μ) (x₂₀ := x₂₀) (x₂f := 0)
      hb.pos hL.contDiff_h.continuous hL.even_h hh_pos (Or.inl hstrict) htf
    have hlim_eq : μ * elConstC1 h b x₁₀ x₁f tf ^ 2 * tf = minWnc μ h b xmax tf x₁₀ := by
      rw [minWnc_eq_optFinalPosWnc _ _ _ (hb.pos.trans hbm).le, elConstC1_apply]
      change μ * ((lienardG h b x₁f - lienardG h b x₁₀) / tf) ^ 2 * tf =
        μ * (lienardG h b x₁f - lienardG h b x₁₀) ^ 2 / tf
      field_simp [htf.ne']
    rwa [hlim_eq] at hraw
  refine ⟨t_opt, ht_opt, ?_, hlim⟩
  filter_upwards [hev_dom, Ioo_mem_nhdsGT (half_pos htf)] with ε hdom hε
  refine ⟨isDrivenLienardTraj_smoothedELTraj hb.pos hL.contDiff_h hL.even_h hh_pos
      (hL.contDiff_V.of_le one_le_two) (Or.inl hstrict) htf hε.1 hε.2,
    smoothedELTraj_zero hε.1, ?_, fun t ht ↦ ?_⟩
  · rw [smoothedELTraj_tf hε.1 hε.2, ht_opt]
  · simpa only [smoothedELTraj_apply, ODE.vec2_zero] using hdom t ht

/-- **Unified achievability of `W_nc^{min}` on a symmetric limit cycle**: for any `(x₁₀, x₂₀)`
with `b < |x₁₀|`, the optimal limit-cycle endpoint `(x₁f^{opt}, γ₂)` is reached by
`smoothedELTraj` staying in `{b < |x₁|}` with `W_nc → minWnc`. -/
theorem minWnc_achievable_on_limitCycle {μ : ℝ} {h V : ℝ → ℝ} {b : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {T tf x₁₀ x₂₀ : ℝ}
    (hL : ODE.IsLienard μ h V) (hb : HasUniquePositiveRoot h b)
    (hγ : IsSymmLienardLimitCycle μ h V γ T) (htf : 0 < tf)
    (hx_gt : b < |x₁₀|) :
    ∃ t_lc : ℝ, γ t_lc 0 = optFinalPosWnc (limitCycleMaxAmp γ) x₁₀ ∧
      (∀ᶠ ε in 𝓝[>] 0,
        IsDrivenLienardTraj μ h V
          (smoothedELForce μ h V b x₁₀ x₂₀ (γ t_lc 0) (γ t_lc 1) tf ε) tf
          (smoothedELTraj h b x₁₀ x₂₀ (γ t_lc 0) (γ t_lc 1) tf ε) ∧
        smoothedELTraj h b x₁₀ x₂₀ (γ t_lc 0) (γ t_lc 1) tf ε 0 = ODE.vec2 x₁₀ x₂₀ ∧
        smoothedELTraj h b x₁₀ x₂₀ (γ t_lc 0) (γ t_lc 1) tf ε tf = γ t_lc ∧
        (∀ t ∈ Icc 0 tf,
          b < |smoothedELTraj h b x₁₀ x₂₀ (γ t_lc 0) (γ t_lc 1) tf ε t 0|)) ∧
      Tendsto (fun ε ↦ nonConservativeWork μ h tf
        (smoothedELTraj h b x₁₀ x₂₀ (γ t_lc 0) (γ t_lc 1) tf ε))
        (𝓝[>] 0) (𝓝 (minWnc μ h b (limitCycleMaxAmp γ) tf x₁₀)) := by
  rcases le_or_gt |x₁₀| (limitCycleMaxAmp γ) with hle | hgt
  · obtain ⟨t_up, t_lo, htup0, -, -, -, -, -, hach⟩ :=
      minWnc_achievable_inside (x₂₀ := x₂₀) hL hb hγ htf hx_gt hle
    obtain ⟨hev, hlim⟩ := hach t_up (by simp)
    refine ⟨t_up, ?_, ?_, ?_⟩
    · rw [htup0, optFinalPosWnc_of_abs_le hle]
    · simpa only [htup0] using hev
    · simpa only [htup0] using hlim
  · obtain ⟨t_opt, htopt, hev, hlim⟩ :=
      minWnc_achievable_outside hL hb hγ htf hgt
    have ht0 : γ t_opt 0 = optFinalPosWnc (limitCycleMaxAmp γ) x₁₀ := by
      rw [htopt, ODE.vec2_zero]
    have ht1 : γ t_opt 1 = 0 := by rw [htopt, ODE.vec2_one]
    refine ⟨t_opt, ht0, ?_, ?_⟩
    · simpa only [ht0, ht1] using hev
    · simpa only [ht0, ht1] using hlim

/-- **Exact Euler–Lagrange attainment**: the unsmoothed `optimalELTraj` to `optFinalPosWnc`
attains `nonConservativeWork = minWnc` exactly whenever `b < xmax`. -/
theorem nonConservativeWork_minWnc_EL {μ : ℝ} {h : ℝ → ℝ} {b xmax tf x₁₀ : ℝ}
    (hb : HasUniquePositiveRoot h b) (hh : Continuous h) (heven : Function.Even h)
    (hbm : b < xmax) (htf : 0 < tf) :
    nonConservativeWork μ h tf (optimalELTraj h b x₁₀ (optFinalPosWnc xmax x₁₀) tf) =
      minWnc μ h b xmax tf x₁₀ := by
  have hh_pos := (hasUniquePositiveRoot_iff.mp hb).2.2.2
  rcases le_or_gt |x₁₀| xmax with hle | hgt
  · rw [optFinalPosWnc_of_abs_le hle, minWnc_of_abs_le hle, nonConservativeWork_apply]
    have hzero : ∀ t, h (optimalELTraj h b x₁₀ x₁₀ tf t 0) *
        optimalELTraj h b x₁₀ x₁₀ tf t 1 ^ 2 = 0 := fun t ↦ by
      rw [optimalELTraj_apply, ODE.vec2_one, elConstC1_self, zero_div, zero_pow two_ne_zero,
        mul_zero]
    simp only [hzero, intervalIntegral.integral_zero, mul_zero]
  · have hstrict := optFinalPosWnc_strict_branch hb.pos hbm (hbm.trans hgt)
    rw [nonConservativeWork_optimalELTraj_eq hb.pos hh heven hh_pos hstrict htf,
      minWnc_eq_optFinalPosWnc _ _ _ (hb.pos.trans hbm).le]

/-- Admissibility of `optimalELTraj` toward `optFinalPosWnc` whenever `b ≤ |x₁₀|` and
`b < xmax`. -/
theorem isDrivenLienardTraj_minWnc_EL {μ : ℝ} {h V : ℝ → ℝ} {b xmax tf x₁₀ : ℝ}
    (hb : HasUniquePositiveRoot h b) (hh : ContDiff ℝ 1 h) (heven : Function.Even h)
    (hV : ContDiff ℝ 1 V) (hbm : b < xmax) (htf : 0 < tf) (hx : b ≤ |x₁₀|) :
    ∃ F : ℝ → ℝ, IsDrivenLienardTraj μ h V F tf
      (optimalELTraj h b x₁₀ (optFinalPosWnc xmax x₁₀) tf) := by
  have hh_pos := (hasUniquePositiveRoot_iff.mp hb).2.2.2
  rcases le_or_gt |x₁₀| xmax with hle | hgt
  · rw [optFinalPosWnc_of_abs_le hle]
    exact ⟨_, isDrivenLienardTraj_optimalELTraj_const hb.pos hh.continuous hh_pos
      (le_abs'.mp hx).symm htf⟩
  · have hstrict := optFinalPosWnc_strict_branch hb.pos hbm (hbm.trans hgt)
    exact ⟨_, isDrivenLienardTraj_optimalELTraj hb.pos hh heven hh_pos hV hstrict htf⟩

end MinWorkAndSpeedLimits

/-! ### 5. Qualitative Behavior, `x₂₀`-Independence, Monotonicity, and Asymptotics (§3.5) -/

section QualitativeBehavior

/-- **Variational infimum and `x₂₀`-independence (§3.5)**: the infimal `W_nc` over all driven
Liénard trajectories from `(x₁₀, x₂₀)` to `range γ` staying in `{|x₁| ≥ b}` equals
`minWnc μ h b (limitCycleMaxAmp γ) tf x₁₀`, independent of `x₂₀`. -/
theorem sInf_nonConservativeWork_eq_minWnc {μ : ℝ} {h V : ℝ → ℝ} {b : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {T tf x₁₀ x₂₀ : ℝ}
    (hL : ODE.IsLienard μ h V) (hb : HasUniquePositiveRoot h b)
    (hγ : IsSymmLienardLimitCycle μ h V γ T) (htf : 0 < tf) (hx_gt : b < |x₁₀|) :
    sInf {W : ℝ | ∃ F x t_lc, IsDrivenLienardTraj μ h V F tf x ∧
      x 0 = ODE.vec2 x₁₀ x₂₀ ∧ x tf = γ t_lc ∧
      (∀ t ∈ Icc 0 tf, b ≤ |x t 0|) ∧ W = nonConservativeWork μ h tf x} =
      minWnc μ h b (limitCycleMaxAmp γ) tf x₁₀ := by
  let S : Set ℝ := {W : ℝ | ∃ F x t_lc, IsDrivenLienardTraj μ h V F tf x ∧
    x 0 = ODE.vec2 x₁₀ x₂₀ ∧ x tf = γ t_lc ∧
    (∀ t ∈ Icc 0 tf, b ≤ |x t 0|) ∧ W = nonConservativeWork μ h tf x}
  obtain ⟨t_lc, -, hev, hlim⟩ := minWnc_achievable_on_limitCycle (x₂₀ := x₂₀) hL hb hγ htf hx_gt
  have hS_lb : ∀ W ∈ S, minWnc μ h b (limitCycleMaxAmp γ) tf x₁₀ ≤ W := by
    rintro W ⟨F, x, tl, htraj, hx0, hxf, hdom, rfl⟩
    simpa [hx0, ODE.vec2_zero] using
      minWnc_le_nonConservativeWork hL hb hγ htf htraj hxf hdom
  have hS_ne : S.Nonempty := by
    obtain ⟨ε, hε⟩ := hev.exists
    exact ⟨nonConservativeWork μ h tf (smoothedELTraj h b x₁₀ x₂₀ (γ t_lc 0) (γ t_lc 1) tf ε),
      _, _, t_lc, hε.1, hε.2.1, hε.2.2.1, fun t ht ↦ (hε.2.2.2 t ht).le, rfl⟩
  refine le_antisymm ?_ (le_csInf hS_ne hS_lb)
  refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
  have hlt_ev : ∀ᶠ ε in 𝓝[>] 0,
      nonConservativeWork μ h tf (smoothedELTraj h b x₁₀ x₂₀ (γ t_lc 0) (γ t_lc 1) tf ε) <
        minWnc μ h b (limitCycleMaxAmp γ) tf x₁₀ + δ :=
    hlim.eventually (Iio_mem_nhds (by linarith))
  obtain ⟨ε, hε_dom, hε_lt⟩ := (hev.and hlt_ev).exists
  have hmem : nonConservativeWork μ h tf
      (smoothedELTraj h b x₁₀ x₂₀ (γ t_lc 0) (γ t_lc 1) tf ε) ∈ S :=
    ⟨_, _, t_lc, hε_dom.1, hε_dom.2.1, hε_dom.2.2.1, fun t ht ↦ (hε_dom.2.2.2 t ht).le, rfl⟩
  exact (csInf_le ⟨minWnc μ h b (limitCycleMaxAmp γ) tf x₁₀, hS_lb⟩ hmem).trans_lt hε_lt

/-- Explicit `x₂₀`-independence of the optimal synchronization work. -/
theorem sInf_nonConservativeWork_indep_vel {μ : ℝ} {h V : ℝ → ℝ} {b : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {T tf x₁₀ x₂₀ x₂₀' : ℝ}
    (hL : ODE.IsLienard μ h V) (hb : HasUniquePositiveRoot h b)
    (hγ : IsSymmLienardLimitCycle μ h V γ T) (htf : 0 < tf) (hx_gt : b < |x₁₀|) :
    sInf {W : ℝ | ∃ F x t_lc, IsDrivenLienardTraj μ h V F tf x ∧
      x 0 = ODE.vec2 x₁₀ x₂₀ ∧ x tf = γ t_lc ∧
      (∀ t ∈ Icc 0 tf, b ≤ |x t 0|) ∧ W = nonConservativeWork μ h tf x} =
      sInf {W : ℝ | ∃ F x t_lc, IsDrivenLienardTraj μ h V F tf x ∧
        x 0 = ODE.vec2 x₁₀ x₂₀' ∧ x tf = γ t_lc ∧
        (∀ t ∈ Icc 0 tf, b ≤ |x t 0|) ∧ W = nonConservativeWork μ h tf x} := by
  rw [sInf_nonConservativeWork_eq_minWnc hL hb hγ htf hx_gt,
    sInf_nonConservativeWork_eq_minWnc hL hb hγ htf hx_gt]

/-- Monotonicity (`AntitoneOn`) of `minWncScaled` with respect to scaled connection time `s_f`
on `(0, ∞)`. -/
theorem antitoneOn_minWncScaled_sf (h : ℝ → ℝ) (b xmax x₁₀ : ℝ) :
    AntitoneOn (fun sf ↦ minWncScaled h b xmax sf x₁₀) (Ioi 0) := by
  intro s₁ hs₁ s₂ _ hle
  simp only [minWncScaled_apply]
  refine mul_le_mul_of_nonneg_right ?_ (heaviside_nonneg _)
  exact div_le_div_of_nonneg_left (sq_nonneg _) hs₁ hle

/-- Strict antitone decay of `minWncScaled` in `s_f` on `(0, ∞)` when `|x₁₀| > xmax`. -/
theorem strictAntiOn_minWncScaled_sf {h : ℝ → ℝ} {b xmax x₁₀ : ℝ}
    (hb : 0 < b) (hh : Continuous h) (hh_pos : ∀ s, b < s → 0 < h s)
    (hbm : b ≤ xmax) (hx : xmax < |x₁₀|) :
    StrictAntiOn (fun sf ↦ minWncScaled h b xmax sf x₁₀) (Ioi 0) := by
  intro s₁ hs₁ s₂ _ hlt
  dsimp only
  rw [minWncScaled_of_abs_gt hx, minWncScaled_of_abs_gt hx]
  have hg_lt : lienardG h b xmax < lienardG h b |x₁₀| :=
    strictMonoOn_lienardG_Ici hb hh hh_pos hbm (hbm.trans hx.le) hx
  have hnum_pos : 0 < (lienardG h b xmax - lienardG h b |x₁₀|) ^ 2 :=
    sq_pos_of_ne_zero (sub_ne_zero.mpr hg_lt.ne)
  exact div_lt_div_of_pos_left hnum_pos hs₁ hlt

/-- Asymptotic vanishing `minWncScaled → 0` as `s_f → +∞` (§3.5). -/
theorem tendsto_minWncScaled_sf_atTop (h : ℝ → ℝ) (b xmax x₁₀ : ℝ) :
    Tendsto (fun sf ↦ minWncScaled h b xmax sf x₁₀) atTop (𝓝 0) := by
  have heq : (fun sf ↦ minWncScaled h b xmax sf x₁₀) =
      fun sf ↦ ((lienardG h b xmax - lienardG h b |x₁₀|) ^ 2 *
        heaviside (|x₁₀| - xmax)) / sf := funext fun sf ↦ by
    rw [minWncScaled_apply, div_mul_eq_mul_div]
  rw [heq]
  exact tendsto_const_nhds.div_atTop tendsto_id

/-- Monotonicity of `minWncScaled` in `x₁₀` on `[0, ∞)` (vanishes on `[0, x_LC^{max}]` and
increases on `[x_LC^{max}, ∞)`). -/
theorem monotoneOn_minWncScaled_x0 {h : ℝ → ℝ} {b xmax sf : ℝ}
    (hb : 0 < b) (hh : Continuous h) (hh_pos : ∀ s, b < s → 0 < h s)
    (hbm : b ≤ xmax) (hsf : 0 ≤ sf) :
    MonotoneOn (fun x₁₀ ↦ minWncScaled h b xmax sf x₁₀) (Ici 0) := by
  intro x₁ hx₁ x₂ hx₂ hle
  dsimp only
  rcases le_or_gt x₂ xmax with h2_le | h2_gt
  · have h1_le : |x₁| ≤ xmax := by rw [abs_of_nonneg hx₁]; exact hle.trans h2_le
    have h2_le' : |x₂| ≤ xmax := by rw [abs_of_nonneg hx₂]; exact h2_le
    rw [minWncScaled_of_abs_le h1_le, minWncScaled_of_abs_le h2_le']
  · rcases le_or_gt x₁ xmax with h1_le | h1_gt
    · rw [minWncScaled_of_abs_le (by rw [abs_of_nonneg hx₁]; exact h1_le)]
      exact minWncScaled_nonneg h b xmax hsf x₂
    · rw [minWncScaled_of_abs_gt (by rw [abs_of_nonneg hx₁]; exact h1_gt),
        minWncScaled_of_abs_gt (by rw [abs_of_nonneg hx₂]; exact h2_gt),
        abs_of_nonneg hx₁, abs_of_nonneg hx₂]
      have hsm := strictMonoOn_lienardG_Ici hb hh hh_pos
      have hg1 : lienardG h b xmax ≤ lienardG h b x₁ :=
        hsm.monotoneOn hbm (hbm.trans h1_gt.le) h1_gt.le
      have hg12 : lienardG h b x₁ ≤ lienardG h b x₂ :=
        hsm.monotoneOn (hbm.trans h1_gt.le) (hbm.trans (h1_gt.le.trans hle)) hle
      refine div_le_div_of_nonneg_right ?_ hsf
      nlinarith [show 0 ≤ lienardG h b x₁ - lienardG h b xmax by linarith,
        show lienardG h b x₁ - lienardG h b xmax ≤
          lienardG h b x₂ - lienardG h b xmax by linarith]

/-- Strict monotonicity of `minWncScaled` with respect to `x₁₀` on `[x_LC^{max}, ∞)`. -/
theorem strictMonoOn_minWncScaled_x0 {h : ℝ → ℝ} {b xmax sf : ℝ}
    (hb : 0 < b) (hh : Continuous h) (hh_pos : ∀ s, b < s → 0 < h s)
    (hbm : b ≤ xmax) (hsf : 0 < sf) :
    StrictMonoOn (fun x₁₀ ↦ minWncScaled h b xmax sf x₁₀) (Ici xmax) := by
  intro x₁ hx₁ x₂ hx₂ hlt
  dsimp only
  have hx₁_pos : 0 < x₁ := hb.trans_le (hbm.trans hx₁)
  have hx₂_pos : 0 < x₂ := hx₁_pos.trans hlt
  have h2_gt : xmax < |x₂| := by rw [abs_of_pos hx₂_pos]; exact hx₁.trans_lt hlt
  rw [minWncScaled_of_abs_gt h2_gt, abs_of_pos hx₂_pos]
  have hsm := strictMonoOn_lienardG_Ici hb hh hh_pos
  have hg_12 : lienardG h b x₁ < lienardG h b x₂ := hsm (hbm.trans hx₁) (hbm.trans hx₂) hlt
  have hg_m1 : lienardG h b xmax ≤ lienardG h b x₁ := hsm.monotoneOn hbm (hbm.trans hx₁) hx₁
  rcases eq_or_lt_of_le hx₁ with rfl | h1_gt
  · rw [minWncScaled_of_abs_le (by rw [abs_of_pos hx₁_pos])]
    exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hg_12.ne)) hsf
  · rw [minWncScaled_of_abs_gt (by rwa [abs_of_pos hx₁_pos]), abs_of_pos hx₁_pos]
    refine div_lt_div_of_pos_right ?_ hsf
    nlinarith [show 0 ≤ lienardG h b x₁ - lienardG h b xmax by linarith,
      show lienardG h b x₁ - lienardG h b xmax < lienardG h b x₂ - lienardG h b xmax by linarith]

/-- Linear lower bound `x - 2 ≤ vanDerPolG x` for `x ≥ 2`, yielding `vanDerPolG x → +∞`. -/
theorem tendsto_vanDerPolG_atTop : Tendsto vanDerPolG atTop atTop := by
  have hbound : ∀ x : ℝ, 2 ≤ x → x - 2 ≤ vanDerPolG x := fun x hx ↦ by
    have hx1 : 1 ≤ |x| := by rw [abs_of_pos (by linarith)]; linarith
    rw [vanDerPolG_eq_lienardG hx1, lienardG_of_pos (by linarith)]
    have hcont : Continuous fun s : ℝ ↦ Real.sqrt (ODE.vanDerPolDamping s) :=
      Real.continuous_sqrt.comp (by
        rw [show ODE.vanDerPolDamping = fun s : ℝ ↦ s ^ 2 - 1 from
          funext ODE.vanDerPolDamping_apply]
        continuity)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) 1 2) (hcont.intervalIntegrable (μ := volume) 2 x)
    have h12 : 0 ≤ ∫ s in (1 : ℝ)..2, Real.sqrt (ODE.vanDerPolDamping s) :=
      intervalIntegral.integral_nonneg (by norm_num) fun s _ ↦ Real.sqrt_nonneg _
    have h2x : x - 2 ≤ ∫ s in (2 : ℝ)..x, Real.sqrt (ODE.vanDerPolDamping s) := by
      have hconst : ∫ _ in (2 : ℝ)..x, (1 : ℝ) = x - 2 := by
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
      rw [← hconst]
      refine intervalIntegral.integral_mono_on hx intervalIntegrable_const
        (hcont.intervalIntegrable 2 x) fun s hs ↦ ?_
      rw [ODE.vanDerPolDamping_apply]
      exact Real.one_le_sqrt.mpr (by nlinarith [hs.1])
    linarith
  have hsub_top : Tendsto (fun x : ℝ ↦ x - 2) atTop atTop :=
    Filter.tendsto_atTop.mpr fun M ↦ eventually_atTop.mpr ⟨M + 2, fun x hx ↦ by linarith⟩
  refine tendsto_atTop_mono' atTop ?_ hsub_top
  filter_upwards [Ici_mem_atTop (2 : ℝ)] with x hx
  exact hbound x hx

/-- Divergence `minWnc → +∞` as `x₁₀ → +∞` for the van der Pol oscillator (§3.5, Fig. 3). -/
theorem tendsto_vanDerPol_minWnc_x0_atTop {μ xmax tf : ℝ} (hμ : 0 < μ) (htf : 0 < tf) :
    Tendsto (fun x₁₀ ↦ minWnc μ ODE.vanDerPolDamping 1 xmax tf x₁₀) atTop atTop := by
  have hg_top : Tendsto (fun x₁₀ ↦ lienardG ODE.vanDerPolDamping 1 |x₁₀|) atTop atTop := by
    refine tendsto_vanDerPolG_atTop.congr' ?_
    filter_upwards [Ici_mem_atTop (1 : ℝ)] with x hx
    change 1 ≤ x at hx
    rw [abs_of_nonneg (zero_le_one.trans hx),
      vanDerPolG_eq_lienardG (by rwa [abs_of_nonneg (zero_le_one.trans hx)])]
  have hsub : Tendsto (fun x₁₀ ↦ lienardG ODE.vanDerPolDamping 1 |x₁₀| -
      lienardG ODE.vanDerPolDamping 1 xmax) atTop atTop :=
    Filter.tendsto_atTop.mpr fun M ↦
      (Filter.tendsto_atTop.mp hg_top (M + lienardG ODE.vanDerPolDamping 1 xmax)).mono
        fun x hx ↦ by linarith
  have hsq : Tendsto (fun x₁₀ ↦ (lienardG ODE.vanDerPolDamping 1 xmax -
      lienardG ODE.vanDerPolDamping 1 |x₁₀|) ^ 2) atTop atTop := by
    have hpow : Tendsto (fun u : ℝ ↦ u ^ 2) atTop atTop := tendsto_pow_atTop two_ne_zero
    exact (hpow.comp hsub).congr fun x ↦ by simp only [Function.comp_apply]; ring
  have hscaled : Tendsto (fun x₁₀ ↦ μ * (lienardG ODE.vanDerPolDamping 1 xmax -
      lienardG ODE.vanDerPolDamping 1 |x₁₀|) ^ 2 / tf) atTop atTop :=
    (hsq.const_mul_atTop hμ).atTop_div_const htf
  refine hscaled.congr' ?_
  filter_upwards [Ioi_mem_atTop (max xmax 0)] with x hx
  have hxmax : xmax < |x| := (le_max_left xmax 0).trans_lt hx |>.trans_le (le_abs_self x)
  exact (minWnc_of_abs_gt hxmax).symm

/-- Small-damping divergence `smallDampingMinWnc → +∞` as `x₁₀ → +∞` (§3.5, Fig. 3). -/
theorem tendsto_smallDampingMinWnc_x0_atTop {sf : ℝ} (hsf : 0 < sf) :
    Tendsto (fun x₁₀ ↦ smallDampingMinWnc sf x₁₀) atTop atTop := by
  have h := tendsto_vanDerPol_minWnc_x0_atTop (μ := 1) (xmax := 2) (tf := sf) one_pos hsf
  refine h.congr' ?_
  filter_upwards [Ici_mem_atTop (2 : ℝ)] with x hx
  change 2 ≤ x at hx
  have hx1 : 1 ≤ |x| := by rw [abs_of_nonneg (by linarith)]; linarith
  have h2 : (1 : ℝ) ≤ |2| := by norm_num
  rw [minWnc_apply, smallDampingMinWnc_apply, one_mul,
    vanDerPolG_eq_lienardG h2, vanDerPolG_eq_lienardG (by rwa [abs_abs])]

end QualitativeBehavior

end Papers.arxiv_2407_03435
