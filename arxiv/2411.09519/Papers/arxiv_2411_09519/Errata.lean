module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nataliya A. Balabanova, Manh Hong Duong,
   "Adaptive dynamics for individual payoff game-theoretic models of vaccination",
   arXiv:2411.09519 (v3), https://arxiv.org/abs/2411.09519. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Parity
public import Papers.arxiv_2411_09519.Defs
public import Papers.arxiv_2411_09519.Equilibria
public import Papers.arxiv_2411_09519.Bifurcations
public import Papers.arxiv_2411_09519.Examples

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Counterexamples on Smooth Vaccination Probability Functions for Source Statement Discrepancies

This module formalizes under standard Lean axioms concrete witnesses and counterexamples on
smooth infection-probability functions satisfying `IsVaccinationProbability` that clarify statement
discrepancies and implicit regularity or nondegeneracy hypotheses in Balabanova and Duong
(`arXiv:2411.09519v3`).

## Main declarations

* `Papers.arxiv_2411_09519.deriv_literal_generalPayoff_substitution`,
  `Papers.arxiv_2411_09519.literal_generalPayoff_substitution_ne_mutantPayoff`: comparison
  between `-r p - π(p)(1 - P)` at `p = populationCoverage ε P Q` and `mutantPayoff`, together with
  its focal-strategy derivative on `example2Payoff`.
* `Papers.arxiv_2411_09519.not_exists_pos_lt_one_on_Icc_and_apply_zero`,
  `Papers.arxiv_2411_09519.not_exists_pos_lt_one_on_Icc_and_eq_zero_of_gt`: incompatibility of
  requiring strict bounds `0 < π(p) < 1` on `[0, 1]` simultaneously with `π(0) = 1` or with
  `π(p) = 0` for `p > pStar` (`pStar < 1`).
* `Papers.arxiv_2411_09519.deriv_preimage_one_sub_r_div_eps_empty_on_Icc`,
  `Papers.arxiv_2411_09519.deriv_convexPayoff_preimage_one_sub_r_div_eps_empty`,
  `Papers.arxiv_2411_09519.neg_one_sub_r_div_eps_preimage_lt_convexEquilibrium`,
  `Papers.arxiv_2411_09519.not_tendsto_convexEquilibrium_r_one_zero_of_eps_pos`: empty preimage
  of `(1 - r) / ε > 0` under `deriv π`, strict failure of `(deriv π)⁻¹(-(1 - r) / ε)` as an upper
  bound on `convexPayoff (1 / 2)`, and non-convergence of `convexEquilibrium` to `0` as `r → 1⁻`
  at fixed `ε ∈ (0, 1]`.
* `Papers.arxiv_2411_09519.cubicInflectionPayoff`,
  `Papers.arxiv_2411_09519.isVaccinationProbability_cubicInflectionPayoff`,
  `Papers.arxiv_2411_09519.deriv_cubicInflectionPayoff_lt_zero`,
  `Papers.arxiv_2411_09519.nonDegenerateEquilibria_cubicInflectionPayoff_empty`,
  `Papers.arxiv_2411_09519.existsUnique_equilibrium_cubicInflectionPayoff_nhds_r`,
  `Papers.arxiv_2411_09519.local_equilibria_cubicInflectionPayoff_nonempty_nhds_eps`: smooth
  strictly decreasing vaccination probability exhibiting a cubic inflection degenerate equilibrium
  where the set of nondegenerate equilibria is empty (even cardinality `0`) and equilibria persist
  locally on both sides of the critical parameter in both `r` and `ε`.
* `Papers.arxiv_2411_09519.pStar_mem_equilibria_r_zero`,
  `Papers.arxiv_2411_09519.inflectionSlopePayoff`,
  `Papers.arxiv_2411_09519.isVaccinationProbability_inflectionSlopePayoff`,
  `Papers.arxiv_2411_09519.not_exists_swap_graph_epsBifurcationSet_inflectionSlopePayoff`:
  inclusion of `pStar` in `equilibria π 0 ε`, and a smooth strictly decreasing vaccination
  probability with an interior horizontal inflection `π'(1 / 2) = 0` whose `ε`-bifurcation diagram
  contains `[0, 1] × {1 / 2}` and is not a rotated function graph.
* `Papers.arxiv_2411_09519.literal_example1Gluing_seven_tenths`,
  `Papers.arxiv_2411_09519.example1UnnormPayoff_zero_ne_one`,
  `Papers.arxiv_2411_09519.literal_example2Gluing_seven_sixteenths`: evaluation of the literal
  affine shifts and unnormalized initial value in the concrete gluing examples.

## Source correspondence

* `main.tex`, Section 2.1, Eq. (2.1) vs Eq. (2.3) (lines 72–88).
* `main.tex`, Section 3, standing assumptions (lines 129–134),
  Theorem `\label{st: existence of zeros}`(ii) (line 151), Remark 3.2 (line 269), and Lemma
  `\label{st: number of equilibria}`(1) (line 282).
* `main.tex`, Section 4.1 (lines 316, 321) and Section 4.2 (lines
  343–355, 440).
* `main.tex`, Section 5, Examples 5.1 and 5.2 (lines 639, 644–647,
  659).
-/

public section

open Filter Set
open scoped Topology ContDiff

namespace Papers.arxiv_2411_09519

private theorem isVaccinationProbability_of_strictAntiOn {π : ℝ → ℝ} {pStar : ℝ}
    (hp0 : 0 < pStar) (hp1 : pStar ≤ 1) (hsmooth : ContDiff ℝ (⊤ : ℕ∞) π)
    (hanti : StrictAntiOn π (Icc 0 pStar)) (h0 : π 0 = 1) (hzero : ∀ p ≥ pStar, π p = 0) :
    IsVaccinationProbability π pStar where
  pStar_pos := hp0
  pStar_le_one := hp1
  smooth := hsmooth
  pos_lt_one_on_Ioo := fun p hp ↦
    ⟨hzero pStar le_rfl ▸ hanti ⟨hp.1.le, hp.2.le⟩ ⟨hp0.le, le_rfl⟩ hp.2,
     h0 ▸ hanti ⟨le_rfl, hp0.le⟩ ⟨hp.1.le, hp.2.le⟩ hp.1⟩
  antitoneOn_Icc := fun x hx y hy hxy ↦ by
    rcases lt_or_ge x pStar with hxp | hxp
    · rcases le_or_gt y pStar with hyp | hyp
      · exact hanti.antitoneOn ⟨hx.1, hxp.le⟩ ⟨hy.1, hyp⟩ hxy
      · rw [hzero y hyp.le, ← hzero pStar le_rfl]
        exact (hanti ⟨hx.1, hxp.le⟩ ⟨hp0.le, le_rfl⟩ hxp).le
    · rw [hzero x hxp, hzero y (hxp.trans hxy)]
  apply_zero := h0
  eq_zero_of_gt := fun _ hp ↦ hzero _ hp.le

/-! ### 1. Individual Payoff Substitution Discrepancy -/

/-- Differentiating the literal expression `-r p - π(p)(1 - P)` with `p = populationCoverage ε P Q`
with respect to `P` along the diagonal `Q = P` yields `-ε r - ε π'(P)(1 - P) + π(P)`, which
scales `-r` by `ε` relative to `adaptiveVectorField π r ε P`. -/
theorem deriv_literal_generalPayoff_substitution {π : ℝ → ℝ} {r ε P : ℝ}
    (hπ : DifferentiableAt ℝ π P) :
    deriv (fun P' ↦ -r * populationCoverage ε P' P -
        π (populationCoverage ε P' P) * (1 - P')) P =
      -ε * r - ε * deriv π P * (1 - P) + π P := by
  have hd_mut := hasDerivAt_mutantPayoff_diag (r := r) (ε := ε) hπ
  have hd_id : HasDerivAt (fun P' ↦ r * P') (r * 1) P := (hasDerivAt_id P).const_mul r
  have hd_cov : HasDerivAt (fun P' ↦ r * populationCoverage ε P' P) (r * ε) P :=
    (hasDerivAt_populationCoverage_left ε P P).const_mul r
  have hfun : (fun P' ↦ -r * populationCoverage ε P' P -
      π (populationCoverage ε P' P) * (1 - P')) =
      fun P' ↦ mutantPayoff π r ε P' P + r * P' - r * populationCoverage ε P' P := by
    ext P'; rw [mutantPayoff_eq, populationCoverage_def]; ring
  rw [hfun, ((hd_mut.fun_add hd_id).fun_sub hd_cov).deriv, adaptiveVectorField_def]; ring

/-- Concrete witness on the smooth infection probability `example2Payoff` showing that substituting
`p = populationCoverage ε P Q` into `-r p - π(p)(1 - P)` disagrees with `mutantPayoff` at
`r = 1 / 2`, `ε = 1 / 2`, `P = 1`, `Q = 0`, and its focal-strategy derivative at `P = Q = 1 / 4`
disagrees with `adaptiveVectorField`. -/
theorem literal_generalPayoff_substitution_ne_mutantPayoff :
    IsVaccinationProbability example2Payoff (9 / 16) ∧
    -(1 / 2 : ℝ) * populationCoverage (1 / 2) 1 0 -
        example2Payoff (populationCoverage (1 / 2) 1 0) * (1 - 1) ≠
      mutantPayoff example2Payoff (1 / 2) (1 / 2) 1 0 ∧
    deriv (fun P ↦ -(1 / 2 : ℝ) * populationCoverage (1 / 2) P (1 / 4) -
        example2Payoff (populationCoverage (1 / 2) P (1 / 4)) * (1 - P)) (1 / 4) =
      -(1 / 2 : ℝ) * (1 / 2) -
        (1 / 2) * deriv example2Payoff (1 / 4) * (1 - 1 / 4) + example2Payoff (1 / 4) ∧
    deriv (fun P ↦ -(1 / 2 : ℝ) * populationCoverage (1 / 2) P (1 / 4) -
        example2Payoff (populationCoverage (1 / 2) P (1 / 4)) * (1 - P)) (1 / 4) ≠
      adaptiveVectorField example2Payoff (1 / 2) (1 / 2) (1 / 4) := by
  have hπ := isVaccinationProbability_example2Payoff
  have hd := deriv_literal_generalPayoff_substitution (r := 1 / 2) (ε := 1 / 2)
    (hπ.differentiable (1 / 4))
  refine ⟨hπ, ?_, hd, ?_⟩
  · rw [populationCoverage_def, mutantPayoff_eq]; norm_num
  · rw [hd, adaptiveVectorField_def]; linarith

/-! ### 2. Endpoint Incompatibility on the Closed Unit Interval -/

/-- No real-valued function `π` can satisfy strict bounds `0 < π(p) < 1` for all `p ∈ [0, 1]`
together with the boundary condition `π(0) = 1`. -/
theorem not_exists_pos_lt_one_on_Icc_and_apply_zero :
    ¬ ∃ π : ℝ → ℝ, (∀ p ∈ Icc 0 1, 0 < π p ∧ π p < 1) ∧ π 0 = 1 := by
  rintro ⟨π, hIcc, h0⟩; linarith [(hIcc 0 ⟨le_rfl, zero_le_one⟩).2]

/-- Whenever `pStar < 1`, no real-valued function `π` can satisfy strict bounds `0 < π(p) < 1`
for all `p ∈ [0, 1]` together with `π(p) = 0` for all `p > pStar`. -/
theorem not_exists_pos_lt_one_on_Icc_and_eq_zero_of_gt {pStar : ℝ} (hpStar : pStar < 1) :
    ¬ ∃ π : ℝ → ℝ, (∀ p ∈ Icc 0 1, 0 < π p ∧ π p < 1) ∧ (∀ p, pStar < p → π p = 0) := by
  rintro ⟨π, hIcc, hgt⟩; linarith [(hIcc 1 ⟨zero_le_one, le_rfl⟩).1, hgt 1 hpStar]

/-! ### 3. Derivative Preimage Bounds and Fixed-`ε` Boundary Limit in the Convex Regime -/

/-- Under `IsVaccinationProbability`, `deriv π ≤ 0` on `[0, 1]`, so for every `r ∈ (0, 1)` and
`0 < ε`, the positive quantity `(1 - r) / ε` has empty preimage under `deriv π` in `[0, 1]`. -/
theorem deriv_preimage_one_sub_r_div_eps_empty_on_Icc {π : ℝ → ℝ} {pStar r ε : ℝ}
    (hπ : IsVaccinationProbability π pStar) (hr : r ∈ Ioo 0 1) (hε : 0 < ε) :
    {P ∈ Icc 0 1 | deriv π P = (1 - r) / ε} = ∅ := by
  ext P; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
  rintro ⟨hP, hd⟩
  linarith [hπ.deriv_nonpos_of_mem_Icc hP, div_pos (sub_pos.mpr hr.2) hε]

/-- On the smooth convex vaccination probability `convexPayoff (1 / 2)`, `deriv` is nonpositive on
all of `ℝ`, so the global preimage of `(1 - r) / ε` under `deriv (convexPayoff (1 / 2))` is empty
whenever `r ∈ (0, 1)` and `0 < ε`. -/
theorem deriv_convexPayoff_preimage_one_sub_r_div_eps_empty {r ε : ℝ}
    (hr : r ∈ Ioo 0 1) (hε : 0 < ε) :
    deriv (convexPayoff (1 / 2)) ⁻¹' {(1 - r) / ε} = ∅ := by
  ext P; simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
  intro hd
  linarith [deriv_convexPayoff_nonpos (by norm_num : (0 : ℝ) < 1 / 2) P,
    div_pos (sub_pos.mpr hr.2) hε]

private theorem deriv_convexPayoff_half_zero : deriv (convexPayoff (1 / 2)) 0 = -4 := by
  have hπ := isVaccinationProbability_convexPayoff (pStar := 1 / 2) ⟨by norm_num, by norm_num⟩
  have h0 : Real.exp 2 * expNegInvGlue (1 / 2) = 1 := by
    have ha := hπ.apply_zero
    rwa [convexPayoff_def, show ((1 / 2 : ℝ) - 0) / (2 * (1 / 2)) = 1 / 2 by norm_num] at ha
  rw [(hasDerivAt_convexPayoff (by norm_num : (1 / 2 : ℝ) ≠ 0) 0).deriv,
    show ((1 / 2 : ℝ) - 0) / (2 * (1 / 2)) = 1 / 2 by norm_num]
  linarith [h0]

/-- On the smooth convex vaccination probability `convexPayoff (1 / 2)` at `r = 1 / 10 ∈ (0, 1)`
and `ε = 1 ∈ [0, 1]`, the sign-adjusted slope `-(1 - r) / ε = -9 / 10` is attained by
`deriv (convexPayoff (1 / 2))` on `(0, 1 / 2)`, yet every preimage `q ∈ [0, 1]` satisfies
`q < convexEquilibrium`, so `(deriv π)⁻¹(-(1 - r) / ε)` is strictly smaller than the equilibrium
rather than an upper bound. -/
theorem neg_one_sub_r_div_eps_preimage_lt_convexEquilibrium :
    let hpStar : (1 / 2 : ℝ) ∈ Ioc 0 1 := ⟨by norm_num, by norm_num⟩
    let hr : (1 / 10 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
    let hε : (1 : ℝ) ∈ Icc 0 1 := ⟨by norm_num, by norm_num⟩
    (∃ q ∈ Ioo 0 (1 / 2),
      deriv (convexPayoff (1 / 2)) q = -((1 - (1 / 10 : ℝ)) / 1)) ∧
    ∀ q ∈ Icc 0 1,
      deriv (convexPayoff (1 / 2)) q = -((1 - (1 / 10 : ℝ)) / 1) →
      q < convexEquilibrium (isVaccinationProbability_convexPayoff hpStar)
        (convexOn_convexPayoff hpStar) hr hε := by
  intro hpStar hr hε
  set hπ := isVaccinationProbability_convexPayoff hpStar
  set hconv := convexOn_convexPayoff hpStar
  have hd0 : deriv (convexPayoff (1 / 2)) 0 = -4 := deriv_convexPayoff_half_zero
  have hd_half : deriv (convexPayoff (1 / 2)) (1 / 2) = 0 := hπ.deriv_eq_zero_of_ge le_rfl
  constructor
  · have hmem : -((1 - (1 / 10 : ℝ)) / 1) ∈
        Ioo (deriv (convexPayoff (1 / 2)) 0) (deriv (convexPayoff (1 / 2)) (1 / 2)) := by
      rw [hd0, hd_half]; norm_num
    obtain ⟨q, hq_Ioo, hq_eq⟩ := intermediate_value_Ioo (by norm_num : (0 : ℝ) ≤ 1 / 2)
      hπ.contDiff_deriv.continuous.continuousOn hmem
    exact ⟨q, hq_Ioo, hq_eq⟩
  · intro q hq_Icc hq_eq
    have hq_pos : 0 < q := hq_Icc.1.eq_or_lt.resolve_left fun h0 ↦ by
      rw [← h0, hd0] at hq_eq; norm_num at hq_eq
    have hq_lt_half : q < 1 / 2 := by
      by_contra hge; push Not at hge
      rw [hπ.deriv_eq_zero_of_ge hge] at hq_eq; norm_num at hq_eq
    have hπq_pos : 0 < convexPayoff (1 / 2) q := hπ.pos_of_mem_Ico ⟨hq_Icc.1, hq_lt_half⟩
    have hfq_pos : 0 < adaptiveVectorField (convexPayoff (1 / 2)) (1 / 10) 1 q := by
      rw [adaptiveVectorField_def, hq_eq]; nlinarith [hq_lt_half, hπq_pos]
    set P₀ := convexEquilibrium hπ hconv hr hε
    have hP₀_Ioo := convexEquilibrium_mem_Ioo_pStar hπ hconv hr hε
    have hf₀ := adaptiveVectorField_convexEquilibrium hπ hconv hr hε
    have hanti := strictAntiOn_adaptiveVectorField_of_convexOn hπ hconv (1 / 10) hε.1
    by_contra hle; push Not at hle
    linarith [hf₀, hfq_pos,
      hanti.antitoneOn ⟨hP₀_Ioo.1.le, hP₀_Ioo.2.le⟩ ⟨hq_Icc.1, hq_lt_half.le⟩ hle]

/-- For any convex vaccination probability and fixed positive vaccination proportion
`ε ∈ (0, 1]`, `convexEquilibrium` does not converge to `0` as `r → 1⁻` (instead it converges to the
unique positive root in `(0, pStar)` of `equilibria π 1 ε`). -/
theorem not_tendsto_convexEquilibrium_r_one_zero_of_eps_pos {π : ℝ → ℝ} {pStar ε : ℝ}
    (hπ : IsVaccinationProbability π pStar) (hconv : ConvexOn ℝ (Icc 0 1) π)
    (hε : ε ∈ Ioc 0 1) :
    ¬ Tendsto (fun r ↦ if hr : r ∈ Ioo 0 1 then
        convexEquilibrium hπ hconv hr ⟨hε.1.le, hε.2⟩ else 0)
      (nhdsWithin 1 (Iio 1)) (nhds 0) := by
  intro hlim0
  obtain ⟨P₁, hP₁_Ioo, _, hlim₁⟩ := tendsto_convexEquilibrium_r_one_of_eps_pos hπ hconv hε
  have hneBot : (nhdsWithin (1 : ℝ) (Iio 1)).NeBot := nhdsLT_neBot (1 : ℝ)
  linarith [tendsto_nhds_unique hlim₁ hlim0, hP₁_Ioo.1]

/-- Concrete specialization on `convexPayoff (1 / 2)` at `ε = 1` confirming that
`convexEquilibrium` does not converge to `0` as `r → 1⁻`. -/
theorem not_tendsto_convexEquilibrium_convexPayoff_r_one_zero :
    let hpStar : (1 / 2 : ℝ) ∈ Ioc 0 1 := ⟨by norm_num, by norm_num⟩
    ¬ Tendsto (fun r ↦ if hr : r ∈ Ioo 0 1 then
        convexEquilibrium (isVaccinationProbability_convexPayoff hpStar)
          (convexOn_convexPayoff hpStar) hr ⟨zero_le_one, le_rfl⟩ else 0)
      (nhdsWithin 1 (Iio 1)) (nhds 0) :=
  not_tendsto_convexEquilibrium_r_one_zero_of_eps_pos
    (isVaccinationProbability_convexPayoff ⟨by norm_num, by norm_num⟩)
    (convexOn_convexPayoff ⟨by norm_num, by norm_num⟩) ⟨zero_lt_one, le_rfl⟩

/-! ### 4. Cubic-Inflection Smooth Vaccination Probability Counterexample -/

/-- Smooth monotone auxiliary weight `w(s) = glueTransition (16s - 6) * (1 + 64(s - 1/2)^3)`
vanishing on `(-∞, 3 / 8]` and equal to the cubic inflection polynomial `1 + 64(s - 1 / 2)^3` on
`[7 / 16, ∞)`. -/
noncomputable def cubicWeight (s : ℝ) : ℝ :=
  glueTransition (16 * s - 6) * (1 + 64 * (s - 1 / 2) ^ 3)

/-- Definitional expansion of `cubicWeight`. -/
theorem cubicWeight_def (s : ℝ) :
    cubicWeight s = glueTransition (16 * s - 6) * (1 + 64 * (s - 1 / 2) ^ 3) := by rfl

private theorem contDiff_cubicWeight : ContDiff ℝ (⊤ : ℕ∞) cubicWeight := by
  unfold cubicWeight
  exact (contDiff_glueTransition.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
    (contDiff_const.add (contDiff_const.mul ((contDiff_id.sub contDiff_const).pow 3)))

private theorem cubicPoly_pos_of_gt {s : ℝ} (hs : 1 / 4 < s) :
    0 < 1 + 64 * (s - 1 / 2) ^ 3 := by
  rw [show 1 + 64 * (s - 1 / 2) ^ 3 = 64 * (s - 1 / 4) * ((s - 5 / 8) ^ 2 + 3 / 64) by ring]
  have h1 : 0 < s - 1 / 4 := by linarith
  positivity

private theorem strictMono_cubicPoly : StrictMono (fun s : ℝ ↦ 1 + 64 * (s - 1 / 2) ^ 3) := by
  intro a b hab
  have hdiff : (1 + 64 * (b - 1 / 2) ^ 3) - (1 + 64 * (a - 1 / 2) ^ 3) =
      64 * (b - a) * (((b - 1 / 2) + (a - 1 / 2) / 2) ^ 2 + 3 / 4 * (a - 1 / 2) ^ 2) := by ring
  have hsq : 0 < ((b - 1 / 2) + (a - 1 / 2) / 2) ^ 2 + 3 / 4 * (a - 1 / 2) ^ 2 := by
    by_contra hle; push Not at hle
    have h1 : ((b - 1 / 2) + (a - 1 / 2) / 2) ^ 2 = 0 :=
      le_antisymm (by nlinarith [sq_nonneg (a - 1 / 2)]) (sq_nonneg _)
    have h2 : (a - 1 / 2) ^ 2 = 0 :=
      le_antisymm (by nlinarith [sq_nonneg ((b - 1 / 2) + (a - 1 / 2) / 2)]) (sq_nonneg _)
    linarith [sq_eq_zero_iff.mp h1, sq_eq_zero_iff.mp h2]
  linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 64) (sub_pos.mpr hab)) hsq]

private theorem cubicWeight_eq_zero_of_le {s : ℝ} (hs : s ≤ 3 / 8) : cubicWeight s = 0 := by
  rw [cubicWeight_def, glueTransition_eq_zero_of_nonpos (by linarith), zero_mul]

private theorem cubicWeight_eq_poly_of_ge {s : ℝ} (hs : 7 / 16 ≤ s) :
    cubicWeight s = 1 + 64 * (s - 1 / 2) ^ 3 := by
  rw [cubicWeight_def, glueTransition_eq_one_of_one_le (by linarith), one_mul]

private theorem cubicWeight_pos_of_gt {s : ℝ} (hs : 3 / 8 < s) : 0 < cubicWeight s := by
  rw [cubicWeight_def]
  have hpoly : 0 < 1 + 64 * (s - 1 / 2) ^ 3 := cubicPoly_pos_of_gt (by linarith)
  rcases lt_or_ge s (7 / 16) with hlt | hge
  · exact mul_pos (glueTransition_mem_Ioo ⟨by linarith, by linarith⟩).1 hpoly
  · rwa [glueTransition_eq_one_of_one_le (by linarith), one_mul]

private theorem cubicWeight_nonneg (s : ℝ) : 0 ≤ cubicWeight s := by
  rcases le_or_gt s (3 / 8) with hle | hgt
  · rw [cubicWeight_eq_zero_of_le hle]
  · exact (cubicWeight_pos_of_gt hgt).le

private theorem strictMonoOn_cubicWeight_Ici : StrictMonoOn cubicWeight (Ici (3 / 8)) := by
  intro x hx y hy hxy
  rcases (mem_Ici.mp hx).eq_or_lt with rfl | hx_gt
  · rw [cubicWeight_eq_zero_of_le le_rfl]; exact cubicWeight_pos_of_gt hxy
  · rw [cubicWeight_def, cubicWeight_def]
    have ha1_pos : 0 < glueTransition (16 * x - 6) := by
      rcases lt_or_ge x (7 / 16) with hlt | hge
      · exact (glueTransition_mem_Ioo ⟨by linarith, by linarith⟩).1
      · rw [glueTransition_eq_one_of_one_le (by linarith)]; exact zero_lt_one
    have ha_le := monotone_glueTransition (a := 16 * x - 6) (b := 16 * y - 6) (by linarith)
    have hb2_pos := cubicPoly_pos_of_gt (s := y) (by linarith [mem_Ici.mp hy])
    exact (mul_lt_mul_of_pos_left (strictMono_cubicPoly hxy) ha1_pos).trans_le
      (mul_le_mul_of_nonneg_right ha_le hb2_pos.le)

private theorem monotone_cubicWeight : Monotone cubicWeight := fun x y hxy ↦ by
  rcases le_or_gt x (3 / 8) with hx | hx
  · rw [cubicWeight_eq_zero_of_le hx]; exact cubicWeight_nonneg y
  · exact strictMonoOn_cubicWeight_Ici.monotoneOn hx.le (hx.le.trans hxy) hxy

private noncomputable def cubicIntegral (u : ℝ) : ℝ := ∫ s in (3 / 8 : ℝ)..u, s * cubicWeight s

private theorem hasDerivAt_cubicIntegral (u : ℝ) :
    HasDerivAt cubicIntegral (u * cubicWeight u) u :=
  ((continuous_id.mul contDiff_cubicWeight.continuous).integral_hasStrictDerivAt
    (3 / 8) u).hasDerivAt

private theorem contDiff_cubicIntegral : ContDiff ℝ (⊤ : ℕ∞) cubicIntegral :=
  contDiff_infty_iff_deriv.mpr ⟨fun u ↦ (hasDerivAt_cubicIntegral u).differentiableAt, by
    rw [funext fun u ↦ (hasDerivAt_cubicIntegral u).deriv]
    exact contDiff_id.mul contDiff_cubicWeight⟩

private theorem cubicIntegral_eq_zero_of_le {u : ℝ} (hu : u ≤ 3 / 8) : cubicIntegral u = 0 := by
  unfold cubicIntegral
  refine intervalIntegral.integral_zero_ae (Filter.Eventually.of_forall fun s hs ↦ ?_)
  rw [uIoc_of_ge hu] at hs; rw [cubicWeight_eq_zero_of_le hs.2, mul_zero]

/-- Positive normalization constant `C = ∫_{3/8}^1 s * cubicWeight s ds` ensuring
`cubicInflectionPayoff 0 = 1`. -/
noncomputable def cubicNormConst : ℝ := ∫ s in (3 / 8 : ℝ)..1, s * cubicWeight s

/-- Definitional expansion of `cubicNormConst`. -/
theorem cubicNormConst_def :
    cubicNormConst = ∫ s in (3 / 8 : ℝ)..1, s * cubicWeight s := by rfl

private theorem three_fourths_le_cubicNormConst : 3 / 4 ≤ cubicNormConst := by
  have hcont : Continuous (fun s : ℝ ↦ s * cubicWeight s) :=
    continuous_id.mul contDiff_cubicWeight.continuous
  have hpoly_cont : Continuous (fun s : ℝ ↦ (1 / 2 : ℝ) * (1 + 64 * (s - 1 / 2) ^ 3)) := by
    fun_prop
  have hsplit : cubicNormConst =
      (∫ s in (3 / 8 : ℝ)..(1 / 2), s * cubicWeight s) +
        ∫ s in (1 / 2 : ℝ)..1, s * cubicWeight s := by
    rw [cubicNormConst_def, ← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (3 / 8) (1 / 2)) (hcont.intervalIntegrable (1 / 2) 1)]
  have h1 : 0 ≤ ∫ s in (3 / 8 : ℝ)..(1 / 2), s * cubicWeight s :=
    intervalIntegral.integral_nonneg (by norm_num) fun s hs ↦
      mul_nonneg (by linarith [hs.1]) (cubicWeight_nonneg s)
  let F : ℝ → ℝ := fun s ↦ (1 / 2) * (s - 1 / 2 + 16 * (s - 1 / 2) ^ 4)
  have hF_deriv : ∀ s ∈ uIcc (1 / 2 : ℝ) 1,
      HasDerivAt F ((1 / 2) * (1 + 64 * (s - 1 / 2) ^ 3)) s := fun s _ ↦ by
    have hsub : HasDerivAt (fun x : ℝ ↦ x - 1 / 2) 1 s := by
      simpa using (hasDerivAt_id s).sub_const (1 / 2)
    convert (hsub.fun_add ((hsub.pow 4).const_mul 16)).const_mul (1 / 2) using 1; ring
  have hF_int : ∫ s in (1 / 2 : ℝ)..1, (1 / 2 : ℝ) * (1 + 64 * (s - 1 / 2) ^ 3) = 3 / 4 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
      (hpoly_cont.intervalIntegrable (1 / 2) 1)]; norm_num [F]
  have h2 : 3 / 4 ≤ ∫ s in (1 / 2 : ℝ)..1, s * cubicWeight s := by
    rw [← hF_int]
    refine intervalIntegral.integral_mono_on (by norm_num)
      (hpoly_cont.intervalIntegrable (1 / 2) 1) (hcont.intervalIntegrable (1 / 2) 1) fun s hs ↦ ?_
    rw [cubicWeight_eq_poly_of_ge (by linarith [hs.1])]
    nlinarith [hs.1, cubicPoly_pos_of_gt (s := s) (by linarith [hs.1])]
  linarith

/-- The normalization constant `cubicNormConst` satisfies `0 < cubicNormConst`. -/
theorem cubicNormConst_pos : 0 < cubicNormConst := by linarith [three_fourths_le_cubicNormConst]

/-- Smooth infection probability with herd-immunity threshold `pStar = 5 / 8` whose `ε = 1 / 2`
bifurcation profile has a horizontal cubic inflection at `P = 1 / 2`. -/
noncomputable def cubicInflectionPayoff (p : ℝ) : ℝ :=
  if p < 3 / 4 then
    (∫ s in (3 / 8 : ℝ)..(1 - p), s * cubicWeight s) / (cubicNormConst * (1 - p) ^ 2)
  else 0

/-- Definitional expansion of `cubicInflectionPayoff`. -/
theorem cubicInflectionPayoff_def (p : ℝ) :
    cubicInflectionPayoff p =
      if p < 3 / 4 then
        (∫ s in (3 / 8 : ℝ)..(1 - p), s * cubicWeight s) / (cubicNormConst * (1 - p) ^ 2)
      else 0 := by rfl

private theorem cubicInflectionPayoff_eq_zero_of_ge {p : ℝ} (hp : 5 / 8 ≤ p) :
    cubicInflectionPayoff p = 0 := by
  rw [cubicInflectionPayoff_def]; split_ifs with hlt
  · change cubicIntegral (1 - p) / (cubicNormConst * (1 - p) ^ 2) = 0
    rw [cubicIntegral_eq_zero_of_le (by linarith), zero_div]
  · rfl

/-- `cubicInflectionPayoff` is infinitely differentiable (`C^∞`) on `ℝ`. -/
theorem contDiff_cubicInflectionPayoff : ContDiff ℝ (⊤ : ℕ∞) cubicInflectionPayoff := by
  refine contDiff_iff_contDiffAt.mpr fun x ↦ ?_
  by_cases hx : x < 3 / 4
  · have hev : cubicInflectionPayoff =ᶠ[nhds x]
        fun p ↦ cubicIntegral (1 - p) / (cubicNormConst * (1 - p) ^ 2) := by
      filter_upwards [isOpen_Iio.mem_nhds hx] with p hp
      simp only [cubicInflectionPayoff_def, mem_Iio.mp hp, ↓reduceIte]; rfl
    have hnum : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ ↦ cubicIntegral (1 - p)) x :=
      (contDiff_cubicIntegral.comp (contDiff_const.sub contDiff_id)).contDiffAt
    have hden : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ ↦ cubicNormConst * (1 - p) ^ 2) x :=
      (contDiff_const.mul ((contDiff_const.sub contDiff_id).pow 2)).contDiffAt
    exact (hnum.div hden
      (mul_ne_zero cubicNormConst_pos.ne' (pow_ne_zero 2 (by linarith)))).congr_of_eventuallyEq hev
  · have hev : cubicInflectionPayoff =ᶠ[nhds x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [isOpen_Ioi.mem_nhds (by linarith : (5 / 8 : ℝ) < x)] with p hp
      exact cubicInflectionPayoff_eq_zero_of_ge (mem_Ioi.mp hp).le
    exact contDiffAt_const.congr_of_eventuallyEq hev

private theorem hasDerivAt_cubicInflectionPayoff_of_lt {p : ℝ} (hp : p < 3 / 4) :
    HasDerivAt cubicInflectionPayoff
      (-((1 - p) ^ 2 * cubicWeight (1 - p) - 2 * cubicIntegral (1 - p)) /
        (cubicNormConst * (1 - p) ^ 3)) p := by
  have hu_pos : 0 < 1 - p := by linarith
  have hC_ne : cubicNormConst ≠ 0 := cubicNormConst_pos.ne'
  have hlin : HasDerivAt (fun q : ℝ ↦ 1 - q) (-1) p := by
    simpa using (hasDerivAt_const p (1 : ℝ)).fun_sub (hasDerivAt_id p)
  have hdG : HasDerivAt (fun q ↦ cubicIntegral (1 - q)) (-((1 - p) * cubicWeight (1 - p))) p := by
    convert (hasDerivAt_cubicIntegral (1 - p)).comp p hlin using 1
    · ext q; rfl
    · ring
  have hdD : HasDerivAt (fun q ↦ cubicNormConst * (1 - q) ^ 2)
      (-2 * cubicNormConst * (1 - p)) p := by
    convert ((hlin.pow 2).const_mul cubicNormConst) using 1; ring
  have hdiv := hdG.fun_div hdD (mul_ne_zero hC_ne (pow_ne_zero 2 hu_pos.ne'))
  have hev : (fun q ↦ cubicIntegral (1 - q) / (cubicNormConst * (1 - q) ^ 2)) =ᶠ[nhds p]
      cubicInflectionPayoff := by
    filter_upwards [isOpen_Iio.mem_nhds hp] with q hq
    simp only [cubicInflectionPayoff_def, mem_Iio.mp hq, ↓reduceIte]; rfl
  refine (hdiv.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  have hu_ne : 1 - p ≠ 0 := hu_pos.ne'
  generalize 1 - p = u at hu_ne ⊢
  field_simp [hC_ne, hu_ne]; ring

/-- On `[0, 5 / 8)`, `deriv cubicInflectionPayoff` is strictly negative everywhere. -/
theorem deriv_cubicInflectionPayoff_lt_zero (P : ℝ) (hP : P ∈ Ico 0 (5 / 8)) :
    deriv cubicInflectionPayoff P < 0 := by
  rw [(hasDerivAt_cubicInflectionPayoff_of_lt (by linarith [hP.2])).deriv]
  set u : ℝ := 1 - P
  have hu_gt : 3 / 8 < u := by linarith [hP.2]
  have hcont : Continuous (fun s : ℝ ↦ s * cubicWeight s) :=
    continuous_id.mul contDiff_cubicWeight.continuous
  have hint_le : cubicIntegral u ≤ ∫ s in (3 / 8 : ℝ)..u, s * cubicWeight u :=
    intervalIntegral.integral_mono_on hu_gt.le (hcont.intervalIntegrable (3 / 8) u)
      ((continuous_id.mul continuous_const).intervalIntegrable (3 / 8) u) fun s hs ↦
        mul_le_mul_of_nonneg_left (monotone_cubicWeight hs.2) (by linarith [hs.1])
  have hint_eval : ∫ s in (3 / 8 : ℝ)..u, s * cubicWeight u =
      cubicWeight u * (u ^ 2 - 9 / 64) / 2 := by
    let F : ℝ → ℝ := fun s ↦ cubicWeight u * s ^ 2 / 2
    have hFd : ∀ s ∈ uIcc (3 / 8 : ℝ) u, HasDerivAt F (s * cubicWeight u) s := fun s _ ↦ by
      convert ((hasDerivAt_pow 2 s).const_mul (cubicWeight u)).div_const 2 using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hFd
      ((continuous_id.mul continuous_const).intervalIntegrable (3 / 8) u)]; dsimp [F]; ring
  have hnum_pos : 0 < u ^ 2 * cubicWeight u - 2 * cubicIntegral u := by
    nlinarith [hint_le, hint_eval, cubicWeight_pos_of_gt hu_gt]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum_pos)
    (mul_pos cubicNormConst_pos (pow_pos (by linarith) 3))

/-- `cubicInflectionPayoff` is strictly decreasing on `[0, 5 / 8]`. -/
theorem strictAntiOn_cubicInflectionPayoff :
    StrictAntiOn cubicInflectionPayoff (Icc 0 (5 / 8)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 (5 / 8))
    contDiff_cubicInflectionPayoff.continuous.continuousOn fun x hx ↦ ?_
  rw [interior_Icc] at hx; exact deriv_cubicInflectionPayoff_lt_zero x ⟨hx.1.le, hx.2⟩

/-- `cubicInflectionPayoff` satisfies all standing epidemiological assumptions of
`IsVaccinationProbability` with herd-immunity threshold `pStar = 5 / 8`. -/
theorem isVaccinationProbability_cubicInflectionPayoff :
    IsVaccinationProbability cubicInflectionPayoff (5 / 8) := by
  refine isVaccinationProbability_of_strictAntiOn (by norm_num) (by norm_num)
    contDiff_cubicInflectionPayoff strictAntiOn_cubicInflectionPayoff ?_
    (fun _ hp ↦ cubicInflectionPayoff_eq_zero_of_ge hp)
  have h0lt : (0 : ℝ) < 3 / 4 := by norm_num
  simp only [cubicInflectionPayoff_def, h0lt, ↓reduceIte, sub_zero, one_pow, mul_one,
    ← cubicNormConst_def]
  exact div_self cubicNormConst_pos.ne'

/-- Exact identity `rBifurcationFunc cubicInflectionPayoff (1 / 2) P =
cubicWeight (1 - P) / (2 * cubicNormConst)` valid for every `P : ℝ`. -/
theorem rBifurcationFunc_cubicInflectionPayoff_half (P : ℝ) :
    rBifurcationFunc cubicInflectionPayoff (1 / 2) P =
      cubicWeight (1 - P) / (2 * cubicNormConst) := by
  by_cases hP : P < 3 / 4
  · rw [rBifurcationFunc_def, cubicInflectionPayoff_def]; simp only [hP, ↓reduceIte]
    rw [(hasDerivAt_cubicInflectionPayoff_of_lt hP).deriv]
    change cubicIntegral (1 - P) / (cubicNormConst * (1 - P) ^ 2) -
      (1 / 2) * (-((1 - P) ^ 2 * cubicWeight (1 - P) - 2 * cubicIntegral (1 - P)) /
        (cubicNormConst * (1 - P) ^ 3)) * (1 - P) =
      cubicWeight (1 - P) / (2 * cubicNormConst)
    have hu : 1 - P ≠ 0 := by linarith
    have hC : cubicNormConst ≠ 0 := cubicNormConst_pos.ne'
    field_simp [hu, hC]; ring
  · have hge : 5 / 8 ≤ P := by linarith
    rw [rBifurcationFunc_def, isVaccinationProbability_cubicInflectionPayoff.eq_zero_of_ge hge,
      isVaccinationProbability_cubicInflectionPayoff.deriv_eq_zero_of_ge hge,
      cubicWeight_eq_zero_of_le (by linarith)]; ring

private theorem strictAntiOn_rBifurcationFunc_cubicInflectionPayoff_half :
    StrictAntiOn (rBifurcationFunc cubicInflectionPayoff (1 / 2)) (Icc 0 (5 / 8)) := by
  intro x hx y hy hxy
  rw [rBifurcationFunc_cubicInflectionPayoff_half, rBifurcationFunc_cubicInflectionPayoff_half]
  refine div_lt_div_of_pos_right ?_ (mul_pos two_pos cubicNormConst_pos)
  exact strictMonoOn_cubicWeight_Ici (mem_Ici.mpr (by linarith [hy.2]))
    (mem_Ici.mpr (by linarith [hx.2])) (by linarith)

/-- Critical relative risk `r₀ = 1 / (2 * cubicNormConst) ∈ (0, 1)` at which `P = 1 / 2` is a
cubic-inflection degenerate equilibrium of `cubicInflectionPayoff` for `ε = 1 / 2`. -/
noncomputable def cubicInflectionCritR : ℝ := 1 / (2 * cubicNormConst)

/-- Definitional expansion of `cubicInflectionCritR`. -/
theorem cubicInflectionCritR_def : cubicInflectionCritR = 1 / (2 * cubicNormConst) := by rfl

/-- The critical relative risk `cubicInflectionCritR` lies strictly in `(0, 1)`, and in fact inside
the open interval `(cubicWeight (7 / 16) / (2 * C), cubicWeight (9 / 16) / (2 * C)) ⊆ (0, 1)`. -/
theorem cubicInflectionCritR_mem_Ioo :
    cubicInflectionCritR ∈
      Ioo (cubicWeight (7 / 16) / (2 * cubicNormConst))
        (cubicWeight (9 / 16) / (2 * cubicNormConst)) ∧
    Ioo (cubicWeight (7 / 16) / (2 * cubicNormConst))
        (cubicWeight (9 / 16) / (2 * cubicNormConst)) ⊆ Ioo 0 1 := by
  have hw7 : cubicWeight (7 / 16) = 63 / 64 := by
    rw [cubicWeight_eq_poly_of_ge le_rfl]; norm_num
  have hw9 : cubicWeight (9 / 16) = 65 / 64 := by
    rw [cubicWeight_eq_poly_of_ge (by norm_num)]; norm_num
  have h2C : 3 / 2 ≤ 2 * cubicNormConst := by linarith [three_fourths_le_cubicNormConst]
  have h2C_pos : 0 < 2 * cubicNormConst := by linarith
  rw [cubicInflectionCritR_def, hw7, hw9]
  refine ⟨⟨div_lt_div_of_pos_right (by norm_num) h2C_pos,
      div_lt_div_of_pos_right (by norm_num) h2C_pos⟩, fun r hr ↦ ?_⟩
  exact ⟨lt_trans (div_pos (by norm_num) h2C_pos) hr.1,
    hr.2.trans ((div_lt_one h2C_pos).mpr (by linarith))⟩

/-- At `(cubicInflectionCritR, 1 / 2)`, `equilibria cubicInflectionPayoff` equals `{1 / 2}`, which
is a degenerate cubic-inflection equilibrium (`f'(1 / 2) = 0` and `f''(1 / 2) = 0`). -/
theorem equilibria_cubicInflectionPayoff_crit :
    equilibria cubicInflectionPayoff cubicInflectionCritR (1 / 2) = {1 / 2} ∧
    IsDegenerateEquilibrium cubicInflectionPayoff cubicInflectionCritR (1 / 2) (1 / 2) ∧
    iteratedDeriv 2 (adaptiveVectorField cubicInflectionPayoff cubicInflectionCritR (1 / 2))
      (1 / 2) = 0 := by
  have hr₀_pos : 0 < cubicInflectionCritR :=
    (cubicInflectionCritR_mem_Ioo.2 cubicInflectionCritR_mem_Ioo.1).1
  have hg_half : rBifurcationFunc cubicInflectionPayoff (1 / 2) (1 / 2) = cubicInflectionCritR := by
    rw [rBifurcationFunc_cubicInflectionPayoff_half, show (1 : ℝ) - 1 / 2 = 1 / 2 by ring,
      cubicWeight_eq_poly_of_ge (by norm_num), cubicInflectionCritR_def]; norm_num
  have heq_set : equilibria cubicInflectionPayoff cubicInflectionCritR (1 / 2) = {1 / 2} := by
    ext P; rw [mem_equilibria_iff_rBifurcationFunc, mem_singleton_iff]
    refine ⟨fun ⟨hP_Icc, hgP⟩ ↦ ?_,
      fun hP ↦ by subst hP; exact ⟨⟨by norm_num, by norm_num⟩, hg_half⟩⟩
    have hP_lt : P < 5 / 8 := by
      by_contra hge; push Not at hge
      rw [rBifurcationFunc_cubicInflectionPayoff_half,
        cubicWeight_eq_zero_of_le (by linarith), zero_div] at hgP; linarith
    exact strictAntiOn_rBifurcationFunc_cubicInflectionPayoff_half.injOn
      ⟨hP_Icc.1, hP_lt.le⟩ ⟨by norm_num, by norm_num⟩ (hgP.trans hg_half.symm)
  have hev_g : rBifurcationFunc cubicInflectionPayoff (1 / 2) =ᶠ[nhds (1 / 2)]
      fun P ↦ (1 + 64 * (1 / 2 - P) ^ 3) / (2 * cubicNormConst) := by
    filter_upwards [isOpen_Iio.mem_nhds (by norm_num : (1 / 2 : ℝ) < 9 / 16)] with P hP
    rw [rBifurcationFunc_cubicInflectionPayoff_half,
      cubicWeight_eq_poly_of_ge (by linarith [mem_Iio.mp hP])]; ring_nf
  have hhd1 : ∀ P : ℝ, HasDerivAt (fun Q : ℝ ↦ (1 + 64 * (1 / 2 - Q) ^ 3) / (2 * cubicNormConst))
      (-96 * (1 / 2 - P) ^ 2 / cubicNormConst) P := fun P ↦ by
    have hsub : HasDerivAt (fun Q : ℝ ↦ 1 / 2 - Q) (-1) P := by
      simpa using (hasDerivAt_const P (1 / 2 : ℝ)).fun_sub (hasDerivAt_id P)
    convert (((hasDerivAt_const P (1 : ℝ)).fun_add
      ((hsub.pow 3).const_mul 64)).div_const (2 * cubicNormConst)) using 1
    field_simp [cubicNormConst_pos.ne']; ring
  have hd1_zero : deriv (adaptiveVectorField cubicInflectionPayoff cubicInflectionCritR (1 / 2))
      (1 / 2) = 0 := by
    rw [← deriv_rBifurcationFunc _ cubicInflectionCritR, hev_g.deriv_eq, (hhd1 (1 / 2)).deriv]
    norm_num
  have hev_d1 : deriv (rBifurcationFunc cubicInflectionPayoff (1 / 2)) =ᶠ[nhds (1 / 2)]
      fun P ↦ -96 * (1 / 2 - P) ^ 2 / cubicNormConst := by
    filter_upwards [isOpen_Iio.mem_nhds (by norm_num : (1 / 2 : ℝ) < 9 / 16)] with P hP
    have hevP : rBifurcationFunc cubicInflectionPayoff (1 / 2) =ᶠ[nhds P]
        fun Q ↦ (1 + 64 * (1 / 2 - Q) ^ 3) / (2 * cubicNormConst) := by
      filter_upwards [isOpen_Iio.mem_nhds hP] with Q hQ
      rw [rBifurcationFunc_cubicInflectionPayoff_half,
        cubicWeight_eq_poly_of_ge (by linarith [mem_Iio.mp hQ])]; ring_nf
    rw [hevP.deriv_eq, (hhd1 P).deriv]
  have hd2_zero : iteratedDeriv 2
      (adaptiveVectorField cubicInflectionPayoff cubicInflectionCritR (1 / 2)) (1 / 2) = 0 := by
    rw [← iteratedDeriv_two_rBifurcationFunc _ cubicInflectionCritR,
      iteratedDeriv_succ, iteratedDeriv_one, hev_d1.deriv_eq]
    have hsub : HasDerivAt (fun Q : ℝ ↦ 1 / 2 - Q) (-1) (1 / 2) := by
      simpa using (hasDerivAt_const (1 / 2 : ℝ) (1 / 2 : ℝ)).fun_sub (hasDerivAt_id (1 / 2))
    have hhd2 : HasDerivAt (fun P : ℝ ↦ -96 * (1 / 2 - P) ^ 2 / cubicNormConst) 0 (1 / 2) := by
      convert (((hsub.pow 2).const_mul (-96)).div_const cubicNormConst) using 1; norm_num
    exact hhd2.deriv
  exact ⟨heq_set, (isDegenerateEquilibrium_iff _ _ _ _).mpr ⟨heq_set ▸ mem_singleton _, hd1_zero⟩,
    hd2_zero⟩

/-- At `(cubicInflectionCritR, 1 / 2) ∈ (0, 1) × [0, 1]`, the set of nondegenerate equilibria of
`cubicInflectionPayoff` is empty, so its cardinality `0` is not odd (showing that odd parity of
nondegenerate equilibria requires nondegeneracy of all equilibria). -/
theorem nonDegenerateEquilibria_cubicInflectionPayoff_empty :
    {P | IsNonDegenerateEquilibrium cubicInflectionPayoff cubicInflectionCritR (1 / 2) P} = ∅ ∧
    ¬ Odd {P |
      IsNonDegenerateEquilibrium cubicInflectionPayoff cubicInflectionCritR (1 / 2) P}.ncard := by
  obtain ⟨heq_set, hdeg, _⟩ := equilibria_cubicInflectionPayoff_crit
  have hemp : {P |
      IsNonDegenerateEquilibrium cubicInflectionPayoff cubicInflectionCritR (1 / 2) P} = ∅ := by
    ext P; simp only [mem_ofPred_eq, isNonDegenerateEquilibrium_iff, heq_set, mem_singleton_iff,
      mem_empty_iff_false, iff_false]
    rintro ⟨rfl, hne⟩; exact hne ((isDegenerateEquilibrium_iff _ _ _ _).mp hdeg).2
  exact ⟨hemp, by rw [hemp, Set.ncard_empty]; exact Nat.not_odd_zero⟩

/-- Across `(cubicWeight (7 / 16) / (2 * C), cubicWeight (9 / 16) / (2 * C))` at fixed `ε = 1 / 2`,
`cubicInflectionPayoff` has a unique equilibrium for every `r`, so the degenerate equilibrium at
`r₀` neither disappears nor splits into two equilibria on either side of `r₀`. -/
theorem existsUnique_equilibrium_cubicInflectionPayoff_nhds_r {r : ℝ}
    (hr : r ∈ Ioo (cubicWeight (7 / 16) / (2 * cubicNormConst))
      (cubicWeight (9 / 16) / (2 * cubicNormConst))) :
    ∃! P, P ∈ equilibria cubicInflectionPayoff r (1 / 2) := by
  have hr_Ioo : r ∈ Ioo 0 1 := cubicInflectionCritR_mem_Ioo.2 hr
  have hg_cont :=
    (contDiff_rBifurcationFunc isVaccinationProbability_cubicInflectionPayoff (1 / 2)).continuous
  have hr_range : r ∈ Ioo (rBifurcationFunc cubicInflectionPayoff (1 / 2) (9 / 16))
      (rBifurcationFunc cubicInflectionPayoff (1 / 2) (7 / 16)) := by
    rw [rBifurcationFunc_cubicInflectionPayoff_half, rBifurcationFunc_cubicInflectionPayoff_half,
      show (1 : ℝ) - 9 / 16 = 7 / 16 by ring, show (1 : ℝ) - 7 / 16 = 9 / 16 by ring]; exact hr
  obtain ⟨P, hP_Ioo, hgP⟩ := intermediate_value_Ioo' (by norm_num : (7 / 16 : ℝ) ≤ 9 / 16)
    hg_cont.continuousOn hr_range
  refine ⟨P, (mem_equilibria_iff_rBifurcationFunc _ _ _ _).mpr
    ⟨⟨by linarith [hP_Ioo.1], by linarith [hP_Ioo.2]⟩, hgP⟩, fun Q hQ ↦ ?_⟩
  obtain ⟨hQ_Icc, hgQ⟩ := (mem_equilibria_iff_rBifurcationFunc _ _ _ _).mp hQ
  have hQ_lt : Q < 5 / 8 := by
    by_contra hge; push Not at hge
    rw [rBifurcationFunc_cubicInflectionPayoff_half,
      cubicWeight_eq_zero_of_le (by linarith), zero_div] at hgQ; linarith [hr_Ioo.1]
  exact strictAntiOn_rBifurcationFunc_cubicInflectionPayoff_half.injOn
    ⟨hQ_Icc.1, hQ_lt.le⟩ ⟨by linarith [hP_Ioo.1], by linarith [hP_Ioo.2]⟩ (hgQ.trans hgP.symm)

/-- For every `ε ∈ [0, 1 / 2)` at fixed `r = cubicInflectionCritR`, `cubicInflectionPayoff` admits
a unique equilibrium in `[0, 1]`. -/
theorem existsUnique_equilibrium_cubicInflectionPayoff_eps_lt_half {ε : ℝ}
    (hε : ε ∈ Ico 0 (1 / 2)) :
    ∃! P, P ∈ equilibria cubicInflectionPayoff cubicInflectionCritR ε := by
  have hr₀_Ioo := cubicInflectionCritR_mem_Ioo.2 cubicInflectionCritR_mem_Ioo.1
  have hdecomp : ∀ P, rBifurcationFunc cubicInflectionPayoff ε P =
      (1 - 2 * ε) * cubicInflectionPayoff P +
        2 * ε * rBifurcationFunc cubicInflectionPayoff (1 / 2) P := fun P ↦ by
    rw [rBifurcationFunc_def, rBifurcationFunc_def]; ring
  have hanti : StrictAntiOn (rBifurcationFunc cubicInflectionPayoff ε) (Icc 0 (5 / 8)) := by
    intro x hx y hy hxy; rw [hdecomp, hdecomp]
    nlinarith [mul_lt_mul_of_pos_left (strictAntiOn_cubicInflectionPayoff hx hy hxy)
        (by linarith [hε.2] : 0 < 1 - 2 * ε),
      mul_le_mul_of_nonneg_left
        (strictAntiOn_rBifurcationFunc_cubicInflectionPayoff_half.antitoneOn hx hy hxy.le)
        (by linarith [hε.1] : 0 ≤ 2 * ε)]
  obtain ⟨P₀, hP₀_Ioo, hP₀_eq⟩ := exists_equilibrium_mem_Ioo_pStar
    isVaccinationProbability_cubicInflectionPayoff hr₀_Ioo hε.1
  refine ⟨P₀, hP₀_eq, fun Q hQ ↦ ?_⟩
  have hQ_Ioo := mem_Ioo_pStar_of_mem_equilibria
    isVaccinationProbability_cubicInflectionPayoff hr₀_Ioo hε.1 hQ
  exact hanti.injOn ⟨hQ_Ioo.1.le, hQ_Ioo.2.le⟩ ⟨hP₀_Ioo.1.le, hP₀_Ioo.2.le⟩
    (((mem_equilibria_iff_rBifurcationFunc _ _ _ _).mp hQ).2.trans
      ((mem_equilibria_iff_rBifurcationFunc _ _ _ _).mp hP₀_eq).2.symm)

/-- Around `ε₀ = 1 / 2` at fixed `r = cubicInflectionCritR`, for every `δ > 0` there exists
`η > 0` such that `[1 / 2 - δ, 1 / 2 + δ]` contains at least one equilibrium for all
`ε ∈ (1 / 2 - η, 1 / 2 + η)` on both sides of `1 / 2`, ruling out saddle-node disappearance. -/
theorem local_equilibria_cubicInflectionPayoff_nonempty_nhds_eps {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, Ioo (1 / 2 - η) (1 / 2 + η) ⊆ Ioo 0 1 ∧
      ∀ ε ∈ Ioo (1 / 2 - η) (1 / 2 + η),
        {P ∈ Icc (1 / 2 - δ) (1 / 2 + δ) |
          P ∈ equilibria cubicInflectionPayoff cubicInflectionCritR ε}.Nonempty := by
  set d : ℝ := min δ (1 / 8)
  have hd_pos : 0 < d := lt_min hδ (by norm_num)
  have hd_le_δ : d ≤ δ := min_le_left _ _
  have hd_le_8 : d ≤ 1 / 8 := min_le_right _ _
  have hg_half : rBifurcationFunc cubicInflectionPayoff (1 / 2) (1 / 2) = cubicInflectionCritR := by
    rw [rBifurcationFunc_cubicInflectionPayoff_half, show (1 : ℝ) - 1 / 2 = 1 / 2 by ring,
      cubicWeight_eq_poly_of_ge (by norm_num), cubicInflectionCritR_def]; norm_num
  have hfL_pos : 0 < adaptiveVectorField cubicInflectionPayoff cubicInflectionCritR (1 / 2)
      (1 / 2 - d) := by
    rw [adaptiveVectorField_eq_rBifurcationFunc_sub, ← hg_half]
    linarith [strictAntiOn_rBifurcationFunc_cubicInflectionPayoff_half
      ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ (by linarith : 1 / 2 - d < 1 / 2)]
  have hfR_neg : adaptiveVectorField cubicInflectionPayoff cubicInflectionCritR (1 / 2)
      (1 / 2 + d) < 0 := by
    rw [adaptiveVectorField_eq_rBifurcationFunc_sub, ← hg_half]
    linarith [strictAntiOn_rBifurcationFunc_cubicInflectionPayoff_half
      ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩ (by linarith : (1 / 2 : ℝ) < 1 / 2 + d)]
  have hcont_eps : ∀ P : ℝ, Continuous (fun ε : ℝ ↦
      adaptiveVectorField cubicInflectionPayoff cubicInflectionCritR ε P) := fun P ↦ by
    have heq : (fun ε : ℝ ↦ adaptiveVectorField cubicInflectionPayoff cubicInflectionCritR ε P) =
        fun ε : ℝ ↦ -cubicInflectionCritR - ε * (deriv cubicInflectionPayoff P * (1 - P)) +
          cubicInflectionPayoff P := funext fun ε ↦ by rw [adaptiveVectorField_def]; ring
    rw [heq]; fun_prop
  obtain ⟨η₀, hη₀_pos, hη₀⟩ := Metric.eventually_nhds_iff.mp
    (((hcont_eps (1 / 2 - d)).continuousAt.eventually (Ioi_mem_nhds hfL_pos)).and
      ((hcont_eps (1 / 2 + d)).continuousAt.eventually (Iio_mem_nhds hfR_neg)))
  set η : ℝ := min (η₀ / 2) (1 / 4)
  refine ⟨η, lt_min (half_pos hη₀_pos) (by norm_num), fun ε hε ↦
    ⟨by linarith [hε.1, min_le_right (η₀ / 2) (1 / 4)],
     by linarith [hε.2, min_le_right (η₀ / 2) (1 / 4)]⟩, fun ε hε ↦ ?_⟩
  have hdist : dist ε (1 / 2) < η₀ := by
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hε.1, min_le_left (η₀ / 2) (1 / 4), hη₀_pos],
      by linarith [hε.2, min_le_left (η₀ / 2) (1 / 4), hη₀_pos]⟩
  obtain ⟨P, hP_d, hfP⟩ := intermediate_value_Icc' (by linarith : 1 / 2 - d ≤ 1 / 2 + d)
    (isVaccinationProbability_cubicInflectionPayoff.continuous_adaptiveVectorField
      cubicInflectionCritR ε).continuousOn ⟨(hη₀ hdist).2.le, (hη₀ hdist).1.le⟩
  exact ⟨P, ⟨by linarith [hP_d.1], by linarith [hP_d.2]⟩,
    (mem_equilibria_iff _ _ _ _).mpr ⟨⟨by linarith [hP_d.1], by linarith [hP_d.2]⟩, hfP⟩⟩

/-! ### 5. Boundary Inclusion at `r = 0` and Horizontal-Inflection `ε`-Bifurcation Counterexample -/

/-- At zero relative risk `r = 0` and `0 ≤ ε`, the herd-immunity threshold `pStar` itself belongs
to `equilibria π 0 ε` (so the equilibrium set is `Icc pStar 1` rather than only `P > pStar`). -/
theorem pStar_mem_equilibria_r_zero {π : ℝ → ℝ} {pStar ε : ℝ}
    (hπ : IsVaccinationProbability π pStar) (hε : 0 ≤ ε) :
    pStar ∈ equilibria π 0 ε := by
  rw [equilibria_r_zero hπ hε]; exact ⟨le_rfl, hπ.pStar_le_one⟩

/-- Smooth strictly decreasing infection probability with herd-immunity threshold `pStar = 3 / 4`
whose derivative vanishes at the interior point `P = 1 / 2 ∈ (0, 3 / 4)`. -/
noncomputable def inflectionSlopePayoff (p : ℝ) : ℝ :=
  (1 / 3) * (1 - glueTransition (8 * p - 5)) * ((1 - 2 * p) ^ 3 + 2)

/-- Definitional expansion of `inflectionSlopePayoff`. -/
theorem inflectionSlopePayoff_def (p : ℝ) :
    inflectionSlopePayoff p =
      (1 / 3) * (1 - glueTransition (8 * p - 5)) * ((1 - 2 * p) ^ 3 + 2) := by rfl

/-- `inflectionSlopePayoff` is infinitely differentiable (`C^∞`) on `ℝ`. -/
theorem contDiff_inflectionSlopePayoff : ContDiff ℝ (⊤ : ℕ∞) inflectionSlopePayoff := by
  unfold inflectionSlopePayoff
  exact (contDiff_const.mul (contDiff_const.sub (contDiff_glueTransition.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)))).mul
    (((contDiff_const.sub (contDiff_const.mul contDiff_id)).pow 3).add contDiff_const)

private theorem hasDerivAt_inflectionSlopePayoff (p : ℝ) :
    HasDerivAt inflectionSlopePayoff
      (-2 * (1 - 2 * p) ^ 2 * (1 - glueTransition (8 * p - 5)) -
        (16 / 3) * glueBump (16 * p - 11) * ((1 - 2 * p) ^ 3 + 2) / glueIntegral 1) p := by
  have hlin1 : HasDerivAt (fun q : ℝ ↦ 8 * q - 5) 8 p := by
    simpa using ((hasDerivAt_id p).const_mul (8 : ℝ)).sub_const 5
  have hg : HasDerivAt (fun q : ℝ ↦ (1 / 3) * (1 - glueTransition (8 * q - 5)))
      (-(16 / 3) * glueBump (16 * p - 11) / glueIntegral 1) p := by
    convert ((hasDerivAt_const p (1 : ℝ)).fun_sub
      ((hasDerivAt_glueTransition (8 * p - 5)).comp p hlin1)).const_mul (1 / 3 : ℝ) using 1
    · ext q; rfl
    · rw [show 2 * (8 * p - 5) - 1 = 16 * p - 11 by ring]; ring
  have hlin2 : HasDerivAt (fun q : ℝ ↦ 1 - 2 * q) (-2) p := by
    simpa using (hasDerivAt_const p (1 : ℝ)).fun_sub ((hasDerivAt_id p).const_mul (2 : ℝ))
  have hpoly : HasDerivAt (fun q : ℝ ↦ (1 - 2 * q) ^ 3 + 2) (-6 * (1 - 2 * p) ^ 2) p := by
    convert (hlin2.pow 3).add_const (2 : ℝ) using 1; ring
  convert hg.fun_mul hpoly using 1 <;> [(ext q; rfl); ring]

/-- At the interior point `p = 1 / 2 ∈ (0, 3 / 4)`, `deriv inflectionSlopePayoff (1 / 2) = 0`. -/
theorem deriv_inflectionSlopePayoff_half : deriv inflectionSlopePayoff (1 / 2) = 0 := by
  rw [(hasDerivAt_inflectionSlopePayoff (1 / 2)).deriv,
    show (16 : ℝ) * (1 / 2) - 11 = -3 by ring,
    glueBump_eq_zero_of_one_le_abs (by norm_num)]; ring

private theorem deriv_inflectionSlopePayoff_lt_zero_of_ne_half {p : ℝ}
    (hp : p < 3 / 4) (hne : p ≠ 1 / 2) : deriv inflectionSlopePayoff p < 0 := by
  rw [(hasDerivAt_inflectionSlopePayoff p).deriv]
  have hgl_pos : 0 < 1 - glueTransition (8 * p - 5) := by
    rcases le_or_gt (8 * p - 5) 0 with hle | hgt
    · rw [glueTransition_eq_zero_of_nonpos hle]; norm_num
    · linarith [(glueTransition_mem_Ioo ⟨hgt, by linarith⟩).2]
  have hsq_pos : 0 < (1 - 2 * p) ^ 2 := sq_pos_of_ne_zero (by intro h0; apply hne; linarith)
  have hcub_pos : 0 < (1 - 2 * p) ^ 3 + 2 := by
    rw [show (1 - 2 * p) ^ 3 + 2 = 1 + (2 - 2 * p) * ((1 - 2 * p - 1 / 2) ^ 2 + 3 / 4) by ring]
    have h1 : 0 < 2 - 2 * p := by linarith
    positivity
  have hterm2 : 0 ≤ (16 / 3) * glueBump (16 * p - 11) * ((1 - 2 * p) ^ 3 + 2) / glueIntegral 1 :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (glueBump_nonneg _)) hcub_pos.le)
      glueIntegral_one_pos.le
  nlinarith

/-- Despite its vanishing derivative at `1 / 2`, `inflectionSlopePayoff` is strictly decreasing on
`[0, 3 / 4]`. -/
theorem strictAntiOn_inflectionSlopePayoff :
    StrictAntiOn inflectionSlopePayoff (Icc 0 (3 / 4)) := by
  have hL : StrictAntiOn inflectionSlopePayoff (Icc 0 (1 / 2)) :=
    strictAntiOn_of_deriv_neg (convex_Icc 0 (1 / 2))
      contDiff_inflectionSlopePayoff.continuous.continuousOn fun x hx ↦ by
        rw [interior_Icc] at hx
        exact deriv_inflectionSlopePayoff_lt_zero_of_ne_half (by linarith [hx.2]) hx.2.ne
  have hR : StrictAntiOn inflectionSlopePayoff (Icc (1 / 2) (3 / 4)) :=
    strictAntiOn_of_deriv_neg (convex_Icc (1 / 2) (3 / 4))
      contDiff_inflectionSlopePayoff.continuous.continuousOn fun x hx ↦ by
        rw [interior_Icc] at hx
        exact deriv_inflectionSlopePayoff_lt_zero_of_ne_half hx.2 hx.1.ne'
  intro x hx y hy hxy
  rcases le_or_gt y (1 / 2) with hy12 | hy12
  · exact hL ⟨hx.1, hxy.le.trans hy12⟩ ⟨hy.1, hy12⟩ hxy
  · rcases le_or_gt (1 / 2) x with hx12 | hx12
    · exact hR ⟨hx12, hx.2⟩ ⟨hy12.le, hy.2⟩ hxy
    · exact (hR ⟨le_rfl, by norm_num⟩ ⟨hy12.le, hy.2⟩ hy12).trans
        (hL ⟨hx.1, hx12.le⟩ ⟨by norm_num, le_rfl⟩ hx12)

private theorem inflectionSlopePayoff_eq_zero_of_ge {p : ℝ} (hp : 3 / 4 ≤ p) :
    inflectionSlopePayoff p = 0 := by
  rw [inflectionSlopePayoff_def, glueTransition_eq_one_of_one_le (by linarith)]; ring

/-- `inflectionSlopePayoff` satisfies all standing epidemiological assumptions of
`IsVaccinationProbability` with herd-immunity threshold `pStar = 3 / 4`. -/
theorem isVaccinationProbability_inflectionSlopePayoff :
    IsVaccinationProbability inflectionSlopePayoff (3 / 4) := by
  refine isVaccinationProbability_of_strictAntiOn (by norm_num) (by norm_num)
    contDiff_inflectionSlopePayoff strictAntiOn_inflectionSlopePayoff ?_
    (fun _ hp ↦ inflectionSlopePayoff_eq_zero_of_ge hp)
  rw [inflectionSlopePayoff_def, glueTransition_eq_zero_of_nonpos (by norm_num)]; norm_num

/-- At relative risk `r = 2 / 3 ∈ (0, 1)`, every `ε ∈ [0, 1]` satisfies
`(ε, 1 / 2) ∈ epsBifurcationSet inflectionSlopePayoff (2 / 3)`. -/
theorem mem_epsBifurcationSet_inflectionSlopePayoff_half {ε : ℝ} (hε : ε ∈ Icc 0 1) :
    (ε, (1 / 2 : ℝ)) ∈ epsBifurcationSet inflectionSlopePayoff (2 / 3) := by
  have hval : inflectionSlopePayoff (1 / 2) = 2 / 3 := by
    rw [inflectionSlopePayoff_def, glueTransition_eq_zero_of_nonpos (by norm_num)]; norm_num
  refine (mem_epsBifurcationSet_iff _ _ _).mpr ⟨hε, (mem_equilibria_iff _ _ _ _).mpr
    ⟨⟨by norm_num, by norm_num⟩, ?_⟩⟩
  rw [adaptiveVectorField_def, deriv_inflectionSlopePayoff_half, hval]; ring

/-- At `r = 2 / 3 ∈ (0, 1)`, `epsBifurcationSet inflectionSlopePayoff (2 / 3)` cannot be
represented as the coordinate-swapped `[0, 1]`-cutoff graph of any function `ψ : ℝ → ℝ` on any
domain `s ⊆ ℝ` (showing the necessity of `deriv π < 0` on `[0, pStar)`). -/
theorem not_exists_swap_graph_epsBifurcationSet_inflectionSlopePayoff :
    ¬ ∃ (s : Set ℝ) (ψ : ℝ → ℝ),
      epsBifurcationSet inflectionSlopePayoff (2 / 3) =
        Prod.swap '' {q : ℝ × ℝ | q.1 ∈ s ∧ q.2 = ψ q.1 ∧ q.2 ∈ Icc 0 1} := by
  rintro ⟨s, ψ, hgraph⟩
  have h0 := hgraph ▸ mem_epsBifurcationSet_inflectionSlopePayoff_half (ε := 0)
    ⟨le_rfl, zero_le_one⟩
  have h1 := hgraph ▸ mem_epsBifurcationSet_inflectionSlopePayoff_half (ε := 1)
    ⟨zero_le_one, le_rfl⟩
  simp only [mem_image, mem_ofPred_eq, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq] at h0 h1
  rcases h0 with ⟨_, _, ⟨_, hψ0, _⟩, rfl, rfl⟩
  rcases h1 with ⟨_, _, ⟨_, hψ1, _⟩, rfl, rfl⟩
  linarith

/-! ### 6. Literal Affine Gluing Shifts and Initial Value in Concrete Examples -/

/-- Evaluating the literal affine shift `1 - glueTransition (10x - 5)` at `x = 7 / 10` gives `0`
(rather than `1`), since `10 * (7 / 10) - 5 = 2 ≥ 1`. -/
theorem literal_example1Gluing_seven_tenths :
    1 - glueTransition (10 * (7 / 10 : ℝ) - 5) = 0 := by
  rw [glueTransition_eq_one_of_one_le (by norm_num), sub_self]

/-- At `p = 0`, the unnormalized glued rational payoff `example1UnnormPayoff` evaluates to `4 / 5`
and is therefore not equal to `1`. -/
theorem example1UnnormPayoff_zero_ne_one : example1UnnormPayoff 0 ≠ 1 := by
  rw [example1UnnormPayoff_zero]; norm_num

/-- Evaluating the literal expression `1 - glueTransition (8x)` at `x = 7 / 16` gives `0` (rather
than `1`), since `8 * (7 / 16) = 7 / 2 ≥ 1`. -/
theorem literal_example2Gluing_seven_sixteenths :
    1 - glueTransition (8 * (7 / 16 : ℝ)) = 0 := by
  rw [glueTransition_eq_one_of_one_le (by norm_num), sub_self]

end Papers.arxiv_2411_09519
