module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albert C. Soewongsono, Michael J. Landis,
   "A Diffusion-Based Approach for Simulating Forward-in-Time State-Dependent Speciation and
   Extinction Dynamics", arXiv:2402.00246 (v2), https://arxiv.org/abs/2402.00246. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_00246.Defs

/-!
# GeoSSE Event Rates, Euler–Maruyama Simulation, and Single-Species Path Correction

Explicit event-rate identities, conservation laws, errata counterexamples, Euler–Maruyama step
distributions, three-region simulation parameter regimes, and discrete single-event reaction
semantics for the geographic-state speciation and extinction (GeoSSE) diffusion framework of
`arXiv:2402.00246v2` (Sections 2.4–2.5 and Appendices 7.4–7.6), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2402_00246.twoRegionRates_isSymmetric`,
  `Papers.arxiv_2402_00246.twoRegionRates_isPositive_iff`: symmetry and strict positivity for
  canonical two-region GeoSSE rates.
* `Papers.arxiv_2402_00246.withinSpecGainRate_twoRegion_rangeA` through
  `Papers.arxiv_2402_00246.extinctionLossRate_twoRegion_rangeAB`, and
  `Papers.arxiv_2402_00246.reducedFreqDrift_twoRegionRates_rangeA`,
  `Papers.arxiv_2402_00246.reducedFreqDrift_twoRegionRates_rangeB`,
  `Papers.arxiv_2402_00246.reducedFreqDrift_twoRegionRates_rangeAB`: explicit two-region GeoSSE
  event rates and reduced frequency drifts.
* `Papers.arxiv_2402_00246.sum_dispersalGainRate_eq_sum_dispersalLossRate`: general anagenetic
  dispersal conservation across arbitrary finite region spaces.
* `Papers.arxiv_2402_00246.literalExtinctionGainRate_twoRegion_counterexample`,
  `Papers.arxiv_2402_00246.literalDispersalLossRate_threeRegion_counterexample`: genuine-carrier
  counterexamples for the un-repaired summation bounds in Section 2.4.
* `Papers.arxiv_2402_00246.eulerMaruyamaStep`,
  `Papers.arxiv_2402_00246.gaussianReal_map_eulerMaruyamaStep`,
  `Papers.arxiv_2402_00246.integral_eulerMaruyamaStep_gaussianReal`,
  `Papers.arxiv_2402_00246.variance_eulerMaruyamaStep_gaussianReal`: Gaussian law, mean, and
  variance of the Euler–Maruyama discretization step.
* `Papers.arxiv_2402_00246.example1WrBeRates`, `Papers.arxiv_2402_00246.example2WrDiRates`,
  `Papers.arxiv_2402_00246.example3WrExtRates`, `Papers.arxiv_2402_00246.example4AllRates`:
  three-region GeoSSE parameter regimes and widespread-range drift characterizations.
* `Papers.arxiv_2402_00246.GeoSSESingleEvent`, `Papers.arxiv_2402_00246.stepDiff`,
  `Papers.arxiv_2402_00246.IsTable2AllowedDiff`,
  `Papers.arxiv_2402_00246.IsLiteralTable2AllowedDiff`,
  `Papers.arxiv_2402_00246.isLiteralTable2AllowedDiff_iff_of_sum_le_one`,
  `Papers.arxiv_2402_00246.ex_bias_small_not_single_event`,
  `Papers.arxiv_2402_00246.literalTable2_multiEndemic_counterexample`: discrete MASTER
  single-event transitions, repaired vs. literal Table 2 step-difference admissibility,
  single-species equivalence, impossibility of the un-corrected jump, and pre-saturation
  multi-endemic counterexample.

## Source correspondence

* `main.tex`, Section 2.4 (`\label{subsec::diffusiongeosse}`,
  lines 289–565) and Appendix 7.4 (`\label{subsec::prooflemma5}`, Eqs. `\label{eq::pia_1}`,
  lines 1320–1351).
* `main.tex`, Section 2.5 (`\label{sec::Pro1}`, Eqs.
  `\label{eq::ori_diff}` and `\label{eq::diff_eq}`, Examples `\label{ex::geossewrbe}`, lines
  568–659 and
  909–975).
* `main.tex`, Appendices 7.5–7.6 (`\label{subsec::master}`, Example `\label{ex::bias_small}`,
  Eqs. `\label{eq::unlikely}` and
  `\label{eq:diff_small_path}`, Table `\label{table:path_difference}`, lines 1582–1776).

## Formalization Notes

In Section 2.4 Eqs. `\label{eq::piup}`–`\label{eq::pidown}` (lines 385–408), omitting
$i \subseteq j$ in $E_i^+$ includes disjoint singleton ranges on `TwoRegion`
(`literalExtinctionGainRate_twoRegion_counterexample`), and summing $\ell \in R \setminus \{k\}$
instead of $\ell \in R \setminus i$ in $D_i^-$ counts internal dispersal within size-$2$ ranges on
`ThreeRegion` and violates total dispersal conservation
(`literalDispersalLossRate_threeRegion_counterexample`). In Appendix 7.6 Table 2
(`\label{table:path_difference}`, lines 1694–1700), requiring $N_j(t) = 0$ for all
$j \in S \setminus \{\{r\}\}$ in rows 1–3 agrees with general single-event admissibility when
$\sum_{i \in S} N_i \le 1$ (`isLiteralTable2AllowedDiff_iff_of_sum_le_one`) but rejects valid
within-region speciation from multi-endemic states such as $N_{\{A\}} = N_{\{B\}} = 1$ reached in
one between-region speciation step from $N_{\{A,B\}} = 1$ before Step 4's stopping condition
$\forall i, N_i(t) > 0$ holds (`literalTable2_multiEndemic_counterexample`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2402_00246

section TwoRegionEventRates

private lemma dispersalGainRate_eq_sum {R : Type*} [Fintype R] [DecidableEq R]
    (rates : GeoSSERates R) (N : RangeState R → ℝ) (i : RangeState R) :
    dispersalGainRate rates N i = ∑ k ∈ i.1, ∑ l ∈ i.1.erase k, ∑ j : RangeState R,
      if j.1 = i.1.erase l then N j * rates.d k l else 0 := by
  rw [dispersalGainRate_apply]
  have h1 : ∀ (k : {x // x ∈ i.1}) (l : {x // x ∈ i.1.erase k.1}),
      N ⟨i.1.erase l.1, ⟨k.1, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp l.2).1.symm, k.2⟩⟩⟩ *
          rates.d k.1 l.1 =
        ∑ j : RangeState R, if j.1 = i.1.erase l.1 then N j * rates.d k.1 l.1 else 0 := by
    intro k l
    let j₀ : RangeState R :=
      ⟨i.1.erase l.1, ⟨k.1, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp l.2).1.symm, k.2⟩⟩⟩
    have hj : ∀ j : RangeState R, (j.1 = i.1.erase l.1) ↔ j = j₀ :=
      fun j ↦ (Subtype.ext_iff (a1 := j) (a2 := j₀)).symm
    simp only [hj, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; rfl
  refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans
    (Finset.sum_attach i.1 fun k ↦ ∑ l ∈ i.1.erase k, ∑ j : RangeState R,
      if j.1 = i.1.erase l then N j * rates.d k l else 0)
  exact (Finset.sum_congr rfl fun l _ ↦ h1 k l).trans
    (Finset.sum_attach (i.1.erase k.1) fun l ↦ ∑ j : RangeState R,
      if j.1 = i.1.erase l then N j * rates.d k.1 l else 0)

/-- Canonical two-region GeoSSE rate bundles satisfy between-region symmetry $b^s_t = b^t_s$. -/
theorem twoRegionRates_isSymmetric (wA wB eA eB dAB dBA bAB : ℝ) :
    (twoRegionRates wA wB eA eB dAB dBA bAB).IsSymmetric := by
  rw [GeoSSERates.isSymmetric_iff]; intro s t
  have hcomm : ((s = {.A} ∧ t = {.B}) ∨ (s = {.B} ∧ t = {.A})) ↔
      ((t = {.A} ∧ s = {.B}) ∨ (t = {.B} ∧ s = {.A})) := by tauto
  simp only [twoRegionRates_b_apply, hcomm]

private lemma twoRegion_disjoint_nonempty_eq {s t : Finset TwoRegion}
    (hs : s.Nonempty) (ht : t.Nonempty) (hst : Disjoint s t) :
    (s = {.A} ∧ t = {.B}) ∨ (s = {.B} ∧ t = {.A}) := by
  rcases rangeState_twoRegion_cases ⟨s, hs⟩ with hs' | hs' | hs' <;>
    rcases rangeState_twoRegion_cases ⟨t, ht⟩ with ht' | ht' | ht'
  all_goals
    replace hs' := congr_arg Subtype.val hs'; replace ht' := congr_arg Subtype.val ht'
    simp only [rangeA_val, rangeB_val, rangeAB_val] at hs' ht'; subst hs' ht'
    first | exact absurd hst (by decide) | simp

/-- Strict positivity of `twoRegionRates` is equivalent to strict positivity of all seven rates. -/
theorem twoRegionRates_isPositive_iff (wA wB eA eB dAB dBA bAB : ℝ) :
    (twoRegionRates wA wB eA eB dAB dBA bAB).IsPositive ↔
      0 < wA ∧ 0 < wB ∧ 0 < eA ∧ 0 < eB ∧ 0 < dAB ∧ 0 < dBA ∧ 0 < bAB := by
  rw [GeoSSERates.isPositive_iff]; constructor
  · rintro ⟨hw, he, hd, hb⟩
    refine ⟨by simpa using hw .A, by simpa using hw .B, by simpa using he .A, by simpa using he .B,
      by simpa using hd .A .B (by decide), by simpa using hd .B .A (by decide), ?_⟩
    simpa using hb {.A} {.B} (Finset.singleton_nonempty _) (Finset.singleton_nonempty _) (by decide)
  · rintro ⟨hwA, hwB, heA, heB, hdAB, hdBA, hbAB⟩
    refine ⟨fun r ↦ by cases r <;> simp_all, fun r ↦ by cases r <;> simp_all,
      fun k l hkl ↦ by cases k <;> cases l <;> simp_all, fun s t hs ht hst ↦ ?_⟩
    rcases twoRegion_disjoint_nonempty_eq hs ht hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simpa using hbAB

/-- Within-region speciation causes zero species loss in every geographic range state. -/
theorem withinSpecLossRate_eq_zero {R : Type*} (rates : GeoSSERates R) (N : RangeState R → ℝ) :
    withinSpecLossRate rates N = 0 := by ext; simp

/-- Two-region within-region speciation gain rate in $\{A\}$: $(N_{\{A,B\}} + N_{\{A\}}) w_A$. -/
theorem withinSpecGainRate_twoRegion_rangeA (wA wB eA eB dAB dBA bAB : ℝ)
    (N : RangeState TwoRegion → ℝ) :
    withinSpecGainRate (twoRegionRates wA wB eA eB dAB dBA bAB) N rangeA =
      (N rangeAB + N rangeA) * wA := by
  rw [withinSpecGainRate_apply, sum_rangeState_twoRegion]; simp; ring

/-- Two-region within-region speciation gain rate in $\{B\}$: $(N_{\{A,B\}} + N_{\{B\}}) w_B$. -/
theorem withinSpecGainRate_twoRegion_rangeB (wA wB eA eB dAB dBA bAB : ℝ)
    (N : RangeState TwoRegion → ℝ) :
    withinSpecGainRate (twoRegionRates wA wB eA eB dAB dBA bAB) N rangeB =
      (N rangeAB + N rangeB) * wB := by
  rw [withinSpecGainRate_apply, sum_rangeState_twoRegion]; simp; ring

/-- Two-region within-region speciation gain rate in $\{A, B\}$ vanishes. -/
theorem withinSpecGainRate_twoRegion_rangeAB (wA wB eA eB dAB dBA bAB : ℝ)
    (N : RangeState TwoRegion → ℝ) :
    withinSpecGainRate (twoRegionRates wA wB eA eB dAB dBA bAB) N rangeAB = 0 := by
  rw [withinSpecGainRate_apply, sum_rangeState_twoRegion]; simp +decide

/-- Two-region dispersal gain rate in $\{A\}$ vanishes. -/
theorem dispersalGainRate_twoRegion_rangeA (wA wB eA eB dAB dBA bAB : ℝ)
    (N : RangeState TwoRegion → ℝ) :
    dispersalGainRate (twoRegionRates wA wB eA eB dAB dBA bAB) N rangeA = 0 := by
  rw [dispersalGainRate_eq_sum]; simp

/-- Two-region dispersal gain rate in $\{B\}$ vanishes. -/
theorem dispersalGainRate_twoRegion_rangeB (wA wB eA eB dAB dBA bAB : ℝ)
    (N : RangeState TwoRegion → ℝ) :
    dispersalGainRate (twoRegionRates wA wB eA eB dAB dBA bAB) N rangeB = 0 := by
  rw [dispersalGainRate_eq_sum]; simp

/-- Two-region dispersal gain rate in $\{A, B\}$: $N_{\{B\}} d_{BA} + N_{\{A\}} d_{AB}$. -/
theorem dispersalGainRate_twoRegion_rangeAB (wA wB eA eB dAB dBA bAB : ℝ)
    (N : RangeState TwoRegion → ℝ) :
    dispersalGainRate (twoRegionRates wA wB eA eB dAB dBA bAB) N rangeAB =
      N rangeB * dBA + N rangeA * dAB := by
  rw [dispersalGainRate_eq_sum, rangeAB_val, Finset.sum_pair (by decide)]
  simp +decide [sum_rangeState_twoRegion]; ring

/-- Two-region between-region speciation gain rate in $\{A\}$: $N_{\{A,B\}} b^A_B$. -/
theorem betweenSpecGainRate_twoRegion_rangeA (wA wB eA eB dAB dBA bAB : ℝ)
    (N : RangeState TwoRegion → ℝ) :
    betweenSpecGainRate (twoRegionRates wA wB eA eB dAB dBA bAB) N rangeA = N rangeAB * bAB := by
  have hd : ({.A, .B} \ {.A} : Finset TwoRegion) = {.B} := by decide
  rw [betweenSpecGainRate_apply, sum_rangeState_twoRegion]; simp +decide [hd]

/-- Two-region between-region speciation gain rate in $\{B\}$: $N_{\{A,B\}} b^A_B$. -/
theorem betweenSpecGainRate_twoRegion_rangeB (wA wB eA eB dAB dBA bAB : ℝ)
    (N : RangeState TwoRegion → ℝ) :
    betweenSpecGainRate (twoRegionRates wA wB eA eB dAB dBA bAB) N rangeB = N rangeAB * bAB := by
  rw [betweenSpecGainRate_apply, sum_rangeState_twoRegion]; simp +decide

/-- Two-region between-region speciation gain rate in $\{A, B\}$ vanishes. -/
theorem betweenSpecGainRate_twoRegion_rangeAB (wA wB eA eB dAB dBA bAB : ℝ)
    (N : RangeState TwoRegion → ℝ) :
    betweenSpecGainRate (twoRegionRates wA wB eA eB dAB dBA bAB) N rangeAB = 0 := by
  rw [betweenSpecGainRate_apply, sum_rangeState_twoRegion]; simp +decide

/-- Two-region local-extinction gain rate in $\{A\}$: $N_{\{A,B\}} e_B$. -/
theorem extinctionGainRate_twoRegion_rangeA (wA wB eA eB dAB dBA bAB : ℝ)
    (N : RangeState TwoRegion → ℝ) :
    extinctionGainRate (twoRegionRates wA wB eA eB dAB dBA bAB) N rangeA = N rangeAB * eB := by
  rw [extinctionGainRate_apply, sum_rangeState_twoRegion]; simp +decide

/-- Two-region local-extinction gain rate in $\{B\}$: $N_{\{A,B\}} e_A$. -/
theorem extinctionGainRate_twoRegion_rangeB (wA wB eA eB dAB dBA bAB : ℝ)
    (N : RangeState TwoRegion → ℝ) :
    extinctionGainRate (twoRegionRates wA wB eA eB dAB dBA bAB) N rangeB = N rangeAB * eA := by
  rw [extinctionGainRate_apply, sum_rangeState_twoRegion]; simp +decide

/-- Two-region local-extinction gain rate in $\{A, B\}$ vanishes. -/
theorem extinctionGainRate_twoRegion_rangeAB (wA wB eA eB dAB dBA bAB : ℝ)
    (N : RangeState TwoRegion → ℝ) :
    extinctionGainRate (twoRegionRates wA wB eA eB dAB dBA bAB) N rangeAB = 0 := by
  rw [extinctionGainRate_apply, sum_rangeState_twoRegion]; simp +decide

/-- Two-region dispersal loss rate in $\{A\}$: $N_{\{A\}} d_{AB}$. -/
theorem dispersalLossRate_twoRegion_rangeA (wA wB eA eB dAB dBA bAB : ℝ)
    (N : RangeState TwoRegion → ℝ) :
    dispersalLossRate (twoRegionRates wA wB eA eB dAB dBA bAB) N rangeA = N rangeA * dAB := by
  rw [dispersalLossRate_apply]; simp +decide

/-- Two-region dispersal loss rate in $\{B\}$: $N_{\{B\}} d_{BA}$. -/
theorem dispersalLossRate_twoRegion_rangeB (wA wB eA eB dAB dBA bAB : ℝ)
    (N : RangeState TwoRegion → ℝ) :
    dispersalLossRate (twoRegionRates wA wB eA eB dAB dBA bAB) N rangeB = N rangeB * dBA := by
  rw [dispersalLossRate_apply]; simp +decide

/-- Two-region dispersal loss rate in $\{A, B\}$ vanishes. -/
theorem dispersalLossRate_twoRegion_rangeAB (wA wB eA eB dAB dBA bAB : ℝ)
    (N : RangeState TwoRegion → ℝ) :
    dispersalLossRate (twoRegionRates wA wB eA eB dAB dBA bAB) N rangeAB = 0 := by simp

/-- General two-region between-region speciation loss rate in $\{A, B\}$:
$\frac{1}{2} N_{\{A,B\}} (b^A_B + b^B_A)$. -/
theorem betweenSpecLossRate_twoRegion_general_rangeAB (rates : GeoSSERates TwoRegion)
    (N : RangeState TwoRegion → ℝ) :
    betweenSpecLossRate rates N rangeAB =
      (1 / 2 : ℝ) * N rangeAB * (rates.b {.A} {.B} + rates.b {.B} {.A}) := by
  have hd : ({.A, .B} \ {.A} : Finset TwoRegion) = {.B} := by decide
  rw [betweenSpecLossRate_apply, sum_rangeState_twoRegion]; simp +decide [hd]; ring

/-- Two-region between-region speciation loss rate in $\{A\}$ vanishes. -/
theorem betweenSpecLossRate_twoRegion_rangeA (wA wB eA eB dAB dBA bAB : ℝ)
    (N : RangeState TwoRegion → ℝ) :
    betweenSpecLossRate (twoRegionRates wA wB eA eB dAB dBA bAB) N rangeA = 0 := by
  rw [betweenSpecLossRate_apply, sum_rangeState_twoRegion]; simp +decide

/-- Two-region between-region speciation loss rate in $\{B\}$ vanishes. -/
theorem betweenSpecLossRate_twoRegion_rangeB (wA wB eA eB dAB dBA bAB : ℝ)
    (N : RangeState TwoRegion → ℝ) :
    betweenSpecLossRate (twoRegionRates wA wB eA eB dAB dBA bAB) N rangeB = 0 := by
  rw [betweenSpecLossRate_apply, sum_rangeState_twoRegion]; simp +decide

/-- Two-region between-region speciation loss rate in $\{A, B\}$: $N_{\{A,B\}} b^A_B$. -/
theorem betweenSpecLossRate_twoRegion_rangeAB (wA wB eA eB dAB dBA bAB : ℝ)
    (N : RangeState TwoRegion → ℝ) :
    betweenSpecLossRate (twoRegionRates wA wB eA eB dAB dBA bAB) N rangeAB = N rangeAB * bAB := by
  rw [betweenSpecLossRate_twoRegion_general_rangeAB]; simp; ring

/-- Two-region local-extinction loss rate in $\{A\}$: $N_{\{A\}} e_A$. -/
theorem extinctionLossRate_twoRegion_rangeA (wA wB eA eB dAB dBA bAB : ℝ)
    (N : RangeState TwoRegion → ℝ) :
    extinctionLossRate (twoRegionRates wA wB eA eB dAB dBA bAB) N rangeA = N rangeA * eA := by simp

/-- Two-region local-extinction loss rate in $\{B\}$: $N_{\{B\}} e_B$. -/
theorem extinctionLossRate_twoRegion_rangeB (wA wB eA eB dAB dBA bAB : ℝ)
    (N : RangeState TwoRegion → ℝ) :
    extinctionLossRate (twoRegionRates wA wB eA eB dAB dBA bAB) N rangeB = N rangeB * eB := by simp

/-- Two-region local-extinction loss rate in $\{A, B\}$: $N_{\{A,B\}} (e_A + e_B)$. -/
theorem extinctionLossRate_twoRegion_rangeAB (wA wB eA eB dAB dBA bAB : ℝ)
    (N : RangeState TwoRegion → ℝ) :
    extinctionLossRate (twoRegionRates wA wB eA eB dAB dBA bAB) N rangeAB =
      N rangeAB * (eA + eB) := by
  rw [extinctionLossRate_apply, rangeAB_val, Finset.sum_pair (by decide)]; simp; ring

/-- Explicit reduced frequency drift in state $\{A\}$ for a two-region GeoSSE model. -/
theorem reducedFreqDrift_twoRegionRates_rangeA (wA wB eA eB dAB dBA bAB : ℝ)
    (freq : RangeState TwoRegion → ℝ) :
    reducedFreqDrift (twoRegionRates wA wB eA eB dAB dBA bAB) freq rangeA =
      freq rangeA * (wA - eA - dAB) + freq rangeAB * (wA + bAB + eB) := by
  rw [reducedFreqDrift_apply, geosseGainRate_apply, geosseLossRate_apply,
    withinSpecGainRate_twoRegion_rangeA, dispersalGainRate_twoRegion_rangeA,
    betweenSpecGainRate_twoRegion_rangeA, extinctionGainRate_twoRegion_rangeA,
    withinSpecLossRate_apply, dispersalLossRate_twoRegion_rangeA,
    betweenSpecLossRate_twoRegion_rangeA, extinctionLossRate_twoRegion_rangeA]; ring

/-- Explicit reduced frequency drift in state $\{B\}$ for a two-region GeoSSE model. -/
theorem reducedFreqDrift_twoRegionRates_rangeB (wA wB eA eB dAB dBA bAB : ℝ)
    (freq : RangeState TwoRegion → ℝ) :
    reducedFreqDrift (twoRegionRates wA wB eA eB dAB dBA bAB) freq rangeB =
      freq rangeB * (wB - eB - dBA) + freq rangeAB * (wB + bAB + eA) := by
  rw [reducedFreqDrift_apply, geosseGainRate_apply, geosseLossRate_apply,
    withinSpecGainRate_twoRegion_rangeB, dispersalGainRate_twoRegion_rangeB,
    betweenSpecGainRate_twoRegion_rangeB, extinctionGainRate_twoRegion_rangeB,
    withinSpecLossRate_apply, dispersalLossRate_twoRegion_rangeB,
    betweenSpecLossRate_twoRegion_rangeB, extinctionLossRate_twoRegion_rangeB]; ring

/-- Explicit reduced frequency drift in widespread state $\{A, B\}$ for a two-region GeoSSE model.
-/
theorem reducedFreqDrift_twoRegionRates_rangeAB (wA wB eA eB dAB dBA bAB : ℝ)
    (freq : RangeState TwoRegion → ℝ) :
    reducedFreqDrift (twoRegionRates wA wB eA eB dAB dBA bAB) freq rangeAB =
      (dAB * freq rangeA + dBA * freq rangeB) - freq rangeAB * (bAB + eA + eB) := by
  rw [reducedFreqDrift_apply, geosseGainRate_apply, geosseLossRate_apply,
    withinSpecGainRate_twoRegion_rangeAB, dispersalGainRate_twoRegion_rangeAB,
    betweenSpecGainRate_twoRegion_rangeAB, extinctionGainRate_twoRegion_rangeAB,
    withinSpecLossRate_apply, dispersalLossRate_twoRegion_rangeAB,
    betweenSpecLossRate_twoRegion_rangeAB, extinctionLossRate_twoRegion_rangeAB]; ring

end TwoRegionEventRates

section DispersalConservationAndThreeRegion

/-- Total dispersal gain balances total dispersal loss across all range states $i \in S$:
$\sum_{i \in S} D_i^+ = \sum_{i \in S} D_i^-$. -/
theorem sum_dispersalGainRate_eq_sum_dispersalLossRate {R : Type*} [Fintype R] [DecidableEq R]
    (rates : GeoSSERates R) (N : RangeState R → ℝ) :
    (∑ i : RangeState R, dispersalGainRate rates N i) =
      ∑ i : RangeState R, dispersalLossRate rates N i := by
  have hgain : ∀ i : RangeState R, dispersalGainRate rates N i =
      ∑ j : RangeState R, ∑ k : R, ∑ l : R,
        if k ∈ i.1 ∧ l ∈ i.1.erase k ∧ j.1 = i.1.erase l then N j * rates.d k l else 0 := by
    intro i; rw [dispersalGainRate_eq_sum]
    have step1 : (∑ k ∈ i.1, ∑ l ∈ i.1.erase k, ∑ j : RangeState R,
        if j.1 = i.1.erase l then N j * rates.d k l else 0) =
        ∑ k : R, ∑ l : R, ∑ j : RangeState R,
          if k ∈ i.1 ∧ l ∈ i.1.erase k ∧ j.1 = i.1.erase l then N j * rates.d k l else 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ i.1)]
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [← Finset.sum_subset (Finset.subset_univ (i.1.erase k))]
        · exact Finset.sum_congr rfl fun l hl ↦ Finset.sum_congr rfl fun _ _ ↦ by simp [hk, hl]
        · intro l _ hl; simp [hl]
      · intro k _ hk; simp [hk]
    rw [step1]
    trans ∑ k : R, ∑ j : RangeState R, ∑ l : R,
      if k ∈ i.1 ∧ l ∈ i.1.erase k ∧ j.1 = i.1.erase l then N j * rates.d k l else 0
    · refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.sum_comm]
    · rw [Finset.sum_comm]
  simp_rw [hgain]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  have hloss : dispersalLossRate rates N j =
      ∑ k : R, ∑ l : R, if k ∈ j.1 ∧ l ∉ j.1 then N j * rates.d k l else 0 := by
    rw [dispersalLossRate_apply, ← Finset.sum_subset (Finset.subset_univ j.1)]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ \ j.1))]
      · refine Finset.sum_congr rfl fun l hl ↦ ?_; simp at hl; simp [hk, hl]
      · intro l _ hl; simp at hl; simp [hl]
    · intro k _ hk; simp [hk]
  rw [hloss]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  by_cases hkl : k ∈ j.1 ∧ l ∉ j.1
  · rcases hkl with ⟨hkj, hlj⟩
    let i₀ : RangeState R := ⟨insert l j.1, ⟨l, Finset.mem_insert_self l j.1⟩⟩
    have hiff : ∀ i : RangeState R,
        (k ∈ i.1 ∧ l ∈ i.1.erase k ∧ j.1 = i.1.erase l) ↔ i = i₀ := by
      intro i; constructor
      · rintro ⟨_, hlk, hji⟩; apply Subtype.ext; change i.1 = insert l j.1
        rw [hji, Finset.insert_erase (Finset.mem_of_mem_erase hlk)]
      · rintro rfl
        exact ⟨Finset.mem_insert_of_mem hkj,
          Finset.mem_erase.mpr ⟨fun h ↦ hlj (h ▸ hkj), Finset.mem_insert_self l j.1⟩,
          (Finset.erase_insert hlj).symm⟩
    simp_rw [hiff]; simp [hkj, hlj]
  · simp only [eq_false hkl, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    split_ifs with h
    · exact absurd ⟨h.2.2 ▸ Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp h.2.1).1.symm, h.1⟩,
        h.2.2 ▸ Finset.notMem_erase l i.1⟩ hkl
    · rfl

/-- Endemic range state $\{A\}$ in the 3-region GeoSSE model. -/
def range3A : RangeState ThreeRegion := ⟨{.A}, Finset.singleton_nonempty _⟩
/-- Endemic range state $\{B\}$ in the 3-region GeoSSE model. -/
def range3B : RangeState ThreeRegion := ⟨{.B}, Finset.singleton_nonempty _⟩
/-- Endemic range state $\{C\}$ in the 3-region GeoSSE model. -/
def range3C : RangeState ThreeRegion := ⟨{.C}, Finset.singleton_nonempty _⟩
/-- Two-region widespread range state $\{A, B\}$ in the 3-region GeoSSE model. -/
def range3AB : RangeState ThreeRegion := ⟨{.A, .B}, ⟨.A, by simp⟩⟩
/-- Two-region widespread range state $\{A, C\}$ in the 3-region GeoSSE model. -/
def range3AC : RangeState ThreeRegion := ⟨{.A, .C}, ⟨.A, by simp⟩⟩
/-- Two-region widespread range state $\{B, C\}$ in the 3-region GeoSSE model. -/
def range3BC : RangeState ThreeRegion := ⟨{.B, .C}, ⟨.B, by simp⟩⟩
/-- Full three-region widespread range state $\{A, B, C\}$ in the 3-region GeoSSE model. -/
def range3ABC : RangeState ThreeRegion := ⟨{.A, .B, .C}, ⟨.A, by simp⟩⟩

@[simp] lemma range3A_val : range3A.1 = {.A} := by rfl
@[simp] lemma range3B_val : range3B.1 = {.B} := by rfl
@[simp] lemma range3C_val : range3C.1 = {.C} := by rfl
@[simp] lemma range3AB_val : range3AB.1 = {.A, .B} := by rfl
@[simp] lemma range3AC_val : range3AC.1 = {.A, .C} := by rfl
@[simp] lemma range3BC_val : range3BC.1 = {.B, .C} := by rfl
@[simp] lemma range3ABC_val : range3ABC.1 = {.A, .B, .C} := by rfl

/-- Exhaustive classification of the seven nonempty geographic ranges of `ThreeRegion`. -/
theorem rangeState_threeRegion_cases (s : RangeState ThreeRegion) :
    s = range3A ∨ s = range3B ∨ s = range3C ∨ s = range3AB ∨ s = range3AC ∨ s = range3BC ∨
      s = range3ABC := by
  rcases s with ⟨s, hs⟩
  by_cases hA : ThreeRegion.A ∈ s <;> by_cases hB : ThreeRegion.B ∈ s <;>
    by_cases hC : ThreeRegion.C ∈ s
  · right; right; right; right; right; right
    apply Subtype.ext; ext x; cases x <;> simp [hA, hB, hC]
  · right; right; right; left; apply Subtype.ext; ext x; cases x <;> simp [hA, hB, hC]
  · right; right; right; right; left; apply Subtype.ext; ext x; cases x <;> simp [hA, hB, hC]
  · left; apply Subtype.ext; ext x; cases x <;> simp [hA, hB, hC]
  · right; right; right; right; right; left; apply Subtype.ext; ext x; cases x <;> simp [hA, hB, hC]
  · right; left; apply Subtype.ext; ext x; cases x <;> simp [hA, hB, hC]
  · right; right; left; apply Subtype.ext; ext x; cases x <;> simp [hA, hB, hC]
  · exfalso; rcases hs with ⟨x, hx⟩; cases x <;> contradiction

/-- Sum expansion across the seven range states of a 3-region GeoSSE system. -/
theorem sum_rangeState_threeRegion {M : Type*} [AddCommMonoid M] (f : RangeState ThreeRegion → M) :
    (∑ s : RangeState ThreeRegion, f s) =
      f range3A + f range3B + f range3C + f range3AB + f range3AC + f range3BC + f range3ABC := by
  have huniv : (Finset.univ : Finset (RangeState ThreeRegion)) =
      {range3A, range3B, range3C, range3AB, range3AC, range3BC, range3ABC} := by
    ext s; simp [rangeState_threeRegion_cases s]
  rw [huniv]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel

/-- The 3-region GeoSSE model has $|S| = 2^3 - 1 = 7$ nonempty geographic range states. -/
@[simp]
theorem card_rangeState_threeRegion : Fintype.card (RangeState ThreeRegion) = 7 := by
  rw [Fintype.card_eq_sum_ones, sum_rangeState_threeRegion]

/-- Canonical symmetric rate constructor for the 3-region GeoSSE model from 18 scalar rates. -/
def threeRegionRates (wA wB wC eA eB eC dAB dBA dAC dCA dBC dCB bAB bAC bBC bABC bBAC bCAB : ℝ) :
    GeoSSERates ThreeRegion where
  w r := match r with | .A => wA | .B => wB | .C => wC
  e r := match r with | .A => eA | .B => eB | .C => eC
  d k l := match k, l with
    | .A, .B => dAB | .B, .A => dBA | .A, .C => dAC | .C, .A => dCA
    | .B, .C => dBC | .C, .B => dCB | _, _ => 0
  b s t :=
    if (s = {.A} ∧ t = {.B}) ∨ (s = {.B} ∧ t = {.A}) then bAB
    else if (s = {.A} ∧ t = {.C}) ∨ (s = {.C} ∧ t = {.A}) then bAC
    else if (s = {.B} ∧ t = {.C}) ∨ (s = {.C} ∧ t = {.B}) then bBC
    else if (s = {.A} ∧ t = {.B, .C}) ∨ (s = {.B, .C} ∧ t = {.A}) then bABC
    else if (s = {.B} ∧ t = {.A, .C}) ∨ (s = {.A, .C} ∧ t = {.B}) then bBAC
    else if (s = {.C} ∧ t = {.A, .B}) ∨ (s = {.A, .B} ∧ t = {.C}) then bCAB
    else 0

/-- Every `threeRegionRates` configuration satisfies between-region speciation symmetry. -/
theorem threeRegionRates_isSymmetric
    (wA wB wC eA eB eC dAB dBA dAC dCA dBC dCB bAB bAC bBC bABC bBAC bCAB : ℝ) :
    (threeRegionRates wA wB wC eA eB eC dAB dBA dAC dCA dBC dCB
      bAB bAC bBC bABC bBAC bCAB).IsSymmetric := by
  rw [GeoSSERates.isSymmetric_iff]; intro s t
  have hcomm : ∀ u v : Finset ThreeRegion,
      ((s = u ∧ t = v) ∨ (s = v ∧ t = u)) ↔ ((t = u ∧ s = v) ∨ (t = v ∧ s = u)) := by
    intro u v; tauto
  dsimp [threeRegionRates]; simp only [hcomm]

private lemma threeRegion_disjoint_nonempty_pos {bAB bAC bBC bABC bBAC bCAB : ℝ}
    (h1 : 0 < bAB) (h2 : 0 < bAC) (h3 : 0 < bBC) (h4 : 0 < bABC) (h5 : 0 < bBAC) (h6 : 0 < bCAB)
    {wA wB wC eA eB eC dAB dBA dAC dCA dBC dCB : ℝ} {s t : Finset ThreeRegion}
    (hs : s.Nonempty) (ht : t.Nonempty) (hst : Disjoint s t) :
    0 < (threeRegionRates wA wB wC eA eB eC dAB dBA dAC dCA dBC dCB
      bAB bAC bBC bABC bBAC bCAB).b s t := by
  rcases rangeState_threeRegion_cases ⟨s, hs⟩ with hs' | hs' | hs' | hs' | hs' | hs' | hs' <;>
    rcases rangeState_threeRegion_cases ⟨t, ht⟩ with ht' | ht' | ht' | ht' | ht' | ht' | ht'
  all_goals
    replace hs' := congr_arg Subtype.val hs'; replace ht' := congr_arg Subtype.val ht'
    simp only [range3A_val, range3B_val, range3C_val, range3AB_val, range3AC_val, range3BC_val,
      range3ABC_val] at hs' ht'; subst hs' ht'
    first | exact absurd hst (by decide) |
      simp +decide [threeRegionRates, h1, h2, h3, h4, h5, h6]

/-- Counterexample on `TwoRegion` with strictly positive symmetric rates and positive counts:
omitting $i \subseteq j$ in `literalExtinctionGainRate` yields $2 \neq 1$ on $\{A\}$. -/
theorem literalExtinctionGainRate_twoRegion_counterexample :
    let r := twoRegionRates 1 1 1 1 1 1 1
    let N : RangeState TwoRegion → ℝ := fun _ ↦ 1
    r.IsPositive ∧ r.IsSymmetric ∧ (∀ i : RangeState TwoRegion, 0 < N i) ∧
      literalExtinctionGainRate r N rangeA = (N rangeAB + N rangeB) * 1 ∧
      extinctionGainRate r N rangeA = N rangeAB * 1 ∧
      literalExtinctionGainRate r N rangeA ≠ extinctionGainRate r N rangeA := by
  dsimp only
  have hd : ({.B} \ {.A} : Finset TwoRegion) = {.B} := by decide
  have hlit : literalExtinctionGainRate (twoRegionRates 1 1 1 1 1 1 1) (fun _ ↦ 1) rangeA = 2 := by
    rw [literalExtinctionGainRate_apply, sum_rangeState_twoRegion]; simp +decide [hd]; norm_num
  have hrep : extinctionGainRate (twoRegionRates 1 1 1 1 1 1 1) (fun _ ↦ 1) rangeA = 1 := by
    rw [extinctionGainRate_twoRegion_rangeA]; norm_num
  refine ⟨by rw [twoRegionRates_isPositive_iff]; norm_num, twoRegionRates_isSymmetric ..,
    fun _ ↦ zero_lt_one, by linarith, by linarith, by linarith⟩

/-- Unit-rate 3-region GeoSSE parameter bundle with all active rates equal to $1$. -/
def unitThreeRegionRates : GeoSSERates ThreeRegion :=
  threeRegionRates 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1

/-- Counterexample on `ThreeRegion` with strictly positive symmetric rates and unit counts:
summing $\ell \in R \setminus \{k\}$ in `literalDispersalLossRate` double-counts internal dispersal
on $\{A, B\}$ ($4 \neq 2$) and violates total dispersal conservation ($12 \neq 18$). -/
theorem literalDispersalLossRate_threeRegion_counterexample :
    let r := unitThreeRegionRates
    let N : RangeState ThreeRegion → ℝ := fun _ ↦ 1
    r.IsPositive ∧ r.IsSymmetric ∧ (∀ i : RangeState ThreeRegion, 0 < N i) ∧
      literalDispersalLossRate r N range3AB ≠ dispersalLossRate r N range3AB ∧
      (∑ i : RangeState ThreeRegion, dispersalGainRate r N i) ≠
        ∑ i : RangeState ThreeRegion, literalDispersalLossRate r N i := by
  dsimp only
  have hpos : unitThreeRegionRates.IsPositive := by
    rw [GeoSSERates.isPositive_iff]
    refine ⟨fun r ↦ by cases r <;> norm_num [unitThreeRegionRates, threeRegionRates],
      fun r ↦ by cases r <;> norm_num [unitThreeRegionRates, threeRegionRates],
      fun k l hkl ↦ by cases k <;> cases l <;> simp_all [unitThreeRegionRates, threeRegionRates],
      fun s t hs ht hst ↦ threeRegion_disjoint_nonempty_pos
        zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one hs ht hst⟩
  have sAB : (Finset.univ \ range3AB.1 : Finset ThreeRegion) = {.C} := by decide
  have sAC : (Finset.univ \ range3AC.1 : Finset ThreeRegion) = {.B} := by decide
  have sBC : (Finset.univ \ range3BC.1 : Finset ThreeRegion) = {.A} := by decide
  refine ⟨hpos, threeRegionRates_isSymmetric .., fun _ ↦ zero_lt_one, ?_, ?_⟩
  · rw [dispersalLossRate_apply, sAB]
    simp +decide [literalDispersalLossRate_apply, unitThreeRegionRates, threeRegionRates]
  · rw [sum_dispersalGainRate_eq_sum_dispersalLossRate, sum_rangeState_threeRegion,
      sum_rangeState_threeRegion]
    have sA : (Finset.univ \ range3A.1 : Finset ThreeRegion) = {.B, .C} := by decide
    have sB : (Finset.univ \ range3B.1 : Finset ThreeRegion) = {.A, .C} := by decide
    have sC : (Finset.univ \ range3C.1 : Finset ThreeRegion) = {.A, .B} := by decide
    simp only [dispersalLossRate_apply, sA, sB, sC, sAB, sAC, sBC]
    simp +decide [literalDispersalLossRate_apply, unitThreeRegionRates, threeRegionRates]; norm_num

end DispersalConservationAndThreeRegion

section EulerMaruyamaAndThreeRegionExamples

/-- Single-step Euler–Maruyama discretization update
$X(t + \Delta t) = x + \mu \Delta t + \sigma \sqrt{\Delta t}\, U$ over time step $\Delta t \ge 0$.
-/
noncomputable def eulerMaruyamaStep (x μ σ dt u : ℝ) : ℝ :=
  x + μ * dt + σ * Real.sqrt dt * u

lemma eulerMaruyamaStep_def (x μ σ dt : ℝ) :
    eulerMaruyamaStep x μ σ dt = fun u ↦ x + μ * dt + σ * Real.sqrt dt * u := by rfl

@[simp]
lemma eulerMaruyamaStep_apply (x μ σ dt u : ℝ) :
    eulerMaruyamaStep x μ σ dt u = x + μ * dt + σ * Real.sqrt dt * u := by rfl

/-- Under standard Gaussian noise $\mathcal{N}(0, 1)$ and $\Delta t \ge 0$, the Euler–Maruyama step
has exact Gaussian distribution $\mathcal{N}(x + \mu \Delta t, \sigma^2 \Delta t)$. -/
theorem gaussianReal_map_eulerMaruyamaStep (x μ σ : ℝ) {dt : ℝ} (hdt : 0 ≤ dt) :
    (gaussianReal 0 1).map (eulerMaruyamaStep x μ σ dt) =
      gaussianReal (x + μ * dt) (.mk (σ ^ 2 * dt) (mul_nonneg (sq_nonneg σ) hdt)) := by
  have hcomp : eulerMaruyamaStep x μ σ dt =
      (fun y ↦ (x + μ * dt) + y) ∘ fun u ↦ (σ * Real.sqrt dt) * u := by ext u; simp [add_assoc]
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    gaussianReal_map_const_mul, gaussianReal_map_const_add]
  congr 1
  · ring
  · rw [← NNReal.coe_inj]; simp [mul_pow, Real.sq_sqrt hdt]

/-- Exact conditional expectation $\mathbb{E}[X(t + \Delta t)] = x + \mu \Delta t$ of the
Euler–Maruyama step under standard Gaussian noise for $\Delta t \ge 0$. -/
theorem integral_eulerMaruyamaStep_gaussianReal (x μ σ : ℝ) {dt : ℝ} (hdt : 0 ≤ dt) :
    ∫ u, eulerMaruyamaStep x μ σ dt u ∂(gaussianReal 0 1) = x + μ * dt := by
  have hmeas : AEMeasurable (eulerMaruyamaStep x μ σ dt) (gaussianReal 0 1) := by
    rw [eulerMaruyamaStep_def]; fun_prop
  have h := integral_map hmeas (f := fun y : ℝ ↦ y) (by fun_prop)
  rw [gaussianReal_map_eulerMaruyamaStep x μ σ hdt, integral_id_gaussianReal] at h
  exact h.symm

/-- Exact conditional variance $\mathrm{Var}[X(t + \Delta t)] = \sigma^2 \Delta t$ of the
Euler–Maruyama step under standard Gaussian noise for $\Delta t \ge 0$. -/
theorem variance_eulerMaruyamaStep_gaussianReal (x μ σ : ℝ) {dt : ℝ} (hdt : 0 ≤ dt) :
    variance (eulerMaruyamaStep x μ σ dt) (gaussianReal 0 1) = σ ^ 2 * dt := by
  have hmeas : AEMeasurable (eulerMaruyamaStep x μ σ dt) (gaussianReal 0 1) := by
    rw [eulerMaruyamaStep_def]; fun_prop
  have h := variance_map (μ := gaussianReal 0 1) (X := fun y : ℝ ↦ y)
    (Y := eulerMaruyamaStep x μ σ dt) aemeasurable_id hmeas
  rw [gaussianReal_map_eulerMaruyamaStep x μ σ hdt, variance_fun_id_gaussianReal] at h
  exact h.symm

/-- Three-region GeoSSE parameters with only within-region and between-region speciation active. -/
noncomputable def example1WrBeRates : GeoSSERates ThreeRegion :=
  threeRegionRates 0.03 0.03 0.03 0 0 0 0 0 0 0 0 0 0.08 0.10 0.06 0.04 0.12 0.06

/-- Three-region GeoSSE parameters with only within-region speciation and dispersal active. -/
noncomputable def example2WrDiRates : GeoSSERates ThreeRegion :=
  threeRegionRates 0.03 0.03 0.03 0 0 0 0.03 0.03 0.04 0.04 0.05 0.05 0 0 0 0 0 0

/-- Three-region GeoSSE parameters with only within-region speciation and local extinction active.
-/
noncomputable def example3WrExtRates : GeoSSERates ThreeRegion :=
  threeRegionRates 0.03 0.03 0.03 0.01 0.02 0.025 0 0 0 0 0 0 0 0 0 0 0 0

/-- Three-region GeoSSE parameters with all four evolutionary event channels active. -/
noncomputable def example4AllRates : GeoSSERates ThreeRegion :=
  threeRegionRates 0.09 0.06 0.07 0.002 0.003 0.001 0.006 0.006 0.003 0.003 0.001 0.001
    0.04 0.04 0.04 0.04 0.04 0.04

private lemma geosseCountMean_threeRegion_range3ABC
    (wA wB wC eA eB eC dAB dBA dAC dCA dBC dCB bAB bAC bBC bABC bBAC bCAB : ℝ)
    (N : RangeState ThreeRegion → ℝ) :
    geosseCountMean (threeRegionRates wA wB wC eA eB eC dAB dBA dAC dCA dBC dCB
      bAB bAC bBC bABC bBAC bCAB) N range3ABC =
      N range3AB * (dAC + dBC) + N range3AC * (dAB + dCB) + N range3BC * (dBA + dCA) -
        N range3ABC * (bABC + bBAC + bCAB + eA + eB + eC) := by
  let r := threeRegionRates wA wB wC eA eB eC dAB dBA dAC dCA dBC dCB bAB bAC bBC bABC bBAC bCAB
  change geosseCountMean r N range3ABC = _
  rw [geosseCountMean_apply, geosseGainRate_apply, geosseLossRate_apply,
    withinSpecGainRate_apply, dispersalGainRate_eq_sum, betweenSpecGainRate_apply,
    extinctionGainRate_apply, withinSpecLossRate_apply, dispersalLossRate_apply,
    betweenSpecLossRate_apply, extinctionLossRate_apply]
  simp +decide [sum_rangeState_threeRegion, r, threeRegionRates]; ring

/-- Active/vanishing channels and negative $\{A, B, C\}$ drift for `example1WrBeRates`. -/
theorem example1WrBeRates_spec (N : RangeState ThreeRegion → ℝ) :
    example1WrBeRates.IsSymmetric ∧
      (∀ i, dispersalGainRate example1WrBeRates N i = 0 ∧
        dispersalLossRate example1WrBeRates N i = 0 ∧
        extinctionGainRate example1WrBeRates N i = 0 ∧
        extinctionLossRate example1WrBeRates N i = 0) ∧
      (∀ r, 0 < example1WrBeRates.w r) ∧
      (∀ s t : Finset ThreeRegion, s.Nonempty → t.Nonempty → Disjoint s t →
        0 < example1WrBeRates.b s t) ∧
      geosseCountMean example1WrBeRates N range3ABC = -(11 / 50 : ℝ) * N range3ABC ∧
      (0 < N range3ABC → geosseCountMean example1WrBeRates N range3ABC < 0) := by
  have hd0 : ∀ k l, example1WrBeRates.d k l = 0 := fun k l ↦ by cases k <;> cases l <;> rfl
  have he0 : ∀ l, example1WrBeRates.e l = 0 := fun l ↦ by cases l <;> rfl
  have hmean : geosseCountMean example1WrBeRates N range3ABC = -(11 / 50 : ℝ) * N range3ABC := by
    rw [example1WrBeRates, geosseCountMean_threeRegion_range3ABC]; norm_num; ring
  refine ⟨threeRegionRates_isSymmetric .., fun i ↦ by
      simp [dispersalGainRate_apply, dispersalLossRate_apply, extinctionGainRate_apply,
        extinctionLossRate_apply, hd0, he0],
    fun r ↦ by cases r <;> norm_num [example1WrBeRates, threeRegionRates],
    fun s t hs ht hst ↦ threeRegion_disjoint_nonempty_pos
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hs ht hst,
    hmean, fun hpos ↦ by rw [hmean]; linarith⟩

/-- Active/vanishing channels and positive $\{A, B, C\}$ drift for `example2WrDiRates`. -/
theorem example2WrDiRates_spec (N : RangeState ThreeRegion → ℝ) :
    example2WrDiRates.IsSymmetric ∧
      (∀ i, betweenSpecGainRate example2WrDiRates N i = 0 ∧
        betweenSpecLossRate example2WrDiRates N i = 0 ∧
        extinctionGainRate example2WrDiRates N i = 0 ∧
        extinctionLossRate example2WrDiRates N i = 0) ∧
      (∀ r, 0 < example2WrDiRates.w r) ∧ (∀ k l, k ≠ l → 0 < example2WrDiRates.d k l) ∧
      geosseCountMean example2WrDiRates N range3ABC =
        (9 / 100 : ℝ) * N range3AB + (8 / 100 : ℝ) * N range3AC + (7 / 100 : ℝ) * N range3BC ∧
      (0 ≤ N range3AB → 0 ≤ N range3AC → 0 ≤ N range3BC →
        0 < N range3AB + N range3AC + N range3BC →
        0 < geosseCountMean example2WrDiRates N range3ABC) := by
  have hb0 : ∀ s t, example2WrDiRates.b s t = 0 := fun s t ↦ by
    dsimp [example2WrDiRates, threeRegionRates]; repeat split_ifs <;> rfl
  have he0 : ∀ l, example2WrDiRates.e l = 0 := fun l ↦ by cases l <;> rfl
  have hmean : geosseCountMean example2WrDiRates N range3ABC =
      (9 / 100 : ℝ) * N range3AB + (8 / 100 : ℝ) * N range3AC + (7 / 100 : ℝ) * N range3BC := by
    rw [example2WrDiRates, geosseCountMean_threeRegion_range3ABC]; norm_num; ring
  refine ⟨threeRegionRates_isSymmetric .., fun i ↦ by
      simp [betweenSpecGainRate_apply, betweenSpecLossRate_apply, extinctionGainRate_apply,
        extinctionLossRate_apply, hb0, he0],
    fun r ↦ by cases r <;> norm_num [example2WrDiRates, threeRegionRates],
    fun k l hkl ↦ by cases k <;> cases l <;> simp_all [example2WrDiRates, threeRegionRates] <;>
      norm_num,
    hmean, fun h1 h2 h3 hsum ↦ by rw [hmean]; linarith⟩

/-- Active/vanishing channels and negative $\{A, B, C\}$ drift for `example3WrExtRates`. -/
theorem example3WrExtRates_spec (N : RangeState ThreeRegion → ℝ) :
    example3WrExtRates.IsSymmetric ∧
      (∀ i, dispersalGainRate example3WrExtRates N i = 0 ∧
        dispersalLossRate example3WrExtRates N i = 0 ∧
        betweenSpecGainRate example3WrExtRates N i = 0 ∧
        betweenSpecLossRate example3WrExtRates N i = 0) ∧
      (∀ r, 0 < example3WrExtRates.w r) ∧ (∀ r, 0 < example3WrExtRates.e r) ∧
      geosseCountMean example3WrExtRates N range3ABC = -(11 / 200 : ℝ) * N range3ABC ∧
      (0 < N range3ABC → geosseCountMean example3WrExtRates N range3ABC < 0) := by
  have hd0 : ∀ k l, example3WrExtRates.d k l = 0 := fun k l ↦ by cases k <;> cases l <;> rfl
  have hb0 : ∀ s t, example3WrExtRates.b s t = 0 := fun s t ↦ by
    dsimp [example3WrExtRates, threeRegionRates]; repeat split_ifs <;> rfl
  have hmean : geosseCountMean example3WrExtRates N range3ABC = -(11 / 200 : ℝ) * N range3ABC := by
    rw [example3WrExtRates, geosseCountMean_threeRegion_range3ABC]; norm_num; ring
  refine ⟨threeRegionRates_isSymmetric .., fun i ↦ by
      simp [dispersalGainRate_apply, dispersalLossRate_apply, betweenSpecGainRate_apply,
        betweenSpecLossRate_apply, hd0, hb0],
    fun r ↦ by cases r <;> norm_num [example3WrExtRates, threeRegionRates],
    fun r ↦ by cases r <;> norm_num [example3WrExtRates, threeRegionRates],
    hmean, fun hpos ↦ by rw [hmean]; linarith⟩

/-- Strict positivity across all four event channels and negative $\{A, B, C\}$ net flux for
`example4AllRates`. -/
theorem example4AllRates_spec (N : RangeState ThreeRegion → ℝ) :
    example4AllRates.IsSymmetric ∧ example4AllRates.IsPositive ∧
      geosseCountMean example4AllRates N range3ABC =
        (1 / 250 : ℝ) * N range3AB + (7 / 1000 : ℝ) * N range3AC +
          (9 / 1000 : ℝ) * N range3BC - (63 / 500 : ℝ) * N range3ABC ∧
      totalFlux example4AllRates range3ABC = -(53 / 500 : ℝ) ∧
      totalFlux example4AllRates range3ABC < 0 := by
  have hpos : example4AllRates.IsPositive := by
    rw [GeoSSERates.isPositive_iff]
    refine ⟨fun r ↦ by cases r <;> norm_num [example4AllRates, threeRegionRates],
      fun r ↦ by cases r <;> norm_num [example4AllRates, threeRegionRates],
      fun k l hkl ↦ by cases k <;> cases l <;> simp_all [example4AllRates, threeRegionRates] <;>
        norm_num,
      fun s t hs ht hst ↦ threeRegion_disjoint_nonempty_pos
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hs ht hst⟩
  have hmean : geosseCountMean example4AllRates N range3ABC =
      (1 / 250 : ℝ) * N range3AB + (7 / 1000 : ℝ) * N range3AC +
        (9 / 1000 : ℝ) * N range3BC - (63 / 500 : ℝ) * N range3ABC := by
    rw [example4AllRates, geosseCountMean_threeRegion_range3ABC]; norm_num; ring
  have hflux : totalFlux example4AllRates range3ABC = -(53 / 500 : ℝ) := by
    rw [totalFlux_apply, ← geosseCountMean_apply, example4AllRates,
      geosseCountMean_threeRegion_range3ABC]; norm_num
  exact ⟨threeRegionRates_isSymmetric .., hpos, hmean, hflux, by rw [hflux]; norm_num⟩

end EulerMaruyamaAndThreeRegionExamples

section SingleEventAndTable2

/-- Single-event discrete reaction transition $N \to N'$ of an $n$-region GeoSSE branching process
(MASTER reaction equations). -/
inductive GeoSSESingleEvent {R : Type*} [DecidableEq R] (N N' : RangeState R → ℕ) : Prop
  /-- Within-region speciation in region $\ell \in j$ from an occupied range $j$. -/
  | withinSpec (j : RangeState R) (l : R) (hl : l ∈ j.1) (hN : 0 < N j)
      (hN' : N' = N + Pi.single ⟨{l}, Finset.singleton_nonempty l⟩ 1)
  /-- Complete extinction of an endemic species with singleton range $\{\ell\}$. -/
  | endemicExtinction (l : R) (hN : 0 < N ⟨{l}, Finset.singleton_nonempty l⟩)
      (hN' : N' = Function.update N ⟨{l}, Finset.singleton_nonempty l⟩
        (N ⟨{l}, Finset.singleton_nonempty l⟩ - 1))
  /-- Local extinction in region $\ell \in j$ of a widespread species. -/
  | localExtinction (j : RangeState R) (l : R) (hl : l ∈ j.1) (hne : (j.1.erase l).Nonempty)
      (hN : 0 < N j)
      (hN' : N' = Function.update N j (N j - 1) + Pi.single ⟨j.1.erase l, hne⟩ 1)
  /-- Between-region cladogenetic speciation splitting $j = s_1 \sqcup s_2$. -/
  | betweenSpec (j : RangeState R) (s₁ s₂ : Finset R) (hs₁ : s₁.Nonempty) (hs₂ : s₂.Nonempty)
      (hdisj : Disjoint s₁ s₂) (hunion : s₁ ∪ s₂ = j.1) (hN : 0 < N j)
      (hN' : N' = Function.update N j (N j - 1) + Pi.single ⟨s₁, hs₁⟩ 1 + Pi.single ⟨s₂, hs₂⟩ 1)
  /-- Range dispersal from region $k \in j$ to a new region $\ell \notin j$. -/
  | dispersal (j : RangeState R) (k l : R) (hk : k ∈ j.1) (hl : l ∉ j.1) (hN : 0 < N j)
      (hN' : N' = Function.update N j (N j - 1) +
        Pi.single ⟨insert l j.1, ⟨l, Finset.mem_insert_self l j.1⟩⟩ 1)

/-- Integer count step-difference vector $\Delta N_i = N'_i - N_i$ across geographic ranges. -/
def stepDiff {R : Type*} (N N' : RangeState R → ℕ) (i : RangeState R) : ℤ :=
  (N' i : ℤ) - (N i : ℤ)

lemma stepDiff_def {R : Type*} (N N' : RangeState R → ℕ) :
    stepDiff N N' = fun i ↦ (N' i : ℤ) - (N i : ℤ) := by rfl

@[simp]
lemma stepDiff_apply {R : Type*} (N N' : RangeState R → ℕ) (i : RangeState R) :
    stepDiff N N' i = (N' i : ℤ) - (N i : ℤ) := by rfl

/-- Admissible single-step integer difference vectors $d = N(t + \Delta t) - N(t)$ for a 3-region
GeoSSE trajectory from count vector $N$. -/
def IsTable2AllowedDiff (N : RangeState ThreeRegion → ℕ) (d : RangeState ThreeRegion → ℤ) : Prop :=
  ((N range3A ≠ 0 ∨ N range3AB ≠ 0 ∨ N range3AC ≠ 0 ∨ N range3ABC ≠ 0) ∧
      d = Pi.single range3A 1) ∨
  ((N range3B ≠ 0 ∨ N range3AB ≠ 0 ∨ N range3BC ≠ 0 ∨ N range3ABC ≠ 0) ∧
      d = Pi.single range3B 1) ∨
  ((N range3C ≠ 0 ∨ N range3AC ≠ 0 ∨ N range3BC ≠ 0 ∨ N range3ABC ≠ 0) ∧
      d = Pi.single range3C 1) ∨
  d = -Pi.single range3A 1 ∨ d = -Pi.single range3B 1 ∨ d = -Pi.single range3C 1 ∨
  d = Pi.single range3A 1 - Pi.single range3AB 1 ∨
  d = Pi.single range3A 1 - Pi.single range3AC 1 ∨
  d = Pi.single range3B 1 - Pi.single range3AB 1 ∨
  d = Pi.single range3B 1 - Pi.single range3BC 1 ∨
  d = Pi.single range3C 1 - Pi.single range3AC 1 ∨
  d = Pi.single range3C 1 - Pi.single range3BC 1 ∨
  d = Pi.single range3AB 1 - Pi.single range3ABC 1 ∨
  d = Pi.single range3AC 1 - Pi.single range3ABC 1 ∨
  d = Pi.single range3BC 1 - Pi.single range3ABC 1 ∨
  d = Pi.single range3A 1 + Pi.single range3B 1 - Pi.single range3AB 1 ∨
  d = Pi.single range3A 1 + Pi.single range3C 1 - Pi.single range3AC 1 ∨
  d = Pi.single range3B 1 + Pi.single range3C 1 - Pi.single range3BC 1 ∨
  d = Pi.single range3A 1 + Pi.single range3BC 1 - Pi.single range3ABC 1 ∨
  d = Pi.single range3B 1 + Pi.single range3AC 1 - Pi.single range3ABC 1 ∨
  d = Pi.single range3C 1 + Pi.single range3AB 1 - Pi.single range3ABC 1 ∨
  d = Pi.single range3AB 1 - Pi.single range3A 1 ∨
  d = Pi.single range3AC 1 - Pi.single range3A 1 ∨
  d = Pi.single range3AB 1 - Pi.single range3B 1 ∨
  d = Pi.single range3BC 1 - Pi.single range3B 1 ∨
  d = Pi.single range3AC 1 - Pi.single range3C 1 ∨
  d = Pi.single range3BC 1 - Pi.single range3C 1 ∨
  d = Pi.single range3ABC 1 - Pi.single range3AB 1 ∨
  d = Pi.single range3ABC 1 - Pi.single range3AC 1 ∨
  d = Pi.single range3ABC 1 - Pi.single range3BC 1

private lemma stepDiff_add_single {R : Type*} [DecidableEq R] (N : RangeState R → ℕ)
    (j : RangeState R) : stepDiff N (N + Pi.single j 1) = Pi.single j 1 := by
  ext i; by_cases h : i = j <;> simp [h]

private lemma stepDiff_update_pred {R : Type*} [DecidableEq R] {N : RangeState R → ℕ}
    {j : RangeState R} (hN : 0 < N j) :
    stepDiff N (Function.update N j (N j - 1)) = -Pi.single j 1 := by
  ext i; by_cases h : i = j
  · subst h; simp; omega
  · simp [h]

private lemma stepDiff_update_pred_add_single {R : Type*} [DecidableEq R] {N : RangeState R → ℕ}
    {j s : RangeState R} (hN : 0 < N j) :
    stepDiff N (Function.update N j (N j - 1) + Pi.single s 1) =
      Pi.single s 1 - Pi.single j 1 := by
  ext i
  rcases eq_or_ne i j with rfl | hj <;> rcases eq_or_ne i s with rfl | hs
  · simp; omega
  · simp [hs]; omega
  · simp [hj]
  · simp [hj, hs]

private lemma stepDiff_update_pred_add_two {R : Type*} [DecidableEq R] {N : RangeState R → ℕ}
    {j s₁ s₂ : RangeState R} (hN : 0 < N j) :
    stepDiff N (Function.update N j (N j - 1) + Pi.single s₁ 1 + Pi.single s₂ 1) =
      Pi.single s₁ 1 + Pi.single s₂ 1 - Pi.single j 1 := by
  ext i
  rcases eq_or_ne i j with rfl | hj <;> rcases eq_or_ne i s₁ with rfl | h1 <;>
    rcases eq_or_ne i s₂ with rfl | h2
  · simp; omega
  · simp [h2]; omega
  · simp [h1]; omega
  · simp [h1, h2]; omega
  · simp [hj]; omega
  · simp [hj, h2]
  · simp [hj, h1]
  · simp [hj, h1, h2]

private def insertRange (j : RangeState ThreeRegion) (l : ThreeRegion) : RangeState ThreeRegion :=
  ⟨insert l j.1, ⟨l, Finset.mem_insert_self l j.1⟩⟩

/-- Every discrete 3-region GeoSSE single-event reaction $N \to N'$ produces an admissible step
difference under `IsTable2AllowedDiff`. -/
theorem isTable2AllowedDiff_stepDiff_of_singleEvent {N N' : RangeState ThreeRegion → ℕ}
    (h : GeoSSESingleEvent N N') : IsTable2AllowedDiff N (stepDiff N N') := by
  have hsA : (⟨{.A}, Finset.singleton_nonempty _⟩ : RangeState ThreeRegion) = range3A := rfl
  have hsB : (⟨{.B}, Finset.singleton_nonempty _⟩ : RangeState ThreeRegion) = range3B := rfl
  have hsC : (⟨{.C}, Finset.singleton_nonempty _⟩ : RangeState ThreeRegion) = range3C := rfl
  rcases h with ⟨j, l, hl, hN, rfl⟩ | ⟨l, hN, rfl⟩ | ⟨j, l, hl, hne, hN, rfl⟩ |
    ⟨j, s₁, s₂, hs₁, hs₂, hdisj, hunion, hN, rfl⟩ | ⟨j, k, l, hk, hl, hN, rfl⟩
  · rw [stepDiff_add_single]; have hne0 : N j ≠ 0 := Nat.ne_of_gt hN
    rcases rangeState_threeRegion_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      cases l <;>
      first
      | exact absurd hl (by decide)
      | (rw [hsA]; exact Or.inl ⟨by tauto, rfl⟩)
      | (rw [hsB]; exact Or.inr (Or.inl ⟨by tauto, rfl⟩))
      | (rw [hsC]; exact Or.inr (Or.inr (Or.inl ⟨by tauto, rfl⟩)))
  · rw [stepDiff_update_pred hN]; cases l
    · rw [hsA]; simp only [IsTable2AllowedDiff, true_or, or_true]
    · rw [hsB]; simp only [IsTable2AllowedDiff, true_or, or_true]
    · rw [hsC]; simp only [IsTable2AllowedDiff, true_or, or_true]
  · rw [stepDiff_update_pred_add_single hN]
    rcases rangeState_threeRegion_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      cases l
    all_goals
      first
      | exact absurd hl (by decide)
      | exact absurd hne (by decide)
      | (have heq : (⟨_, hne⟩ : RangeState ThreeRegion) = range3A := Subtype.ext (by dsimp; decide)
         rw [heq]; simp only [IsTable2AllowedDiff, true_or, or_true])
      | (have heq : (⟨_, hne⟩ : RangeState ThreeRegion) = range3B := Subtype.ext (by dsimp; decide)
         rw [heq]; simp only [IsTable2AllowedDiff, true_or, or_true])
      | (have heq : (⟨_, hne⟩ : RangeState ThreeRegion) = range3C := Subtype.ext (by dsimp; decide)
         rw [heq]; simp only [IsTable2AllowedDiff, true_or, or_true])
      | (have heq : (⟨_, hne⟩ : RangeState ThreeRegion) = range3AB := Subtype.ext (by dsimp; decide)
         rw [heq]; simp only [IsTable2AllowedDiff, true_or, or_true])
      | (have heq : (⟨_, hne⟩ : RangeState ThreeRegion) = range3AC := Subtype.ext (by dsimp; decide)
         rw [heq]; simp only [IsTable2AllowedDiff, true_or, or_true])
      | (have heq : (⟨_, hne⟩ : RangeState ThreeRegion) = range3BC := Subtype.ext (by dsimp; decide)
         rw [heq]; simp only [IsTable2AllowedDiff, true_or, or_true])
  · rw [stepDiff_update_pred_add_two hN]
    rcases rangeState_threeRegion_cases ⟨s₁, hs₁⟩ with h1 | h1 | h1 | h1 | h1 | h1 | h1 <;>
      rcases rangeState_threeRegion_cases ⟨s₂, hs₂⟩ with h2 | h2 | h2 | h2 | h2 | h2 | h2
    all_goals
      have hv1 := congr_arg Subtype.val h1; have hv2 := congr_arg Subtype.val h2
      simp only [range3A_val, range3B_val, range3C_val, range3AB_val, range3AC_val, range3BC_val,
        range3ABC_val] at hv1 hv2; subst hv1 hv2
      first
      | exact absurd hdisj (by decide)
      | (rw [h1, h2]
         first
         | (have hj' : j = range3AB := Subtype.ext (hunion.symm.trans (by decide)); rw [hj']
            try rw [add_comm (Pi.single range3B 1) (Pi.single range3A 1)]
            simp only [IsTable2AllowedDiff, true_or, or_true])
         | (have hj' : j = range3AC := Subtype.ext (hunion.symm.trans (by decide)); rw [hj']
            try rw [add_comm (Pi.single range3C 1) (Pi.single range3A 1)]
            simp only [IsTable2AllowedDiff, true_or, or_true])
         | (have hj' : j = range3BC := Subtype.ext (hunion.symm.trans (by decide)); rw [hj']
            try rw [add_comm (Pi.single range3C 1) (Pi.single range3B 1)]
            simp only [IsTable2AllowedDiff, true_or, or_true])
         | (have hj' : j = range3ABC := Subtype.ext (hunion.symm.trans (by decide)); rw [hj']
            try rw [add_comm (Pi.single range3BC 1) (Pi.single range3A 1)]
            try rw [add_comm (Pi.single range3AC 1) (Pi.single range3B 1)]
            try rw [add_comm (Pi.single range3AB 1) (Pi.single range3C 1)]
            simp only [IsTable2AllowedDiff, true_or, or_true]))
  · change IsTable2AllowedDiff N
      (stepDiff N (Function.update N j (N j - 1) + Pi.single (insertRange j l) 1))
    rw [stepDiff_update_pred_add_single hN]
    rcases rangeState_threeRegion_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      cases k <;>
      (first
       | exact absurd hk (by decide)
       | (cases l <;>
          first
          | exact absurd hl (by decide)
          | (rw [congr_arg (Pi.single · (1 : ℤ)) (show insertRange _ _ = range3AB by decide)]
             simp only [IsTable2AllowedDiff, true_or, or_true])
          | (rw [congr_arg (Pi.single · (1 : ℤ)) (show insertRange _ _ = range3AC by decide)]
             simp only [IsTable2AllowedDiff, true_or, or_true])
          | (rw [congr_arg (Pi.single · (1 : ℤ)) (show insertRange _ _ = range3BC by decide)]
             simp only [IsTable2AllowedDiff, true_or, or_true])
          | (rw [congr_arg (Pi.single · (1 : ℤ)) (show insertRange _ _ = range3ABC by decide)]
             simp only [IsTable2AllowedDiff, true_or, or_true])))

/-- Starting from a single species in $\{A, B\}$ (`N₀ = Pi.single range3AB 1`), the jump to
`N₁ = Pi.single range3AB 1 + Pi.single range3C 1` is rejected by `IsTable2AllowedDiff`. -/
theorem ex_bias_small_not_table2_allowed :
    ¬ IsTable2AllowedDiff (Pi.single range3AB 1)
        (stepDiff (Pi.single range3AB 1) (Pi.single range3AB 1 + Pi.single range3C 1)) := by
  rw [stepDiff_add_single]; intro h
  have val_ne : ∀ f : RangeState ThreeRegion → ℤ, Pi.single range3C (1 : ℤ) = f →
      f range3A = 0 ∧ f range3B = 0 ∧ f range3C = 1 ∧ f range3AB = 0 ∧
        f range3AC = 0 ∧ f range3BC = 0 ∧ f range3ABC = 0 := by rintro _ rfl; decide
  dsimp [IsTable2AllowedDiff] at h
  rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨hocc, _⟩ |
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h
  · exact absurd (val_ne _ h).1 (by decide)
  · exact absurd (val_ne _ h).2.1 (by decide)
  · exact absurd hocc (by decide)
  all_goals have hv := val_ne _ h; revert hv; decide

/-- Starting from a single species in $\{A, B\}$ (`N₀ = Pi.single range3AB 1`), the state
`N₁ = Pi.single range3AB 1 + Pi.single range3C 1` cannot be reached by any single GeoSSE event. -/
theorem ex_bias_small_not_single_event :
    ¬ GeoSSESingleEvent (Pi.single range3AB 1) (Pi.single range3AB 1 + Pi.single range3C 1) :=
  fun h ↦ ex_bias_small_not_table2_allowed (isTable2AllowedDiff_stepDiff_of_singleEvent h)

/-- Verbatim Table 2 admissibility predicate for 3-region GeoSSE step-difference vectors
$d = N(t + \Delta t) - N(t)$, where rows 1–3 require all other range counts $N_j(t)$
($j \neq \{r\}$) to vanish and rows 4–6 include $N_{\{A,B,C\}} = 0$ alongside
$N_{\{A,B,C\}} \neq 0$ in row 7. -/
def IsLiteralTable2AllowedDiff (N : RangeState ThreeRegion → ℕ)
    (d : RangeState ThreeRegion → ℤ) : Prop :=
  ((N range3A ≠ 0 ∧ ∀ j ≠ range3A, N j = 0) ∧ d = Pi.single range3A 1) ∨
  ((N range3B ≠ 0 ∧ ∀ j ≠ range3B, N j = 0) ∧ d = Pi.single range3B 1) ∨
  ((N range3C ≠ 0 ∧ ∀ j ≠ range3C, N j = 0) ∧ d = Pi.single range3C 1) ∨
  ((N range3AB ≠ 0 ∧ N range3ABC = 0) ∧
      (d = Pi.single range3A 1 ∨ d = Pi.single range3B 1)) ∨
  ((N range3AC ≠ 0 ∧ N range3ABC = 0) ∧
      (d = Pi.single range3A 1 ∨ d = Pi.single range3C 1)) ∨
  ((N range3BC ≠ 0 ∧ N range3ABC = 0) ∧
      (d = Pi.single range3B 1 ∨ d = Pi.single range3C 1)) ∨
  (N range3ABC ≠ 0 ∧
      (d = Pi.single range3A 1 ∨ d = Pi.single range3B 1 ∨ d = Pi.single range3C 1)) ∨
  d = -Pi.single range3A 1 ∨ d = -Pi.single range3B 1 ∨ d = -Pi.single range3C 1 ∨
  d = Pi.single range3A 1 - Pi.single range3AB 1 ∨
  d = Pi.single range3A 1 - Pi.single range3AC 1 ∨
  d = Pi.single range3B 1 - Pi.single range3AB 1 ∨
  d = Pi.single range3B 1 - Pi.single range3BC 1 ∨
  d = Pi.single range3C 1 - Pi.single range3AC 1 ∨
  d = Pi.single range3C 1 - Pi.single range3BC 1 ∨
  d = Pi.single range3AB 1 - Pi.single range3ABC 1 ∨
  d = Pi.single range3AC 1 - Pi.single range3ABC 1 ∨
  d = Pi.single range3BC 1 - Pi.single range3ABC 1 ∨
  d = Pi.single range3A 1 + Pi.single range3B 1 - Pi.single range3AB 1 ∨
  d = Pi.single range3A 1 + Pi.single range3C 1 - Pi.single range3AC 1 ∨
  d = Pi.single range3B 1 + Pi.single range3C 1 - Pi.single range3BC 1 ∨
  d = Pi.single range3A 1 + Pi.single range3BC 1 - Pi.single range3ABC 1 ∨
  d = Pi.single range3B 1 + Pi.single range3AC 1 - Pi.single range3ABC 1 ∨
  d = Pi.single range3C 1 + Pi.single range3AB 1 - Pi.single range3ABC 1 ∨
  d = Pi.single range3AB 1 - Pi.single range3A 1 ∨
  d = Pi.single range3AC 1 - Pi.single range3A 1 ∨
  d = Pi.single range3AB 1 - Pi.single range3B 1 ∨
  d = Pi.single range3BC 1 - Pi.single range3B 1 ∨
  d = Pi.single range3AC 1 - Pi.single range3C 1 ∨
  d = Pi.single range3BC 1 - Pi.single range3C 1 ∨
  d = Pi.single range3ABC 1 - Pi.single range3AB 1 ∨
  d = Pi.single range3ABC 1 - Pi.single range3AC 1 ∨
  d = Pi.single range3ABC 1 - Pi.single range3BC 1

/-- Every step difference accepted by literal Table 2 (`IsLiteralTable2AllowedDiff`) is accepted by
the general single-event condition `IsTable2AllowedDiff`. -/
theorem isLiteralTable2AllowedDiff_imp_isTable2AllowedDiff {N : RangeState ThreeRegion → ℕ}
    {d : RangeState ThreeRegion → ℤ} (h : IsLiteralTable2AllowedDiff N d) :
    IsTable2AllowedDiff N d := by
  dsimp [IsLiteralTable2AllowedDiff, IsTable2AllowedDiff] at h ⊢
  rcases h with ⟨⟨hA, _⟩, hd⟩ | ⟨⟨hB, _⟩, hd⟩ | ⟨⟨hC, _⟩, hd⟩ |
    ⟨⟨hAB, _⟩, hd | hd⟩ | ⟨⟨hAC, _⟩, hd | hd⟩ | ⟨⟨hBC, _⟩, hd | hd⟩ |
    ⟨hABC, hd | hd | hd⟩ | hrest
  · exact Or.inl ⟨Or.inl hA, hd⟩
  · exact Or.inr (Or.inl ⟨Or.inl hB, hd⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨Or.inl hC, hd⟩))
  · exact Or.inl ⟨Or.inr (Or.inl hAB), hd⟩
  · exact Or.inr (Or.inl ⟨Or.inr (Or.inl hAB), hd⟩)
  · exact Or.inl ⟨Or.inr (Or.inr (Or.inl hAC)), hd⟩
  · exact Or.inr (Or.inr (Or.inl ⟨Or.inr (Or.inl hAC), hd⟩))
  · exact Or.inr (Or.inl ⟨Or.inr (Or.inr (Or.inl hBC)), hd⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨Or.inr (Or.inr (Or.inl hBC)), hd⟩))
  · exact Or.inl ⟨Or.inr (Or.inr (Or.inr hABC)), hd⟩
  · exact Or.inr (Or.inl ⟨Or.inr (Or.inr (Or.inr hABC)), hd⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨Or.inr (Or.inr (Or.inr hABC)), hd⟩))
  · exact Or.inr (Or.inr (Or.inr hrest))

private lemma eq_zero_of_sum_le_one_of_ne_zero {N : RangeState ThreeRegion → ℕ}
    (hsum : (∑ i : RangeState ThreeRegion, N i) ≤ 1) {i j : RangeState ThreeRegion}
    (hi : N i ≠ 0) (hij : j ≠ i) : N j = 0 := by
  rw [sum_rangeState_threeRegion] at hsum
  rcases rangeState_threeRegion_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases rangeState_threeRegion_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact absurd rfl hij | omega

/-- On states with at most one species in total ($\sum_{i \in S} N_i \le 1$, including the initial
single-species state at $t = 0$), literal Table 2 (`IsLiteralTable2AllowedDiff`) is equivalent to
`IsTable2AllowedDiff`. -/
theorem isLiteralTable2AllowedDiff_iff_of_sum_le_one {N : RangeState ThreeRegion → ℕ}
    (hsum : (∑ i : RangeState ThreeRegion, N i) ≤ 1) (d : RangeState ThreeRegion → ℤ) :
    IsLiteralTable2AllowedDiff N d ↔ IsTable2AllowedDiff N d := by
  refine ⟨isLiteralTable2AllowedDiff_imp_isTable2AllowedDiff, fun h ↦ ?_⟩
  dsimp [IsTable2AllowedDiff, IsLiteralTable2AllowedDiff] at h ⊢
  rcases h with ⟨hocc, hd⟩ | ⟨hocc, hd⟩ | ⟨hocc, hd⟩ | hrest
  · by_cases hABC : N range3ABC = 0
    · rcases hocc with hA | hAB | hAC | hABC'
      · exact Or.inl ⟨⟨hA, fun j hj ↦ eq_zero_of_sum_le_one_of_ne_zero hsum hA hj⟩, hd⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨hAB, hABC⟩, Or.inl hd⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨hAC, hABC⟩, Or.inl hd⟩))))
      · exact absurd hABC hABC'
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hABC, Or.inl hd⟩))))))
  · by_cases hABC : N range3ABC = 0
    · rcases hocc with hB | hAB | hBC | hABC'
      · exact Or.inr (Or.inl ⟨⟨hB, fun j hj ↦ eq_zero_of_sum_le_one_of_ne_zero hsum hB hj⟩, hd⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨hAB, hABC⟩, Or.inr hd⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨hBC, hABC⟩, Or.inl hd⟩)))))
      · exact absurd hABC hABC'
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨hABC, Or.inr (Or.inl hd)⟩))))))
  · by_cases hABC : N range3ABC = 0
    · rcases hocc with hC | hAC | hBC | hABC'
      · exact Or.inr (Or.inr (Or.inl
          ⟨⟨hC, fun j hj ↦ eq_zero_of_sum_le_one_of_ne_zero hsum hC hj⟩, hd⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨hAC, hABC⟩, Or.inr hd⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨hBC, hABC⟩, Or.inr hd⟩)))))
      · exact absurd hABC hABC'
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨hABC, Or.inr (Or.inr hd)⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hrest))))))

/-- Starting from a single species in $\{A, B\}$ (`N₀ = Pi.single range3AB 1`), the jump to
`N₁ = Pi.single range3AB 1 + Pi.single range3C 1` in Example 6 is also rejected by literal Table 2
(`IsLiteralTable2AllowedDiff`). -/
theorem ex_bias_small_not_literal_table2_allowed :
    ¬ IsLiteralTable2AllowedDiff (Pi.single range3AB 1)
        (stepDiff (Pi.single range3AB 1) (Pi.single range3AB 1 + Pi.single range3C 1)) :=
  fun h ↦ ex_bias_small_not_table2_allowed (isLiteralTable2AllowedDiff_imp_isTable2AllowedDiff h)

/-- Counterexample on `ThreeRegion`: starting from Example 6's single-species state
$N_0 = \mathbf{1}_{\{A,B\}}$, one valid between-region speciation event (accepted by literal
Table 2) reaches $N_1 = \mathbf{1}_{\{A\}} + \mathbf{1}_{\{B\}}$, where empty ranges remain so
Step 4's stopping condition $\forall i, N_i > 0$ has not yet occurred; from $N_1$, within-region
speciation $N_1 \to N_1 + \mathbf{1}_{\{A\}}$ is a valid `GeoSSESingleEvent` accepted by
`IsTable2AllowedDiff` but rejected by literal Table 2 (`IsLiteralTable2AllowedDiff`). -/
theorem literalTable2_multiEndemic_counterexample :
    let N₀ : RangeState ThreeRegion → ℕ := Pi.single range3AB 1
    let N₁ : RangeState ThreeRegion → ℕ := Pi.single range3A 1 + Pi.single range3B 1
    let N₂ : RangeState ThreeRegion → ℕ := N₁ + Pi.single range3A 1
    (∑ i : RangeState ThreeRegion, N₀ i) = 1 ∧
      GeoSSESingleEvent N₀ N₁ ∧
      IsLiteralTable2AllowedDiff N₀ (stepDiff N₀ N₁) ∧
      (∃ i : RangeState ThreeRegion, N₁ i = 0) ∧
      GeoSSESingleEvent N₁ N₂ ∧
      IsTable2AllowedDiff N₁ (stepDiff N₁ N₂) ∧
      ¬ IsLiteralTable2AllowedDiff N₁ (stepDiff N₁ N₂) := by
  dsimp only
  have hsum0 : (∑ i : RangeState ThreeRegion, (Pi.single range3AB 1 : _ → ℕ) i) = 1 := by
    rw [sum_rangeState_threeRegion]; decide
  have hstep01 : GeoSSESingleEvent (Pi.single range3AB 1)
      (Pi.single range3A 1 + Pi.single range3B 1) := by
    refine GeoSSESingleEvent.betweenSpec range3AB {.A} {.B}
      (Finset.singleton_nonempty _) (Finset.singleton_nonempty _)
      (by decide) (by decide) (by decide) ?_
    ext s
    rcases rangeState_threeRegion_cases s with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hlit01 : IsLiteralTable2AllowedDiff (Pi.single range3AB 1)
      (stepDiff (Pi.single range3AB 1) (Pi.single range3A 1 + Pi.single range3B 1)) :=
    (isLiteralTable2AllowedDiff_iff_of_sum_le_one (by rw [hsum0]) _).mpr
      (isTable2AllowedDiff_stepDiff_of_singleEvent hstep01)
  have hstep12 : GeoSSESingleEvent (Pi.single range3A 1 + Pi.single range3B 1)
      (Pi.single range3A 1 + Pi.single range3B 1 + Pi.single range3A 1) :=
    GeoSSESingleEvent.withinSpec range3A .A (by decide) (by decide) rfl
  refine ⟨hsum0, hstep01, hlit01, ⟨range3C, by decide⟩, hstep12,
    isTable2AllowedDiff_stepDiff_of_singleEvent hstep12, ?_⟩
  rw [stepDiff_add_single]; intro h
  have val_neA : ∀ f : RangeState ThreeRegion → ℤ, Pi.single range3A (1 : ℤ) = f →
      f range3A = 1 ∧ f range3B = 0 ∧ f range3C = 0 ∧ f range3AB = 0 ∧
        f range3AC = 0 ∧ f range3BC = 0 ∧ f range3ABC = 0 := by rintro _ rfl; decide
  dsimp [IsLiteralTable2AllowedDiff] at h
  rcases h with ⟨⟨_, hall⟩, _⟩ | ⟨_, hd⟩ | ⟨_, hd⟩ |
    ⟨⟨hAB, _⟩, _⟩ | ⟨⟨hAC, _⟩, _⟩ | ⟨⟨hBC, _⟩, _⟩ | ⟨hABC, _⟩ |
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h
  · exact absurd (hall range3B (by decide)) (by decide)
  · exact absurd (val_neA _ hd).2.1 (by decide)
  · exact absurd (val_neA _ hd).2.2.1 (by decide)
  · exact absurd hAB (by decide)
  · exact absurd hAC (by decide)
  · exact absurd hBC (by decide)
  · exact absurd hABC (by decide)
  all_goals have hv := val_neA _ h; revert hv; decide

end SingleEventAndTable2

end Papers.arxiv_2402_00246
