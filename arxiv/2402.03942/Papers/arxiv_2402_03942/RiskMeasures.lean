module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong T. M. Chu, Meixia Lin, Kim-Chuan Toh,
   "Wasserstein distributionally robust optimization and its tractable regularization
   formulations", arXiv:2402.03942, https://arxiv.org/abs/2402.03942. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_03942.ExtendedNorms
public import Papers.arxiv_2402_03942.Minimax
public import PaperLib.Probability.Decision.RiskMeasure

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Papers.arxiv_2402_03942.LossClasses

/-!
# Worst-Case Coherent Risk Measures on Wasserstein Ambiguity Balls

This module formalizes the applications of the Wasserstein minimax interchange theorem to
distributionally robust Expected Shortfall (`CVaR`) and higher-moment coherent risk measures,
together with their specializations to `ν`-support vector regression, `ν`-support vector machines,
and linear-portfolio higher-moment coherent risk measures from Section 5 of *Wasserstein
distributionally robust optimization and its tractable regularization formulations* by Hong T. M.
Chu, Meixia Lin, and Kim-Chuan Toh (`arXiv:2402.03942`), under standard Lean axioms.

Specializing `sSup_iInf_eq_iInf_sSup_wassersteinBall` from `Papers.arxiv_2402_03942.Minimax` to
the Rockafellar–Uryasev excess-loss functional (together with constant-function collapse at
`L_G = 0`) yields exact worst-case regularization formulas for Expected Shortfall
(`ProbabilityTheory.rvExpectedShortfall`) and higher-moment coherent risk measures
(`higherMomentRisk`) across all weak-Lipschitz constants `0 ≤ L_G`. Combining these corollaries
with the piecewise linear regression and binary classification equivalences yields closed-form
dual-norm regularizations for `ν`-SVR, `ν`-SVM, and higher-moment coherent risk measures across
arbitrary norms on `ℝ^{n+1}` and `ℝ^n`.

## Main declarations

- `Papers.arxiv_2402_03942.rvExpectedShortfall_eq_sInf_excess`,
  `Papers.arxiv_2402_03942.higherMomentRisk`,
  `Papers.arxiv_2402_03942.higherMomentRisk_def`,
  `Papers.arxiv_2402_03942.higherMomentRisk_one_eq_rvExpectedShortfall`,
  `Papers.arxiv_2402_03942.higherMomentRisk_const`.
- `Papers.arxiv_2402_03942.sSup_higherMomentRisk_wassersteinBall_eq`,
  `Papers.arxiv_2402_03942.sSup_higherMomentRisk_wassersteinBall_eq_of_zero`,
  `Papers.arxiv_2402_03942.sSup_rvExpectedShortfall_wassersteinBall_eq`,
  `Papers.arxiv_2402_03942.sSup_rvExpectedShortfall_wassersteinBall_eq_of_zero`.
- `Papers.arxiv_2402_03942.sSup_rvExpectedShortfall_jointNormCost_abs_eq`,
  `Papers.arxiv_2402_03942.sSup_rvExpectedShortfall_binaryFeatureCost_eq`,
  `Papers.arxiv_2402_03942.sSup_rvExpectedShortfall_featureOnlyCost_of_mem_binaryLabelSet`,
  `Papers.arxiv_2402_03942.not_isWeakLipschitzAt_nuSvm_real_univ`,
  `Papers.arxiv_2402_03942.ne_sSup_rvExpectedShortfall_featureOnlyCost_real_counterexample`,
  `Papers.arxiv_2402_03942.sSup_higherMomentRisk_coordExtendedNorm_eq`.

## Source correspondence

- Section 5, Corollary 5.1(a)–(b) (`\label{coro: r1}`, lines 1364–1456):
  `sSup_rvExpectedShortfall_wassersteinBall_eq`,
  `sSup_rvExpectedShortfall_wassersteinBall_eq_of_zero`,
  `sSup_higherMomentRisk_wassersteinBall_eq`,
  `sSup_higherMomentRisk_wassersteinBall_eq_of_zero`.
- Section 5, Example 5.1 & Appendix B.9 (`\label{ex:nusvr}`,
  lines 1461–1470, 2110–2124): `sSup_rvExpectedShortfall_jointNormCost_abs_eq`.
- Section 5, Example 5.2 & Appendix B.10 (`\label{ex: nusvm}`,
  lines 1472–1481, 2125–2139): `sSup_rvExpectedShortfall_binaryFeatureCost_eq`,
  `sSup_rvExpectedShortfall_featureOnlyCost_of_mem_binaryLabelSet`,
  `not_isWeakLipschitzAt_nuSvm_real_univ`,
  `ne_sSup_rvExpectedShortfall_featureOnlyCost_real_counterexample`.
- Section 5, Example 5.3 & Appendix B.11 (`\label{ex: highmoment_crm}`,
  lines 1483–1495, 2140–2147): `sSup_higherMomentRisk_coordExtendedNorm_eq`.

## Formalization Notes

- **Binary label domain in Example 5.2 (`arXiv:2402.03942`, Section 2 Table 2 line 455, Section 5
  Example 5.2 lines 1474–1480, and Appendix B.10 lines 2127–2139)**: Table 2 and Example 5.2 state
  the `ν`-support vector machine identity for `(x, y) ∈ ℝ^n × ℝ` and arbitrary empirical
  distributions `P_N` on `ℝ^n × ℝ` under `d((x', y'), (x, y)) = ‖x' - x‖ + δ_{0}(y' - y)`, and
  Appendix B.10 invokes Corollary 4.3 (proved for binary labels `y ∈ {-1, 1}`) and asserts that
  `G(x, y) = -y ⟨β, x⟩` is `(‖β‖_*, d)`-weakly Lipschitz at `ℝ^n × ℝ`. When `y` ranges over `ℝ`
  rather than `{-1, 1}`, scaling `y` scales the feature-space slope by `|y|`: on `ℝ¹ × ℝ` with the
  standard norm and `β = ![1]` (`‖β‖_* = 1`), evaluating at `z = (0, 2)` and `z' = (![1], 2)` gives
  `|G(z') - G(z)| = 2 > 1 = ‖β‖_* d(z', z)` (`not_isWeakLipschitzAt_nuSvm_real_univ`), while for
  `P_N = δ_{(0, 0)}` every distribution `P` within finite `W_{d, 1}`-distance of `P_N` concentrates
  on `y = 0` so `CVaR_{1/2}^P(G) = 0`, whereas the stated right-hand side at `α = 1/2`, `δ = 1`
  equals `2` (`ne_sSup_rvExpectedShortfall_featureOnlyCost_real_counterexample`). Restricting labels
  to `{-1, 1}` — either on `(Fin n → ℝ) × BinaryLabel` with `binaryFeatureCost`
  (`sSup_rvExpectedShortfall_binaryFeatureCost_eq`) or on `(Fin n → ℝ) × ℝ` with `featureOnlyCost`
  when empirical support labels belong to `{-1, 1}`
  (`sSup_rvExpectedShortfall_featureOnlyCost_of_mem_binaryLabelSet`) — yields the stated identity in
  full generality.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2402_03942

/-! ### Worst-case CVaR and higher-moment coherent risk measures -/

section RiskMeasureCorollaries

/-- Rockafellar–Uryasev variational formula for `ProbabilityTheory.rvExpectedShortfall` of a
`P`-integrable random variable `G` at confidence level `α ∈ Set.Ioo 0 1`. -/
theorem rvExpectedShortfall_eq_sInf_excess {Z : Type*} [MeasurableSpace Z] (P : Measure Z)
    [IsProbabilityMeasure P] {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {G : Z → ℝ}
    (hG : Integrable G P) :
    ProbabilityTheory.rvExpectedShortfall P α G =
      sInf (Set.range fun t : ℝ ↦ t + (1 - α)⁻¹ * ∫ z, max (G z - t) 0 ∂P) := by
  have _ : IsProbabilityMeasure (P.map G) :=
    (Measure.isProbabilityMeasure_map_iff hG.aemeasurable).mpr ‹_›
  have hid_map : Integrable id (P.map G) :=
    (integrable_map_measure aestronglyMeasurable_id hG.aemeasurable).mpr hG
  have hleast := ProbabilityTheory.isLeast_range_rockafellarUryasevObj hid_map hα
  have hfun : ProbabilityTheory.rockafellarUryasevObj (P.map G) α =
      fun t : ℝ ↦ t + (1 - α)⁻¹ * ∫ z, max (G z - t) 0 ∂P := by
    ext t
    rw [ProbabilityTheory.rockafellarUryasevObj_apply,
      integral_map hG.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
  rw [hfun] at hleast
  rw [ProbabilityTheory.rvExpectedShortfall_apply]
  exact hleast.csInf_eq.symm

/-- **Higher-moment coherent risk measure** of `G` under `P` at level `α` and order `r`:
`inf_{t ∈ ℝ} {t + (1 - α)⁻¹ * (E_P[max (G(Z) - t) 0 ^ r])^(1/r)}`. -/
def higherMomentRisk {Z : Type*} [MeasurableSpace Z] (P : Measure Z) (α r : ℝ)
    (G : Z → ℝ) : ℝ :=
  sInf (Set.range fun t : ℝ ↦ t + 1 / (1 - α) * (∫ z, max (G z - t) 0 ^ r ∂P) ^ (1 / r))

/-- Definitional equation for `higherMomentRisk`. -/
theorem higherMomentRisk_def {Z : Type*} [MeasurableSpace Z] (P : Measure Z) (α r : ℝ)
    (G : Z → ℝ) :
    higherMomentRisk P α r G =
      sInf (Set.range fun t : ℝ ↦ t + 1 / (1 - α) * (∫ z, max (G z - t) 0 ^ r ∂P) ^ (1 / r)) :=
  rfl

/-- At exponent `r = 1`, `higherMomentRisk P α 1 G` coincides with
`ProbabilityTheory.rvExpectedShortfall P α G` for any `P`-integrable `G` and `α ∈ Set.Ioo 0 1`. -/
theorem higherMomentRisk_one_eq_rvExpectedShortfall {Z : Type*} [MeasurableSpace Z]
    (P : Measure Z) [IsProbabilityMeasure P] {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {G : Z → ℝ}
    (hG : Integrable G P) :
    higherMomentRisk P α 1 G = ProbabilityTheory.rvExpectedShortfall P α G := by
  rw [higherMomentRisk_def, rvExpectedShortfall_eq_sInf_excess P hα hG]
  simp only [Real.rpow_one, div_one, one_div]

/-- On any probability space, `higherMomentRisk` of a constant function `fun _ ↦ c` equals `c` for
`α ∈ Set.Ioo 0 1` and `1 ≤ r`. -/
theorem higherMomentRisk_const {Z : Type*} [MeasurableSpace Z] (P : Measure Z)
    [IsProbabilityMeasure P] {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {r : ℝ} (hr : 1 ≤ r) (c : ℝ) :
    higherMomentRisk P α r (fun _ ↦ c) = c := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have h1α : 0 < 1 - α := sub_pos.2 hα.2
  have hfun : (fun t : ℝ ↦ t + 1 / (1 - α) * (∫ _, max (c - t) 0 ^ r ∂P) ^ (1 / r)) =
      fun t : ℝ ↦ t + 1 / (1 - α) * max (c - t) 0 := by
    ext t
    rw [integral_const, probReal_univ, one_smul, ← Real.rpow_mul (le_max_right _ _),
      mul_one_div_cancel hr0.ne', Real.rpow_one]
  rw [higherMomentRisk_def, hfun]
  refine IsLeast.csInf_eq ⟨⟨c, by simp⟩, ?_⟩
  rintro _ ⟨t, rfl⟩
  dsimp only
  rcases le_total c t with hct | htc
  · rw [max_eq_right (sub_nonpos.2 hct), mul_zero, add_zero]; exact hct
  · rw [max_eq_left (sub_nonneg.2 htc)]
    have hinv : 1 ≤ 1 / (1 - α) := (one_le_div h1α).2 (by linarith [hα.1])
    nlinarith [sub_nonneg.2 htc]

private lemma ae_snd_mem_range_of_isCoupling_finiteProbMeasure_minimax {Z : Type*}
    [MeasurableSpace Z] [MeasurableSingletonClass Z] {N : ℕ} (Z_data : Fin N → Z) (μ : Fin N → ℝ)
    {P : Measure Z} {π : Measure (Z × Z)}
    (hπ : TauCeti.IsCoupling π P (MeasureTheory.finiteProbMeasure Z_data μ)) :
    ∀ᵐ p ∂π, p.2 ∈ Set.range Z_data := by
  have hmeas_range : MeasurableSet (Set.range Z_data) := by
    rw [show Set.range Z_data = ⋃ i : Fin N, {Z_data i} by ext; simp [eq_comm]]
    exact MeasurableSet.iUnion fun i ↦ measurableSet_singleton (Z_data i)
  refine mem_ae_iff.2 ?_
  have hcompl : {p : Z × Z | p.2 ∈ Set.range Z_data}ᶜ = Set.univ ×ˢ (Set.range Z_data)ᶜ := by
    ext ⟨z₁, z₂⟩; simp
  rw [hcompl, hπ.measure_univ_prod hmeas_range.compl,
    MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass]
  exact Finset.sum_eq_zero fun i _ ↦ by simp

private lemma isWeakLipschitzAt_excess_pos {Z : Type*} {d : Z → Z → ℝ≥0∞} {S : Set Z}
    {L : ℝ} {G : Z → ℝ} (hG : IsWeakLipschitzAt d S L G) (t : ℝ) :
    IsWeakLipschitzAt d S L (fun z ↦ max (G z - t) 0) := by
  refine ⟨hG.nonneg, fun z hz z' ↦ ?_⟩
  have habs : |max (G z' - t) 0 - max (G z - t) 0| ≤ |G z' - G z| := by
    rw [abs_le]
    rcases le_total (G z' - t) 0 with h1 | h1 <;> rcases le_total (G z - t) 0 with h2 | h2
    · simp [max_eq_right h1, max_eq_right h2]
    · simp only [max_eq_right h1, max_eq_left h2, zero_sub]
      exact ⟨by linarith [neg_le_abs (G z' - G z)],
        (le_trans (by linarith) (abs_nonneg (G z' - G z)))⟩
    · simp only [max_eq_left h1, max_eq_right h2, sub_zero]
      exact ⟨by linarith [abs_nonneg (G z' - G z)], by linarith [le_abs_self (G z' - G z)]⟩
    · simp only [max_eq_left h1, max_eq_left h2, sub_sub_sub_cancel_right]
      exact abs_le.1 le_rfl
  exact (ENNReal.ofReal_le_ofReal habs).trans (hG.bound hz z')

private lemma isWeakLipschitzAt_abs {Z : Type*} {d : Z → Z → ℝ≥0∞} {S : Set Z}
    {L : ℝ} {G : Z → ℝ} (hG : IsWeakLipschitzAt d S L G) :
    IsWeakLipschitzAt d S L (fun z ↦ |G z|) :=
  ⟨hG.nonneg, fun z hz z' ↦
    (ENNReal.ofReal_le_ofReal (abs_abs_sub_abs_le_abs_sub (G z') (G z))).trans (hG.bound hz z')⟩

private lemma integrable_of_mem_wassersteinBall {Z : Type*} [MeasurableSpace Z]
    [MeasurableSingletonClass Z] {N : ℕ} (Z_data : Fin N → Z) {μ : Fin N → ℝ}
    (hμ : MeasureTheory.IsWeightVec μ) {d : Z → Z → ℝ≥0∞} (hd : IsCostFunction d) {r : ℝ}
    (hr : 1 ≤ r) {δ : ℝ} (hδ : 0 ≤ δ) {L : ℝ} {G : Z → ℝ} (hG_meas : Measurable G)
    (hG_lip : IsWeakLipschitzAt d (Set.range Z_data) L G)
    {P : ProbabilityMeasure Z}
    (hP : P ∈ wassersteinBall d r (MeasureTheory.finiteProbMeasure Z_data μ) δ) :
    Integrable G P.toMeasure := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have habs_int : Integrable (fun z ↦ |G z| ^ r) P.toMeasure :=
    integrable_rpow_of_mem_wassersteinBall Z_data hμ hd hr hδ
      (continuous_abs.measurable.comp hG_meas) (Or.inr fun _ ↦ abs_nonneg _)
      (isWeakLipschitzAt_abs hG_lip) hP
  have hmemLp : MemLp G (ENNReal.ofReal r) P.toMeasure := by
    rw [memLp_iff]
    have hp0 : ENNReal.ofReal r ≠ 0 := ENNReal.ofReal_ne_zero_iff.2 hr0
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top
      hG_meas.aestronglyMeasurable, ENNReal.toReal_ofReal hr0.le]
    have hlint : (∫⁻ z, ‖G z‖ₑ ^ r ∂P.toMeasure) < ⊤ := by
      have heq : (fun z ↦ ‖G z‖ₑ ^ r) = fun z ↦ ENNReal.ofReal (|G z| ^ r) := by
        ext z; rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr0.le]
      rw [heq]
      refine lt_of_le_of_lt (lintegral_mono fun z ↦ ?_) habs_int.2
      rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg _) r)]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hlint.ne
  rw [← memLp_one_iff_integrable]
  exact hmemLp.mono_exponent (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hr)

private lemma eLpNorm_nonneg_eq_ofReal_rpow {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {r : ℝ} (hr : 1 ≤ r) {f : Ω → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ ω, 0 ≤ f ω)
    (hf_int : Integrable (fun ω ↦ f ω ^ r) μ) :
    eLpNorm f (ENNReal.ofReal r) μ = ENNReal.ofReal ((∫ ω, f ω ^ r ∂μ) ^ (1 / r)) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hp1 : 1 ≤ ENNReal.ofReal r := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hr
  have hp0 : ENNReal.ofReal r ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hf_meas.aestronglyMeasurable,
    ENNReal.toReal_ofReal hr0.le]
  have h1 : (∫⁻ ω, ‖f ω‖ₑ ^ r ∂μ) = ∫⁻ ω, ENNReal.ofReal (f ω ^ r) ∂μ := by
    refine lintegral_congr fun ω ↦ ?_
    rw [Real.eNorm_eq_ofReal (hf_nn ω), ENNReal.ofReal_rpow_of_nonneg (hf_nn ω) hr0.le]
  rw [h1, ← ofReal_integral_eq_lintegral_ofReal hf_int
    (Eventually.of_forall fun ω ↦ Real.rpow_nonneg (hf_nn ω) r),
    ENNReal.ofReal_rpow_of_nonneg
      (integral_nonneg fun ω ↦ Real.rpow_nonneg (hf_nn ω) r) (by positivity)]

private def excessMomentObj {Z : Type*} [MeasurableSpace Z]
    (α r : ℝ) (G : Z → ℝ) (P : ProbabilityMeasure Z) (t : ℝ) : ℝ :=
  t + 1 / (1 - α) * (∫ z, max (G z - t) 0 ^ r ∂P.toMeasure) ^ (1 / r)

private lemma excessMomentObj_isConcavelikeOn {Z : Type*} [MeasurableSpace Z]
    [MeasurableSingletonClass Z] {N : ℕ} (Z_data : Fin N → Z) {μ : Fin N → ℝ}
    (hμ : MeasureTheory.IsWeightVec μ) {d : Z → Z → ℝ≥0∞} (hd : IsCostFunction d) {r : ℝ}
    (hr : 1 ≤ r) {δ : ℝ} (hδ : 0 ≤ δ) {α L : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {G : Z → ℝ} (hG_meas : Measurable G) (hG_lip : IsWeakLipschitzAt d (Set.range Z_data) L G) :
    IsConcavelikeOn (wassersteinBall d r (MeasureTheory.finiteProbMeasure Z_data μ) δ)
      Set.univ (excessMomentObj α r G) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have h1α : 0 < 1 - α := sub_pos.2 hα.2
  have hconc_rpow : ConcaveOn ℝ (Set.Ici 0) (fun x : ℝ ↦ x ^ (1 / r)) :=
    Real.concaveOn_rpow (by positivity) (div_le_one_of_le₀ hr hr0.le)
  intro P₁ hP₁ P₂ hP₂ ν hν
  let P := convexCombProbMeasure P₁ P₂ hν
  refine ⟨P, smul_add_smul_mem_wassersteinBall hr hδ hP₁ hP₂ hν, fun t _ ↦ ?_⟩
  let f : Z → ℝ := fun z ↦ max (G z - t) 0 ^ r
  have hf_nonneg : ∀ z, 0 ≤ f z := fun z ↦ Real.rpow_nonneg (le_max_right _ _) r
  have h_int₁ : Integrable f P₁.toMeasure :=
    integrable_rpow_of_mem_wassersteinBall Z_data hμ hd hr hδ ((hG_meas.sub_const t).max
      measurable_const) (Or.inr fun _ ↦ le_max_right _ _) (isWeakLipschitzAt_excess_pos hG_lip t)
      hP₁
  have h_int₂ : Integrable f P₂.toMeasure :=
    integrable_rpow_of_mem_wassersteinBall Z_data hμ hd hr hδ ((hG_meas.sub_const t).max
      measurable_const) (Or.inr fun _ ↦ le_max_right _ _) (isWeakLipschitzAt_excess_pos hG_lip t)
      hP₂
  have h_int_mix : ∫ z, f z ∂P.toMeasure =
      ν * (∫ z, f z ∂P₁.toMeasure) + (1 - ν) * (∫ z, f z ∂P₂.toMeasure) := by
    rw [toMeasure_convexCombProbMeasure,
      integral_add_measure (h_int₁.smul_measure ENNReal.ofReal_ne_top)
        (h_int₂.smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal hν.1, ENNReal.toReal_ofReal (sub_nonneg.2 hν.2), smul_eq_mul,
      smul_eq_mul]
  have hpow_le : ν * (∫ z, f z ∂P₁.toMeasure) ^ (1 / r) +
      (1 - ν) * (∫ z, f z ∂P₂.toMeasure) ^ (1 / r) ≤
      (∫ z, f z ∂P.toMeasure) ^ (1 / r) := by
    rw [h_int_mix]
    simpa only [smul_eq_mul] using hconc_rpow.2 (integral_nonneg hf_nonneg)
      (integral_nonneg hf_nonneg) hν.1 (sub_nonneg.2 hν.2) (add_sub_cancel ν 1)
  have hmul_le := mul_le_mul_of_nonneg_left hpow_le (one_div_nonneg.2 h1α.le)
  dsimp [excessMomentObj]
  nlinarith [hν.1, hν.2]

private lemma excessMomentObj_convex_coercive_lsc {Z : Type*} [MeasurableSpace Z]
    [MeasurableSingletonClass Z] {N : ℕ} (Z_data : Fin N → Z) {μ : Fin N → ℝ}
    (hμ : MeasureTheory.IsWeightVec μ) {d : Z → Z → ℝ≥0∞} (hd : IsCostFunction d) {r : ℝ}
    (hr : 1 ≤ r) {δ : ℝ} (hδ : 0 ≤ δ) {α L : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {G : Z → ℝ} (hG_meas : Measurable G) (hG_lip : IsWeakLipschitzAt d (Set.range Z_data) L G)
    {P : ProbabilityMeasure Z}
    (hP : P ∈ wassersteinBall d r (MeasureTheory.finiteProbMeasure Z_data μ) δ) :
    ConvexOn ℝ Set.univ (excessMomentObj α r G P) ∧
      IsCoerciveReal (excessMomentObj α r G P) ∧
      LowerSemicontinuous (excessMomentObj α r G P) := by
  have h1α : 0 < 1 - α := sub_pos.2 hα.2
  let p_exp : ℝ≥0∞ := ENNReal.ofReal r
  have hp1 : 1 ≤ p_exp := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hr
  have hp0 : p_exp ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  let Φ : ℝ → ℝ := fun t ↦ (∫ z, max (G z - t) 0 ^ r ∂P.toMeasure) ^ (1 / r)
  have hΦ_norm : ∀ t : ℝ, ENNReal.ofReal (Φ t) =
      eLpNorm (fun z ↦ max (G z - t) 0) p_exp P.toMeasure := fun t ↦ by
    have ht_meas : Measurable fun z ↦ max (G z - t) 0 :=
      (hG_meas.sub_const t).max measurable_const
    have ht_int : Integrable (fun z ↦ max (G z - t) 0 ^ r) P.toMeasure :=
      integrable_rpow_of_mem_wassersteinBall Z_data hμ hd hr hδ ht_meas
        (Or.inr fun _ ↦ le_max_right _ _) (isWeakLipschitzAt_excess_pos hG_lip t) hP
    exact (eLpNorm_nonneg_eq_ofReal_rpow P.toMeasure hr ht_meas (fun _ ↦ le_max_right _ _)
      ht_int).symm
  have hΦ_nn : ∀ t : ℝ, 0 ≤ Φ t := fun t ↦
    Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (le_max_right _ _) r) _
  have hΦ_conv : ConvexOn ℝ Set.univ Φ := by
    refine ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab ↦ ?_⟩
    let h₁ : Z → ℝ := fun z ↦ max (G z - t₁) 0
    let h₂ : Z → ℝ := fun z ↦ max (G z - t₂) 0
    let h : Z → ℝ := fun z ↦ max (G z - (a * t₁ + b * t₂)) 0
    have h_meas : AEStronglyMeasurable h P.toMeasure :=
      ((hG_meas.sub_const _).max measurable_const).aestronglyMeasurable
    have h_le : eLpNorm h p_exp P.toMeasure ≤
        ENNReal.ofReal a * eLpNorm h₁ p_exp P.toMeasure +
          ENNReal.ofReal b * eLpNorm h₂ p_exp P.toMeasure := by
      calc
        eLpNorm h p_exp P.toMeasure
          ≤ eLpNorm (a • h₁ + b • h₂) p_exp P.toMeasure := by
            refine eLpNorm_mono_eNorm h_meas fun z ↦ ?_
            have hpt : h z ≤ (a • h₁ + b • h₂) z := by
              dsimp [h, h₁, h₂]
              rw [show G z - (a * t₁ + b * t₂) = a * (G z - t₁) + b * (G z - t₂) by
                calc G z - (a * t₁ + b * t₂) = (a + b) * G z - (a * t₁ + b * t₂) := by
                      rw [hab, one_mul]
                  _ = a * (G z - t₁) + b * (G z - t₂) := by ring]
              exact max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
                (mul_le_mul_of_nonneg_left (le_max_left _ _) hb))
                (add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _)))
            have hnn_rhs : 0 ≤ (a • h₁ + b • h₂) z :=
              add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _))
            rw [Real.eNorm_eq_ofReal (le_max_right _ _), Real.eNorm_eq_ofReal hnn_rhs]
            exact ENNReal.ofReal_le_ofReal hpt
        _ ≤ eLpNorm (a • h₁) p_exp P.toMeasure + eLpNorm (b • h₂) p_exp P.toMeasure :=
            eLpNorm_add_le hp1
        _ = ENNReal.ofReal a * eLpNorm h₁ p_exp P.toMeasure +
              ENNReal.ofReal b * eLpNorm h₂ p_exp P.toMeasure := by
            rw [eLpNorm_const_smul, eLpNorm_const_smul, Real.eNorm_eq_ofReal ha,
              Real.eNorm_eq_ofReal hb]
    rw [← hΦ_norm, ← hΦ_norm t₁, ← hΦ_norm t₂, ← ENNReal.ofReal_mul ha,
      ← ENNReal.ofReal_mul hb, ← ENNReal.ofReal_add (mul_nonneg ha (hΦ_nn t₁))
      (mul_nonneg hb (hΦ_nn t₂))] at h_le
    exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (mul_nonneg ha (hΦ_nn t₁))
      (mul_nonneg hb (hΦ_nn t₂)))).1 h_le
  have hΦ_lip : ∀ t₁ t₂ : ℝ, |Φ t₁ - Φ t₂| ≤ |t₁ - t₂| := fun t₁ t₂ ↦ by
    have hstep : ∀ s₁ s₂ : ℝ, Φ s₁ ≤ Φ s₂ + |s₁ - s₂| := fun s₁ s₂ ↦ by
      have hs₁_meas : AEStronglyMeasurable (fun z ↦ max (G z - s₁) 0) P.toMeasure :=
        ((hG_meas.sub_const s₁).max measurable_const).aestronglyMeasurable
      have hconst_norm : eLpNorm (fun _ : Z ↦ |s₁ - s₂|) p_exp P.toMeasure =
          ENNReal.ofReal |s₁ - s₂| := by
        rw [eLpNorm_const _ hp0 (IsProbabilityMeasure.ne_zero P.toMeasure)]
        simp [p_exp, measure_univ, Real.eNorm_eq_ofReal (abs_nonneg _)]
      have h_le : eLpNorm (fun z ↦ max (G z - s₁) 0) p_exp P.toMeasure ≤
          eLpNorm (fun z ↦ max (G z - s₂) 0) p_exp P.toMeasure + ENNReal.ofReal |s₁ - s₂| := by
        calc
          eLpNorm (fun z ↦ max (G z - s₁) 0) p_exp P.toMeasure
            ≤ eLpNorm ((fun z ↦ max (G z - s₂) 0) + fun _ ↦ |s₁ - s₂|) p_exp P.toMeasure := by
              refine eLpNorm_mono_eNorm hs₁_meas fun z ↦ ?_
              have hpt : max (G z - s₁) 0 ≤ max (G z - s₂) 0 + |s₁ - s₂| := by
                have hds : s₂ - s₁ ≤ |s₁ - s₂| := by
                  rw [abs_sub_comm]; exact le_abs_self (s₂ - s₁)
                exact max_le (by linarith [le_max_left (G z - s₂) 0])
                  (add_nonneg (le_max_right _ _) (abs_nonneg _))
              have hnn : 0 ≤ max (G z - s₂) 0 + |s₁ - s₂| :=
                add_nonneg (le_max_right _ _) (abs_nonneg _)
              simp only [Pi.add_apply]
              rw [Real.eNorm_eq_ofReal (le_max_right _ _), Real.eNorm_eq_ofReal hnn]
              exact ENNReal.ofReal_le_ofReal hpt
          _ ≤ eLpNorm (fun z ↦ max (G z - s₂) 0) p_exp P.toMeasure +
                eLpNorm (fun _ : Z ↦ |s₁ - s₂|) p_exp P.toMeasure := eLpNorm_add_le hp1
          _ = eLpNorm (fun z ↦ max (G z - s₂) 0) p_exp P.toMeasure +
                ENNReal.ofReal |s₁ - s₂| := by rw [hconst_norm]
      rw [← hΦ_norm s₁, ← hΦ_norm s₂,
        ← ENNReal.ofReal_add (hΦ_nn s₂) (abs_nonneg _)] at h_le
      exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (hΦ_nn s₂) (abs_nonneg _))).1 h_le
    rw [abs_le]
    exact ⟨by have := hstep t₂ t₁; rw [abs_sub_comm] at this; linarith,
      by have := hstep t₁ t₂; linarith⟩
  have hΦ_cont : Continuous Φ :=
    Metric.continuous_iff.2 fun t ε hε ↦ ⟨ε, hε, fun t' ht' ↦ (hΦ_lip t' t).trans_lt ht'⟩
  have hF_conv : ConvexOn ℝ Set.univ (excessMomentObj α r G P) :=
    (convexOn_id convex_univ).add (hΦ_conv.smul (one_div_nonneg.2 h1α.le))
  have hF_cont : Continuous (excessMomentObj α r G P) :=
    continuous_id.add (continuous_const.mul hΦ_cont)
  have hG_int : Integrable G P.toMeasure :=
    integrable_of_mem_wassersteinBall Z_data hμ hd hr hδ hG_meas hG_lip hP
  have hF_coer : IsCoerciveReal (excessMomentObj α r G P) := by
    rw [isCoerciveReal_iff]
    have htop : Tendsto (excessMomentObj α r G P) atTop atTop :=
      tendsto_atTop_mono (fun t ↦ le_add_of_nonneg_right (mul_nonneg (one_div_nonneg.2 h1α.le)
        (hΦ_nn t))) tendsto_id
    have hlow : ∀ t : ℝ, 1 / (1 - α) * (∫ z, G z ∂P.toMeasure) + (1 - 1 / (1 - α)) * t ≤
        excessMomentObj α r G P t := fun t ↦ by
      have ht_meas : Measurable fun z ↦ max (G z - t) 0 :=
        (hG_meas.sub_const t).max measurable_const
      have hsub_int : Integrable (fun z ↦ max (G z - t) 0) P.toMeasure := by
        refine (hG_int.norm.add (integrable_const |t|)).mono' ht_meas.aestronglyMeasurable
          (Eventually.of_forall fun z ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        have h1 : G z - t ≤ ‖G z‖ + |t| := by
          rw [Real.norm_eq_abs]; linarith [le_abs_self (G z), neg_le_abs t]
        exact max_le h1 (add_nonneg (norm_nonneg _) (abs_nonneg _))
      have h_L1_Lr : ∫ z, max (G z - t) 0 ∂P.toMeasure ≤ Φ t := by
        have hcmp : eLpNorm (fun z ↦ max (G z - t) 0) 1 P.toMeasure ≤
            eLpNorm (fun z ↦ max (G z - t) 0) p_exp P.toMeasure :=
          eLpNorm_le_eLpNorm_of_exponent_le hp1
        have hL1 : eLpNorm (fun z ↦ max (G z - t) 0) 1 P.toMeasure =
            ENNReal.ofReal (∫ z, max (G z - t) 0 ∂P.toMeasure) := by
          rw [eLpNorm_one_eq_lintegral_eNorm ht_meas.aestronglyMeasurable]
          have hcongr : (∫⁻ z, ‖max (G z - t) 0‖ₑ ∂P.toMeasure) =
              ∫⁻ z, ENNReal.ofReal (max (G z - t) 0) ∂P.toMeasure :=
            lintegral_congr fun z ↦ Real.eNorm_eq_ofReal (le_max_right _ _)
          rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hsub_int
            (Eventually.of_forall fun _ ↦ le_max_right _ _)]
        rw [hL1, ← hΦ_norm t] at hcmp
        exact (ENNReal.ofReal_le_ofReal_iff (hΦ_nn t)).1 hcmp
      have hG_sub : (∫ z, G z ∂P.toMeasure) - t ≤ ∫ z, max (G z - t) 0 ∂P.toMeasure := by
        rw [show (∫ z, G z ∂P.toMeasure) - t = ∫ z, (G z - t) ∂P.toMeasure by
          rw [integral_sub hG_int (integrable_const t), integral_const, probReal_univ, one_smul]]
        exact integral_mono (hG_int.sub (integrable_const t)) hsub_int fun z ↦ le_max_left _ _
      have hmul := mul_le_mul_of_nonneg_left (hG_sub.trans h_L1_Lr) (one_div_nonneg.2 h1α.le)
      dsimp [excessMomentObj]; linarith
    have hc_neg : 1 - 1 / (1 - α) < 0 := by
      have hgt1 : 1 < 1 / (1 - α) := (one_lt_div h1α).2 (by linarith [hα.1])
      linarith
    have hbot : Tendsto (excessMomentObj α r G P) atBot atTop :=
      tendsto_atTop_mono hlow
        (tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atBot_of_neg hc_neg))
    exact ⟨htop, hbot⟩
  exact ⟨hF_conv, hF_coer, hF_cont.lowerSemicontinuous⟩

private lemma excessMomentObj_isWeakLipschitzAt {Z : Type*} [MeasurableSpace Z]
    [MeasurableSingletonClass Z] {N : ℕ} (Z_data : Fin N → Z) {μ : Fin N → ℝ}
    (hμ : MeasureTheory.IsWeightVec μ) {d : Z → Z → ℝ≥0∞} (hd : IsCostFunction d) {r : ℝ}
    (hr : 1 ≤ r) {α L_G : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hLG : 0 < L_G)
    {G : Z → ℝ} (hG_meas : Measurable G) (hG_lip : IsWeakLipschitzAt d (Set.range Z_data) L_G G)
    (t : ℝ) :
    IsWeakLipschitzAt
      (fun P Q : ProbabilityMeasure Z ↦ wassersteinDiscrepancy d r P.toMeasure Q.toMeasure)
      {⟨MeasureTheory.finiteProbMeasure Z_data μ,
        MeasureTheory.isProbabilityMeasure_finiteProbMeasure Z_data hμ⟩}
      (1 / (1 - α) * L_G) (fun P ↦ excessMomentObj α r G P t) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have h1α : 0 < 1 - α := sub_pos.2 hα.2
  have hcoeff_pos : 0 < 1 / (1 - α) * L_G := mul_pos (one_div_pos.2 h1α) hLG
  let P_N : Measure Z := MeasureTheory.finiteProbMeasure Z_data μ
  have hPN_prob : IsProbabilityMeasure P_N :=
    MeasureTheory.isProbabilityMeasure_finiteProbMeasure Z_data hμ
  let P_N_prob : ProbabilityMeasure Z := ⟨P_N, hPN_prob⟩
  refine ⟨hcoeff_pos.le, fun Q hQ P ↦ ?_⟩
  rw [Set.mem_singleton_iff.1 hQ]
  by_cases hW_top : wassersteinDiscrepancy d r P.toMeasure P_N = ⊤
  · change ENNReal.ofReal |excessMomentObj α r G P t - excessMomentObj α r G P_N_prob t| ≤
      ENNReal.ofReal (1 / (1 - α) * L_G) * wassersteinDiscrepancy d r P.toMeasure P_N
    rw [hW_top, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.2 hcoeff_pos)]; exact le_top
  · set W := wassersteinDiscrepancy d r P.toMeasure P_N
    let w : ℝ := W.toReal
    have hw_nn : 0 ≤ w := ENNReal.toReal_nonneg
    have hw_eq : ENNReal.ofReal w = W := ENNReal.ofReal_toReal hW_top
    have hP_ball : P ∈ wassersteinBall d r P_N w := by rw [mem_wassersteinBall_iff, hw_eq]
    let ψ : Z → ℝ := fun z ↦ max (G z - t) 0
    have hψ_meas : Measurable ψ := (hG_meas.sub_const t).max measurable_const
    have hψ_lip : IsWeakLipschitzAt d (Set.range Z_data) L_G ψ :=
      isWeakLipschitzAt_excess_pos hG_lip t
    have hP_int : Integrable (fun z ↦ ψ z ^ r) P.toMeasure :=
      integrable_rpow_of_mem_wassersteinBall Z_data hμ hd hr hw_nn hψ_meas
        (Or.inr fun _ ↦ le_max_right _ _) hψ_lip hP_ball
    have hPN_int : Integrable (fun z ↦ ψ z ^ r) P_N :=
      MeasureTheory.integrable_finiteProbMeasure Z_data μ _
    let A : ℝ := (∫ z, ψ z ^ r ∂P.toMeasure) ^ (1 / r)
    let B : ℝ := (∫ z, ψ z ^ r ∂P_N) ^ (1 / r)
    have hA_nn : 0 ≤ A :=
      Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (le_max_right _ _) r) _
    have hB_nn : 0 ≤ B :=
      Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (le_max_right _ _) r) _
    have hstep : ∀ ε : ℝ, 0 < ε → |A - B| ≤ L_G * (w + ε) := fun ε hε ↦ by
      have hlt_enn : W < ENNReal.ofReal (w + ε) := by
        rw [← hw_eq]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
      have hlt_cost : TauCeti.transportCost (fun p : Z × Z ↦ d p.1 p.2 ^ r) P.toMeasure P_N <
          ENNReal.ofReal ((w + ε) ^ r) := by
        rw [← wassersteinDiscrepancy_rpow_eq_transportCost d hr0,
          ← ENNReal.ofReal_rpow_of_nonneg (by linarith) hr0.le]
        exact ENNReal.rpow_lt_rpow hlt_enn hr0
      obtain ⟨π, hπ, hcost⟩ := TauCeti.transportCost_lt_iff.1 hlt_cost
      have _ : IsProbabilityMeasure π := hπ.isProbabilityMeasure
      let p_exp : ℝ≥0∞ := ENNReal.ofReal r
      have hp1 : 1 ≤ p_exp := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hr
      have hp0 : p_exp ≠ 0 := (zero_lt_one.trans_le hp1).ne'
      let u : Z × Z → ℝ := fun q ↦ ψ q.2
      let v : Z × Z → ℝ := fun q ↦ ψ q.1
      have hℓ_meas : Measurable fun z ↦ ψ z ^ r :=
        (Real.continuous_rpow_const hr0.le).measurable.comp hψ_meas
      have hu_int : Integrable (fun q ↦ u q ^ r) π :=
        (hπ.measurePreserving_snd.integrable_comp (hℓ_meas.aestronglyMeasurable)).2 hPN_int
      have hv_int : Integrable (fun q ↦ v q ^ r) π :=
        (hπ.measurePreserving_fst.integrable_comp (hℓ_meas.aestronglyMeasurable)).2 hP_int
      have hu_norm : eLpNorm u p_exp π = ENNReal.ofReal B := by
        rw [eLpNorm_nonneg_eq_ofReal_rpow (f := u) π hr (hψ_meas.comp measurable_snd)
          (fun _ ↦ le_max_right _ _) hu_int,
          hπ.integral_comp_snd hℓ_meas.aestronglyMeasurable]
      have hv_norm : eLpNorm v p_exp π = ENNReal.ofReal A := by
        rw [eLpNorm_nonneg_eq_ofReal_rpow (f := v) π hr (hψ_meas.comp measurable_fst)
          (fun _ ↦ le_max_right _ _) hv_int,
          hπ.integral_comp_fst hℓ_meas.aestronglyMeasurable]
      have hae_range := ae_snd_mem_range_of_isCoupling_finiteProbMeasure_minimax Z_data μ hπ
      have hdiff_norm : eLpNorm (v - u) p_exp π ≤ ENNReal.ofReal (L_G * (w + ε)) := by
        have hdm : AEStronglyMeasurable (v - u) π :=
          ((hψ_meas.comp measurable_fst).sub (hψ_meas.comp measurable_snd)).aestronglyMeasurable
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hdm,
          ENNReal.toReal_ofReal hr0.le]
        have h1 : ∫⁻ q, ‖(v - u) q‖ₑ ^ r ∂π ≤
            ENNReal.ofReal (L_G ^ r) * ENNReal.ofReal ((w + ε) ^ r) := calc
          ∫⁻ q, ‖(v - u) q‖ₑ ^ r ∂π
            ≤ ∫⁻ q, ENNReal.ofReal (L_G ^ r) * d q.1 q.2 ^ r ∂π := by
              refine lintegral_mono_ae (hae_range.mono fun q hq ↦ ?_)
              simp only [Pi.sub_apply, v, u]
              rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_rpow_of_nonneg hLG.le hr0.le,
                ← ENNReal.mul_rpow_of_nonneg _ _ hr0.le]
              exact ENNReal.rpow_le_rpow (hψ_lip.bound hq q.1) hr0.le
          _ = ENNReal.ofReal (L_G ^ r) * ∫⁻ q, d q.1 q.2 ^ r ∂π :=
              lintegral_const_mul _ (hd.measurable.pow_const r)
          _ ≤ ENNReal.ofReal (L_G ^ r) * ENNReal.ofReal ((w + ε) ^ r) := by gcongr
        calc
          (∫⁻ q, ‖(v - u) q‖ₑ ^ r ∂π) ^ (1 / r)
            ≤ (ENNReal.ofReal (L_G ^ r) * ENNReal.ofReal ((w + ε) ^ r)) ^ (1 / r) :=
              ENNReal.rpow_le_rpow h1 (by positivity)
          _ = ENNReal.ofReal (L_G * (w + ε)) := by
              rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hLG.le r),
                ← Real.mul_rpow hLG.le (by linarith),
                ENNReal.ofReal_rpow_of_nonneg
                  (Real.rpow_nonneg (mul_nonneg hLG.le (by linarith)) r) (by positivity),
                ← Real.rpow_mul (mul_nonneg hLG.le (by linarith)), mul_one_div_cancel hr0.ne',
                Real.rpow_one]
      have hdiff_symm : eLpNorm (u - v) p_exp π = eLpNorm (v - u) p_exp π := by
        rw [← neg_sub v u, eLpNorm_neg]
      have hv_le : A ≤ B + L_G * (w + ε) := by
        have htri : eLpNorm v p_exp π ≤ eLpNorm u p_exp π + eLpNorm (v - u) p_exp π := by
          simpa [add_sub_cancel] using eLpNorm_add_le (f := u) (g := v - u) hp1
        have htri' := htri.trans (add_le_add le_rfl hdiff_norm)
        rw [hv_norm, hu_norm, ← ENNReal.ofReal_add hB_nn (mul_nonneg hLG.le (by linarith))] at htri'
        exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg hB_nn (mul_nonneg hLG.le (by linarith)))).1
          htri'
      have hu_le : B ≤ A + L_G * (w + ε) := by
        have htri : eLpNorm u p_exp π ≤ eLpNorm v p_exp π + eLpNorm (u - v) p_exp π := by
          simpa [add_sub_cancel] using eLpNorm_add_le (f := v) (g := u - v) hp1
        rw [hdiff_symm] at htri
        have htri' := htri.trans (add_le_add le_rfl hdiff_norm)
        rw [hu_norm, hv_norm, ← ENNReal.ofReal_add hA_nn (mul_nonneg hLG.le (by linarith))] at htri'
        exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg hA_nn (mul_nonneg hLG.le (by linarith)))).1
          htri'
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have hAB_le : |A - B| ≤ L_G * w := by
      have hcont : Continuous fun s : ℝ ↦ L_G * (w + s) := by fun_prop
      have htend : Tendsto (fun n : ℕ ↦ L_G * (w + 1 / ((n : ℝ) + 1))) atTop
          (nhds (L_G * (w + 0))) :=
        (hcont.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using ge_of_tendsto' htend fun n ↦ hstep (1 / ((n : ℝ) + 1)) (by positivity)
    have hdiff_obj : |excessMomentObj α r G P t - excessMomentObj α r G P_N_prob t| =
        1 / (1 - α) * |A - B| := by
      rw [show excessMomentObj α r G P t - excessMomentObj α r G P_N_prob t =
          1 / (1 - α) * (A - B) by dsimp [excessMomentObj, A, B, P_N_prob, P_N]; ring,
        abs_mul, abs_of_pos (one_div_pos.2 h1α)]
    change ENNReal.ofReal |excessMomentObj α r G P t - excessMomentObj α r G P_N_prob t| ≤
      ENNReal.ofReal (1 / (1 - α) * L_G) * W
    rw [← hw_eq, ← ENNReal.ofReal_mul hcoeff_pos.le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hdiff_obj]
    nlinarith [one_div_pos.2 h1α]

private lemma sSup_rpow_one_div_image {A : Set ℝ} (hAne : A.Nonempty) (hbdd : BddAbove A)
    (hnn : ∀ x ∈ A, 0 ≤ x) {r : ℝ} (hr : 0 < r) :
    sSup ((fun x : ℝ ↦ x ^ (1 / r)) '' A) = sSup A ^ (1 / r) := by
  have hsSup_nn : 0 ≤ sSup A := by
    obtain ⟨x₀, hx₀⟩ := hAne; exact (hnn x₀ hx₀).trans (le_csSup hbdd hx₀)
  have hbdd_pow : BddAbove ((fun x : ℝ ↦ x ^ (1 / r)) '' A) := by
    refine ⟨sSup A ^ (1 / r), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact Real.rpow_le_rpow (hnn x hx) (le_csSup hbdd hx) (by positivity)
  refine le_antisymm (csSup_le (hAne.image _) ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩; exact Real.rpow_le_rpow (hnn x hx) (le_csSup hbdd hx) (by positivity)
  · set M := sSup ((fun x : ℝ ↦ x ^ (1 / r)) '' A)
    have hM_nn : 0 ≤ M := by
      obtain ⟨x₀, hx₀⟩ := hAne
      exact (Real.rpow_nonneg (hnn x₀ hx₀) _).trans (le_csSup hbdd_pow ⟨x₀, hx₀, rfl⟩)
    have hA_le : sSup A ≤ M ^ r := by
      refine csSup_le hAne fun x hx ↦ ?_
      have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (hnn x hx) _)
        (le_csSup hbdd_pow ⟨x, hx, rfl⟩) hr.le
      rwa [← Real.rpow_mul (hnn x hx), one_div_mul_cancel hr.ne', Real.rpow_one] at h2
    have h3 := Real.rpow_le_rpow hsSup_nn hA_le (by positivity : 0 ≤ 1 / r)
    rwa [← Real.rpow_mul hM_nn, mul_one_div_cancel hr.ne', Real.rpow_one] at h3

private lemma sInf_range_add_const (f : ℝ → ℝ) (hbdd : BddBelow (Set.range f)) (c : ℝ) :
    sInf (Set.range fun t : ℝ ↦ f t + c) = sInf (Set.range f) + c := by
  have hf : IsGLB (Set.range f) (sInf (Set.range f)) := isGLB_csInf (Set.range_nonempty f) hbdd
  refine IsGLB.csInf_eq ⟨?_, fun l hl ↦ ?_⟩ (Set.range_nonempty _)
  · rintro _ ⟨t, rfl⟩
    dsimp only
    linarith [hf.1 ⟨t, rfl⟩]
  · have hl' : l - c ∈ lowerBounds (Set.range f) := by
      rintro _ ⟨t, rfl⟩
      exact sub_le_iff_le_add.2 (hl ⟨t, rfl⟩)
    exact sub_le_iff_le_add.1 (hf.2 hl')

private lemma sSup_higherMomentRisk_wassersteinBall_eq_of_pos {Z : Type*} [MeasurableSpace Z]
    [MeasurableSingletonClass Z] {N : ℕ} (Z_data : Fin N → Z) {μ : Fin N → ℝ}
    (hμ : MeasureTheory.IsWeightVec μ) {d : Z → Z → ℝ≥0∞} (hd : IsCostFunction d) {r : ℝ}
    (hr : 1 ≤ r) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {δ : ℝ} (hδ : 0 < δ)
    {L_G : ℝ} (hLG : 0 < L_G) {G : Z → ℝ} (hG_meas : Measurable G)
    (hG_lip : IsWeakLipschitzAt d (Set.range Z_data) L_G G)
    (h_trunc : ∀ t : ℝ,
      wdroWorstCaseReal d r (MeasureTheory.finiteProbMeasure Z_data μ) δ
          (fun z ↦ max (G z - t) 0 ^ r) =
        ((∫ z, max (G z - t) 0 ^ r ∂MeasureTheory.finiteProbMeasure Z_data μ) ^ (1 / r) +
          L_G * δ) ^ r) :
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    sSup ((fun P : ProbabilityMeasure Z ↦ higherMomentRisk P.toMeasure α r G) ''
        wassersteinBall d r P_N δ) =
      higherMomentRisk P_N α r G + 1 / (1 - α) * L_G * δ := by
  dsimp only
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have h1α : 0 < 1 - α := sub_pos.2 hα.2
  let P_N : Measure Z := MeasureTheory.finiteProbMeasure Z_data μ
  have hPN_prob : IsProbabilityMeasure P_N :=
    MeasureTheory.isProbabilityMeasure_finiteProbMeasure Z_data hμ
  let P_N_prob : ProbabilityMeasure Z := ⟨P_N, hPN_prob⟩
  let B := wassersteinBall d r P_N δ
  have hconc := excessMomentObj_isConcavelikeOn Z_data hμ hd hr hδ.le hα hG_meas hG_lip
  have hP := fun P (hPm : P ∈ B) ↦
    excessMomentObj_convex_coercive_lsc Z_data hμ hd hr hδ.le hα hG_meas hG_lip hPm
  have hLip := excessMomentObj_isWeakLipschitzAt Z_data hμ hd hr hα hLG hG_meas hG_lip
  have h_exch := sSup_iInf_eq_iInf_sSup_wassersteinBall (P₀ := P_N_prob) hd hr hδ
    (mul_pos (one_div_pos.2 h1α) hLG) hconc hP hLip
  have hLHS :
      (fun P : ProbabilityMeasure Z ↦ sInf (Set.range (excessMomentObj α r G P))) '' B =
        (fun P : ProbabilityMeasure Z ↦ higherMomentRisk P.toMeasure α r G) '' B := by
    ext y
    simp only [Set.mem_image, higherMomentRisk_def]
    rfl
  have hRHS_fun : (fun t : ℝ ↦ sSup ((fun P ↦ excessMomentObj α r G P t) '' B)) =
      fun t : ℝ ↦ excessMomentObj α r G P_N_prob t + 1 / (1 - α) * L_G * δ := by
    ext t
    let ψ : Z → ℝ := fun z ↦ max (G z - t) 0
    have hψ_meas : Measurable ψ := (hG_meas.sub_const t).max measurable_const
    have hψ_lip : IsWeakLipschitzAt d (Set.range Z_data) L_G ψ :=
      isWeakLipschitzAt_excess_pos hG_lip t
    obtain ⟨hbdd_pow, hB_ne⟩ := bddAbove_integral_rpow_wassersteinBall Z_data hμ hd hr hδ.le
      hψ_meas (Or.inr fun _ ↦ le_max_right _ _) hψ_lip
    let g : ProbabilityMeasure Z → ℝ := fun P ↦ ∫ z, ψ z ^ r ∂P.toMeasure
    have hg_nn : ∀ x ∈ g '' B, 0 ≤ x := by
      rintro _ ⟨P, _, rfl⟩; exact integral_nonneg fun _ ↦ Real.rpow_nonneg (le_max_right _ _) r
    have hpow_sup := sSup_rpow_one_div_image (hB_ne.image g) hbdd_pow hg_nn hr0
    have himg_eq : (fun P ↦ excessMomentObj α r G P t) '' B =
        (fun y : ℝ ↦ t + 1 / (1 - α) * y) '' ((fun x : ℝ ↦ x ^ (1 / r)) '' (g '' B)) := by
      ext y; simp only [Set.mem_image, exists_exists_and_eq_and]; rfl
    have h_bdd_inner : BddAbove ((fun x : ℝ ↦ x ^ (1 / r)) '' (g '' B)) := by
      refine ⟨sSup (g '' B) ^ (1 / r), ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      exact Real.rpow_le_rpow (hg_nn x hx) (le_csSup hbdd_pow hx) (by positivity)
    have h_img_sup : sSup ((fun P ↦ excessMomentObj α r G P t) '' B) =
        t + 1 / (1 - α) * (wdroWorstCaseReal d r P_N δ (fun z ↦ ψ z ^ r)) ^ (1 / r) := by
      rw [himg_eq]
      have h_affine : sSup ((fun y : ℝ ↦ t + 1 / (1 - α) * y) ''
          ((fun x : ℝ ↦ x ^ (1 / r)) '' (g '' B))) =
          t + 1 / (1 - α) * sSup ((fun x : ℝ ↦ x ^ (1 / r)) '' (g '' B)) := by
        have hbase := isLUB_csSup ((hB_ne.image g).image _) h_bdd_inner
        refine IsLUB.csSup_eq ⟨?_, fun b hb ↦ ?_⟩ (((hB_ne.image g).image _).image _)
        · rintro _ ⟨u, hu, rfl⟩
          exact add_le_add_right (mul_le_mul_of_nonneg_left (hbase.1 hu) (by positivity)) t
        · have hb' : (b - t) / (1 / (1 - α)) ∈
              upperBounds ((fun x : ℝ ↦ x ^ (1 / r)) '' (g '' B)) := fun u hu ↦
            (le_div_iff₀ (one_div_pos.2 h1α)).2 (by have hbu := hb ⟨u, hu, rfl⟩; linarith)
          have h1 := hbase.2 hb'
          rw [le_div_iff₀ (one_div_pos.2 h1α)] at h1
          linarith
      rw [h_affine, hpow_sup, wdroWorstCaseReal_def]
    rw [h_img_sup, h_trunc t]
    have hbase_nn : 0 ≤ (∫ z, ψ z ^ r ∂P_N) ^ (1 / r) + L_G * δ :=
      add_nonneg (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (le_max_right _ _) r)
        _) (mul_nonneg hLG.le hδ.le)
    rw [← Real.rpow_mul hbase_nn, mul_one_div_cancel hr0.ne', Real.rpow_one]
    dsimp [excessMomentObj, P_N_prob, ψ]; ring
  have hPN_mem : P_N_prob ∈ B := self_mem_wassersteinBall hd hr P_N_prob δ
  have hbdd_PN : BddBelow (Set.range (excessMomentObj α r G P_N_prob)) :=
    bddBelow_range_of_mem_wassersteinBall (P₀ := P_N_prob) hP hPN_mem
  rw [← hLHS]
  change sSup ((fun P ↦ sInf (Set.range (excessMomentObj α r G P))) ''
      wassersteinBall d r P_N_prob.toMeasure δ) = _
  rw [h_exch]
  change sInf (Set.range fun t : ℝ ↦ sSup ((fun P ↦ excessMomentObj α r G P t) '' B)) = _
  rw [hRHS_fun, sInf_range_add_const _ hbdd_PN]
  rfl

/-- **Zero weak-Lipschitz companion to worst-case Higher-Moment Coherent Risk Measure**: when `G`
is weakly `(0, d)`-Lipschitz at `Set.range Z_data`, `G` is constant so the worst-case
`higherMomentRisk` equals `higherMomentRisk P_N α r G`. -/
theorem sSup_higherMomentRisk_wassersteinBall_eq_of_zero {Z : Type*} [MeasurableSpace Z]
    {N : ℕ} (Z_data : Fin N → Z) {μ : Fin N → ℝ} (hμ : MeasureTheory.IsWeightVec μ)
    {d : Z → Z → ℝ≥0∞} (hd : IsCostFunction d) {r : ℝ} (hr : 1 ≤ r) {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (δ : ℝ) {G : Z → ℝ}
    (hG_lip : IsWeakLipschitzAt d (Set.range Z_data) 0 G) :
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    sSup ((fun P : ProbabilityMeasure Z ↦ higherMomentRisk P.toMeasure α r G) ''
        wassersteinBall d r P_N δ) =
      higherMomentRisk P_N α r G := by
  dsimp only
  let P_N : Measure Z := MeasureTheory.finiteProbMeasure Z_data μ
  have hPN_prob : IsProbabilityMeasure P_N :=
    MeasureTheory.isProbabilityMeasure_finiteProbMeasure Z_data hμ
  let P_N_prob : ProbabilityMeasure Z := ⟨P_N, hPN_prob⟩
  let i₀ : Fin N := hμ.nonempty.some
  have hconst : G = fun _ ↦ G (Z_data i₀) := funext fun z ↦
    eq_const_of_isWeakLipschitzAt_zero ⟨Z_data i₀, Set.mem_range_self i₀⟩ hG_lip z (Z_data i₀)
  obtain ⟨P₀, hP₀⟩ := nonempty_wassersteinBall hd hr P_N_prob δ
  have himg : ((fun P : ProbabilityMeasure Z ↦ higherMomentRisk P.toMeasure α r G) ''
      wassersteinBall d r P_N δ) = {G (Z_data i₀)} := by
    ext y; simp only [Set.mem_image, Set.mem_singleton_iff]
    exact ⟨fun ⟨P, _, hy⟩ ↦ by rw [← hy, hconst, higherMomentRisk_const P.toMeasure hα hr],
      fun hy ↦ ⟨P₀, hP₀, by rw [hy, hconst, higherMomentRisk_const P₀.toMeasure hα hr]⟩⟩
  rw [himg, csSup_singleton, hconst, higherMomentRisk_const P_N hα hr]

/-- **Worst-case Higher-Moment Coherent Risk Measure**: under a cost function `d`, exponent
`1 ≤ r`, confidence level `α ∈ Set.Ioo 0 1`, radius `0 < δ`, measurable `G` that is weakly
`(L_G, d)`-Lipschitz at `Set.range Z_data` (`0 ≤ L_G`), and exact truncation-loss equivalence
`h_trunc`, the worst-case `higherMomentRisk` over `wassersteinBall d r P_N δ` equals
`higherMomentRisk P_N α r G + 1 / (1 - α) * L_G * δ`. -/
theorem sSup_higherMomentRisk_wassersteinBall_eq {Z : Type*} [MeasurableSpace Z]
    [MeasurableSingletonClass Z] {N : ℕ} (Z_data : Fin N → Z) {μ : Fin N → ℝ}
    (hμ : MeasureTheory.IsWeightVec μ) {d : Z → Z → ℝ≥0∞} (hd : IsCostFunction d) {r : ℝ}
    (hr : 1 ≤ r) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {δ : ℝ} (hδ : 0 < δ)
    {L_G : ℝ} {G : Z → ℝ} (hG_meas : Measurable G)
    (hG_lip : IsWeakLipschitzAt d (Set.range Z_data) L_G G)
    (h_trunc : ∀ t : ℝ,
      wdroWorstCaseReal d r (MeasureTheory.finiteProbMeasure Z_data μ) δ
          (fun z ↦ max (G z - t) 0 ^ r) =
        ((∫ z, max (G z - t) 0 ^ r ∂MeasureTheory.finiteProbMeasure Z_data μ) ^ (1 / r) +
          L_G * δ) ^ r) :
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    sSup ((fun P : ProbabilityMeasure Z ↦ higherMomentRisk P.toMeasure α r G) ''
        wassersteinBall d r P_N δ) =
      higherMomentRisk P_N α r G + 1 / (1 - α) * L_G * δ := by
  rcases eq_or_lt_of_le hG_lip.nonneg with h0 | hLG
  · subst h0
    simpa only [mul_zero, zero_mul, add_zero] using
      sSup_higherMomentRisk_wassersteinBall_eq_of_zero Z_data hμ hd hr hα δ hG_lip
  · exact sSup_higherMomentRisk_wassersteinBall_eq_of_pos Z_data hμ hd hr hα hδ hLG hG_meas hG_lip
      h_trunc

/-- **Worst-case Expected Shortfall (`CVaR`)**: under a cost function `d`, confidence level
`α ∈ Set.Ioo 0 1`, radius `0 < δ`, measurable `G` that is weakly `(L_G, d)`-Lipschitz at
`Set.range Z_data` (`0 ≤ L_G`), and exact positive-part truncation equivalence `h_trunc`, the
worst-case `ProbabilityTheory.rvExpectedShortfall` over `wassersteinBall d 1 P_N δ` equals
`ProbabilityTheory.rvExpectedShortfall P_N α G + 1 / (1 - α) * L_G * δ`. -/
theorem sSup_rvExpectedShortfall_wassersteinBall_eq {Z : Type*} [MeasurableSpace Z]
    [MeasurableSingletonClass Z] {N : ℕ} (Z_data : Fin N → Z) {μ : Fin N → ℝ}
    (hμ : MeasureTheory.IsWeightVec μ) {d : Z → Z → ℝ≥0∞} (hd : IsCostFunction d)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {δ : ℝ} (hδ : 0 < δ)
    {L_G : ℝ} {G : Z → ℝ} (hG_meas : Measurable G)
    (hG_lip : IsWeakLipschitzAt d (Set.range Z_data) L_G G)
    (h_trunc : ∀ t : ℝ,
      wdroWorstCaseReal d 1 (MeasureTheory.finiteProbMeasure Z_data μ) δ
          (fun z ↦ max (G z - t) 0) =
        ∫ z, max (G z - t) 0 ∂MeasureTheory.finiteProbMeasure Z_data μ + L_G * δ) :
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    sSup ((fun P : ProbabilityMeasure Z ↦ ProbabilityTheory.rvExpectedShortfall P.toMeasure α G) ''
        wassersteinBall d 1 P_N δ) =
      ProbabilityTheory.rvExpectedShortfall P_N α G + 1 / (1 - α) * L_G * δ := by
  dsimp only
  let P_N : Measure Z := MeasureTheory.finiteProbMeasure Z_data μ
  have _ : IsProbabilityMeasure P_N :=
    MeasureTheory.isProbabilityMeasure_finiteProbMeasure Z_data hμ
  have h_trunc1 : ∀ t : ℝ,
      wdroWorstCaseReal d 1 P_N δ (fun z ↦ max (G z - t) 0 ^ (1 : ℝ)) =
        ((∫ z, max (G z - t) 0 ^ (1 : ℝ) ∂P_N) ^ (1 / (1 : ℝ)) + L_G * δ) ^ (1 : ℝ) := by
    intro t; simp only [Real.rpow_one, div_self one_ne_zero]; exact h_trunc t
  have h_main := sSup_higherMomentRisk_wassersteinBall_eq Z_data hμ hd le_rfl hα hδ hG_meas
    hG_lip h_trunc1
  have himg : ((fun P : ProbabilityMeasure Z ↦ higherMomentRisk P.toMeasure α 1 G) ''
      wassersteinBall d 1 P_N δ) =
      ((fun P : ProbabilityMeasure Z ↦ ProbabilityTheory.rvExpectedShortfall P.toMeasure α G) ''
        wassersteinBall d 1 P_N δ) := by
    ext y; simp only [Set.mem_image]
    constructor
    · rintro ⟨P, hP_mem, rfl⟩
      exact ⟨P, hP_mem, (higherMomentRisk_one_eq_rvExpectedShortfall P.toMeasure hα
        (integrable_of_mem_wassersteinBall Z_data hμ hd le_rfl hδ.le hG_meas hG_lip hP_mem)).symm⟩
    · rintro ⟨P, hP_mem, rfl⟩
      exact ⟨P, hP_mem, higherMomentRisk_one_eq_rvExpectedShortfall P.toMeasure hα
        (integrable_of_mem_wassersteinBall Z_data hμ hd le_rfl hδ.le hG_meas hG_lip hP_mem)⟩
  rw [← himg, h_main, higherMomentRisk_one_eq_rvExpectedShortfall P_N hα
    (MeasureTheory.integrable_finiteProbMeasure Z_data μ G)]

/-- **Zero weak-Lipschitz companion to worst-case Expected Shortfall (`CVaR`)**: when `G` is
weakly `(0, d)`-Lipschitz at `Set.range Z_data`, `G` is constant so the worst-case
`ProbabilityTheory.rvExpectedShortfall` equals `ProbabilityTheory.rvExpectedShortfall P_N α G`. -/
theorem sSup_rvExpectedShortfall_wassersteinBall_eq_of_zero {Z : Type*} [MeasurableSpace Z]
    {N : ℕ} (Z_data : Fin N → Z) {μ : Fin N → ℝ} (hμ : MeasureTheory.IsWeightVec μ)
    {d : Z → Z → ℝ≥0∞} (hd : IsCostFunction d) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (δ : ℝ) {G : Z → ℝ} (hG_lip : IsWeakLipschitzAt d (Set.range Z_data) 0 G) :
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    sSup ((fun P : ProbabilityMeasure Z ↦ ProbabilityTheory.rvExpectedShortfall P.toMeasure α G) ''
        wassersteinBall d 1 P_N δ) =
      ProbabilityTheory.rvExpectedShortfall P_N α G := by
  dsimp only
  let P_N : Measure Z := MeasureTheory.finiteProbMeasure Z_data μ
  have hPN_prob : IsProbabilityMeasure P_N :=
    MeasureTheory.isProbabilityMeasure_finiteProbMeasure Z_data hμ
  let P_N_prob : ProbabilityMeasure Z := ⟨P_N, hPN_prob⟩
  let i₀ : Fin N := hμ.nonempty.some
  have hconst : G = fun _ ↦ G (Z_data i₀) := funext fun z ↦
    eq_const_of_isWeakLipschitzAt_zero ⟨Z_data i₀, Set.mem_range_self i₀⟩ hG_lip z (Z_data i₀)
  obtain ⟨P₀, hP₀⟩ := nonempty_wassersteinBall hd le_rfl P_N_prob δ
  have himg : ((fun P : ProbabilityMeasure Z ↦
      ProbabilityTheory.rvExpectedShortfall P.toMeasure α G) '' wassersteinBall d 1 P_N δ) =
      {G (Z_data i₀)} := by
    ext y; simp only [Set.mem_image, Set.mem_singleton_iff]
    exact ⟨fun ⟨P, _, hy⟩ ↦ by rw [← hy, hconst, ProbabilityTheory.rvExpectedShortfall_const hα],
      fun hy ↦ ⟨P₀, hP₀, by rw [hy, hconst, ProbabilityTheory.rvExpectedShortfall_const hα]⟩⟩
  rw [himg, csSup_singleton, hconst, ProbabilityTheory.rvExpectedShortfall_const hα]

end RiskMeasureCorollaries

/-! ### Support vector regression, support vector machine, and higher-moment risk examples -/

section RiskMeasureExamples

private def dotLinearMap {n : ℕ} (β : Fin n → ℝ) : (Fin n → ℝ) →ₗ[ℝ] ℝ where
  toFun x := dotProduct β x
  map_add' x y := dotProduct_add β x y
  map_smul' c x := by simp [dotProduct_smul, smul_eq_mul]

private lemma dotLinearMap_apply {n : ℕ} (β x : Fin n → ℝ) :
    dotLinearMap β x = dotProduct β x := rfl

private lemma measurable_dotLinearMap {n : ℕ} (β : Fin n → ℝ) : Measurable (dotLinearMap β) :=
  Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.mul (measurable_pi_apply i)

private lemma bddAbove_coordExtendedNorm_dotLinearMap {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin n → ℝ)) (β : Fin n → ℝ) :
    BddAbove ((fun x : Fin n → ℝ ↦ |dotLinearMap β x|) '' {x | coordExtendedNorm e x = 1}) := by
  refine ⟨dualNorm e β, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [Set.mem_ofPred_eq, coordExtendedNorm_def, ENNReal.ofReal_eq_one] at hx
  simpa [dotLinearMap_apply, hx] using abs_dotProduct_le_dualNorm_mul_norm_symm e β x

private lemma extDualNorm_coordExtendedNorm_dotLinearMap {n : ℕ} [Nonempty (Fin n)] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin n → ℝ)) (β : Fin n → ℝ) :
    extDualNorm (coordExtendedNorm e) (dotLinearMap β) = dualNorm e β :=
  (extDualNorm_def _ _).trans (sSup_coordExtendedNorm_eq e β)

private def residualLinearMap {n : ℕ} (β : Fin n → ℝ) : ((Fin n → ℝ) × ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.snd ℝ (Fin n → ℝ) ℝ - (dotLinearMap β).comp (LinearMap.fst ℝ (Fin n → ℝ) ℝ)

private lemma residualLinearMap_apply {n : ℕ} (β : Fin n → ℝ) (z : (Fin n → ℝ) × ℝ) :
    residualLinearMap β z = z.2 - dotProduct β z.1 := rfl

private lemma measurable_residualLinearMap {n : ℕ} (β : Fin n → ℝ) :
    Measurable (residualLinearMap β) :=
  measurable_snd.sub ((measurable_dotLinearMap β).comp measurable_fst)

private lemma bddAbove_jointExtendedNorm_residualLinearMap {n : ℕ} {E1 : Type*}
    [NormedAddCommGroup E1] [NormedSpace ℝ E1] (e1 : E1 ≃ₗ[ℝ] (Fin (n + 1) → ℝ))
    (β : Fin n → ℝ) :
    BddAbove ((fun z : (Fin n → ℝ) × ℝ ↦ |residualLinearMap β z|) ''
      {z | jointExtendedNorm e1 z = 1}) := by
  refine ⟨dualNorm e1 (Fin.snoc (-β) 1), ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  rw [Set.mem_ofPred_eq, jointExtendedNorm_def, ENNReal.ofReal_eq_one] at hz
  dsimp only
  rw [residualLinearMap_apply, ← dotProduct_snoc_neg_one β z.1 z.2]
  simpa [hz] using
    abs_dotProduct_le_dualNorm_mul_norm_symm e1 (Fin.snoc (-β) 1) (Fin.snoc z.1 z.2)

private lemma extDualNorm_jointExtendedNorm_residualLinearMap {n : ℕ} {E1 : Type*}
    [NormedAddCommGroup E1] [NormedSpace ℝ E1] (e1 : E1 ≃ₗ[ℝ] (Fin (n + 1) → ℝ))
    (β : Fin n → ℝ) :
    extDualNorm (jointExtendedNorm e1) (residualLinearMap β) = dualNorm e1 (Fin.snoc (-β) 1) :=
  (extDualNorm_def _ _).trans (sSup_jointExtendedNorm_eq e1 β)

/-- **Worst-case Expected Shortfall for `ν`-support vector regression**: for any linear coordinate
identification `e1 : E1 ≃ₗ[ℝ] (Fin (n + 1) → ℝ)` on a normed space `E1`, empirical distribution
`P_N = finiteProbMeasure Z_data μ` on `(Fin n → ℝ) × ℝ`, confidence level `α ∈ Set.Ioo 0 1`,
radius `0 < δ`, and parameter `β : Fin n → ℝ`, the worst-case
`ProbabilityTheory.rvExpectedShortfall` of `|y - ⟨β, x⟩|` over
`wassersteinBall (jointNormCost e1) 1 P_N δ` equals
`ProbabilityTheory.rvExpectedShortfall P_N α (fun z ↦ |z.2 - ⟨β, z.1⟩|) +
  1 / (1 - α) * dualNorm e1 (Fin.snoc (-β) 1) * δ`. -/
theorem sSup_rvExpectedShortfall_jointNormCost_abs_eq {n : ℕ} {E1 : Type*}
    [NormedAddCommGroup E1] [NormedSpace ℝ E1] (e1 : E1 ≃ₗ[ℝ] (Fin (n + 1) → ℝ))
    {N : ℕ} (Z_data : Fin N → (Fin n → ℝ) × ℝ) {μ : Fin N → ℝ}
    (hμ : MeasureTheory.IsWeightVec μ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {δ : ℝ} (hδ : 0 < δ) (β : Fin n → ℝ) :
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    sSup ((fun P : ProbabilityMeasure ((Fin n → ℝ) × ℝ) ↦
        ProbabilityTheory.rvExpectedShortfall P.toMeasure α
          (fun z ↦ |z.2 - dotProduct β z.1|)) ''
      wassersteinBall (jointNormCost e1) 1 P_N δ) =
      ProbabilityTheory.rvExpectedShortfall P_N α (fun z ↦ |z.2 - dotProduct β z.1|) +
        1 / (1 - α) * dualNorm e1 (Fin.snoc (-β) 1) * δ := by
  dsimp only
  let ϒ := jointExtendedNorm e1
  let φ := residualLinearMap β
  have hd_eq : (fun z' z ↦ ϒ (z' - z)) = jointNormCost e1 :=
    funext fun z' ↦ funext fun z ↦ (jointNormCost_def e1 z' z).symm
  have hϒ := isAbsHomogeneous_jointExtendedNorm e1
  have hprop := isProperExtended_jointExtendedNorm e1
  have hϒ_meas : Measurable fun p : ((Fin n → ℝ) × ℝ) × ((Fin n → ℝ) × ℝ) ↦ ϒ (p.1 - p.2) := by
    simpa only [jointNormCost_def] using (isCostFunction_jointNormCost e1).measurable
  have hφ_meas := measurable_residualLinearMap β
  have hker : ∀ z, ϒ z = 0 → φ z = 0 := fun z hz ↦ by
    rw [(jointExtendedNorm_eq_zero_iff e1 z).1 hz, map_zero]
  have hbdd := bddAbove_jointExtendedNorm_residualLinearMap e1 β
  have hext := extDualNorm_jointExtendedNorm_residualLinearMap e1 β
  have hLG := dualNorm_snoc_pos e1 β
  have hG_lip : IsWeakLipschitzAt (jointNormCost e1) (Set.range Z_data)
      (dualNorm e1 (Fin.snoc (-β) 1)) (fun z ↦ |z.2 - dotProduct β z.1|) := by
    have h1 := isWeakLipschitzAt_abs_linear hϒ hprop hker hbdd (Or.inl (hext.symm ▸ hLG))
    rw [hd_eq, hext] at h1; exact h1.mono_set (Set.subset_univ _)
  have h_trunc : ∀ t : ℝ,
      wdroWorstCaseReal (jointNormCost e1) 1 (MeasureTheory.finiteProbMeasure Z_data μ) δ
          (fun z ↦ max (|z.2 - dotProduct β z.1| - t) 0) =
        ∫ z, max (|z.2 - dotProduct β z.1| - t) 0 ∂MeasureTheory.finiteProbMeasure Z_data μ +
          dualNorm e1 (Fin.snoc (-β) 1) * δ := fun t ↦ by
    have h1 := wdroWorstCaseReal_insensitive_linear_rpow Z_data hμ hϒ hprop hϒ_meas hφ_meas hker
      hbdd le_rfl hδ t
    simp only [Real.rpow_one, div_self one_ne_zero] at h1
    have hfun : (fun z : (Fin n → ℝ) × ℝ ↦ max 0 (|φ z| - t)) =
        fun z ↦ max (|z.2 - dotProduct β z.1| - t) 0 :=
      funext fun z ↦ by rw [residualLinearMap_apply, max_comm 0]
    rwa [hd_eq, hext, hfun] at h1
  exact sSup_rvExpectedShortfall_wassersteinBall_eq Z_data hμ (isCostFunction_jointNormCost e1)
    hα hδ (continuous_abs.measurable.comp hφ_meas) hG_lip h_trunc

/-- **Worst-case Expected Shortfall for `ν`-support vector machine on binary labels**: for any
linear coordinate identification `e : E ≃ₗ[ℝ] (Fin n → ℝ)` on a normed space `E`, empirical
distribution `P_N = finiteProbMeasure Z_data μ` on `(Fin n → ℝ) × BinaryLabel`, confidence level
`α ∈ Set.Ioo 0 1`, radius `0 < δ`, and parameter `β : Fin n → ℝ`, the worst-case
`ProbabilityTheory.rvExpectedShortfall` of `-y * ⟨β, x⟩` over
`wassersteinBall (binaryFeatureCost e) 1 P_N δ` equals
`ProbabilityTheory.rvExpectedShortfall P_N α (fun z ↦ -(z.2 : ℝ) * ⟨β, z.1⟩) +
  1 / (1 - α) * dualNorm e β * δ`. -/
theorem sSup_rvExpectedShortfall_binaryFeatureCost_eq {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin n → ℝ))
    {N : ℕ} (Z_data : Fin N → (Fin n → ℝ) × BinaryLabel) {μ : Fin N → ℝ}
    (hμ : MeasureTheory.IsWeightVec μ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {δ : ℝ} (hδ : 0 < δ) (β : Fin n → ℝ) :
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    sSup ((fun P : ProbabilityMeasure ((Fin n → ℝ) × BinaryLabel) ↦
        ProbabilityTheory.rvExpectedShortfall P.toMeasure α
          (fun z ↦ -(z.2 : ℝ) * dotProduct β z.1)) ''
      wassersteinBall (binaryFeatureCost e) 1 P_N δ) =
      ProbabilityTheory.rvExpectedShortfall P_N α
        (fun z ↦ -(z.2 : ℝ) * dotProduct β z.1) +
        1 / (1 - α) * dualNorm e β * δ := by
  dsimp only
  let G : (Fin n → ℝ) × BinaryLabel → ℝ := fun z ↦ -(z.2 : ℝ) * dotProduct β z.1
  by_cases hβ : β = 0
  · have hG_lip : IsWeakLipschitzAt (binaryFeatureCost e) (Set.range Z_data) 0 G :=
      isWeakLipschitzAt_iff.2 ⟨le_rfl, fun z _ z' ↦ by simp [G, hβ]⟩
    rw [sSup_rvExpectedShortfall_wassersteinBall_eq_of_zero Z_data hμ
      (isCostFunction_binaryFeatureCost e) hα δ hG_lip, (dualNorm_eq_zero_iff e β).2 hβ,
      mul_zero, zero_mul, add_zero]
  · have : Nonempty (Fin n) := by
      by_contra hne; rw [not_nonempty_iff] at hne; exact hβ (Subsingleton.elim β 0)
    let ϒ := coordExtendedNorm e
    let φ := dotLinearMap β
    have hd_eq : extBinaryCost ϒ = binaryFeatureCost e :=
      funext fun z' ↦ funext fun z ↦ extBinaryCost_coordExtendedNorm_eq_binaryFeatureCost e z' z
    have hϒ := isAbsHomogeneous_coordExtendedNorm e
    have hprop := isProperExtended_coordExtendedNorm e
    have hϒ_meas := (isCostFunction_coordExtendedNorm_sub e).measurable
    have hφ_meas := measurable_dotLinearMap β
    have hker : ∀ x, ϒ x = 0 → φ x = 0 := fun x hx ↦ by
      rw [(coordExtendedNorm_eq_zero_iff e x).1 hx, map_zero]
    have hbdd := bddAbove_coordExtendedNorm_dotLinearMap e β
    have hext := extDualNorm_coordExtendedNorm_dotLinearMap e β
    have hLG : 0 < dualNorm e β := (dualNorm_pos_iff e β).2 hβ
    have hG_meas : Measurable G :=
      (measurable_subtype_coe.comp measurable_snd).neg.mul (hφ_meas.comp measurable_fst)
    have hG_lip : IsWeakLipschitzAt (binaryFeatureCost e) (Set.range Z_data)
        (dualNorm e β) G := by
      have h1 := isWeakLipschitzAt_neg_binaryLinear hϒ hprop hker hbdd (Or.inl (hext.symm ▸ hLG))
      have hG_eq : (fun z : (Fin n → ℝ) × BinaryLabel ↦ -((z.2 : ℝ) * φ z.1)) = G :=
        funext fun z ↦ (neg_mul (z.2 : ℝ) (dotProduct β z.1)).symm
      rw [hd_eq, hext, hG_eq] at h1; exact h1.mono_set (Set.subset_univ _)
    have h_trunc : ∀ t : ℝ,
        wdroWorstCaseReal (binaryFeatureCost e) 1 (MeasureTheory.finiteProbMeasure Z_data μ) δ
            (fun z ↦ max (G z - t) 0) =
          ∫ z, max (G z - t) 0 ∂MeasureTheory.finiteProbMeasure Z_data μ +
            dualNorm e β * δ := fun t ↦ by
      have h1 := wdroWorstCaseReal_hinge_binaryLinear_rpow Z_data hμ hϒ hprop hϒ_meas hφ_meas hker
        hbdd le_rfl hδ (-t)
      simp only [Real.rpow_one, div_self one_ne_zero] at h1
      have hfun : (fun z : (Fin n → ℝ) × BinaryLabel ↦ max 0 (-t - (z.2 : ℝ) * φ z.1)) =
          fun z ↦ max (G z - t) 0 := funext fun z ↦ by
        dsimp only [G]
        rw [dotLinearMap_apply, max_comm 0, show -t - (z.2 : ℝ) * dotProduct β z.1 =
          -(z.2 : ℝ) * dotProduct β z.1 - t by ring]
      rwa [hd_eq, hext, hfun] at h1
    exact sSup_rvExpectedShortfall_wassersteinBall_eq Z_data hμ
      (isCostFunction_binaryFeatureCost e) hα hδ hG_meas hG_lip h_trunc

/-- **Worst-case Expected Shortfall for `ν`-support vector machine on `(Fin n → ℝ) × ℝ` with
binary empirical labels**: when all empirical labels lie in `binaryLabelSet` (`{-1, 1}`), the
worst-case `ProbabilityTheory.rvExpectedShortfall` of `-y * ⟨β, x⟩` over
`wassersteinBall (featureOnlyCost e) 1 P_N δ` equals
`ProbabilityTheory.rvExpectedShortfall P_N α (fun z ↦ -z.2 * ⟨β, z.1⟩) +
  1 / (1 - α) * dualNorm e β * δ`. -/
theorem sSup_rvExpectedShortfall_featureOnlyCost_of_mem_binaryLabelSet {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin n → ℝ))
    {N : ℕ} (Z_data : Fin N → (Fin n → ℝ) × ℝ) {μ : Fin N → ℝ}
    (hμ : MeasureTheory.IsWeightVec μ) (hlabels : ∀ i, (Z_data i).2 ∈ binaryLabelSet)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {δ : ℝ} (hδ : 0 < δ) (β : Fin n → ℝ) :
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    sSup ((fun P : ProbabilityMeasure ((Fin n → ℝ) × ℝ) ↦
        ProbabilityTheory.rvExpectedShortfall P.toMeasure α
          (fun z ↦ -z.2 * dotProduct β z.1)) ''
      wassersteinBall (featureOnlyCost e) 1 P_N δ) =
      ProbabilityTheory.rvExpectedShortfall P_N α
        (fun z ↦ -z.2 * dotProduct β z.1) +
        1 / (1 - α) * dualNorm e β * δ := by
  dsimp only
  let G : (Fin n → ℝ) × ℝ → ℝ := fun z ↦ -z.2 * dotProduct β z.1
  by_cases hβ : β = 0
  · have hG_lip : IsWeakLipschitzAt (featureOnlyCost e) (Set.range Z_data) 0 G :=
      isWeakLipschitzAt_iff.2 ⟨le_rfl, fun z _ z' ↦ by simp [G, hβ]⟩
    rw [sSup_rvExpectedShortfall_wassersteinBall_eq_of_zero Z_data hμ
      (isCostFunction_featureOnlyCost e) hα δ hG_lip, (dualNorm_eq_zero_iff e β).2 hβ,
      mul_zero, zero_mul, add_zero]
  · have : Nonempty (Fin n) := by
      by_contra hne; rw [not_nonempty_iff] at hne; exact hβ (Subsingleton.elim β 0)
    have hLG : 0 < dualNorm e β := (dualNorm_pos_iff e β).2 hβ
    have habs_y : ∀ i, |(Z_data i).2| = 1 := fun i ↦ by
      rcases (hlabels i : (Z_data i).2 = -1 ∨ (Z_data i).2 = 1) with h | h <;> (rw [h]; norm_num)
    have hsq_y : ∀ i, (Z_data i).2 * (Z_data i).2 = 1 := fun i ↦ by
      rcases (hlabels i : (Z_data i).2 = -1 ∨ (Z_data i).2 = 1) with h | h <;> (rw [h]; norm_num)
    have hG_meas : Measurable G :=
      measurable_snd.neg.mul ((measurable_dotLinearMap β).comp measurable_fst)
    have hG_lip : IsWeakLipschitzAt (featureOnlyCost e) (Set.range Z_data) (dualNorm e β) G := by
      rw [isWeakLipschitzAt_iff]; refine ⟨hLG.le, ?_⟩
      rintro _ ⟨i, rfl⟩ z'
      rw [featureOnlyCost_def, featureOnlyNorm_def, Prod.fst_sub, Prod.snd_sub]
      by_cases hy : z'.2 = (Z_data i).2
      · rw [hy, sub_self, setIndicator_of_mem (Set.mem_singleton (0 : ℝ)), add_zero,
          ← ENNReal.ofReal_mul hLG.le]
        refine ENNReal.ofReal_le_ofReal ?_
        have hdiff : G z' - G (Z_data i) = -(Z_data i).2 * dotProduct β (z'.1 - (Z_data i).1) := by
          dsimp only [G]; rw [hy, dotProduct_sub]; ring
        rw [hdiff, abs_mul, abs_neg, habs_y i, one_mul]
        exact abs_dotProduct_le_dualNorm_mul_norm_symm e β (z'.1 - (Z_data i).1)
      · have hne : z'.2 - (Z_data i).2 ∉ ({0} : Set ℝ) := by simp [sub_eq_zero, hy]
        rw [setIndicator_of_notMem hne, add_top, ENNReal.mul_top (ENNReal.ofReal_pos.2 hLG).ne']
        exact le_top
    obtain ⟨u, hu_norm, hu_dot⟩ := exists_unit_norm_dotProduct_eq_dualNorm e β
    have hβu : dotProduct β u = dualNorm e β := by rwa [dotProduct_comm]
    have hstep : ∀ (i : Fin N) {σ : ℝ}, 0 ≤ σ →
        let z' : (Fin n → ℝ) × ℝ := ((Z_data i).1 - (σ * (Z_data i).2) • u, (Z_data i).2)
        featureOnlyCost e z' (Z_data i) = ENNReal.ofReal σ ∧
          G z' = G (Z_data i) + σ * dualNorm e β := fun i {σ} hσ ↦ by
      dsimp only; refine ⟨?_, ?_⟩
      · rw [featureOnlyCost_def, featureOnlyNorm_def, Prod.fst_sub, Prod.snd_sub, sub_right_comm,
          sub_self, zero_sub, sub_self, setIndicator_of_mem (Set.mem_singleton (0 : ℝ)), add_zero,
          map_neg, map_smul, norm_neg, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hσ,
          habs_y i, mul_one, hu_norm, mul_one]
      · dsimp only [G]; rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, hβu]
        linear_combination (σ * dualNorm e β) * hsq_y i
    have h_trunc : ∀ t : ℝ,
        wdroWorstCaseReal (featureOnlyCost e) 1 (MeasureTheory.finiteProbMeasure Z_data μ) δ
            (fun z ↦ max (G z - t) 0) =
          ∫ z, max (G z - t) 0 ∂MeasureTheory.finiteProbMeasure Z_data μ +
            dualNorm e β * δ := fun t ↦ by
      let ψ : (Fin n → ℝ) × ℝ → ℝ := fun z ↦ max (G z - t) 0
      have hψ_meas : Measurable ψ := (hG_meas.sub_const t).max measurable_const
      have hψ_lip := isWeakLipschitzAt_excess_pos hG_lip t
      have hψ_A2 : IsApproxTightAtRadius (featureOnlyCost e) (Set.range Z_data)
          (dualNorm e β) δ ψ := by
        rw [isApproxTightAtRadius_iff]; rintro ε hε _ ⟨i, rfl⟩
        rcases le_or_gt t (G (Z_data i)) with ht | ht
        · obtain ⟨hd_eq, hG_eq⟩ := hstep i hδ.le
          refine ⟨_, hd_eq.symm.le, hd_eq ▸ ENNReal.ofReal_lt_top, ?_⟩
          rw [hd_eq, ENNReal.toReal_ofReal hδ.le]; dsimp only [ψ]
          rw [hG_eq, max_eq_left (by linarith [mul_pos hδ hLG]), max_eq_left (by linarith)]
          nlinarith [hε.1, hδ]
        · let σ : ℝ := (t - G (Z_data i)) / ε + δ
          have hσ_ge : δ ≤ σ := by
            have hdiv : 0 < (t - G (Z_data i)) / ε := div_pos (by linarith) hε.1
            dsimp [σ]; linarith
          have hσ_pos : 0 < σ := hδ.trans_le hσ_ge
          obtain ⟨hd_eq, hG_eq⟩ := hstep i hσ_pos.le
          refine ⟨_, hd_eq ▸ ENNReal.ofReal_le_ofReal hσ_ge, hd_eq ▸ ENNReal.ofReal_lt_top, ?_⟩
          rw [hd_eq, ENNReal.toReal_ofReal hσ_pos.le]; dsimp only [ψ]
          rw [max_eq_right (by linarith : G (Z_data i) - t ≤ 0), sub_zero, hG_eq]
          have h1 : t - G (Z_data i) ≤ ε * σ := by
            have hdiv : (t - G (Z_data i)) / ε ≤ σ := by dsimp [σ]; linarith
            have hmul := mul_le_mul_of_nonneg_left hdiv hε.1.le
            rwa [mul_div_cancel₀ _ hε.1.ne'] at hmul
          exact (by nlinarith : (dualNorm e β - ε) * σ ≤
            G (Z_data i) + σ * dualNorm e β - t).trans (le_max_left _ 0)
      exact wdroWorstCaseReal_one_eq Z_data hμ (isCostFunction_featureOnlyCost e) hLG hδ hψ_meas
        hψ_lip hψ_A2
    exact sSup_rvExpectedShortfall_wassersteinBall_eq Z_data hμ (isCostFunction_featureOnlyCost e)
      hα hδ hG_meas hG_lip h_trunc

private lemma norm_finOne_singleton_one : ‖(![1] : Fin 1 → ℝ)‖ = 1 :=
  le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ by fin_cases i; norm_num)
    (by simpa using norm_le_pi_norm (![1] : Fin 1 → ℝ) 0)

private lemma dualNorm_refl_finOne_one :
    dualNorm (LinearEquiv.refl ℝ (Fin 1 → ℝ)) ![1] = 1 := by
  let e := LinearEquiv.refl ℝ (Fin 1 → ℝ)
  refine le_antisymm ?_ ?_
  · rw [dualNorm_def]
    refine (Optimization.coordDotFunctional e ![1]).opNorm_le_bound zero_le_one fun x ↦ ?_
    rw [Optimization.coordDotFunctional_apply, Real.norm_eq_abs, LinearEquiv.refl_apply, one_mul]
    simpa [dotProduct] using norm_le_pi_norm x 0
  · have h := abs_dotProduct_le_dualNorm_mul_norm e ![1] (![1] : Fin 1 → ℝ)
    rw [LinearEquiv.refl_apply, norm_finOne_singleton_one, mul_one] at h
    simpa [dotProduct] using h

/-- **Failure of global weak `(‖β‖_*, featureOnlyCost)`-Lipschitzness for `-y * ⟨β, x⟩` on
`(Fin 1 → ℝ) × ℝ`**: with `e = LinearEquiv.refl ℝ (Fin 1 → ℝ)` and `β = ![1]`, the loss
`z ↦ -z.2 * ⟨![1], z.1⟩` violates the `(dualNorm e ![1], featureOnlyCost e)`-weak Lipschitz
inequality between `z = (0, 2)` and `z' = (![1], 2)`. -/
theorem not_isWeakLipschitzAt_nuSvm_real_univ :
    ¬ IsWeakLipschitzAt (featureOnlyCost (LinearEquiv.refl ℝ (Fin 1 → ℝ))) Set.univ
        (dualNorm (LinearEquiv.refl ℝ (Fin 1 → ℝ)) ![1])
        (fun z : (Fin 1 → ℝ) × ℝ ↦ -z.2 * dotProduct ![1] z.1) := by
  intro hLip
  let e := LinearEquiv.refl ℝ (Fin 1 → ℝ)
  let z : (Fin 1 → ℝ) × ℝ := (0, 2)
  let z' : (Fin 1 → ℝ) × ℝ := (![1], 2)
  have hbound := (isWeakLipschitzAt_iff.1 hLip).2 z (Set.mem_univ z) z'
  have hlhs : |(-z'.2 * dotProduct ![1] z'.1) - (-z.2 * dotProduct ![1] z.1)| = 2 := by
    norm_num [z, z', dotProduct]
  have hrhs : featureOnlyCost e z' z = 1 := by
    rw [featureOnlyCost_def, featureOnlyNorm_def]; simp [e, z, z', norm_finOne_singleton_one]
  rw [hlhs, dualNorm_refl_finOne_one, hrhs, ENNReal.ofReal_one, one_mul] at hbound
  have hle : (2 : ℝ) ≤ 1 := (ENNReal.ofReal_le_ofReal_iff zero_le_one).1
    (by simpa only [ENNReal.ofReal_one] using hbound)
  norm_num at hle

/-- **Counterexample to the unrestricted real-label `ν`-support vector machine formula on
`(Fin 1 → ℝ) × ℝ`**: for `e = LinearEquiv.refl ℝ (Fin 1 → ℝ)`, `α = 1 / 2 ∈ Set.Ioo 0 1`,
`δ = 1 > 0`, `β = ![1]`, and the empirical point mass `P_N = finiteProbMeasure ![(0, 0)] ![1]`,
every distribution `P` in `wassersteinBall (featureOnlyCost e) 1 P_N 1` satisfies
`ProbabilityTheory.rvExpectedShortfall P.toMeasure (1 / 2) (fun z ↦ -z.2 * ⟨![1], z.1⟩) = 0`, so
the worst-case Expected Shortfall equals `0`, whereas
`ProbabilityTheory.rvExpectedShortfall P_N (1 / 2) G + 1 / (1 - 1 / 2) * dualNorm e ![1] * 1 = 2`.
-/
theorem ne_sSup_rvExpectedShortfall_featureOnlyCost_real_counterexample :
    let e := LinearEquiv.refl ℝ (Fin 1 → ℝ)
    let α : ℝ := 1 / 2
    let δ : ℝ := 1
    let β : Fin 1 → ℝ := ![1]
    let Z_data : Fin 1 → (Fin 1 → ℝ) × ℝ := ![(0, (0 : ℝ))]
    let μ : Fin 1 → ℝ := ![(1 : ℝ)]
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    let G : (Fin 1 → ℝ) × ℝ → ℝ := fun z ↦ -z.2 * dotProduct β z.1
    MeasureTheory.IsWeightVec μ ∧
      α ∈ Set.Ioo (0 : ℝ) 1 ∧
      0 < δ ∧
      sSup ((fun P : ProbabilityMeasure ((Fin 1 → ℝ) × ℝ) ↦
          ProbabilityTheory.rvExpectedShortfall P.toMeasure α G) ''
        wassersteinBall (featureOnlyCost e) 1 P_N δ) = 0 ∧
      ProbabilityTheory.rvExpectedShortfall P_N α G + 1 / (1 - α) * dualNorm e β * δ = 2 ∧
      sSup ((fun P : ProbabilityMeasure ((Fin 1 → ℝ) × ℝ) ↦
          ProbabilityTheory.rvExpectedShortfall P.toMeasure α G) ''
        wassersteinBall (featureOnlyCost e) 1 P_N δ) ≠
        ProbabilityTheory.rvExpectedShortfall P_N α G + 1 / (1 - α) * dualNorm e β * δ := by
  dsimp only
  let e := LinearEquiv.refl ℝ (Fin 1 → ℝ)
  let α : ℝ := 1 / 2
  let δ : ℝ := 1
  let β : Fin 1 → ℝ := ![1]
  let Z_data : Fin 1 → (Fin 1 → ℝ) × ℝ := ![(0, (0 : ℝ))]
  let μ : Fin 1 → ℝ := ![(1 : ℝ)]
  let P_N := MeasureTheory.finiteProbMeasure Z_data μ
  let G : (Fin 1 → ℝ) × ℝ → ℝ := fun z ↦ -z.2 * dotProduct β z.1
  have hμ : MeasureTheory.IsWeightVec μ := ⟨fun i ↦ by fin_cases i; norm_num [μ], by simp [μ]⟩
  have hα : α ∈ Set.Ioo (0 : ℝ) 1 := by norm_num [α]
  have hδ : 0 < δ := by norm_num [δ]
  have hd := isCostFunction_featureOnlyCost e
  have hG_meas : Measurable G :=
    measurable_snd.neg.mul ((measurable_dotLinearMap β).comp measurable_fst)
  have hES_zero : ∀ P ∈ wassersteinBall (featureOnlyCost e) 1 P_N δ,
      ProbabilityTheory.rvExpectedShortfall P.toMeasure α G = 0 := by
    intro P hP; rw [mem_wassersteinBall_iff] at hP
    have hlt_cost : TauCeti.transportCost (fun p ↦ featureOnlyCost e p.1 p.2 ^ (1 : ℝ))
        P.toMeasure P_N < ⊤ := by
      rw [← wassersteinDiscrepancy_rpow_eq_transportCost (featureOnlyCost e) zero_lt_one,
        ENNReal.rpow_one]
      exact lt_of_le_of_lt hP ENNReal.ofReal_lt_top
    obtain ⟨π, hπ, hcost_lt⟩ := TauCeti.transportCost_lt_iff.1 hlt_cost
    have hae_fin : ∀ᵐ p ∂π, featureOnlyCost e p.1 p.2 ^ (1 : ℝ) < ⊤ :=
      ae_lt_top (hd.measurable.pow_const 1) hcost_lt.ne
    have hae_range := ae_snd_mem_range_of_isCoupling_finiteProbMeasure_minimax Z_data μ hπ
    have hae_G_π : ∀ᵐ p ∂π, G p.1 = 0 := (hae_fin.and hae_range).mono fun p ⟨hfin, hrng⟩ ↦ by
      rw [ENNReal.rpow_one] at hfin
      obtain ⟨i, hi⟩ := hrng; fin_cases i
      have hp2 : p.2.2 = 0 := by simpa [Z_data] using congrArg Prod.snd hi.symm
      have hp1 : p.1.2 = 0 := by
        by_contra hne
        have hnot : p.1.2 - p.2.2 ∉ ({0} : Set ℝ) := by simp [hp2, hne]
        rw [featureOnlyCost_def, featureOnlyNorm_def, Prod.snd_sub,
          setIndicator_of_notMem hnot, add_top] at hfin
        exact lt_irrefl ⊤ hfin
      simp [G, hp1]
    have hae_G : G =ᵐ[P.toMeasure] (fun _ ↦ (0 : ℝ)) := by
      rw [Filter.EventuallyEq, ae_iff]
      have hmeas_set : MeasurableSet {z | ¬ G z = 0} := hG_meas (measurableSet_singleton 0).compl
      rw [← hπ.measure_prod_univ hmeas_set]
      have hset : {z | ¬ G z = 0} ×ˢ (Set.univ : Set ((Fin 1 → ℝ) × ℝ)) =
          {p : ((Fin 1 → ℝ) × ℝ) × ((Fin 1 → ℝ) × ℝ) | ¬ G p.1 = 0} := by ext ⟨z₁, z₂⟩; simp
      rw [hset]; exact ae_iff.1 hae_G_π
    rw [ProbabilityTheory.rvExpectedShortfall_congr_ae hae_G,
      ProbabilityTheory.rvExpectedShortfall_const hα]
  let P_N_prob : ProbabilityMeasure ((Fin 1 → ℝ) × ℝ) :=
    ⟨P_N, MeasureTheory.isProbabilityMeasure_finiteProbMeasure Z_data hμ⟩
  have hPN_mem := self_mem_wassersteinBall hd le_rfl P_N_prob δ
  have hlhs : sSup ((fun P : ProbabilityMeasure ((Fin 1 → ℝ) × ℝ) ↦
      ProbabilityTheory.rvExpectedShortfall P.toMeasure α G) ''
      wassersteinBall (featureOnlyCost e) 1 P_N δ) = 0 := by
    have himg : ((fun P : ProbabilityMeasure ((Fin 1 → ℝ) × ℝ) ↦
        ProbabilityTheory.rvExpectedShortfall P.toMeasure α G) ''
        wassersteinBall (featureOnlyCost e) 1 P_N δ) = {0} := by
      ext y; simp only [Set.mem_image, Set.mem_singleton_iff]
      exact ⟨fun ⟨P, hP, hy⟩ ↦ hy.symm.trans (hES_zero P hP),
        fun hy ↦ ⟨P_N_prob, hPN_mem, hy.symm ▸ hES_zero P_N_prob hPN_mem⟩⟩
    rw [himg, csSup_singleton]
  have hPN_zero : ProbabilityTheory.rvExpectedShortfall P_N α G = 0 := hES_zero P_N_prob hPN_mem
  have hrhs : ProbabilityTheory.rvExpectedShortfall P_N α G +
      1 / (1 - α) * dualNorm e β * δ = 2 := by
    rw [hPN_zero, dualNorm_refl_finOne_one]; norm_num [α, δ]
  refine ⟨hμ, hα, hδ, hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]; norm_num

/-- **Worst-case Higher-Moment Coherent Risk Measure for linear portfolios on `Fin n → ℝ`**: for
any linear coordinate identification `e : E ≃ₗ[ℝ] (Fin n → ℝ)` on a normed space `E`, empirical
distribution `P_N = finiteProbMeasure Z_data μ` on `Fin n → ℝ`, confidence level
`α ∈ Set.Ioo 0 1`, radius `0 < δ`, exponent `1 ≤ r`, and parameter `β : Fin n → ℝ`, the worst-case
`higherMomentRisk` of `z ↦ ⟨β, z⟩` over
`wassersteinBall (fun z' z ↦ coordExtendedNorm e (z' - z)) r P_N δ` equals
`higherMomentRisk P_N α r (fun z ↦ ⟨β, z⟩) + 1 / (1 - α) * dualNorm e β * δ`. -/
theorem sSup_higherMomentRisk_coordExtendedNorm_eq {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin n → ℝ))
    {N : ℕ} (Z_data : Fin N → Fin n → ℝ) {μ : Fin N → ℝ}
    (hμ : MeasureTheory.IsWeightVec μ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {δ : ℝ} (hδ : 0 < δ) {r : ℝ} (hr : 1 ≤ r) (β : Fin n → ℝ) :
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    sSup ((fun P : ProbabilityMeasure (Fin n → ℝ) ↦
        higherMomentRisk P.toMeasure α r (fun z ↦ dotProduct β z)) ''
      wassersteinBall (fun z' z ↦ coordExtendedNorm e (z' - z)) r P_N δ) =
      higherMomentRisk P_N α r (fun z ↦ dotProduct β z) +
        1 / (1 - α) * dualNorm e β * δ := by
  dsimp only
  let d := fun z' z : Fin n → ℝ ↦ coordExtendedNorm e (z' - z)
  let G : (Fin n → ℝ) → ℝ := fun z ↦ dotProduct β z
  by_cases hβ : β = 0
  · have hG_lip : IsWeakLipschitzAt d (Set.range Z_data) 0 G :=
      isWeakLipschitzAt_iff.2 ⟨le_rfl, fun z _ z' ↦ by simp [G, hβ]⟩
    rw [sSup_higherMomentRisk_wassersteinBall_eq_of_zero Z_data hμ
      (isCostFunction_coordExtendedNorm_sub e) hr hα δ hG_lip, (dualNorm_eq_zero_iff e β).2 hβ,
      mul_zero, zero_mul, add_zero]
  · have : Nonempty (Fin n) := by
      by_contra hne; rw [not_nonempty_iff] at hne; exact hβ (Subsingleton.elim β 0)
    let ϒ := coordExtendedNorm e
    let φ := dotLinearMap β
    have hϒ := isAbsHomogeneous_coordExtendedNorm e
    have hprop := isProperExtended_coordExtendedNorm e
    have hϒ_meas := (isCostFunction_coordExtendedNorm_sub e).measurable
    have hφ_meas := measurable_dotLinearMap β
    have hker : ∀ x, ϒ x = 0 → φ x = 0 := fun x hx ↦ by
      rw [(coordExtendedNorm_eq_zero_iff e x).1 hx, map_zero]
    have hbdd := bddAbove_coordExtendedNorm_dotLinearMap e β
    have hext := extDualNorm_coordExtendedNorm_dotLinearMap e β
    have hLG : 0 < dualNorm e β := (dualNorm_pos_iff e β).2 hβ
    have hG_lip : IsWeakLipschitzAt d (Set.range Z_data) (dualNorm e β) G := by
      have h1 := isWeakLipschitzAt_linear hϒ hprop hker hbdd (Or.inl (hext.symm ▸ hLG))
      rw [hext] at h1; exact h1.mono_set (Set.subset_univ _)
    have h_trunc : ∀ t : ℝ,
        wdroWorstCaseReal d r (MeasureTheory.finiteProbMeasure Z_data μ) δ
            (fun z ↦ max (G z - t) 0 ^ r) =
          ((∫ z, max (G z - t) 0 ^ r ∂MeasureTheory.finiteProbMeasure Z_data μ) ^ (1 / r) +
            dualNorm e β * δ) ^ r := fun t ↦ by
      have h1 := wdroWorstCaseReal_hinge_linear_rpow Z_data hμ hϒ hprop hϒ_meas hφ_meas hker hbdd
        hr hδ t
      have hfun : (fun z : Fin n → ℝ ↦ max 0 (φ z - t) ^ r) = fun z ↦ max (G z - t) 0 ^ r :=
        funext fun z ↦ by rw [dotLinearMap_apply, max_comm 0]
      rwa [hext, hfun] at h1
    exact sSup_higherMomentRisk_wassersteinBall_eq Z_data hμ
      (isCostFunction_coordExtendedNorm_sub e) hr hα hδ hφ_meas hG_lip h_trunc

end RiskMeasureExamples

end Papers.arxiv_2402_03942
