module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Rodenkirchen, A. Hoyer, "An Extension of
   Greenwood's Formula to Variances", arXiv:2406.07994, https://arxiv.org/abs/2406.07994.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_07994.ErrataCounterexamples

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Probability.CentralLimitTheorem.RandomWeightLyapunov
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Quantile

/-!
# Counterexamples to Confidence Interval Quantile and Observed Fisher Sign

Formalizes explicit Lean 4 counterexamples to the remaining two compiled-source statement
discrepancies in `KM_Var.tex` (`arXiv:2406.07994`):

1. **One-sided quantile in symmetric Wald CI**: proves the general asymptotic
   coverage limit `if α < 1 / 2 then 1 - 2 * α else 0 ≠ 1 - α` for every `α ∈ (0, 1)` whenever
   the Studentized statistic `(est - θ) / √seSq` converges in distribution to `gaussianReal 0 1`,
   together with concrete refutations on i.i.d. censored draws from `tsiatisIndepLaw`:
   - `paperWaldCI` at `α = 3 / 4` has asymptotic coverage `0 ≠ 1 / 4`;
   - `paperWaldCI` at `α = 1 / 20` has asymptotic coverage
     `2 * cdf (gaussianReal 0 1) (q1 * √(8312 / 485)) - 1 > 19 / 20` (`≠ 19 / 20`);
   - replacing `2 - α` by `1 - α` even alongside the repaired `trueGreenwoodVarEst` at
     `α = 1 / 4` yields asymptotic coverage `1 / 2 ≠ 3 / 4`.
2. **Sign discrepancy in the observed Fisher information matrix**: proves
   `paperObservedFisherMatrix n lamHat * fisherVarCovMatrix n lamHat = -1 ≠ 1` in general and on
   a concrete `k = 1` witness.

## Main declarations

- `Papers.arxiv_2406_07994.erratum_oneSidedQuantile_coverage`: general one-sided quantile
  coverage formula `if α < 1 / 2 then 1 - 2 * α else 0 ≠ 1 - α`.
- `Papers.arxiv_2406_07994.erratum_paperWaldCI_tsiatis_three_quarters`,
  `Papers.arxiv_2406_07994.erratum_paperWaldCI_tsiatis_level05`,
  `Papers.arxiv_2406_07994.erratum_oneSidedRepairedCI_tsiatis`: concrete refutations of
  `\label{eq:ci}` on `tsiatisIndepLaw`.
- `Papers.arxiv_2406_07994.erratum_EFisher2_mul_eq_neg_one`,
  `Papers.arxiv_2406_07994.erratum_EFisher2_ne_inv`: refutations of `\label{eq:EFisher2}`.

## Source correspondence

- `KM_Var.tex` (`arXiv:2406.07994`):
  - Section 3, `\label{eq:ci}`.
  - Appendix 2, `\label{eq:EFisher2}`.

## Formalization Notes

All declarations in this module formalize compiled-source statement discrepancies documented in
`README.md#formalization-notes`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2406_07994

local instance instIsProbabilityMeasureTsiatisProdMeasureCI :
    IsProbabilityMeasure tsiatisProdMeasure := isProbabilityMeasure_tsiatisProdMeasure

section Erratum3OneSidedQuantileCI

private lemma quantile_gaussianReal_neg_of_one_half_lt {α : ℝ} (h0 : 0 < 1 - α) (h1 : 1 - α < 1)
    (hgt : 1 / 2 < α) : (gaussianReal 0 1).quantile (1 - α) < 0 := by
  by_contra! hle
  have hmono := (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone hle
  have hnull : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  rw [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero,
    Measure.cdf_quantile_of_noAtoms (gaussianReal 0 1) h0 h1] at hmono
  linarith

private lemma one_lt_quantile_gaussianReal_level05 :
    1 < (gaussianReal 0 1).quantile (1 - (1 / 20 : ℝ)) := by
  rw [Measure.lt_quantile_iff (gaussianReal 0 1) (by norm_num) (by norm_num)]
  have hpdf := TauCeti.Probability.mul_gaussianPDFReal_add_le_measureReal_Ioi_gaussianReal
    (m := (0 : ℝ)) (s := (1 : ℝ)) (t := (1 : ℝ)) 1 (by norm_num)
  rw [one_mul, show (1 : ℝ) + 1 = 2 by norm_num,
    TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero 1,
    zero_sub, NNReal.coe_one, Real.sqrt_one, div_one,
    TauCeti.Probability.cdf_gaussianReal_zero_one_neg] at hpdf
  have hsqrt_lt : √(2 * Real.pi) < 251 / 100 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith [Real.pi_lt_d4]
  have hexp_lt : Real.exp 2 < (272 / 100 : ℝ) ^ 2 := by
    have h1 : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
    have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add, sq]
    rw [h2]
    exact pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
  have hsqrt_pos : 0 < √(2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hexp2_pos : 0 < Real.exp 2 := Real.exp_pos 2
  have hlb : (1 / 20 : ℝ) < gaussianPDFReal 0 1 2 := by
    rw [gaussianPDFReal_def]
    dsimp only
    rw [NNReal.coe_one, mul_one, sub_zero, show -(2 : ℝ) ^ 2 / (2 * 1) = -2 by norm_num,
      Real.exp_neg, ← mul_inv_rev, mul_comm (Real.exp 2)]
    have hden : √(2 * Real.pi) * Real.exp 2 < 20 := by
      have hm := mul_lt_mul' hsqrt_lt.le hexp_lt hexp2_pos.le (by norm_num)
      linarith
    rw [lt_inv_comm₀ (by norm_num) (mul_pos hsqrt_pos hexp2_pos)]
    linarith
  linarith

private lemma tail_gaussianReal_four_lt :
    1 - cdf (gaussianReal 0 1) 4 < (1 / 40 : ℝ) := by
  have hcdf := TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero 4
  simp only [zero_sub, NNReal.coe_one, Real.sqrt_one, div_one,
    TauCeti.Probability.cdf_gaussianReal_zero_one_neg] at hcdf
  rw [← hcdf]
  have hmono : (gaussianReal 0 1).real (Set.Ioi 4) ≤ (gaussianReal 0 1).real {x : ℝ | 4 ≤ x} :=
    measureReal_mono fun _ h ↦ h.le
  have hmgf := measure_ge_le_exp_mul_mgf (μ := gaussianReal 0 1) (X := id) (t := 4) 4
    (by norm_num) (integrable_exp_mul_gaussianReal 4)
  rw [mgf_id_gaussianReal] at hmgf
  dsimp only at hmgf
  rw [NNReal.coe_one, zero_mul, zero_add, one_mul, ← Real.exp_add] at hmgf
  have hpow : (2 : ℝ) ^ 8 ≤ Real.exp 8 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h8 : Real.exp 8 = Real.exp 1 ^ 8 := by
      rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    rw [h8]
    exact pow_le_pow_left₀ (by norm_num) h2 8
  have hexp_neg : Real.exp (-4 * 4 + 4 ^ 2 / 2) = (Real.exp 8)⁻¹ := by
    rw [show (-4 * 4 + 4 ^ 2 / 2 : ℝ) = -8 by norm_num, Real.exp_neg]
  have hexp_inv : (Real.exp 8)⁻¹ ≤ (2 ^ 8 : ℝ)⁻¹ :=
    inv_anti₀ (by positivity) hpow
  linarith [hmono.trans hmgf]

/-- Exact coverage refutation of `\label{eq:ci}` (one-sided quantile `Φ⁻¹(1 - α)` in a symmetric
Wald confidence interval): if `(est i - θ) / √(seSq i) → gaussianReal 0 1` in distribution and
`seSq i ≤ 0` vanishes in probability, then `est ± Φ⁻¹(1 - α) * √(seSq)` has asymptotic coverage
`if α < 1 / 2 then 1 - 2 * α else 0`, which differs from `1 - α` for every `α ∈ (0, 1)`. -/
theorem erratum_oneSidedQuantile_coverage {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {l : Filter ι} {est seSq : (i : ι) → Ω i → ℝ} {θ α : ℝ}
    (hse_pos : Tendsto (fun i ↦ (P i).real {ω | seSq i ω ≤ 0}) l (𝓝 0))
    (hstud : TendstoInDistribution (fun i ω ↦ (est i ω - θ) / √(seSq i ω)) l
      (id : ℝ → ℝ) P (gaussianReal 0 1))
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    let q1 : ℝ := (gaussianReal 0 1).quantile (1 - α)
    Tendsto (fun i ↦ (P i).real
      {ω | θ ∈ Set.Icc (est i ω - q1 * √(seSq i ω)) (est i ω + q1 * √(seSq i ω))})
      l (𝓝 (if α < 1 / 2 then 1 - 2 * α else 0)) ∧
    (if α < 1 / 2 then 1 - 2 * α else 0) ≠ (1 - α) := by
  intro q1
  have hnull : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hu0 : 0 < 1 - α := by linarith [hα.1, hα.2]
  have hu1 : 1 - α < 1 := by linarith [hα.1]
  have hneq : (if α < 1 / 2 then 1 - 2 * α else 0) ≠ (1 - α) := by
    by_cases h12 : α < 1 / 2
    · rw [ite_eq_left h12]; linarith [hα.1]
    · rw [ite_eq_right h12]; linarith [hα.2]
  refine ⟨?_, hneq⟩
  by_cases h12 : α < 1 / 2
  · rw [ite_eq_left h12]
    have hq_pos : 0 < q1 := by
      dsimp [q1]
      rw [Measure.lt_quantile_iff (gaussianReal 0 1) hu0 hu1,
        TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
      linarith
    have hgt := tendsto_prob_abs_gt_gaussianReal_of_tendstoInDistribution hq_pos.le hstud HasLaw.id
    have hcdf_q : cdf (gaussianReal 0 1) q1 = 1 - α :=
      Measure.cdf_quantile_of_noAtoms (gaussianReal 0 1) hu0 hu1
    have hcdf_neg : cdf (gaussianReal 0 1) (-q1) = α := by
      rw [TauCeti.Probability.cdf_gaussianReal_zero_one_neg, hcdf_q]; ring
    rw [sub_zero, sub_zero, hcdf_q, hcdf_neg,
      show (1 : ℝ) - (1 - α) + α = 2 * α by ring] at hgt
    have hle_lim : Tendsto (fun i ↦ (P i).real
        {ω | |(est i ω - θ) / √(seSq i ω)| ≤ q1}) l (𝓝 (1 - 2 * α)) := by
      have hc := tendsto_const_nhds (x := (1 : ℝ)) |>.sub hgt
      rw [show (1 : ℝ) - 2 * α = 1 - 2 * α by rfl] at hc
      refine hc.congr fun i ↦ ?_
      have hm : AEMeasurable (fun ω ↦ |(est i ω - θ) / √(seSq i ω)|) (P i) :=
        continuous_abs.measurable.comp_aemeasurable (hstud.forall_aemeasurable i)
      have hs : {ω | |(est i ω - θ) / √(seSq i ω)| ≤ q1} =
          {ω | q1 < |(est i ω - θ) / √(seSq i ω)|}ᶜ := by
        ext ω; simp [not_lt]
      rw [hs, probReal_compl_eq_one_sub₀ (nullMeasurableSet_lt aemeasurable_const hm)]
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [(Metric.tendsto_nhds.mp hle_lim) (ε / 2) (half_pos hε),
      (Metric.tendsto_nhds.mp hse_pos) (ε / 2) (half_pos hε)] with i hli hni
    rw [Real.dist_eq] at hli hni ⊢
    rw [sub_zero, abs_of_nonneg measureReal_nonneg] at hni
    let A : Set (Ω i) :=
      {ω | θ ∈ Set.Icc (est i ω - q1 * √(seSq i ω)) (est i ω + q1 * √(seSq i ω))}
    let B : Set (Ω i) := {ω | |(est i ω - θ) / √(seSq i ω)| ≤ q1}
    let E : Set (Ω i) := {ω | seSq i ω ≤ 0}
    have hAB_pos : ∀ ω, 0 < seSq i ω → (ω ∈ A ↔ ω ∈ B) := fun ω hpos ↦ by
      have hsr : 0 < √(seSq i ω) := Real.sqrt_pos.mpr hpos
      change θ ∈ Set.Icc _ _ ↔ |(est i ω - θ) / √(seSq i ω)| ≤ q1
      rw [Set.mem_Icc, abs_div, abs_of_pos hsr, div_le_iff₀ hsr, abs_le]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    have hAB_le : (P i).real A ≤ (P i).real B + (P i).real E :=
      (measureReal_mono fun ω hωA ↦ by
        rcases le_or_gt (seSq i ω) 0 with hle | hlt
        · exact Or.inr hle
        · exact Or.inl ((hAB_pos ω hlt).mp hωA)).trans (measureReal_union_le _ _)
    have hBA_le : (P i).real B ≤ (P i).real A + (P i).real E :=
      (measureReal_mono fun ω hωB ↦ by
        rcases le_or_gt (seSq i ω) 0 with hle | hlt
        · exact Or.inr hle
        · exact Or.inl ((hAB_pos ω hlt).mpr hωB)).trans (measureReal_union_le _ _)
    have hdiff : |(P i).real A - (P i).real B| ≤ (P i).real E :=
      abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    calc |(P i).real A - (1 - 2 * α)| ≤ |(P i).real A - (P i).real B| +
          |(P i).real B - (1 - 2 * α)| := abs_sub_le _ _ _
      _ ≤ (P i).real E + |(P i).real B - (1 - 2 * α)| := add_le_add hdiff le_rfl
      _ < ε := by linarith [(abs_lt.mp hli).1, (abs_lt.mp hli).2]
  · rw [ite_eq_right h12]
    have hge : 1 / 2 ≤ α := not_lt.mp h12
    rcases eq_or_lt_of_le hge with rfl | hgt_half
    · have hq0 : q1 = 0 := by
        dsimp only [q1]
        rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num]
        exact (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).injective
          ((Measure.cdf_quantile_of_noAtoms (gaussianReal 0 1) (by norm_num) (by norm_num)).trans
            (TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero).symm)
      have hsub : ∀ i, {ω | θ ∈ Set.Icc (est i ω - q1 * √(seSq i ω))
            (est i ω + q1 * √(seSq i ω))} ⊆ {ω | (est i ω - θ) / √(seSq i ω) = 0} := by
        intro i ω hω
        simp only [Set.mem_ofPred_eq, hq0, zero_mul, sub_zero, add_zero, Set.mem_Icc] at hω ⊢
        have heq : est i ω - θ = 0 := by linarith
        simp [heq]
      have hcont : ContinuousAt (cdf (gaussianReal 0 1)) 0 :=
        (lipschitzWith_cdf_gaussianReal 0 one_ne_zero).continuous.continuousAt
      have hcdf_l : ∀ z : ℝ, Tendsto (fun i ↦ (P i).real
          {ω | (est i ω - θ) / √(seSq i ω) ≤ z}) l (𝓝 (cdf (gaussianReal 0 1) z)) := fun z ↦ by
        have hcz : ContinuousAt (cdf ((gaussianReal 0 1).map id)) z := by
          rw [Measure.map_id]
          exact (lipschitzWith_cdf_gaussianReal 0 one_ne_zero).continuous.continuousAt
        have hlim := hstud.tendsto_cdf_of_continuousAt hcz
        simp only [Measure.map_id] at hlim
        refine hlim.congr fun i ↦ ?_
        rw [Measure.cdf_map (P i) _ (hstud.forall_aemeasurable i) z]
        rfl
      have hcdf_0 : Tendsto (fun i ↦ (P i).real {ω | (est i ω - θ) / √(seSq i ω) ≤ 0}) l
          (𝓝 (1 / 2)) := by
        simpa only [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero] using hcdf_l 0
      rw [Metric.tendsto_nhds]
      intro ε hε
      have heps : ∃ z < (0 : ℝ), 1 / 2 - ε / 4 < cdf (gaussianReal 0 1) z := by
        have ht : Tendsto (fun n : ℕ ↦ cdf (gaussianReal 0 1) (-(1 / ((n : ℝ) + 1)))) atTop
            (𝓝 (1 / 2)) := by
          have hxn : Tendsto (fun n : ℕ ↦ -(1 / ((n : ℝ) + 1))) atTop (𝓝 (0 : ℝ)) := by
            simpa only [neg_zero] using
              (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
          have hc : Tendsto (fun n : ℕ ↦ cdf (gaussianReal 0 1) (-(1 / ((n : ℝ) + 1)))) atTop
              (𝓝 (cdf (gaussianReal 0 1) 0)) := hcont.tendsto.comp hxn
          rwa [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero] at hc
        obtain ⟨n, hn⟩ := (ht.eventually (lt_mem_nhds
          (by linarith : (1 / 2 : ℝ) - ε / 4 < 1 / 2))).exists
        exact ⟨-(1 / ((n : ℝ) + 1)), neg_neg_iff_pos.mpr (by positivity), hn⟩
      obtain ⟨z, hz_neg, hz_cdf⟩ := heps
      filter_upwards [(Metric.tendsto_nhds.mp hcdf_0) (ε / 4) (by positivity),
        (Metric.tendsto_nhds.mp (hcdf_l z)) (ε / 4) (by positivity)] with i hi0 hiz
      rw [Real.dist_eq] at hi0 hiz ⊢
      let S : Set (Ω i) := {ω | (est i ω - θ) / √(seSq i ω) = 0}
      let U : Set (Ω i) := {ω | (est i ω - θ) / √(seSq i ω) ≤ z}
      let C : Set (Ω i) := {ω | (est i ω - θ) / √(seSq i ω) ≤ 0}
      have hdisj : Disjoint S U := by
        rw [Set.disjoint_left]; intro ω hS hU
        change (est i ω - θ) / √(seSq i ω) = 0 at hS
        change (est i ω - θ) / √(seSq i ω) ≤ z at hU
        linarith
      have hU_meas : NullMeasurableSet U (P i) :=
        nullMeasurableSet_le (hstud.forall_aemeasurable i) aemeasurable_const
      have hSU_sub : S ∪ U ⊆ C := by
        rintro ω (hS | hU)
        · exact hS.le
        · exact hU.trans hz_neg.le
      have hsum_le : (P i).real S + (P i).real U ≤ (P i).real C := by
        rw [← measureReal_union₀ hU_meas hdisj.aedisjoint]
        exact measureReal_mono hSU_sub
      have hcov_le : (P i).real
          {ω | θ ∈ Set.Icc (est i ω - q1 * √(seSq i ω)) (est i ω + q1 * √(seSq i ω))} ≤
          (P i).real S := measureReal_mono (hsub i)
      rw [sub_zero, abs_of_nonneg measureReal_nonneg]
      linarith [(abs_lt.mp hi0).2, (abs_lt.mp hiz).1]
    · have hq_neg : q1 < 0 := quantile_gaussianReal_neg_of_one_half_lt hu0 hu1 hgt_half
      have hsub : ∀ i, {ω | θ ∈ Set.Icc (est i ω - q1 * √(seSq i ω))
            (est i ω + q1 * √(seSq i ω))} ⊆ {ω | seSq i ω ≤ 0} := by
        intro i ω hω
        simp only [Set.mem_ofPred_eq, Set.mem_Icc] at hω
        have hmul : 0 ≤ q1 * √(seSq i ω) := by linarith
        simp only [Set.mem_ofPred_eq]
        by_contra! hpos
        have hsr : 0 < √(seSq i ω) := Real.sqrt_pos.mpr hpos
        nlinarith
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hse_pos
        (fun _ ↦ measureReal_nonneg) (fun i ↦ measureReal_mono (hsub i))

/-- Counterexample to `\label{eq:ci}` on `tsiatisIndepLaw` at `α = 3 / 4`: using the paper's
one-sided quantile `Φ⁻¹(1 - 3 / 4) = Φ⁻¹(1 / 4) < 0` gives an empty confidence interval whenever
`0 < paperGreenwoodVarEst`, so asymptotic coverage converges to `0 ≠ 1 / 4`. -/
theorem erratum_paperWaldCI_tsiatis_three_quarters :
    let y : Fin 2 → ℝ := atRiskProb twoGrid (tsiatisZ 0) tsiatisProdMeasure
    let π : Fin 2 → ℝ := eventProb twoGrid (tsiatisZ 0) (tsiatisΔ 0) tsiatisProdMeasure
    let σSq : ℝ := trueGreenwoodScale y π
    Tendsto (fun N : ℕ ↦ tsiatisProdMeasure.real {ω | σSq / (N : ℝ) ∈
        paperWaldCI (fun i : Fin N ↦ tsiatisZ i ω) (fun i : Fin N ↦ tsiatisΔ i ω)
          2 (3 / 4)})
      atTop (𝓝 0) ∧
    (0 : ℝ) ≠ 1 - (3 / 4 : ℝ) ∧
    ¬ Tendsto (fun N : ℕ ↦ tsiatisProdMeasure.real {ω | σSq / (N : ℝ) ∈
        paperWaldCI (fun i : Fin N ↦ tsiatisZ i ω) (fun i : Fin N ↦ tsiatisΔ i ω)
          2 (3 / 4)})
      atTop (𝓝 (1 - (3 / 4 : ℝ))) := by
  obtain ⟨hZ0, hΔ0, hindep, hident, hcov, hy_vals, hπ_vals⟩ := tsiatisModel_hypotheses
  intro y π σSq
  have hy_sub : ∀ j, 0 < y j - π j := by
    intro j; dsimp [y, π]; rw [hy_vals, hπ_vals]; fin_cases j <;> norm_num
  have hvpap_pos : 0 < paperGreenwoodVarLimit y π := by
    dsimp [y, π]
    rw [hy_vals, hπ_vals, paperGreenwoodVarLimit_def, trueSurvival_def, trueGreenwoodSum_def,
      Fin.prod_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num
  have hcons := tendsto_prob_mul_cube_paperGreenwoodVarEst twoGrid_strictMono hZ0 hΔ0 hindep hident
    twoGrid_le_two hcov hy_sub
  have hnonpos : Tendsto (fun N : ℕ ↦ tsiatisProdMeasure.real
      {ω | (N : ℝ) ^ 3 * paperGreenwoodVarEst
        (fun i : Fin N ↦ tsiatisZ i ω) (fun i : Fin N ↦ tsiatisΔ i ω) 2 ≤ 0}) atTop (𝓝 0) :=
    tendsto_measure_zero_iff_tendsto_measureReal_zero.mp
      (tendsto_prob_nonpos_of_tendsto_prob_pos hvpap_pos hcons)
  have hq_neg : (gaussianReal 0 1).quantile (1 - (3 / 4 : ℝ)) < 0 :=
    quantile_gaussianReal_neg_of_one_half_lt (by norm_num) (by norm_num) (by norm_num)
  have hsub : ∀ᶠ N : ℕ in atTop,
      {ω | σSq / (N : ℝ) ∈ paperWaldCI
          (fun i : Fin N ↦ tsiatisZ i ω) (fun i : Fin N ↦ tsiatisΔ i ω) 2 (3 / 4)} ⊆
        {ω | (N : ℝ) ^ 3 * paperGreenwoodVarEst
          (fun i : Fin N ↦ tsiatisZ i ω) (fun i : Fin N ↦ tsiatisΔ i ω) 2 ≤ 0} := by
    refine eventually_atTop.mpr ⟨1, fun N hN ω hω ↦ ?_⟩
    simp only [Set.mem_ofPred_eq, paperWaldCI_def, Set.mem_Icc] at hω
    have hmul : 0 ≤ (gaussianReal 0 1).quantile (1 - (3 / 4 : ℝ)) *
        √(paperGreenwoodVarEst (fun i : Fin N ↦ tsiatisZ i ω)
          (fun i : Fin N ↦ tsiatisΔ i ω) 2) := by
      linarith
    have hle0 : paperGreenwoodVarEst
        (fun i : Fin N ↦ tsiatisZ i ω) (fun i : Fin N ↦ tsiatisΔ i ω) 2 ≤ 0 := by
      by_contra! hpos
      have hsr := Real.sqrt_pos.mpr hpos
      nlinarith
    exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (Nat.cast_nonneg N) 3) hle0
  have hlim : Tendsto (fun N : ℕ ↦ tsiatisProdMeasure.real {ω | σSq / (N : ℝ) ∈
      paperWaldCI (fun i : Fin N ↦ tsiatisZ i ω) (fun i : Fin N ↦ tsiatisΔ i ω)
        2 (3 / 4)}) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hnonpos
      (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      (hsub.mono fun _ h ↦ measureReal_mono h)
  have hne : (0 : ℝ) ≠ 1 - (3 / 4 : ℝ) := by norm_num
  exact ⟨hlim, hne, fun hbad ↦ hne (tendsto_nhds_unique hlim hbad)⟩

/-- Counterexample to `\label{eq:ci}` on `tsiatisIndepLaw` at nominal `α = 1 / 20`: using both
`paperGreenwoodVarEst` and one-sided quantile `q1 = Φ⁻¹(19 / 20)`, the asymptotic coverage of
`paperWaldCI` equals `2 * cdf (gaussianReal 0 1) (q1 * √(8312 / 485)) - 1`, which strictly exceeds
`19 / 20` and fails to converge to `1 - 1 / 20 = 19 / 20`. -/
theorem erratum_paperWaldCI_tsiatis_level05 :
    let y : Fin 2 → ℝ := atRiskProb twoGrid (tsiatisZ 0) tsiatisProdMeasure
    let π : Fin 2 → ℝ := eventProb twoGrid (tsiatisZ 0) (tsiatisΔ 0) tsiatisProdMeasure
    let σSq : ℝ := trueGreenwoodScale y π
    let q1 : ℝ := (gaussianReal 0 1).quantile (1 - (1 / 20 : ℝ))
    let covLim : ℝ := 2 * cdf (gaussianReal 0 1) (q1 * √(8312 / 485 : ℝ)) - 1
    Tendsto (fun N : ℕ ↦ tsiatisProdMeasure.real {ω | σSq / (N : ℝ) ∈
        paperWaldCI (fun i : Fin N ↦ tsiatisZ i ω) (fun i : Fin N ↦ tsiatisΔ i ω)
          2 (1 / 20)})
      atTop (𝓝 covLim) ∧
    1 - (1 / 20 : ℝ) < covLim ∧ covLim ≠ 1 - (1 / 20 : ℝ) ∧
    ¬ Tendsto (fun N : ℕ ↦ tsiatisProdMeasure.real {ω | σSq / (N : ℝ) ∈
        paperWaldCI (fun i : Fin N ↦ tsiatisZ i ω) (fun i : Fin N ↦ tsiatisΔ i ω)
          2 (1 / 20)})
      atTop (𝓝 (1 - (1 / 20 : ℝ))) := by
  obtain ⟨hZ0, hΔ0, hindep, hident, hcov, hy_vals, hπ_vals⟩ := tsiatisModel_hypotheses
  intro y π σSq q1 covLim
  have hy_sub : ∀ j, 0 < y j - π j := by
    intro j; dsimp [y, π]; rw [hy_vals, hπ_vals]; fin_cases j <;> norm_num
  have hvpap_eq : paperGreenwoodVarLimit y π = 1039 / 648 := by
    dsimp [y, π]
    rw [hy_vals, hπ_vals, paperGreenwoodVarLimit_def, trueSurvival_def, trueGreenwoodSum_def,
      Fin.prod_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num
  have hvtrue_eq : trueGreenwoodAsympVar y π = 485 / 5184 := by
    obtain ⟨_, h, _⟩ := erratum_hatR_tsiatis
    exact h
  have hvpap_pos : 0 < (1039 / 648 : ℝ) := by norm_num
  have hvtrue_pos : 0 < (485 / 5184 : ℝ) := by norm_num
  have hsqrt_vpap_pos : 0 < √(1039 / 648 : ℝ) := Real.sqrt_pos.mpr hvpap_pos
  have hgw_mul := tendstoInDistribution_mul_greenwoodVar twoGrid_strictMono hZ0 hΔ0 hindep hident
    twoGrid_le_two hcov hy_sub
  let W : ℕ → (ℕ → ℝ × ℝ) → ℝ := fun N ω ↦ √(N : ℝ) *
    ((N : ℝ) * greenwoodVar (fun i : Fin N ↦ tsiatisZ i ω) (fun i : Fin N ↦ tsiatisΔ i ω) 2 - σSq)
  let S : ℕ → (ℕ → ℝ × ℝ) → ℝ := fun N ω ↦ √((N : ℝ) ^ 3 * paperGreenwoodVarEst
    (fun i : Fin N ↦ tsiatisZ i ω) (fun i : Fin N ↦ tsiatisΔ i ω) 2)
  have hS_meas : ∀ N : ℕ, AEMeasurable (S N) tsiatisProdMeasure := fun N ↦
    Real.continuous_sqrt.measurable.comp_aemeasurable (aemeasurable_const.mul
      (aemeasurable_paperGreenwoodVarEst_grid twoGrid_strictMono hZ0 hΔ0 hident twoGrid_le_two
        hcov N))
  have hR_prob : ∀ ε : ℝ, 0 < ε → Tendsto (fun N : ℕ ↦ tsiatisProdMeasure {ω | ε <
      |(N : ℝ) ^ 3 * paperGreenwoodVarEst (fun i : Fin N ↦ tsiatisZ i ω)
        (fun i : Fin N ↦ tsiatisΔ i ω) 2 - (1039 / 648 : ℝ)|}) atTop (𝓝 0) := by
    have hcons := tendsto_prob_mul_cube_paperGreenwoodVarEst twoGrid_strictMono hZ0 hΔ0 hindep
      hident twoGrid_le_two hcov hy_sub
    dsimp only [y, π] at hvpap_eq
    rwa [← hvpap_eq]
  have hS_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun N : ℕ ↦ tsiatisProdMeasure {ω | ε < |S N ω - √(1039 / 648 : ℝ)|})
        atTop (𝓝 0) := by
    simpa only [Real.dist_eq] using tendsto_prob_continuousAt (g := Real.sqrt)
      (by simpa only [Real.dist_eq] using hR_prob) Real.continuous_sqrt.continuousAt
  have hite := tendstoInDistribution_ite_pos_div hsqrt_vpap_pos hgw_mul hS_meas hS_prob
  have hv_eq : NNReal.mk
      (trueGreenwoodAsympVar (atRiskProb twoGrid (tsiatisZ 0) tsiatisProdMeasure)
        (eventProb twoGrid (tsiatisZ 0) (tsiatisΔ 0) tsiatisProdMeasure))
      (trueGreenwoodAsympVar_nonneg twoGrid_strictMono hZ0 hΔ0) /
      NNReal.mk ((√(1039 / 648 : ℝ)) ^ 2) (sq_nonneg _) =
      NNReal.mk (485 / 8312 : ℝ) (by norm_num) := by
    apply NNReal.coe_injective
    rw [NNReal.coe_div, NNReal.coe_mk, NNReal.coe_mk, NNReal.coe_mk]
    dsimp only [y, π] at hvtrue_eq
    rw [hvtrue_eq, Real.sq_sqrt hvpap_pos.le]
    norm_num
  have hZ_law : HasLaw (fun ω' : ℝ ↦ id ω' / √(1039 / 648 : ℝ))
      (gaussianReal 0 (NNReal.mk (485 / 8312 : ℝ) (by norm_num)))
      (gaussianReal 0 (NNReal.mk
        (trueGreenwoodAsympVar (atRiskProb twoGrid (tsiatisZ 0) tsiatisProdMeasure)
          (eventProb twoGrid (tsiatisZ 0) (tsiatisΔ 0) tsiatisProdMeasure))
        (trueGreenwoodAsympVar_nonneg twoGrid_strictMono hZ0 hΔ0))) := by
    have hd := gaussianReal_div_const (HasLaw.id (μ := gaussianReal 0
      (NNReal.mk (trueGreenwoodAsympVar (atRiskProb twoGrid (tsiatisZ 0) tsiatisProdMeasure)
        (eventProb twoGrid (tsiatisZ 0) (tsiatisΔ 0) tsiatisProdMeasure))
        (trueGreenwoodAsympVar_nonneg twoGrid_strictMono hZ0 hΔ0)))) (√(1039 / 648 : ℝ))
    rw [zero_div, hv_eq] at hd
    exact hd
  have hv0 : NNReal.mk (485 / 8312 : ℝ) (by norm_num) ≠ 0 := by
    intro h; have := congrArg NNReal.toReal h; norm_num at this
  have : NullSingletonClass ((gaussianReal 0 (NNReal.mk
      (trueGreenwoodAsympVar (atRiskProb twoGrid (tsiatisZ 0) tsiatisProdMeasure)
        (eventProb twoGrid (tsiatisZ 0) (tsiatisΔ 0) tsiatisProdMeasure))
      (trueGreenwoodAsympVar_nonneg twoGrid_strictMono hZ0 hΔ0))).map
      (fun ω' : ℝ ↦ id ω' / √(1039 / 648 : ℝ))) :=
    hZ_law.map_eq.symm ▸ nullSingletonClass_gaussianReal hv0
  have hq_pos : 0 < q1 := (zero_lt_one.trans one_lt_quantile_gaussianReal_level05)
  have hgt := tendsto_measureReal_abs_gt_of_tendstoInDistribution hite hq_pos.le
  rw [hZ_law.map_eq] at hgt
  have hcdf_pos : cdf (gaussianReal 0 (NNReal.mk (485 / 8312 : ℝ) (by norm_num))) q1 =
      cdf (gaussianReal 0 1) (q1 * √(8312 / 485 : ℝ)) := by
    rw [TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 hv0 q1,
      sub_zero, NNReal.coe_mk, div_eq_mul_inv, ← Real.sqrt_inv, inv_div]
  have hcdf_neg : cdf (gaussianReal 0 (NNReal.mk (485 / 8312 : ℝ) (by norm_num))) (-q1) =
      1 - cdf (gaussianReal 0 1) (q1 * √(8312 / 485 : ℝ)) := by
    rw [TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 hv0 (-q1),
      sub_zero, NNReal.coe_mk, neg_div, TauCeti.Probability.cdf_gaussianReal_zero_one_neg,
      div_eq_mul_inv, ← Real.sqrt_inv, inv_div]
  rw [hcdf_pos, hcdf_neg] at hgt
  have hle_lim : Tendsto (fun N : ℕ ↦ tsiatisProdMeasure.real
      {ω | |if 0 < S N ω then W N ω / S N ω else 0| ≤ q1}) atTop (𝓝 covLim) := by
    have hc := tendsto_const_nhds (x := (1 : ℝ)) |>.sub hgt
    have hlim_eq : 1 - (1 - cdf (gaussianReal 0 1) (q1 * √(8312 / 485 : ℝ)) +
        (1 - cdf (gaussianReal 0 1) (q1 * √(8312 / 485 : ℝ)))) = covLim := by
      dsimp [covLim]; ring
    rw [hlim_eq] at hc
    refine hc.congr fun N ↦ ?_
    have hm : AEMeasurable (fun ω ↦ |if 0 < S N ω then W N ω / S N ω else 0|)
        tsiatisProdMeasure :=
      continuous_abs.measurable.comp_aemeasurable (hite.forall_aemeasurable N)
    have hs : {ω | |if 0 < S N ω then W N ω / S N ω else 0| ≤ q1} =
        {ω | q1 < |if 0 < S N ω then W N ω / S N ω else 0|}ᶜ := by
      ext ω; simp [not_lt]
    rw [hs, probReal_compl_eq_one_sub₀ (nullMeasurableSet_lt aemeasurable_const hm)]
  have hnonpos : Tendsto (fun N : ℕ ↦ tsiatisProdMeasure.real {ω | S N ω ≤ 0}) atTop (𝓝 0) :=
    tendsto_measure_zero_iff_tendsto_measureReal_zero.mp
      (tendsto_prob_nonpos_of_tendsto_prob_pos hsqrt_vpap_pos hS_prob)
  have hcov_lim : Tendsto (fun N : ℕ ↦ tsiatisProdMeasure.real {ω | σSq / (N : ℝ) ∈
      paperWaldCI (fun i : Fin N ↦ tsiatisZ i ω) (fun i : Fin N ↦ tsiatisΔ i ω)
        2 (1 / 20)}) atTop (𝓝 covLim) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [eventually_ge_atTop 1,
      (Metric.tendsto_nhds.mp hle_lim) (ε / 2) (half_pos hε),
      (Metric.tendsto_nhds.mp hnonpos) (ε / 2) (half_pos hε)] with N hN hli hni
    rw [Real.dist_eq] at hli hni ⊢
    rw [sub_zero, abs_of_nonneg measureReal_nonneg] at hni
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hsqrtN_pos : 0 < √(N : ℝ) := Real.sqrt_pos.mpr hNpos
    let A : Set (ℕ → ℝ × ℝ) := {ω | σSq / (N : ℝ) ∈ paperWaldCI
      (fun i : Fin N ↦ tsiatisZ i ω) (fun i : Fin N ↦ tsiatisΔ i ω) 2 (1 / 20)}
    let B : Set (ℕ → ℝ × ℝ) := {ω | |if 0 < S N ω then W N ω / S N ω else 0| ≤ q1}
    let E : Set (ℕ → ℝ × ℝ) := {ω | S N ω ≤ 0}
    have hAB_pos : ∀ ω, 0 < S N ω → (ω ∈ A ↔ ω ∈ B) := fun ω hpos ↦ by
      have hR_pos : 0 < paperGreenwoodVarEst
          (fun i : Fin N ↦ tsiatisZ i ω) (fun i : Fin N ↦ tsiatisΔ i ω) 2 := by
        have hm := Real.sqrt_pos.mp hpos
        exact pos_of_mul_pos_right hm (pow_nonneg hNpos.le 3)
      have hsrR : 0 < √(paperGreenwoodVarEst
          (fun i : Fin N ↦ tsiatisZ i ω) (fun i : Fin N ↦ tsiatisΔ i ω) 2) :=
        Real.sqrt_pos.mpr hR_pos
      have hS_eq : S N ω = (N : ℝ) * √(N : ℝ) * √(paperGreenwoodVarEst
          (fun i : Fin N ↦ tsiatisZ i ω) (fun i : Fin N ↦ tsiatisΔ i ω) 2) := by
        dsimp [S]
        rw [Real.sqrt_mul (pow_nonneg hNpos.le 3),
          show (N : ℝ) ^ 3 = (N : ℝ) ^ 2 * (N : ℝ) by ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hNpos.le]
      have hW_eq : W N ω = (N : ℝ) * √(N : ℝ) * (greenwoodVar
          (fun i : Fin N ↦ tsiatisZ i ω) (fun i : Fin N ↦ tsiatisΔ i ω) 2 - σSq / (N : ℝ)) := by
        dsimp [W]; field_simp [hNpos.ne']
      change σSq / (N : ℝ) ∈ paperWaldCI
          (fun i : Fin N ↦ tsiatisZ i ω) (fun i : Fin N ↦ tsiatisΔ i ω) 2 (1 / 20) ↔
        |if 0 < S N ω then W N ω / S N ω else 0| ≤ q1
      rw [paperWaldCI_def, Set.mem_Icc, ite_eq_left hpos, hW_eq, hS_eq,
        mul_div_mul_left _ _ (mul_pos hNpos hsqrtN_pos).ne', abs_div, abs_of_pos hsrR,
        div_le_iff₀ hsrR, abs_le]
      dsimp only [q1]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    have hAB_le : tsiatisProdMeasure.real A ≤
        tsiatisProdMeasure.real B + tsiatisProdMeasure.real E :=
      (measureReal_mono fun ω hωA ↦ by
        rcases le_or_gt (S N ω) 0 with hle | hlt
        · exact Or.inr hle
        · exact Or.inl ((hAB_pos ω hlt).mp hωA)).trans (measureReal_union_le _ _)
    have hBA_le : tsiatisProdMeasure.real B ≤
        tsiatisProdMeasure.real A + tsiatisProdMeasure.real E :=
      (measureReal_mono fun ω hωB ↦ by
        rcases le_or_gt (S N ω) 0 with hle | hlt
        · exact Or.inr hle
        · exact Or.inl ((hAB_pos ω hlt).mpr hωB)).trans (measureReal_union_le _ _)
    have hdiff : |tsiatisProdMeasure.real A - tsiatisProdMeasure.real B| ≤
        tsiatisProdMeasure.real E := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    calc |tsiatisProdMeasure.real A - covLim| ≤
          |tsiatisProdMeasure.real A - tsiatisProdMeasure.real B| +
            |tsiatisProdMeasure.real B - covLim| := abs_sub_le _ _ _
      _ ≤ tsiatisProdMeasure.real E + |tsiatisProdMeasure.real B - covLim| :=
          add_le_add hdiff le_rfl
      _ < ε := by linarith [(abs_lt.mp hli).1, (abs_lt.mp hli).2]
  have harg_gt : 4 < q1 * √(8312 / 485 : ℝ) := by
    have hq_gt : 1 < q1 := one_lt_quantile_gaussianReal_level05
    have hrt_gt : 4 < √(8312 / 485 : ℝ) := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    nlinarith
  have hcdf_gt : 1 - (1 / 40 : ℝ) < cdf (gaussianReal 0 1) (q1 * √(8312 / 485 : ℝ)) := by
    have hmono := (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero harg_gt)
    linarith [tail_gaussianReal_four_lt]
  have hcov_gt : 1 - (1 / 20 : ℝ) < covLim := by
    dsimp [covLim]; linarith
  exact ⟨hcov_lim, hcov_gt, hcov_gt.ne', fun hbad ↦ hcov_gt.ne' (tendsto_nhds_unique hcov_lim hbad)⟩

/-- Counterexample to `\label{eq:ci}` on `tsiatisIndepLaw` at `α = 1 / 4`: even when replacing
`paperGreenwoodVarEst` by the consistent `trueGreenwoodVarEst`, using the one-sided quantile
`Φ⁻¹(1 - 1 / 4)` instead of `Φ⁻¹(1 - 1 / 8)` yields asymptotic coverage `1 / 2 ≠ 3 / 4`. -/
theorem erratum_oneSidedRepairedCI_tsiatis :
    let y : Fin 2 → ℝ := atRiskProb twoGrid (tsiatisZ 0) tsiatisProdMeasure
    let π : Fin 2 → ℝ := eventProb twoGrid (tsiatisZ 0) (tsiatisΔ 0) tsiatisProdMeasure
    let σSq : ℝ := trueGreenwoodScale y π
    let q1 : ℝ := (gaussianReal 0 1).quantile (1 - (1 / 4 : ℝ))
    Tendsto (fun N : ℕ ↦ tsiatisProdMeasure.real {ω | σSq / (N : ℝ) ∈ Set.Icc
        (greenwoodVar (fun i : Fin N ↦ tsiatisZ i ω) (fun i : Fin N ↦ tsiatisΔ i ω) 2 -
          q1 * √(trueGreenwoodVarEst (fun i : Fin N ↦ tsiatisZ i ω)
            (fun i : Fin N ↦ tsiatisΔ i ω) 2))
        (greenwoodVar (fun i : Fin N ↦ tsiatisZ i ω) (fun i : Fin N ↦ tsiatisΔ i ω) 2 +
          q1 * √(trueGreenwoodVarEst (fun i : Fin N ↦ tsiatisZ i ω)
            (fun i : Fin N ↦ tsiatisΔ i ω) 2))})
      atTop (𝓝 (1 / 2 : ℝ)) ∧
    (1 / 2 : ℝ) ≠ 1 - (1 / 4 : ℝ) ∧
    ¬ Tendsto (fun N : ℕ ↦ tsiatisProdMeasure.real {ω | σSq / (N : ℝ) ∈ Set.Icc
        (greenwoodVar (fun i : Fin N ↦ tsiatisZ i ω) (fun i : Fin N ↦ tsiatisΔ i ω) 2 -
          q1 * √(trueGreenwoodVarEst (fun i : Fin N ↦ tsiatisZ i ω)
            (fun i : Fin N ↦ tsiatisΔ i ω) 2))
        (greenwoodVar (fun i : Fin N ↦ tsiatisZ i ω) (fun i : Fin N ↦ tsiatisΔ i ω) 2 +
          q1 * √(trueGreenwoodVarEst (fun i : Fin N ↦ tsiatisZ i ω)
            (fun i : Fin N ↦ tsiatisΔ i ω) 2))})
      atTop (𝓝 (1 - (1 / 4 : ℝ))) := by
  obtain ⟨hZ0, hΔ0, hindep, hident, hcov, hy_vals, hπ_vals⟩ := tsiatisModel_hypotheses
  intro y π σSq q1
  have hy_sub : ∀ j, 0 < y j - π j := by
    intro j; dsimp [y, π]; rw [hy_vals, hπ_vals]; fin_cases j <;> norm_num
  have hvar_pos : 0 < trueGreenwoodAsympVar y π := by
    obtain ⟨_, h, _⟩ := erratum_hatR_tsiatis
    dsimp only [y, π] at *; rw [h]; norm_num
  have hstud0 := tendstoInDistribution_studentized_greenwoodVar twoGrid_strictMono hZ0 hΔ0 hindep
    hident twoGrid_le_two hcov hy_sub hvar_pos
  let est : ℕ → (ℕ → ℝ × ℝ) → ℝ := fun N ω ↦ (N : ℝ) *
    greenwoodVar (fun i : Fin N ↦ tsiatisZ i ω) (fun i : Fin N ↦ tsiatisΔ i ω) 2
  let seSq : ℕ → (ℕ → ℝ × ℝ) → ℝ := fun N ω ↦ (N : ℝ) ^ 2 *
    trueGreenwoodVarEst (fun i : Fin N ↦ tsiatisZ i ω) (fun i : Fin N ↦ tsiatisΔ i ω) 2
  have hstud : TendstoInDistribution (fun N ω ↦ (est N ω - σSq) / √(seSq N ω)) atTop
      (id : ℝ → ℝ) (fun _ ↦ tsiatisProdMeasure) (gaussianReal 0 1) := by
    have hcongr : ∀ᶠ N : ℕ in atTop,
        (fun ω ↦ (greenwoodVar (fun i : Fin N ↦ tsiatisZ i ω) (fun i : Fin N ↦ tsiatisΔ i ω) 2 -
            σSq / (N : ℝ)) /
          √(trueGreenwoodVarEst (fun i : Fin N ↦ tsiatisZ i ω)
            (fun i : Fin N ↦ tsiatisΔ i ω) 2)) =ᵐ[tsiatisProdMeasure]
        fun ω ↦ (est N ω - σSq) / √(seSq N ω) := by
      refine eventually_atTop.mpr ⟨1, fun N hN ↦ .of_forall fun ω ↦ ?_⟩
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      dsimp only [est, seSq]
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hNpos.le]
      field_simp [hNpos.ne']
    have hmeas : ∀ N : ℕ, AEMeasurable (fun ω ↦ (est N ω - σSq) / √(seSq N ω))
        tsiatisProdMeasure := fun N ↦ by
      rcases eq_or_ne N 0 with rfl | hN0
      · simp_rw [est, seSq, Nat.cast_zero, zero_mul, sq, zero_mul, Real.sqrt_zero, div_zero]
        exact aemeasurable_const
      · have hest_m : AEMeasurable (est N) tsiatisProdMeasure :=
          aemeasurable_const.mul (aemeasurable_greenwoodVar_grid twoGrid_strictMono hZ0 hΔ0
            hident twoGrid_le_two hcov (Nat.pos_of_ne_zero hN0))
        have hse_m : AEMeasurable (seSq N) tsiatisProdMeasure :=
          aemeasurable_const.mul (aemeasurable_trueGreenwoodVarEst_grid twoGrid_strictMono hZ0 hΔ0
            hident twoGrid_le_two hcov N)
        exact (hest_m.sub_const _).div (Real.continuous_sqrt.measurable.comp_aemeasurable hse_m)
    exact hstud0.congr' hmeas hcongr .rfl
  have hcons := tendsto_prob_mul_cube_trueGreenwoodVarEst twoGrid_strictMono hZ0 hΔ0 hindep hident
    twoGrid_le_two hcov hy_sub
  have hse_pos : Tendsto (fun N : ℕ ↦ tsiatisProdMeasure.real {ω | seSq N ω ≤ 0}) atTop (𝓝 0) := by
    have hcube := tendsto_measure_zero_iff_tendsto_measureReal_zero.mp
      (tendsto_prob_nonpos_of_tendsto_prob_pos hvar_pos hcons)
    refine hcube.congr' ((eventually_ge_atTop 1).mono fun N hN ↦ ?_)
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    congr 1; ext ω; simp only [Set.mem_ofPred_eq, seSq]
    rw [show (N : ℝ) ^ 3 * trueGreenwoodVarEst
        (fun i : Fin N ↦ tsiatisZ i ω) (fun i : Fin N ↦ tsiatisΔ i ω) 2 =
      (N : ℝ) * ((N : ℝ) ^ 2 * trueGreenwoodVarEst
        (fun i : Fin N ↦ tsiatisZ i ω) (fun i : Fin N ↦ tsiatisΔ i ω) 2) by ring]
    constructor
    · intro hle; exact nonpos_of_mul_nonpos_right hle hNpos
    · intro hle; exact mul_nonpos_of_nonneg_of_nonpos hNpos.le hle
  obtain ⟨hcov1, hne1⟩ := erratum_oneSidedQuantile_coverage hse_pos hstud
    (by norm_num : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
  have hval_ite : (if (1 / 4 : ℝ) < 1 / 2 then 1 - 2 * (1 / 4 : ℝ) else 0) = 1 / 2 := by
    norm_num
  rw [hval_ite] at hcov1 hne1
  have hlim : Tendsto (fun N : ℕ ↦ tsiatisProdMeasure.real {ω | σSq / (N : ℝ) ∈ Set.Icc
      (greenwoodVar (fun i : Fin N ↦ tsiatisZ i ω) (fun i : Fin N ↦ tsiatisΔ i ω) 2 -
        q1 * √(trueGreenwoodVarEst (fun i : Fin N ↦ tsiatisZ i ω)
          (fun i : Fin N ↦ tsiatisΔ i ω) 2))
      (greenwoodVar (fun i : Fin N ↦ tsiatisZ i ω) (fun i : Fin N ↦ tsiatisΔ i ω) 2 +
        q1 * √(trueGreenwoodVarEst (fun i : Fin N ↦ tsiatisZ i ω)
          (fun i : Fin N ↦ tsiatisΔ i ω) 2))}) atTop (𝓝 (1 / 2 : ℝ)) := by
    refine hcov1.congr' ((eventually_ge_atTop 1).mono fun N hN ↦ ?_)
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    congr 1; ext ω; simp only [Set.mem_ofPred_eq, Set.mem_Icc, est, seSq]
    rw [Real.sqrt_mul (sq_nonneg (N : ℝ)), Real.sqrt_sq hNpos.le]
    have hmul_sub : (N : ℝ) * greenwoodVar (fun i : Fin N ↦ tsiatisZ i ω)
          (fun i : Fin N ↦ tsiatisΔ i ω) 2 -
        q1 * ((N : ℝ) * √(trueGreenwoodVarEst (fun i : Fin N ↦ tsiatisZ i ω)
          (fun i : Fin N ↦ tsiatisΔ i ω) 2)) =
        (N : ℝ) * (greenwoodVar (fun i : Fin N ↦ tsiatisZ i ω)
            (fun i : Fin N ↦ tsiatisΔ i ω) 2 -
          q1 * √(trueGreenwoodVarEst (fun i : Fin N ↦ tsiatisZ i ω)
            (fun i : Fin N ↦ tsiatisΔ i ω) 2)) := by ring
    have hmul_add : (N : ℝ) * greenwoodVar (fun i : Fin N ↦ tsiatisZ i ω)
          (fun i : Fin N ↦ tsiatisΔ i ω) 2 +
        q1 * ((N : ℝ) * √(trueGreenwoodVarEst (fun i : Fin N ↦ tsiatisZ i ω)
          (fun i : Fin N ↦ tsiatisΔ i ω) 2)) =
        (N : ℝ) * (greenwoodVar (fun i : Fin N ↦ tsiatisZ i ω)
            (fun i : Fin N ↦ tsiatisΔ i ω) 2 +
          q1 * √(trueGreenwoodVarEst (fun i : Fin N ↦ tsiatisZ i ω)
            (fun i : Fin N ↦ tsiatisΔ i ω) 2)) := by ring
    rw [hmul_sub, hmul_add, le_div_iff₀ hNpos, div_le_iff₀ hNpos]
    dsimp only [q1]
    simp_rw [mul_comm (N : ℝ)]
  exact ⟨hlim, hne1, fun hbad ↦ hne1 (tendsto_nhds_unique hlim hbad)⟩

end Erratum3OneSidedQuantileCI

section Erratum4FisherInformationSign

/-- Refutation of Appendix 2: multiplying `paperObservedFisherMatrix`
(which carries the negative sign on the diagonal) by `fisherVarCovMatrix` yields `-1` rather than
the identity matrix `1`. -/
theorem erratum_EFisher2_mul_eq_neg_one {k : ℕ} (n : Fin k → ℕ) (lamHat : Fin k → ℝ)
    (hpos : ∀ i, (n i : ℝ) ≠ 0 ∧ lamHat i ≠ 0 ∧ 1 - lamHat i ≠ 0) :
    paperObservedFisherMatrix n lamHat * fisherVarCovMatrix n lamHat = -1 := by
  rw [paperObservedFisherMatrix_def, fisherVarCovMatrix_def, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    obtain ⟨hn, h0, h1⟩ := hpos i
    simp only [Matrix.diagonal_apply_eq, Matrix.neg_apply, Matrix.one_apply_eq]
    field_simp [hn, h0, h1]
  · simp only [Matrix.diagonal_apply_ne _ hij, Matrix.neg_apply, Matrix.one_apply_ne hij,
      neg_zero]

/-- Concrete `k = 1` witness refuting `\label{eq:EFisher2}`: for `n = ![2]` and `lamHat = ![1 / 2]`,
`paperObservedFisherMatrix n lamHat * fisherVarCovMatrix n lamHat ≠ 1`. -/
theorem erratum_EFisher2_ne_inv :
    let n : Fin 1 → ℕ := ![2]
    let lamHat : Fin 1 → ℝ := ![1 / 2]
    (∀ i, (n i : ℝ) ≠ 0 ∧ lamHat i ≠ 0 ∧ 1 - lamHat i ≠ 0) ∧
    paperObservedFisherMatrix n lamHat 0 0 = -8 ∧
    fisherVarCovMatrix n lamHat 0 0 = 1 / 8 ∧
    paperObservedFisherMatrix n lamHat * fisherVarCovMatrix n lamHat ≠ 1 := by
  intro n lamHat
  have hpos : ∀ i, (n i : ℝ) ≠ 0 ∧ lamHat i ≠ 0 ∧ 1 - lamHat i ≠ 0 := fun i ↦ by
    fin_cases i; norm_num [n, lamHat]
  have h1 : paperObservedFisherMatrix n lamHat 0 0 = -8 := by
    rw [paperObservedFisherMatrix_def, Matrix.diagonal_apply_eq]
    norm_num [n, lamHat]
  have h2 : fisherVarCovMatrix n lamHat 0 0 = 1 / 8 := by
    rw [fisherVarCovMatrix_def, Matrix.diagonal_apply_eq]
    norm_num [n, lamHat]
  have hmul : paperObservedFisherMatrix n lamHat * fisherVarCovMatrix n lamHat = -1 :=
    erratum_EFisher2_mul_eq_neg_one n lamHat hpos
  refine ⟨hpos, h1, h2, fun heq ↦ ?_⟩
  have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) (hmul.symm.trans heq)
  norm_num at h00

end Erratum4FisherInformationSign

end Papers.arxiv_2406_07994
