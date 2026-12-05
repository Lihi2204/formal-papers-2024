module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aristomenis Tsopelakos, Olgica Milenkovic,
   "Multiple sequences Prophet Inequality Under Observation Constraints", arXiv:2402.02059v1,
   https://arxiv.org/abs/2402.02059. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Uniform
public import Papers.arxiv_2402_02059.Defs
public import Papers.arxiv_2402_02059.Maximization
public import Papers.arxiv_2402_02059.Examples

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Source Discrepancy Counterexamples and Sharp Repairs

This module constructs explicit, self-contained counterexamples and sharp repairs for three
discrepancies in `multi_prophet.tex` (`arXiv:2402.02059v1`), in
standard Lean axioms (see also `Papers/arxiv_2402_02059/ErrataAdaptive.lean` for `M = 3,
n = 6, K = 1` and `Papers/arxiv_2402_02059/ErrataRatio.lean` for the `M = 10, n = 100, K = 1`
refutation of the `0.745` adaptive ratio):

1. **Decoupled Upper Bound for Adaptive Policies (`Section III`, Eq. `(9)` / Theorem III.1 and
   Eq. `(16)` / `\eqref{tsh}`, lines 216–281)**:
   - The proof of Theorem III.1 treats the random stopping counts `N_i^{R^*}(τ_i^{R^*})` of an
     adaptive policy `(R^*, T^*)` as deterministic integers in the decoupled budget set `C_frak(K)`
     and concludes `jointOptValue X P K ≤ decoupledMaxSum X P K`.
   - On `CounterexampleSampleSpace := Fin 2 × Fin 3 → Bool` (`M = 2`, `n = 3`, `K = 1`) with
     i.i.d. `Bernoulli(1/2)` rewards, every static budget in `BudgetSet 2 3 1 = {![1, 2], ![2, 1]}`
     achieves expected maximum sum `5 / 4` (`decoupledMaxSum_counterexampleProcess`), whereas the
     explicit adaptive policy `(counterexampleRule, counterexampleStop)` achieves expected reward
     `11 / 8` (`policyReward_counterexample`), strictly exceeding `decoupledMaxSum`
     (`decoupledMaxSum_lt_jointOptValue_counterexample`).

2. **Gaussian-Density Formula and Convex Blom Objective (`Section IV.D`, unnumbered display at
   lines 408–410, Eq. `(33)`, and Eq. `(34)` / `\eqref{hc2}`)**:
   - Equation `(34)` (`\eqref{hc2}`, line 417) prints
     `\hat{c}_i = (\sqrt{\sigma_i} / ((\sum \sqrt{\sigma}) / M)) * (K / M + 0.25 / n)`,
     omitting the trailing `- 0.25 / n` shift (and misprinting the denominator sum upper index as
     `n` instead of `M`).
   - Consequently, for all `M ≥ 1`, `n ≥ 1`, and strictly positive variances `σ i > 0`, the printed
     vector `gaussianPaperC σ n K` sums to `K + (1 / 4) * M / n ≠ K` (`sum_gaussianPaperC_eq`)
     and never lies in the continuous feasible domain `domainD M K`
     (`gaussianPaperC_notMem_domainD`), whereas restoring the `- 0.25 / n` shift in
     `gaussianCorrectedC σ n K` recovers `∑ i, gaussianCorrectedC σ n K i = K`
     (`sum_gaussianCorrectedC_eq`).
   - Moreover, Blom's approximation (lines 408–410) gives a convex, strictly decreasing sum
     `∑ i, σ_i / (c_i * n + 0.25)` in Eq. `(33)` (lines 412–414), so writing `\max` instead of
     `\min` causes the stationarity point `gaussianOptimalC` to minimize rather than maximize
     `gaussianApproxObj` and `gaussianBlomObj` (`not_isMaxOn_gaussianApproxObj_gaussianOptimalC`,
     `not_isMaxOn_gaussianBlomObj_gaussianOptimalC`).

3. **Boundary Discontinuity and Non-Vanishing Gradient Ratio on `domainD M K` (`Section IV.B`,
   Problem `P_2`, Eq. `(25)` / `\eqref{q}`, and Remark at lines 389–393)**:
   - For `U[a, b]` with `0 < a < b`, `singleG` has a jump discontinuity of size `a` at `c = 0`
     (`not_continuousAt_singleG_uniformPDFReal_zero`), and on zero-anchored `U[0, b_i]` with
     `1 ≤ K < M`, boundary points `c_K = 0` force `maxGradNorm / n ≥ b_K > 0` for all `n ≥ 1`
     (`div_le_maxGradNorm_div_zeroUniform`).

## Main declarations

* `Papers.arxiv_2402_02059.CounterexampleSampleSpace`,
  `Papers.arxiv_2402_02059.counterexampleMeasure`,
  `Papers.arxiv_2402_02059.counterexampleProcess`,
  `Papers.arxiv_2402_02059.isMultiSeqModel_counterexampleProcess`,
  `Papers.arxiv_2402_02059.decoupledMaxSum_counterexampleProcess`,
  `Papers.arxiv_2402_02059.counterexampleRule`,
  `Papers.arxiv_2402_02059.counterexampleStop`,
  `Papers.arxiv_2402_02059.isAdmissiblePolicy_counterexample`,
  `Papers.arxiv_2402_02059.policyReward_counterexample`,
  `Papers.arxiv_2402_02059.decoupledMaxSum_lt_jointOptValue_counterexample`,
  `Papers.arxiv_2402_02059.not_jointOptValue_le_decoupledMaxSum`,
  `Papers.arxiv_2402_02059.not_le_decoupledMaxSum_counterexample`,
  `Papers.arxiv_2402_02059.jointOptValue_ne_decoupledMaxSum_counterexample`: `M = 2, n = 3, K = 1`
  adaptive policy achieving `11 / 8 > 5 / 4 = decoupledMaxSum` and refuting the universal
  Section III decoupled upper bound.
* `Papers.arxiv_2402_02059.gaussianPaperC`,
  `Papers.arxiv_2402_02059.sum_gaussianPaperC_eq`,
  `Papers.arxiv_2402_02059.gaussianPaperC_notMem_domainD`,
  `Papers.arxiv_2402_02059.gaussianCorrectedC`,
  `Papers.arxiv_2402_02059.sum_gaussianCorrectedC_eq`,
  `Papers.arxiv_2402_02059.gaussianCorrectedC_mem_domainD`,
  `Papers.arxiv_2402_02059.not_isMaxOn_gaussianApproxObj_gaussianOptimalC`,
  `Papers.arxiv_2402_02059.not_isMaxOn_gaussianBlomObj_gaussianOptimalC`: Gaussian formula
  infeasibility, `- 0.25 / n` repair, and minimization-vs-maximization discrepancy.
* `Papers.arxiv_2402_02059.not_continuousAt_singleG_uniformPDFReal_zero`,
  `Papers.arxiv_2402_02059.div_le_maxGradNorm_div_zeroUniform`,
  `Papers.arxiv_2402_02059.not_tendsto_maxGradNorm_div_zeroUniform`,
  `Papers.arxiv_2402_02059.zeroUniform_smooth_and_not_tendsto`,
  `Papers.arxiv_2402_02059.not_continuousWithinAt_objG_domainD`: boundary discontinuity at
  `c_i = 0` and non-vanishing gradient ratio on `domainD M K`.

## Source correspondence

* `multi_prophet.tex`, Section III, Theorem III.1 (Eq. `(9)` and
  Eq. `(16)` / `\eqref{tsh}`, lines 216–281): `CounterexampleSampleSpace`, `counterexampleMeasure`,
  `counterexampleProcess`, `isMultiSeqModel_counterexampleProcess`,
  `decoupledMaxSum_counterexampleProcess`, `counterexampleRule`, `counterexampleStop`,
  `isAdmissiblePolicy_counterexample`, `policyReward_counterexample`,
  `decoupledMaxSum_lt_jointOptValue_counterexample`,
  `Papers.arxiv_2402_02059.not_le_decoupledMaxSum_counterexample`,
  `Papers.arxiv_2402_02059.jointOptValue_ne_decoupledMaxSum_counterexample`.
* `multi_prophet.tex`, Section IV.D (unnumbered Blom display at
  lines 408–410, Eq. `(33)`, and Eq. `(34)` / `\eqref{hc2}`, lines 406–420): `gaussianPaperC`,
  `sum_gaussianPaperC_eq`, `gaussianPaperC_notMem_domainD`, `gaussianCorrectedC`,
  `sum_gaussianCorrectedC_eq`, `gaussianCorrectedC_mem_domainD`,
  `not_isMaxOn_gaussianApproxObj_gaussianOptimalC`, `not_isMaxOn_gaussianBlomObj_gaussianOptimalC`.
* `multi_prophet.tex`, Section IV.B, Problem `P_2` (lines 313–317),
  Theorem IV.1 / Eq. `(25)` (`\eqref{q}`, lines 352–357), and Remark (lines 389–393):
  `not_continuousAt_singleG_uniformPDFReal_zero`, `div_le_maxGradNorm_div_zeroUniform`,
  `not_tendsto_maxGradNorm_div_zeroUniform`, `zeroUniform_smooth_and_not_tendsto`,
  `not_continuousWithinAt_objG_domainD`.

## Formalization notes

Documents and proves exact counterexamples and repairs for the Case-2 discrepancies listed above;
see `Papers/arxiv_2402_02059/README.md` (`## Formalization Notes` and `## Refuted Key Results`).
-/

public section

open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal Topology

namespace Papers.arxiv_2402_02059

/-! ### 1. Counterexample to the Decoupled Upper Bound for Adaptive Policies (`M = 2, n = 3, K = 1`)
-/

/-- Sample space `{0, 1}^{2 × 3}` of `64` equally likely binary outcomes for `M = 2` sequences
of horizon `n = 3`. -/
abbrev CounterexampleSampleSpace := Fin 2 × Fin 3 → Bool

/-- Uniform probability measure on `CounterexampleSampleSpace` assigning mass `1 / 64` to each
outcome. -/
@[expose] noncomputable def counterexampleMeasure : Measure CounterexampleSampleSpace :=
  Measure.uniformOfFinset (Finset.univ : Finset CounterexampleSampleSpace)

/-- Definitional unfolding of `counterexampleMeasure`. -/
theorem counterexampleMeasure_def :
    counterexampleMeasure =
      Measure.uniformOfFinset (Finset.univ : Finset CounterexampleSampleSpace) :=
  rfl

/-- Two-sequence three-step i.i.d. `Bernoulli(1/2)` process on `CounterexampleSampleSpace`. -/
@[expose] def counterexampleProcess (i : Fin 2) (m : Fin 3) (ω : CounterexampleSampleSpace) : ℝ :=
  if ω (i, m) then 1 else 0

/-- Definitional unfolding of `counterexampleProcess`. -/
theorem counterexampleProcess_def :
    counterexampleProcess = fun (i : Fin 2) (m : Fin 3) (ω : CounterexampleSampleSpace) ↦
      if ω (i, m) then 1 else 0 :=
  rfl

/-- Evaluation of `counterexampleProcess`. -/
@[simp, grind =]
theorem counterexampleProcess_apply (i : Fin 2) (m : Fin 3) (ω : CounterexampleSampleSpace) :
    counterexampleProcess i m ω = if ω (i, m) then 1 else 0 :=
  rfl

private theorem card_counterexampleSampleSpace :
    Fintype.card CounterexampleSampleSpace = 64 := by
  decide

private theorem counterexampleMeasure_real_singleton (ω : CounterexampleSampleSpace) :
    counterexampleMeasure.real {ω} = (1 : ℝ) / 64 := by
  rw [measureReal_def, counterexampleMeasure_def,
    Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ ω),
    Finset.card_univ, card_counterexampleSampleSpace]
  norm_num

private theorem counterexampleMeasure_apply_finset (S : Finset CounterexampleSampleSpace) :
    counterexampleMeasure (S : Set CounterexampleSampleSpace) = (S.card : ℝ≥0∞) / 64 := by
  rw [counterexampleMeasure_def, Measure.uniformOfFinset_apply, Finset.card_univ,
    card_counterexampleSampleSpace]
  congr 3
  ext x
  simp

private theorem isProbabilityMeasure_counterexampleMeasure :
    IsProbabilityMeasure counterexampleMeasure := by
  refine ⟨?_⟩
  have heq : (Set.univ : Set CounterexampleSampleSpace) =
      ((Finset.univ : Finset CounterexampleSampleSpace) : Set CounterexampleSampleSpace) := by
    simp
  rw [heq, counterexampleMeasure_apply_finset, Finset.card_univ, card_counterexampleSampleSpace]
  exact ENNReal.div_self (by norm_num) (by norm_num)

private theorem integral_counterexampleMeasure_nat (f : CounterexampleSampleSpace → ℕ) :
    (∫ ω, (f ω : ℝ) ∂counterexampleMeasure) =
      ((∑ ω : CounterexampleSampleSpace, f ω : ℕ) : ℝ) / 64 := by
  let _ : IsProbabilityMeasure counterexampleMeasure := isProbabilityMeasure_counterexampleMeasure
  rw [integral_fintype (Integrable.of_finite)]
  simp only [counterexampleMeasure_real_singleton, smul_eq_mul, ← Finset.mul_sum, Nat.cast_sum]
  ring

private theorem counterexampleMeasure_coord_apply (p : Fin 2 × Fin 3) (s : Finset Bool) :
    counterexampleMeasure.map (fun ω : CounterexampleSampleSpace ↦ ω p) (s : Set Bool) =
      (s.card : ℝ≥0∞) / 2 := by
  rw [Measure.map_apply Measurable.of_discrete s.measurableSet]
  have hpre : (fun ω : CounterexampleSampleSpace ↦ ω p) ⁻¹' (s : Set Bool) =
      ((Finset.univ.filter (fun ω : CounterexampleSampleSpace ↦ ω p ∈ s) :
        Finset CounterexampleSampleSpace) : Set CounterexampleSampleSpace) := by
    ext ω
    simp
  rw [hpre, counterexampleMeasure_apply_finset]
  have hcard : ∀ b : Bool,
      (Finset.univ.filter (fun ω : CounterexampleSampleSpace ↦ ω p = b)).card = 32 := by
    intro b
    fin_cases p <;> cases b <;> decide
  have hsplit : (Finset.univ.filter (fun ω : CounterexampleSampleSpace ↦ ω p ∈ s)).card =
      s.card * 32 := by
    have huniv : (Finset.univ : Finset Bool) = {true, false} := by decide
    have hscard : s.card = (Finset.univ.filter (fun b : Bool ↦ b ∈ s)).card := by
      congr 1
      ext b
      simp
    rw [hscard]
    by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
    · have hb : (Finset.univ.filter (fun b : Bool ↦ b ∈ s)).card = 2 := by
        rw [huniv, Finset.filter_insert, Finset.filter_singleton]; simp [ht, hf]
      have hω : (Finset.univ.filter (fun ω : CounterexampleSampleSpace ↦ ω p ∈ s)).card = 64 := by
        have hsub : ∀ ω : CounterexampleSampleSpace, ω p ∈ s := fun ω ↦ by
          cases hval : ω p <;> simp [ht, hf]
        simp [hsub]
      rw [hb, hω]
    · have hb : (Finset.univ.filter (fun b : Bool ↦ b ∈ s)).card = 1 := by
        rw [huniv, Finset.filter_insert, Finset.filter_singleton]; simp [ht, hf]
      have hω : Finset.univ.filter (fun ω : CounterexampleSampleSpace ↦ ω p ∈ s) =
          Finset.univ.filter (fun ω : CounterexampleSampleSpace ↦ ω p = true) := by
        ext ω; cases hval : ω p <;> simp [hval, ht, hf]
      rw [hb, hω, hcard true, one_mul]
    · have hb : (Finset.univ.filter (fun b : Bool ↦ b ∈ s)).card = 1 := by
        rw [huniv, Finset.filter_insert, Finset.filter_singleton]; simp [ht, hf]
      have hω : Finset.univ.filter (fun ω : CounterexampleSampleSpace ↦ ω p ∈ s) =
          Finset.univ.filter (fun ω : CounterexampleSampleSpace ↦ ω p = false) := by
        ext ω; cases hval : ω p <;> simp [hval, ht, hf]
      rw [hb, hω, hcard false, one_mul]
    · have hb : (Finset.univ.filter (fun b : Bool ↦ b ∈ s)).card = 0 := by
        rw [huniv, Finset.filter_insert, Finset.filter_singleton]; simp [ht, hf]
      have hω : (Finset.univ.filter (fun ω : CounterexampleSampleSpace ↦ ω p ∈ s)).card = 0 := by
        have hsub : ∀ ω : CounterexampleSampleSpace, ω p ∉ s := fun ω ↦ by
          cases hval : ω p <;> simp [ht, hf]
        simp [hsub]
      rw [hb, hω, zero_mul]
  rw [hsplit, Nat.cast_mul]
  norm_num
  rw [mul_comm (s.card : ℝ≥0∞) 32]
  have h64 : (64 : ℝ≥0∞) = 32 * 2 := by norm_num
  rw [h64, ENNReal.mul_div_mul_left _ _ (by norm_num) (by norm_num)]

private theorem iIndepFun_counterexampleCoord :
    iIndepFun (fun (p : Fin 2 × Fin 3) (ω : CounterexampleSampleSpace) ↦ ω p)
      counterexampleMeasure := by
  classical
  let _ : IsProbabilityMeasure counterexampleMeasure := isProbabilityMeasure_counterexampleMeasure
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun _ ↦ Measurable.of_discrete.aemeasurable)]
  have hid : (fun (ω : CounterexampleSampleSpace) (p : Fin 2 × Fin 3) ↦ ω p) = id := rfl
  rw [hid, Measure.map_id]
  symm
  refine Measure.pi_eq fun s _ ↦ ?_
  let sf : Fin 2 × Fin 3 → Finset Bool := fun p ↦ (s p).toFinset
  have hsf : ∀ p, (sf p : Set Bool) = s p := fun p ↦ Set.coe_toFinset (s p)
  have hpi_eq : Set.univ.pi s = (Fintype.piFinset sf : Set CounterexampleSampleSpace) := by
    ext ω
    simp [Set.mem_pi, sf]
  simp_rw [← hsf]
  rw [hpi_eq, counterexampleMeasure_apply_finset, Fintype.card_piFinset, Nat.cast_prod]
  simp only [counterexampleMeasure_coord_apply, div_eq_mul_inv, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  congr 1
  rw [← ENNReal.inv_pow]
  norm_num

/-- `counterexampleProcess` and `counterexampleMeasure` form a valid `IsMultiSeqModel` of `M = 2`
independent sequences of `n = 3` nonnegative integrable i.i.d. `Bernoulli(1/2)` variables. -/
theorem isMultiSeqModel_counterexampleProcess :
    IsMultiSeqModel counterexampleProcess counterexampleMeasure where
  nonneg i m ω := by
    simp only [counterexampleProcess_apply]
    split_ifs <;> norm_num
  measurable _ _ := Measurable.of_discrete
  integrable _ _ := by
    let _ : IsProbabilityMeasure counterexampleMeasure :=
      isProbabilityMeasure_counterexampleMeasure
    exact Integrable.of_finite
  indep := by
    have hcomp : Function.uncurry counterexampleProcess =
        fun (p : Fin 2 × Fin 3) (ω : CounterexampleSampleSpace) ↦
          (fun b : Bool ↦ if b then (1 : ℝ) else 0) (ω p) := by
      ext ⟨i, m⟩ ω
      rfl
    rw [hcomp]
    exact iIndepFun_counterexampleCoord.comp (fun _ (b : Bool) ↦ if b then (1 : ℝ) else 0)
      fun _ ↦ Measurable.of_discrete
  identDistrib i m₁ m₂ := by
    refine ⟨Measurable.of_discrete.aemeasurable, Measurable.of_discrete.aemeasurable, ?_⟩
    have hmap : ∀ (m : Fin 3),
        counterexampleMeasure.map (counterexampleProcess i m) =
          (counterexampleMeasure.map (fun ω : CounterexampleSampleSpace ↦ ω (i, m))).map
            (fun b : Bool ↦ if b then (1 : ℝ) else 0) := by
      intro m
      rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
      rfl
    rw [hmap m₁, hmap m₂]
    congr 1
    ext s _
    classical
    rw [← Set.coe_toFinset s, counterexampleMeasure_coord_apply,
      counterexampleMeasure_coord_apply]

private theorem seqPrefixMax_counterexample_one (i : Fin 2) (ω : CounterexampleSampleSpace) :
    seqPrefixMax counterexampleProcess i 1 ω =
      ((if ω (i, 0) then 1 else 0 : ℕ) : ℝ) := by
  rw [seqPrefixMax_eq_sup' counterexampleProcess i (by decide) (by decide)]
  have hfilt : Finset.univ.filter (fun j : Fin 3 ↦ j.1 < 1) = {0} := by decide
  simp only [hfilt, Finset.sup'_singleton, counterexampleProcess_apply]
  split_ifs <;> norm_num

private theorem seqPrefixMax_counterexample_two (i : Fin 2) (ω : CounterexampleSampleSpace) :
    seqPrefixMax counterexampleProcess i 2 ω =
      ((if ω (i, 0) || ω (i, 1) then 1 else 0 : ℕ) : ℝ) := by
  rw [seqPrefixMax_eq_sup' counterexampleProcess i (by decide) (by decide)]
  have hfilt : Finset.univ.filter (fun j : Fin 3 ↦ j.1 < 2) = {0, 1} := by decide
  simp only [hfilt]
  cases h0 : ω (i, 0) <;> cases h1 : ω (i, 1) <;> simp [h0, h1]

private theorem seqMaxReward_counterexample_one (i : Fin 2) :
    seqMaxReward counterexampleProcess counterexampleMeasure i 1 = 1 / 2 := by
  simp_rw [seqMaxReward_def, seqPrefixMax_counterexample_one]
  rw [integral_counterexampleMeasure_nat]
  have hsum : (∑ ω : CounterexampleSampleSpace, if ω (i, 0) then 1 else 0) = 32 := by
    fin_cases i <;> decide
  rw [hsum]
  norm_num

private theorem seqMaxReward_counterexample_two (i : Fin 2) :
    seqMaxReward counterexampleProcess counterexampleMeasure i 2 = 3 / 4 := by
  simp_rw [seqMaxReward_def, seqPrefixMax_counterexample_two]
  rw [integral_counterexampleMeasure_nat]
  have hsum : (∑ ω : CounterexampleSampleSpace, if ω (i, 0) || ω (i, 1) then 1 else 0) = 48 := by
    fin_cases i <;> decide
  rw [hsum]
  norm_num

private theorem budgetFinset_two_three_one :
    budgetFinset 2 3 1 = {![1, 2], ![2, 1]} := by
  decide

/-- For `counterexampleProcess` (`M = 2, n = 3, K = 1`), the decoupled maximum sum over
`BudgetSet 2 3 1 = {![1, 2], ![2, 1]}` equals `5 / 4`. -/
theorem decoupledMaxSum_counterexampleProcess :
    decoupledMaxSum counterexampleProcess counterexampleMeasure 1 = 5 / 4 := by
  rw [decoupledMaxSum_eq_sup' _ _ ⟨![1, 2], by simp⟩]
  simp [budgetFinset_two_three_one, Fin.sum_univ_two,
    seqMaxReward_counterexample_one, seqMaxReward_counterexample_two]
  norm_num

/-- Adaptive sampling rule for `M = 2, n = 3, K = 1`: observe sequence `0` at step `0`,
sequence `1` at step `1`, and at step `2` observe sequence `1` if `X_0(0) = 1` and sequence `0`
otherwise. -/
@[expose] def counterexampleRule (m : Fin 3) (ω : CounterexampleSampleSpace) : Finset (Fin 2) :=
  match m with
  | ⟨0, _⟩ => {0}
  | ⟨1, _⟩ => {1}
  | ⟨2, _⟩ => if ω (0, 0) then {1} else {0}

/-- Definitional unfolding of `counterexampleRule`. -/
theorem counterexampleRule_def :
    counterexampleRule = fun (m : Fin 3) (ω : CounterexampleSampleSpace) ↦
      match m with
      | ⟨0, _⟩ => {0}
      | ⟨1, _⟩ => {1}
      | ⟨2, _⟩ => if ω (0, 0) then {1} else {0} :=
  rfl

/-- Adaptive stopping rules paired with `counterexampleRule`: stop sequence `0` at step `0` if
`X_0(0) = 1` and at step `2` otherwise; stop sequence `1` at step `2` if `X_0(0) = 1` and
`X_1(1) = 0`, and at step `1` otherwise. -/
@[expose] def counterexampleStop (i : Fin 2) (ω : CounterexampleSampleSpace) : Fin 3 :=
  match i with
  | ⟨0, _⟩ => if ω (0, 0) then 0 else 2
  | ⟨1, _⟩ => if ω (0, 0) ∧ !ω (1, 1) then 2 else 1

/-- Definitional unfolding of `counterexampleStop`. -/
theorem counterexampleStop_def :
    counterexampleStop = fun (i : Fin 2) (ω : CounterexampleSampleSpace) ↦
      match i with
      | ⟨0, _⟩ => if ω (0, 0) then 0 else 2
      | ⟨1, _⟩ => if ω (0, 0) ∧ !ω (1, 1) then 2 else 1 :=
  rfl

private theorem measurableSet_coord_zero_zero_obs1 :
    MeasurableSet[obsFiltration counterexampleProcess counterexampleRule 1]
      {ω : CounterexampleSampleSpace | ω (0, 0) = true} := by
  have heq : {ω : CounterexampleSampleSpace | ω (0, 0) = true} =
      (obsPair counterexampleProcess counterexampleRule 0 0) ⁻¹' {(true, 1)} := by
    ext ω
    simp [obsPair_apply, obsMasked_def, counterexampleRule, counterexampleProcess_apply]
  rw [heq, obsFiltration_apply, obsSigmaAlgebra_succ_of_lt _ _ (by decide)]
  refine ⟨?_, @MeasurableSet.of_discrete CounterexampleSampleSpace MeasurableSpace.pi _ _⟩
  have hcomp : Measurable[obsSigmaAlgebra counterexampleProcess counterexampleRule 0 ⊔
      ⨆ i : Fin 2, MeasurableSpace.comap
        (obsPair counterexampleProcess counterexampleRule i ⟨0, by decide⟩) inferInstance]
      (obsPair counterexampleProcess counterexampleRule 0 0) :=
    Measurable.of_comap_le (le_sup_of_le_right
      (le_iSup (fun i : Fin 2 ↦ MeasurableSpace.comap
        (obsPair counterexampleProcess counterexampleRule i ⟨0, by decide⟩) inferInstance) 0))
  exact hcomp (measurableSet_singleton _)

private theorem isSamplingRule_counterexampleRule :
    IsSamplingRule counterexampleProcess counterexampleRule := by
  rw [isSamplingRule_iff_obsSigmaAlgebra (fun _ _ ↦ Measurable.of_discrete)]
  intro m
  fin_cases m <;> dsimp only
  · exact measurable_const
  · exact measurable_const
  · have hset : MeasurableSet[obsFiltration counterexampleProcess counterexampleRule 2]
        {ω : CounterexampleSampleSpace | ω (0, 0) = true} :=
      (obsFiltration counterexampleProcess counterexampleRule).mono (by decide) _
        measurableSet_coord_zero_zero_obs1
    have hmeas : Measurable[obsFiltration counterexampleProcess counterexampleRule 2]
        (counterexampleRule 2) :=
      Measurable.ite hset measurable_const measurable_const
    exact hmeas.mono inf_le_left le_rfl

private theorem measurableSet_coord_one_one_false_obs2 :
    MeasurableSet[obsFiltration counterexampleProcess counterexampleRule 2]
      {ω : CounterexampleSampleSpace | ω (1, 1) = false} := by
  have heq : {ω : CounterexampleSampleSpace | ω (1, 1) = false} =
      (obsPair counterexampleProcess counterexampleRule 1 1) ⁻¹' {(true, 0)} := by
    ext ω
    simp [obsPair_apply, obsMasked_def, counterexampleRule, counterexampleProcess_apply]
  rw [heq, obsFiltration_succ_of_lt (fun _ _ ↦ Measurable.of_discrete)
    isSamplingRule_counterexampleRule (by decide)]
  have hcomp : Measurable[obsFiltration counterexampleProcess counterexampleRule 1 ⊔
      ⨆ i : Fin 2, MeasurableSpace.comap
        (obsPair counterexampleProcess counterexampleRule i ⟨1, by decide⟩) inferInstance]
      (obsPair counterexampleProcess counterexampleRule 1 1) :=
    Measurable.of_comap_le (le_sup_of_le_right
      (le_iSup (fun i : Fin 2 ↦ MeasurableSpace.comap
        (obsPair counterexampleProcess counterexampleRule i ⟨1, by decide⟩) inferInstance) 1))
  exact hcomp (measurableSet_singleton _)

/-- `(counterexampleRule, counterexampleStop)` is an admissible joint policy under per-step
observation budget `K = 1`. -/
theorem isAdmissiblePolicy_counterexample :
    IsAdmissiblePolicy counterexampleProcess counterexampleRule counterexampleStop 1 := by
  refine ⟨isSamplingRule_counterexampleRule, fun m ω ↦ ?_, fun i ↦ ?_, fun i ω ↦ ?_⟩
  · fin_cases m <;> dsimp only
    · simp [counterexampleRule]
    · simp [counterexampleRule]
    · dsimp [counterexampleRule]
      split_ifs <;> simp
  · rw [← stoppingTimeOfFin_def, isStoppingTime_stoppingTimeOfFin_iff]
    intro m
    fin_cases i <;> fin_cases m <;> dsimp only
    · change MeasurableSet[obsFiltration counterexampleProcess counterexampleRule 1]
        {ω : CounterexampleSampleSpace | counterexampleStop 0 ω = 0}
      have heq : {ω : CounterexampleSampleSpace | counterexampleStop 0 ω = 0} =
          {ω : CounterexampleSampleSpace | ω (0, 0) = true} := by
        ext ω; simp [counterexampleStop]
      rw [heq]
      exact measurableSet_coord_zero_zero_obs1
    · change MeasurableSet[obsFiltration counterexampleProcess counterexampleRule 2]
        {ω : CounterexampleSampleSpace | counterexampleStop 0 ω = 1}
      have heq : {ω : CounterexampleSampleSpace | counterexampleStop 0 ω = 1} = ∅ := by
        ext ω
        simp only [counterexampleStop, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        split_ifs <;> decide
      rw [heq]
      exact @MeasurableSet.empty CounterexampleSampleSpace
        (obsFiltration counterexampleProcess counterexampleRule 2)
    · change MeasurableSet[obsFiltration counterexampleProcess counterexampleRule 3]
        {ω : CounterexampleSampleSpace | counterexampleStop 0 ω = 2}
      have heq : {ω : CounterexampleSampleSpace | counterexampleStop 0 ω = 2} =
          {ω : CounterexampleSampleSpace | ω (0, 0) = true}ᶜ := by
        ext ω; simp [counterexampleStop]
      rw [heq]
      exact ((obsFiltration counterexampleProcess counterexampleRule).mono (by decide) _
        measurableSet_coord_zero_zero_obs1).compl
    · change MeasurableSet[obsFiltration counterexampleProcess counterexampleRule 1]
        {ω : CounterexampleSampleSpace | counterexampleStop 1 ω = 0}
      have heq : {ω : CounterexampleSampleSpace | counterexampleStop 1 ω = 0} = ∅ := by
        ext ω
        simp only [counterexampleStop, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        split_ifs <;> decide
      rw [heq]
      exact @MeasurableSet.empty CounterexampleSampleSpace
        (obsFiltration counterexampleProcess counterexampleRule 1)
    · change MeasurableSet[obsFiltration counterexampleProcess counterexampleRule 2]
        {ω : CounterexampleSampleSpace | counterexampleStop 1 ω = 1}
      have heq : {ω : CounterexampleSampleSpace | counterexampleStop 1 ω = 1} =
          ({ω : CounterexampleSampleSpace | ω (0, 0) = true} ∩
            {ω : CounterexampleSampleSpace | ω (1, 1) = false})ᶜ := by
        ext ω
        cases h00 : ω (0, 0) <;> cases h11 : ω (1, 1) <;> simp [counterexampleStop, h00, h11]
      rw [heq]
      have h0 : MeasurableSet[obsFiltration counterexampleProcess counterexampleRule 2]
          {ω : CounterexampleSampleSpace | ω (0, 0) = true} :=
        (obsFiltration counterexampleProcess counterexampleRule).mono (by decide) _
          measurableSet_coord_zero_zero_obs1
      exact (h0.inter measurableSet_coord_one_one_false_obs2).compl
    · change MeasurableSet[obsFiltration counterexampleProcess counterexampleRule 3]
        {ω : CounterexampleSampleSpace | counterexampleStop 1 ω = 2}
      have heq : {ω : CounterexampleSampleSpace | counterexampleStop 1 ω = 2} =
          {ω : CounterexampleSampleSpace | ω (0, 0) = true} ∩
            {ω : CounterexampleSampleSpace | ω (1, 1) = false} := by
        ext ω
        cases h00 : ω (0, 0) <;> cases h11 : ω (1, 1) <;> simp [counterexampleStop, h00, h11]
      rw [heq]
      have h0 : MeasurableSet[obsFiltration counterexampleProcess counterexampleRule 2]
          {ω : CounterexampleSampleSpace | ω (0, 0) = true} :=
        (obsFiltration counterexampleProcess counterexampleRule).mono (by decide) _
          measurableSet_coord_zero_zero_obs1
      exact (obsFiltration counterexampleProcess counterexampleRule).mono (by decide) _
        (h0.inter measurableSet_coord_one_one_false_obs2)
  · fin_cases i <;> dsimp only
    · dsimp [counterexampleStop]
      split_ifs with h <;> simp [counterexampleRule, h]
    · dsimp [counterexampleStop]
      split_ifs with h
      · simp [counterexampleRule, h.1]
      · simp [counterexampleRule]

private theorem stopped_zero_eq_nat (ω : CounterexampleSampleSpace) :
    counterexampleProcess 0 (counterexampleStop 0 ω) ω =
      ((if ω (0, 0) || ω (0, 2) then 1 else 0 : ℕ) : ℝ) := by
  cases h00 : ω (0, 0) <;> cases h02 : ω (0, 2) <;> simp [counterexampleStop, h00, h02]

private theorem stopped_one_eq_nat (ω : CounterexampleSampleSpace) :
    counterexampleProcess 1 (counterexampleStop 1 ω) ω =
      ((if ω (1, 1) || (ω (0, 0) && ω (1, 2)) then 1 else 0 : ℕ) : ℝ) := by
  cases h00 : ω (0, 0) <;> cases h11 : ω (1, 1) <;> cases h12 : ω (1, 2) <;>
    simp [counterexampleStop, h00, h11, h12]

/-- Expected total reward of `counterexampleStop` under `counterexampleMeasure` equals `11 / 8`
(`3 / 4` from sequence `0` plus `5 / 8` from sequence `1`). -/
theorem policyReward_counterexample :
    policyReward counterexampleProcess counterexampleMeasure counterexampleStop = 11 / 8 := by
  rw [policyReward_def, Fin.sum_univ_two]
  simp_rw [stopped_zero_eq_nat, stopped_one_eq_nat]
  rw [integral_counterexampleMeasure_nat, integral_counterexampleMeasure_nat]
  have hsum0 : (∑ ω : CounterexampleSampleSpace, if ω (0, 0) || ω (0, 2) then 1 else 0) = 48 := by
    decide
  have hsum1 : (∑ ω : CounterexampleSampleSpace,
      if ω (1, 1) || (ω (0, 0) && ω (1, 2)) then 1 else 0) = 40 := by
    decide
  rw [hsum0, hsum1]
  norm_num

/-- Strict violation of the Section III decoupled upper bound (`Eq. (9)` and `Eq. (16)` /
`\eqref{tsh}`, Theorem III.1): on `counterexampleProcess` (`M = 2, n = 3, K = 1`),
`decoupledMaxSum = 5 / 4 < 11 / 8 ≤ jointOptValue`. -/
theorem decoupledMaxSum_lt_jointOptValue_counterexample :
    decoupledMaxSum counterexampleProcess counterexampleMeasure 1 <
      jointOptValue counterexampleProcess counterexampleMeasure 1 := by
  have hmod := isMultiSeqModel_counterexampleProcess
  have hle : policyReward counterexampleProcess counterexampleMeasure counterexampleStop ≤
      jointOptValue counterexampleProcess counterexampleMeasure 1 :=
    le_jointOptValue hmod.nonneg hmod.integrable isAdmissiblePolicy_counterexample
  rw [decoupledMaxSum_counterexampleProcess, policyReward_counterexample] at *
  linarith

/-- Negated universal form of the Section III decoupled upper bound (`Eq. (9)` and `Eq. (16)` /
`\eqref{tsh}`): `jointOptValue X P K ≤ decoupledMaxSum X P K` does NOT hold universally over
`IsMultiSeqModel X P` with `K < M` and `M ≤ K * n`. -/
theorem not_jointOptValue_le_decoupledMaxSum :
    ¬ (∀ {Ω : Type} [MeasurableSpace Ω] {M n K : ℕ}
        {X : Fin M → Fin n → Ω → ℝ} {P : Measure Ω},
        IsMultiSeqModel X P → K < M → M ≤ K * n →
          jointOptValue X P K ≤ decoupledMaxSum X P K) := by
  intro hall
  have hle := hall (Ω := CounterexampleSampleSpace) (M := 2) (n := 3) (K := 1)
    isMultiSeqModel_counterexampleProcess (by decide) (by decide)
  linarith [decoupledMaxSum_lt_jointOptValue_counterexample]

/-- Direct negation on `counterexampleProcess` (`M = 2, n = 3, K = 1`): `jointOptValue` is
not bounded above by `decoupledMaxSum`. -/
theorem not_le_decoupledMaxSum_counterexample :
    ¬ LE.le (jointOptValue counterexampleProcess counterexampleMeasure 1)
      (decoupledMaxSum counterexampleProcess counterexampleMeasure 1) :=
  not_le_of_gt decoupledMaxSum_lt_jointOptValue_counterexample

/-- Non-equality witness on `counterexampleProcess` (`M = 2, n = 3, K = 1`):
`jointOptValue ≠ decoupledMaxSum`. -/
theorem jointOptValue_ne_decoupledMaxSum_counterexample :
    jointOptValue counterexampleProcess counterexampleMeasure 1 ≠
      decoupledMaxSum counterexampleProcess counterexampleMeasure 1 :=
  (ne_of_lt decoupledMaxSum_lt_jointOptValue_counterexample).symm

/-! ### 3. Gaussian-Density Formula & Blom Convexity (`Section IV.D`, Eq. `(33)`–`(34)`) -/

/-- Closed-form sampling rate formula printed in the Gaussian-density example of Section IV.D
(`Eq. (34)` / `\eqref{hc2}`), which omits the trailing `- 0.25 / n` shift from the Lagrangian
stationarity solution. -/
@[expose] noncomputable def gaussianPaperC {M : ℕ} (σ : Fin M → ℝ) (n K : ℕ) (i : Fin M) : ℝ :=
  (√(σ i) / ((∑ j : Fin M, √(σ j)) / (M : ℝ))) * ((K : ℝ) / (M : ℝ) + (1 / 4 : ℝ) / (n : ℝ))

/-- Definitional unfolding of `gaussianPaperC`. -/
theorem gaussianPaperC_def {M : ℕ} (σ : Fin M → ℝ) (n K : ℕ) (i : Fin M) :
    gaussianPaperC σ n K i =
      (√(σ i) / ((∑ j : Fin M, √(σ j)) / (M : ℝ))) *
        ((K : ℝ) / (M : ℝ) + (1 / 4 : ℝ) / (n : ℝ)) :=
  rfl

/-- Coordinate evaluation of `gaussianPaperC`. -/
@[simp, grind =]
theorem gaussianPaperC_apply {M : ℕ} (σ : Fin M → ℝ) (n K : ℕ) (i : Fin M) :
    gaussianPaperC σ n K i =
      (√(σ i) / ((∑ j : Fin M, √(σ j)) / (M : ℝ))) *
        ((K : ℝ) / (M : ℝ) + (1 / 4 : ℝ) / (n : ℝ)) :=
  rfl

/-- Summing `gaussianPaperC σ n K` across all `M` sequences yields `K + (1 / 4) * M / n` rather
than `K` whenever `1 ≤ M` and every `σ i > 0`. -/
theorem sum_gaussianPaperC_eq {M : ℕ} (hM : 1 ≤ M) {σ : Fin M → ℝ}
    (hσ : ∀ i : Fin M, 0 < σ i) (n K : ℕ) :
    (∑ i : Fin M, gaussianPaperC σ n K i) =
      (K : ℝ) + (1 / 4 : ℝ) * (M : ℝ) / (n : ℝ) := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hS_pos : 0 < ∑ j : Fin M, √(σ j) :=
    Finset.sum_pos (fun j _ ↦ Real.sqrt_pos.mpr (hσ j)) ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  have hS0 : (∑ j : Fin M, √(σ j)) ≠ 0 := hS_pos.ne'
  simp only [gaussianPaperC_def, ← Finset.sum_mul, ← Finset.sum_div]
  field_simp [hM0, hS0]

/-- For all `M ≥ 1`, `n ≥ 1`, and strictly positive variances `σ i > 0`, `gaussianPaperC σ n K`
violates `∑ i, c_i = K` and therefore lies outside the continuous feasible set `domainD M K`. -/
theorem gaussianPaperC_notMem_domainD {M : ℕ} (hM : 1 ≤ M) {n : ℕ} (hn : 1 ≤ n)
    {σ : Fin M → ℝ} (hσ : ∀ i : Fin M, 0 < σ i) (K : ℕ) :
    WithLp.toLp 2 (gaussianPaperC σ n K) ∉ domainD M (K : ℝ) := by
  intro hc
  have hsum : (∑ i : Fin M, gaussianPaperC σ n K i) = (K : ℝ) := (mem_domainD_iff.mp hc).2
  rw [sum_gaussianPaperC_eq hM hσ n K] at hsum
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpos : (0 : ℝ) < (1 / 4 : ℝ) * (M : ℝ) / (n : ℝ) := by positivity
  linarith

/-- Repaired Lagrangian stationarity formula for the Gaussian-density example of Section IV.D,
restoring the trailing `- 0.25 / n` shift. -/
@[expose] noncomputable def gaussianCorrectedC {M : ℕ} (σ : Fin M → ℝ) (n K : ℕ) (i : Fin M) : ℝ :=
  gaussianPaperC σ n K i - (1 / 4 : ℝ) / (n : ℝ)

/-- Definitional unfolding of `gaussianCorrectedC`. -/
theorem gaussianCorrectedC_def {M : ℕ} (σ : Fin M → ℝ) (n K : ℕ) (i : Fin M) :
    gaussianCorrectedC σ n K i = gaussianPaperC σ n K i - (1 / 4 : ℝ) / (n : ℝ) :=
  rfl

/-- Coordinate evaluation of `gaussianCorrectedC`. -/
@[simp, grind =]
theorem gaussianCorrectedC_apply {M : ℕ} (σ : Fin M → ℝ) (n K : ℕ) (i : Fin M) :
    gaussianCorrectedC σ n K i = gaussianPaperC σ n K i - (1 / 4 : ℝ) / (n : ℝ) :=
  rfl

/-- Restoring the `- 0.25 / n` shift in `gaussianCorrectedC σ n K` recovers the exact budget-sum
constraint `∑ i, c_i = K` whenever `1 ≤ M` and every `σ i > 0`. -/
theorem sum_gaussianCorrectedC_eq {M : ℕ} (hM : 1 ≤ M) {σ : Fin M → ℝ}
    (hσ : ∀ i : Fin M, 0 < σ i) (n K : ℕ) :
    (∑ i : Fin M, gaussianCorrectedC σ n K i) = (K : ℝ) := by
  simp only [gaussianCorrectedC_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [sum_gaussianPaperC_eq hM hσ n K]
  ring

/-- Whenever `1 ≤ M`, every `σ i > 0`, and the interior stationarity coordinates lie in `[0, 1]`,
`gaussianCorrectedC σ n K` belongs to `domainD M K`. -/
theorem gaussianCorrectedC_mem_domainD {M : ℕ} (hM : 1 ≤ M) {σ : Fin M → ℝ}
    (hσ : ∀ i : Fin M, 0 < σ i) (n K : ℕ)
    (hbounds : ∀ i : Fin M, 0 ≤ gaussianCorrectedC σ n K i ∧ gaussianCorrectedC σ n K i ≤ 1) :
    WithLp.toLp 2 (gaussianCorrectedC σ n K) ∈ domainD M (K : ℝ) :=
  mem_domainD_iff.mpr ⟨hbounds, sum_gaussianCorrectedC_eq hM hσ n K⟩

/-- Convex Blom minimization counterexample (`Section IV.D`, Eq. `(33)`): for `M = 2`, `K = 1`,
every horizon `n ≥ 2` (satisfying `1 ≤ K < M ≤ K * n`), and distinct variances `σ = ![4, 1]`,
`gaussianOptimalC σ n 1` lies in `domainD 2 1`, yet it is NOT a maximizer of `gaussianApproxObj`
on `domainD 2 1` because
`gaussianApproxObj ![4, 1] n ![1, 0] > 4 > 18 / (2 * n + 1) =
gaussianApproxObj ![4, 1] n (gaussianOptimalC ![4, 1] n 1)`. -/
theorem not_isMaxOn_gaussianApproxObj_gaussianOptimalC {n : ℕ} (hn : 2 ≤ n) :
    let σ : Fin 2 → ℝ := ![4, 1]
    (0 < σ 0 ∧ 0 < σ 1 ∧ σ 0 ≠ σ 1) ∧
    (1 ≤ (1 : ℕ) ∧ (1 : ℕ) < 2 ∧ 2 ≤ 1 * n) ∧
    gaussianOptimalC σ n 1 ∈ domainD 2 (1 : ℝ) ∧
      ¬ IsMaxOn (gaussianApproxObj σ n) (domainD 2 (1 : ℝ))
        (gaussianOptimalC σ n 1) := by
  intro σ
  have hσ_pos : ∀ i : Fin 2, 0 < σ i := fun i ↦ by fin_cases i <;> norm_num [σ]
  have hσ_props : 0 < σ 0 ∧ 0 < σ 1 ∧ σ 0 ≠ σ 1 := by
    refine ⟨?_, ?_, ?_⟩ <;> norm_num [σ]
  have hstanding : 1 ≤ (1 : ℕ) ∧ (1 : ℕ) < 2 ∧ 2 ≤ 1 * n := by omega
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hsqrt4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt1 : √(1 : ℝ) = 1 := Real.sqrt_one
  have hc0 : gaussianOptimalC σ n 1 0 = 2 / 3 + 1 / (12 * (n : ℝ)) := by
    simp only [gaussianOptimalC_apply, Fin.sum_univ_two, σ, Matrix.cons_val_zero,
      Matrix.cons_val_one, hsqrt4, hsqrt1, Nat.cast_ofNat, Nat.cast_one]
    field_simp [hn_pos.ne']
    ring
  have hc1 : gaussianOptimalC σ n 1 1 = 1 / 3 - 1 / (12 * (n : ℝ)) := by
    simp only [gaussianOptimalC_apply, Fin.sum_univ_two, σ, Matrix.cons_val_zero,
      Matrix.cons_val_one, hsqrt4, hsqrt1, Nat.cast_ofNat, Nat.cast_one]
    field_simp [hn_pos.ne']
    ring
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hmem : gaussianOptimalC σ n 1 ∈ domainD 2 (1 : ℝ) := by
    rw [mem_domainD_iff]
    refine ⟨fun i ↦ ?_, by
      simpa only [Nat.cast_one] using
        sum_gaussianOptimalC_eq (M := 2) (σ := σ) (by decide) hσ_pos hn1 1⟩
    fin_cases i <;> dsimp
    · rw [hc0]
      have hle : 1 / (12 * (n : ℝ)) ≤ 1 / 24 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      constructor <;> [positivity; linarith]
    · rw [hc1]
      have hle : 1 / (12 * (n : ℝ)) ≤ 1 / 24 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      constructor <;> [linarith; linarith [show (0 : ℝ) < 1 / (12 * (n : ℝ)) by positivity]]
  refine ⟨hσ_props, hstanding, hmem, fun hmax ↦ ?_⟩
  let c' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hc' : c' ∈ domainD 2 (1 : ℝ) := by
    rw [mem_domainD_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> simp [c']
    · simp [c', Fin.sum_univ_two]
  have hle : gaussianApproxObj σ n c' ≤ gaussianApproxObj σ n (gaussianOptimalC σ n 1) := hmax hc'
  have hval1 : 4 < gaussianApproxObj σ n c' := by
    rw [gaussianApproxObj_def, Fin.sum_univ_two]
    simp only [c', σ, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul, zero_add]
    have hpos_term : 0 < (4 : ℝ) / ((n : ℝ) + 1 / 4) := by positivity
    linarith [show (1 : ℝ) / (1 / 4 : ℝ) = 4 by norm_num]
  have hval2 : gaussianApproxObj σ n (gaussianOptimalC σ n 1) = 18 / (2 * (n : ℝ) + 1) := by
    rw [gaussianApproxObj_def, Fin.sum_univ_two, hc0, hc1]
    simp only [σ, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hden0 : (2 / 3 + 1 / (12 * (n : ℝ))) * (n : ℝ) + 1 / 4 = (2 * (n : ℝ) + 1) / 3 := by
      field_simp [hn_pos.ne']; ring
    have hden1 : (1 / 3 - 1 / (12 * (n : ℝ))) * (n : ℝ) + 1 / 4 = (2 * (n : ℝ) + 1) / 6 := by
      field_simp [hn_pos.ne']; ring
    have hden : 2 * (n : ℝ) + 1 ≠ 0 := by linarith
    rw [hden0, hden1]
    field_simp [hden]
    ring
  have hupper : (18 : ℝ) / (2 * (n : ℝ) + 1) ≤ 18 / 5 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  linarith

/-- Corollary for the full Blom objective (`Section IV.D`, unnumbered Blom display at lines
408–410 and Eq. `(33)`): for every horizon `n ≥ 2` and any mean vector `μ : Fin 2 → ℝ`,
`gaussianOptimalC ![4, 1] n 1` is NOT a maximizer of `gaussianBlomObj μ ![4, 1] n` on
`domainD 2 1`. -/
theorem not_isMaxOn_gaussianBlomObj_gaussianOptimalC {n : ℕ} (hn : 2 ≤ n) (μ : Fin 2 → ℝ) :
    ¬ IsMaxOn (gaussianBlomObj μ ![4, 1] n) (domainD 2 (1 : ℝ))
      (gaussianOptimalC ![4, 1] n 1) := by
  intro hmax
  refine (not_isMaxOn_gaussianApproxObj_gaussianOptimalC hn).2.2.2 fun c hc ↦ ?_
  have hle := hmax hc
  change gaussianBlomObj μ ![4, 1] n c ≤
    gaussianBlomObj μ ![4, 1] n (gaussianOptimalC ![4, 1] n 1) at hle
  rw [gaussianBlomObj_eq_add_mul_gaussianApproxObj,
    gaussianBlomObj_eq_add_mul_gaussianApproxObj] at hle
  have hfac : 0 < √(Real.pi / 2) * (10 / 8) :=
    mul_pos (Real.sqrt_pos.mpr (by positivity)) (by norm_num)
  exact le_of_mul_le_mul_left (le_of_add_le_add_left hle) hfac

/-! ### 4. Boundary Discontinuity and Non-Vanishing Gradient Ratio on `domainD M K` (`Section IV.B`)
-/

/-- Whenever `0 < a < b` and `1 ≤ n`,
`singleG (uniformPDFReal a b) (densityCDF (uniformPDFReal a b)) n` has a jump discontinuity of
size `a` at `c = 0` (`singleG ... 0 = 0`, whereas `singleG ... c → a` as `c → 0⁺`) and is
therefore not continuous at `0`. -/
theorem not_continuousAt_singleG_uniformPDFReal_zero {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {n : ℕ} (hn : 1 ≤ n) :
    ¬ ContinuousAt (singleG (uniformPDFReal a b) (densityCDF (uniformPDFReal a b)) n) 0 := by
  intro hcont
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlim_rhs : Filter.Tendsto (fun c : ℝ ↦ b - (b - a) / (c * (n : ℝ) + 1))
      (nhdsWithin 0 (Ioi 0)) (nhds a) := by
    have hcont_rhs : ContinuousAt (fun c : ℝ ↦ b - (b - a) / (c * (n : ℝ) + 1)) 0 := by
      refine ContinuousAt.sub continuousAt_const (ContinuousAt.div continuousAt_const ?_ ?_)
      · exact (continuousAt_id.mul continuousAt_const).add continuousAt_const
      · norm_num
    have hlim0 : Filter.Tendsto (fun c : ℝ ↦ b - (b - a) / (c * (n : ℝ) + 1))
        (nhdsWithin 0 (Ioi 0)) (nhds (b - (b - a) / ((0 : ℝ) * (n : ℝ) + 1))) :=
      hcont_rhs.continuousWithinAt
    have heq_a : b - (b - a) / ((0 : ℝ) * (n : ℝ) + 1) = a := by ring
    rwa [heq_a] at hlim0
  have hev : (fun c : ℝ ↦ b - (b - a) / (c * (n : ℝ) + 1)) =ᶠ[nhdsWithin 0 (Ioi 0)]
      singleG (uniformPDFReal a b) (densityCDF (uniformPDFReal a b)) n := by
    refine Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun c (hc : 0 < c) ↦ ?_
    exact (singleG_uniformPDFReal_eq ha.le hab (mul_pos hc hn_pos)).symm
  have hlim_lhs : Filter.Tendsto
      (singleG (uniformPDFReal a b) (densityCDF (uniformPDFReal a b)) n)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have hcw : Filter.Tendsto
        (singleG (uniformPDFReal a b) (densityCDF (uniformPDFReal a b)) n)
        (nhdsWithin 0 (Ioi 0))
        (nhds (singleG (uniformPDFReal a b) (densityCDF (uniformPDFReal a b)) n 0)) :=
      hcont.continuousWithinAt
    rwa [singleG_zero_right] at hcw
  have h0a : (0 : ℝ) = a := tendsto_nhds_unique hlim_lhs (hlim_rhs.congr' hev)
  linarith

/-- On zero-anchored uniform distributions `U[0, b_i]` (`0 < b_i`) with `1 ≤ K < M`, boundary
points `c₀ ∈ domainD M K` with `c₀ ⟨K, hKM⟩ = 0` force `maxGradNorm (objG f F n) K / n ≥ b_K > 0`
for every `n ≥ 1`, refuting `Tendsto (fun n ↦ maxGradNorm (objG f F n) K / n) atTop (𝓝 0)` on the
full domain `domainD M K`. -/
theorem div_le_maxGradNorm_div_zeroUniform {M K n : ℕ} (hKM : K < M) (hn : 1 ≤ n)
    {b : Fin M → ℝ} (hb : ∀ i, 0 < b i) :
    let f : Fin M → ℝ → ℝ := fun i ↦ uniformPDFReal 0 (b i)
    let F : Fin M → ℝ → ℝ := fun i ↦ densityCDF (f i)
    b ⟨K, hKM⟩ ≤ maxGradNorm (objG f F n) (K : ℝ) / (n : ℝ) := by
  intro f F
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let U : Set (EuclideanSpace ℝ (Fin M)) := {c | ∀ i : Fin M, -1 < c i * (n : ℝ)}
  have hUopen : IsOpen U := by
    have heq : U = ⋂ i : Fin M, {c : EuclideanSpace ℝ (Fin M) | -1 < c i * (n : ℝ)} := by
      ext c; simp [U]
    rw [heq]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.mul continuous_const)
  have heqU : ∀ c ∈ U, objG f F n c = uniformRelaxObj 0 b n c := by
    intro c hc
    rw [objG_eq_sum_singleG, uniformRelaxObj_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hci : -1 < c i * (n : ℝ) := hc i
    rw [singleG_def]
    have hcongr :
        (fun x ↦ x * (F i x) ^ (c i * (n : ℝ) - 1) * f i x) =
          (Ioc (0 : ℝ) (b i)).indicator (fun x ↦ (x / b i) ^ (c i * (n : ℝ))) := by
      ext x
      by_cases hx : x ∈ Ioc (0 : ℝ) (b i)
      · have hF_eq : F i x = x / b i := by
          simpa [F, f] using
            densityCDF_uniformPDFReal_of_mem_Icc le_rfl (hb i) (Ioc_subset_Icc_self hx)
        have hf_eq : f i x = (b i)⁻¹ := by
          simpa [f] using uniformPDFReal_of_mem (a := (0 : ℝ)) (b := b i) hx
        have hxb : 0 < x / b i := div_pos hx.1 (hb i)
        rw [indicator_of_mem hx, hF_eq, hf_eq]
        calc
          x * (x / b i) ^ (c i * (n : ℝ) - 1) * (b i)⁻¹
            = (x / b i) ^ (1 : ℝ) * (x / b i) ^ (c i * (n : ℝ) - 1) := by
                rw [Real.rpow_one, div_eq_mul_inv]; ring
          _ = (x / b i) ^ (1 + (c i * (n : ℝ) - 1)) := (Real.rpow_add hxb 1 _).symm
          _ = (x / b i) ^ (c i * (n : ℝ)) := by ring_nf
      · rw [indicator_of_notMem hx]
        simp [f, uniformPDFReal_of_notMem hx]
    rw [hcongr, setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.mpr Ioc_subset_Ioi_self, ← intervalIntegral.integral_of_le (hb i).le]
    have hcomp : ∫ x in (0 : ℝ)..(b i), (x / b i) ^ (c i * (n : ℝ)) =
        b i * ∫ u in (0 : ℝ)..1, u ^ (c i * (n : ℝ)) := by
      have hinv := intervalIntegral.inv_mul_integral_comp_div
        (a := (0 : ℝ)) (b := b i) (f := fun u : ℝ ↦ u ^ (c i * (n : ℝ))) (b i)
      rw [zero_div, div_self (hb i).ne'] at hinv
      calc
        ∫ x in (0 : ℝ)..(b i), (x / b i) ^ (c i * (n : ℝ))
          = b i * ((b i)⁻¹ * ∫ x in (0 : ℝ)..(b i), (x / b i) ^ (c i * (n : ℝ))) := by
              rw [← mul_assoc, mul_inv_cancel₀ (hb i).ne', one_mul]
        _ = b i * ∫ u in (0 : ℝ)..1, u ^ (c i * (n : ℝ)) := by rw [hinv]
    have hrpow : ∫ u in (0 : ℝ)..1, u ^ (c i * (n : ℝ)) = 1 / (c i * (n : ℝ) + 1) := by
      rw [integral_rpow (Or.inl hci), Real.one_rpow, Real.zero_rpow (by linarith), sub_zero]
    have hden : c i * (n : ℝ) + 1 ≠ 0 := by linarith
    rw [hcomp, hrpow, Pi.zero_apply, sub_zero]
    field_simp [hden]
    ring
  have hDU : domainD M (K : ℝ) ⊆ U := fun c hc i ↦ by
    have hc' := mem_domainD_iff.mp hc
    have h0 : 0 ≤ c i * (n : ℝ) := mul_nonneg (hc'.1 i).1 (Nat.cast_nonneg n)
    linarith
  have hcd : ContDiffOn ℝ 1 (uniformRelaxObj 0 b n) U := by
    have hfun : uniformRelaxObj 0 b n =
        fun x : EuclideanSpace ℝ (Fin M) ↦
          ∑ i : Fin M, (b i - b i / (x i * (n : ℝ) + 1)) := by
      ext x
      simp [uniformRelaxObj_def]
    rw [hfun]
    refine ContDiffOn.sum fun i _ ↦ ?_
    let pr : EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i
    have hlin : ContDiffOn ℝ 1 (fun x : EuclideanSpace ℝ (Fin M) ↦ pr x * (n : ℝ) + 1) U :=
      ((pr.contDiff.contDiffOn (s := U) (n := 1)).mul
        (contDiffOn_const (c := (n : ℝ)))).add (contDiffOn_const (c := (1 : ℝ)))
    exact (contDiffOn_const (c := b i)).sub
      ((contDiffOn_const (c := b i)).div hlin fun x hx ↦ by have hi := hx i; linarith)
  have hbdd : BddAbove ((fun c ↦ ‖gradient (objG f F n) c‖) '' domainD M (K : ℝ)) := by
    have hcont : ContinuousOn (fun c ↦ ‖gradient (objG f F n) c‖) (domainD M (K : ℝ)) := by
      have hgradEq : ∀ c ∈ U, gradient (objG f F n) c = gradient (uniformRelaxObj 0 b n) c := by
        intro c hc
        have hev : objG f F n =ᶠ[𝓝 c] uniformRelaxObj 0 b n :=
          Filter.eventuallyEq_of_mem (hUopen.mem_nhds hc) heqU
        simp only [gradient, hev.fderiv_eq]
      have hcontF : ContinuousOn (fun c ↦ fderiv ℝ (uniformRelaxObj 0 b n) c) U :=
        hcd.continuousOn_fderiv_of_isOpen hUopen le_rfl
      have hcontN : ContinuousOn (fun c ↦ ‖gradient (uniformRelaxObj 0 b n) c‖) U := by
        simpa only [norm_gradient_eq_norm_fderiv] using hcontF.norm
      exact (hcontN.mono hDU).congr fun c hc ↦ by rw [hgradEq c (hDU hc)]
    exact bddAbove_norm_gradient_of_continuousOn hcont
  let c₀ : EuclideanSpace ℝ (Fin M) :=
    WithLp.toLp 2 fun i : Fin M ↦ if (i : ℕ) < K then (1 : ℝ) else 0
  have hc₀ : c₀ ∈ domainD M (K : ℝ) := by
    rw [mem_domainD_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · dsimp only [c₀]; split_ifs <;> norm_num
    · have hcard : (Finset.univ.filter (fun i : Fin M ↦ (i : ℕ) < K)).card = K := by
        let e : Fin K ↪ Fin M := Fin.castLEEmb hKM.le
        have heq : Finset.univ.filter (fun i : Fin M ↦ (i : ℕ) < K) = Finset.univ.map e := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, e]
          exact ⟨fun hi ↦ ⟨⟨i, hi⟩, rfl⟩, by rintro ⟨j, rfl⟩; exact j.isLt⟩
        rw [heq, Finset.card_map, Finset.card_fin]
      change (∑ i : Fin M, if (i : ℕ) < K then (1 : ℝ) else 0) = (K : ℝ)
      simp [Finset.sum_boole, hcard]
  let i₀ : Fin M := ⟨K, hKM⟩
  have hc₀_i₀ : c₀ i₀ = 0 := by simp only [c₀, i₀, lt_irrefl, ↓reduceIte]
  let v : EuclideanSpace ℝ (Fin M) :=
    WithLp.toLp 2 fun i : Fin M ↦ if i = i₀ then (1 : ℝ) else 0
  have hv_norm : ‖v‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg v) zero_le_one, EuclideanSpace.real_norm_sq_eq]
    dsimp only [v]
    simp [Finset.sum_ite_eq' Finset.univ i₀]
  have hline : HasDerivAt (fun t : ℝ ↦ objG f F n (c₀ + t • v)) (b i₀ * (n : ℝ)) 0 := by
    have hev : (fun t : ℝ ↦ uniformRelaxObj 0 b n (c₀ + t • v)) =ᶠ[𝓝 (0 : ℝ)]
        (fun t : ℝ ↦ objG f F n (c₀ + t • v)) := by
      have hcont_line : Continuous (fun t : ℝ ↦ c₀ + t • v) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hmem0 : c₀ + (0 : ℝ) • v ∈ U := by simpa using hDU hc₀
      filter_upwards [(hUopen.preimage hcont_line).mem_nhds hmem0] with t ht
      exact (heqU (c₀ + t • v) ht).symm
    have hrel_eq : (fun t : ℝ ↦ uniformRelaxObj 0 b n (c₀ + t • v)) =
        fun t : ℝ ↦ ∑ i : Fin M,
          (b i - b i / ((c₀ i + (if i = i₀ then t else 0)) * (n : ℝ) + 1)) := by
      ext t
      rw [uniformRelaxObj_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [v]
      simp only [Pi.zero_apply, sub_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      by_cases hi : i = i₀ <;> simp [hi]
    have hderiv_sum : HasDerivAt
        (fun t : ℝ ↦ ∑ i : Fin M,
          (b i - b i / ((c₀ i + (if i = i₀ then t else 0)) * (n : ℝ) + 1)))
        (∑ i : Fin M, if i = i₀ then b i₀ * (n : ℝ) else 0) 0 := by
      have hterm : ∀ i : Fin M,
          HasDerivAt
            (fun t : ℝ ↦ b i - b i / ((c₀ i + (if i = i₀ then t else 0)) * (n : ℝ) + 1))
            (if i = i₀ then b i₀ * (n : ℝ) else 0) 0 := by
        intro i
        by_cases hi : i = i₀
        · subst hi
          simp only [↓reduceIte, hc₀_i₀, zero_add]
          have h1 : HasDerivAt (fun t : ℝ ↦ t * (n : ℝ) + 1) (n : ℝ) 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (n : ℝ)).add_const 1
          have h2 := ((h1.inv (by norm_num)).const_mul (b i₀)).const_sub (b i₀)
          have hev2 : (fun t : ℝ ↦ b i₀ - b i₀ / (t * (n : ℝ) + 1)) =ᶠ[𝓝 (0 : ℝ)]
              (fun t : ℝ ↦ b i₀ - b i₀ * (t * (n : ℝ) + 1)⁻¹) :=
            Filter.Eventually.of_forall fun t ↦ by ring
          convert h2.congr_of_eventuallyEq hev2 using 1
          ring
        · simp only [hi, ↓reduceIte, add_zero]
          exact hasDerivAt_const (0 : ℝ) (b i - b i / (c₀ i * (n : ℝ) + 1))
      exact (HasDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦ hterm i).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t ↦ by simp)
    simp only [Finset.sum_ite_eq' Finset.univ i₀ (fun _ ↦ b i₀ * (n : ℝ)),
      Finset.mem_univ, ↓reduceIte] at hderiv_sum
    exact (hrel_eq ▸ hderiv_sum).congr_of_eventuallyEq hev.symm
  have hfderiv_line : HasDerivAt (fun t : ℝ ↦ objG f F n (c₀ + t • v))
      (fderiv ℝ (objG f F n) c₀ v) 0 := by
    have hdiff_c₀ : DifferentiableAt ℝ (objG f F n) c₀ := by
      have hev : objG f F n =ᶠ[𝓝 c₀] uniformRelaxObj 0 b n :=
        Filter.eventuallyEq_of_mem (hUopen.mem_nhds (hDU hc₀)) heqU
      exact ((hcd.differentiableOn one_ne_zero).differentiableAt
        (hUopen.mem_nhds (hDU hc₀))).congr_of_eventuallyEq hev
    have hdiff_c₀' : DifferentiableAt ℝ (objG f F n) (c₀ + (0 : ℝ) • v) := by
      simpa using hdiff_c₀
    have hline_v : HasDerivAt (fun t : ℝ ↦ c₀ + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add c₀
    have hcomp_d := hdiff_c₀'.hasFDerivAt.comp_hasDerivAt 0 hline_v
    simp only [zero_smul, add_zero] at hcomp_d
    exact hcomp_d
  have hval : fderiv ℝ (objG f F n) c₀ v = b i₀ * (n : ℝ) :=
    hfderiv_line.unique hline
  have hgrad_ge : b i₀ * (n : ℝ) ≤ ‖gradient (objG f F n) c₀‖ := by
    calc
      b i₀ * (n : ℝ) ≤ |b i₀ * (n : ℝ)| := le_abs_self _
      _ = ‖fderiv ℝ (objG f F n) c₀ v‖ := by rw [← hval, Real.norm_eq_abs]
      _ ≤ ‖fderiv ℝ (objG f F n) c₀‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖gradient (objG f F n) c₀‖ := by rw [hv_norm, mul_one, norm_gradient_eq_norm_fderiv]
  exact (le_div_iff₀ hn_pos).mpr (hgrad_ge.trans (norm_gradient_le_maxGradNorm hbdd hc₀))

/-- On zero-anchored uniform distributions `U[0, 2]` and `U[0, 1]` with `M = 2, K = 1`,
`maxGradNorm / n` is bounded below by `b 1 = 1` for every `n ≥ 1` and therefore does NOT converge
to `0` as `n → ∞`, refuting convergence over the full closed domain `domainD M K`. -/
theorem not_tendsto_maxGradNorm_div_zeroUniform :
    let b : Fin 2 → ℝ := ![2, 1]
    let f : Fin 2 → ℝ → ℝ := fun i ↦ uniformPDFReal 0 (b i)
    let F : Fin 2 → ℝ → ℝ := fun i ↦ densityCDF (f i)
    ¬ Filter.Tendsto (fun n : ℕ ↦ maxGradNorm (objG f F n) (1 : ℝ) / (n : ℝ))
        Filter.atTop (nhds 0) := by
  intro b f F ht
  have hge : ∀ᶠ n : ℕ in Filter.atTop,
      (1 : ℝ) ≤ maxGradNorm (objG f F n) (1 : ℝ) / (n : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have h := div_le_maxGradNorm_div_zeroUniform (M := 2) (K := 1) (n := n)
      (by decide) hn (b := b) (fun i ↦ by fin_cases i <;> norm_num [b])
    simpa [b, f, F] using h
  have hlim_le : (1 : ℝ) ≤ 0 := ge_of_tendsto ht hge
  linarith

/-- Self-contained non-vacuity and non-convergence witness on `U[0, 2]` and `U[0, 1]` (`M = 2,
K = 1`): `objG f F n` satisfies global differentiability and bounded gradient norm on `domainD 2 1`
for every `n ≥ 1`, yet `maxGradNorm (objG f F n) 1 / n` fails to converge to `0`. -/
theorem zeroUniform_smooth_and_not_tendsto :
    let b : Fin 2 → ℝ := ![2, 1]
    let f : Fin 2 → ℝ → ℝ := fun i ↦ uniformPDFReal 0 (b i)
    let F : Fin 2 → ℝ → ℝ := fun i ↦ densityCDF (f i)
    (0 < b 0 ∧ 0 < b 1 ∧ b 0 ≠ b 1) ∧
    (∀ n : ℕ, 1 ≤ n →
      (∀ c ∈ domainD 2 (1 : ℝ), DifferentiableAt ℝ (objG f F n) c) ∧
      BddAbove ((fun c ↦ ‖gradient (objG f F n) c‖) '' domainD 2 (1 : ℝ))) ∧
    ¬ Filter.Tendsto (fun n : ℕ ↦ maxGradNorm (objG f F n) (1 : ℝ) / (n : ℝ))
        Filter.atTop (nhds 0) := by
  intro b f F
  refine ⟨⟨by norm_num [b], by norm_num [b], by norm_num [b]⟩,
    fun n hn ↦ (exists_zeroUniform_approxCost_bound hn).2.1,
    not_tendsto_maxGradNorm_div_zeroUniform⟩

/-- For `M = 2, K = 1, n ≥ 1` and `U[1, 2]` densities (`a_i = 1 > 0`), `objG f F n` fails to be
continuous (and hence fails to be differentiable) on `domainD 2 1` at the boundary point
`c₀ = WithLp.toLp 2 ![1, 0] ∈ domainD 2 1`, directly refuting the global continuity and
differentiability assumptions on `domainD M K` (`multi_prophet.tex:317, 353`). -/
theorem not_continuousWithinAt_objG_domainD {n : ℕ} (hn : 1 ≤ n) :
    let f : Fin 2 → ℝ → ℝ := fun _ ↦ uniformPDFReal 1 2
    let F : Fin 2 → ℝ → ℝ := fun _ ↦ densityCDF (uniformPDFReal 1 2)
    let c₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    c₀ ∈ domainD 2 (1 : ℝ) ∧
      ¬ ContinuousWithinAt (objG f F n) (domainD 2 (1 : ℝ)) c₀ ∧
      ¬ DifferentiableAt ℝ (objG f F n) c₀ := by
  intro f F c₀
  have hc₀ : c₀ ∈ domainD 2 (1 : ℝ) := by
    rw [mem_domainD_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> simp [c₀]
    · simp [c₀, Fin.sum_univ_two]
  have hnot_cw : ¬ ContinuousWithinAt (objG f F n) (domainD 2 (1 : ℝ)) c₀ := by
    intro hcw
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![1 - t, t]
    have hγ_cont : Continuous γ :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
        (continuous_pi fun i ↦ by
          fin_cases i
          · exact continuous_const.sub continuous_id
          · exact continuous_id)
    have hγ0 : γ 0 = c₀ := by
      ext i
      fin_cases i <;> simp [γ, c₀]
    have hγ_mem : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∈ domainD 2 (1 : ℝ) := by
      intro t ht
      rw [mem_domainD_iff]
      refine ⟨fun i ↦ ?_, ?_⟩
      · fin_cases i
        · simp only [γ]
          exact ⟨sub_nonneg.mpr ht.2.le, sub_le_self 1 ht.1.le⟩
        · simp only [γ]
          exact ⟨ht.1.le, ht.2.le⟩
      · simp [γ, Fin.sum_univ_two]
    have hγ_tend : Filter.Tendsto γ (nhdsWithin 0 (Ioo 0 1)) (nhdsWithin c₀ (domainD 2 (1 : ℝ))) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within γ
        (hγ0 ▸ hγ_cont.continuousAt.continuousWithinAt)
        (Filter.eventually_of_mem self_mem_nhdsWithin hγ_mem)
    have hc₀_val : objG f F n c₀ = 2 - 1 / ((n : ℝ) + 1) := by
      rw [objG_eq_sum_singleG, Fin.sum_univ_two]
      have h0 : c₀ 0 = 1 := by simp [c₀]
      have h1 : c₀ 1 = 0 := by simp [c₀]
      have hs := singleG_uniformPDFReal_eq (a := (1 : ℝ)) (b := (2 : ℝ)) (c := (1 : ℝ))
        (by norm_num) (by norm_num) (by simpa using hn_pos)
      dsimp only [f, F]
      rw [h0, h1, singleG_zero_right, add_zero, hs]
      norm_num
    have hev_eq : (fun t : ℝ ↦
        (2 - 1 / ((1 - t) * (n : ℝ) + 1)) + (2 - 1 / (t * (n : ℝ) + 1))) =ᶠ[nhdsWithin 0 (Ioo 0 1)]
        (fun t : ℝ ↦ objG f F n (γ t)) := by
      refine Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun t ht ↦ ?_
      rw [objG_eq_sum_singleG, Fin.sum_univ_two]
      have hγt0 : γ t 0 = 1 - t := by simp [γ]
      have hγt1 : γ t 1 = t := by simp [γ]
      have hs0 := singleG_uniformPDFReal_eq (a := (1 : ℝ)) (b := (2 : ℝ))
        (by norm_num) (by norm_num) (mul_pos (sub_pos.mpr ht.2) hn_pos)
      have hs1 := singleG_uniformPDFReal_eq (a := (1 : ℝ)) (b := (2 : ℝ))
        (by norm_num) (by norm_num) (mul_pos ht.1 hn_pos)
      dsimp only [f, F]
      rw [hγt0, hγt1, hs0, hs1]
      norm_num
    have hlim_rhs : Filter.Tendsto
        (fun t : ℝ ↦ (2 - 1 / ((1 - t) * (n : ℝ) + 1)) + (2 - 1 / (t * (n : ℝ) + 1)))
        (nhdsWithin 0 (Ioo 0 1)) (nhds ((2 - 1 / ((n : ℝ) + 1)) + 1)) := by
      have hcont_rhs : ContinuousAt
          (fun t : ℝ ↦ (2 - 1 / ((1 - t) * (n : ℝ) + 1)) + (2 - 1 / (t * (n : ℝ) + 1))) 0 := by
        refine ContinuousAt.add ?_ ?_
        · refine ContinuousAt.sub continuousAt_const (ContinuousAt.div continuousAt_const ?_ ?_)
          · exact ((continuousAt_const.sub continuousAt_id).mul continuousAt_const).add
              continuousAt_const
          · linarith
        · refine ContinuousAt.sub continuousAt_const (ContinuousAt.div continuousAt_const ?_ ?_)
          · exact (continuousAt_id.mul continuousAt_const).add continuousAt_const
          · norm_num
      have heq_val :
          (2 - 1 / ((1 - (0 : ℝ)) * (n : ℝ) + 1)) + (2 - 1 / ((0 : ℝ) * (n : ℝ) + 1)) =
            (2 - 1 / ((n : ℝ) + 1)) + 1 := by ring
      exact heq_val ▸ hcont_rhs.continuousWithinAt
    have : (nhdsWithin (0 : ℝ) (Ioo 0 1)).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
      simp
    have heq_lim : objG f F n c₀ = (2 - 1 / ((n : ℝ) + 1)) + 1 :=
      tendsto_nhds_unique (hcw.tendsto.comp hγ_tend) (hlim_rhs.congr' hev_eq)
    rw [hc₀_val] at heq_lim
    linarith
  exact ⟨hc₀, hnot_cw, fun hd ↦ hnot_cw hd.continuousAt.continuousWithinAt⟩

end Papers.arxiv_2402_02059
