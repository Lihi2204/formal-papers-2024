module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artavazd Maranjyan, Omar Shaikh Omar, Peter
   Richtárik, "MindFlayer SGD: Efficient Parallel SGD in the Presence of Heterogeneous and Random
   Worker Compute Times", arXiv:2410.04285, https://arxiv.org/abs/2410.04285. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04285.Basic
public import Mathlib.Probability.Moments.Variance

import Mathlib.MeasureTheory.Integral.Prod

/-!
# MindFlayer SGD: Convergence and Optimal Time Complexity

Formalization of Section 5 (`MindFlayer SGD`) and Appendix G (`Proofs for Homogeneous Regime`) of
`arXiv:2410.04285v2` (*MindFlayer SGD: Efficient Parallel SGD in the Presence of Heterogeneous and
Random Worker Compute Times*). See `Papers.arxiv_2410_04285.AdaptiveMindFlayer` for Section 6
(`Practical MindFlayer SGD`) and the Appendix A quadratic non-vacuity witness.

## Main declarations

* `Papers.arxiv_2410_04285.MindFlayerSample`,
  `Papers.arxiv_2410_04285.mindFlayerStepMeasure`,
  `Papers.arxiv_2410_04285.mindFlayerProb`,
  `Papers.arxiv_2410_04285.mindFlayerEffBatch`,
  `Papers.arxiv_2410_04285.mindFlayerGrad`,
  `Papers.arxiv_2410_04285.mindFlayerIterates`: product sample space over `(i, j)` trials,
  completion probabilities `p_i = P(η_i ≤ t_i)`, effective batch size `B = ∑ i, p_i * B_i`,
  time-truncated gradient estimator, and MindFlayer SGD trajectory.
* `Papers.arxiv_2410_04285.lemma_mindflayer_unbiased`,
  `Papers.arxiv_2410_04285.mindFlayerGrad_integral_norm_sq_le_sharp`,
  `Papers.arxiv_2410_04285.lemma_mindflayer_variance`,
  `Papers.arxiv_2410_04285.theorem_mindflayer_convergence`,
  `Papers.arxiv_2410_04285.theorem_mindflayer_convergence_sharp`: unbiasedness, sharp `(1 + B⁻¹)`
  and `B ≥ 1` second-moment bounds, and nonconvex `O(1 / ε²)` convergence rates via
  `Optimization.sgd_bc_avg_convergence_infinitePi` under standard Lean axioms.
* `Papers.arxiv_2410_04285.mindFlayerRoundTime`,
  `Papers.arxiv_2410_04285.mindFlayerTotalTime`,
  `Papers.arxiv_2410_04285.lemma_mindflayer_time_complexity`,
  `Papers.arxiv_2410_04285.mindFlayerTimeObj`,
  `Papers.arxiv_2410_04285.mindFlayerOptSize`,
  `Papers.arxiv_2410_04285.mindFlayerOptBatch`,
  `Papers.arxiv_2410_04285.theorem_mindflayer_time_complexity`: worst-case round duration,
  optimal active prefix size `m*`, integer trial counts `B_i = ⌈b_i⌉`, and total time bound.

## Source correspondence

From `paper.tex`:

* `\label{alg_mind_flayer}`, `\label{alg_mind_flayer_sgd}`: `MindFlayerSample`,
  `mindFlayerStepMeasure`, `mindFlayerProb`, `mindFlayerEffBatch`, `mindFlayerGrad`,
  `mindFlayerIterates`.
* `\label{lemma_mindflayer_unbiased}`: `lemma_mindflayer_unbiased`.
* `\label{lemma_mindflayer_variance}`: `mindFlayerGrad_integral_norm_sq_le_sharp`,
  `lemma_mindflayer_variance`.
* `\label{theorem_mindflayer_convergence}`: `theorem_mindflayer_convergence`.
* `\label{lemma_mindflayer_time_complexity}`: `lemma_mindflayer_time_complexity`.
* `\label{theorem_mindflayer_time_complexity}`: `mindFlayerTimeObj`, `mindFlayerOptSize`,
  `mindFlayerOptBatch`, `theorem_mindflayer_time_complexity`.

## Formalization Notes

* `alg_mind_flayer` uses strict inequality `I(η_i^j < t_i)` in line 4 whereas `p_i` in line 1 and
  all proofs (`alg_mind_flayer_sgd`, `lemma_mindflayer_unbiased`) use `I(η_i^j ≤ t_i)`; both agree
  a.e. when `μTime i {t i} = 0` (`mindFlayerGradStrict_ae_eq`), and `≤` is used throughout.
* `lemma_mindflayer_variance`, `theorem_mindflayer_convergence`, and
  `lemma_mindflayer_time_complexity` require `1 ≤ B` (for `1 + 1 / B ≤ 2`) and `1 ≤ K`; the sharp
  bound `(1 + 1 / B)` holds for all `0 < B`.
* `theorem_mindflayer_time_complexity` requires `∃ i, 0 < p_i` and restricts minimization of `t(m)`
  to prefix sizes `1 ≤ m ≤ n` with `0 < ∑ j < m, p_j`; total trajectory duration uses integer
  iteration count `K ≥ 1` (`Nat.ceil`) matching the continuous rate formula up to rounding.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_04285

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace

/-! ### MindFlayer SGD setup and sample space -/

section MindFlayerSetup

/-- One-step product sample space for MindFlayer SGD: each `(i, j)` trial pairs a stochastic
gradient sample `ξ_i^j : Ωg` with a compute delay `η_i^j : ℝ`. -/
abbrev MindFlayerSample {n : ℕ} (B : Fin n → ℕ) (Ωg : Type*) : Type _ :=
  (Σ i : Fin n, Fin (B i)) → Ωg × ℝ

/-- Joint product measure over all worker trials in a single iteration of MindFlayer SGD, where
each trial `(i, j)` draws `(ξ_i^j, η_i^j)` independently from `ν × μTime i`. -/
noncomputable def mindFlayerStepMeasure {n : ℕ} {Ωg : Type*} [MeasurableSpace Ωg]
    (ν : Measure Ωg) (μTime : Fin n → Measure ℝ) (B : Fin n → ℕ) :
    Measure (MindFlayerSample B Ωg) :=
  Measure.pi fun p ↦ ν.prod (μTime p.1)

/-- Definitional expansion of `mindFlayerStepMeasure`. -/
theorem mindFlayerStepMeasure_def {n : ℕ} {Ωg : Type*} [MeasurableSpace Ωg]
    (ν : Measure Ωg) (μTime : Fin n → Measure ℝ) (B : Fin n → ℕ) :
    mindFlayerStepMeasure ν μTime B = Measure.pi fun p ↦ ν.prod (μTime p.1) := by rfl

instance instIsProbabilityMeasureMindFlayerStep {n : ℕ} {Ωg : Type*} [MeasurableSpace Ωg]
    (ν : Measure Ωg) [IsProbabilityMeasure ν] (μTime : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μTime i)] (B : Fin n → ℕ) :
    IsProbabilityMeasure (mindFlayerStepMeasure ν μTime B) := by
  rw [mindFlayerStepMeasure_def]; infer_instance

private lemma mfStep_eval_mp {n : ℕ} {Ωg : Type*} [MeasurableSpace Ωg]
    {ν : Measure Ωg} [IsProbabilityMeasure ν] {μTime : Fin n → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μTime i)] {B : Fin n → ℕ} (p : Σ i : Fin n, Fin (B i)) :
    MeasurePreserving (Function.eval p) (mindFlayerStepMeasure ν μTime B) (ν.prod (μTime p.1)) := by
  rw [mindFlayerStepMeasure_def]; exact measurePreserving_eval _ p

/-- Completion probability `p_i = P(η_i ≤ t_i)` of worker `i` within time allowance `t_i`. -/
noncomputable def mindFlayerProb {n : ℕ} (μTime : Fin n → Measure ℝ)
    (t : Fin n → ℝ) (i : Fin n) : ℝ :=
  (μTime i).real (Set.Iic (t i))

/-- Evaluation formula for `mindFlayerProb`. -/
@[simp]
theorem mindFlayerProb_apply {n : ℕ} (μTime : Fin n → Measure ℝ) (t : Fin n → ℝ) (i : Fin n) :
    mindFlayerProb μTime t i = (μTime i).real (Set.Iic (t i)) := by rfl

/-- Nonnegativity of `mindFlayerProb`. -/
theorem mindFlayerProb_nonneg {n : ℕ} (μTime : Fin n → Measure ℝ) (t : Fin n → ℝ) (i : Fin n) :
    0 ≤ mindFlayerProb μTime t i := measureReal_nonneg

/-- Upper bound `mindFlayerProb μTime t i ≤ 1` for probability measures. -/
theorem mindFlayerProb_le_one {n : ℕ} (μTime : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μTime i)] (t : Fin n → ℝ) (i : Fin n) :
    mindFlayerProb μTime t i ≤ 1 := measureReal_le_one

/-- Expected total number of collected gradients `B_eff = ∑ i, p_i * B_i`. -/
def mindFlayerEffBatch {n : ℕ} (B : Fin n → ℕ) (p : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, p i * (B i : ℝ)

/-- Evaluation formula for `mindFlayerEffBatch`. -/
@[simp]
theorem mindFlayerEffBatch_apply {n : ℕ} (B : Fin n → ℕ) (p : Fin n → ℝ) :
    mindFlayerEffBatch B p = ∑ i : Fin n, p i * (B i : ℝ) := by rfl

/-- Nonnegativity of `mindFlayerEffBatch` when `0 ≤ p i` for all `i`. -/
theorem mindFlayerEffBatch_nonneg {n : ℕ} {B : Fin n → ℕ} {p : Fin n → ℝ}
    (hp : ∀ i : Fin n, 0 ≤ p i) : 0 ≤ mindFlayerEffBatch B p :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp i) (Nat.cast_nonneg _)

/-- MindFlayer SGD stochastic gradient estimator
`g(x, ω) = B_eff⁻¹ ∑_{i, j} I(η_i^j ≤ t_i) g(x, ξ_i^j)`. -/
noncomputable def mindFlayerGrad {E Ωg : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {n : ℕ} (g : E → Ωg → E) (t : Fin n → ℝ) (B : Fin n → ℕ) (pEff : ℝ)
    (x : E) (ω : MindFlayerSample B Ωg) : E :=
  pEff⁻¹ • ∑ p : Σ i : Fin n, Fin (B i), if (ω p).2 ≤ t p.1 then g x (ω p).1 else 0

/-- Evaluation formula for `mindFlayerGrad`. -/
@[simp]
theorem mindFlayerGrad_apply {E Ωg : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {n : ℕ} (g : E → Ωg → E) (t : Fin n → ℝ) (B : Fin n → ℕ) (pEff : ℝ)
    (x : E) (ω : MindFlayerSample B Ωg) :
    mindFlayerGrad g t B pEff x ω =
      pEff⁻¹ • ∑ p : Σ i : Fin n, Fin (B i), if (ω p).2 ≤ t p.1 then g x (ω p).1 else 0 := by rfl

/-- Strict-inequality variant `I(η_i^j < t_i)` of `mindFlayerGrad`. -/
noncomputable def mindFlayerGradStrict {E Ωg : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {n : ℕ} (g : E → Ωg → E) (t : Fin n → ℝ) (B : Fin n → ℕ) (pEff : ℝ)
    (x : E) (ω : MindFlayerSample B Ωg) : E :=
  pEff⁻¹ • ∑ p : Σ i : Fin n, Fin (B i), if (ω p).2 < t p.1 then g x (ω p).1 else 0

/-- Evaluation formula for `mindFlayerGradStrict`. -/
@[simp]
theorem mindFlayerGradStrict_apply {E Ωg : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {n : ℕ} (g : E → Ωg → E) (t : Fin n → ℝ) (B : Fin n → ℕ) (pEff : ℝ)
    (x : E) (ω : MindFlayerSample B Ωg) :
    mindFlayerGradStrict g t B pEff x ω =
      pEff⁻¹ • ∑ p : Σ i : Fin n, Fin (B i), if (ω p).2 < t p.1 then g x (ω p).1 else 0 := by rfl

/-- When `μTime i` has no atom at `t i` for each `i`, the strict-inequality and non-strict
gradient estimators agree almost everywhere under `mindFlayerStepMeasure`. -/
theorem mindFlayerGradStrict_ae_eq {E Ωg : Type*} [NormedAddCommGroup E] [Module ℝ E]
    [MeasurableSpace Ωg] {n : ℕ} (ν : Measure Ωg) [IsProbabilityMeasure ν]
    (μTime : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μTime i)] (t : Fin n → ℝ)
    (hNoAtom : ∀ i : Fin n, μTime i {t i} = 0)
    (g : E → Ωg → E) (B : Fin n → ℕ) (pEff : ℝ) (x : E) :
    mindFlayerGradStrict g t B pEff x =ᵐ[mindFlayerStepMeasure ν μTime B]
      mindFlayerGrad g t B pEff x := by
  have hcoord : ∀ p : Σ i : Fin n, Fin (B i),
      ∀ᵐ ω ∂(mindFlayerStepMeasure ν μTime B), (ω p).2 ≠ t p.1 := fun p ↦ by
    have hnull : (ν.prod (μTime p.1)) {u : Ωg × ℝ | u.2 = t p.1} = 0 := by
      rw [show {u : Ωg × ℝ | u.2 = t p.1} = (Set.univ : Set Ωg) ×ˢ {t p.1} by ext u; simp,
        Measure.prod_prod, hNoAtom p.1, mul_zero]
    have hpre :
        mindFlayerStepMeasure ν μTime B {ω : MindFlayerSample B Ωg | (ω p).2 = t p.1} = 0 := by
      have hmeas : MeasurableSet {u : Ωg × ℝ | u.2 = t p.1} :=
        (measurableSet_singleton (t p.1)).preimage measurable_snd
      have hmap :=
        (mfStep_eval_mp (ν := ν) (μTime := μTime) p).measure_preimage hmeas.nullMeasurableSet
      simpa only [Set.preimage_ofPred_eq, Function.eval] using hmap.trans hnull
    exact ae_iff.2 (by simpa [ne_eq, not_not] using hpre)
  filter_upwards [ae_all_iff.2 hcoord] with ω hω
  simp only [mindFlayerGradStrict_apply, mindFlayerGrad_apply]
  congr 1
  exact Finset.sum_congr rfl fun p _ ↦ by simp [lt_iff_le_and_ne.trans (and_iff_left (hω p))]

/-- Trajectory iterates of MindFlayer SGD driven by sample stream `ξ`. -/
noncomputable def mindFlayerIterates {E Ω Ωg : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {n : ℕ} (x₀ : Ω → E) (g : E → Ωg → E) (t : Fin n → ℝ) (B : Fin n → ℕ)
    (pEff γ : ℝ) (ξ : ℕ → Ω → MindFlayerSample B Ωg) : ℕ → Ω → E :=
  Optimization.sgdIterates x₀ (mindFlayerGrad g t B pEff) γ ξ

/-- Definitional expansion of `mindFlayerIterates`. -/
theorem mindFlayerIterates_def {E Ω Ωg : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {n : ℕ} (x₀ : Ω → E) (g : E → Ωg → E) (t : Fin n → ℝ) (B : Fin n → ℕ)
    (pEff γ : ℝ) (ξ : ℕ → Ω → MindFlayerSample B Ωg) :
    mindFlayerIterates x₀ g t B pEff γ ξ =
      Optimization.sgdIterates x₀ (mindFlayerGrad g t B pEff) γ ξ := by rfl

/-- Initial iterate of `mindFlayerIterates`. -/
@[simp]
theorem mindFlayerIterates_zero {E Ω Ωg : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {n : ℕ} (x₀ : Ω → E) (g : E → Ωg → E) (t : Fin n → ℝ) (B : Fin n → ℕ)
    (pEff γ : ℝ) (ξ : ℕ → Ω → MindFlayerSample B Ωg) (ω : Ω) :
    mindFlayerIterates x₀ g t B pEff γ ξ 0 ω = x₀ ω :=
  Optimization.sgdIterates_zero x₀ (mindFlayerGrad g t B pEff) γ ξ ω

/-- Inductive step of `mindFlayerIterates`. -/
@[simp]
theorem mindFlayerIterates_succ {E Ω Ωg : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {n : ℕ} (x₀ : Ω → E) (g : E → Ωg → E) (t : Fin n → ℝ) (B : Fin n → ℕ)
    (pEff γ : ℝ) (ξ : ℕ → Ω → MindFlayerSample B Ωg) (k : ℕ) (ω : Ω) :
    mindFlayerIterates x₀ g t B pEff γ ξ (k + 1) ω =
      mindFlayerIterates x₀ g t B pEff γ ξ k ω -
        γ • mindFlayerGrad g t B pEff (mindFlayerIterates x₀ g t B pEff γ ξ k ω) (ξ k ω) :=
  Optimization.sgdIterates_succ x₀ (mindFlayerGrad g t B pEff) γ ξ k ω

/-- Joint strong measurability of `Function.uncurry (mindFlayerGrad g t B pEff)` whenever
`Function.uncurry g` is strongly measurable. -/
theorem mindFlayerGrad_stronglyMeasurable {E Ωg : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [MeasurableSpace Ωg]
    {n : ℕ} {g : E → Ωg → E} (hg : StronglyMeasurable (Function.uncurry g))
    (t : Fin n → ℝ) (B : Fin n → ℕ) (pEff : ℝ) :
    StronglyMeasurable (Function.uncurry (mindFlayerGrad g t B pEff)) := by
  have hfun : Function.uncurry (mindFlayerGrad g t B pEff) =
      pEff⁻¹ • ∑ p ∈ (Finset.univ : Finset (Σ i : Fin n, Fin (B i))),
        ({q : E × MindFlayerSample B Ωg | (q.2 p).2 ≤ t p.1}).indicator
          (fun q ↦ g q.1 (q.2 p).1) := by
    ext z
    simp only [Function.uncurry_def, Pi.smul_apply, Finset.sum_apply, mindFlayerGrad_apply,
      Set.indicator_apply, Set.mem_ofPred_eq]
  rw [hfun]
  refine StronglyMeasurable.const_smul (Finset.stronglyMeasurable_sum Finset.univ fun p _ ↦ ?_) _
  exact (hg.comp_measurable (measurable_fst.prodMk
    (measurable_fst.comp ((measurable_pi_apply p).comp measurable_snd)))).indicator
    (measurableSet_le (measurable_snd.comp ((measurable_pi_apply p).comp measurable_snd))
      measurable_const)

/-- Number of stochastic gradients received from client `i` in a MindFlayer round `ω`. -/
def mindFlayerWorkerCount {n : ℕ} {Ωg : Type*} (t : Fin n → ℝ) (B : Fin n → ℕ)
    (i : Fin n) (ω : MindFlayerSample B Ωg) : ℝ :=
  ∑ j : Fin (B i), if (ω ⟨i, j⟩).2 ≤ t i then 1 else 0

/-- Evaluation formula for `mindFlayerWorkerCount`. -/
@[simp]
theorem mindFlayerWorkerCount_apply {n : ℕ} {Ωg : Type*} (t : Fin n → ℝ) (B : Fin n → ℕ)
    (i : Fin n) (ω : MindFlayerSample B Ωg) :
    mindFlayerWorkerCount t B i ω = ∑ j : Fin (B i), if (ω ⟨i, j⟩).2 ≤ t i then 1 else 0 := by rfl

/-- Total number of stochastic gradients collected across all `n` clients in a round `ω`. -/
def mindFlayerTotalCount {n : ℕ} {Ωg : Type*} (t : Fin n → ℝ) (B : Fin n → ℕ)
    (ω : MindFlayerSample B Ωg) : ℝ :=
  ∑ i : Fin n, mindFlayerWorkerCount t B i ω

/-- Evaluation formula for `mindFlayerTotalCount`. -/
@[simp]
theorem mindFlayerTotalCount_apply {n : ℕ} {Ωg : Type*} (t : Fin n → ℝ) (B : Fin n → ℕ)
    (ω : MindFlayerSample B Ωg) :
    mindFlayerTotalCount t B ω = ∑ i : Fin n, mindFlayerWorkerCount t B i ω := by rfl

/-- Expected number of collected gradients from client `i` equals `p_i * B_i`. -/
theorem integral_mindFlayerWorkerCount {n : ℕ} {Ωg : Type*} [MeasurableSpace Ωg]
    (ν : Measure Ωg) [IsProbabilityMeasure ν]
    (μTime : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μTime i)]
    (t : Fin n → ℝ) (B : Fin n → ℕ) (i : Fin n) :
    ∫ ω, mindFlayerWorkerCount t B i ω ∂(mindFlayerStepMeasure ν μTime B) =
      mindFlayerProb μTime t i * (B i : ℝ) := by
  have hterm_eq : ∀ j : Fin (B i),
      (fun ω : MindFlayerSample B Ωg ↦ if (ω ⟨i, j⟩).2 ≤ t i then (1 : ℝ) else 0) =
        (((Set.univ : Set Ωg) ×ˢ Set.Iic (t i)).indicator (fun _ : Ωg × ℝ ↦ (1 : ℝ))) ∘
          Function.eval ⟨i, j⟩ := fun j ↦ by
    ext ω; simp [Set.indicator]
  have hterm_int : ∀ j : Fin (B i),
      Integrable (fun ω : MindFlayerSample B Ωg ↦ if (ω ⟨i, j⟩).2 ≤ t i then (1 : ℝ) else 0)
        (mindFlayerStepMeasure ν μTime B) := fun j ↦ by
    rw [hterm_eq j]
    exact (((memLp_const (1 : ℝ)).indicator
      (MeasurableSet.univ.prod measurableSet_Iic).nullMeasurableSet).comp_measurePreserving
      (mfStep_eval_mp ⟨i, j⟩)).integrable one_le_two
  have hterm_val : ∀ j : Fin (B i),
      ∫ ω : MindFlayerSample B Ωg, (if (ω ⟨i, j⟩).2 ≤ t i then (1 : ℝ) else 0)
        ∂(mindFlayerStepMeasure ν μTime B) = mindFlayerProb μTime t i := fun j ↦ by
    let p : Σ k : Fin n, Fin (B k) := ⟨i, j⟩
    let φ : Ωg × ℝ → ℝ :=
      ((Set.univ : Set Ωg) ×ˢ Set.Iic (t p.1)).indicator (fun _ ↦ (1 : ℝ))
    have hφ_int : Integrable φ (ν.prod (μTime p.1)) :=
      (integrable_const (1 : ℝ)).indicator (MeasurableSet.univ.prod measurableSet_Iic)
    have hmp : Measure.map (fun ω : MindFlayerSample B Ωg ↦ ω p)
        (mindFlayerStepMeasure ν μTime B) = ν.prod (μTime p.1) :=
      (mfStep_eval_mp (ν := ν) (μTime := μTime) (B := B) p).map_eq
    simp_rw [show ∀ ω : MindFlayerSample B Ωg,
        (if (ω ⟨i, j⟩).2 ≤ t i then (1 : ℝ) else 0) = φ (ω p) from
      fun ω ↦ by simp [φ, p, Set.indicator]]
    rw [← integral_map (measurable_pi_apply p).aemeasurable
      (hmp ▸ hφ_int.aestronglyMeasurable), hmp, integral_prod _ hφ_int]
    have hinner : ∀ ξ : Ωg,
        (∫ η : ℝ, φ (ξ, η) ∂(μTime p.1)) = mindFlayerProb μTime t p.1 := fun ξ ↦ by
      have heq : (fun η : ℝ ↦ φ (ξ, η)) = (Set.Iic (t p.1)).indicator (fun _ ↦ (1 : ℝ)) := by
        ext η; simp [φ, Set.indicator]
      rw [heq, integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_one,
        mindFlayerProb_apply]
    simp_rw [hinner]
    simp [p]
  simp_rw [mindFlayerWorkerCount_apply]
  rw [integral_finsetSum _ fun j _ ↦ hterm_int j]
  simp only [hterm_val, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_comm]

/-- Expected total number of collected gradients across all clients equals `mindFlayerEffBatch`. -/
theorem integral_mindFlayerTotalCount {n : ℕ} {Ωg : Type*} [MeasurableSpace Ωg]
    (ν : Measure Ωg) [IsProbabilityMeasure ν]
    (μTime : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μTime i)]
    (t : Fin n → ℝ) (B : Fin n → ℕ) :
    ∫ ω, mindFlayerTotalCount t B ω ∂(mindFlayerStepMeasure ν μTime B) =
      mindFlayerEffBatch B (mindFlayerProb μTime t) := by
  have hint_worker : ∀ i : Fin n,
      Integrable (mindFlayerWorkerCount t B i) (mindFlayerStepMeasure ν μTime B) := fun i ↦ by
    rw [show mindFlayerWorkerCount t B i =
        fun ω ↦ ∑ j : Fin (B i), if (ω ⟨i, j⟩).2 ≤ t i then (1 : ℝ) else 0 from
      funext (mindFlayerWorkerCount_apply t B i)]
    refine integrable_finsetSum _ fun j _ ↦ ?_
    have heq : (fun ω : MindFlayerSample B Ωg ↦ if (ω ⟨i, j⟩).2 ≤ t i then (1 : ℝ) else 0) =
        (((Set.univ : Set Ωg) ×ˢ Set.Iic (t i)).indicator (fun _ : Ωg × ℝ ↦ (1 : ℝ))) ∘
          Function.eval ⟨i, j⟩ := by ext ω; simp [Set.indicator]
    rw [heq]
    exact (((memLp_const (1 : ℝ)).indicator
      (MeasurableSet.univ.prod measurableSet_Iic).nullMeasurableSet).comp_measurePreserving
      (mfStep_eval_mp ⟨i, j⟩)).integrable one_le_two
  simp_rw [mindFlayerTotalCount_apply]
  rw [integral_finsetSum _ fun i _ ↦ hint_worker i]
  simp only [integral_mindFlayerWorkerCount, mindFlayerEffBatch_apply]

/-- Deterministic-delay specialization (`η_i = 0`, i.e., `μTime i = Measure.dirac 0`): for any
`0 ≤ t i`, `mindFlayerProb μTime t i = 1` and `mindFlayerEffBatch = ∑ i, B_i`. -/
theorem mindFlayerProb_dirac_zero {n : ℕ} {t : Fin n → ℝ} (ht : ∀ i, 0 ≤ t i)
    (B : Fin n → ℕ) :
    (∀ i : Fin n, mindFlayerProb (fun _ : Fin n ↦ Measure.dirac 0) t i = 1) ∧
      mindFlayerEffBatch B (mindFlayerProb (fun _ : Fin n ↦ Measure.dirac 0) t) =
        ∑ i : Fin n, (B i : ℝ) := by
  have hp : ∀ i : Fin n, mindFlayerProb (fun _ : Fin n ↦ Measure.dirac 0) t i = 1 := fun i ↦ by
    rw [mindFlayerProb_apply, Measure.real, Measure.dirac_apply' _ measurableSet_Iic]
    simp [Set.indicator, Set.mem_Iic, ht i]
  refine ⟨hp, ?_⟩
  rw [mindFlayerEffBatch_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hp i, one_mul]

/-- Under deterministic zero delays `μTime i = Measure.dirac 0` and `0 ≤ t i`, `mindFlayerGrad`
retains every worker trial almost surely, reducing to deterministic fixed-batch aggregation. -/
theorem mindFlayerGrad_dirac_zero_ae_eq {E Ωg : Type*} [NormedAddCommGroup E] [Module ℝ E]
    [MeasurableSpace Ωg] {n : ℕ} (ν : Measure Ωg) [IsProbabilityMeasure ν]
    {t : Fin n → ℝ} (ht : ∀ i : Fin n, 0 ≤ t i)
    (g : E → Ωg → E) (B : Fin n → ℕ) (pEff : ℝ) (x : E) :
    mindFlayerGrad g t B pEff x =ᵐ[mindFlayerStepMeasure ν (fun _ ↦ Measure.dirac 0) B]
      fun ω ↦ pEff⁻¹ • ∑ p : Σ i : Fin n, Fin (B i), g x (ω p).1 := by
  let μTime : Fin n → Measure ℝ := fun _ ↦ Measure.dirac 0
  have hcoord : ∀ p : Σ i : Fin n, Fin (B i),
      ∀ᵐ ω ∂(mindFlayerStepMeasure ν μTime B), (ω p).2 = 0 := fun p ↦ by
    have hnull : (ν.prod (μTime p.1)) {u : Ωg × ℝ | u.2 ≠ 0} = 0 := by
      rw [show {u : Ωg × ℝ | u.2 ≠ 0} = (Set.univ : Set Ωg) ×ˢ ({0} : Set ℝ)ᶜ by ext u; simp,
        Measure.prod_prod]
      simp [μTime]
    have hpre :
        mindFlayerStepMeasure ν μTime B {ω : MindFlayerSample B Ωg | (ω p).2 ≠ 0} = 0 := by
      have hmeas : MeasurableSet {u : Ωg × ℝ | u.2 ≠ 0} :=
        (measurableSet_singleton (0 : ℝ)).compl.preimage measurable_snd
      have hmap :=
        (mfStep_eval_mp (ν := ν) (μTime := μTime) p).measure_preimage hmeas.nullMeasurableSet
      simpa only [Set.preimage_ofPred_eq, Function.eval] using hmap.trans hnull
    exact ae_iff.2 (by simpa using hpre)
  filter_upwards [ae_all_iff.2 hcoord] with ω hω
  rw [mindFlayerGrad_apply]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [hω p, ht p.1, ↓reduceIte]

end MindFlayerSetup

/-! ### Unbiasedness and second-moment variance bounds -/

section MindFlayerMoments

variable {E Ωg : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace Ωg]

private def mfTrial {n : ℕ} (g : E → Ωg → E) (t : Fin n → ℝ) (B : Fin n → ℕ)
    (x : E) (p : Σ i : Fin n, Fin (B i)) (ω : MindFlayerSample B Ωg) : E :=
  if (ω p).2 ≤ t p.1 then g x (ω p).1 else 0

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private lemma mfTrial_ind_memLp {n : ℕ} {ν : Measure Ωg} {μTime : Fin n → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μTime i)] {g : E → Ωg → E} (hg : ∀ x, MemLp (g x) 2 ν)
    (t : Fin n → ℝ) (B : Fin n → ℕ) (x : E) (p : Σ i : Fin n, Fin (B i)) :
    MemLp (((Set.univ : Set Ωg) ×ˢ Set.Iic (t p.1)).indicator (fun u : Ωg × ℝ ↦ g x u.1)) 2
      (ν.prod (μTime p.1)) :=
  ((hg x).comp_fst (μTime p.1)).indicator
    (MeasurableSet.univ.prod measurableSet_Iic).nullMeasurableSet

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private lemma mfTrial_memLp {n : ℕ} {ν : Measure Ωg} [IsProbabilityMeasure ν]
    {μTime : Fin n → Measure ℝ} [∀ i, IsProbabilityMeasure (μTime i)]
    {g : E → Ωg → E} (hg : ∀ x, MemLp (g x) 2 ν) (t : Fin n → ℝ) (B : Fin n → ℕ)
    (x : E) (p : Σ i : Fin n, Fin (B i)) :
    MemLp (mfTrial g t B x p) 2 (mindFlayerStepMeasure ν μTime B) := by
  have hcomp : mfTrial g t B x p =
      (((Set.univ : Set Ωg) ×ˢ Set.Iic (t p.1)).indicator (fun u : Ωg × ℝ ↦ g x u.1)) ∘
        Function.eval p := by ext ω; simp [mfTrial, Set.indicator]
  rw [hcomp]
  exact (mfTrial_ind_memLp hg t B x p).comp_measurePreserving (mfStep_eval_mp p)

private lemma integral_mfTrial {n : ℕ} {ν : Measure Ωg} [IsProbabilityMeasure ν]
    {μTime : Fin n → Measure ℝ} [∀ i, IsProbabilityMeasure (μTime i)]
    {gradf : E → E} {g : E → Ωg → E} {σSq : ℝ}
    (hUnbiased : IsUnbiasedVarianceBounded gradf g ν σSq)
    (t : Fin n → ℝ) (B : Fin n → ℕ) (x : E) (p : Σ i : Fin n, Fin (B i)) :
    ∫ ω, mfTrial g t B x p ω ∂(mindFlayerStepMeasure ν μTime B) =
      mindFlayerProb μTime t p.1 • gradf x := by
  let φ : Ωg × ℝ → E := ((Set.univ : Set Ωg) ×ˢ Set.Iic (t p.1)).indicator (fun u ↦ g x u.1)
  have hφ_int : Integrable φ (ν.prod (μTime p.1)) :=
    (mfTrial_ind_memLp hUnbiased.memLp t B x p).integrable one_le_two
  have hmp := (mfStep_eval_mp (ν := ν) (μTime := μTime) (B := B) p).map_eq
  simp_rw [show ∀ ω, mfTrial g t B x p ω = φ (Function.eval p ω) from
    fun ω ↦ by simp [mfTrial, φ, Set.indicator]]
  rw [← integral_map (measurable_pi_apply p).aemeasurable (hmp ▸ hφ_int.aestronglyMeasurable),
    hmp, integral_prod _ hφ_int]
  have hinner : ∀ ξ : Ωg,
      (∫ η : ℝ, φ (ξ, η) ∂(μTime p.1)) = mindFlayerProb μTime t p.1 • g x ξ := fun ξ ↦ by
    have heq : (fun η : ℝ ↦ φ (ξ, η)) = (Set.Iic (t p.1)).indicator (fun _ ↦ g x ξ) := by
      ext η; simp [φ, Set.indicator]
    rw [heq, integral_indicator measurableSet_Iic, setIntegral_const, mindFlayerProb_apply]
  simp_rw [hinner]; rw [integral_smul, hUnbiased.integral_eq x]

omit [CompleteSpace E] in
private lemma integral_norm_sq_mfTrial {n : ℕ} {ν : Measure Ωg} [IsProbabilityMeasure ν]
    {μTime : Fin n → Measure ℝ} [∀ i, IsProbabilityMeasure (μTime i)]
    {gradf : E → E} {g : E → Ωg → E} {σSq : ℝ}
    (hUnbiased : IsUnbiasedVarianceBounded gradf g ν σSq)
    (t : Fin n → ℝ) (B : Fin n → ℕ) (x : E) (p : Σ i : Fin n, Fin (B i)) :
    ∫ ω, ‖mfTrial g t B x p ω‖ ^ 2 ∂(mindFlayerStepMeasure ν μTime B) =
      mindFlayerProb μTime t p.1 * ∫ ξ, ‖g x ξ‖ ^ 2 ∂ν := by
  let ψ : Ωg × ℝ → ℝ :=
    ((Set.univ : Set Ωg) ×ˢ Set.Iic (t p.1)).indicator (fun u ↦ ‖g x u.1‖ ^ 2)
  have hψ_eq : (fun u : Ωg × ℝ ↦
      ‖((Set.univ : Set Ωg) ×ˢ Set.Iic (t p.1)).indicator (fun v ↦ g x v.1) u‖ ^ 2) = ψ := by
    ext u; by_cases hu : u ∈ (Set.univ : Set Ωg) ×ˢ Set.Iic (t p.1) <;> simp [ψ, hu]
  have hψ_int : Integrable ψ (ν.prod (μTime p.1)) := by
    rw [← hψ_eq]
    exact (mfTrial_ind_memLp hUnbiased.memLp t B x p).integrable_norm_pow (by norm_num)
  have hmp := (mfStep_eval_mp (ν := ν) (μTime := μTime) (B := B) p).map_eq
  simp_rw [show ∀ ω, ‖mfTrial g t B x p ω‖ ^ 2 = ψ (Function.eval p ω) from
    fun ω ↦ by by_cases hle : (ω p).2 ≤ t p.1 <;> simp [mfTrial, ψ, hle]]
  rw [← integral_map (measurable_pi_apply p).aemeasurable (hmp ▸ hψ_int.aestronglyMeasurable),
    hmp, integral_prod _ hψ_int]
  have hinner : ∀ ξ : Ωg,
      (∫ η : ℝ, ψ (ξ, η) ∂(μTime p.1)) = mindFlayerProb μTime t p.1 * ‖g x ξ‖ ^ 2 := fun ξ ↦ by
    have heq : (fun η : ℝ ↦ ψ (ξ, η)) = (Set.Iic (t p.1)).indicator (fun _ ↦ ‖g x ξ‖ ^ 2) := by
      ext η; simp [ψ, Set.indicator]
    rw [heq, integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul,
      mindFlayerProb_apply]
  simp_rw [hinner]; exact integral_const_mul _ _

omit [CompleteSpace E] in
/-- Square-integrability (`MemLp 2`) of `mindFlayerGrad g t B pEff x` under
`mindFlayerStepMeasure ν μTime B`. -/
theorem mindFlayerGrad_memLp {n : ℕ} {ν : Measure Ωg} [IsProbabilityMeasure ν]
    {μTime : Fin n → Measure ℝ} [∀ i, IsProbabilityMeasure (μTime i)]
    {gradf : E → E} {g : E → Ωg → E} {σSq : ℝ}
    (hUnbiased : IsUnbiasedVarianceBounded gradf g ν σSq)
    (t : Fin n → ℝ) (B : Fin n → ℕ) (pEff : ℝ) (x : E) :
    MemLp (mindFlayerGrad g t B pEff x) 2 (mindFlayerStepMeasure ν μTime B) := by
  have hsum : MemLp (∑ p ∈ (Finset.univ : Finset (Σ i : Fin n, Fin (B i))),
      mfTrial g t B x p) 2 (mindFlayerStepMeasure ν μTime B) :=
    memLp_finsetSum' Finset.univ fun p _ ↦ mfTrial_memLp hUnbiased.memLp t B x p
  have hfun : mindFlayerGrad g t B pEff x =
      pEff⁻¹ • ∑ p ∈ (Finset.univ : Finset (Σ i : Fin n, Fin (B i))), mfTrial g t B x p := by
    ext ω; simp [mindFlayerGrad_apply, mfTrial, Finset.sum_apply]
  rw [hfun]
  exact hsum.const_smul pEff⁻¹

/-- Unbiasedness of `MindFlayer SGD`: whenever the effective batch size `pEff = ∑ i, p_i * B_i` is
positive, `E[mindFlayerGrad g t B pEff x] = gradf x`. -/
theorem lemma_mindflayer_unbiased {n : ℕ} {ν : Measure Ωg} [IsProbabilityMeasure ν]
    {μTime : Fin n → Measure ℝ} [∀ i, IsProbabilityMeasure (μTime i)]
    {gradf : E → E} {g : E → Ωg → E} {σSq : ℝ}
    (hUnbiased : IsUnbiasedVarianceBounded gradf g ν σSq)
    (t : Fin n → ℝ) (B : Fin n → ℕ)
    (hpEff : 0 < mindFlayerEffBatch B (mindFlayerProb μTime t)) (x : E) :
    ∫ ω, mindFlayerGrad g t B (mindFlayerEffBatch B (mindFlayerProb μTime t)) x ω
        ∂(mindFlayerStepMeasure ν μTime B) = gradf x := by
  let pEff := mindFlayerEffBatch B (mindFlayerProb μTime t)
  have hsum : ∫ ω, (∑ p : Σ i : Fin n, Fin (B i), mfTrial g t B x p ω)
      ∂(mindFlayerStepMeasure ν μTime B) = pEff • gradf x := by
    rw [integral_finsetSum _ fun p _ ↦
      (mfTrial_memLp hUnbiased.memLp t B x p).integrable one_le_two]
    simp_rw [integral_mfTrial hUnbiased t B x]
    rw [Fintype.sum_sigma]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul, ← Finset.sum_smul]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hfun : mindFlayerGrad g t B pEff x =
      fun ω ↦ pEff⁻¹ • ∑ p : Σ i : Fin n, Fin (B i), mfTrial g t B x p ω := rfl
  rw [hfun, integral_smul, hsum, smul_smul, inv_mul_cancel₀ hpEff.ne', one_smul]

/-- Sharp second-moment bound for `MindFlayer SGD` valid for arbitrary `0 < pEff`:
`E[‖mindFlayerGrad g t B pEff x‖²] ≤ (1 + pEff⁻¹) * ‖gradf x‖² + σSq / pEff`. -/
theorem mindFlayerGrad_integral_norm_sq_le_sharp [MeasurableSpace E] [BorelSpace E]
    {n : ℕ} {ν : Measure Ωg} [IsProbabilityMeasure ν]
    {μTime : Fin n → Measure ℝ} [∀ i, IsProbabilityMeasure (μTime i)]
    {gradf : E → E} {g : E → Ωg → E} {σSq : ℝ}
    (hUnbiased : IsUnbiasedVarianceBounded gradf g ν σSq)
    (t : Fin n → ℝ) (B : Fin n → ℕ)
    (hpEff : 0 < mindFlayerEffBatch B (mindFlayerProb μTime t)) (x : E) :
    ∫ ω, ‖mindFlayerGrad g t B (mindFlayerEffBatch B (mindFlayerProb μTime t)) x ω‖ ^ 2
        ∂(mindFlayerStepMeasure ν μTime B) ≤
      (1 + (mindFlayerEffBatch B (mindFlayerProb μTime t))⁻¹) * ‖gradf x‖ ^ 2 +
        σSq / mindFlayerEffBatch B (mindFlayerProb μTime t) := by
  let pEff := mindFlayerEffBatch B (mindFlayerProb μTime t)
  let μStep := mindFlayerStepMeasure ν μTime B
  have hnorm_fun : (fun ω ↦ ‖mindFlayerGrad g t B pEff x ω‖ ^ 2) =
      fun ω ↦ (pEff⁻¹) ^ 2 * ‖∑ p : Σ i : Fin n, Fin (B i), mfTrial g t B x p ω‖ ^ 2 := by
    ext ω
    rw [mindFlayerGrad_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpEff.le), mul_pow]
    rfl
  have hIndep : Pairwise fun p₁ p₂ ↦ IndepFun (mfTrial g t B x p₁) (mfTrial g t B x p₂) μStep := by
    let φ : (p : Σ i : Fin n, Fin (B i)) → Ωg × ℝ → E := fun p u ↦
      if u.2 ≤ t p.1 then g x u.1 else 0
    have hφ_aem : ∀ p, AEMeasurable (φ p) (ν.prod (μTime p.1)) := fun p ↦ by
      have hφ_eq : φ p = ((Set.univ : Set Ωg) ×ˢ Set.Iic (t p.1)).indicator
          (fun u : Ωg × ℝ ↦ g x u.1) := by ext u; simp [φ, Set.indicator]
      rw [hφ_eq]
      exact (mfTrial_ind_memLp hUnbiased.memLp t B x p).aestronglyMeasurable.aemeasurable
    have hiIndep : iIndepFun (fun p (ω : MindFlayerSample B Ωg) ↦ φ p (ω p)) μStep := by
      rw [show μStep = Measure.pi fun p ↦ ν.prod (μTime p.1) from mindFlayerStepMeasure_def _ _ _]
      exact iIndepFun_pi hφ_aem
    exact fun _ _ hpne ↦ hiIndep.indepFun hpne
  have hsum_sq := Optimization.integral_norm_sum_sq_of_indepFun hIndep
    fun p ↦ mfTrial_memLp hUnbiased.memLp t B x p
  have hmean_sum : ‖∑ p : Σ i : Fin n, Fin (B i), ∫ ω, mfTrial g t B x p ω ∂μStep‖ ^ 2 =
      pEff ^ 2 * ‖gradf x‖ ^ 2 := by
    dsimp only [μStep]; simp_rw [integral_mfTrial hUnbiased t B x]; rw [Fintype.sum_sigma]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul, ← Finset.sum_smul]
    rw [show (∑ i : Fin n, (B i : ℝ) * mindFlayerProb μTime t i) = pEff from
      Finset.sum_congr rfl fun i _ ↦ mul_comm _ _, norm_smul,
      Real.norm_of_nonneg hpEff.le, mul_pow]
  have hg_sq : ∫ ξ, ‖g x ξ‖ ^ 2 ∂ν ≤ ‖gradf x‖ ^ 2 + σSq := by
    rw [Optimization.integral_norm_sq_eq_norm_integral_sq_add_variance (hUnbiased.memLp x),
      hUnbiased.integral_eq x]
    linarith [hUnbiased.variance_le x]
  have hvar_sum : ∑ p : Σ i : Fin n, Fin (B i),
      (∫ ω, ‖mfTrial g t B x p ω‖ ^ 2 ∂μStep - ‖∫ ω, mfTrial g t B x p ω ∂μStep‖ ^ 2) ≤
      pEff * (‖gradf x‖ ^ 2 + σSq) := by
    refine (Finset.sum_le_sum (g := fun p : Σ i : Fin n, Fin (B i) ↦
        mindFlayerProb μTime t p.1 * (‖gradf x‖ ^ 2 + σSq)) fun p _ ↦ ?_).trans_eq ?_
    · dsimp only [μStep]; rw [integral_norm_sq_mfTrial hUnbiased t B x p]
      have hmul := mul_le_mul_of_nonneg_left hg_sq (mindFlayerProb_nonneg μTime t p.1)
      linarith [sq_nonneg ‖∫ ω, mfTrial g t B x p ω ∂mindFlayerStepMeasure ν μTime B‖]
    · rw [← Finset.sum_mul, Fintype.sum_sigma]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have htot : ∫ ω, ‖∑ p : Σ i : Fin n, Fin (B i), mfTrial g t B x p ω‖ ^ 2 ∂μStep ≤
      pEff ^ 2 * ‖gradf x‖ ^ 2 + pEff * (‖gradf x‖ ^ 2 + σSq) := by
    linarith [hsum_sq, hmean_sum, hvar_sum]
  rw [hnorm_fun, integral_const_mul]
  have hp0 : pEff ≠ 0 := hpEff.ne'
  calc
    (pEff⁻¹) ^ 2 * ∫ ω, ‖∑ p : Σ i : Fin n, Fin (B i), mfTrial g t B x p ω‖ ^ 2 ∂μStep
        ≤ (pEff⁻¹) ^ 2 * (pEff ^ 2 * ‖gradf x‖ ^ 2 + pEff * (‖gradf x‖ ^ 2 + σSq)) :=
          mul_le_mul_of_nonneg_left htot (sq_nonneg _)
    _ = (1 + pEff⁻¹) * ‖gradf x‖ ^ 2 + σSq / pEff := by field_simp; ring

/-- Second-moment variance bound for `MindFlayer SGD`: when `1 ≤ pEff`,
`E[‖mindFlayerGrad g t B pEff x‖²] ≤ 2 * ‖gradf x‖² + σSq / pEff`. -/
theorem lemma_mindflayer_variance [MeasurableSpace E] [BorelSpace E]
    {n : ℕ} {ν : Measure Ωg} [IsProbabilityMeasure ν]
    {μTime : Fin n → Measure ℝ} [∀ i, IsProbabilityMeasure (μTime i)]
    {gradf : E → E} {g : E → Ωg → E} {σSq : ℝ}
    (hUnbiased : IsUnbiasedVarianceBounded gradf g ν σSq)
    (t : Fin n → ℝ) (B : Fin n → ℕ)
    (hpEff : 1 ≤ mindFlayerEffBatch B (mindFlayerProb μTime t)) (x : E) :
    ∫ ω, ‖mindFlayerGrad g t B (mindFlayerEffBatch B (mindFlayerProb μTime t)) x ω‖ ^ 2
        ∂(mindFlayerStepMeasure ν μTime B) ≤
      2 * ‖gradf x‖ ^ 2 + σSq / mindFlayerEffBatch B (mindFlayerProb μTime t) := by
  have hpEff_pos : 0 < mindFlayerEffBatch B (mindFlayerProb μTime t) :=
    lt_of_lt_of_le zero_lt_one hpEff
  have hsharp := mindFlayerGrad_integral_norm_sq_le_sharp hUnbiased t B hpEff_pos x
  have hinv : (mindFlayerEffBatch B (mindFlayerProb μTime t))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpEff
  have hcoef : (1 + (mindFlayerEffBatch B (mindFlayerProb μTime t))⁻¹) * ‖gradf x‖ ^ 2 ≤
      2 * ‖gradf x‖ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  linarith

/-- Sharp `(0, 1 + B_eff⁻¹, σ² / B_eff)` expected-smoothness condition for `mindFlayerGrad`
whenever `0 < B_eff`. -/
theorem mindFlayerGrad_isStochasticGradABC_sharp [MeasurableSpace E] [BorelSpace E]
    {n : ℕ} {ν : Measure Ωg} [IsProbabilityMeasure ν]
    {μTime : Fin n → Measure ℝ} [∀ i, IsProbabilityMeasure (μTime i)]
    {f : E → ℝ} {gradf : E → E} {g : E → Ωg → E} {σSq : ℝ}
    (hUnbiased : IsUnbiasedVarianceBounded gradf g ν σSq)
    (t : Fin n → ℝ) (B : Fin n → ℕ)
    (hpEff : 0 < mindFlayerEffBatch B (mindFlayerProb μTime t)) (fInf : ℝ) :
    Optimization.IsStochasticGradABC f gradf fInf 0
      (1 + (mindFlayerEffBatch B (mindFlayerProb μTime t))⁻¹)
      (σSq / mindFlayerEffBatch B (mindFlayerProb μTime t))
      (mindFlayerGrad g t B (mindFlayerEffBatch B (mindFlayerProb μTime t)))
      (mindFlayerStepMeasure ν μTime B) := by
  rw [Optimization.isStochasticGradABC_iff]
  refine ⟨le_rfl, by positivity, div_nonneg hUnbiased.nonneg hpEff.le,
    fun x ↦ mindFlayerGrad_memLp hUnbiased t B _ x,
    fun x ↦ lemma_mindflayer_unbiased hUnbiased t B hpEff x, fun x ↦ ?_⟩
  simpa using mindFlayerGrad_integral_norm_sq_le_sharp hUnbiased t B hpEff x

/-- `(0, 2, σ² / B_eff)` expected-smoothness condition for `mindFlayerGrad` when `1 ≤ B_eff`. -/
theorem mindFlayerGrad_isStochasticGradABC [MeasurableSpace E] [BorelSpace E]
    {n : ℕ} {ν : Measure Ωg} [IsProbabilityMeasure ν]
    {μTime : Fin n → Measure ℝ} [∀ i, IsProbabilityMeasure (μTime i)]
    {f : E → ℝ} {gradf : E → E} {g : E → Ωg → E} {σSq : ℝ}
    (hUnbiased : IsUnbiasedVarianceBounded gradf g ν σSq)
    (t : Fin n → ℝ) (B : Fin n → ℕ)
    (hpEff : 1 ≤ mindFlayerEffBatch B (mindFlayerProb μTime t)) (fInf : ℝ) :
    Optimization.IsStochasticGradABC f gradf fInf 0 2
      (σSq / mindFlayerEffBatch B (mindFlayerProb μTime t))
      (mindFlayerGrad g t B (mindFlayerEffBatch B (mindFlayerProb μTime t)))
      (mindFlayerStepMeasure ν μTime B) := by
  rw [Optimization.isStochasticGradABC_iff]
  have hpEff_pos : 0 < mindFlayerEffBatch B (mindFlayerProb μTime t) :=
    lt_of_lt_of_le zero_lt_one hpEff
  refine ⟨le_rfl, zero_le_two, div_nonneg hUnbiased.nonneg hpEff_pos.le,
    fun x ↦ mindFlayerGrad_memLp hUnbiased t B _ x,
    fun x ↦ lemma_mindflayer_unbiased hUnbiased t B hpEff_pos x, fun x ↦ ?_⟩
  simpa using lemma_mindflayer_variance hUnbiased t B hpEff x

end MindFlayerMoments

/-! ### Convergence theory (`theorem_mindflayer_convergence`) -/

section MindFlayerConvergence

/-- MindFlayer SGD stepsize `γ = (2 L)⁻¹ * min 1 (ε * B / σ²)` (reducing to `(2 L)⁻¹` when
`σ² ≤ 0`). -/
noncomputable def mindFlayerStepSize (L σSq pEff ε : ℝ) : ℝ :=
  if 0 < σSq then (2 * L)⁻¹ * min 1 (ε * pEff / σSq) else (2 * L)⁻¹

/-- Evaluation formula for `mindFlayerStepSize`. -/
@[simp]
theorem mindFlayerStepSize_apply (L σSq pEff ε : ℝ) :
    mindFlayerStepSize L σSq pEff ε =
      if 0 < σSq then (2 * L)⁻¹ * min 1 (ε * pEff / σSq) else (2 * L)⁻¹ := by rfl

/-- Equivalence between `mindFlayerStepSize` and `Optimization.sgdStepSize L 0 2 (σSq / pEff) ε K`
whenever `0 < L`, `0 ≤ σSq`, and `0 < pEff`. -/
theorem mindFlayerStepSize_eq_sgdStepSize {L σSq pEff : ℝ} (ε : ℝ) (K : ℕ)
    (hL : 0 < L) (hσ : 0 ≤ σSq) (hpEff : 0 < pEff) :
    mindFlayerStepSize L σSq pEff ε = Optimization.sgdStepSize L 0 2 (σSq / pEff) ε K := by
  rw [mindFlayerStepSize_apply, Optimization.sgdStepSize_A_zero]
  rcases hσ.eq_or_lt with rfl | hσ_pos
  · simp [mul_comm L 2]
  · have hLC : 0 < L * (σSq / pEff) := mul_pos hL (div_pos hσ_pos hpEff)
    simp only [hσ_pos, ↓reduceIte, hLC]
    rw [show (L * 2)⁻¹ = (2 * L)⁻¹ * 1 by ring,
      show ε / (2 * L * (σSq / pEff)) = (2 * L)⁻¹ * (ε * pEff / σSq) by
        field_simp [hL.ne', hpEff.ne', hσ_pos.ne'], ← mul_min_of_nonneg _ _ (by positivity)]

/-- Convergence of `MindFlayer SGD`: under `L`-smoothness, lower boundedness `fInf ≤ f x`, unbiased
`σ²`-variance-bounded stochastic gradients, `1 ≤ pEff`, and `1 ≤ K` satisfying
`max 1 (σSq / (ε * pEff)) * (8 * L * Δ / ε) ≤ K`, the average squared gradient norm along
`mindFlayerIterates` on `Measure.infinitePi` is at most `ε`. -/
theorem theorem_mindflayer_convergence
    {E Ωg : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ωg]
    {n : ℕ} {ν : Measure Ωg} [IsProbabilityMeasure ν]
    {μTime : Fin n → Measure ℝ} [∀ i, IsProbabilityMeasure (μTime i)]
    {L fInf σSq ε : ℝ} {f : E → ℝ} {gradf : E → E} {g : E → Ωg → E}
    (hf : TauCeti.HasLipschitzGrad L f gradf) (hlow : ∀ x : E, fInf ≤ f x)
    (hUnbiased : IsUnbiasedVarianceBounded gradf g ν σSq)
    (hg_sm : StronglyMeasurable (Function.uncurry g))
    (hL : 0 < L) (hε : 0 < ε) (t : Fin n → ℝ) (B : Fin n → ℕ)
    (hpEff : 1 ≤ mindFlayerEffBatch B (mindFlayerProb μTime t))
    (x₀ : E) {K : ℕ} (hK1 : 1 ≤ K)
    (hK : max 1 (σSq / (ε * mindFlayerEffBatch B (mindFlayerProb μTime t))) *
        (8 * L * initialGap f fInf x₀ / ε) ≤ K) :
    (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
      ∫ ω : ℕ → MindFlayerSample B Ωg,
        ‖gradf (mindFlayerIterates (fun _ ↦ x₀) g t B
          (mindFlayerEffBatch B (mindFlayerProb μTime t))
          (mindFlayerStepSize L σSq (mindFlayerEffBatch B (mindFlayerProb μTime t)) ε)
          (fun m ω ↦ ω m) k ω)‖ ^ 2
          ∂(Measure.infinitePi fun _ ↦ mindFlayerStepMeasure ν μTime B) ≤ ε := by
  let pEff := mindFlayerEffBatch B (mindFlayerProb μTime t)
  have hpEff_pos : 0 < pEff := lt_of_lt_of_le zero_lt_one hpEff
  have hABC := mindFlayerGrad_isStochasticGradABC (f := f) hUnbiased t B hpEff fInf
  have hsm := mindFlayerGrad_stronglyMeasurable hg_sm t B pEff
  have hK' : (4 * initialGap f fInf x₀ * L / ε) * max 2 (2 * (σSq / pEff) / ε) ≤ K := by
    have hmax : max 2 (2 * (σSq / pEff) / ε) = 2 * max 1 (σSq / (ε * pEff)) := by
      rw [mul_max_of_nonneg 1 (σSq / (ε * pEff)) zero_le_two, mul_one,
        show 2 * (σSq / (ε * pEff)) = 2 * (σSq / pEff) / ε by ring]
    have heq : (4 * initialGap f fInf x₀ * L / ε) * max 2 (2 * (σSq / pEff) / ε) =
        max 1 (σSq / (ε * pEff)) * (8 * L * initialGap f fInf x₀ / ε) := by rw [hmax]; ring
    simpa only [heq] using hK
  rw [initialGap_apply] at hK'
  have hstep : mindFlayerStepSize L σSq (mindFlayerEffBatch B (mindFlayerProb μTime t)) ε =
      Optimization.sgdStepSize L 0 2 (σSq / mindFlayerEffBatch B (mindFlayerProb μTime t)) ε K :=
    mindFlayerStepSize_eq_sgdStepSize ε K hL hUnbiased.nonneg hpEff_pos
  rw [mindFlayerIterates_def, hstep]
  exact Optimization.sgd_bc_avg_convergence_infinitePi hf hlow hABC hsm hL zero_lt_two hε x₀ hK1 hK'

/-- Sharp convergence theorem for MindFlayer SGD valid for any positive effective batch size
`0 < pEff` (without assuming `1 ≤ pEff`). -/
theorem theorem_mindflayer_convergence_sharp
    {E Ωg : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ωg]
    {n : ℕ} {ν : Measure Ωg} [IsProbabilityMeasure ν]
    {μTime : Fin n → Measure ℝ} [∀ i, IsProbabilityMeasure (μTime i)]
    {L fInf σSq ε : ℝ} {f : E → ℝ} {gradf : E → E} {g : E → Ωg → E}
    (hf : TauCeti.HasLipschitzGrad L f gradf) (hlow : ∀ x : E, fInf ≤ f x)
    (hUnbiased : IsUnbiasedVarianceBounded gradf g ν σSq)
    (hg_sm : StronglyMeasurable (Function.uncurry g))
    (hL : 0 < L) (hε : 0 < ε) (t : Fin n → ℝ) (B : Fin n → ℕ)
    (hpEff : 0 < mindFlayerEffBatch B (mindFlayerProb μTime t))
    (x₀ : E) {K : ℕ} (hK1 : 1 ≤ K)
    (hK : (4 * initialGap f fInf x₀ * L / ε) *
        max (1 + (mindFlayerEffBatch B (mindFlayerProb μTime t))⁻¹)
          (2 * (σSq / mindFlayerEffBatch B (mindFlayerProb μTime t)) / ε) ≤ K) :
    (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
      ∫ ω : ℕ → MindFlayerSample B Ωg,
        ‖gradf (mindFlayerIterates (fun _ ↦ x₀) g t B
          (mindFlayerEffBatch B (mindFlayerProb μTime t))
          (Optimization.sgdStepSize L 0
            (1 + (mindFlayerEffBatch B (mindFlayerProb μTime t))⁻¹)
            (σSq / mindFlayerEffBatch B (mindFlayerProb μTime t)) ε K)
          (fun m ω ↦ ω m) k ω)‖ ^ 2
          ∂(Measure.infinitePi fun _ ↦ mindFlayerStepMeasure ν μTime B) ≤ ε := by
  let pEff := mindFlayerEffBatch B (mindFlayerProb μTime t)
  have hABC := mindFlayerGrad_isStochasticGradABC_sharp (f := f) hUnbiased t B hpEff fInf
  have hsm := mindFlayerGrad_stronglyMeasurable hg_sm t B pEff
  rw [initialGap_apply] at hK
  simpa only [mindFlayerIterates_def] using
    Optimization.sgd_bc_avg_convergence_infinitePi hf hlow hABC hsm hL (by positivity) hε x₀ hK1 hK

end MindFlayerConvergence

/-! ### Time complexity theory (`lemma_mindflayer_time_complexity`, optimal batch sizing) -/

section MindFlayerTimeComplexity

/-- Random duration `T_i^j(t_i)` of worker `i`'s `j`-th stochastic gradient trial. -/
def mindFlayerTrialTime {n : ℕ} {Ωg : Type*} (τ t : Fin n → ℝ) (B : Fin n → ℕ)
    (i : Fin n) (j : Fin (B i)) (ω : MindFlayerSample B Ωg) : ℝ :=
  if (ω ⟨i, j⟩).2 ≤ t i then τ i + (ω ⟨i, j⟩).2 else τ i + t i

/-- Evaluation formula for `mindFlayerTrialTime`. -/
@[simp]
theorem mindFlayerTrialTime_apply {n : ℕ} {Ωg : Type*} (τ t : Fin n → ℝ) (B : Fin n → ℕ)
    (i : Fin n) (j : Fin (B i)) (ω : MindFlayerSample B Ωg) :
    mindFlayerTrialTime τ t B i j ω =
      if (ω ⟨i, j⟩).2 ≤ t i then τ i + (ω ⟨i, j⟩).2 else τ i + t i := by rfl

/-- Deterministic upper bound `T_i^j(t_i) ≤ τ_i + t_i` for every trial. -/
theorem mindFlayerTrialTime_le {n : ℕ} {Ωg : Type*} (τ t : Fin n → ℝ) (B : Fin n → ℕ)
    (i : Fin n) (j : Fin (B i)) (ω : MindFlayerSample B Ωg) :
    mindFlayerTrialTime τ t B i j ω ≤ τ i + t i := by
  rw [mindFlayerTrialTime_apply]; split_ifs with h <;> linarith

/-- Random time `T_i(t_i)` required for worker `i` to finish all `B_i` trials in one round. -/
def mindFlayerWorkerRoundTime {n : ℕ} {Ωg : Type*} (τ t : Fin n → ℝ) (B : Fin n → ℕ)
    (i : Fin n) (ω : MindFlayerSample B Ωg) : ℝ :=
  ∑ j : Fin (B i), mindFlayerTrialTime τ t B i j ω

/-- Evaluation formula for `mindFlayerWorkerRoundTime`. -/
@[simp]
theorem mindFlayerWorkerRoundTime_apply {n : ℕ} {Ωg : Type*} (τ t : Fin n → ℝ) (B : Fin n → ℕ)
    (i : Fin n) (ω : MindFlayerSample B Ωg) :
    mindFlayerWorkerRoundTime τ t B i ω = ∑ j : Fin (B i), mindFlayerTrialTime τ t B i j ω := by rfl

/-- Deterministic upper bound `T_i(t_i) ≤ B_i * (τ_i + t_i)` on worker `i`'s round duration. -/
theorem mindFlayerWorkerRoundTime_le {n : ℕ} {Ωg : Type*} (τ t : Fin n → ℝ) (B : Fin n → ℕ)
    (i : Fin n) (ω : MindFlayerSample B Ωg) :
    mindFlayerWorkerRoundTime τ t B i ω ≤ (B i : ℝ) * (τ i + t i) := by
  rw [mindFlayerWorkerRoundTime_apply]
  refine (Finset.sum_le_sum fun j _ ↦ mindFlayerTrialTime_le τ t B i j ω).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Random wall-clock duration of a single MindFlayer SGD round across all `n ≥ 1` workers. -/
def mindFlayerRoundTime {n : ℕ} {Ωg : Type*} (hn : 0 < n) (τ t : Fin n → ℝ) (B : Fin n → ℕ)
    (ω : MindFlayerSample B Ωg) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ mindFlayerWorkerRoundTime τ t B i ω)

/-- Evaluation formula for `mindFlayerRoundTime`. -/
@[simp]
theorem mindFlayerRoundTime_apply {n : ℕ} {Ωg : Type*} (hn : 0 < n) (τ t : Fin n → ℝ)
    (B : Fin n → ℕ) (ω : MindFlayerSample B Ωg) :
    mindFlayerRoundTime hn τ t B ω =
      Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun i ↦ mindFlayerWorkerRoundTime τ t B i ω) := by rfl

/-- Deterministic per-round time bound `T ≤ max_i (B_i * (τ_i + t_i))`. -/
theorem mindFlayerRoundTime_le {n : ℕ} {Ωg : Type*} (hn : 0 < n) (τ t : Fin n → ℝ)
    (B : Fin n → ℕ) (ω : MindFlayerSample B Ωg) :
    mindFlayerRoundTime hn τ t B ω ≤
      Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ (B i : ℝ) * (τ i + t i)) := by
  rw [mindFlayerRoundTime_apply]
  exact Finset.sup'_le _ _ fun i hi ↦ (mindFlayerWorkerRoundTime_le τ t B i ω).trans
    (Finset.le_sup' (fun j ↦ (B j : ℝ) * (τ j + t j)) hi)

/-- Cumulative wall-clock time across `K` rounds of MindFlayer SGD on trajectory `ω`. -/
def mindFlayerTotalTime {n : ℕ} {Ωg : Type*} (hn : 0 < n) (τ t : Fin n → ℝ) (B : Fin n → ℕ)
    (K : ℕ) (ω : ℕ → MindFlayerSample B Ωg) : ℝ :=
  ∑ k ∈ Finset.range K, mindFlayerRoundTime hn τ t B (ω k)

/-- Definitional expansion of `mindFlayerTotalTime`. -/
theorem mindFlayerTotalTime_def {n : ℕ} {Ωg : Type*} (hn : 0 < n) (τ t : Fin n → ℝ)
    (B : Fin n → ℕ) (K : ℕ) (ω : ℕ → MindFlayerSample B Ωg) :
    mindFlayerTotalTime hn τ t B K ω =
      ∑ k ∈ Finset.range K, mindFlayerRoundTime hn τ t B (ω k) := by rfl

/-- Zero-round total time is `0`. -/
@[simp]
theorem mindFlayerTotalTime_zero {n : ℕ} {Ωg : Type*} (hn : 0 < n) (τ t : Fin n → ℝ)
    (B : Fin n → ℕ) (ω : ℕ → MindFlayerSample B Ωg) :
    mindFlayerTotalTime hn τ t B 0 ω = 0 := by simp [mindFlayerTotalTime_def]

/-- Inductive step for cumulative wall-clock time. -/
@[simp]
theorem mindFlayerTotalTime_succ {n : ℕ} {Ωg : Type*} (hn : 0 < n) (τ t : Fin n → ℝ)
    (B : Fin n → ℕ) (K : ℕ) (ω : ℕ → MindFlayerSample B Ωg) :
    mindFlayerTotalTime hn τ t B (K + 1) ω =
      mindFlayerTotalTime hn τ t B K ω + mindFlayerRoundTime hn τ t B (ω K) := by
  simp [mindFlayerTotalTime_def, Finset.sum_range_succ]

/-- Uniform deterministic bound on total wall-clock time after `K` rounds. -/
theorem mindFlayerTotalTime_le {n : ℕ} {Ωg : Type*} (hn : 0 < n) (τ t : Fin n → ℝ)
    (B : Fin n → ℕ) (K : ℕ) (ω : ℕ → MindFlayerSample B Ωg) :
    mindFlayerTotalTime hn τ t B K ω ≤
      (K : ℝ) * Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun i ↦ (B i : ℝ) * (τ i + t i)) := by
  rw [mindFlayerTotalTime_def]
  refine (Finset.sum_le_sum fun k _ ↦ mindFlayerRoundTime_le hn τ t B (ω k)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Time complexity lemma for `MindFlayer SGD`: for arbitrary `B : Fin n → ℕ` and `t : Fin n → ℝ`
with `1 ≤ B_eff`, taking `K = max 1 (Nat.ceil (max 1 (σ² / (ε B_eff)) * (8 L Δ / ε)))` yields
`ε`-stationarity and a uniform wall-clock bound `K * max_i (B_i (τ_i + t_i))`. -/
theorem lemma_mindflayer_time_complexity
    {E Ωg : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ωg]
    {n : ℕ} (hn : 0 < n) {ν : Measure Ωg} [IsProbabilityMeasure ν]
    {μTime : Fin n → Measure ℝ} [∀ i, IsProbabilityMeasure (μTime i)]
    {L fInf σSq ε : ℝ} {f : E → ℝ} {gradf : E → E} {g : E → Ωg → E}
    (hf : TauCeti.HasLipschitzGrad L f gradf) (hlow : ∀ x : E, fInf ≤ f x)
    (hUnbiased : IsUnbiasedVarianceBounded gradf g ν σSq)
    (hg_sm : StronglyMeasurable (Function.uncurry g))
    (hL : 0 < L) (hε : 0 < ε) (τ t : Fin n → ℝ) (B : Fin n → ℕ)
    (hpEff : 1 ≤ mindFlayerEffBatch B (mindFlayerProb μTime t)) (x₀ : E) :
    let pEff := mindFlayerEffBatch B (mindFlayerProb μTime t)
    let K := max 1 (Nat.ceil (max 1 (σSq / (ε * pEff)) * (8 * L * initialGap f fInf x₀ / ε)))
    ((K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
      ∫ ω : ℕ → MindFlayerSample B Ωg,
        ‖gradf (mindFlayerIterates (fun _ ↦ x₀) g t B pEff
          (mindFlayerStepSize L σSq pEff ε) (fun m ω ↦ ω m) k ω)‖ ^ 2
          ∂(Measure.infinitePi fun _ ↦ mindFlayerStepMeasure ν μTime B) ≤ ε) ∧
      (∀ ω : ℕ → MindFlayerSample B Ωg,
        mindFlayerTotalTime hn τ t B K ω ≤
          (K : ℝ) * Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
            (fun i ↦ (B i : ℝ) * (τ i + t i))) := by
  intro pEff K
  have hK_le : max 1 (σSq / (ε * pEff)) * (8 * L * initialGap f fInf x₀ / ε) ≤ K :=
    (Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_right 1 _))
  exact ⟨theorem_mindflayer_convergence hf hlow hUnbiased hg_sm hL hε t B hpEff x₀
    (le_max_left 1 _) hK_le, fun ω ↦ mindFlayerTotalTime_le hn τ t B K ω⟩

/-- Objective `t(m) = (∑_{j < m} p_j / (τ_j + t_j))⁻¹ * (S + ∑_{j < m} p_j)` minimized over
prefix sizes `m ∈ {1, ..., n}` in `theorem_mindflayer_time_complexity`. -/
def mindFlayerTimeObj {n : ℕ} (p τ t : Fin n → ℝ) (S : ℝ) (m : ℕ) : ℝ :=
  (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < m), p j / (τ j + t j))⁻¹ *
    (S + ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < m), p j)

/-- Evaluation formula for `mindFlayerTimeObj`. -/
@[simp]
theorem mindFlayerTimeObj_apply {n : ℕ} (p τ t : Fin n → ℝ) (S : ℝ) (m : ℕ) :
    mindFlayerTimeObj p τ t S m =
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < m), p j / (τ j + t j))⁻¹ *
        (S + ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < m), p j) := by rfl

/-- Equivalent `m⁻¹`-averaged form `(m⁻¹ ∑_{j < m} p_j / (τ_j + t_j))⁻¹ * (S / m + m⁻¹ ∑ p_j)`. -/
def mindFlayerTimeAvgObj {n : ℕ} (p τ t : Fin n → ℝ) (S : ℝ) (m : ℕ) : ℝ :=
  ((m : ℝ)⁻¹ * ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < m), p j / (τ j + t j))⁻¹ *
    (S / (m : ℝ) + (m : ℝ)⁻¹ * ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < m), p j)

/-- Evaluation formula for `mindFlayerTimeAvgObj`. -/
@[simp]
theorem mindFlayerTimeAvgObj_apply {n : ℕ} (p τ t : Fin n → ℝ) (S : ℝ) (m : ℕ) :
    mindFlayerTimeAvgObj p τ t S m =
      ((m : ℝ)⁻¹ * ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < m), p j / (τ j + t j))⁻¹ *
        (S / (m : ℝ) + (m : ℝ)⁻¹ * ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < m), p j) := by
  rfl

/-- Equivalence `mindFlayerTimeObj p τ t S m = mindFlayerTimeAvgObj p τ t S m` for `1 ≤ m`. -/
theorem mindFlayerTimeObj_eq_mindFlayerTimeAvgObj {n : ℕ} (p τ t : Fin n → ℝ) (S : ℝ)
    {m : ℕ} (hm : 1 ≤ m) :
    mindFlayerTimeObj p τ t S m = mindFlayerTimeAvgObj p τ t S m := by
  simp only [mindFlayerTimeObj_apply, mindFlayerTimeAvgObj_apply, mul_inv, inv_inv]
  field_simp [(Nat.cast_ne_zero.2 (by omega) : (m : ℝ) ≠ 0)]

/-- Prefix sizes `m ∈ [1, n]` carrying positive completion probability `0 < ∑ j < m, p_j`. -/
def mindFlayerValidSizes {n : ℕ} (p : Fin n → ℝ) : Finset ℕ :=
  (Finset.Icc 1 n).filter fun m ↦ 0 < ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < m), p j

/-- Definitional expansion of `mindFlayerValidSizes`. -/
theorem mindFlayerValidSizes_def {n : ℕ} (p : Fin n → ℝ) :
    mindFlayerValidSizes p = (Finset.Icc 1 n).filter fun m ↦
      0 < ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < m), p j := by rfl

/-- Nonemptiness of `mindFlayerValidSizes p` whenever `0 < n`, `0 ≤ p`, and `∃ i, 0 < p i`. -/
theorem mindFlayerValidSizes_nonempty {n : ℕ} {p : Fin n → ℝ} (hn : 0 < n)
    (hp_nn : ∀ i : Fin n, 0 ≤ p i) (hp_ex : ∃ i : Fin n, 0 < p i) :
    (mindFlayerValidSizes p).Nonempty := by
  refine ⟨n, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hn, le_rfl⟩, ?_⟩⟩
  obtain ⟨i, hi⟩ := hp_ex
  rw [show Finset.univ.filter (fun j : Fin n ↦ j.1 < n) = Finset.univ by ext j; simp]
  exact Finset.sum_pos' (fun j _ ↦ hp_nn j) ⟨i, Finset.mem_univ i, hi⟩

/-- Minimizers of `mindFlayerTimeObj p τ t S` over `mindFlayerValidSizes p`. -/
def mindFlayerMinimizers {n : ℕ} (p τ t : Fin n → ℝ) (S : ℝ) : Finset ℕ :=
  (mindFlayerValidSizes p).filter fun m ↦
    ∀ k ∈ mindFlayerValidSizes p, mindFlayerTimeObj p τ t S m ≤ mindFlayerTimeObj p τ t S k

/-- Definitional expansion of `mindFlayerMinimizers`. -/
theorem mindFlayerMinimizers_def {n : ℕ} (p τ t : Fin n → ℝ) (S : ℝ) :
    mindFlayerMinimizers p τ t S =
      (mindFlayerValidSizes p).filter fun m ↦
        ∀ k ∈ mindFlayerValidSizes p,
          mindFlayerTimeObj p τ t S m ≤ mindFlayerTimeObj p τ t S k := by rfl

private lemma mindFlayerMinimizers_nonempty {n : ℕ} {p : Fin n → ℝ} (τ t : Fin n → ℝ) (S : ℝ)
    (hn : 0 < n) (hp_nn : ∀ i : Fin n, 0 ≤ p i) (hp_ex : ∃ i : Fin n, 0 < p i) :
    (mindFlayerMinimizers p τ t S).Nonempty := by
  obtain ⟨m, hm_mem, hm_min⟩ := (mindFlayerValidSizes p).exists_min_image
    (mindFlayerTimeObj p τ t S) (mindFlayerValidSizes_nonempty hn hp_nn hp_ex)
  exact ⟨m, Finset.mem_filter.2 ⟨hm_mem, hm_min⟩⟩

/-- Smallest minimizer `m*` of `t(m)` over valid prefix sizes. -/
def mindFlayerOptSize {n : ℕ} (p τ t : Fin n → ℝ) (S : ℝ) : ℕ :=
  if h : (mindFlayerMinimizers p τ t S).Nonempty then (mindFlayerMinimizers p τ t S).min' h else n

/-- Definitional expansion of `mindFlayerOptSize`. -/
theorem mindFlayerOptSize_def {n : ℕ} (p τ t : Fin n → ℝ) (S : ℝ) :
    mindFlayerOptSize p τ t S =
      if h : (mindFlayerMinimizers p τ t S).Nonempty then
        (mindFlayerMinimizers p τ t S).min' h
      else n := by rfl

/-- `mindFlayerOptSize p τ t S` belongs to `mindFlayerValidSizes p`. -/
theorem mindFlayerOptSize_mem_valid {n : ℕ} {p : Fin n → ℝ} (τ t : Fin n → ℝ) (S : ℝ)
    (hn : 0 < n) (hp_nn : ∀ i : Fin n, 0 ≤ p i) (hp_ex : ∃ i : Fin n, 0 < p i) :
    mindFlayerOptSize p τ t S ∈ mindFlayerValidSizes p := by
  have hne := mindFlayerMinimizers_nonempty τ t S hn hp_nn hp_ex
  simp only [mindFlayerOptSize_def, hne, ↓reduceDIte]
  exact (Finset.mem_filter.1 (Finset.min'_mem _ hne)).1

/-- Minimality of `mindFlayerTimeObj` at `mindFlayerOptSize`. -/
theorem mindFlayerOptSize_le {n : ℕ} {p : Fin n → ℝ} (τ t : Fin n → ℝ) (S : ℝ)
    (hn : 0 < n) (hp_nn : ∀ i : Fin n, 0 ≤ p i) (hp_ex : ∃ i : Fin n, 0 < p i)
    {k : ℕ} (hk : k ∈ mindFlayerValidSizes p) :
    mindFlayerTimeObj p τ t S (mindFlayerOptSize p τ t S) ≤ mindFlayerTimeObj p τ t S k := by
  have hne := mindFlayerMinimizers_nonempty τ t S hn hp_nn hp_ex
  simp only [mindFlayerOptSize_def, hne, ↓reduceDIte]
  exact (Finset.mem_filter.1 (Finset.min'_mem _ hne)).2 k hk

/-- Strict improvement of `mindFlayerTimeObj` at `mindFlayerOptSize` over any smaller valid
prefix size. -/
theorem mindFlayerOptSize_lt {n : ℕ} {p : Fin n → ℝ} (τ t : Fin n → ℝ) (S : ℝ)
    (hn : 0 < n) (hp_nn : ∀ i : Fin n, 0 ≤ p i) (hp_ex : ∃ i : Fin n, 0 < p i)
    {k : ℕ} (hk : k ∈ mindFlayerValidSizes p) (hk_lt : k < mindFlayerOptSize p τ t S) :
    mindFlayerTimeObj p τ t S (mindFlayerOptSize p τ t S) < mindFlayerTimeObj p τ t S k := by
  have hne := mindFlayerMinimizers_nonempty τ t S hn hp_nn hp_ex
  have hk_not_min : k ∉ mindFlayerMinimizers p τ t S := fun hk_mem ↦ by
    have hle : mindFlayerOptSize p τ t S ≤ k := by
      simp only [mindFlayerOptSize_def, hne, ↓reduceDIte]; exact Finset.min'_le _ _ hk_mem
    omega
  rw [mindFlayerMinimizers_def, Finset.mem_filter] at hk_not_min; push Not at hk_not_min
  obtain ⟨m, hm_mem, hm_lt⟩ := hk_not_min hk
  exact (mindFlayerOptSize_le τ t S hn hp_nn hp_ex hm_mem).trans_lt hm_lt

/-- Optimal continuous trial allocation `b_i` from `theorem_mindflayer_time_complexity`. -/
def mindFlayerOptRealBatch {n : ℕ} (p τ t : Fin n → ℝ) (S : ℝ) (i : Fin n) : ℝ :=
  if i.1 < mindFlayerOptSize p τ t S then
    mindFlayerTimeObj p τ t S (mindFlayerOptSize p τ t S) / (τ i + t i) - 1
  else 0

/-- Evaluation formula for `mindFlayerOptRealBatch`. -/
@[simp]
theorem mindFlayerOptRealBatch_apply {n : ℕ} (p τ t : Fin n → ℝ) (S : ℝ) (i : Fin n) :
    mindFlayerOptRealBatch p τ t S i =
      if i.1 < mindFlayerOptSize p τ t S then
        mindFlayerTimeObj p τ t S (mindFlayerOptSize p τ t S) / (τ i + t i) - 1
      else 0 := by rfl

/-- Optimal integer trial allocation `B_i = ⌈b_i⌉` from `theorem_mindflayer_time_complexity`. -/
def mindFlayerOptBatch {n : ℕ} (p τ t : Fin n → ℝ) (S : ℝ) (i : Fin n) : ℕ :=
  Nat.ceil (mindFlayerOptRealBatch p τ t S i)

/-- Evaluation formula for `mindFlayerOptBatch`. -/
@[simp]
theorem mindFlayerOptBatch_apply {n : ℕ} (p τ t : Fin n → ℝ) (S : ℝ) (i : Fin n) :
    mindFlayerOptBatch p τ t S i = Nat.ceil (mindFlayerOptRealBatch p τ t S i) := by rfl

private lemma filter_lt_succ_eq_insert {n : ℕ} {m : ℕ} (hm_pos : 1 ≤ m) (hm_le : m ≤ n) :
    Finset.univ.filter (fun j : Fin n ↦ j.1 < m) =
      insert ⟨m - 1, by omega⟩ (Finset.univ.filter (fun j : Fin n ↦ j.1 < m - 1)) := by
  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
  omega

/-- Strict positivity of `p_{m*-1}` and `τ_{m*-1} + t_{m*-1} < t(m*)`, implying `0 < b_i` for
every active worker `i < m*`. -/
theorem mindFlayerOptRealBatch_pos {n : ℕ} {p τ t : Fin n → ℝ} {S : ℝ}
    (hn : 0 < n) (hp_nn : ∀ i : Fin n, 0 ≤ p i) (hp_ex : ∃ i : Fin n, 0 < p i)
    (hS : 0 < S) (hτt_pos : ∀ i : Fin n, 0 < τ i + t i)
    (hmono : ∀ ⦃i j : Fin n⦄, i ≤ j → τ i + t i ≤ τ j + t j) :
    let mStar := mindFlayerOptSize p τ t S
    (∃ hm : mStar - 1 < n, 0 < p ⟨mStar - 1, hm⟩ ∧
        τ ⟨mStar - 1, hm⟩ + t ⟨mStar - 1, hm⟩ < mindFlayerTimeObj p τ t S mStar) ∧
      (∀ i : Fin n, i.1 < mStar → 0 < mindFlayerOptRealBatch p τ t S i) := by
  intro mStar
  have hm_mem := mindFlayerOptSize_mem_valid τ t S hn hp_nn hp_ex
  rw [mindFlayerValidSizes_def, Finset.mem_filter, Finset.mem_Icc] at hm_mem
  rcases hm_mem with ⟨⟨hm1, hmn⟩, hm_prob_pos⟩
  have hm_lt_n : mStar - 1 < n := by omega
  let lastIdx : Fin n := ⟨mStar - 1, hm_lt_n⟩
  have hnot_mem : lastIdx ∉ Finset.univ.filter (fun j : Fin n ↦ j.1 < mStar - 1) := by
    simp [lastIdx]
  let Pprev : ℝ := ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < mStar - 1), p j
  let Aprev : ℝ := ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < mStar - 1), p j / (τ j + t j)
  have hP_split :
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < mStar), p j = p lastIdx + Pprev := by
    rw [filter_lt_succ_eq_insert hm1 hmn, Finset.sum_insert hnot_mem]
  have hA_split : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < mStar), p j / (τ j + t j) =
      p lastIdx / (τ lastIdx + t lastIdx) + Aprev := by
    rw [filter_lt_succ_eq_insert hm1 hmn, Finset.sum_insert hnot_mem]
  have hkey : 0 < p lastIdx ∧ τ lastIdx + t lastIdx < mindFlayerTimeObj p τ t S mStar := by
    rcases (Finset.sum_nonneg fun j _ ↦ hp_nn j : 0 ≤ Pprev).eq_or_lt with hP0 | hPpos
    · have hzero : ∀ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < mStar - 1), p j = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hp_nn j).1 hP0.symm
      have hp_last_pos : 0 < p lastIdx := by
        change 0 < ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < mStar), p j at hm_prob_pos
        linarith
      have hA_eq : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < mStar), p j / (τ j + t j) =
          p lastIdx / (τ lastIdx + t lastIdx) := by
        rw [hA_split, show Aprev = 0 from
          Finset.sum_eq_zero fun j hj ↦ by rw [hzero j hj, zero_div], add_zero]
      have hobj : mindFlayerTimeObj p τ t S mStar =
          (τ lastIdx + t lastIdx) * (S / p lastIdx + 1) := by
        rw [mindFlayerTimeObj_apply, hA_eq, hP_split, show Pprev = 0 from hP0.symm, add_zero]
        field_simp [hp_last_pos.ne', (hτt_pos lastIdx).ne']
      refine ⟨hp_last_pos, ?_⟩
      have hSdiv : 0 < S / p lastIdx := div_pos hS hp_last_pos
      rw [hobj]; nlinarith [hτt_pos lastIdx]
    · have hm_gt_1 : 1 < mStar := by
        by_contra hle
        have hempty : Finset.univ.filter (fun j : Fin n ↦ j.1 < mStar - 1) = ∅ := by
          ext j; simp [show mStar = 1 by omega]
        simp [hempty] at hPpos
      have hprev_mem : mStar - 1 ∈ mindFlayerValidSizes p :=
        Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, hPpos⟩
      have hlt := mindFlayerOptSize_lt τ t S hn hp_nn hp_ex hprev_mem (by omega)
      change mindFlayerTimeObj p τ t S mStar < mindFlayerTimeObj p τ t S (mStar - 1) at hlt
      have hAprev_pos : 0 < Aprev := by
        have hpos_j : ∃ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < mStar - 1), 0 < p j := by
          by_contra hnone; push Not at hnone
          have hz : Pprev = 0 := Finset.sum_eq_zero fun j hj ↦ le_antisymm (hnone j hj) (hp_nn j)
          linarith
        obtain ⟨j, hj, hjp⟩ := hpos_j
        exact Finset.sum_pos' (fun k _ ↦ div_nonneg (hp_nn k) (hτt_pos k).le)
          ⟨j, hj, div_pos hjp (hτt_pos j)⟩
      have hAtot_pos : 0 < Aprev + p lastIdx / (τ lastIdx + t lastIdx) :=
        add_pos_of_pos_of_nonneg hAprev_pos (div_nonneg (hp_nn lastIdx) (hτt_pos lastIdx).le)
      have hlt' : (Aprev + p lastIdx / (τ lastIdx + t lastIdx))⁻¹ * (S + (p lastIdx + Pprev)) <
          Aprev⁻¹ * (S + Pprev) := by
        simpa [mindFlayerTimeObj_apply, hA_split, hP_split, add_comm] using hlt
      have hcross : Aprev * (S + p lastIdx + Pprev) <
          (Aprev + p lastIdx / (τ lastIdx + t lastIdx)) * (S + Pprev) := by
        have hmul := mul_lt_mul_of_pos_left hlt' (mul_pos hAprev_pos hAtot_pos)
        have hL_eq : Aprev * (Aprev + p lastIdx / (τ lastIdx + t lastIdx)) *
            ((Aprev + p lastIdx / (τ lastIdx + t lastIdx))⁻¹ * (S + (p lastIdx + Pprev))) =
            Aprev * (S + p lastIdx + Pprev) := by
          field_simp [hAprev_pos.ne', hAtot_pos.ne']; ring
        have hR_eq : Aprev * (Aprev + p lastIdx / (τ lastIdx + t lastIdx)) *
            (Aprev⁻¹ * (S + Pprev)) =
            (Aprev + p lastIdx / (τ lastIdx + t lastIdx)) * (S + Pprev) := by
          field_simp [hAprev_pos.ne']
        linarith
      have hstep : Aprev * p lastIdx < (p lastIdx / (τ lastIdx + t lastIdx)) * (S + Pprev) := by
        nlinarith
      have hp_last_pos : 0 < p lastIdx := by
        by_contra hle; simp [le_antisymm (not_lt.1 hle) (hp_nn lastIdx)] at hstep
      have hstep2 : (Aprev + p lastIdx / (τ lastIdx + t lastIdx)) * p lastIdx <
          ((S + p lastIdx + Pprev) / (τ lastIdx + t lastIdx)) * p lastIdx := by
        have : p lastIdx / (τ lastIdx + t lastIdx) * (S + p lastIdx + Pprev) =
            ((S + p lastIdx + Pprev) / (τ lastIdx + t lastIdx)) * p lastIdx := by ring
        nlinarith
      have hτt_lt :=
        (lt_div_iff₀ (hτt_pos lastIdx)).1 (lt_of_mul_lt_mul_right hstep2 hp_last_pos.le)
      have hw_lt : τ lastIdx + t lastIdx <
          (Aprev + p lastIdx / (τ lastIdx + t lastIdx))⁻¹ * (S + p lastIdx + Pprev) := by
        rw [← div_eq_inv_mul, lt_div_iff₀ hAtot_pos]; linarith
      refine ⟨hp_last_pos, ?_⟩
      simpa [mindFlayerTimeObj_apply, hA_split, hP_split, add_comm, add_assoc] using hw_lt
  refine ⟨⟨hm_lt_n, hkey⟩, fun i hi ↦ ?_⟩
  have hi' : i.1 < mindFlayerOptSize p τ t S := hi
  simp only [mindFlayerOptRealBatch_apply, hi', ↓reduceIte]
  have hle_last : i ≤ lastIdx := by rw [Fin.le_iff_val_le_val]; dsimp [lastIdx]; omega
  linarith [(one_lt_div (hτt_pos i)).2 ((hmono hle_last).trans_lt hkey.2)]

/-- The optimal integer allocation `B_i = ⌈b_i⌉` achieves effective batch size `S ≤ B_eff`. -/
theorem mindFlayerOptBatch_effBatch_ge {n : ℕ} {p τ t : Fin n → ℝ} {S : ℝ}
    (hn : 0 < n) (hp_nn : ∀ i : Fin n, 0 ≤ p i) (hp_ex : ∃ i : Fin n, 0 < p i)
    (hτt_pos : ∀ i : Fin n, 0 < τ i + t i) :
    S ≤ mindFlayerEffBatch (mindFlayerOptBatch p τ t S) p := by
  let mStar := mindFlayerOptSize p τ t S
  have hsum_le : ∑ i : Fin n, p i * mindFlayerOptRealBatch p τ t S i ≤
      mindFlayerEffBatch (mindFlayerOptBatch p τ t S) p :=
    (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (Nat.le_ceil _) (hp_nn i)).trans_eq rfl
  have hm_mem := mindFlayerOptSize_mem_valid τ t S hn hp_nn hp_ex
  rw [mindFlayerValidSizes_def, Finset.mem_filter] at hm_mem
  have hP_pos : 0 < ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < mStar), p j := hm_mem.2
  have hA_pos : 0 < ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < mStar), p j / (τ j + t j) := by
    have hpos_j : ∃ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < mStar), 0 < p j := by
      by_contra hnone; push Not at hnone
      have hz : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < mStar), p j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ le_antisymm (hnone j hj) (hp_nn j)
      linarith
    obtain ⟨j, hj, hjp⟩ := hpos_j
    exact Finset.sum_pos' (fun k _ ↦ div_nonneg (hp_nn k) (hτt_pos k).le)
      ⟨j, hj, div_pos hjp (hτt_pos j)⟩
  have hsum_real : ∑ i : Fin n, p i * mindFlayerOptRealBatch p τ t S i = S := by
    have hsplit : ∑ i : Fin n, p i * mindFlayerOptRealBatch p τ t S i =
        ∑ i ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < mStar),
          p i * (mindFlayerTimeObj p τ t S mStar / (τ i + t i) - 1) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ j.1 < mStar)]
      have hzero : ∑ i ∈ Finset.univ.filter (fun j : Fin n ↦ ¬j.1 < mStar),
          p i * mindFlayerOptRealBatch p τ t S i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have hnot : ¬i.1 < mindFlayerOptSize p τ t S := (Finset.mem_filter.1 hi).2
          simp only [mindFlayerOptRealBatch_apply, hnot, ↓reduceIte, mul_zero]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hlt : i.1 < mindFlayerOptSize p τ t S := (Finset.mem_filter.1 hi).2
      simp only [mindFlayerOptRealBatch_apply, hlt, ↓reduceIte]; rfl
    rw [hsplit]
    have hterm : ∀ i : Fin n, p i * (mindFlayerTimeObj p τ t S mStar / (τ i + t i) - 1) =
        mindFlayerTimeObj p τ t S mStar * (p i / (τ i + t i)) - p i := fun i ↦ by ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, mindFlayerTimeObj_apply]
    change (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < mStar), p j / (τ j + t j))⁻¹ *
        (S + ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < mStar), p j) *
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < mStar), p j / (τ j + t j) -
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < mStar), p j = S
    field_simp [hA_pos.ne']; ring
  linarith

/-- Per-round worst-case time bound `max_i (B_i * (τ_i + t_i)) ≤ t(m*)` for `B_i = ⌈b_i⌉`. -/
theorem mindFlayerOptBatch_roundTime_le {n : ℕ} {p τ t : Fin n → ℝ} {S : ℝ}
    (hn : 0 < n) (hp_nn : ∀ i : Fin n, 0 ≤ p i) (hp_ex : ∃ i : Fin n, 0 < p i)
    (hS : 0 < S) (hτt_pos : ∀ i : Fin n, 0 < τ i + t i)
    (hmono : ∀ ⦃i j : Fin n⦄, i ≤ j → τ i + t i ≤ τ j + t j) :
    Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun i ↦ (mindFlayerOptBatch p τ t S i : ℝ) * (τ i + t i)) ≤
      mindFlayerTimeObj p τ t S (mindFlayerOptSize p τ t S) := by
  let mStar := mindFlayerOptSize p τ t S
  obtain ⟨⟨hm_lt_n, _, hlt_last⟩, hb_pos⟩ :=
    mindFlayerOptRealBatch_pos hn hp_nn hp_ex hS hτt_pos hmono
  have hobj_pos : 0 < mindFlayerTimeObj p τ t S mStar :=
    (hτt_pos ⟨mStar - 1, hm_lt_n⟩).trans hlt_last
  refine Finset.sup'_le _ _ fun i _ ↦ ?_
  by_cases hi : i.1 < mStar
  · have hceil_le : (mindFlayerOptBatch p τ t S i : ℝ) ≤ mindFlayerOptRealBatch p τ t S i + 1 := by
      rw [mindFlayerOptBatch_apply]; exact (Nat.ceil_lt_add_one (hb_pos i hi).le).le
    have hi' : i.1 < mindFlayerOptSize p τ t S := hi
    refine (mul_le_mul_of_nonneg_right hceil_le (hτt_pos i).le).trans_eq ?_
    simp only [mindFlayerOptRealBatch_apply, hi', ↓reduceIte]; field_simp [(hτt_pos i).ne']; ring
  · have hi' : ¬i.1 < mindFlayerOptSize p τ t S := hi
    have hB0 : mindFlayerOptBatch p τ t S i = 0 := by
      simp only [mindFlayerOptBatch_apply, mindFlayerOptRealBatch_apply, hi', ↓reduceIte,
        Nat.ceil_zero]
    rw [hB0, Nat.cast_zero, zero_mul]; exact hobj_pos.le

/-- Optimal time complexity of `MindFlayer SGD`: sorting workers so
`0 < τ₀ + t₀ ≤ ⋯ ≤ τ_{n-1} + t_{n-1}`, letting `S = max 1 (σ² / ε)`, choosing `m*` minimizing
`t(m)` over valid prefix sizes, and setting `B_i = ⌈b_i⌉` yields:
1. positivity `0 < b_i` for all `i < m*`,
2. `S ≤ B_eff` and `1 ≤ B_eff`,
3. per-round bound `max_i (B_i (τ_i + t_i)) ≤ t(m*)`,
4. complexity inequality
   `max_i (B_i (τ_i + t_i)) * max 1 (σ² / (ε B_eff)) * (8 L Δ / ε) ≤ (8 Δ L / ε) * min_m ...`,
5. convergence to an `ε`-stationary point in `K = max 1 ⌈8 L Δ / ε⌉` iterations, and
6. uniform trajectory duration bound `mindFlayerTotalTime ≤ K * min_m ...`. -/
theorem theorem_mindflayer_time_complexity
    {E Ωg : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ωg]
    {n : ℕ} (hn : 0 < n) {ν : Measure Ωg} [IsProbabilityMeasure ν]
    {μTime : Fin n → Measure ℝ} [∀ i, IsProbabilityMeasure (μTime i)]
    {L fInf σSq ε : ℝ} {f : E → ℝ} {gradf : E → E} {g : E → Ωg → E}
    (hf : TauCeti.HasLipschitzGrad L f gradf) (hlow : ∀ x : E, fInf ≤ f x)
    (hUnbiased : IsUnbiasedVarianceBounded gradf g ν σSq)
    (hg_sm : StronglyMeasurable (Function.uncurry g))
    (hL : 0 < L) (hε : 0 < ε) (τ t : Fin n → ℝ)
    (hτt_pos : ∀ i : Fin n, 0 < τ i + t i)
    (hmono : ∀ ⦃i j : Fin n⦄, i ≤ j → τ i + t i ≤ τ j + t j)
    (hp_ex : ∃ i : Fin n, 0 < mindFlayerProb μTime t i) (x₀ : E) :
    let p := mindFlayerProb μTime t
    let S := max 1 (σSq / ε)
    let mStar := mindFlayerOptSize p τ t S
    let B := mindFlayerOptBatch p τ t S
    let pEff := mindFlayerEffBatch B p
    let hval := mindFlayerValidSizes_nonempty hn (mindFlayerProb_nonneg μTime t) hp_ex
    let minAvg := (mindFlayerValidSizes p).inf' hval (mindFlayerTimeAvgObj p τ t S)
    let K := max 1 (Nat.ceil (8 * L * initialGap f fInf x₀ / ε))
    (∀ i : Fin n, i.1 < mStar → 0 < mindFlayerOptRealBatch p τ t S i) ∧
      (S ≤ pEff ∧ 1 ≤ pEff) ∧
      (Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ (B i : ℝ) * (τ i + t i)) ≤
        mindFlayerTimeObj p τ t S mStar) ∧
      (Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ (B i : ℝ) * (τ i + t i)) *
          max 1 (σSq / (ε * pEff)) * (8 * L * initialGap f fInf x₀ / ε) ≤
        (8 * initialGap f fInf x₀ * L / ε) * minAvg) ∧
      ((K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
        ∫ ω : ℕ → MindFlayerSample B Ωg,
          ‖gradf (mindFlayerIterates (fun _ ↦ x₀) g t B pEff
            (mindFlayerStepSize L σSq pEff ε) (fun m ω ↦ ω m) k ω)‖ ^ 2
            ∂(Measure.infinitePi fun _ ↦ mindFlayerStepMeasure ν μTime B) ≤ ε) ∧
      (∀ ω : ℕ → MindFlayerSample B Ωg, mindFlayerTotalTime hn τ t B K ω ≤ (K : ℝ) * minAvg) := by
  intro p S mStar B pEff hval minAvg K
  have hp_nn : ∀ i : Fin n, 0 ≤ p i := mindFlayerProb_nonneg μTime t
  have hS_ge1 : 1 ≤ S := le_max_left 1 _
  have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one hS_ge1
  have hb_pos := (mindFlayerOptRealBatch_pos hn hp_nn hp_ex hS_pos hτt_pos hmono).2
  have hB_ge_S : S ≤ pEff := mindFlayerOptBatch_effBatch_ge hn hp_nn hp_ex hτt_pos
  have hpEff : 1 ≤ pEff := hS_ge1.trans hB_ge_S
  have hround_le :
      Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ (B i : ℝ) * (τ i + t i)) ≤
        mindFlayerTimeObj p τ t S mStar :=
    mindFlayerOptBatch_roundTime_le hn hp_nn hp_ex hS_pos hτt_pos hmono
  have hratio_le : σSq / (ε * pEff) ≤ 1 := by
    rw [← div_div, div_le_one (lt_of_lt_of_le zero_lt_one hpEff)]
    exact (le_max_right 1 (σSq / ε)).trans hB_ge_S
  have hmax_eq1 : max 1 (σSq / (ε * pEff)) = 1 := max_eq_left hratio_le
  have hmin_eq : mindFlayerTimeObj p τ t S mStar = minAvg := by
    refine le_antisymm (Finset.le_inf' hval (mindFlayerTimeAvgObj p τ t S) fun m hm ↦ ?_) ?_
    · rw [← mindFlayerTimeObj_eq_mindFlayerTimeAvgObj p τ t S
        (Finset.mem_Icc.1 (Finset.mem_filter.1 hm).1).1]
      exact mindFlayerOptSize_le τ t S hn hp_nn hp_ex hm
    · have hm_mem := mindFlayerOptSize_mem_valid τ t S hn hp_nn hp_ex
      rw [mindFlayerTimeObj_eq_mindFlayerTimeAvgObj p τ t S
        (Finset.mem_Icc.1 (Finset.mem_filter.1 hm_mem).1).1]
      exact Finset.inf'_le (mindFlayerTimeAvgObj p τ t S) hm_mem
  have hΔ : 0 ≤ initialGap f fInf x₀ := initialGap_nonneg hlow x₀
  have hcont_le :
      Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ (B i : ℝ) * (τ i + t i)) *
          max 1 (σSq / (ε * pEff)) * (8 * L * initialGap f fInf x₀ / ε) ≤
        (8 * initialGap f fInf x₀ * L / ε) * minAvg := by
    rw [hmax_eq1, mul_one, ← hmin_eq, show 8 * initialGap f fInf x₀ * L / ε =
      8 * L * initialGap f fInf x₀ / ε by ring, mul_comm (8 * L * initialGap f fInf x₀ / ε) _]
    exact mul_le_mul_of_nonneg_right hround_le (by positivity)
  have hlemma := lemma_mindflayer_time_complexity hn hf hlow hUnbiased hg_sm hL hε τ t B hpEff x₀
  dsimp only at hlemma
  rw [show max 1 (Nat.ceil (max 1 (σSq / (ε * pEff)) * (8 * L * initialGap f fInf x₀ / ε))) = K by
    simp only [K, hmax_eq1, one_mul]] at hlemma
  refine ⟨hb_pos, ⟨hB_ge_S, hpEff⟩, hround_le, hcont_le, hlemma.1, fun ω ↦ ?_⟩
  exact (hlemma.2 ω).trans
    (mul_le_mul_of_nonneg_left (hround_le.trans_eq hmin_eq) (Nat.cast_nonneg K))

/-- Deterministic zero-delay specialization of `mindFlayerTimeObj`: at `μTime i = Measure.dirac 0`
and `t = 0`, for `m ≤ n`, `mindFlayerTimeObj` recovers the deterministic Rennala prefix time
objective `(∑_{j < m} τ_j⁻¹)⁻¹ * (S + m)`. -/
theorem mindFlayerTimeObj_dirac_zero {n : ℕ} (τ : Fin n → ℝ) (S : ℝ) {m : ℕ} (hm : m ≤ n) :
    mindFlayerTimeObj (mindFlayerProb (fun _ : Fin n ↦ Measure.dirac 0) 0) τ 0 S m =
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < m), (τ j)⁻¹)⁻¹ * (S + (m : ℝ)) := by
  have hp : ∀ j : Fin n, mindFlayerProb (fun _ : Fin n ↦ Measure.dirac 0) 0 j = 1 :=
    (mindFlayerProb_dirac_zero (fun _ ↦ le_rfl) (fun _ ↦ 0)).1
  have hcard : (Finset.univ.filter (fun j : Fin n ↦ j.1 < m)).card = m := by
    calc (Finset.univ.filter (fun j : Fin n ↦ j.1 < m)).card
        = (Finset.univ : Finset (Fin m)).card :=
          (Finset.card_bij (fun (k : Fin m) _ ↦ (⟨k.1, k.isLt.trans_le hm⟩ : Fin n))
            (fun k _ ↦ by simp [k.isLt])
            (fun a _ b _ hab ↦ Fin.ext (by simpa using congrArg Fin.val hab))
            (fun j hj ↦ ⟨⟨j.1, (Finset.mem_filter.1 hj).2⟩, Finset.mem_univ _, rfl⟩)).symm
      _ = m := by simp
  rw [mindFlayerTimeObj_apply]
  simp only [Pi.zero_apply, add_zero, hp, one_div, Finset.sum_const, hcard, nsmul_eq_mul, mul_one]

/-- Exact ceiling-free wall-clock complexity for `MindFlayer SGD` with arbitrary `(B, t)`:
some iterate `k ≤ Nat.ceil Bound` satisfies `E[‖gradf (x^k)‖²] ≤ ε` and has trajectory duration
bounded directly by `max_i (B_i (τ_i + t_i)) * max 1 (σ² / (ε B_eff)) * (8 L Δ / ε)`. -/
theorem lemma_mindflayer_time_complexity_exact
    {E Ωg : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ωg]
    {n : ℕ} (hn : 0 < n) {ν : Measure Ωg} [IsProbabilityMeasure ν]
    {μTime : Fin n → Measure ℝ} [∀ i, IsProbabilityMeasure (μTime i)]
    {L fInf σSq ε : ℝ} {f : E → ℝ} {gradf : E → E} {g : E → Ωg → E}
    (hf : TauCeti.HasLipschitzGrad L f gradf) (hlow : ∀ x : E, fInf ≤ f x)
    (hUnbiased : IsUnbiasedVarianceBounded gradf g ν σSq)
    (hg_sm : StronglyMeasurable (Function.uncurry g))
    (hL : 0 < L) (hε : 0 < ε) (τ t : Fin n → ℝ)
    (hτt_nn : ∀ i : Fin n, 0 ≤ τ i + t i) (B : Fin n → ℕ)
    (hpEff : 1 ≤ mindFlayerEffBatch B (mindFlayerProb μTime t)) (x₀ : E) :
    let pEff := mindFlayerEffBatch B (mindFlayerProb μTime t)
    let Bound := max 1 (σSq / (ε * pEff)) * (8 * L * initialGap f fInf x₀ / ε)
    let K := Nat.ceil Bound
    ∃ k ≤ K,
      (∫ ω : ℕ → MindFlayerSample B Ωg,
        ‖gradf (mindFlayerIterates (fun _ ↦ x₀) g t B pEff
          (mindFlayerStepSize L σSq pEff ε) (fun m ω ↦ ω m) k ω)‖ ^ 2
          ∂(Measure.infinitePi fun _ ↦ mindFlayerStepMeasure ν μTime B) ≤ ε) ∧
      (∀ ω : ℕ → MindFlayerSample B Ωg,
        mindFlayerTotalTime hn τ t B k ω ≤
          Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ (B i : ℝ) * (τ i + t i)) *
            Bound) := by
  intro pEff Bound K
  have hΔ : 0 ≤ initialGap f fInf x₀ := initialGap_nonneg hlow x₀
  have hcap_nn : 0 ≤ Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      (fun i ↦ (B i : ℝ) * (τ i + t i)) :=
    Finset.le_sup'_of_le (f := fun i ↦ (B i : ℝ) * (τ i + t i))
      (Finset.mem_univ (⟨0, hn⟩ : Fin n)) (mul_nonneg (Nat.cast_nonneg _) (hτt_nn _))
  rcases eq_or_lt_of_le hΔ with hΔ0 | hΔpos
  · refine ⟨0, Nat.zero_le K, ?_, fun ω ↦ ?_⟩
    · have hgrad0 : ‖gradf x₀‖ ^ 2 ≤ 2 * L * initialGap f fInf x₀ := by
        simpa [initialGap_apply] using
          PaperLib.Optimization.HasLipschitzGrad.norm_grad_sq_le_two_mul_sub hf hlow x₀
      have hsq0 : ‖gradf x₀‖ ^ 2 = 0 :=
        le_antisymm (by rw [← hΔ0, mul_zero] at hgrad0; exact hgrad0) (sq_nonneg _)
      simp only [mindFlayerIterates_zero, hsq0, integral_zero]
      exact hε.le
    · rw [mindFlayerTotalTime_zero]
      have hBound_nn : 0 ≤ Bound :=
        mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (by positivity)
      exact mul_nonneg hcap_nn hBound_nn
  · have hBound_pos : 0 < Bound :=
      mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (by positivity)
    have hK1 : 1 ≤ K := Nat.ceil_pos.2 hBound_pos
    have hK_le : Bound ≤ K := Nat.le_ceil Bound
    have havg := theorem_mindflayer_convergence hf hlow hUnbiased hg_sm hL hε t B hpEff x₀ hK1 hK_le
    let r : ℕ → ℝ := fun k ↦ ∫ ω : ℕ → MindFlayerSample B Ωg,
      ‖gradf (mindFlayerIterates (fun _ ↦ x₀) g t B pEff
        (mindFlayerStepSize L σSq pEff ε) (fun m ω ↦ ω m) k ω)‖ ^ 2
        ∂(Measure.infinitePi fun _ ↦ mindFlayerStepMeasure ν μTime B)
    change (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, r k ≤ ε at havg
    have hex : ∃ k < K, r k ≤ ε := by
      by_contra hnone
      push Not at hnone
      have hK_pos : (0 : ℝ) < K := Nat.cast_pos.2 (by omega)
      have hsum_gt : (K : ℝ) * ε < ∑ k ∈ Finset.range K, r k := by
        calc (K : ℝ) * ε
            = ∑ _k ∈ Finset.range K, ε := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ < ∑ k ∈ Finset.range K, r k :=
                Finset.sum_lt_sum (fun k hk ↦ (hnone k (Finset.mem_range.1 hk)).le)
                  ⟨0, Finset.mem_range.2 (by omega), hnone 0 (by omega)⟩
      have hmul := mul_le_mul_of_nonneg_left havg hK_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hK_pos.ne', one_mul] at hmul
      linarith
    obtain ⟨k, hkK, hrk⟩ := hex
    have hk_le_bound : (k : ℝ) ≤ Bound := (Nat.lt_ceil.1 hkK).le
    refine ⟨k, hkK.le, hrk, fun ω ↦ ?_⟩
    exact (mindFlayerTotalTime_le hn τ t B k ω).trans
      ((mul_comm (k : ℝ) _).trans_le (mul_le_mul_of_nonneg_left hk_le_bound hcap_nn))

/-- Exact ceiling-free optimal time complexity of `MindFlayer SGD`: with `B_i = ⌈b_i⌉`, some iterate
`k ≤ Nat.ceil (8 * L * Δ / ε)` reaches `E[‖gradf (x^k)‖²] ≤ ε` within wall-clock time at most
`(8 * Δ * L / ε) * minAvg` on every sample trajectory (matching `paper.tex:624` verbatim). -/
theorem theorem_mindflayer_time_complexity_exact
    {E Ωg : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ωg]
    {n : ℕ} (hn : 0 < n) {ν : Measure Ωg} [IsProbabilityMeasure ν]
    {μTime : Fin n → Measure ℝ} [∀ i, IsProbabilityMeasure (μTime i)]
    {L fInf σSq ε : ℝ} {f : E → ℝ} {gradf : E → E} {g : E → Ωg → E}
    (hf : TauCeti.HasLipschitzGrad L f gradf) (hlow : ∀ x : E, fInf ≤ f x)
    (hUnbiased : IsUnbiasedVarianceBounded gradf g ν σSq)
    (hg_sm : StronglyMeasurable (Function.uncurry g))
    (hL : 0 < L) (hε : 0 < ε) (τ t : Fin n → ℝ)
    (hτt_pos : ∀ i : Fin n, 0 < τ i + t i)
    (hmono : ∀ ⦃i j : Fin n⦄, i ≤ j → τ i + t i ≤ τ j + t j)
    (hp_ex : ∃ i : Fin n, 0 < mindFlayerProb μTime t i) (x₀ : E) :
    let p := mindFlayerProb μTime t
    let S := max 1 (σSq / ε)
    let B := mindFlayerOptBatch p τ t S
    let pEff := mindFlayerEffBatch B p
    let hval := mindFlayerValidSizes_nonempty hn (mindFlayerProb_nonneg μTime t) hp_ex
    let minAvg := (mindFlayerValidSizes p).inf' hval (mindFlayerTimeAvgObj p τ t S)
    let K := Nat.ceil (8 * L * initialGap f fInf x₀ / ε)
    ∃ k ≤ K,
      (∫ ω : ℕ → MindFlayerSample B Ωg,
        ‖gradf (mindFlayerIterates (fun _ ↦ x₀) g t B pEff
          (mindFlayerStepSize L σSq pEff ε) (fun m ω ↦ ω m) k ω)‖ ^ 2
          ∂(Measure.infinitePi fun _ ↦ mindFlayerStepMeasure ν μTime B) ≤ ε) ∧
      (∀ ω : ℕ → MindFlayerSample B Ωg,
        mindFlayerTotalTime hn τ t B k ω ≤ (8 * initialGap f fInf x₀ * L / ε) * minAvg) := by
  intro p S B pEff hval minAvg K
  have hmain := theorem_mindflayer_time_complexity hn hf hlow hUnbiased hg_sm hL hε τ t
    hτt_pos hmono hp_ex x₀
  dsimp only at hmain
  rcases hmain with ⟨_, ⟨hB_ge_S, hpEff⟩, _, hcont_le, _, _⟩
  have hratio_le : σSq / (ε * pEff) ≤ 1 := by
    rw [← div_div, div_le_one (lt_of_lt_of_le zero_lt_one hpEff)]
    exact (le_max_right 1 (σSq / ε)).trans hB_ge_S
  have hmax_eq1 : max 1 (σSq / (ε * pEff)) = 1 := max_eq_left hratio_le
  obtain ⟨k, hkK, hconv, htime⟩ := lemma_mindflayer_time_complexity_exact hn hf hlow hUnbiased
    hg_sm hL hε τ t (fun i ↦ (hτt_pos i).le) B hpEff x₀
  rw [hmax_eq1, one_mul] at hkK
  exact ⟨k, hkK, hconv, fun ω ↦ (htime ω).trans ((mul_assoc _ _ _).symm.trans_le hcont_le)⟩

end MindFlayerTimeComplexity

end Papers.arxiv_2410_04285

end
