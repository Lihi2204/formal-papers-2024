module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenia Franco, Juan J. L. Velázquez, "A
   stochastic version of the Hopfield-Ninio kinetic proofreading model", arXiv:2405.10580,
   https://arxiv.org/abs/2405.10580v1, DOI: https://doi.org/10.1137/24m1664861. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2405_10580.SingleTrial

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import TauCeti.Probability.Density

/-!
# Single-Trial Energy Consumption Measures for Kinetic Proofreading

This module formalizes Section 6.1 and Appendix A.1 of Eugenia Franco and Juan J. L. Velázquez,
"A stochastic version of the Hopfield-Ninio kinetic proofreading model" (`arXiv:2405.10580`,
DOI `10.1137/24m1664861`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

1. **Single-trial ATP consumption ODE and distribution (Sec 6.1)**: characterization of the
   ATP-consumption ODEs, uniqueness, long-time limits `m_k(∞)`, and the single-trial
   probability measure on `ℕ`.
2. **Single-trial scaling limit (Theorem 6.2, App A.1)**: convergence in distribution of
   `k / N` under `τ = N x` to the mixed exponential-Dirac limit `μ`, proved via explicit
   characteristic functions and Lévy's continuity theorem.

## Main declarations

* `Papers.arxiv_2405_10580.IsAtpConsumptionOdeSol`,
  `Papers.arxiv_2405_10580.atpConsState`,
  `Papers.arxiv_2405_10580.isAtpConsumptionOdeSol_atpConsState`,
  `Papers.arxiv_2405_10580.eq_atpConsState_of_isAtpConsumptionOdeSol`: single-trial ATP
  consumption ODE system, explicit integral solution, and uniqueness.
* `Papers.arxiv_2405_10580.atpStepProb`,
  `Papers.arxiv_2405_10580.sum_atpStepProb_eq_one`,
  `Papers.arxiv_2405_10580.tendsto_atpConsState_eq_atpStepProb`: explicit `m_k(∞)` formula,
  normalization, and `t → ∞` convergence from the ODE solution.
* `Papers.arxiv_2405_10580.singleTrialAtpMeasure`,
  `Papers.arxiv_2405_10580.singleTrialAtpScaledMeasure`,
  `Papers.arxiv_2405_10580.singleTrialAtpScaledMeasure_support`,
  `Papers.arxiv_2405_10580.singleTrialAtpLimitDensity`,
  `Papers.arxiv_2405_10580.singleTrialAtpLimitMeasure`,
  `Papers.arxiv_2405_10580.tendsto_singleTrialAtpScaledProbMeasure`,
  `Papers.arxiv_2405_10580.tendstoInDistribution_singleTrialAtpScaled`: single-trial ATP
  measures, characteristic functions, and weak convergence (`M = 1`).

## Source correspondence

Compiled source: `arXiv:2405.10580` (`main.tex`):
* `\label{ODE consumption of ATP}`: `IsAtpConsumptionOdeSol`,
  `isAtpConsumptionOdeSol_atpConsState`, `eq_atpConsState_of_isAtpConsumptionOdeSol`.
* `\label{m_k}` (Lemma 6.1): `atpStepProb`, `tendsto_atpConsState_eq_atpStepProb`.
* `\label{thm: energy cons M=1}` (Theorem 6.2 & App A.1):
  `charFun_singleTrialAtpScaledMeasure`, `charFun_singleTrialAtpLimitMeasure`,
  `tendsto_singleTrialAtpScaledProbMeasure`, `tendstoInDistribution_singleTrialAtpScaled`.
-/

@[expose] public section

namespace Papers.arxiv_2405_10580

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology ENNReal MeasureTheory

/-! ### Private ODE and finite-sum Dirac measure helpers -/

private lemma eq_of_hasDerivAt_same {f g f' : ℝ → ℝ} (h0 : f 0 = g 0)
    (hf : ∀ t, HasDerivAt f (f' t) t) (hg : ∀ t, HasDerivAt g (f' t) t) : ∀ t, f t = g t := by
  have hsub : ∀ t, HasDerivAt (fun s ↦ f s - g s) 0 t := fun t ↦ by
    have h := (hf t).sub (hg t)
    rw [sub_self] at h
    exact h
  have hconst : ∀ t, f t - g t = f 0 - g 0 := fun t ↦
    is_const_of_deriv_eq_zero (fun s ↦ (hsub s).differentiableAt)
      (fun s ↦ (hsub s).deriv) t 0
  intro t
  linarith [hconst t]

private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [Finset.sum_insert hi, ih]

private lemma isFiniteMeasure_finset_sum_smul_dirac {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (w : ι → ℝ) (p : ι → α) :
    IsFiniteMeasure (∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac (p i)) := by
  refine ⟨?_⟩
  rw [finset_sum_measure_apply]
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
  exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top

private lemma integral_finset_sum_smul_dirac {α ι F : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (s : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (p : ι → α) (f : α → F) :
    ∫ x, f x ∂(∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac (p i)) =
      ∑ i ∈ s, w i • f (p i) := by
  rw [integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw i hi)]
  · intro i _
    exact (integrable_dirac (f := f) (a := p i) eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top

/-! ### Section 6.1: Single-Trial ATP Consumption ODE & Lemma 6.1 -/

/-- Predicate characterizing solutions `m : ℝ → Fin (N + 1) → ℝ` of the single-trial ATP
consumption ODE system `\eqref{ODE consumption of ATP}` with `N` phosphorylation steps and
unbinding time `τ`:
* initial conditions `m_k(0) = 0` for all `k ∈ {0, ..., N}`;
* `m_k'(t) = τ⁻¹ * n_{k+1}(t)` for `k ∈ {0, ..., N - 1}`;
* terminal state `m_N(t) = R(t)`. -/
def IsAtpConsumptionOdeSol (N : ℕ) (τ : ℝ) (m : ℝ → Fin (N + 1) → ℝ) : Prop :=
  (∀ k : Fin (N + 1), m 0 k = 0) ∧
  (∀ t (k : Fin N),
    HasDerivAt (fun s ↦ m s k.castSucc) (τ⁻¹ * constantRateKprState τ k.1 t) t) ∧
  (∀ t, m t (Fin.last N) = constantRateKprResponse N τ t)

/-- Characterization lemma unfolding `IsAtpConsumptionOdeSol`. -/
theorem isAtpConsumptionOdeSol_iff (N : ℕ) (τ : ℝ) (m : ℝ → Fin (N + 1) → ℝ) :
    IsAtpConsumptionOdeSol N τ m ↔
      (∀ k : Fin (N + 1), m 0 k = 0) ∧
      (∀ t (k : Fin N),
        HasDerivAt (fun s ↦ m s k.castSucc) (τ⁻¹ * constantRateKprState τ k.1 t) t) ∧
      (∀ t, m t (Fin.last N) = constantRateKprResponse N τ t) := Iff.rfl

/-- Explicit solution `m_k(t)` of the single-trial ATP consumption ODE system:
`∫ s in 0..t, τ⁻¹ * n_{k+1}(s)` for `k < N`, `R(t)` for `k = N`, and `0` for `k > N`. -/
noncomputable def atpConsState (N : ℕ) (τ : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  if k < N then ∫ s in (0 : ℝ)..t, τ⁻¹ * constantRateKprState τ k s
  else if k = N then constantRateKprResponse N τ t
  else 0

/-- Definitional unfolding of `atpConsState`. -/
theorem atpConsState_def (N : ℕ) (τ : ℝ) (k : ℕ) (t : ℝ) :
    atpConsState N τ k t =
      if k < N then ∫ s in (0 : ℝ)..t, τ⁻¹ * constantRateKprState τ k s
      else if k = N then constantRateKprResponse N τ t
      else 0 := rfl

/-- At `t = 0`, every component `atpConsState N τ k 0` vanishes. -/
@[simp, grind =]
theorem atpConsState_zero (N : ℕ) (τ : ℝ) (k : ℕ) : atpConsState N τ k 0 = 0 := by
  rw [atpConsState_def]
  split_ifs <;> simp

/-- `atpConsState` solves the single-trial ATP consumption ODE system
`\eqref{ODE consumption of ATP}`. -/
theorem isAtpConsumptionOdeSol_atpConsState (N : ℕ) (τ : ℝ) :
    IsAtpConsumptionOdeSol N τ (fun t k ↦ atpConsState N τ k.1 t) := by
  refine ⟨fun k ↦ atpConsState_zero N τ k.1, fun t k ↦ ?_, fun t ↦ ?_⟩
  · have hfun : (fun s ↦ atpConsState N τ k.castSucc.1 s) =
        fun s ↦ ∫ u in (0 : ℝ)..s, τ⁻¹ * constantRateKprState τ k.1 u := by
      ext s
      simp [atpConsState_def, k.2]
    rw [hfun]
    have hcont : Continuous (fun u ↦ τ⁻¹ * constantRateKprState τ k.1 u) :=
      continuous_const.mul (continuous_constantRateKprState τ k.1)
    exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
      hcont.stronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt
  · simp [atpConsState_def]

/-- Uniqueness for `IsAtpConsumptionOdeSol`: every solution agrees pointwise with
`atpConsState`. -/
theorem eq_atpConsState_of_isAtpConsumptionOdeSol {N : ℕ} {τ : ℝ} {m : ℝ → Fin (N + 1) → ℝ}
    (hsol : IsAtpConsumptionOdeSol N τ m) (t : ℝ) (k : Fin (N + 1)) :
    m t k = atpConsState N τ k.1 t := by
  have href := isAtpConsumptionOdeSol_atpConsState N τ
  refine Fin.lastCases ?_ ?_ k
  · have h := href.2.2 t
    dsimp only at h
    rw [hsol.2.2 t, h]
  · intro j
    exact eq_of_hasDerivAt_same (by rw [hsol.1 j.castSucc, href.1 j.castSucc])
      (fun s ↦ hsol.2.1 s j) (fun s ↦ href.2.1 s j) t

/-- Limiting probability `m_k(∞)` (`\eqref{m_k}`) of consuming `k` ATP molecules in one KPR
trial with `N` steps and unbinding time `τ`:
`(1 + τ)⁻¹ * (τ / (1 + τ)) ^ k` for `k < N`, `(τ / (1 + τ)) ^ N` for `k = N`, and `0` for
`k > N`. -/
noncomputable def atpStepProb (τ : ℝ) (N k : ℕ) : ℝ :=
  if k < N then (1 + τ)⁻¹ * (τ / (1 + τ)) ^ k
  else if k = N then (τ / (1 + τ)) ^ N
  else 0

/-- Definitional unfolding of `atpStepProb`. -/
theorem atpStepProb_def (τ : ℝ) (N k : ℕ) :
    atpStepProb τ N k =
      if k < N then (1 + τ)⁻¹ * (τ / (1 + τ)) ^ k
      else if k = N then (τ / (1 + τ)) ^ N
      else 0 := rfl

/-- Explicit value of `atpStepProb` for `k < N`. -/
theorem atpStepProb_of_lt (τ : ℝ) {N k : ℕ} (hk : k < N) :
    atpStepProb τ N k = (1 + τ)⁻¹ * (τ / (1 + τ)) ^ k := by
  simp [atpStepProb_def, hk]

/-- Explicit value of `atpStepProb` at `k = N`. -/
@[simp, grind =]
theorem atpStepProb_self (τ : ℝ) (N : ℕ) :
    atpStepProb τ N N = (τ / (1 + τ)) ^ N := by
  simp [atpStepProb_def]

/-- Vanishing of `atpStepProb` beyond `N`: `atpStepProb τ N k = 0` when `N < k`. -/
@[simp, grind =]
theorem atpStepProb_of_gt (τ : ℝ) {N k : ℕ} (hk : N < k) : atpStepProb τ N k = 0 := by
  simp [atpStepProb_def, not_lt.mpr hk.le, Nat.ne_of_gt hk]

/-- Nonnegativity of `atpStepProb τ N k` whenever `0 ≤ τ`. -/
theorem atpStepProb_nonneg {τ : ℝ} (hτ : 0 ≤ τ) (N k : ℕ) : 0 ≤ atpStepProb τ N k := by
  rw [atpStepProb_def]
  split_ifs <;> positivity

/-- Strict positivity of `atpStepProb τ N k` for `k ≤ N` whenever `0 < τ`. -/
theorem atpStepProb_pos {τ : ℝ} (hτ : 0 < τ) {N k : ℕ} (hk : k ≤ N) :
    0 < atpStepProb τ N k := by
  rw [atpStepProb_def]
  rcases lt_or_eq_of_le hk with hlt | rfl
  · simp only [hlt, ↓reduceIte]; positivity
  · simp only [lt_self_iff_false, ↓reduceIte]; positivity

/-- Normalization of the single-trial ATP probabilities:
`∑ k ∈ Finset.range (N + 1), m_k(∞) = 1` for every `τ ≥ 0` and `N : ℕ`. -/
theorem sum_atpStepProb_eq_one {τ : ℝ} (hτ : 0 ≤ τ) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), atpStepProb τ N k = 1 := by
  have h1τ : 1 + τ ≠ 0 := by linarith
  have hrel : (1 + τ)⁻¹ = 1 - τ / (1 + τ) := by field_simp [h1τ]; ring
  induction N with
  | zero => simp
  | @succ N ih =>
    rw [Finset.sum_range_succ, atpStepProb_self]
    have hsplit : ∑ k ∈ Finset.range (N + 1), atpStepProb τ (N + 1) k =
        ∑ k ∈ Finset.range N, atpStepProb τ N k + atpStepProb τ (N + 1) N := by
      rw [Finset.sum_range_succ]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k hk ↦ ?_) rfl
      have hkN : k < N := Finset.mem_range.mp hk
      rw [atpStepProb_of_lt τ (Nat.lt_succ_of_lt hkN), atpStepProb_of_lt τ hkN]
    have hprev : ∑ k ∈ Finset.range N, atpStepProb τ N k = 1 - (τ / (1 + τ)) ^ N := by
      have h := ih
      rw [Finset.sum_range_succ, atpStepProb_self] at h
      linarith
    rw [hsplit, hprev, atpStepProb_of_lt τ (Nat.lt_succ_self N), hrel, pow_succ]
    ring

/-- **Lemma 6.1**: for `τ > 0` and `N ≥ 1`, the solution `m_k(t)` of the
single-trial ATP consumption ODEs converges as `t → ∞` to `atpStepProb τ N k` for all `k`. -/
theorem tendsto_atpConsState_eq_atpStepProb {N : ℕ} (hN : 1 ≤ N) {τ : ℝ} (hτ : 0 < τ) (k : ℕ) :
    Tendsto (atpConsState N τ k) atTop (𝓝 (atpStepProb τ N k)) := by
  have h1τ : 1 + τ ≠ 0 := by linarith
  rcases lt_trichotomy k N with hk | hEq | hk
  · have hcongr : atpConsState N τ k =
        fun t ↦ ∫ s in (0 : ℝ)..t, τ⁻¹ * constantRateKprState τ k s := by
      ext t; simp [atpConsState_def, hk]
    have hint : IntegrableOn (fun s ↦ τ⁻¹ * constantRateKprState τ k s) (Set.Ioi 0) :=
      (integrableOn_Ioi_constantRateKprState_last (N := k + 1) (Nat.succ_pos k) hτ).const_mul τ⁻¹
    have hlim := intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
    have heval :
        ∫ s in Set.Ioi (0 : ℝ), τ⁻¹ * constantRateKprState τ k s = atpStepProb τ N k := by
      have hI := integral_Ioi_constantRateKprState_last_eq_singleTrialProb (N := k + 1)
        (Nat.succ_pos k) hτ
      simp only [Nat.add_sub_cancel] at hI
      rw [integral_const_mul, hI, singleTrialProb_def, pow_succ', atpStepProb_of_lt τ hk]
      field_simp [hτ.ne', h1τ]
    simpa [hcongr, heval] using hlim
  · have hcongr : atpConsState N τ k = constantRateKprResponse N τ := by
      ext t; simp [atpConsState_def, hEq]
    rw [hcongr, hEq, atpStepProb_self, ← singleTrialProb_def]
    exact tendsto_constantRateKprResponse_eq_singleTrialProb hN hτ
  · have hcongr : atpConsState N τ k = fun _ ↦ (0 : ℝ) := by
      ext t; simp [atpConsState_def, not_lt.mpr hk.le, Nat.ne_of_gt hk]
    rw [hcongr, atpStepProb_of_gt τ hk]
    exact tendsto_const_nhds

/-! ### Section 6.1 & Appendix A.1: Single-Trial Energy Measure & Theorem 6.2 (`M = 1`) -/

/-- Discrete probability measure on `ℕ` assigning mass `atpStepProb τ N k` (`m_k(∞)`) to `k` for
`0 ≤ k ≤ N`. -/
noncomputable def singleTrialAtpMeasure (τ : ℝ) (N : ℕ) : Measure ℕ :=
  ∑ k ∈ Finset.range (N + 1), ENNReal.ofReal (atpStepProb τ N k) • Measure.dirac k

/-- Definitional unfolding of `singleTrialAtpMeasure`. -/
theorem singleTrialAtpMeasure_def (τ : ℝ) (N : ℕ) :
    singleTrialAtpMeasure τ N =
      ∑ k ∈ Finset.range (N + 1), ENNReal.ofReal (atpStepProb τ N k) • Measure.dirac k := rfl

/-- Mass of `{k}` under `singleTrialAtpMeasure τ N`. -/
@[simp]
theorem singleTrialAtpMeasure_apply_singleton (τ : ℝ) (N k : ℕ) :
    singleTrialAtpMeasure τ N {k} = ENNReal.ofReal (atpStepProb τ N k) := by
  rw [singleTrialAtpMeasure_def, finset_sum_measure_apply]
  simp only [smul_apply, Measure.dirac_apply' _ (measurableSet_singleton k),
    Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  by_cases hk : k ∈ Finset.range (N + 1)
  · rw [Finset.sum_eq_single k (fun j _ hne ↦ by simp [hne]) (fun h ↦ absurd hk h)]
    simp
  · have hz : ∀ j ∈ Finset.range (N + 1),
        (if j = k then ENNReal.ofReal (atpStepProb τ N j) else 0) = 0 := fun j hj ↦ by
      have hne : j ≠ k := fun heq ↦ hk (heq ▸ hj)
      simp [hne]
    rw [Finset.sum_eq_zero hz,
      atpStepProb_of_gt τ (by simpa [Finset.mem_range, Nat.lt_succ_iff] using hk),
      ENNReal.ofReal_zero]

/-- `singleTrialAtpMeasure τ N` is a finite measure for every `τ : ℝ` and `N : ℕ`. -/
instance isFiniteMeasure_singleTrialAtpMeasure (τ : ℝ) (N : ℕ) :
    IsFiniteMeasure (singleTrialAtpMeasure τ N) :=
  isFiniteMeasure_finset_sum_smul_dirac _ _ _

/-- `singleTrialAtpMeasure τ N` is a probability measure whenever `0 ≤ τ`. -/
theorem isProbabilityMeasure_singleTrialAtpMeasure {τ : ℝ} (hτ : 0 ≤ τ) (N : ℕ) :
    IsProbabilityMeasure (singleTrialAtpMeasure τ N) where
  measure_univ := by
    rw [singleTrialAtpMeasure_def, finset_sum_measure_apply]
    simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ atpStepProb_nonneg hτ N k,
      sum_atpStepProb_eq_one hτ N, ENNReal.ofReal_one]

/-- Typeclass instance for `IsProbabilityMeasure (singleTrialAtpMeasure τ N)` under
`Fact (0 ≤ τ)`. -/
instance instIsProbabilityMeasureSingleTrialAtpMeasure (τ : ℝ) [Fact (0 ≤ τ)] (N : ℕ) :
    IsProbabilityMeasure (singleTrialAtpMeasure τ N) :=
  isProbabilityMeasure_singleTrialAtpMeasure Fact.out N

/-- Rescaled single-trial ATP measure `μ_N` on `ℝ` obtained by pushing
`singleTrialAtpMeasure (N * x) N` forward along `k ↦ k / N`. -/
noncomputable def singleTrialAtpScaledMeasure (x : ℝ) (N : ℕ) : Measure ℝ :=
  (singleTrialAtpMeasure ((N : ℝ) * x) N).map (fun k : ℕ ↦ (k : ℝ) / N)

/-- Definitional unfolding of `singleTrialAtpScaledMeasure`. -/
theorem singleTrialAtpScaledMeasure_def (x : ℝ) (N : ℕ) :
    singleTrialAtpScaledMeasure x N =
      (singleTrialAtpMeasure ((N : ℝ) * x) N).map (fun k : ℕ ↦ (k : ℝ) / N) := rfl

/-- `singleTrialAtpScaledMeasure x N` is a finite measure for all `x : ℝ` and `N : ℕ`. -/
instance isFiniteMeasure_singleTrialAtpScaledMeasure (x : ℝ) (N : ℕ) :
    IsFiniteMeasure (singleTrialAtpScaledMeasure x N) := by
  rw [singleTrialAtpScaledMeasure_def]
  infer_instance

/-- `singleTrialAtpScaledMeasure x N` is a probability measure whenever `0 ≤ x`. -/
theorem isProbabilityMeasure_singleTrialAtpScaledMeasure {x : ℝ} (hx : 0 ≤ x) (N : ℕ) :
    IsProbabilityMeasure (singleTrialAtpScaledMeasure x N) := by
  have hτ : 0 ≤ (N : ℝ) * x := mul_nonneg (Nat.cast_nonneg N) hx
  have := isProbabilityMeasure_singleTrialAtpMeasure hτ N
  rw [singleTrialAtpScaledMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr
    inferInstance

/-- Typeclass instance for `IsProbabilityMeasure (singleTrialAtpScaledMeasure x N)` under
`Fact (0 ≤ x)`. -/
instance instIsProbabilityMeasureSingleTrialAtpScaledMeasure (x : ℝ) [Fact (0 ≤ x)] (N : ℕ) :
    IsProbabilityMeasure (singleTrialAtpScaledMeasure x N) :=
  isProbabilityMeasure_singleTrialAtpScaledMeasure Fact.out N

/-- Safe totalized `ProbabilityMeasure ℝ` version of `singleTrialAtpScaledMeasure`, defaulting to
`Measure.dirac 0` when `x < 0`. -/
noncomputable def singleTrialAtpScaledProbMeasure (x : ℝ) (N : ℕ) : ProbabilityMeasure ℝ :=
  if hx : 0 ≤ x then
    have := isProbabilityMeasure_singleTrialAtpScaledMeasure hx N
    ⟨singleTrialAtpScaledMeasure x N, inferInstance⟩
  else ⟨Measure.dirac 0, inferInstance⟩

/-- Underlying measure of `singleTrialAtpScaledProbMeasure x N` when `0 ≤ x`. -/
@[simp]
theorem coe_singleTrialAtpScaledProbMeasure {x : ℝ} (hx : 0 ≤ x) (N : ℕ) :
    (singleTrialAtpScaledProbMeasure x N : Measure ℝ) = singleTrialAtpScaledMeasure x N := by
  simp [singleTrialAtpScaledProbMeasure, hx]

/-- `singleTrialAtpScaledMeasure x N` is supported on `[0, 1]` whenever `0 ≤ x`. -/
theorem singleTrialAtpScaledMeasure_support {x : ℝ} (hx : 0 ≤ x) (N : ℕ) :
    singleTrialAtpScaledMeasure x N (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
  have := isProbabilityMeasure_singleTrialAtpScaledMeasure hx N
  rw [measure_compl measurableSet_Icc (measure_ne_top _ _), measure_univ]
  have h1 : singleTrialAtpScaledMeasure x N (Set.Icc (0 : ℝ) 1) = 1 := by
    rw [singleTrialAtpScaledMeasure_def,
      Measure.map_apply (measurable_of_countable _) measurableSet_Icc,
      singleTrialAtpMeasure_def, finset_sum_measure_apply]
    have hsum :
        (∑ k ∈ Finset.range (N + 1),
          (ENNReal.ofReal (atpStepProb ((N : ℝ) * x) N k) • Measure.dirac k)
            ((fun k : ℕ ↦ (k : ℝ) / N) ⁻¹' Set.Icc (0 : ℝ) 1)) =
        ∑ k ∈ Finset.range (N + 1), ENNReal.ofReal (atpStepProb ((N : ℝ) * x) N k) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_mem : (k : ℝ) / N ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by positivity, div_le_one_of_le₀
          (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) (Nat.cast_nonneg N)⟩
      simp [hk_mem]
    rw [hsum, ← ENNReal.ofReal_sum_of_nonneg fun k _ ↦
        atpStepProb_nonneg (mul_nonneg (Nat.cast_nonneg N) hx) N k,
      sum_atpStepProb_eq_one (mul_nonneg (Nat.cast_nonneg N) hx) N, ENNReal.ofReal_one]
  rw [h1, tsub_self]

/-- Continuous density part `x⁻¹ * exp (-ℓ / x) * 1_{[0, 1)}(ℓ)` of the single-trial limit
measure `\eqref{eq:mixed density M=1}`. -/
noncomputable def singleTrialAtpLimitDensity (x ℓ : ℝ) : ℝ :=
  if ℓ ∈ Set.Ico 0 1 then x⁻¹ * Real.exp (-ℓ / x) else 0

/-- Definitional unfolding of `singleTrialAtpLimitDensity`. -/
theorem singleTrialAtpLimitDensity_def (x ℓ : ℝ) :
    singleTrialAtpLimitDensity x ℓ =
      if ℓ ∈ Set.Ico 0 1 then x⁻¹ * Real.exp (-ℓ / x) else 0 := rfl

/-- Nonnegativity of `singleTrialAtpLimitDensity x ℓ` when `0 ≤ x`. -/
theorem singleTrialAtpLimitDensity_nonneg {x : ℝ} (hx : 0 ≤ x) (ℓ : ℝ) :
    0 ≤ singleTrialAtpLimitDensity x ℓ := by
  rw [singleTrialAtpLimitDensity_def]
  split_ifs <;> positivity

/-- Measurability of `singleTrialAtpLimitDensity x`. -/
@[fun_prop]
theorem measurable_singleTrialAtpLimitDensity (x : ℝ) :
    Measurable (singleTrialAtpLimitDensity x) := by
  unfold singleTrialAtpLimitDensity
  exact Measurable.ite measurableSet_Ico
    (measurable_const.mul ((measurable_id.neg.div_const x).exp)) measurable_const

/-- Limiting single-trial scaled energy measure `μ` (`\eqref{eq:mixed density M=1}`) consisting
of an exponential density on `[0, 1)` and a point mass `exp (-1 / x)` at `1`. -/
noncomputable def singleTrialAtpLimitMeasure (x : ℝ) : Measure ℝ :=
  ENNReal.ofReal (Real.exp (-x⁻¹)) • Measure.dirac 1 +
    volume.withDensity (fun ℓ ↦ ENNReal.ofReal (singleTrialAtpLimitDensity x ℓ))

/-- Definitional unfolding of `singleTrialAtpLimitMeasure`. -/
theorem singleTrialAtpLimitMeasure_def (x : ℝ) :
    singleTrialAtpLimitMeasure x =
      ENNReal.ofReal (Real.exp (-x⁻¹)) • Measure.dirac 1 +
        volume.withDensity (fun ℓ ↦ ENNReal.ofReal (singleTrialAtpLimitDensity x ℓ)) := rfl

private lemma integrable_singleTrialAtpLimitDensity (x : ℝ) :
    Integrable (singleTrialAtpLimitDensity x) volume := by
  have hcont : ContinuousOn (fun ℓ : ℝ ↦ x⁻¹ * Real.exp (-ℓ / x)) (Set.Icc 0 1) :=
    Continuous.continuousOn (by fun_prop)
  have hint : IntegrableOn (fun ℓ : ℝ ↦ x⁻¹ * Real.exp (-ℓ / x)) (Set.Ico 0 1) :=
    hcont.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
  have hcongr : singleTrialAtpLimitDensity x =
      (Set.Ico 0 1).indicator (fun ℓ : ℝ ↦ x⁻¹ * Real.exp (-ℓ / x)) := by
    ext ℓ; simp [singleTrialAtpLimitDensity_def, Set.indicator_apply]
  rw [hcongr]
  exact (integrable_indicator_iff measurableSet_Ico).mpr hint

private lemma integral_singleTrialAtpLimitDensity (x : ℝ) :
    ∫ ℓ, singleTrialAtpLimitDensity x ℓ = 1 - Real.exp (-x⁻¹) := by
  have hcompl : ∀ ℓ ∉ Set.Ico (0 : ℝ) 1, singleTrialAtpLimitDensity x ℓ = 0 := fun ℓ hℓ ↦ by
    simp [singleTrialAtpLimitDensity_def, hℓ]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
    setIntegral_congr_set Ico_ae_eq_Ioc]
  have hae : ∀ᵐ ℓ : ℝ ∂volume, ℓ ∈ Set.Ioc (0 : ℝ) 1 →
      singleTrialAtpLimitDensity x ℓ = x⁻¹ * Real.exp (-ℓ / x) := by
    filter_upwards [(volume : Measure ℝ).ae_ne 1] with ℓ hne hℓ
    have hmem : ℓ ∈ Set.Ico (0 : ℝ) 1 := ⟨hℓ.1.le, lt_of_le_of_ne hℓ.2 hne⟩
    simp [singleTrialAtpLimitDensity_def, hmem]
  rw [setIntegral_congr_ae measurableSet_Ioc hae, ← intervalIntegral.integral_of_le zero_le_one]
  have hderiv : ∀ ℓ ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ -Real.exp (-s / x)) (x⁻¹ * Real.exp (-ℓ / x)) ℓ := fun ℓ _ ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ -s / x) (-x⁻¹) ℓ := by
      rw [show (fun s : ℝ ↦ -s / x) = fun s ↦ -x⁻¹ * s from funext fun s ↦ by ring]
      simpa using (hasDerivAt_id ℓ).const_mul (-x⁻¹)
    rw [show x⁻¹ * Real.exp (-ℓ / x) = -(Real.exp (-ℓ / x) * (-x⁻¹)) from by ring]
    exact hlin.exp.neg
  have hcont : Continuous (fun ℓ : ℝ ↦ x⁻¹ * Real.exp (-ℓ / x)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
  simp only [neg_zero, zero_div, Real.exp_zero, neg_div, one_div]
  ring

/-- `singleTrialAtpLimitMeasure x` is a finite measure for every `x : ℝ`. -/
instance isFiniteMeasure_singleTrialAtpLimitMeasure (x : ℝ) :
    IsFiniteMeasure (singleTrialAtpLimitMeasure x) := by
  rw [singleTrialAtpLimitMeasure_def]
  have : IsFiniteMeasure (ENNReal.ofReal (Real.exp (-x⁻¹)) • Measure.dirac (1 : ℝ)) :=
    ⟨by simp⟩
  have hint_nn : ∫⁻ ℓ, ENNReal.ofReal (singleTrialAtpLimitDensity x ℓ) ≠ ⊤ := by
    have hint : Integrable (fun ℓ ↦ |singleTrialAtpLimitDensity x ℓ|) volume :=
      (integrable_singleTrialAtpLimitDensity x).abs
    have hle_abs : ∀ ℓ, ENNReal.ofReal (singleTrialAtpLimitDensity x ℓ) ≤
        ENNReal.ofReal |singleTrialAtpLimitDensity x ℓ| := fun ℓ ↦
      ENNReal.ofReal_le_ofReal (le_abs_self _)
    refine ne_top_of_le_ne_top ?_ (lintegral_mono hle_abs)
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ abs_nonneg _)]
    exact ENNReal.ofReal_ne_top
  have : IsFiniteMeasure
      (volume.withDensity (fun ℓ ↦ ENNReal.ofReal (singleTrialAtpLimitDensity x ℓ))) :=
    isFiniteMeasure_withDensity hint_nn
  infer_instance

/-- `singleTrialAtpLimitMeasure x` is a probability measure whenever `0 < x`. -/
theorem isProbabilityMeasure_singleTrialAtpLimitMeasure {x : ℝ} (hx : 0 < x) :
    IsProbabilityMeasure (singleTrialAtpLimitMeasure x) where
  measure_univ := by
    rw [singleTrialAtpLimitMeasure_def, add_apply, smul_apply, measure_univ,
      smul_eq_mul, mul_one, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_singleTrialAtpLimitDensity x)
        (ae_of_all _ (singleTrialAtpLimitDensity_nonneg hx.le)),
      integral_singleTrialAtpLimitDensity x,
      ← ENNReal.ofReal_add (Real.exp_pos _).le (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by
        rw [neg_nonpos]; positivity))),
      add_sub_cancel, ENNReal.ofReal_one]

/-- Typeclass instance for `IsProbabilityMeasure (singleTrialAtpLimitMeasure x)` under
`Fact (0 < x)`. -/
instance instIsProbabilityMeasureSingleTrialAtpLimitMeasure (x : ℝ) [Fact (0 < x)] :
    IsProbabilityMeasure (singleTrialAtpLimitMeasure x) :=
  isProbabilityMeasure_singleTrialAtpLimitMeasure Fact.out

/-- Safe totalized `ProbabilityMeasure ℝ` version of `singleTrialAtpLimitMeasure`, defaulting to
`Measure.dirac 0` when `x ≤ 0`. -/
noncomputable def singleTrialAtpLimitProbMeasure (x : ℝ) : ProbabilityMeasure ℝ :=
  if hx : 0 < x then
    have := isProbabilityMeasure_singleTrialAtpLimitMeasure hx
    ⟨singleTrialAtpLimitMeasure x, inferInstance⟩
  else ⟨Measure.dirac 0, inferInstance⟩

/-- Underlying measure of `singleTrialAtpLimitProbMeasure x` when `0 < x`. -/
@[simp]
theorem coe_singleTrialAtpLimitProbMeasure {x : ℝ} (hx : 0 < x) :
    (singleTrialAtpLimitProbMeasure x : Measure ℝ) = singleTrialAtpLimitMeasure x := by
  simp [singleTrialAtpLimitProbMeasure, hx]

/-- Explicit characteristic function of `singleTrialAtpScaledMeasure x N` for `0 ≤ x` and `N ≥ 1`,
computed via the finite geometric sum over `k < N` plus the terminal atom at `k = N`. -/
theorem charFun_singleTrialAtpScaledMeasure {x : ℝ} (hx : 0 ≤ x) {N : ℕ} (hN : 1 ≤ N)
    (t : ℝ) :
    charFun (singleTrialAtpScaledMeasure x N) t =
      (1 - (singleTrialProb (x * N) N : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) /
        (1 + ((N : ℝ) * x : ℂ) * (1 - Complex.exp ((t / N : ℂ) * Complex.I))) +
        (singleTrialProb (x * N) N : ℂ) * Complex.exp ((t : ℂ) * Complex.I) := by
  have hN0 : N ≠ 0 := Nat.ne_of_gt hN
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
  have hτ : 0 ≤ (N : ℝ) * x := mul_nonneg (Nat.cast_nonneg N) hx
  have h1τ : 1 + (N : ℝ) * x ≠ 0 := by linarith
  have h1τc : (1 + ((N : ℝ) * x : ℂ)) ≠ 0 := by exact_mod_cast h1τ
  have h1τc' : (1 : ℂ) + (N : ℂ) * (x : ℂ) ≠ 0 := by simpa using h1τc
  rw [charFun_apply_real, singleTrialAtpScaledMeasure_def,
    integral_map (measurable_of_countable _).aemeasurable (by fun_prop),
    singleTrialAtpMeasure_def,
    integral_finset_sum_smul_dirac _ _ (fun k _ ↦ atpStepProb_nonneg hτ N k)]
  simp only [Complex.real_smul, Finset.sum_range_succ, atpStepProb_self]
  let w : ℂ := (((N : ℝ) * x / (1 + (N : ℝ) * x) : ℝ) : ℂ) *
    Complex.exp ((t / N : ℂ) * Complex.I)
  have hnorm_e : ‖Complex.exp ((t / N : ℂ) * Complex.I)‖ = 1 := by
    have hcast : (t / N : ℂ) * Complex.I = ((t / N : ℝ) : ℂ) * Complex.I := by push_cast; rfl
    rw [hcast, Complex.norm_exp_ofReal_mul_I]
  have hw_lt : ‖w‖ < 1 := by
    dsimp only [w]
    rw [norm_mul, hnorm_e, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      div_lt_one (by linarith)]
    linarith
  have hw_ne : w ≠ 1 := fun h ↦ by simp [h] at hw_lt
  have hpow_e : (Complex.exp ((t / N : ℂ) * Complex.I)) ^ N =
      Complex.exp ((t : ℂ) * Complex.I) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
    field_simp [hNc]
  have hwN : w ^ N = (singleTrialProb (x * N) N : ℂ) * Complex.exp ((t : ℂ) * Complex.I) := by
    dsimp only [w]
    rw [mul_pow, hpow_e, singleTrialProb_def, mul_comm x N]
    push_cast
    rfl
  have hsum_eq : ∑ k ∈ Finset.range N,
      (atpStepProb ((N : ℝ) * x) N k : ℂ) *
        Complex.exp ((t : ℂ) * (((k : ℝ) / N : ℝ) : ℂ) * Complex.I) =
      (1 + ((N : ℝ) * x : ℂ))⁻¹ * ∑ k ∈ Finset.range N, w ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [atpStepProb_of_lt _ (Finset.mem_range.mp hk)]
    have hexp_k : Complex.exp ((t : ℂ) * (((k : ℝ) / N : ℝ) : ℂ) * Complex.I) =
        (Complex.exp ((t / N : ℂ) * Complex.I)) ^ k := by
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [hexp_k]
    dsimp only [w]
    rw [mul_pow]
    push_cast
    ring
  have htail : ((((N : ℝ) * x / (1 + (N : ℝ) * x)) ^ N : ℝ) : ℂ) *
      Complex.exp ((t : ℂ) * (((N : ℝ) / N : ℝ) : ℂ) * Complex.I) =
      (singleTrialProb (x * N) N : ℂ) * Complex.exp ((t : ℂ) * Complex.I) := by
    rw [div_self hN', Complex.ofReal_one, mul_one, singleTrialProb_def, mul_comm x N]
  have hden : (1 + ((N : ℝ) * x : ℂ)) * (1 - w) =
      1 + ((N : ℝ) * x : ℂ) * (1 - Complex.exp ((t / N : ℂ) * Complex.I)) := by
    dsimp only [w]
    push_cast
    field_simp [h1τc']
    ring
  have hhead : (1 + ((N : ℝ) * x : ℂ))⁻¹ * ((w ^ N - 1) / (w - 1)) =
      (1 - (singleTrialProb (x * N) N : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) /
        (1 + ((N : ℝ) * x : ℂ) * (1 - Complex.exp ((t / N : ℂ) * Complex.I))) := by
    rw [show (w ^ N - 1) / (w - 1) = (1 - w ^ N) / (1 - w) from by
      rw [← neg_sub 1 (w ^ N), ← neg_sub 1 w, neg_div_neg_eq]]
    rw [← hwN, ← hden]
    have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr hw_ne.symm
    field_simp [h1τc, h1w]
  rw [hsum_eq, geom_sum_eq hw_ne, hhead, htail]

/-- Explicit characteristic function of `singleTrialAtpLimitMeasure x` for `0 < x`, computed via
`intervalIntegral.integral_exp_mul_complex`. -/
theorem charFun_singleTrialAtpLimitMeasure {x : ℝ} (hx : 0 < x) (t : ℝ) :
    charFun (singleTrialAtpLimitMeasure x) t =
      (1 - (Real.exp (-x⁻¹) : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) /
        (1 - (x : ℂ) * (t : ℂ) * Complex.I) +
        (Real.exp (-x⁻¹) : ℂ) * Complex.exp ((t : ℂ) * Complex.I) := by
  have : IsFiniteMeasure (ENNReal.ofReal (Real.exp (-x⁻¹)) • Measure.dirac (1 : ℝ)) :=
    ⟨by simp⟩
  have hhint : ∫⁻ ℓ, ENNReal.ofReal (singleTrialAtpLimitDensity x ℓ) ≠ ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_singleTrialAtpLimitDensity x)
      (ae_of_all _ (singleTrialAtpLimitDensity_nonneg hx.le))]
    exact ENNReal.ofReal_ne_top
  have : IsFiniteMeasure
      (volume.withDensity (fun ℓ ↦ ENNReal.ofReal (singleTrialAtpLimitDensity x ℓ))) :=
    isFiniteMeasure_withDensity hhint
  have hint1 : Integrable (fun ℓ : ℝ ↦ Complex.exp ((t : ℂ) * ℓ * Complex.I))
      (ENNReal.ofReal (Real.exp (-x⁻¹)) • Measure.dirac (1 : ℝ)) :=
    (integrable_dirac (a := (1 : ℝ)) eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  have hint2 : Integrable (fun ℓ : ℝ ↦ Complex.exp ((t : ℂ) * ℓ * Complex.I))
      (volume.withDensity (fun ℓ ↦ ENNReal.ofReal (singleTrialAtpLimitDensity x ℓ))) := by
    refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun ℓ ↦ ?_)
    · exact Continuous.aestronglyMeasurable (by fun_prop)
    · rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  rw [charFun_apply_real, singleTrialAtpLimitMeasure_def]
  rw [integral_add_measure hint1 hint2, integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, Complex.real_smul, Complex.ofReal_one, mul_one,
    TauCeti.Probability.integral_withDensity_ofReal
      (measurable_singleTrialAtpLimitDensity x).aemeasurable
      (ae_of_all _ (singleTrialAtpLimitDensity_nonneg hx.le))]
  have hcompl : ∀ ℓ ∉ Set.Ico (0 : ℝ) 1,
      (singleTrialAtpLimitDensity x ℓ • Complex.exp ((t : ℂ) * ℓ * Complex.I)) = 0 := by
    intro ℓ hℓ
    simp [singleTrialAtpLimitDensity_def, hℓ]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
    setIntegral_congr_set Ico_ae_eq_Ioc]
  let c : ℂ := (t : ℂ) * Complex.I - (x⁻¹ : ℂ)
  have hcre : c.re = -x⁻¹ := by simp [c]
  have hc0 : c ≠ 0 := fun h ↦ by
    have : (-x⁻¹ : ℝ) = 0 := by rw [← hcre, h]; simp
    linarith [inv_pos.mpr hx]
  have hae : ∀ᵐ ℓ : ℝ ∂volume, ℓ ∈ Set.Ioc (0 : ℝ) 1 →
      singleTrialAtpLimitDensity x ℓ • Complex.exp ((t : ℂ) * ℓ * Complex.I) =
        (x⁻¹ : ℂ) * Complex.exp (c * ℓ) := by
    filter_upwards [(volume : Measure ℝ).ae_ne 1] with ℓ hne hℓ
    have hmem : ℓ ∈ Set.Ico (0 : ℝ) 1 := ⟨hℓ.1.le, lt_of_le_of_ne hℓ.2 hne⟩
    simp only [singleTrialAtpLimitDensity_def, hmem, ↓reduceIte, Complex.real_smul]
    push_cast
    rw [mul_assoc (x⁻¹ : ℂ), ← Complex.exp_add]
    congr 2
    dsimp only [c]
    ring
  rw [setIntegral_congr_ae measurableSet_Ioc hae, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_const_mul, integral_exp_mul_complex hc0]
  have hden : 1 - (x : ℂ) * (t : ℂ) * Complex.I ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp at hre
  have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have heq : (x⁻¹ : ℂ) * ((Complex.exp (c * (1 : ℝ)) - Complex.exp (c * (0 : ℝ))) / c) =
      (1 - (Real.exp (-x⁻¹) : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) /
        (1 - (x : ℂ) * (t : ℂ) * Complex.I) := by
    have hcexp : Complex.exp (c * (1 : ℝ)) =
        (Real.exp (-x⁻¹) : ℂ) * Complex.exp ((t : ℂ) * Complex.I) := by
      dsimp only [c]
      rw [Complex.ofReal_one, mul_one, sub_eq_add_neg, Complex.exp_add, Complex.ofReal_exp]
      push_cast
      rw [mul_comm]
    have hxc_eq : (x : ℂ) * c = -(1 - (x : ℂ) * (t : ℂ) * Complex.I) := by
      dsimp only [c]
      field_simp [hxc]
      ring
    rw [hcexp, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      show (x⁻¹ : ℂ) * (((Real.exp (-x⁻¹) : ℂ) * Complex.exp ((t : ℂ) * Complex.I) - 1) / c) =
          (1 - (Real.exp (-x⁻¹) : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) / (-((x : ℂ) * c))
        from by field_simp [hxc, hc0]; ring,
      hxc_eq, neg_neg]
  rw [heq, add_comm]

/-- Pointwise convergence of the single-trial characteristic functions as `N → ∞` for `x > 0`. -/
theorem tendsto_charFun_singleTrialAtpScaledMeasure {x : ℝ} (hx : 0 < x) (t : ℝ) :
    Tendsto (fun N : ℕ ↦ charFun (singleTrialAtpScaledMeasure x N) t) atTop
      (𝓝 (charFun (singleTrialAtpLimitMeasure x) t)) := by
  have hprob : Tendsto (fun N : ℕ ↦ (singleTrialProb (x * N) N : ℂ) *
      Complex.exp ((t : ℂ) * Complex.I)) atTop
      (𝓝 ((Real.exp (-x⁻¹) : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) :=
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_singleTrialProb_mul_self hx)).mul_const _)
  have hslope : Tendsto (fun N : ℕ ↦ (N : ℂ) * (1 - Complex.exp ((t / N : ℂ) * Complex.I)))
      atTop (𝓝 (-((t : ℂ) * Complex.I))) := by
    have hd : HasDerivAt (fun s : ℝ ↦ Complex.exp ((s : ℂ) * (t : ℂ) * Complex.I))
        ((t : ℂ) * Complex.I) 0 := by
      have hlin : HasDerivAt (fun z : ℂ ↦ z * ((t : ℂ) * Complex.I))
          ((t : ℂ) * Complex.I) 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).mul_const ((t : ℂ) * Complex.I)
      have hcomp := (Complex.hasDerivAt_exp (0 * ((t : ℂ) * Complex.I))).comp (0 : ℂ) hlin
      simpa [Function.comp_def, mul_assoc] using hcomp.comp_ofReal (z := (0 : ℝ))
    have hinv : Tendsto (fun N : ℕ ↦ ((N : ℝ))⁻¹) atTop (𝓝[≠] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop, ?_⟩
      filter_upwards [eventually_gt_atTop 0] with N hN
      exact inv_ne_zero (Nat.cast_ne_zero.mpr hN.ne')
    have hsl := (hd.tendsto_slope_zero.comp hinv).neg
    refine hsl.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    simp only [Function.comp_apply, zero_add, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      Complex.real_smul, Complex.ofReal_inv, inv_inv]
    have harg : (((N : ℝ) : ℂ))⁻¹ * (t : ℂ) * Complex.I = (t / N : ℂ) * Complex.I := by
      push_cast
      field_simp [hNc]
    rw [harg]
    push_cast
    ring
  have hden_lim : Tendsto (fun N : ℕ ↦
      1 + ((N : ℝ) * x : ℂ) * (1 - Complex.exp ((t / N : ℂ) * Complex.I))) atTop
      (𝓝 (1 - (x : ℂ) * (t : ℂ) * Complex.I)) := by
    have h := (tendsto_const_nhds (x := (1 : ℂ))).add (hslope.const_mul (x : ℂ))
    refine (h.congr fun N ↦ ?_).trans_eq ?_
    · push_cast; ring
    · congr 1; ring
  have hden0 : 1 - (x : ℂ) * (t : ℂ) * Complex.I ≠ 0 := fun h ↦ by
    have hre := congrArg Complex.re h
    simp at hre
  have hlim : Tendsto (fun N : ℕ ↦
      (1 - (singleTrialProb (x * N) N : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) /
        (1 + ((N : ℝ) * x : ℂ) * (1 - Complex.exp ((t / N : ℂ) * Complex.I))) +
        (singleTrialProb (x * N) N : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) atTop
      (𝓝 ((1 - (Real.exp (-x⁻¹) : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) /
        (1 - (x : ℂ) * (t : ℂ) * Complex.I) +
        (Real.exp (-x⁻¹) : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) :=
    ((tendsto_const_nhds.sub hprob).div hden_lim hden0).add hprob
  rw [charFun_singleTrialAtpLimitMeasure hx t]
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact (charFun_singleTrialAtpScaledMeasure hx.le hN t).symm

/-- **Theorem 6.2** (`\label{thm: energy cons M=1}`, probability-measure form): for `x > 0`,
`singleTrialAtpScaledProbMeasure x N` converges weakly as `N → ∞` to
`singleTrialAtpLimitProbMeasure x`. -/
theorem tendsto_singleTrialAtpScaledProbMeasure {x : ℝ} (hx : 0 < x) :
    Tendsto (fun N : ℕ ↦ singleTrialAtpScaledProbMeasure x N) atTop
      (𝓝 (singleTrialAtpLimitProbMeasure x)) := by
  rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun]
  intro t
  simpa [coe_singleTrialAtpScaledProbMeasure hx.le, coe_singleTrialAtpLimitProbMeasure hx] using
    tendsto_charFun_singleTrialAtpScaledMeasure hx t

/-- **Theorem 6.2** (`\label{thm: energy cons M=1}`, random-variable convergence in distribution):
if `K N` has law `singleTrialAtpMeasure (N * x) N` and `Z` has law
`singleTrialAtpLimitMeasure x`, then `K N / N` converges in distribution to `Z` as `N → ∞`. -/
theorem tendstoInDistribution_singleTrialAtpScaled
    {Ω : ℕ → Type*} {m : ∀ N, MeasurableSpace (Ω N)}
    {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {K : (N : ℕ) → Ω N → ℕ} {Z : Ω' → ℝ} {x : ℝ} (hx : 0 < x)
    (hK : ∀ N, HasLaw (K N) (singleTrialAtpMeasure ((N : ℝ) * x) N) (P N))
    (hZ : HasLaw Z (singleTrialAtpLimitMeasure x) P') :
    TendstoInDistribution (fun N ω ↦ (K N ω : ℝ) / N) atTop Z P P' where
  forall_aemeasurable N :=
    ((measurable_of_countable (fun k : ℕ ↦ (k : ℝ) / N)).comp_aemeasurable
      (hK N).aemeasurable)
  aemeasurable_limit := hZ.aemeasurable
  tendsto := by
    have h1 : (fun N : ℕ ↦ (⟨(P N).map (fun ω ↦ (K N ω : ℝ) / N), inferInstance⟩ :
        ProbabilityMeasure ℝ)) = fun N ↦ singleTrialAtpScaledProbMeasure x N := by
      ext1 N
      apply ProbabilityMeasure.toMeasure_injective
      change (P N).map (fun ω ↦ (K N ω : ℝ) / N) =
        (singleTrialAtpScaledProbMeasure x N : Measure ℝ)
      rw [coe_singleTrialAtpScaledProbMeasure hx.le, singleTrialAtpScaledMeasure_def,
        ← (hK N).map_eq,
        AEMeasurable.map_map_of_aemeasurable (measurable_of_countable _).aemeasurable
          (hK N).aemeasurable]
      rfl
    have h2 : (⟨P'.map Z, inferInstance⟩ : ProbabilityMeasure ℝ) =
        singleTrialAtpLimitProbMeasure x := by
      apply ProbabilityMeasure.toMeasure_injective
      change P'.map Z = (singleTrialAtpLimitProbMeasure x : Measure ℝ)
      rw [coe_singleTrialAtpLimitProbMeasure hx, hZ.map_eq]
    rw [h1, h2]
    exact tendsto_singleTrialAtpScaledProbMeasure hx

end Papers.arxiv_2405_10580
