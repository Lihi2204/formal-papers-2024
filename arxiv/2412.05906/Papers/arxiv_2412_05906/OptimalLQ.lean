module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucky Li, "Reinforcement Learning for a
   Discrete-Time Linear-Quadratic Control Problem with an Application", arXiv:2412.05906 (v1),
   https://arxiv.org/abs/2412.05906v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.MultivariateGaussian
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2412_05906.BellmanStep
public import Papers.arxiv_2412_05906.Defs
public import TauCeti.Probability.Distributions.Gaussian.LowDimension

import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.MeasureTheory.Constructions.EuclideanSpace

/-!
# Optimal Exploratory LQ Value Functions and Dynamic Programming

This module formalizes the multi-period exploratory linear-quadratic (LQ) dynamic programming
value functions, iterated trajectory rollout equivalence, the general Riccati verification theorem
(`\label{thm:general}` and Appendix Section B), and the counterexample refuting the un-correlated
off-diagonal Riccati formula in `LQMVL20250202.tex`
(`arXiv:2412.05906v1`).

## Main declarations

* `Papers.arxiv_2412_05906.bellmanStepObjFromFn`,
  `Papers.arxiv_2412_05906.optimalBellmanValue`, `Papers.arxiv_2412_05906.policyValue`,
  `Papers.arxiv_2412_05906.trajectoryValue`,
  `Papers.arxiv_2412_05906.IsAdmissiblePolicy`,
  `Papers.arxiv_2412_05906.optimalValueFunction`,
  `Papers.arxiv_2412_05906.optimalEntropyConstant`,
  `Papers.arxiv_2412_05906.optimalFeedbackPolicy`: one-step Bellman functional, backward
  recursive Bellman value, multi-period policy value, real-valued iterated trajectory expectation,
  dynamic programming value function, cumulative entropy constant, and optimal Gaussian feedback
  policy.
* `Papers.arxiv_2412_05906.thm_general_step_identity`,
  `Papers.arxiv_2412_05906.optimalBellmanValue_eq_repairedRiccati`,
  `Papers.arxiv_2412_05906.optimalValueFunction_eq_optimalBellmanValue`,
  `Papers.arxiv_2412_05906.trajectoryValue_eq_policyValue`,
  `Papers.arxiv_2412_05906.thm_general_repaired`,
  `Papers.arxiv_2412_05906.thm_general_paper_counterexample`: one-step KL decomposition,
  backward-induction optimality with repaired Riccati operators, and counterexample refuting the
  un-correlated off-diagonal Riccati formula.

## Source correspondence

* Section 2 and Appendix Section B of
  `LQMVL20250202.tex` (`arXiv:2412.05906v1`).

## Formalization Notes

* In `\label{thm:general}` (`LQMVL20250202.tex:208–209`) of `arXiv:2412.05906v1`, the off-diagonal
  entries of `F_t` omit `\rho` (writing `A \bar A P_{t+1,12} + C \bar C P_{t+1,12}` instead of
  `(A \bar A + \rho C \bar C) P_{t+1,12}`). See `thm_general_paper_counterexample`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal RealInnerProductSpace MatrixOrder

namespace Papers.arxiv_2412_05906

/-! ### 1. Multi-Period Bellman Recursion, Dynamic Programming Value, and Optimal Policy -/

/-- One-step entropy-regularized Bellman objective at state `(x, y)` for an arbitrary
continuation value function `V : ℝ → ℝ → ℝ` and exploratory control law `policy`. -/
def bellmanStepObjFromFn {m : ℕ} (p : LQControlParameters m) {Ω : Type*}
    [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    (noise : CorrelatedWhiteNoise Ω p.rho) (V : ℝ → ℝ → ℝ)
    (x y : ℝ) (policy : Measure (EuclideanSpace ℝ (Fin m))) : EReal :=
  ((∫ u, (∫ ω, V (nextX p x u (noise.wX ω)) (nextY p y (noise.wY ω))) ∂policy : ℝ) :
      EReal) +
    (p.lam : EReal) * (-InformationTheory.relDiffEntropy volume policy)

theorem bellmanStepObjFromFn_def {m : ℕ} (p : LQControlParameters m) {Ω : Type*}
    [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    (noise : CorrelatedWhiteNoise Ω p.rho) (V : ℝ → ℝ → ℝ)
    (x y : ℝ) (policy : Measure (EuclideanSpace ℝ (Fin m))) :
    bellmanStepObjFromFn p noise V x y policy =
      ((∫ u, (∫ ω, V (nextX p x u (noise.wX ω)) (nextY p y (noise.wY ω))) ∂policy : ℝ) :
          EReal) +
        (p.lam : EReal) * (-InformationTheory.relDiffEntropy volume policy) := rfl

/-- Optimal Bellman value function defined by backward recursion from `t = p.T`, taking the
infimum over all square-integrable probability measures at each step `t < p.T`. -/
def optimalBellmanValue {m : ℕ} (p : LQControlParameters m) {Ω : Type*}
    [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    (noise : CorrelatedWhiteNoise Ω p.rho) (t : ℕ) (x y : ℝ) : ℝ :=
  if p.T ≤ t then ⟪stateVec x y, p.QT.toEuclideanLin (stateVec x y)⟫
  else (⨅ pol : {μ : Measure (EuclideanSpace ℝ (Fin m)) //
      IsProbabilityMeasure μ ∧ MemLp id 2 μ},
    bellmanStepObjFromFn p noise (optimalBellmanValue p noise (t + 1)) x y pol.1).toReal
termination_by p.T - t

@[simp] theorem optimalBellmanValue_of_le {m : ℕ} (p : LQControlParameters m) {Ω : Type*}
    [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    (noise : CorrelatedWhiteNoise Ω p.rho) {t : ℕ} (ht : p.T ≤ t) (x y : ℝ) :
    optimalBellmanValue p noise t x y = ⟪stateVec x y, p.QT.toEuclideanLin (stateVec x y)⟫ := by
  rw [optimalBellmanValue]; split_ifs; rfl

theorem optimalBellmanValue_terminal {m : ℕ} (p : LQControlParameters m) {Ω : Type*}
    [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    (noise : CorrelatedWhiteNoise Ω p.rho) (x y : ℝ) :
    optimalBellmanValue p noise p.T x y = ⟪stateVec x y, p.QT.toEuclideanLin (stateVec x y)⟫ :=
  optimalBellmanValue_of_le p noise le_rfl x y

theorem optimalBellmanValue_step {m : ℕ} (p : LQControlParameters m) {Ω : Type*}
    [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    (noise : CorrelatedWhiteNoise Ω p.rho) {t : ℕ} (ht : t < p.T) (x y : ℝ) :
    optimalBellmanValue p noise t x y =
      (⨅ pol : {μ : Measure (EuclideanSpace ℝ (Fin m)) //
          IsProbabilityMeasure μ ∧ MemLp id 2 μ},
        bellmanStepObjFromFn p noise (optimalBellmanValue p noise (t + 1)) x y pol.1).toReal := by
  rw [optimalBellmanValue]; split_ifs with h <;> [exact absurd ht (not_lt_of_ge h); rfl]

/-- Multi-period value function under a Markov feedback policy sequence `pol`. -/
def policyValue {m : ℕ} (p : LQControlParameters m) {Ω : Type*}
    [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    (noise : CorrelatedWhiteNoise Ω p.rho)
    (pol : ℕ → ℝ → ℝ → Measure (EuclideanSpace ℝ (Fin m))) (t : ℕ) (x y : ℝ) : ℝ :=
  if p.T ≤ t then ⟪stateVec x y, p.QT.toEuclideanLin (stateVec x y)⟫
  else (bellmanStepObjFromFn p noise (policyValue p noise pol (t + 1)) x y (pol t x y)).toReal
termination_by p.T - t

@[simp] theorem policyValue_of_le {m : ℕ} (p : LQControlParameters m) {Ω : Type*}
    [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    (noise : CorrelatedWhiteNoise Ω p.rho)
    (pol : ℕ → ℝ → ℝ → Measure (EuclideanSpace ℝ (Fin m))) {t : ℕ} (ht : p.T ≤ t) (x y : ℝ) :
    policyValue p noise pol t x y = ⟪stateVec x y, p.QT.toEuclideanLin (stateVec x y)⟫ := by
  rw [policyValue]; split_ifs; rfl

theorem policyValue_terminal {m : ℕ} (p : LQControlParameters m) {Ω : Type*}
    [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    (noise : CorrelatedWhiteNoise Ω p.rho)
    (pol : ℕ → ℝ → ℝ → Measure (EuclideanSpace ℝ (Fin m))) (x y : ℝ) :
    policyValue p noise pol p.T x y = ⟪stateVec x y, p.QT.toEuclideanLin (stateVec x y)⟫ :=
  policyValue_of_le p noise pol le_rfl x y

theorem policyValue_step {m : ℕ} (p : LQControlParameters m) {Ω : Type*}
    [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    (noise : CorrelatedWhiteNoise Ω p.rho)
    (pol : ℕ → ℝ → ℝ → Measure (EuclideanSpace ℝ (Fin m))) {t : ℕ} (ht : t < p.T) (x y : ℝ) :
    policyValue p noise pol t x y =
      (bellmanStepObjFromFn p noise (policyValue p noise pol (t + 1)) x y (pol t x y)).toReal := by
  rw [policyValue]; split_ifs with h <;> [exact absurd ht (not_lt_of_ge h); rfl]

/-- Real-valued iterated trajectory expectation of terminal quadratic cost plus cumulative
differential entropy under Markov feedback policy `pol`. -/
def trajectoryValue {m : ℕ} (p : LQControlParameters m) {Ω : Type*}
    [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    (noise : CorrelatedWhiteNoise Ω p.rho)
    (pol : ℕ → ℝ → ℝ → Measure (EuclideanSpace ℝ (Fin m))) (t : ℕ) (x y : ℝ) : ℝ :=
  if p.T ≤ t then ⟪stateVec x y, p.QT.toEuclideanLin (stateVec x y)⟫
  else
    (∫ u, (∫ ω, trajectoryValue p noise pol (t + 1)
      (nextX p x u (noise.wX ω)) (nextY p y (noise.wY ω))) ∂(pol t x y)) +
      p.lam * (-InformationTheory.relDiffEntropy volume (pol t x y)).toReal
termination_by p.T - t

@[simp] theorem trajectoryValue_of_le {m : ℕ} (p : LQControlParameters m) {Ω : Type*}
    [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    (noise : CorrelatedWhiteNoise Ω p.rho)
    (pol : ℕ → ℝ → ℝ → Measure (EuclideanSpace ℝ (Fin m))) {t : ℕ} (ht : p.T ≤ t) (x y : ℝ) :
    trajectoryValue p noise pol t x y = ⟪stateVec x y, p.QT.toEuclideanLin (stateVec x y)⟫ := by
  rw [trajectoryValue]; split_ifs; rfl

theorem trajectoryValue_step {m : ℕ} (p : LQControlParameters m) {Ω : Type*}
    [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    (noise : CorrelatedWhiteNoise Ω p.rho)
    (pol : ℕ → ℝ → ℝ → Measure (EuclideanSpace ℝ (Fin m))) {t : ℕ} (ht : t < p.T) (x y : ℝ) :
    trajectoryValue p noise pol t x y =
      (∫ u, (∫ ω, trajectoryValue p noise pol (t + 1)
        (nextX p x u (noise.wX ω)) (nextY p y (noise.wY ω))) ∂(pol t x y)) +
        p.lam * (-InformationTheory.relDiffEntropy volume (pol t x y)).toReal := by
  rw [trajectoryValue]; split_ifs with h <;> [exact absurd ht (not_lt_of_ge h); rfl]

/-- Admissibility of a Markov feedback policy `pol` from period `t₀` to `p.T`: square-integrable
probability laws with finite differential entropy and integrable continuation values. -/
def IsAdmissiblePolicy {m : ℕ} (p : LQControlParameters m) {Ω : Type*}
    [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    (noise : CorrelatedWhiteNoise Ω p.rho) (t₀ : ℕ)
    (pol : ℕ → ℝ → ℝ → Measure (EuclideanSpace ℝ (Fin m))) : Prop :=
  ∀ t ∈ Finset.Ico t₀ p.T, ∀ x y : ℝ,
    IsProbabilityMeasure (pol t x y) ∧ MemLp id 2 (pol t x y) ∧
    InformationTheory.relDiffEntropy volume (pol t x y) ≠ ⊥ ∧
    (∀ u, Integrable (fun ω ↦ policyValue p noise pol (t + 1)
      (nextX p x u (noise.wX ω)) (nextY p y (noise.wY ω))) volume) ∧
    Integrable (fun u ↦ ∫ ω, policyValue p noise pol (t + 1)
      (nextX p x u (noise.wX ω)) (nextY p y (noise.wY ω))) (pol t x y)

/-- For every admissible policy `pol`, `trajectoryValue` coincides with `policyValue`. -/
theorem trajectoryValue_eq_policyValue {m : ℕ} (p : LQControlParameters m) {Ω : Type*}
    [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    (noise : CorrelatedWhiteNoise Ω p.rho) {t₀ : ℕ}
    {pol : ℕ → ℝ → ℝ → Measure (EuclideanSpace ℝ (Fin m))}
    (hpol : IsAdmissiblePolicy p noise t₀ pol) {t : ℕ} (ht₀ : t₀ ≤ t) (x y : ℝ) :
    trajectoryValue p noise pol t x y = policyValue p noise pol t x y := by
  induction hd : p.T - t using Nat.strong_induction_on generalizing t x y with
  | ind d ih =>
      by_cases ht : p.T ≤ t
      · rw [trajectoryValue_of_le p noise pol ht, policyValue_of_le p noise pol ht]
      · have hlt : t < p.T := lt_of_not_ge ht
        obtain ⟨hprob, h2, hent_bot, _, _⟩ := hpol t (Finset.mem_Ico.mpr ⟨ht₀, hlt⟩) x y
        have hent_top : InformationTheory.relDiffEntropy volume (pol t x y) ≠ ⊤ := by
          rw [← InformationTheory.multivariateDiffEntropy_def]
          exact InformationTheory.multivariateDiffEntropy_ne_top_of_memLp_two h2
        lift InformationTheory.relDiffEntropy volume (pol t x y) to ℝ using
          ⟨hent_top, hent_bot⟩ with r_ent hr_ent
        have hIH : ∀ x' y' : ℝ,
            trajectoryValue p noise pol (t + 1) x' y' = policyValue p noise pol (t + 1) x' y' :=
          fun x' y' ↦ ih (p.T - (t + 1)) (by omega) (by omega) x' y' rfl
        rw [trajectoryValue_step p noise pol hlt, policyValue_step p noise pol hlt,
          bellmanStepObjFromFn_def, ← hr_ent, ← EReal.coe_neg, ← EReal.coe_mul, ← EReal.coe_add,
          EReal.toReal_coe, EReal.toReal_coe]
        simp_rw [hIH]

/-- Multi-period dynamic programming optimal value function `J*(t, x, y)` minimizing `policyValue`
over all admissible feedback policies on `[t, p.T)`. -/
def optimalValueFunction {m : ℕ} (p : LQControlParameters m) {Ω : Type*}
    [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    (noise : CorrelatedWhiteNoise Ω p.rho) (t : ℕ) (x y : ℝ) : ℝ :=
  ⨅ pol : {pol : ℕ → ℝ → ℝ → Measure (EuclideanSpace ℝ (Fin m)) //
      IsAdmissiblePolicy p noise t pol},
    policyValue p noise pol.1 t x y

@[simp] theorem optimalValueFunction_of_le {m : ℕ} (p : LQControlParameters m) {Ω : Type*}
    [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    (noise : CorrelatedWhiteNoise Ω p.rho) {t : ℕ} (ht : p.T ≤ t) (x y : ℝ) :
    optimalValueFunction p noise t x y = ⟪stateVec x y, p.QT.toEuclideanLin (stateVec x y)⟫ := by
  have hadm : IsAdmissiblePolicy p noise t (fun _ _ _ ↦ 0) :=
    fun k hk ↦ absurd (Finset.mem_Ico.mp hk).2 (not_lt_of_ge (ht.trans (Finset.mem_Ico.mp hk).1))
  have hne : Nonempty {pol : ℕ → ℝ → ℝ → Measure (EuclideanSpace ℝ (Fin m)) //
      IsAdmissiblePolicy p noise t pol} := ⟨⟨fun _ _ _ ↦ 0, hadm⟩⟩
  rw [optimalValueFunction, show (fun pol : {pol : ℕ → ℝ → ℝ → Measure (EuclideanSpace ℝ (Fin m)) //
      IsAdmissiblePolicy p noise t pol} ↦ policyValue p noise pol.1 t x y) =
      fun _ ↦ ⟪stateVec x y, p.QT.toEuclideanLin (stateVec x y)⟫ from
    funext fun pol ↦ policyValue_of_le p noise pol.1 ht x y, @ciInf_const _ _ _ hne _]

theorem optimalValueFunction_terminal {m : ℕ} (p : LQControlParameters m) {Ω : Type*}
    [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    (noise : CorrelatedWhiteNoise Ω p.rho) (x y : ℝ) :
    optimalValueFunction p noise p.T x y = ⟪stateVec x y, p.QT.toEuclideanLin (stateVec x y)⟫ :=
  optimalValueFunction_of_le p noise le_rfl x y

/-- Cumulative differential-entropy value constant
`(lam / 2) ∑_{k=t}^{T-1} (m log(1/(π lam)) + log det G_k)`. -/
def optimalEntropyConstant {m : ℕ} (p : LQControlParameters m) (t : ℕ) : ℝ :=
  (p.lam / 2) * ∑ k ∈ Finset.Ico t p.T,
    ((m : ℝ) * Real.log (1 / (Real.pi * p.lam)) +
      Real.log (repairedRiccatiG p (repairedRiccatiMatrix p (k + 1))).det)

theorem optimalEntropyConstant_def {m : ℕ} (p : LQControlParameters m) (t : ℕ) :
    optimalEntropyConstant p t =
      (p.lam / 2) * ∑ k ∈ Finset.Ico t p.T,
        ((m : ℝ) * Real.log (1 / (Real.pi * p.lam)) +
          Real.log (repairedRiccatiG p (repairedRiccatiMatrix p (k + 1))).det) := rfl

@[simp] theorem optimalEntropyConstant_of_le {m : ℕ} (p : LQControlParameters m) {t : ℕ}
    (ht : p.T ≤ t) : optimalEntropyConstant p t = 0 := by
  rw [optimalEntropyConstant_def, Finset.Ico_eq_empty_of_le ht, Finset.sum_empty, mul_zero]

theorem optimalEntropyConstant_terminal {m : ℕ} (p : LQControlParameters m) :
    optimalEntropyConstant p p.T = 0 := optimalEntropyConstant_of_le p le_rfl

theorem optimalEntropyConstant_step {m : ℕ} (p : LQControlParameters m) {t : ℕ} (ht : t < p.T) :
    (p.lam / 2) * ((m : ℝ) * Real.log (1 / (Real.pi * p.lam)) +
      Real.log (repairedRiccatiG p (repairedRiccatiMatrix p (t + 1))).det) +
      optimalEntropyConstant p (t + 1) = optimalEntropyConstant p t := by
  rw [optimalEntropyConstant_def, optimalEntropyConstant_def, Finset.sum_eq_sum_Ico_succ_bot ht]
  ring

/-- Optimal Gaussian feedback control distribution `N(-G_t⁻¹ H_tᵀ (x, y)ᵀ, (lam / 2) G_t⁻¹)` at
period `t` and state `(x, y)`. -/
def optimalFeedbackPolicy {m : ℕ} (p : LQControlParameters m) (t : ℕ) (x y : ℝ) :
    Measure (EuclideanSpace ℝ (Fin m)) :=
  ProbabilityTheory.multivariateGaussian
    (-((repairedRiccatiG p (repairedRiccatiMatrix p (t + 1)))⁻¹.toEuclideanLin
      ((Matrix.transpose (repairedRiccatiH p (repairedRiccatiMatrix p (t + 1)))).toEuclideanLin
        (stateVec x y))))
    ((p.lam / 2) • (repairedRiccatiG p (repairedRiccatiMatrix p (t + 1)))⁻¹)

theorem optimalFeedbackPolicy_def {m : ℕ} (p : LQControlParameters m) (t : ℕ) (x y : ℝ) :
    optimalFeedbackPolicy p t x y = ProbabilityTheory.multivariateGaussian
      (-((repairedRiccatiG p (repairedRiccatiMatrix p (t + 1)))⁻¹.toEuclideanLin
        ((Matrix.transpose (repairedRiccatiH p (repairedRiccatiMatrix p (t + 1)))).toEuclideanLin
          (stateVec x y))))
      ((p.lam / 2) • (repairedRiccatiG p (repairedRiccatiMatrix p (t + 1)))⁻¹) := rfl

instance instIsProbabilityMeasureOptimalFeedbackPolicy {m : ℕ} (p : LQControlParameters m)
    (t : ℕ) (x y : ℝ) : IsProbabilityMeasure (optimalFeedbackPolicy p t x y) := by
  rw [optimalFeedbackPolicy_def]; infer_instance

theorem memLp_two_optimalFeedbackPolicy {m : ℕ} (p : LQControlParameters m)
    (t : ℕ) (x y : ℝ) : MemLp id 2 (optimalFeedbackPolicy p t x y) := by
  rw [optimalFeedbackPolicy_def]; exact IsGaussian.memLp_two_id

/-! ### 2. General LQ Dynamic Programming Solution -/

private theorem integrable_quad_nextState {m : ℕ} (p : LQControlParameters m) {Ω : Type*}
    [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    (noise : CorrelatedWhiteNoise Ω p.rho) (P : Matrix (Fin 2) (Fin 2) ℝ)
    (x y : ℝ) (u : EuclideanSpace ℝ (Fin m)) :
    Integrable (fun ω : Ω ↦
      ⟪stateVec (nextX p x u (noise.wX ω)) (nextY p y (noise.wY ω)),
        P.toEuclideanLin
          (stateVec (nextX p x u (noise.wX ω)) (nextY p y (noise.wY ω)))⟫) volume := by
  set axbu := p.A * x + ⟪p.B, u⟫
  set cxdu := p.C * x + ⟪p.D, u⟫
  set c0 := P 0 0 * axbu ^ 2 + (P 0 1 + P 1 0) * axbu * (p.aBar * y) + P 1 1 * (p.aBar * y) ^ 2
  set c1 := 2 * P 0 0 * axbu * cxdu + (P 0 1 + P 1 0) * cxdu * (p.aBar * y)
  set c2 := (P 0 1 + P 1 0) * axbu * (p.cBar * y) + 2 * P 1 1 * (p.aBar * y) * (p.cBar * y)
  set c3 := P 0 0 * cxdu ^ 2
  set c4 := (P 0 1 + P 1 0) * cxdu * (p.cBar * y)
  set c5 := P 1 1 * (p.cBar * y) ^ 2
  have hpt : (fun ω : Ω ↦
      ⟪stateVec (nextX p x u (noise.wX ω)) (nextY p y (noise.wY ω)),
        P.toEuclideanLin
          (stateVec (nextX p x u (noise.wX ω)) (nextY p y (noise.wY ω)))⟫) =
      fun ω : Ω ↦ ((((c0 + c1 * noise.wX ω) + c2 * noise.wY ω) + c3 * (noise.wX ω) ^ 2) +
        c4 * (noise.wX ω * noise.wY ω)) + c5 * (noise.wY ω) ^ 2 := funext fun ω ↦ by
    rw [inner_matrix_stateVec, nextX_def, nextY_def]
    dsimp only [axbu, cxdu, c0, c1, c2, c3, c4, c5]; ring
  rw [hpt]
  exact (((((integrable_const c0).add ((noise.memLp_wX.integrable one_le_two).const_mul c1)).add
    ((noise.memLp_wY.integrable one_le_two).const_mul c2)).add
    (noise.memLp_wX.integrable_sq.const_mul c3)).add
    ((noise.memLp_wX.integrable_mul noise.memLp_wY).const_mul c4)).add
    (noise.memLp_wY.integrable_sq.const_mul c5)

private theorem integrable_condQuadExpectation {m : ℕ} (p : LQControlParameters m) {Ω : Type*}
    [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    (noise : CorrelatedWhiteNoise Ω p.rho) (P : Matrix (Fin 2) (Fin 2) ℝ)
    (x y : ℝ) {policy : Measure (EuclideanSpace ℝ (Fin m))} [IsProbabilityMeasure policy]
    (h2 : MemLp id 2 policy) :
    Integrable (fun u ↦ condQuadExpectation p noise P x y u) policy := by
  set z := stateVec x y
  set h := (Matrix.transpose (repairedRiccatiH p P)).toEuclideanLin z
  have hint_G : Integrable (fun u : EuclideanSpace ℝ (Fin m) ↦
      ⟪u, (repairedRiccatiG p P).toEuclideanLin u⟫) policy :=
    (InformationTheory.integrable_inner_toEuclideanLin_sub_of_memLp_two h2
      (repairedRiccatiG p P) 0).congr (.of_forall fun u ↦ by simp)
  have hint_h : Integrable (fun u : EuclideanSpace ℝ (Fin m) ↦ (2 : ℝ) * ⟪h, u⟫) policy :=
    (((h2.integrable one_le_two).inner_const h).const_mul (2 : ℝ)).congr
      (.of_forall fun u ↦ by change (2 : ℝ) * ⟪u, h⟫ = (2 : ℝ) * ⟪h, u⟫; rw [real_inner_comm])
  have hpt : (fun u : EuclideanSpace ℝ (Fin m) ↦ condQuadExpectation p noise P x y u) =
      fun u ↦ ⟪z, (repairedRiccatiF p P).toEuclideanLin z⟫ +
        (⟪u, (repairedRiccatiG p P).toEuclideanLin u⟫ + 2 * ⟪h, u⟫) :=
    funext fun u ↦ by rw [condQuadExpectation_eq_repairedRiccati]; ring
  rw [hpt]; exact (integrable_const _).add (hint_G.add hint_h)

private theorem integral_quad_add_const {m : ℕ} (p : LQControlParameters m) {Ω : Type*}
    [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    (noise : CorrelatedWhiteNoise Ω p.rho) (P : Matrix (Fin 2) (Fin 2) ℝ) (c x y : ℝ)
    (u : EuclideanSpace ℝ (Fin m)) :
    (∫ ω : Ω, ⟪stateVec (nextX p x u (noise.wX ω)) (nextY p y (noise.wY ω)),
        P.toEuclideanLin
          (stateVec (nextX p x u (noise.wX ω)) (nextY p y (noise.wY ω)))⟫ + c) =
      condQuadExpectation p noise P x y u + c := by
  rw [integral_add (integrable_quad_nextState p noise P x y u) (integrable_const c),
    integral_const, probReal_univ, one_smul, condQuadExpectation_def]

private theorem bellmanStepObjFromFn_quad_add {m : ℕ} (p : LQControlParameters m) {Ω : Type*}
    [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    (noise : CorrelatedWhiteNoise Ω p.rho) (P : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ)
    (x y : ℝ) {policy : Measure (EuclideanSpace ℝ (Fin m))} [IsProbabilityMeasure policy]
    (h2 : MemLp id 2 policy) :
    bellmanStepObjFromFn p noise
        (fun x' y' ↦ ⟪stateVec x' y', P.toEuclideanLin (stateVec x' y')⟫ + c) x y policy =
      bellmanStepObj p noise P x y policy + (c : EReal) := by
  rw [bellmanStepObjFromFn_def, bellmanStepObj_def]
  simp_rw [integral_quad_add_const p noise P c x y]
  rw [integral_add (integrable_condQuadExpectation p noise P x y h2) (integrable_const c),
    integral_const, probReal_univ, one_smul, EReal.coe_add, add_right_comm]

/-- One-step Bellman KL identity: when the next-period value function is
`x' y' ↦ ⟪stateVec x' y', P_{t+1} (stateVec x' y')⟫ + c_{t+1}`, `bellmanStepObjFromFn` decomposes
into `p.lam * klDiv policy (optimalFeedbackPolicy p t x y)` plus the current-period Riccati value
and cumulative entropy constant. -/
theorem thm_general_step_identity {m : ℕ} (p : LQControlParameters m) {Ω : Type*}
    [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    (noise : CorrelatedWhiteNoise Ω p.rho) {t : ℕ} (ht : t < p.T)
    (hG : (repairedRiccatiG p (repairedRiccatiMatrix p (t + 1))).PosDef) (hlam : 0 < p.lam)
    (x y : ℝ) {policy : Measure (EuclideanSpace ℝ (Fin m))} [IsProbabilityMeasure policy]
    (h2 : MemLp id 2 policy) :
    bellmanStepObjFromFn p noise
        (fun x' y' ↦ ⟪stateVec x' y',
          (repairedRiccatiMatrix p (t + 1)).toEuclideanLin (stateVec x' y')⟫ +
          optimalEntropyConstant p (t + 1))
        x y policy =
      (p.lam : EReal) * (InformationTheory.klDiv policy (optimalFeedbackPolicy p t x y) : EReal) +
        (((⟪stateVec x y, (repairedRiccatiMatrix p t).toEuclideanLin (stateVec x y)⟫ +
          optimalEntropyConstant p t : ℝ) : EReal)) := by
  set P := repairedRiccatiMatrix p (t + 1)
  rw [bellmanStepObjFromFn_quad_add p noise P (optimalEntropyConstant p (t + 1)) x y h2,
    bellmanStepObj_eq_klDiv_add p noise P hG hlam x y h2, optimalFeedbackPolicy_def,
    add_assoc, ← EReal.coe_add, ← repairedRiccatiMatrix_step p ht]
  congr 2; linarith [optimalEntropyConstant_step p ht]

private theorem integrable_condQuadExpectation_add {m : ℕ} (p : LQControlParameters m) {Ω : Type*}
    [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    (noise : CorrelatedWhiteNoise Ω p.rho) (P : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ)
    (x y : ℝ) {policy : Measure (EuclideanSpace ℝ (Fin m))} [IsProbabilityMeasure policy]
    (h2 : MemLp id 2 policy) :
    Integrable (fun u ↦ ∫ ω : Ω,
      ⟪stateVec (nextX p x u (noise.wX ω)) (nextY p y (noise.wY ω)),
        P.toEuclideanLin
          (stateVec (nextX p x u (noise.wX ω)) (nextY p y (noise.wY ω)))⟫ + c) policy := by
  simp_rw [integral_quad_add_const p noise P c x y]
  exact (integrable_condQuadExpectation p noise P x y h2).add (integrable_const c)

/-- Backward-induction closed form for `optimalBellmanValue` for all `t ≤ p.T`. -/
theorem optimalBellmanValue_eq_repairedRiccati {m : ℕ} (p : LQControlParameters m) {Ω : Type*}
    [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    (noise : CorrelatedWhiteNoise Ω p.rho) {t : ℕ} (ht : t ≤ p.T)
    (hG : ∀ k ∈ Finset.Ico t p.T, (repairedRiccatiG p (repairedRiccatiMatrix p (k + 1))).PosDef)
    (hlam : 0 < p.lam) (x y : ℝ) :
    optimalBellmanValue p noise t x y =
      ⟪stateVec x y, (repairedRiccatiMatrix p t).toEuclideanLin (stateVec x y)⟫ +
        optimalEntropyConstant p t := by
  induction hd : p.T - t using Nat.strong_induction_on generalizing t x y with
  | ind d ih =>
      rcases eq_or_lt_of_le ht with rfl | hlt
      · simp
      · have hG1 : ∀ k ∈ Finset.Ico (t + 1) p.T,
            (repairedRiccatiG p (repairedRiccatiMatrix p (k + 1))).PosDef :=
          fun k hk ↦ hG k (Finset.mem_Ico.mpr
            ⟨Nat.le_of_succ_le (Finset.mem_Ico.mp hk).1, (Finset.mem_Ico.mp hk).2⟩)
        have hIH : optimalBellmanValue p noise (t + 1) =
            fun x' y' ↦ ⟪stateVec x' y',
              (repairedRiccatiMatrix p (t + 1)).toEuclideanLin (stateVec x' y')⟫ +
              optimalEntropyConstant p (t + 1) :=
          funext fun x' ↦ funext fun y' ↦ ih (p.T - (t + 1)) (by omega) hlt hG1 x' y' rfl
        have hGt := hG t (Finset.mem_Ico.mpr ⟨le_rfl, hlt⟩)
        set val : ℝ := ⟪stateVec x y, (repairedRiccatiMatrix p t).toEuclideanLin (stateVec x y)⟫ +
          optimalEntropyConstant p t
        have h_le : (val : EReal) ≤ ⨅ pol : {μ : Measure (EuclideanSpace ℝ (Fin m)) //
            IsProbabilityMeasure μ ∧ MemLp id 2 μ},
            bellmanStepObjFromFn p noise (optimalBellmanValue p noise (t + 1)) x y pol.1 := by
          refine le_iInf fun pol ↦ ?_
          have hprob : IsProbabilityMeasure pol.1 := pol.2.1
          rw [hIH, thm_general_step_identity p noise hlt hGt hlam x y pol.2.2]
          exact le_add_of_nonneg_left
            (mul_nonneg (EReal.coe_nonneg.mpr hlam.le) (EReal.coe_ennreal_nonneg _))
        have h_ge : (⨅ pol : {μ : Measure (EuclideanSpace ℝ (Fin m)) //
            IsProbabilityMeasure μ ∧ MemLp id 2 μ},
            bellmanStepObjFromFn p noise (optimalBellmanValue p noise (t + 1)) x y pol.1) ≤
            (val : EReal) := by
          let polStar : {μ : Measure (EuclideanSpace ℝ (Fin m)) //
              IsProbabilityMeasure μ ∧ MemLp id 2 μ} :=
            ⟨optimalFeedbackPolicy p t x y, inferInstance, memLp_two_optimalFeedbackPolicy p t x y⟩
          refine (iInf_le _ polStar).trans_eq ?_
          rw [hIH, thm_general_step_identity p noise hlt hGt hlam x y polStar.2.2]
          dsimp only [polStar, val]; simp
        rw [optimalBellmanValue_step p noise hlt x y, le_antisymm h_ge h_le, EReal.toReal_coe]

/-- The optimal Gaussian feedback policy `optimalFeedbackPolicy` is admissible on `[t₀, p.T)`. -/
theorem isAdmissiblePolicy_optimalFeedbackPolicy {m : ℕ} (p : LQControlParameters m) {Ω : Type*}
    [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    (noise : CorrelatedWhiteNoise Ω p.rho) {t₀ : ℕ}
    (hG : ∀ k ∈ Finset.Ico t₀ p.T, (repairedRiccatiG p (repairedRiccatiMatrix p (k + 1))).PosDef)
    (hlam : 0 < p.lam) :
    IsAdmissiblePolicy p noise t₀ (optimalFeedbackPolicy p) ∧
      ∀ t, t₀ ≤ t → t ≤ p.T → ∀ x y : ℝ,
        policyValue p noise (optimalFeedbackPolicy p) t x y =
          ⟪stateVec x y, (repairedRiccatiMatrix p t).toEuclideanLin (stateVec x y)⟫ +
            optimalEntropyConstant p t := by
  suffices h : ∀ d : ℕ, ∀ t : ℕ, p.T - t = d → t₀ ≤ t → t ≤ p.T →
      (∀ x y : ℝ, policyValue p noise (optimalFeedbackPolicy p) t x y =
        ⟪stateVec x y, (repairedRiccatiMatrix p t).toEuclideanLin (stateVec x y)⟫ +
          optimalEntropyConstant p t) ∧
      (t < p.T → ∀ x y : ℝ,
        IsProbabilityMeasure (optimalFeedbackPolicy p t x y) ∧
        MemLp id 2 (optimalFeedbackPolicy p t x y) ∧
        InformationTheory.relDiffEntropy volume (optimalFeedbackPolicy p t x y) ≠ ⊥ ∧
        (∀ u, Integrable (fun ω ↦ policyValue p noise (optimalFeedbackPolicy p) (t + 1)
          (nextX p x u (noise.wX ω)) (nextY p y (noise.wY ω))) volume) ∧
        Integrable (fun u ↦ ∫ ω, policyValue p noise (optimalFeedbackPolicy p) (t + 1)
          (nextX p x u (noise.wX ω)) (nextY p y (noise.wY ω)))
          (optimalFeedbackPolicy p t x y)) by
    refine ⟨fun t ht x y ↦ (h (p.T - t) t rfl (Finset.mem_Ico.mp ht).1
        (Finset.mem_Ico.mp ht).2.le).2 (Finset.mem_Ico.mp ht).2 x y,
      fun t ht₀ ht x y ↦ (h (p.T - t) t rfl ht₀ ht).1 x y⟩
  intro d; induction d using Nat.strong_induction_on with
  | ind d ih =>
      intro t hd ht₀ ht
      rcases eq_or_lt_of_le ht with rfl | hlt
      · exact ⟨fun x y ↦ by simp, fun hlt ↦ absurd hlt (lt_irrefl _)⟩
      · have hGt := hG t (Finset.mem_Ico.mpr ⟨ht₀, hlt⟩)
        have hIH := (ih (p.T - (t + 1)) (by omega) (t + 1) rfl (by omega) hlt).1
        have hfn : policyValue p noise (optimalFeedbackPolicy p) (t + 1) =
            fun x' y' ↦ ⟪stateVec x' y',
              (repairedRiccatiMatrix p (t + 1)).toEuclideanLin (stateVec x' y')⟫ +
              optimalEntropyConstant p (t + 1) := funext fun x' ↦ funext fun y' ↦ hIH x' y'
        refine ⟨fun x y ↦ ?_, fun _ x y ↦ ?_⟩
        · rw [policyValue_step p noise (optimalFeedbackPolicy p) hlt x y, hfn,
            thm_general_step_identity p noise hlt hGt hlam x y
              (memLp_two_optimalFeedbackPolicy p t x y),
            InformationTheory.klDiv_self, EReal.coe_ennreal_zero, mul_zero, zero_add,
            EReal.toReal_coe]
        · have hS : ((p.lam / 2) •
              (repairedRiccatiG p (repairedRiccatiMatrix p (t + 1)))⁻¹).PosDef :=
            hGt.inv.smul (half_pos hlam)
          refine ⟨inferInstance, memLp_two_optimalFeedbackPolicy p t x y, ?_, fun u ↦ ?_, ?_⟩
          · rw [optimalFeedbackPolicy_def, ← InformationTheory.multivariateDiffEntropy_def,
              InformationTheory.multivariateDiffEntropy_multivariateGaussian _ hS]
            exact EReal.coe_ne_bot _
          · rw [hfn]; exact (integrable_quad_nextState p noise _ x y u).add (integrable_const _)
          · rw [hfn]
            exact integrable_condQuadExpectation_add p noise _ _ x y
              (memLp_two_optimalFeedbackPolicy p t x y)

/-- Every admissible Markov feedback policy achieves at least `optimalBellmanValue`. -/
theorem optimalBellmanValue_le_policyValue {m : ℕ} (p : LQControlParameters m) {Ω : Type*}
    [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    (noise : CorrelatedWhiteNoise Ω p.rho) {t₀ : ℕ}
    (hG : ∀ k ∈ Finset.Ico t₀ p.T, (repairedRiccatiG p (repairedRiccatiMatrix p (k + 1))).PosDef)
    (hlam : 0 < p.lam) {pol : ℕ → ℝ → ℝ → Measure (EuclideanSpace ℝ (Fin m))}
    (hpol : IsAdmissiblePolicy p noise t₀ pol) {t : ℕ} (ht₀ : t₀ ≤ t) (ht : t ≤ p.T) (x y : ℝ) :
    optimalBellmanValue p noise t x y ≤ policyValue p noise pol t x y := by
  induction hd : p.T - t using Nat.strong_induction_on generalizing t x y with
  | ind d ih =>
      rcases eq_or_lt_of_le ht with rfl | hlt
      · simp
      · obtain ⟨hprob, h2, hent_bot, hint_ω_pol, hint_u_pol⟩ :=
          hpol t (Finset.mem_Ico.mpr ⟨ht₀, hlt⟩) x y
        have hG_t : ∀ k ∈ Finset.Ico t p.T,
            (repairedRiccatiG p (repairedRiccatiMatrix p (k + 1))).PosDef :=
          fun k hk ↦ hG k (Finset.mem_Ico.mpr
            ⟨ht₀.trans (Finset.mem_Ico.mp hk).1, (Finset.mem_Ico.mp hk).2⟩)
        have hG1 : ∀ k ∈ Finset.Ico (t + 1) p.T,
            (repairedRiccatiG p (repairedRiccatiMatrix p (k + 1))).PosDef :=
          fun k hk ↦ hG_t k (Finset.mem_Ico.mpr
            ⟨Nat.le_of_succ_le (Finset.mem_Ico.mp hk).1, (Finset.mem_Ico.mp hk).2⟩)
        have hopt1 : optimalBellmanValue p noise (t + 1) =
            fun x' y' ↦ ⟪stateVec x' y',
              (repairedRiccatiMatrix p (t + 1)).toEuclideanLin (stateVec x' y')⟫ +
              optimalEntropyConstant p (t + 1) :=
          funext fun x' ↦ funext fun y' ↦
            optimalBellmanValue_eq_repairedRiccati p noise hlt hG1 hlam x' y'
        have hint_ω_opt : ∀ u, Integrable (fun ω ↦ optimalBellmanValue p noise (t + 1)
            (nextX p x u (noise.wX ω)) (nextY p y (noise.wY ω))) volume := fun u ↦ by
          rw [hopt1]; exact (integrable_quad_nextState p noise _ x y u).add (integrable_const _)
        have hint_u_opt : Integrable (fun u ↦ ∫ ω, optimalBellmanValue p noise (t + 1)
            (nextX p x u (noise.wX ω)) (nextY p y (noise.wY ω))) (pol t x y) := by
          rw [hopt1]; exact integrable_condQuadExpectation_add p noise _ _ x y h2
        have hint_le : (∫ u, (∫ ω, optimalBellmanValue p noise (t + 1)
            (nextX p x u (noise.wX ω)) (nextY p y (noise.wY ω))) ∂(pol t x y)) ≤
            ∫ u, (∫ ω, policyValue p noise pol (t + 1)
              (nextX p x u (noise.wX ω)) (nextY p y (noise.wY ω))) ∂(pol t x y) :=
          integral_mono hint_u_opt hint_u_pol fun u ↦
            integral_mono (hint_ω_opt u) (hint_ω_pol u) fun ω ↦
              ih (p.T - (t + 1)) (by omega) (by omega) hlt _ _ rfl
        have hent_top : InformationTheory.relDiffEntropy volume (pol t x y) ≠ ⊤ := by
          rw [← InformationTheory.multivariateDiffEntropy_def]
          exact InformationTheory.multivariateDiffEntropy_ne_top_of_memLp_two h2
        lift InformationTheory.relDiffEntropy volume (pol t x y) to ℝ using
          ⟨hent_top, hent_bot⟩ with r_ent hr_ent
        have hGt := hG t (Finset.mem_Ico.mpr ⟨ht₀, hlt⟩)
        set c : ℝ := ⟪stateVec x y, (repairedRiccatiMatrix p t).toEuclideanLin (stateVec x y)⟫ +
          optimalEntropyConstant p t
        have hstep_opt : bellmanStepObjFromFn p noise (optimalBellmanValue p noise (t + 1))
            x y (pol t x y) = (p.lam : EReal) * (InformationTheory.klDiv (pol t x y)
              (optimalFeedbackPolicy p t x y) : EReal) + (c : EReal) := by
          rw [hopt1, thm_general_step_identity p noise hlt hGt hlam x y h2]
        have hkl_top : InformationTheory.klDiv (pol t x y) (optimalFeedbackPolicy p t x y) ≠ ⊤ := by
          intro htop
          rw [htop, EReal.coe_ennreal_top, EReal.mul_top_of_pos (EReal.coe_pos.mpr hlam),
            EReal.top_add_coe, bellmanStepObjFromFn_def, ← hr_ent, ← EReal.coe_neg,
            ← EReal.coe_mul, ← EReal.coe_add] at hstep_opt
          exact EReal.coe_ne_top _ hstep_opt
        lift InformationTheory.klDiv (pol t x y) (optimalFeedbackPolicy p t x y) to ℝ≥0 using
          hkl_top with d hd
        have hbell_le : c ≤ (bellmanStepObjFromFn p noise (optimalBellmanValue p noise (t + 1))
            x y (pol t x y)).toReal := by
          rw [hstep_opt, show ((d : ℝ≥0) : EReal) = ((d : ℝ) : EReal) from rfl,
            ← EReal.coe_mul, ← EReal.coe_add, EReal.toReal_coe]
          exact le_add_of_nonneg_left (mul_nonneg hlam.le d.coe_nonneg)
        rw [optimalBellmanValue_eq_repairedRiccati p noise ht hG_t hlam x y,
          policyValue_step p noise pol hlt x y]
        refine hbell_le.trans ?_
        rw [bellmanStepObjFromFn_def, bellmanStepObjFromFn_def, ← hr_ent, ← EReal.coe_neg,
          ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add, EReal.toReal_coe, EReal.toReal_coe]
        linarith

/-- Bellman's principle of optimality: the multi-period dynamic programming value function
`optimalValueFunction` coincides with `optimalBellmanValue`. -/
theorem optimalValueFunction_eq_optimalBellmanValue {m : ℕ} (p : LQControlParameters m) {Ω : Type*}
    [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    (noise : CorrelatedWhiteNoise Ω p.rho) {t : ℕ} (ht : t ≤ p.T)
    (hG : ∀ k ∈ Finset.Ico t p.T, (repairedRiccatiG p (repairedRiccatiMatrix p (k + 1))).PosDef)
    (hlam : 0 < p.lam) (x y : ℝ) :
    optimalValueFunction p noise t x y = optimalBellmanValue p noise t x y := by
  obtain ⟨hadm, hval⟩ := isAdmissiblePolicy_optimalFeedbackPolicy p noise hG hlam
  let polStar : {pol : ℕ → ℝ → ℝ → Measure (EuclideanSpace ℝ (Fin m)) //
      IsAdmissiblePolicy p noise t pol} := ⟨optimalFeedbackPolicy p, hadm⟩
  have hne : Nonempty {pol : ℕ → ℝ → ℝ → Measure (EuclideanSpace ℝ (Fin m)) //
      IsAdmissiblePolicy p noise t pol} := ⟨polStar⟩
  have hbdd : BddBelow (Set.range fun pol :
      {pol : ℕ → ℝ → ℝ → Measure (EuclideanSpace ℝ (Fin m)) //
        IsAdmissiblePolicy p noise t pol} ↦ policyValue p noise pol.1 t x y) :=
    ⟨optimalBellmanValue p noise t x y, fun r ⟨pol, hr⟩ ↦
      hr ▸ optimalBellmanValue_le_policyValue p noise hG hlam pol.2 le_rfl ht x y⟩
  refine le_antisymm ?_ (le_ciInf fun pol ↦
    optimalBellmanValue_le_policyValue p noise hG hlam pol.2 le_rfl ht x y)
  refine (@ciInf_le _ _ _ _ hbdd polStar).trans_eq ?_
  rw [hval t le_rfl ht x y, optimalBellmanValue_eq_repairedRiccati p noise ht hG hlam x y]

/-- Multi-period dynamic programming verification: for every `t ≤ p.T`, `optimalValueFunction`
equals `⟪stateVec x y, (repairedRiccatiMatrix p t).toEuclideanLin (stateVec x y)⟫ +`
`optimalEntropyConstant p t`, and for `t < p.T`, `optimalFeedbackPolicy p t x y` is the unique
minimizer of the one-step Bellman equation across square-integrable probability measures. -/
theorem thm_general_repaired {m : ℕ} (p : LQControlParameters m) {Ω : Type*}
    [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    (noise : CorrelatedWhiteNoise Ω p.rho) {t : ℕ} (ht : t ≤ p.T)
    (hG : ∀ k ∈ Finset.Ico t p.T, (repairedRiccatiG p (repairedRiccatiMatrix p (k + 1))).PosDef)
    (hlam : 0 < p.lam) (x y : ℝ) :
    optimalValueFunction p noise t x y =
        ⟪stateVec x y, (repairedRiccatiMatrix p t).toEuclideanLin (stateVec x y)⟫ +
          optimalEntropyConstant p t ∧
      (t < p.T →
        ∀ (policy : Measure (EuclideanSpace ℝ (Fin m))) [IsProbabilityMeasure policy],
          MemLp id 2 policy →
          (((optimalValueFunction p noise t x y : ℝ) : EReal)) ≤
            bellmanStepObjFromFn p noise (optimalValueFunction p noise (t + 1)) x y policy ∧
          (bellmanStepObjFromFn p noise (optimalValueFunction p noise (t + 1)) x y policy =
            ((optimalValueFunction p noise t x y : ℝ) : EReal) ↔
            policy = optimalFeedbackPolicy p t x y)) := by
  have hV : optimalValueFunction p noise t x y =
      ⟪stateVec x y, (repairedRiccatiMatrix p t).toEuclideanLin (stateVec x y)⟫ +
        optimalEntropyConstant p t := by
    rw [optimalValueFunction_eq_optimalBellmanValue p noise ht hG hlam x y,
      optimalBellmanValue_eq_repairedRiccati p noise ht hG hlam x y]
  refine ⟨hV, fun hlt policy hprob h2 ↦ ?_⟩
  have hG1 : ∀ k ∈ Finset.Ico (t + 1) p.T,
      (repairedRiccatiG p (repairedRiccatiMatrix p (k + 1))).PosDef :=
    fun k hk ↦ hG k (Finset.mem_Ico.mpr
      ⟨Nat.le_of_succ_le (Finset.mem_Ico.mp hk).1, (Finset.mem_Ico.mp hk).2⟩)
  have hV1 : optimalValueFunction p noise (t + 1) =
      fun x' y' ↦ ⟪stateVec x' y',
        (repairedRiccatiMatrix p (t + 1)).toEuclideanLin (stateVec x' y')⟫ +
        optimalEntropyConstant p (t + 1) := funext fun x' ↦ funext fun y' ↦ by
    rw [optimalValueFunction_eq_optimalBellmanValue p noise hlt hG1 hlam x' y',
      optimalBellmanValue_eq_repairedRiccati p noise hlt hG1 hlam x' y']
  have hGt := hG t (Finset.mem_Ico.mpr ⟨le_rfl, hlt⟩)
  rw [hV, hV1, thm_general_step_identity p noise hlt hGt hlam x y h2]
  set D : ℝ≥0∞ := InformationTheory.klDiv policy (optimalFeedbackPolicy p t x y)
  set c : ℝ := ⟪stateVec x y, (repairedRiccatiMatrix p t).toEuclideanLin (stateVec x y)⟫ +
    optimalEntropyConstant p t
  refine ⟨le_add_of_nonneg_left
    (mul_nonneg (EReal.coe_nonneg.mpr hlam.le) (EReal.coe_ennreal_nonneg D)), ?_⟩
  have hiff : (p.lam : EReal) * (D : EReal) + (c : EReal) = (c : EReal) ↔ D = 0 := by
    induction D using ENNReal.recTopCoe with
    | top => simp [EReal.mul_top_of_pos (EReal.coe_pos.mpr hlam)]
    | coe d =>
        rw [show ((d : ℝ≥0) : EReal) = ((d : ℝ) : EReal) from rfl, ← EReal.coe_mul,
          ← EReal.coe_add, EReal.coe_eq_coe_iff]
        simp [hlam.ne']
  exact hiff.trans InformationTheory.klDiv_eq_zero_iff

/-- Cumulative entropy constant written using the un-correlated `paperRiccatiG` sequence. -/
def paperEntropyConstant {m : ℕ} (p : LQControlParameters m) (t : ℕ) : ℝ :=
  (p.lam / 2) * ∑ k ∈ Finset.Ico t p.T,
    ((m : ℝ) * Real.log (1 / (Real.pi * p.lam)) +
      Real.log (paperRiccatiG p (paperRiccatiMatrix p (k + 1))).det)

/-- Value function formula written using `paperRiccatiMatrix` (where off-diagonal entries omit the
noise correlation factor `rho`). -/
def paperGeneralValue {m : ℕ} (p : LQControlParameters m) (t : ℕ) (x y : ℝ) : ℝ :=
  ⟪stateVec x y, (paperRiccatiMatrix p t).toEuclideanLin (stateVec x y)⟫ +
    paperEntropyConstant p t

/-- Counterexample refuting the un-correlated multi-period Riccati value formula: on
`correlatedWhiteNoiseStd 0` with `C = 1, cBar = 1, rho = 0, QT = mat2 1 (-1) (-1) 1`, all
non-degeneracy hypotheses hold, yet `paperGeneralValue` differs from `optimalValueFunction`. -/
theorem thm_general_paper_counterexample :
    ∃ (p : LQControlParameters 1) (hρ : p.rho ^ 2 ≤ 1) (x y : ℝ),
      p.C = 1 ∧ p.cBar = 1 ∧ p.rho = 0 ∧ p.QT = mat2 1 (-1) (-1) 1 ∧
      (∀ k ∈ Finset.Ico 0 p.T,
        (repairedRiccatiG p (repairedRiccatiMatrix p (k + 1))).PosDef) ∧
      0 < p.lam ∧
      optimalValueFunction p (correlatedWhiteNoiseStd p.rho hρ) 0 x y ≠
        paperGeneralValue p 0 x y := by
  let p : LQControlParameters 1 :=
    { T := 1, A := 2, B := WithLp.toLp 2 (fun _ ↦ 1), C := 1,
      D := WithLp.toLp 2 (fun _ ↦ 1), aBar := 1, cBar := 1, rho := 0, lam := 1,
      QT := mat2 1 (-1) (-1) 1 }
  have hρ : p.rho ^ 2 ≤ 1 := by norm_num [p]
  have hG : ∀ k ∈ Finset.Ico 0 p.T,
      (repairedRiccatiG p (repairedRiccatiMatrix p (k + 1))).PosDef := fun k hk ↦ by
    obtain rfl : k = 0 := by simp [p] at hk; omega
    rw [repairedRiccatiMatrix_terminal p]
    exact repairedRiccatiG_posDef_fin_one p (by norm_num [p]) (Or.inl (by norm_num [p]))
  refine ⟨p, hρ, 1, 1, rfl, rfl, rfl, rfl, hG, by norm_num [p], ?_⟩
  have hval := (thm_general_repaired p (correlatedWhiteNoiseStd p.rho hρ)
    (Nat.zero_le p.T) hG (by norm_num [p]) 1 1).1
  rw [hval, paperGeneralValue]
  have hent : optimalEntropyConstant p 0 = paperEntropyConstant p 0 := by
    rw [optimalEntropyConstant_def, paperEntropyConstant]
    congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain rfl : k = 0 := by simp [p] at hk; omega
    simp [p, repairedRiccatiG_eq, paperRiccatiG_eq]
  have hmat : ⟪stateVec 1 1, (repairedRiccatiMatrix p 0).toEuclideanLin (stateVec 1 1)⟫ -
      ⟪stateVec 1 1, (paperRiccatiMatrix p 0).toEuclideanLin (stateVec 1 1)⟫ = 2 := by
    have hP0_rep : repairedRiccatiMatrix p 0 = repairedRiccatiStep p p.QT := by
      rw [repairedRiccatiMatrix_step p (by simp [p]), repairedRiccatiMatrix_terminal]
    have hP0_pap : paperRiccatiMatrix p 0 = paperRiccatiStep p p.QT := by
      rw [paperRiccatiMatrix_step p (by simp [p]), paperRiccatiMatrix_terminal]
    have hH : repairedRiccatiH p p.QT = paperRiccatiH p p.QT := by
      ext i j; fin_cases i <;> simp [p]
    have hGeq : repairedRiccatiG p p.QT = paperRiccatiG p p.QT := by
      rw [repairedRiccatiG_eq, paperRiccatiG_eq]
    rw [hP0_rep, hP0_pap, repairedRiccatiStep_def, paperRiccatiStep_def, hH, hGeq,
      ← inner_sub_right, ← LinearMap.sub_apply, ← map_sub Matrix.toEuclideanLin,
      sub_sub_sub_cancel_right, inner_matrix_stateVec]
    simp only [Matrix.sub_apply, repairedRiccatiF_00, repairedRiccatiF_01, repairedRiccatiF_10,
      repairedRiccatiF_11, paperRiccatiF_00, paperRiccatiF_01, paperRiccatiF_10,
      paperRiccatiF_11]
    norm_num [p]
  intro heq; linarith

end Papers.arxiv_2412_05906
