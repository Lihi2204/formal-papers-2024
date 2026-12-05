module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akhil S Anand, Arash Bahari Kordabad, Mario
   Zanon, Sebastien Gros, "Optimality Conditions for Model Predictive Control: Rethinking
   Predictive Model Design", arXiv:2412.18268, https://arxiv.org/abs/2412.18268. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_18268.MPCOptimality

import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Intended-Domain Witnesses, Expectation-Model Suboptimality, and Errata Counterexample

This module provides concrete intended-domain witnesses and counterexamples for Anand, Kordabad,
Zanon, and Gros (`arXiv:2412.18268`), proved under standard Lean axioms:

1. **Joint non-vacuity witness (`nondegenerate_mpc_joint_witness`)**: a non-degenerate stochastic
   MDP (`ρ` genuinely non-deterministic) paired with a distinct deterministic predictive model
   `f(s, a)` (`ρHat ≠ ρ`) on compact state and action spaces, satisfying every hypothesis of
   Assumption 1 (`IsTechnicalAssumption1`), Theorem 1 (`theorem1_necessary_sufficient_condition`),
   and Corollary 3 (`corollary3_deterministic_mpc`), with non-constant value functions and
   non-zero potential shaping `lam`.
2. **Expectation-based predictive model suboptimality (`expectationModel`,
   `exists_expectation_model_suboptimal`)**: a stochastic MDP on the compact interval
   `[-1, 1] ⊆ ℝ` with non-quadratic stage cost showing that the conventional expectation model
   `f(s, a) = \mathbb{E}_{\rho}[s_+ \mid s, a]` (`\eqref{eq:E:Fitting}`) fails to yield an
   optimal policy for the true MDP (Section 2.2 and Section 4).
3. **Compiling counterexample for `README.md#formalization-notes`
   (`exists_modifiedBellman_fails_with_true_rho`)**:
   demonstrating that using `\mathbb{E}_{\rho}` instead of `\mathbb{E}_{\hat{\rho}}` in
   `\Lambda(s, a)` (`Eq. (11)` / `\eqref{eq:Lambda}` and `Eq. (17)` / `\eqref{eq:storage}`)
   violates the modified Bellman equation (`Eq. (12)` / `\eqref{eq:modified_bellman}`).

## Main declarations

* `Papers.«arxiv-2412.18268».nondegenerate_mpc_joint_witness`
* `Papers.«arxiv-2412.18268».expectationModel`
* `Papers.«arxiv-2412.18268».exists_expectation_model_suboptimal`
* `Papers.«arxiv-2412.18268».paperRawStorageDiff`
* `Papers.«arxiv-2412.18268».exists_modifiedBellman_fails_with_true_rho`

## Source correspondence

* Section 2.2 (`\eqref{eq:E:Fitting}`) and Section 4 (`\ref{sec:discussions}`):
  `expectationModel`, `exists_expectation_model_suboptimal`.
* Section 3 (`\ref{assum:technical_assumption}`) and Section 3.1
  (`\ref{Th:necesary_condition}`, `\ref{eq:ConditionFull}`): `nondegenerate_mpc_joint_witness`.
* Section 3.1, `Eq. (19)` (`\eqref{eq:Lambda}`), `Eq. (20)` (`\eqref{eq:modified_bellman}`),
  and `Eq. (41)` (`\eqref{eq:storage}`): `paperRawStorageDiff`,
  `exists_modifiedBellman_fails_with_true_rho`.

## Potential Storage Difference Counterexample

* `exists_modifiedBellman_fails_with_true_rho` provides a concrete two-state Markov kernel
  witness where evaluating `\Lambda(s, a)` with `\mathbb{E}_{\rho}` instead of
  `\mathbb{E}_{\hat{\rho}}` falsifies `Eq. (20)` (`\eqref{eq:modified_bellman}`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2412_18268

/-! ## 1. Concrete Non-Degenerate Joint Witness for Theorem 1 and Corollary 3 -/

section NonDegenerateWitness

private def witnessStageCost (s a : Bool) : ℝ :=
  (if s then 2 else 0) + (if a then 1 else 0)

private noncomputable def witnessTrueKernel :
    ProbabilityTheory.Kernel (Bool × Bool) Bool :=
  ProbabilityTheory.Kernel.const (Bool × Bool)
    (((1 / 2 : ENNReal) • Measure.dirac false) + ((1 / 2 : ENNReal) • Measure.dirac true))

private instance instIsMarkovKernelWitnessTrue :
    ProbabilityTheory.IsMarkovKernel witnessTrueKernel := by
  refine ⟨fun _ ↦ ⟨?_⟩⟩
  simp [witnessTrueKernel, ENNReal.inv_two_add_inv_two]

private def witnessDetModel (s _ : Bool) : Bool := s

private noncomputable def witnessModelKernel :
    ProbabilityTheory.Kernel (Bool × Bool) Bool :=
  ProbabilityTheory.Kernel.deterministic (fun p : Bool × Bool ↦ witnessDetModel p.1 p.2)
    (measurable_fst : Measurable (fun p : Bool × Bool ↦ witnessDetModel p.1 p.2))

private lemma integral_witnessTrueKernel (g : Bool → ℝ) (p : Bool × Bool) :
    ∫ s', g s' ∂(witnessTrueKernel p) = (1 / 2 : ℝ) * g false + (1 / 2 : ℝ) * g true := by
  have hint1 : MeasureTheory.Integrable g ((1 / 2 : ENNReal) • Measure.dirac false) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  have hint2 : MeasureTheory.Integrable g ((1 / 2 : ENNReal) • Measure.dirac true) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  simp only [witnessTrueKernel, Kernel.const_apply]
  rw [MeasureTheory.integral_add_measure hint1 hint2,
    MeasureTheory.integral_smul_measure, MeasureTheory.integral_smul_measure,
    MeasureTheory.integral_dirac, MeasureTheory.integral_dirac]
  norm_num

private noncomputable def witnessTrueBellman :
    BellmanSolution witnessTrueKernel witnessStageCost (1 / 2 : ℝ) where
  QStar s a := (if s then 3 else 1) + (if a then 1 else 0)
  VStar s := if s then 3 else 1
  πStar _ := false
  integrable_V _ _ := by
    have hint1 : MeasureTheory.Integrable (fun s : Bool ↦ if s then (3 : ℝ) else 1)
        ((1 / 2 : ENNReal) • Measure.dirac false) :=
      (integrable_dirac (by simp)).smul_measure (by norm_num)
    have hint2 : MeasureTheory.Integrable (fun s : Bool ↦ if s then (3 : ℝ) else 1)
        ((1 / 2 : ENNReal) • Measure.dirac true) :=
      (integrable_dirac (by simp)).smul_measure (by norm_num)
    simp only [witnessTrueKernel, Kernel.const_apply]
    exact hint1.add_measure hint2
  bellman_Q s a := by
    rw [integral_witnessTrueKernel]
    dsimp only [witnessStageCost]
    cases s <;> cases a <;> norm_num
  bellman_V s := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨a, rfl⟩
      cases s <;> cases a <;> norm_num
    · intro b hb
      have h0 : b ≤ (if s then (3 : ℝ) else 1) + (if false then 1 else 0) := hb ⟨false, rfl⟩
      cases s <;> simp at h0 ⊢ <;> linarith
  bellman_π s := by
    cases s <;> norm_num

private noncomputable def witnessModelBellman :
    BellmanSolution witnessModelKernel witnessStageCost (1 / 2 : ℝ) :=
  detMPCBellmanSolution witnessDetModel measurable_fst witnessStageCost (1 / 2 : ℝ)
    (fun s a ↦ (if s then 4 else 0) + (if a then 1 else 0))
    (fun s ↦ if s then 4 else 0)
    (fun _ ↦ false)
    (fun s a ↦ by cases s <;> cases a <;> norm_num [witnessStageCost, witnessDetModel])
    (fun s ↦ by
      refine ⟨?_, ?_⟩
      · rintro _ ⟨a, rfl⟩
        cases s <;> cases a <;> norm_num
      · intro b hb
        have h0 : b ≤ (if s then (4 : ℝ) else 0) + (if false then 1 else 0) := hb ⟨false, rfl⟩
        cases s <;> simp at h0 ⊢ <;> linarith)
    (fun s ↦ by cases s <;> norm_num)

private lemma witnessModelBellman_QStar (s a : Bool) :
    witnessModelBellman.QStar s a = (if s then 4 else 0) + (if a then 1 else 0) :=
  rfl

private lemma witnessModelBellman_VStar (s : Bool) :
    witnessModelBellman.VStar s = if s then 4 else 0 :=
  rfl

/-- **Joint intended-domain non-vacuity witness**: there exist a non-degenerate stochastic
Markov kernel `ρ` (`ρ (s, a) {false} = 1/2`, `ρ (s, a) {true} = 1/2`), a distinct deterministic
predictive model `f(s, a)`, and Bellman solutions `sol` and `solHat` on compact state/action
spaces that jointly satisfy Assumption 1 (`IsTechnicalAssumption1`), the sandwich condition of
Theorem 1 (`theorem1_necessary_sufficient_condition`), and the deterministic MPC condition of
Corollary 3 (`corollary3_deterministic_mpc`), with non-constant value functions `sol.VStar` and
`solHat.VStar` and non-constant potential shift `lam`. -/
theorem nondegenerate_mpc_joint_witness :
    ∃ (S A : Type) (_ : MeasurableSpace S) (_ : MeasurableSpace A)
      (_ : TopologicalSpace S) (_ : CompactSpace S) (_ : Nonempty S)
      (_ : TopologicalSpace A) (_ : CompactSpace A) (_ : Nonempty A)
      (ρ : ProbabilityTheory.Kernel (S × A) S)
      (_ : ProbabilityTheory.IsMarkovKernel ρ)
      (f : S → A → S) (hf : Measurable (fun p : S × A ↦ f p.1 p.2))
      (L : S → A → ℝ) (γ : ℝ)
      (sol : BellmanSolution ρ L γ)
      (solHat : BellmanSolution
        (ProbabilityTheory.Kernel.deterministic (fun p : S × A ↦ f p.1 p.2) hf) L γ)
      (α β : ℝ → ℝ) (lam : S → ℝ),
      0 < γ ∧ γ < 1 ∧
      (∃ s₁ s₂, sol.VStar s₁ ≠ sol.VStar s₂) ∧
      (∃ s, solHat.VStar s ≠ sol.VStar s) ∧
      IsTechnicalAssumption1 Set.univ 3 (fun _ s ↦ solHat.VStar s) ∧
      ODE.IsClassK α ∧ ODE.IsClassK β ∧
      (∀ s, modifiedV solHat lam s = sol.VStar s) ∧
      (∀ s a,
        α (trueBellmanAdvantage ρ L γ sol.VStar s a) ≤
          detModelBellmanAdvantage f L γ lam sol.VStar s a ∧
        detModelBellmanAdvantage f L γ lam sol.VStar s a ≤
          β (trueBellmanAdvantage ρ L γ sol.VStar s a)) ∧
      (∀ s, argMinSet (solHat.QStar s) = argMinSet (sol.QStar s)) := by
  let lam : Bool → ℝ := fun s ↦ if s then -1 else 1
  refine ⟨Bool, Bool, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    witnessTrueKernel, inferInstance,
    witnessDetModel, measurable_fst,
    witnessStageCost, (1 / 2 : ℝ),
    witnessTrueBellman, witnessModelBellman,
    id, id, lam,
    by norm_num, by norm_num,
    ⟨false, true, by norm_num [witnessTrueBellman]⟩,
    ⟨false, by norm_num [witnessTrueBellman, witnessModelBellman_VStar]⟩,
    ⟨Set.univ_nonempty, fun s _ k _ ↦
      ⟨4, by cases s <;> norm_num [witnessModelBellman_VStar]⟩⟩,
    ODE.isClassK_id, ODE.isClassK_id,
    fun s ↦ by
      have hmod : modifiedV witnessModelBellman lam s =
          witnessModelBellman.VStar s + lam s := modifiedV_def _ _ _
      change modifiedV witnessModelBellman lam s = witnessTrueBellman.VStar s
      rw [hmod]
      cases s <;> norm_num [witnessTrueBellman, witnessModelBellman_VStar, lam],
    fun s a ↦ ?_,
    fun s ↦ ?_⟩
  · have htrue : trueBellmanAdvantage witnessTrueKernel witnessStageCost (1 / 2 : ℝ)
        witnessTrueBellman.VStar s a = if a then 1 else 0 := by
      rw [trueBellmanAdvantage_eq_advantage, advantage_def]
      cases s <;> cases a <;> norm_num [witnessTrueBellman]
    have hdet : detModelBellmanAdvantage witnessDetModel witnessStageCost (1 / 2 : ℝ)
        lam witnessTrueBellman.VStar s a = if a then 1 else 0 := by
      rw [detModelBellmanAdvantage_def, detStorageDiff_def]
      cases s <;> cases a <;>
        norm_num [witnessStageCost, witnessDetModel, witnessTrueBellman, lam]
    rw [htrue, hdet, id_eq]
    exact ⟨le_rfl, le_rfl⟩
  · ext a
    simp only [mem_argMinSet_iff, witnessModelBellman_QStar, witnessTrueBellman]
    constructor <;> intro h b <;> have hb := h b <;> cases s <;> cases a <;> cases b <;>
      simp at hb ⊢ <;> linarith

end NonDegenerateWitness

/-! ## 2. Expectation-Based Predictive Model Suboptimality (`\eqref{eq:E:Fitting}`) -/

section ExpectationModel

/-- Conventional expectation-based deterministic predictive model
`f(s, a) = \mathbb{E}_{\rho}[s_+ \mid s, a]` (`\eqref{eq:E:Fitting}`). -/
noncomputable def expectationModel {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (ρ : ProbabilityTheory.Kernel (S × A) ℝ) (s : S) (a : A) : ℝ :=
  ∫ s', s' ∂(ρ (s, a))

theorem expectationModel_def {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (ρ : ProbabilityTheory.Kernel (S × A) ℝ) (s : S) (a : A) :
    expectationModel ρ s a = ∫ s', s' ∂(ρ (s, a)) :=
  rfl

private abbrev IntervalState := Set.Icc (-1 : ℝ) 1

private def negOneState : IntervalState := ⟨-1, by norm_num⟩
private def zeroState : IntervalState := ⟨0, by norm_num⟩
private def posOneState : IntervalState := ⟨1, by norm_num⟩

private lemma measurableSet_actionTrue :
    MeasurableSet {p : IntervalState × Bool | p.2 = true} :=
  measurableSet_eq_fun measurable_snd measurable_const

private noncomputable def intervalTrueKernel :
    ProbabilityTheory.Kernel (IntervalState × Bool) IntervalState :=
  ProbabilityTheory.Kernel.piecewise measurableSet_actionTrue
    (ProbabilityTheory.Kernel.const (IntervalState × Bool) (Measure.dirac zeroState))
    (ProbabilityTheory.Kernel.const (IntervalState × Bool)
      (((1 / 2 : ENNReal) • Measure.dirac negOneState) +
        ((1 / 2 : ENNReal) • Measure.dirac posOneState)))

private instance instIsMarkovKernelIntervalTrue :
    ProbabilityTheory.IsMarkovKernel intervalTrueKernel := by
  have hmk : ProbabilityTheory.IsMarkovKernel
      (ProbabilityTheory.Kernel.const (IntervalState × Bool)
        (((1 / 2 : ENNReal) • Measure.dirac negOneState) +
          ((1 / 2 : ENNReal) • Measure.dirac posOneState))) := by
    refine ⟨fun _ ↦ ⟨?_⟩⟩
    simp [ENNReal.inv_two_add_inv_two]
  have _ := hmk
  exact ProbabilityTheory.Kernel.IsMarkovKernel.piecewise

private lemma integral_intervalTrueKernel (g : IntervalState → ℝ)
    (s : IntervalState) (a : Bool) :
    ∫ s', g s' ∂(intervalTrueKernel (s, a)) =
      if a then g zeroState else (1 / 2 : ℝ) * g negOneState + (1 / 2 : ℝ) * g posOneState := by
  simp only [intervalTrueKernel, Kernel.piecewise_apply, mem_ofPred_eq, Kernel.const_apply]
  split_ifs with ha
  · exact MeasureTheory.integral_dirac (f := g) _
  · have hint1 : MeasureTheory.Integrable g ((1 / 2 : ENNReal) • Measure.dirac negOneState) :=
      (integrable_dirac (by simp)).smul_measure (by norm_num)
    have hint2 : MeasureTheory.Integrable g ((1 / 2 : ENNReal) • Measure.dirac posOneState) :=
      (integrable_dirac (by simp)).smul_measure (by norm_num)
    rw [MeasureTheory.integral_add_measure hint1 hint2,
      MeasureTheory.integral_smul_measure, MeasureTheory.integral_smul_measure,
      MeasureTheory.integral_dirac (f := g), MeasureTheory.integral_dirac (f := g)]
    norm_num

/-- **Expectation-based model suboptimality (`\eqref{eq:E:Fitting}`, Section 4)**:
on the compact state interval `[-1, 1] ⊆ ℝ` with non-quadratic stage cost
`L(s, a) = (1 - s^2) + (1/4) · 1_{a = false}`, the expectation-based predictive model
`f(s, a) = \mathbb{E}_{\rho}[s_+ \mid s, a] = 0` (`\eqref{eq:E:Fitting}`) fails to yield the
optimal policy of the true stochastic MDP. -/
theorem exists_expectation_model_suboptimal :
    ∃ (S : Set ℝ) (_ : CompactSpace S) (_ : Nonempty S)
      (ρ : ProbabilityTheory.Kernel (S × Bool) S)
      (_ : ProbabilityTheory.IsMarkovKernel ρ)
      (f : S → Bool → S) (hf : Measurable (fun p : S × Bool ↦ f p.1 p.2))
      (L : S → Bool → ℝ) (γ : ℝ)
      (sol : BellmanSolution ρ L γ)
      (solHat : BellmanSolution
        (ProbabilityTheory.Kernel.deterministic (fun p : S × Bool ↦ f p.1 p.2) hf) L γ),
      (∀ s a, (f s a : ℝ) = ∫ s', (s' : ℝ) ∂(ρ (s, a))) ∧
      (∀ s, argMinSet (solHat.QStar s) ≠ argMinSet (sol.QStar s)) ∧
      (∀ s, solHat.πStar s ∉ argMinSet (sol.QStar s)) := by
  let L' : IntervalState → Bool → ℝ :=
    fun s a ↦ (1 - (s : ℝ) ^ 2) + (if a then 0 else (1 / 4 : ℝ))
  let sol' : BellmanSolution intervalTrueKernel L' (1 / 2 : ℝ) := {
    QStar := fun s a ↦ (1 - (s : ℝ) ^ 2) + (if a then (3 / 4 : ℝ) else (1 / 2 : ℝ))
    VStar := fun s ↦ (1 - (s : ℝ) ^ 2) + (1 / 2 : ℝ)
    πStar := fun _ ↦ false
    integrable_V := fun s a ↦ by
      simp only [intervalTrueKernel, Kernel.piecewise_apply, mem_ofPred_eq, Kernel.const_apply]
      split_ifs
      · exact integrable_dirac (by simp)
      · have hint1 : MeasureTheory.Integrable (fun x : IntervalState ↦ 1 - (x : ℝ) ^ 2 + 1 / 2)
            ((1 / 2 : ENNReal) • Measure.dirac negOneState) :=
          (integrable_dirac (by simp)).smul_measure (by norm_num)
        have hint2 : MeasureTheory.Integrable (fun x : IntervalState ↦ 1 - (x : ℝ) ^ 2 + 1 / 2)
            ((1 / 2 : ENNReal) • Measure.dirac posOneState) :=
          (integrable_dirac (by simp)).smul_measure (by norm_num)
        exact hint1.add_measure hint2
    bellman_Q := fun s a ↦ by
      rw [integral_intervalTrueKernel]
      dsimp only [L', zeroState, negOneState, posOneState]
      cases a <;> norm_num; ring
    bellman_V := fun s ↦ by
      refine ⟨?_, ?_⟩
      · rintro _ ⟨a, rfl⟩
        cases a <;> norm_num
      · intro b hb
        have h0 : b ≤ (1 - (s : ℝ) ^ 2) + (if false then (3 / 4 : ℝ) else (1 / 2 : ℝ)) :=
          hb ⟨false, rfl⟩
        simp only [Bool.false_eq_true, ↓reduceIte] at h0
        exact h0
    bellman_π := fun _ ↦ by norm_num
  }
  let solHat' : BellmanSolution
      (ProbabilityTheory.Kernel.deterministic
        (fun _ : IntervalState × Bool ↦ zeroState) measurable_const)
      L' (1 / 2 : ℝ) :=
    detMPCBellmanSolution (fun _ _ ↦ zeroState) measurable_const L' (1 / 2 : ℝ)
      (fun s a ↦ (1 - (s : ℝ) ^ 2) + (1 : ℝ) + (if a then 0 else (1 / 4 : ℝ)))
      (fun s ↦ (1 - (s : ℝ) ^ 2) + (1 : ℝ))
      (fun _ ↦ true)
      (fun s a ↦ by
        dsimp only [L', zeroState]
        cases a <;> norm_num; ring)
      (fun s ↦ by
        refine ⟨?_, ?_⟩
        · rintro _ ⟨a, rfl⟩
          cases a <;> norm_num
        · intro b hb
          have h0 : b ≤ (1 - (s : ℝ) ^ 2) + (1 : ℝ) + (if true then 0 else (1 / 4 : ℝ)) :=
            hb ⟨true, rfl⟩
          simp only [↓reduceIte, add_zero] at h0
          exact h0)
      (fun _ ↦ by norm_num)
  refine ⟨Set.Icc (-1 : ℝ) 1, inferInstance, ⟨zeroState⟩,
    intervalTrueKernel, inferInstance,
    fun _ _ ↦ zeroState, measurable_const,
    L', (1 / 2 : ℝ), sol', solHat', ?_, ?_, ?_⟩
  · intro s a
    rw [integral_intervalTrueKernel]
    dsimp only [zeroState, negOneState, posOneState]
    cases a <;> norm_num
  · intro s hEq
    have hmem : true ∈ argMinSet (solHat'.QStar s) := solHat'.πStar_mem_argMinSet s
    rw [hEq, sol'.mem_argMinSet_QStar_iff] at hmem
    dsimp only [sol'] at hmem
    norm_num at hmem
  · intro s hmem
    rw [sol'.mem_argMinSet_QStar_iff] at hmem
    have hpi : solHat'.πStar s = true := rfl
    dsimp only [sol'] at hmem
    rw [hpi] at hmem
    norm_num at hmem

end ExpectationModel

/-! ## 3. Compiling Counterexample for `README.md#formalization-notes` (`Eq. (11)` and
`Eq. (17)`) -/

section ErrataCounterexample

/-- Literal storage difference expression `\Lambda^{\mathrm{paper}}(s, a)`
using the true distribution `ρ` as written in `Eq. (11)` (`\eqref{eq:Lambda}`) and `Eq. (17)`
(`\eqref{eq:storage}`) of `arXiv:2412.18268`. -/
noncomputable def paperRawStorageDiff {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (ρ : ProbabilityTheory.Kernel (S × A) S) (γ : ℝ) (lam : S → ℝ) (s : S) (a : A) : ℝ :=
  lam s - γ * ∫ s', lam s' ∂(ρ (s, a))

theorem paperRawStorageDiff_def {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (ρ : ProbabilityTheory.Kernel (S × A) S) (γ : ℝ) (lam : S → ℝ) (s : S) (a : A) :
    paperRawStorageDiff ρ γ lam s a = lam s - γ * ∫ s', lam s' ∂(ρ (s, a)) :=
  rfl

/-- **Erratum counterexample (`Eq. (11)`–`(12)` and `Eq. (17)`)**: on genuine two-state Markov
kernels `ρ` (deterministic transition to `true`) and `ρHat` (deterministic transition to `false`)
with `γ = 1 / 2` and bounded potential `lam(s) = 1_{s = true}`, evaluating `\Lambda(s, a)` with
`\mathbb{E}_{\rho}` instead of `\mathbb{E}_{\hat{\rho}}` violates the modified Bellman
equality `Eq. (12)` (`\eqref{eq:modified_bellman}`). -/
theorem exists_modifiedBellman_fails_with_true_rho :
    ∃ (S A : Type) (_ : MeasurableSpace S) (_ : MeasurableSpace A)
      (ρ ρHat : ProbabilityTheory.Kernel (S × A) S)
      (_ : ProbabilityTheory.IsMarkovKernel ρ)
      (_ : ProbabilityTheory.IsMarkovKernel ρHat)
      (L : S → A → ℝ) (γ : ℝ)
      (solHat : BellmanSolution ρHat L γ)
      (lam : S → ℝ) (s : S) (a : A),
      0 < γ ∧ γ < 1 ∧
      modifiedQ solHat lam s a ≠
        L s a + paperRawStorageDiff ρ γ lam s a +
          γ * ∫ s', modifiedV solHat lam s' ∂(ρHat (s, a)) := by
  let ρTrue : ProbabilityTheory.Kernel (Bool × Bool) Bool :=
    ProbabilityTheory.Kernel.deterministic (fun _ : Bool × Bool ↦ true) measurable_const
  let lam : Bool → ℝ := fun s ↦ if s then 1 else 0
  refine ⟨Bool, Bool, inferInstance, inferInstance,
    ρTrue, witnessModelKernel,
    ProbabilityTheory.Kernel.isMarkovKernel_deterministic _,
    ProbabilityTheory.Kernel.isMarkovKernel_deterministic _,
    witnessStageCost, (1 / 2 : ℝ), witnessModelBellman, lam, false, false,
    by norm_num, by norm_num, ?_⟩
  rw [modifiedQ_def, paperRawStorageDiff_def]
  have hint1 : ∫ s', lam s' ∂(ρTrue (false, false)) = 1 := by
    simp [ρTrue, lam, Kernel.integral_deterministic]
  have hint2 :
      ∫ s', modifiedV witnessModelBellman lam s' ∂(witnessModelKernel (false, false)) = 0 := by
    simp_rw [modifiedV_def]
    simp only [witnessModelKernel]
    norm_num [witnessModelBellman_VStar, witnessDetModel, lam]
  rw [hint1, hint2]
  norm_num [witnessModelBellman_QStar, witnessStageCost, lam]

end ErrataCounterexample

end Papers.arxiv_2412_18268
