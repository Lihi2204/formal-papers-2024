module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xian Yu, Minheng Xiao, Lei Ying, "On the
   Approximation and Convergence of Distributional Policy Gradient Algorithms for Risk-Sensitive
   Reinforcement Learning", arXiv:2405.14749 (v3), https://arxiv.org/abs/2405.14749. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_14749.DistributionalPolicyGrad

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Constructive Distributional Policy Gradient & Measure-to-PDF Witnesses (`arXiv:2405.14749v3`)

Non-degenerate constructive witnesses instantiating the distributional Bellman equation, exact
`HasMeasureGrad` differentiability, absorbing-horizon `distPolicyGrad_absorbing` at `H = 2`,
and the smooth Beta-mixture density witness for `hasDerivAt_measureDeriv_Iic_of_continuous`.

## Main declarations

- `threeStateDagMDP`, `threeStateDagMDP_absorbing_two`, `threeStateSoftmaxPolicy`,
  `threeStateDag_distPolicyGrad_witness`.
- `betaMix_measureToPDF_witness`.

## Source correspondence

Companion witness module for `root.tex` (`arXiv:2405.14749v3`,
`lemma:DistBellmanEq` at `root.tex:264–271`, `theorem:DistPolicyGrad` at `root.tex:319–328`, and
`corollary:MeasureToPDF` at `root.tex:332–339`).

## Formalization notes

None in this module; see `Papers/arxiv-2405.14749/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2405_14749

open Filter MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology Papers.arxiv_2405_14749

section Witnesses

/-- Non-degenerate 3-state, 2-action stochastic DAG MDP (`Fin 3`, actions `Bool`) with
absorbing zero-cost goal state `2`, stochastic transitions from `0` to `{1, 2}`, deterministic
transition from `1` to `2`, non-constant costs, and discount `γ = 1 / 2`. -/
def threeStateDagMDP : FiniteMDP (Fin 3) Bool where
  trans s a :=
    if s = 0 then
      if a then
        PMF.ofFintype (fun s' : Fin 3 ↦
          if s' = 1 then (1 / 4 : ℝ≥0∞) else if s' = 2 then (3 / 4 : ℝ≥0∞) else 0)
          (by
            rw [Fin.sum_univ_three]
            simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_add]
            rw [← ENNReal.add_div, show (1 : ℝ≥0∞) + 3 = 4 by norm_num,
              ENNReal.div_self (by norm_num) (by norm_num)])
      else
        PMF.ofFintype (fun s' : Fin 3 ↦
          if s' = 1 then (1 / 2 : ℝ≥0∞) else if s' = 2 then (1 / 2 : ℝ≥0∞) else 0)
          (by
            rw [Fin.sum_univ_three]
            simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_add]
            rw [← ENNReal.add_div, show (1 : ℝ≥0∞) + 1 = 2 by norm_num,
              ENNReal.div_self (by norm_num) (by norm_num)])
    else PMF.pure 2
  cost s a :=
    if s = 0 then (if a then 3 else 1)
    else if s = 1 then (if a then 4 else 2)
    else 0
  gamma := 1 / 2
  cMin := 0
  cMax := 4
  gamma_nonneg := by norm_num
  gamma_lt_one := by norm_num
  cost_mem_Icc s a := by fin_cases s <;> cases a <;> constructor <;> norm_num

lemma threeStateDagMDP_absorbing_two :
    IsZeroCostAbsorbingState threeStateDagMDP (2 : Fin 3) := by
  rw [isZeroCostAbsorbingState_iff]
  exact ⟨fun a ↦ by simp [threeStateDagMDP], fun a ↦ by simp [threeStateDagMDP]⟩

/-- Concrete 2-parameter linear softmax policy on `threeStateDagMDP`. -/
def threeStateSoftmaxPolicy : ParamPolicy (EuclideanSpace ℝ (Fin 2)) (Fin 3) Bool :=
  linearSoftmaxPolicy 1 fun s a ↦
    WithLp.toLp 2 ![if s = 0 then (1 : ℝ) else 0, if a then (1 : ℝ) else 0]

private lemma threeStateDag_hasMeasureGrad_two (θ₀ : EuclideanSpace ℝ (Fin 2)) :
    HasMeasureGrad (fun θ ↦ stateReturnMeasure threeStateDagMDP
      (threeStateSoftmaxPolicy.policy θ) 2) (fun _ ↦ 0) θ₀ := by
  rw [hasMeasureGrad_iff]
  intro E _
  have hconst : (fun θ ↦ (stateReturnMeasure threeStateDagMDP
      (threeStateSoftmaxPolicy.policy θ) 2).real E) =
      fun _ ↦ (Measure.dirac (0 : ℝ)).real E := funext fun θ ↦ by
    rw [stateReturnMeasure_of_absorbing threeStateDagMDP _ threeStateDagMDP_absorbing_two]
  rw [hconst]
  exact ⟨0, fun _ ↦ rfl, hasFDerivAt_const _ θ₀⟩

private lemma threeStateDag_hasMeasureGrad_one (θ₀ : EuclideanSpace ℝ (Fin 2)) :
    let dπ : Fin 3 → Bool → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := fun s a ↦
      innerSL ℝ (((threeStateSoftmaxPolicy.prob θ₀ s a / 1) •
        ((WithLp.toLp 2 ![if s = 0 then (1 : ℝ) else 0, if a then (1 : ℝ) else 0]) -
          ∑ b : Bool, threeStateSoftmaxPolicy.prob θ₀ s b •
            WithLp.toLp 2 ![if s = 0 then (1 : ℝ) else 0, if b then (1 : ℝ) else 0])))
    HasMeasureGrad (fun θ ↦ stateReturnMeasure threeStateDagMDP
      (threeStateSoftmaxPolicy.policy θ) 1)
      (fun v ↦ stateSignedGradTerm threeStateDagMDP threeStateSoftmaxPolicy dπ θ₀ v 1) θ₀ := by
  intro dπ
  have hdπ : ∀ s a, HasFDerivAt (fun θ ↦ threeStateSoftmaxPolicy.prob θ s a) (dπ s a) θ₀ :=
    fun s a ↦ hasFDerivAt_linearSoftmaxPolicy_prob one_ne_zero _ θ₀ s a
  have hact1 : ∀ θ a, actionReturnMeasure threeStateDagMDP
      (threeStateSoftmaxPolicy.policy θ) 1 a =
      Measure.dirac (threeStateDagMDP.cost 1 a) := fun θ a ↦ by
    rw [actionReturnMeasure_bellman_eq_state]
    have htr : threeStateDagMDP.trans 1 a = PMF.pure 2 := by simp [threeStateDagMDP]
    rw [htr]
    classical
    simp [PMF.pure_apply, stateReturnMeasure_of_absorbing threeStateDagMDP _
      threeStateDagMDP_absorbing_two]
  have heq : (fun θ ↦ stateReturnMeasure threeStateDagMDP
      (threeStateSoftmaxPolicy.policy θ) 1) =
      fun θ ↦ ∑ a : Bool, ENNReal.ofReal (threeStateSoftmaxPolicy.prob θ 1 a) •
        Measure.dirac (threeStateDagMDP.cost 1 a) := funext fun θ ↦ by
    rw [stateReturnMeasure_eq_sum_ofReal_actionReturnMeasure]
    simp_rw [ParamPolicy.prob_apply]
    refine Finset.sum_congr rfl fun a _ ↦ congrArg (_ • ·) (hact1 θ a)
  have hcomb := hasMeasureGrad_finset_sum_smul Finset.univ
    (w := fun θ a ↦ threeStateSoftmaxPolicy.prob θ 1 a)
    (dw := fun a ↦ dπ 1 a)
    (η := fun a _ ↦ Measure.dirac (threeStateDagMDP.cost 1 a))
    (dη := fun _ _ ↦ (0 : SignedMeasure ℝ))
    (θ₀ := θ₀)
    (fun θ a _ ↦ threeStateSoftmaxPolicy.prob_nonneg θ 1 a)
    (fun a _ ↦ hdπ 1 a)
    (fun a _ ↦ hasMeasureGrad_iff.mpr fun E _ ↦ ⟨0, fun _ ↦ rfl, hasFDerivAt_const _ θ₀⟩)
  rw [← heq] at hcomb
  have hd_eq : (fun v ↦ ∑ a : Bool, (dπ 1 a v •
      (Measure.dirac (threeStateDagMDP.cost 1 a)).toSignedMeasure +
      threeStateSoftmaxPolicy.prob θ₀ 1 a • (0 : SignedMeasure ℝ))) =
      fun v ↦ stateSignedGradTerm threeStateDagMDP threeStateSoftmaxPolicy dπ θ₀ v 1 := by
    funext v
    rw [stateSignedGradTerm_def]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hact_sm :
        (actionReturnMeasure threeStateDagMDP (threeStateSoftmaxPolicy.policy θ₀) 1 a
          ).toSignedMeasure = (Measure.dirac (threeStateDagMDP.cost 1 a)).toSignedMeasure := by
      ext E hE
      rw [Measure.toSignedMeasure_apply_measurable hE,
        Measure.toSignedMeasure_apply_measurable hE, hact1 θ₀ a]
    rw [hact_sm, smul_zero, add_zero]
  rwa [hd_eq] at hcomb

private lemma threeStateDag_hasMeasureGrad_zero (θ₀ : EuclideanSpace ℝ (Fin 2)) :
    let dπ : Fin 3 → Bool → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := fun s a ↦
      innerSL ℝ (((threeStateSoftmaxPolicy.prob θ₀ s a / 1) •
        ((WithLp.toLp 2 ![if s = 0 then (1 : ℝ) else 0, if a then (1 : ℝ) else 0]) -
          ∑ b : Bool, threeStateSoftmaxPolicy.prob θ₀ s b •
            WithLp.toLp 2 ![if s = 0 then (1 : ℝ) else 0, if b then (1 : ℝ) else 0])))
    let dη1 : EuclideanSpace ℝ (Fin 2) → SignedMeasure ℝ :=
      fun v ↦ stateSignedGradTerm threeStateDagMDP threeStateSoftmaxPolicy dπ θ₀ v 1
    let dη0 : EuclideanSpace ℝ (Fin 2) → SignedMeasure ℝ := fun v ↦
      stateSignedGradTerm threeStateDagMDP threeStateSoftmaxPolicy dπ θ₀ v 0 +
        ∑ a : Bool, threeStateSoftmaxPolicy.prob θ₀ 0 a •
          (threeStateDagMDP.trans 0 a 1).toReal •
            signedAffinePushforward (threeStateDagMDP.cost 0 a) threeStateDagMDP.gamma (dη1 v)
    HasMeasureGrad (fun θ ↦ stateReturnMeasure threeStateDagMDP
      (threeStateSoftmaxPolicy.policy θ) 0) dη0 θ₀ := by
  intro dπ dη1 dη0
  have hdπ : ∀ s a, HasFDerivAt (fun θ ↦ threeStateSoftmaxPolicy.prob θ s a) (dπ s a) θ₀ :=
    fun s a ↦ hasFDerivAt_linearSoftmaxPolicy_prob one_ne_zero _ θ₀ s a
  have hg1 := threeStateDag_hasMeasureGrad_one θ₀
  have hg2 := threeStateDag_hasMeasureGrad_two θ₀
  have hact0 : ∀ a : Bool, HasMeasureGrad
      (fun θ ↦ actionReturnMeasure threeStateDagMDP (threeStateSoftmaxPolicy.policy θ) 0 a)
      (fun v ↦ (threeStateDagMDP.trans 0 a 1).toReal •
        signedAffinePushforward (threeStateDagMDP.cost 0 a) threeStateDagMDP.gamma (dη1 v)) θ₀ := by
    intro a
    have heq : (fun θ ↦ actionReturnMeasure threeStateDagMDP
        (threeStateSoftmaxPolicy.policy θ) 0 a) = fun θ ↦
        ∑ s' : Fin 3, ENNReal.ofReal (threeStateDagMDP.trans 0 a s').toReal •
          affinePushforward (threeStateDagMDP.cost 0 a) threeStateDagMDP.gamma
            (stateReturnMeasure threeStateDagMDP (threeStateSoftmaxPolicy.policy θ) s') :=
      funext fun θ ↦ actionReturnMeasure_bellman_eq_sum_ofReal threeStateDagMDP _ 0 a
    have heq_sub : (fun θ ↦ ∑ s' : Fin 3,
        ENNReal.ofReal (threeStateDagMDP.trans 0 a s').toReal •
          affinePushforward (threeStateDagMDP.cost 0 a) threeStateDagMDP.gamma
            (stateReturnMeasure threeStateDagMDP (threeStateSoftmaxPolicy.policy θ) s')) =
        fun θ ↦ ∑ s' ∈ ({1, 2} : Finset (Fin 3)),
          ENNReal.ofReal (threeStateDagMDP.trans 0 a s').toReal •
            affinePushforward (threeStateDagMDP.cost 0 a) threeStateDagMDP.gamma
              (stateReturnMeasure threeStateDagMDP (threeStateSoftmaxPolicy.policy θ) s') := by
      funext θ
      have hz0 : threeStateDagMDP.trans 0 a 0 = 0 := by cases a <;> simp [threeStateDagMDP]
      rw [Fin.sum_univ_three, hz0, ENNReal.toReal_zero, ENNReal.ofReal_zero, zero_smul, zero_add,
        Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
    rw [heq, heq_sub]
    have hd_sub : ∀ s' ∈ ({1, 2} : Finset (Fin 3)), HasMeasureGrad
        (fun θ ↦ affinePushforward (threeStateDagMDP.cost 0 a) threeStateDagMDP.gamma
          (stateReturnMeasure threeStateDagMDP (threeStateSoftmaxPolicy.policy θ) s'))
        (fun v ↦ signedAffinePushforward (threeStateDagMDP.cost 0 a) threeStateDagMDP.gamma
          (if s' = 1 then dη1 v else 0)) θ₀ := by
      intro s' hs'
      rcases Finset.mem_insert.mp hs' with rfl | hs'2
      · simp only [↓reduceIte]
        exact hasMeasureGrad_affinePushforward hg1
      · rcases Finset.mem_singleton.mp hs'2 with rfl
        simp only [show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte]
        simpa only [signedAffinePushforward_zero] using
          hasMeasureGrad_affinePushforward (c := threeStateDagMDP.cost 0 a)
            (γ := threeStateDagMDP.gamma) hg2
    have hcomb := hasMeasureGrad_finset_sum_smul ({1, 2} : Finset (Fin 3))
      (w := fun _ s' ↦ (threeStateDagMDP.trans 0 a s').toReal)
      (dw := fun _ ↦ (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
      (η := fun s' θ ↦ affinePushforward (threeStateDagMDP.cost 0 a) threeStateDagMDP.gamma
        (stateReturnMeasure threeStateDagMDP (threeStateSoftmaxPolicy.policy θ) s'))
      (dη := fun s' v ↦ signedAffinePushforward (threeStateDagMDP.cost 0 a)
        threeStateDagMDP.gamma (if s' = 1 then dη1 v else 0))
      (θ₀ := θ₀)
      (fun _ _ _ ↦ ENNReal.toReal_nonneg)
      (fun _ _ ↦ hasFDerivAt_const _ θ₀)
      hd_sub
    have hsimp : (fun v ↦ ∑ s' ∈ ({1, 2} : Finset (Fin 3)),
        ((0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) v •
          (affinePushforward (threeStateDagMDP.cost 0 a) threeStateDagMDP.gamma
            (stateReturnMeasure threeStateDagMDP (threeStateSoftmaxPolicy.policy θ₀) s')
            ).toSignedMeasure +
          (threeStateDagMDP.trans 0 a s').toReal •
            signedAffinePushforward (threeStateDagMDP.cost 0 a) threeStateDagMDP.gamma
              (if s' = 1 then dη1 v else 0))) =
        fun v ↦ (threeStateDagMDP.trans 0 a 1).toReal •
          signedAffinePushforward (threeStateDagMDP.cost 0 a) threeStateDagMDP.gamma (dη1 v) := by
      funext v
      rw [Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
      simp
    rwa [hsimp] at hcomb
  have heq_s0 : (fun θ ↦ stateReturnMeasure threeStateDagMDP
      (threeStateSoftmaxPolicy.policy θ) 0) =
      fun θ ↦ ∑ a : Bool, ENNReal.ofReal (threeStateSoftmaxPolicy.prob θ 0 a) •
        actionReturnMeasure threeStateDagMDP (threeStateSoftmaxPolicy.policy θ) 0 a :=
    funext fun θ ↦ by
      rw [stateReturnMeasure_eq_sum_ofReal_actionReturnMeasure]
      simp_rw [ParamPolicy.prob_apply]
  have hst0 := hasMeasureGrad_finset_sum_smul Finset.univ
    (w := fun θ a ↦ threeStateSoftmaxPolicy.prob θ 0 a)
    (dw := fun a ↦ dπ 0 a)
    (η := fun a θ ↦ actionReturnMeasure threeStateDagMDP (threeStateSoftmaxPolicy.policy θ) 0 a)
    (dη := fun a v ↦ (threeStateDagMDP.trans 0 a 1).toReal •
      signedAffinePushforward (threeStateDagMDP.cost 0 a) threeStateDagMDP.gamma (dη1 v))
    (θ₀ := θ₀)
    (fun θ a _ ↦ threeStateSoftmaxPolicy.prob_nonneg θ 0 a)
    (fun a _ ↦ hdπ 0 a)
    (fun a _ ↦ hact0 a)
  rw [← heq_s0] at hst0
  have hd0_eq : (fun v ↦ ∑ a : Bool, (dπ 0 a v •
      (actionReturnMeasure threeStateDagMDP (threeStateSoftmaxPolicy.policy θ₀) 0 a
        ).toSignedMeasure +
      threeStateSoftmaxPolicy.prob θ₀ 0 a • (threeStateDagMDP.trans 0 a 1).toReal •
        signedAffinePushforward (threeStateDagMDP.cost 0 a) threeStateDagMDP.gamma (dη1 v))) =
      dη0 := by
    funext v; simp [dη0, stateSignedGradTerm_def, Finset.sum_add_distrib]
  rwa [hd0_eq] at hst0

/-- **Constructive 3-state stochastic DAG witness** instantiating `lemma:DistBellmanEq`,
constructive `HasMeasureGrad` at all states, and the exact absorbing-horizon
`theorem:DistPolicyGrad` at `H = 2`. -/
theorem threeStateDag_distPolicyGrad_witness (θ₀ : EuclideanSpace ℝ (Fin 2)) :
    ∃ dη : Fin 3 → EuclideanSpace ℝ (Fin 2) → SignedMeasure ℝ,
      (∀ s, HasMeasureGrad (fun θ ↦ stateReturnMeasure threeStateDagMDP
        (threeStateSoftmaxPolicy.policy θ) s) (dη s) θ₀) ∧
      (actionReturnMeasure threeStateDagMDP (threeStateSoftmaxPolicy.policy θ₀) 0 true =
        ∑ s' : Fin 3, threeStateDagMDP.trans 0 true s' •
          affinePushforward (threeStateDagMDP.cost 0 true) threeStateDagMDP.gamma
            (stateReturnMeasure threeStateDagMDP (threeStateSoftmaxPolicy.policy θ₀) s')) ∧
      ∀ v : EuclideanSpace ℝ (Fin 2),
        let dπ : Fin 3 → Bool → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := fun s a ↦
          innerSL ℝ (((threeStateSoftmaxPolicy.prob θ₀ s a / 1) •
            ((WithLp.toLp 2 ![if s = 0 then (1 : ℝ) else 0, if a then (1 : ℝ) else 0]) -
              ∑ b : Bool, threeStateSoftmaxPolicy.prob θ₀ s b •
                WithLp.toLp 2 ![if s = 0 then (1 : ℝ) else 0, if b then (1 : ℝ) else 0])))
        dη 0 v = ∑ t ∈ Finset.range 2,
          prefixExpectationSigned threeStateDagMDP (threeStateSoftmaxPolicy.policy θ₀)
            (fun s ↦ stateSignedGradTerm threeStateDagMDP threeStateSoftmaxPolicy dπ θ₀ v s)
            t 0 := by
  let dπ : Fin 3 → Bool → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := fun s a ↦
    innerSL ℝ (((threeStateSoftmaxPolicy.prob θ₀ s a / 1) •
      ((WithLp.toLp 2 ![if s = 0 then (1 : ℝ) else 0, if a then (1 : ℝ) else 0]) -
        ∑ b : Bool, threeStateSoftmaxPolicy.prob θ₀ s b •
          WithLp.toLp 2 ![if s = 0 then (1 : ℝ) else 0, if b then (1 : ℝ) else 0])))
  let dη1 : EuclideanSpace ℝ (Fin 2) → SignedMeasure ℝ :=
    fun v ↦ stateSignedGradTerm threeStateDagMDP threeStateSoftmaxPolicy dπ θ₀ v 1
  let dη0 : EuclideanSpace ℝ (Fin 2) → SignedMeasure ℝ := fun v ↦
    stateSignedGradTerm threeStateDagMDP threeStateSoftmaxPolicy dπ θ₀ v 0 +
      ∑ a : Bool, threeStateSoftmaxPolicy.prob θ₀ 0 a •
        (threeStateDagMDP.trans 0 a 1).toReal •
          signedAffinePushforward (threeStateDagMDP.cost 0 a) threeStateDagMDP.gamma (dη1 v)
  let dη : Fin 3 → EuclideanSpace ℝ (Fin 2) → SignedMeasure ℝ := fun s ↦
    if s = 0 then dη0 else if s = 1 then dη1 else 0
  have hdη : ∀ s, HasMeasureGrad (fun θ ↦ stateReturnMeasure threeStateDagMDP
      (threeStateSoftmaxPolicy.policy θ) s) (dη s) θ₀ := by
    intro s
    fin_cases s
    · change HasMeasureGrad (fun θ ↦ stateReturnMeasure threeStateDagMDP
        (threeStateSoftmaxPolicy.policy θ) 0) (dη 0) θ₀
      have hd0 : dη 0 = dη0 := by
        dsimp only [dη]; split_ifs with h1 <;> first | rfl | exact absurd rfl h1
      rw [hd0]; exact threeStateDag_hasMeasureGrad_zero θ₀
    · change HasMeasureGrad (fun θ ↦ stateReturnMeasure threeStateDagMDP
        (threeStateSoftmaxPolicy.policy θ) 1) (dη 1) θ₀
      have hd1 : dη 1 = dη1 := by
        dsimp only [dη]; split_ifs with h1 h2 <;>
          first | rfl | exact absurd h1 (by decide) | exact absurd rfl h2
      rw [hd1]; exact threeStateDag_hasMeasureGrad_one θ₀
    · change HasMeasureGrad (fun θ ↦ stateReturnMeasure threeStateDagMDP
        (threeStateSoftmaxPolicy.policy θ) 2) (dη 2) θ₀
      have hd2 : dη 2 = 0 := by
        dsimp only [dη]; split_ifs with h1 h2 <;>
          first | rfl | exact absurd h1 (by decide) | exact absurd h2 (by decide)
      rw [hd2]; exact threeStateDag_hasMeasureGrad_two θ₀
  have hdπ : ∀ s a, HasFDerivAt (fun θ ↦ threeStateSoftmaxPolicy.prob θ s a) (dπ s a) θ₀ :=
    fun s a ↦ hasFDerivAt_linearSoftmaxPolicy_prob one_ne_zero _ θ₀ s a
  have hreach : ∀ h : MDP.History (Fin 3) Bool 2,
      MDP.prefixPMF threeStateDagMDP.trans
        (MDP.StationaryPolicy.toHistoryPolicy (threeStateSoftmaxPolicy.policy θ₀)) 0 2 h ≠ 0 →
      IsZeroCostAbsorbingState threeStateDagMDP h.lastState := by
    let πH := MDP.StationaryPolicy.toHistoryPolicy (threeStateSoftmaxPolicy.policy θ₀)
    have hstep1 : ∀ h₁ : MDP.History (Fin 3) Bool 1,
        MDP.prefixPMF threeStateDagMDP.trans πH 0 1 h₁ ≠ 0 →
        h₁.lastState = 1 ∨ h₁.lastState = 2 := by
      intro h₁ hne1
      by_contra hs1'
      have hs1_ne : h₁.2.2 ≠ 1 ∧ h₁.2.2 ≠ 2 := not_or.mp hs1'
      apply hne1
      rw [MDP.prefixPMF_succ]
      change ((MDP.prefixPMF threeStateDagMDP.trans πH 0 0).bind fun h ↦
        (πH 0 h).bind fun a ↦
          PMF.map (fun x' ↦ (h, a, x')) (threeStateDagMDP.trans h.lastState a))
          (h₁.1, h₁.2.1, h₁.2.2) = 0
      rw [PMF.bind_apply, tsum_fintype]
      refine Finset.sum_eq_zero fun s₀'' _ ↦ mul_eq_zero.mpr (Or.inr ?_)
      rw [PMF.bind_apply, tsum_fintype]
      refine Finset.sum_eq_zero fun a₀'' _ ↦ mul_eq_zero.mpr (Or.inr ?_)
      rw [PMF.map_apply, tsum_fintype]
      refine Finset.sum_eq_zero fun s₁'' _ ↦ ?_
      by_cases heq : (s₀'', a₀'', s₁'') = (h₁.1, h₁.2.1, h₁.2.2)
      · have hs : s₁'' = h₁.2.2 := by cases heq; rfl
        have htr0 : threeStateDagMDP.trans s₀''.lastState a₀'' s₁'' = 0 := by
          have hs0 : s₀''.lastState = 0 ∨ s₀''.lastState = 1 ∨ s₀''.lastState = 2 := by
            rcases (by omega : s₀''.lastState.val = 0 ∨ s₀''.lastState.val = 1 ∨
                s₀''.lastState.val = 2) with h0 | h1 | h2
            · exact Or.inl (Fin.ext h0)
            · exact Or.inr (Or.inl (Fin.ext h1))
            · exact Or.inr (Or.inr (Fin.ext h2))
          rcases hs0 with h0 | h1 | h2
          · rw [h0]; cases a₀'' <;> simp [threeStateDagMDP, hs, hs1_ne.1, hs1_ne.2]
          · rw [h1]; simp [threeStateDagMDP, PMF.pure_apply, hs, hs1_ne.2]
          · rw [h2]; simp [threeStateDagMDP, PMF.pure_apply, hs, hs1_ne.2]
        simp [htr0]
      · split_ifs with hcon
        · exact absurd hcon.symm heq
        · rfl
    intro h hne
    by_cases hs2 : h.lastState = 2
    · rw [hs2]; exact threeStateDagMDP_absorbing_two
    · exfalso; apply hne
      have hs2' : h.2.2 ≠ 2 := hs2
      rw [MDP.prefixPMF_succ]
      change ((MDP.prefixPMF threeStateDagMDP.trans πH 0 1).bind fun h' ↦
        (πH 1 h').bind fun a ↦
          PMF.map (fun x' ↦ (h', a, x')) (threeStateDagMDP.trans h'.lastState a))
          (h.1, h.2.1, h.2.2) = 0
      rw [PMF.bind_apply, tsum_fintype]
      refine Finset.sum_eq_zero fun h₁' _ ↦ ?_
      by_cases hp1 : MDP.prefixPMF threeStateDagMDP.trans πH 0 1 h₁' = 0
      · exact mul_eq_zero.mpr (Or.inl hp1)
      · refine mul_eq_zero.mpr (Or.inr ?_)
        rw [PMF.bind_apply, tsum_fintype]
        refine Finset.sum_eq_zero fun a₁' _ ↦ mul_eq_zero.mpr (Or.inr ?_)
        rw [PMF.map_apply, tsum_fintype]
        refine Finset.sum_eq_zero fun s₂' _ ↦ ?_
        by_cases heq : (h₁', a₁', s₂') = (h.1, h.2.1, h.2.2)
        · have hs : s₂' = h.2.2 := by cases heq; rfl
          have htr : threeStateDagMDP.trans h₁'.lastState a₁' = PMF.pure 2 := by
            rcases hstep1 h₁' hp1 with hs1 | hs1 <;> rw [hs1] <;> simp [threeStateDagMDP]
          simp [htr, PMF.pure_apply, hs, hs2']
        · split_ifs with hcon
          · exact absurd hcon.symm heq
          · rfl
  refine ⟨dη, hdη, actionReturnMeasure_bellman_eq_state threeStateDagMDP _ 0 true, fun v ↦ ?_⟩
  exact distPolicyGrad_absorbing threeStateDagMDP hdπ hdη v 0 2 hreach

private def betaDensityOne (x : ℝ) : ℝ :=
  if x ∈ Set.Icc (0 : ℝ) 1 then 6 * x * (1 - x) else 0

private def betaDensityTwo (x : ℝ) : ℝ :=
  if x ∈ Set.Icc (0 : ℝ) 1 then 12 * x ^ 2 * (1 - x) else 0

private lemma betaDensityOne_nonneg (x : ℝ) : 0 ≤ betaDensityOne x := by
  unfold betaDensityOne; split_ifs with hx
  · nlinarith [hx.1, hx.2]
  · exact le_rfl

private lemma betaDensityTwo_nonneg (x : ℝ) : 0 ≤ betaDensityTwo x := by
  unfold betaDensityTwo; split_ifs with hx
  · have := sq_nonneg x; nlinarith [hx.1, hx.2]
  · exact le_rfl

private lemma continuous_betaDensityOne : Continuous betaDensityOne := by
  classical
  rw [show betaDensityOne = Set.piecewise (Set.Icc (0 : ℝ) 1)
      (fun x : ℝ ↦ 6 * x * (1 - x)) 0 from rfl]
  refine Continuous.piecewise ?_ (by fun_prop) continuous_const
  intro x hx
  rw [frontier_Icc zero_le_one] at hx
  rcases hx with rfl | rfl <;> simp

private lemma continuous_betaDensityTwo : Continuous betaDensityTwo := by
  classical
  rw [show betaDensityTwo = Set.piecewise (Set.Icc (0 : ℝ) 1)
      (fun x : ℝ ↦ 12 * x ^ 2 * (1 - x)) 0 from rfl]
  refine Continuous.piecewise ?_ (by fun_prop) continuous_const
  intro x hx
  rw [frontier_Icc zero_le_one] at hx
  rcases hx with rfl | rfl <;> simp

private lemma betaDensityOne_eq_indicator :
    betaDensityOne = (Set.Ioc (0 : ℝ) 1).indicator (fun x : ℝ ↦ 6 * x * (1 - x)) := by
  ext x
  by_cases h1 : 0 ≤ x ∧ x ≤ 1 <;> by_cases h2 : 0 < x ∧ x ≤ 1 <;>
    simp only [betaDensityOne, Set.indicator, Set.mem_Icc, Set.mem_Ioc, h1, h2, ↓reduceIte]
  · rcases eq_or_lt_of_le h1.1 with rfl | hx_pos
    · norm_num
    · exact absurd ⟨hx_pos, h1.2⟩ h2
  · exact absurd ⟨h2.1.le, h2.2⟩ h1

private lemma betaDensityTwo_eq_indicator :
    betaDensityTwo = (Set.Ioc (0 : ℝ) 1).indicator (fun x : ℝ ↦ 12 * x ^ 2 * (1 - x)) := by
  ext x
  by_cases h1 : 0 ≤ x ∧ x ≤ 1 <;> by_cases h2 : 0 < x ∧ x ≤ 1 <;>
    simp only [betaDensityTwo, Set.indicator, Set.mem_Icc, Set.mem_Ioc, h1, h2, ↓reduceIte]
  · rcases eq_or_lt_of_le h1.1 with rfl | hx_pos
    · norm_num
    · exact absurd ⟨hx_pos, h1.2⟩ h2
  · exact absurd ⟨h2.1.le, h2.2⟩ h1

private lemma integrable_betaDensityOne : Integrable betaDensityOne := by
  rw [betaDensityOne_eq_indicator, integrable_indicator_iff measurableSet_Ioc]
  exact ((Continuous.intervalIntegrable (by fun_prop) 0 1).1 :
    IntegrableOn (fun x : ℝ ↦ 6 * x * (1 - x)) (Set.Ioc 0 1) volume)

private lemma integrable_betaDensityTwo : Integrable betaDensityTwo := by
  rw [betaDensityTwo_eq_indicator, integrable_indicator_iff measurableSet_Ioc]
  exact ((Continuous.intervalIntegrable (by fun_prop) 0 1).1 :
    IntegrableOn (fun x : ℝ ↦ 12 * x ^ 2 * (1 - x)) (Set.Ioc 0 1) volume)

private lemma integral_betaDensityOne : ∫ x : ℝ, betaDensityOne x = 1 := by
  rw [betaDensityOne_eq_indicator, integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hF : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ 3 * t ^ 2 - 2 * t ^ 3) (6 * x * (1 - x)) x := fun x _ ↦ by
    convert ((hasDerivAt_pow 2 x).const_mul 3).sub ((hasDerivAt_pow 3 x).const_mul 2) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  norm_num

private lemma integral_betaDensityTwo : ∫ x : ℝ, betaDensityTwo x = 1 := by
  rw [betaDensityTwo_eq_indicator, integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hF : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ 4 * t ^ 3 - 3 * t ^ 4) (12 * x ^ 2 * (1 - x)) x := fun x _ ↦ by
    convert ((hasDerivAt_pow 3 x).const_mul 4).sub ((hasDerivAt_pow 4 x).const_mul 3) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  norm_num

private lemma sig_pos_witness (θ : ℝ) : 0 < (1 + Real.exp (-θ))⁻¹ := by positivity

private lemma sig_lt_one_witness (θ : ℝ) : (1 + Real.exp (-θ))⁻¹ < 1 :=
  inv_lt_one_of_one_lt₀ (by linarith [Real.exp_pos (-θ)])

private lemma hasDerivAt_sig_witness (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 + Real.exp (-t))⁻¹)
      (Real.exp (-θ) / (1 + Real.exp (-θ)) ^ 2) θ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp (-t)) (-Real.exp (-θ)) θ := by
    simpa using ((hasDerivAt_id θ).neg.exp).const_add 1
  convert h1.inv (by positivity : 1 + Real.exp (-θ) ≠ 0) using 1; ring

/-- **Constructive continuous-PDF witness for `corollary:MeasureToPDF`**:
for the smooth Beta-mixture density family
`f(θ, x) = (1 - σ(θ)) · 6x(1 - x) + σ(θ) · 12x²(1 - x)` on `[0, 1]`, `HasMeasureDeriv` holds
everywhere and `∂_x (dη (-∞, x])|_{θ=0, x=3/4} = ∂_θ f(0, 3/4) = 9 / 64`. -/
theorem betaMix_measureToPDF_witness :
    let σ : ℝ → ℝ := fun θ ↦ (1 + Real.exp (-θ))⁻¹
    let b₁ : ℝ → ℝ := fun x ↦ if x ∈ Set.Icc (0 : ℝ) 1 then 6 * x * (1 - x) else 0
    let b₂ : ℝ → ℝ := fun x ↦ if x ∈ Set.Icc (0 : ℝ) 1 then 12 * x ^ 2 * (1 - x) else 0
    let f : ℝ → ℝ → ℝ := fun θ x ↦ (1 - σ θ) * b₁ x + σ θ * b₂ x
    let η : ℝ → Measure ℝ := fun θ ↦ volume.withDensity fun x ↦ ENNReal.ofReal (f θ x)
    let df : ℝ → ℝ → ℝ := fun θ x ↦
      (Real.exp (-θ) / (1 + Real.exp (-θ)) ^ 2) * (b₂ x - b₁ x)
    ∃ dη : SignedMeasure ℝ, HasMeasureDeriv η dη 0 ∧
      HasDerivAt (fun x ↦ dη (Set.Iic x)) (df 0 (3 / 4)) (3 / 4) ∧
      df 0 (3 / 4) = 9 / 64 := by
  intro σ b₁ b₂ f η df
  have hb₁ : b₁ = betaDensityOne := rfl
  have hb₂ : b₂ = betaDensityTwo := rfl
  let μ₁ : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (betaDensityOne x)
  let μ₂ : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (betaDensityTwo x)
  have hμ₁_prob : IsProbabilityMeasure μ₁ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal integrable_betaDensityOne
        (ae_of_all _ betaDensityOne_nonneg),
      integral_betaDensityOne, ENNReal.ofReal_one]⟩
  have hμ₂_prob : IsProbabilityMeasure μ₂ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal integrable_betaDensityTwo
        (ae_of_all _ betaDensityTwo_nonneg),
      integral_betaDensityTwo, ENNReal.ofReal_one]⟩
  have hη_eq : ∀ θ : ℝ, η θ = ∑ b : Bool,
      ENNReal.ofReal (if b then σ θ else 1 - σ θ) • (if b then μ₂ else μ₁) := fun θ ↦ by
    ext A hA
    rw [Fintype.sum_bool, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    simp only [Bool.false_eq_true, ↓reduceIte]
    dsimp only [η, μ₁, μ₂]
    rw [withDensity_apply _ hA, withDensity_apply _ hA, withDensity_apply _ hA]
    have h1 : (fun x ↦ ENNReal.ofReal (f θ x)) = fun x ↦
        ENNReal.ofReal (1 - σ θ) * ENNReal.ofReal (betaDensityOne x) +
        ENNReal.ofReal (σ θ) * ENNReal.ofReal (betaDensityTwo x) := by
      ext x; dsimp only [f]; rw [hb₁, hb₂]
      rw [ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr (sig_lt_one_witness θ).le)
          (betaDensityOne_nonneg x))
        (mul_nonneg (sig_pos_witness θ).le (betaDensityTwo_nonneg x)),
        ENNReal.ofReal_mul (sub_nonneg.mpr (sig_lt_one_witness θ).le),
        ENNReal.ofReal_mul (sig_pos_witness θ).le]
    rw [h1, lintegral_add_left
      (continuous_betaDensityOne.measurable.ennreal_ofReal.const_mul _) _,
      lintegral_const_mul _ continuous_betaDensityOne.measurable.ennreal_ofReal,
      lintegral_const_mul _ continuous_betaDensityTwo.measurable.ennreal_ofReal, add_comm]
  let dσ₀ : ℝ := Real.exp (-0) / (1 + Real.exp (-0)) ^ 2
  let dη : SignedMeasure ℝ := ∑ b : Bool,
    ((if b then dσ₀ else -dσ₀) • (if b then μ₂ else μ₁).toSignedMeasure +
      (if b then σ 0 else 1 - σ 0) • (0 : SignedMeasure ℝ))
  have hη_deriv : HasMeasureDeriv η dη 0 := by
    have heq_fn : η = fun θ ↦ ∑ b : Bool,
        ENNReal.ofReal (if b then σ θ else 1 - σ θ) • (if b then μ₂ else μ₁) :=
      funext hη_eq
    rw [heq_fn]
    refine hasMeasureDeriv_finset_sum_smul Finset.univ
      (w := fun θ (b : Bool) ↦ if b then σ θ else 1 - σ θ)
      (dw := fun (b : Bool) ↦ if b then dσ₀ else -dσ₀)
      (η := fun (b : Bool) _ ↦ if b then μ₂ else μ₁)
      (dη := fun _ ↦ 0) (θ₀ := 0) ?_ ?_ ?_
    · intro θ b _; cases b <;>
        [exact sub_nonneg.mpr (sig_lt_one_witness θ).le; exact (sig_pos_witness θ).le]
    · intro b _; cases b
      · exact (hasDerivAt_sig_witness 0).const_sub 1
      · exact hasDerivAt_sig_witness 0
    · intro b _
      rw [hasMeasureDeriv_iff]
      intro E _
      exact hasDerivAt_const 0 _
  have hf_cont : ∀ θ : ℝ, Continuous (f θ) := fun θ ↦ by
    rw [show f θ = fun x ↦ (1 - σ θ) * betaDensityOne x + σ θ * betaDensityTwo x from rfl]
    exact (continuous_const.mul continuous_betaDensityOne).add
      (continuous_const.mul continuous_betaDensityTwo)
  have hf_int : ∀ θ : ℝ, Integrable (f θ) := fun θ ↦ by
    rw [show f θ = fun x ↦ (1 - σ θ) * betaDensityOne x + σ θ * betaDensityTwo x from rfl]
    exact (integrable_betaDensityOne.const_mul (1 - σ θ)).add
      (integrable_betaDensityTwo.const_mul (σ θ))
  have hf_nn : ∀ θ x, 0 ≤ f θ x := fun θ x ↦ add_nonneg
    (mul_nonneg (sub_nonneg.mpr (sig_lt_one_witness θ).le) (betaDensityOne_nonneg x))
    (mul_nonneg (sig_pos_witness θ).le (betaDensityTwo_nonneg x))
  have hf_deriv : ∀ θ ∈ (Set.univ : Set ℝ), ∀ u ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun x ↦ (η θ).real (Set.Iic x)) (f θ u) u := fun θ _ u hu ↦ by
    have hfun : (fun x ↦ (η θ).real (Set.Iic x)) =ᶠ[𝓝 u]
        fun x ↦ ∫ t in (-1 : ℝ)..x, f θ t := by
      filter_upwards [Ioi_mem_nhds (by linarith [hu.1] : (-1 : ℝ) < u)] with x hx
      rw [measureReal_def, withDensity_apply _ measurableSet_Iic,
        ← ofReal_integral_eq_lintegral_ofReal (hf_int θ).integrableOn
          (ae_of_all _ fun t ↦ hf_nn θ t),
        ENNReal.toReal_ofReal (integral_nonneg fun t ↦ hf_nn θ t),
        intervalIntegral.integral_of_le (le_of_lt hx),
        ← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Ioc]
      congr 1; ext t
      simp only [Set.indicator_apply, Set.mem_Iic, Set.mem_Ioc]
      split_ifs with ht1 ht2 ht2'
      · rfl
      · have hle : t ≤ -1 := not_lt.mp fun hgt ↦ ht2 ⟨hgt, ht1⟩
        have hnot : ¬ (0 ≤ t ∧ t ≤ 1) := fun hmem ↦ by linarith [hmem.1]
        dsimp only [f, b₁, b₂]
        simp only [Set.mem_Icc, hnot, ↓reduceIte]
        ring
      · exact absurd ht2'.2 ht1
      · rfl
    have hder := intervalIntegral.integral_hasDerivAt_right
      ((hf_cont θ).intervalIntegrable (-1) u)
      ((hf_cont θ).stronglyMeasurableAtFilter volume (𝓝 u)) (hf_cont θ).continuousAt
    exact hder.congr_of_eventuallyEq hfun
  have hdf_cont : ContinuousOn (Function.uncurry df) (Set.univ ×ˢ Set.Icc (0 : ℝ) 1) := by
    have hcont_all : Continuous (Function.uncurry df) := by
      rw [show Function.uncurry df = fun p : ℝ × ℝ ↦
          (Real.exp (-p.1) / (1 + Real.exp (-p.1)) ^ 2) *
            (betaDensityTwo p.2 - betaDensityOne p.2) from rfl]
      refine Continuous.mul ?_ (continuous_betaDensityTwo.comp continuous_snd |>.sub
        (continuous_betaDensityOne.comp continuous_snd))
      have hden : ∀ p : ℝ × ℝ, 1 + Real.exp (-p.1) ≠ 0 := fun p ↦ by positivity
      exact ((Real.continuous_exp.comp continuous_fst.neg).div
        ((continuous_const.add (Real.continuous_exp.comp continuous_fst.neg)).pow 2)
        fun p ↦ pow_ne_zero 2 (hden p))
    exact hcont_all.continuousOn
  have hdf_deriv : ∀ θ ∈ (Set.univ : Set ℝ), ∀ u ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun t ↦ f t u) (df θ u) θ := fun θ _ u _ ↦ by
    have hsig := hasDerivAt_sig_witness θ
    have hcomb := ((hsig.const_sub 1).mul_const (b₁ u)).add (hsig.mul_const (b₂ u))
    convert hcomb using 1; dsimp only [df]; ring
  have hpdf := hasDerivAt_measureDeriv_Iic_of_continuous univ_mem (by norm_num : (0 : ℝ) < 3 / 4)
    (by norm_num : (3 / 4 : ℝ) < 1) hη_deriv hf_deriv
    (fun θ _ ↦ (hf_cont θ).continuousOn) hdf_cont hdf_deriv
  have hval : df 0 (3 / 4) = 9 / 64 := by
    dsimp only [df, b₁, b₂]
    have h34 : (3 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    simp only [h34, ↓reduceIte, neg_zero, Real.exp_zero]
    norm_num
  exact ⟨dη, hη_deriv, hpdf, hval⟩

end Witnesses

end Papers.arxiv_2405_14749

end
