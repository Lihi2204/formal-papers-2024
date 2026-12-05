module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jayanth Bhargav, Mahsa Ghasemi, Shreyas
   Sundaram, "Optimal Sensor and Actuator Selection for Factored Markov Decision Processes:
   Complexity, Approximability and Algorithms", arXiv:2407.07310 (v3),
   https://arxiv.org/abs/2407.07310. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2407_07310.MDPVertexGadget

import Mathlib.Tactic.FinCases

/-!
# Example 1 and Lemma 1: Single-Variable Sensor Selection (`Section 3.1 and Appendix B.1`)

Formalizes `Example 1` ($\bar{\mathcal{M}}$) and `Lemma \ref{lma1}` of `arXiv:2407.07310v3`:

* `example1SensorProblem`: canonical `SensorSelectionProblem` for $\bar{\mathcal{M}}$ on state
  space $\{A, B, C, D\}$, actions $\{0, 1, 2\}$, initial belief $b_0 = [0.5, 0.5, 0, 0]$, and a
  single noiseless state sensor $\omega$.
* `lemma1_observed_value` and `lemma1_observed_state_eq_C`: `Lemma \ref{lma1}` item (i) — when
  $\omega$ is selected ($\Gamma = \{0\}$), the optimal infinite-horizon return from $b_0$ is
  $R / (1 - \gamma)$ and every optimal policy drives the state to $s_t = C$ for all $t > 0$.
* `lemma1_unobserved_value` and `lemma1_unobserved_state_not_CD`: `Lemma \ref{lma1}` item (ii) —
  when $\omega$ is not selected ($\Gamma = \emptyset$), the optimal infinite-horizon return from
  $b_0$ is $0$ and every optimal policy ensures $s_t \notin \{C, D\}$ for all $t > 0$.
* `lemma1_stateD_counterexample`: Formalization Note 1 counterexample showing that from initial
  state $s_0 = D$ (where `r(D, ·) = -(1 + δ)R < 0` rather than `+R` as stated at line 572 of
  `main.tex`), $V^*(D) = -(1 + \delta)R / (1 - \gamma) \neq R / (1 - \gamma)$ and $s_t = D \neq C$
  for all $t > 0$.

## Main declarations

* `Papers.arxiv_2407_07310.example1SensorProblem`
* `Papers.arxiv_2407_07310.lemma1_observed_value`
* `Papers.arxiv_2407_07310.lemma1_observed_state_eq_C`
* `Papers.arxiv_2407_07310.lemma1_unobserved_value`
* `Papers.arxiv_2407_07310.lemma1_unobserved_state_not_CD`
* `Papers.arxiv_2407_07310.lemma1_stateD_counterexample`

## Source correspondence

* `main.tex` (`arXiv:2407.07310v3`, Section 3.1 and Appendix B.1,
  lines 250–288 and 569–577): `Example 1` and `Lemma \ref{lma1}`.

## Formalization notes

* `Lemma \ref{lma1}` item (i) (`main.tex` line 285) states $V^*(s) = R/(1 - \gamma)$ and
  $s_t = C$ ($t > 0$) for any $s$ without restricting $s \in \{A, B, C\}$ (or averaging against
  $b_0 = [0.5, 0.5, 0, 0]$), and the proof at line 572 asserts reward $+R$ `if s = C or s = D`.
  In fact, `r(D, a) = -(1 + δ)R` and `D` is absorbing (`lemma1_stateD_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2407_07310

open scoped BigOperators ENNReal NNReal Topology
open Filter ProbabilityTheory

/-- Canonical single-variable, single-sensor `SensorSelectionProblem` for `Example 1`
($\bar{\mathcal{M}}$) with noiseless state sensor $\omega$, cost `1`, budget `budget > 0`, and
initial belief $b_0 = [0.5, 0.5, 0, 0]$. -/
noncomputable def example1SensorProblem (R δ γ budget : ℝ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hbudget : 0 < budget) : SensorSelectionProblem where
  mdp :=
    { numStateVars := 1
      StateVar := fun _ ↦ GadgetVertex
      instFintypeStateVar := fun _ ↦ inferInstance
      instNonemptyStateVar := fun _ ↦ inferInstance
      numActionVars := 1
      ActionVar := fun _ ↦ Fin 3
      instFintypeActionVar := fun _ ↦ inferInstance
      instNonemptyActionVar := fun _ ↦ inferInstance
      transition := fun s a ↦ (gadgetTransition (s 0) (a 0)).map fun s' _ ↦ s'
      reward := fun s a ↦ gadgetReward R δ (s 0) (a 0)
      discount := γ
      discount_nonneg := hγ₀
      discount_lt_one := hγ₁
      initialBelief := halfAB.map fun s _ ↦ s }
  numSensors := 1
  SensorObs := fun _ ↦ GadgetVertex
  instFintypeSensorObs := fun _ ↦ inferInstance
  instNonemptySensorObs := fun _ ↦ inferInstance
  sensorKernel := fun _ s ↦ PMF.pure (s 0)
  sensorCost := fun _ ↦ 1
  sensorCost_nonneg := fun _ ↦ zero_le_one
  budget := budget
  budget_pos := hbudget

private def singleCoordEquiv (α : Type*) : (Fin 1 → α) ≃ α where
  toFun x := x 0
  invFun x _ := x
  left_inv x := funext fun i ↦ by fin_cases i; rfl
  right_inv _ := rfl

private def singleCoordUnitEquiv (α : Type*) : (Fin 1 → α) ≃ α × Unit where
  toFun x := (x 0, ())
  invFun x _ := x.1
  left_inv x := funext fun i ↦ by fin_cases i; rfl
  right_inv := fun ⟨_, ()⟩ ↦ rfl

private def emptyFin1PiUnitEquiv : (∀ _ : (∅ : Finset (Fin 1)), GadgetVertex) ≃ Unit where
  toFun _ := ()
  invFun _ x := False.elim (Finset.notMem_empty x.1 x.2)
  left_inv _ := funext fun x ↦ False.elim (Finset.notMem_empty x.1 x.2)
  right_inv := fun () ↦ rfl

private def example1Decoder (R δ γ budget : ℝ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hbudget : 0 < budget)
    (o : (example1SensorProblem R δ γ budget hγ₀ hγ₁ hbudget).ObsSpace
      {⟨0, Nat.zero_lt_one⟩}) :
    (example1SensorProblem R δ γ budget hγ₀ hγ₁ hbudget).mdp.StateSpace :=
  fun _ ↦ o ⟨⟨0, Nat.zero_lt_one⟩, Finset.mem_singleton_self _⟩

private lemma example1Decoder_sound (R δ γ budget : ℝ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hbudget : 0 < budget)
    (s : (example1SensorProblem R δ γ budget hγ₀ hγ₁ hbudget).mdp.StateSpace)
    (o : (example1SensorProblem R δ γ budget hγ₀ hγ₁ hbudget).ObsSpace
      {⟨0, Nat.zero_lt_one⟩})
    (ho : o ∈ ((example1SensorProblem R δ γ budget hγ₀ hγ₁ hbudget).obsKernel
      {⟨0, Nat.zero_lt_one⟩} s).support) :
    example1Decoder R δ γ budget hγ₀ hγ₁ hbudget o = s := by
  rw [SensorSelectionProblem.obsKernel_def, PMF.mem_support_iff, piPMF_apply] at ho
  rw [Finset.univ_unique, Finset.prod_singleton] at ho
  let s' : Fin 1 → GadgetVertex := s
  have ho' : (PMF.pure (s' 0)) (o default) ≠ 0 := ho
  have heq : o default = s' 0 :=
    (PMF.mem_support_pure_iff _ _).mp ((PMF.mem_support_iff _ _).mpr ho')
  change (fun _ : Fin 1 ↦ o default) = s'
  funext i
  fin_cases i
  exact heq

private lemma sensor_optValue_congr_equiv {S₁ S₂ A₁ A₂ : Type*}
    [Fintype S₁] [Fintype S₂] [Fintype A₁] [Fintype A₂] [Nonempty A₁] [Nonempty A₂]
    (eS : S₁ ≃ S₂) (eA : A₁ ≃ A₂)
    (P₁ : S₁ → A₁ → PMF S₁) (r₁ : S₁ → A₁ → ℝ)
    (P₂ : S₂ → A₂ → PMF S₂) (r₂ : S₂ → A₂ → ℝ)
    (hP : ∀ s a, P₂ (eS s) (eA a) = (P₁ s a).map eS)
    (hr : ∀ s a, r₂ (eS s) (eA a) = r₁ s a)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ProbabilityTheory.optValue P₁ r₁ hγ₀ hγ₁ =
      fun s ↦ ProbabilityTheory.optValue P₂ r₂ hγ₀ hγ₁ (eS s) := by
  refine (optValue_unique P₁ r₁ hγ₀ hγ₁ ?_).symm
  refine le_antisymm ?_ (fun u ↦ ?_)
  · rw [optBellmanOp_le_iff]
    intro v a
    have hle : bellmanActionVal P₂ r₂ γ (ProbabilityTheory.optValue P₂ r₂ hγ₀ hγ₁)
        (eS v) (eA a) ≤ ProbabilityTheory.optValue P₂ r₂ hγ₀ hγ₁ (eS v) :=
      (bellmanActionVal_le_optBellmanOp P₂ r₂ γ
        (ProbabilityTheory.optValue P₂ r₂ hγ₀ hγ₁) (eS v) (eA a)).trans_eq
        (congrFun (optBellmanOp_optValue P₂ r₂ hγ₀ hγ₁) (eS v))
    refine le_trans ?_ hle
    rw [bellmanActionVal_def, bellmanActionVal_def, hr]
    refine add_le_add_right (mul_le_mul_of_nonneg_left (le_of_eq (Fintype.sum_equiv eS
      (fun x ↦ ((P₁ v a) x).toReal * ProbabilityTheory.optValue P₂ r₂ hγ₀ hγ₁ (eS x))
      (fun x ↦ ((P₂ (eS v) (eA a)) x).toReal * ProbabilityTheory.optValue P₂ r₂ hγ₀ hγ₁ x)
      fun x ↦ ?_)) hγ₀) _
    rw [hP, PMF.map_apply, tsum_eq_single x (fun y hy ↦ by simp [hy.symm])]
    simp
  · obtain ⟨d, hd⟩ := exists_policyValue_eq_optValue P₂ r₂ hγ₀ hγ₁
    have ha₀ : bellmanActionVal P₂ r₂ γ (ProbabilityTheory.optValue P₂ r₂ hγ₀ hγ₁)
        (eS u) (d (eS u)) = ProbabilityTheory.optValue P₂ r₂ hγ₀ hγ₁ (eS u) := by
      rw [← policyBellmanOp_apply, ← hd]
      exact congrFun (policyBellmanOp_policyValue P₂ r₂ hγ₀ hγ₁ d) (eS u)
    refine le_trans ?_ (bellmanActionVal_le_optBellmanOp P₁ r₁ γ _ u (eA.symm (d (eS u))))
    change ProbabilityTheory.optValue P₂ r₂ hγ₀ hγ₁ (eS u) ≤
      bellmanActionVal P₁ r₁ γ
        (fun s ↦ ProbabilityTheory.optValue P₂ r₂ hγ₀ hγ₁ (eS s)) u (eA.symm (d (eS u)))
    have hact : eA (eA.symm (d (eS u))) = d (eS u) := eA.apply_symm_apply _
    rw [← ha₀, bellmanActionVal_def, bellmanActionVal_def, ← hr, hact]
    refine add_le_add_right (mul_le_mul_of_nonneg_left (le_of_eq (Fintype.sum_equiv eS
      (fun x ↦ ((P₁ u (eA.symm (d (eS u)))) x).toReal *
        ProbabilityTheory.optValue P₂ r₂ hγ₀ hγ₁ (eS x))
      (fun x ↦ ((P₂ (eS u) (d (eS u))) x).toReal *
        ProbabilityTheory.optValue P₂ r₂ hγ₀ hγ₁ x)
      fun x ↦ ?_).symm) hγ₀) _
    rw [← hact, hP, PMF.map_apply, tsum_eq_single x (fun y hy ↦ by simp [hy.symm])]
    simp

/-- `Lemma \ref{lma1}` part (i), pointwise state value: for every state $s \in \{A, B, C\}$
(`s ≠ .D`), the full-observability optimal value $V^*(s)$ of $\bar{\mathcal{M}}$ is
$R / (1 - \gamma)$. -/
theorem lemma1_observed_state_value {R δ γ : ℝ}
    (hR : 0 ≤ R) (hδ : 0 ≤ δ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {s : GadgetVertex} (hs : s ≠ .D) :
    ProbabilityTheory.optValue gadgetTransition (gadgetReward R δ) hγ₀ hγ₁ s = R / (1 - γ) := by
  rw [optValue_gadgetTransition hR hδ hγ₀ hγ₁]
  cases s with
  | A => simp
  | B => simp
  | C => simp
  | D => exact absurd rfl hs

/-- `Lemma \ref{lma1}` part (i), value equality: when the noiseless sensor is selected
(`Γ = {0}`), the optimal infinite-horizon expected return from $b_0 = [0.5, 0.5, 0, 0]$ is
$R / (1 - \gamma)$. -/
theorem lemma1_observed_value {R δ γ budget : ℝ}
    (hR : 0 ≤ R) (hδ : 0 ≤ δ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hbudget : 0 < budget) :
    (example1SensorProblem R δ γ budget hγ₀ hγ₁ hbudget).optReturn {⟨0, Nat.zero_lt_one⟩} =
      R / (1 - γ) := by
  let prob := example1SensorProblem R δ γ budget hγ₀ hγ₁ hbudget
  let idx0 : Fin prob.numSensors := ⟨0, Nat.zero_lt_one⟩
  let g0 : Finset (Fin prob.numSensors) := {idx0}
  change prob.optReturn g0 = R / (1 - γ)
  rw [SensorSelectionProblem.optReturn_def]
  rw [optPolicyReturn_eq_optValue_of_decoder
    prob.mdp.initialBelief prob.mdp.transition prob.mdp.reward
    (prob.obsKernel g0) prob.mdp.discount_nonneg prob.mdp.discount_lt_one
    (example1Decoder R δ γ budget hγ₀ hγ₁ hbudget)
    (example1Decoder_sound R δ γ budget hγ₀ hγ₁ hbudget)]
  let eS : prob.mdp.StateSpace ≃ GadgetVertex := singleCoordEquiv GadgetVertex
  let eA : prob.mdp.ActionSpace ≃ Fin 3 := singleCoordEquiv (Fin 3)
  have hval := sensor_optValue_congr_equiv eS eA
    prob.mdp.transition prob.mdp.reward
    gadgetTransition (gadgetReward R δ)
    (fun s a ↦ by
      dsimp only [prob, example1SensorProblem, eS, eA, singleCoordEquiv]
      rw [PMF.map_comp]
      exact (PMF.map_id _).symm)
    (fun _ _ ↦ rfl)
    prob.mdp.discount_nonneg prob.mdp.discount_lt_one
  have hsum :
      ∑ s, (prob.mdp.initialBelief s).toReal *
        ProbabilityTheory.optValue prob.mdp.transition prob.mdp.reward
          prob.mdp.discount_nonneg prob.mdp.discount_lt_one s =
      ∑ s, (prob.mdp.initialBelief s).toReal * gadgetOptValue R δ γ (eS s) :=
    Finset.sum_congr rfl fun s _ ↦ by
      rw [congrFun hval s]
      dsimp only [prob, example1SensorProblem]
      rw [optValue_gadgetTransition hR hδ hγ₀ hγ₁]
  rw [hsum]
  refine (Fintype.sum_equiv eS
    (fun s ↦ (prob.mdp.initialBelief s).toReal * gadgetOptValue R δ γ (eS s))
    (fun s : GadgetVertex ↦ (halfAB s).toReal * gadgetOptValue R δ γ s) fun s ↦ ?_).trans ?_
  · let s' : Fin 1 → GadgetVertex := s
    have hse : (fun _ : Fin 1 ↦ eS s) = s' := eS.symm_apply_apply s
    have hmap : (halfAB.map fun u (_ : Fin 1) ↦ u) s' = halfAB (eS s) := by
      rw [PMF.map_apply, tsum_eq_single (eS s)]
      · split_ifs with h
        · rfl
        · exact absurd hse.symm h
      · intro y hy
        split_ifs with h
        · have hy_eq : y = eS s := (congrFun h 0).symm
          exact absurd hy_eq hy
        · rfl
    exact congrArg (fun p : ℝ≥0∞ ↦ p.toReal * gadgetOptValue R δ γ (eS s)) hmap
  · rw [univ_gadgetVertex]
    simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self,
      not_false_eq_true, Finset.sum_insert, toReal_halfAB_apply_A, toReal_halfAB_apply_B,
      toReal_halfAB_apply_C, Finset.sum_singleton, toReal_halfAB_apply_D, zero_mul, add_zero,
      gadgetOptValue_A, gadgetOptValue_B]
    ring

private lemma gadget_bellman_next_eq_C {R δ γ : ℝ}
    (hR : 0 < R) (hδ : 0 < δ) (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    {u s : GadgetVertex} {a : Fin 3} (huD : u ≠ .D)
    (hnext : s ∈ (gadgetTransition u a).support)
    (hbg : bellmanActionVal gadgetTransition (gadgetReward R δ) γ
      (ProbabilityTheory.optValue gadgetTransition (gadgetReward R δ) hγ₀.le hγ₁) u a =
      ProbabilityTheory.optValue gadgetTransition (gadgetReward R δ) hγ₀.le hγ₁ u) :
    s = .C := by
  rw [optValue_gadgetTransition hR.le hδ.le hγ₀.le hγ₁, bellmanActionVal_def] at hbg
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hneg : -((1 + δ) * R) < R := by nlinarith
  have hneg_div : -((1 + δ) * R) / (1 - γ) < R / (1 - γ) :=
    div_lt_div_of_pos_right hneg h1γ
  have hcollapse : -(1 + δ) * R + γ * (-((1 + δ) * R) / (1 - γ)) =
      -((1 + δ) * R) / (1 - γ) := by
    field_simp [h1γ.ne']; ring
  cases u with
  | A =>
    match a with
    | 0 =>
      exfalso
      have h0 : gadgetReward R δ .A 0 +
          γ * ∑ s' : GadgetVertex, (gadgetTransition .A 0 s').toReal *
            gadgetOptValue R δ γ s' < gadgetOptValue R δ γ .A := by
        rw [univ_gadgetVertex]
        simp only [gadgetTransition_A_zero, gadgetReward_A_zero]
        simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self,
          not_false_eq_true, Finset.sum_insert, toReal_halfAB_apply_A, toReal_halfAB_apply_B,
          toReal_halfAB_apply_C, Finset.sum_singleton, toReal_halfAB_apply_D, zero_mul, add_zero,
          zero_add, gadgetOptValue_A, gadgetOptValue_B]
        have hpos_rhs : (0 : ℝ) < R / (1 - γ) := div_pos hR h1γ
        nlinarith
      linarith
    | 1 =>
      simp only [gadgetTransition_A_one, PMF.mem_support_pure_iff] at hnext
      exact hnext
    | 2 =>
      exfalso
      have h2 : gadgetReward R δ .A 2 +
          γ * ∑ s' : GadgetVertex, (PMF.pure GadgetVertex.D s').toReal *
            gadgetOptValue R δ γ s' < gadgetOptValue R δ γ .A := by
        rw [Finset.sum_eq_single GadgetVertex.D]
        · simp only [gadgetReward_A_two, gadgetOptValue_A, gadgetOptValue_D, PMF.pure_apply,
            ↓reduceIte, ENNReal.toReal_one, one_mul]
          linarith
        · intro b _ hb; simp [PMF.pure_apply, hb]
        · intro hb; exact absurd (Finset.mem_univ GadgetVertex.D) hb
      simp only [gadgetTransition_A_two] at hbg
      linarith
  | B =>
    match a with
    | 0 =>
      exfalso
      have h0 : gadgetReward R δ .B 0 +
          γ * ∑ s' : GadgetVertex, (gadgetTransition .B 0 s').toReal *
            gadgetOptValue R δ γ s' < gadgetOptValue R δ γ .B := by
        rw [univ_gadgetVertex]
        simp only [gadgetTransition_B_zero, gadgetReward_B_zero]
        simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self,
          not_false_eq_true, Finset.sum_insert, toReal_halfAB_apply_A, toReal_halfAB_apply_B,
          toReal_halfAB_apply_C, Finset.sum_singleton, toReal_halfAB_apply_D, zero_mul, add_zero,
          zero_add, gadgetOptValue_A, gadgetOptValue_B]
        have hpos_rhs : (0 : ℝ) < R / (1 - γ) := div_pos hR h1γ
        nlinarith
      linarith
    | 1 =>
      exfalso
      have h1 : gadgetReward R δ .B 1 +
          γ * ∑ s' : GadgetVertex, (PMF.pure GadgetVertex.D s').toReal *
            gadgetOptValue R δ γ s' < gadgetOptValue R δ γ .B := by
        rw [Finset.sum_eq_single GadgetVertex.D]
        · simp only [gadgetReward_B_one, gadgetOptValue_B, gadgetOptValue_D, PMF.pure_apply,
            ↓reduceIte, ENNReal.toReal_one, one_mul]
          linarith
        · intro b _ hb; simp [PMF.pure_apply, hb]
        · intro hb; exact absurd (Finset.mem_univ GadgetVertex.D) hb
      simp only [gadgetTransition_B_one] at hbg
      linarith
    | 2 =>
      simp only [gadgetTransition_B_two, PMF.mem_support_pure_iff] at hnext
      exact hnext
  | C =>
    rw [gadgetTransition_C_closed a, PMF.mem_support_pure_iff] at hnext
    exact hnext
  | D =>
    exact absurd rfl huD

/-- `Lemma \ref{lma1}` part (i), trajectory absorbing state: for any policy $\pi$ attaining
optimal expected return $R / (1 - \gamma)$ under full state observability (`R > 0`, `δ > 0`,
`0 < γ < 1`), every reachable state $s_t$ at every epoch $t > 0$ equals $C$. -/
theorem lemma1_observed_state_eq_C {R δ γ : ℝ}
    (hR : 0 < R) (hδ : 0 < δ) (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    {O : Type*} (Z : GadgetVertex → PMF O)
    (π : RandHistoryPolicy (Fin 3) O)
    (hopt : policyReturn halfAB gadgetTransition (gadgetReward R δ) Z γ π =
      ∑ s : GadgetVertex, (halfAB s).toReal *
        ProbabilityTheory.optValue gadgetTransition (gadgetReward R δ) hγ₀.le hγ₁ s)
    (t : ℕ) (ht : 0 < t) {s : GadgetVertex}
    (hs : s ∈ (stateDist halfAB gadgetTransition (gadgetReward R δ) Z π t).support) :
    s = .C := by
  have hD_not_supp : ∀ m : ℕ, GadgetVertex.D ∉ (stateDist halfAB gadgetTransition
      (gadgetReward R δ) Z π m).support := by
    intro m
    induction m with
    | zero => simp [stateDist_zero, PMF.mem_support_iff]
    | succ m ih =>
      rw [stateDist_succ, PMF.mem_support_bind_iff]
      rintro ⟨⟨u', a'⟩, hua', hu'⟩
      dsimp only at hu'
      have hu'_supp : u' ∈ (stateDist halfAB gadgetTransition
          (gadgetReward R δ) Z π m).support := by
        rw [stateDist_def, PMF.mem_support_map_iff]
        exact ⟨(u', a'), hua', rfl⟩
      have hu'D : u' ≠ .D := fun h ↦ ih (h ▸ hu'_supp)
      have hbg' := bellmanActionVal_eq_optValue_of_policyReturn_eq halfAB
        gadgetTransition (gadgetReward R δ) Z hγ₀ hγ₁ π hopt m hua'
      have hC := gadget_bellman_next_eq_C hR hδ hγ₀ hγ₁ hu'D hu' hbg'
      cases hC
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, t = k + 1 := ⟨t - 1, (Nat.sub_add_cancel ht).symm⟩
  rw [stateDist_succ, PMF.mem_support_bind_iff] at hs
  rcases hs with ⟨⟨u, a⟩, hua, hnext⟩
  dsimp only at hnext
  have hu_supp : u ∈ (stateDist halfAB gadgetTransition (gadgetReward R δ) Z π k).support := by
    rw [stateDist_def, PMF.mem_support_map_iff]
    exact ⟨(u, a), hua, rfl⟩
  have huD : u ≠ .D := fun h ↦ hD_not_supp k (h ▸ hu_supp)
  have hbg := bellmanActionVal_eq_optValue_of_policyReturn_eq halfAB gadgetTransition
    (gadgetReward R δ) Z hγ₀ hγ₁ π hopt k hua
  exact gadget_bellman_next_eq_C hR hδ hγ₀ hγ₁ huD hnext hbg

/-- `Lemma \ref{lma1}` part (ii), value equality: when the sensor is NOT installed (`Γ = ∅`),
the optimal infinite-horizon expected return from $b_0 = [0.5, 0.5, 0, 0]$ is `0` for every
`R ≥ 0`, `δ ≥ 0`, and `γ ∈ [0, 1)`. -/
theorem lemma1_unobserved_value {R δ γ budget : ℝ}
    (hR : 0 ≤ R) (hδ : 0 ≤ δ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hbudget : 0 < budget) :
    (example1SensorProblem R δ γ budget hγ₀ hγ₁ hbudget).optReturn ∅ = 0 := by
  let prob := example1SensorProblem R δ γ budget hγ₀ hγ₁ hbudget
  change prob.optReturn ∅ = 0
  rw [SensorSelectionProblem.optReturn_def, SensorSelectionProblem.obsKernel_def]
  let eS := singleCoordUnitEquiv GadgetVertex
  let eA := singleCoordUnitEquiv (Fin 3)
  let eO : prob.ObsSpace ∅ ≃ Unit :=
    { toFun := fun _ ↦ (),
      invFun := fun _ x ↦ False.elim (Finset.notMem_empty x.1 x.2),
      left_inv := fun _ ↦ funext fun x ↦ False.elim (Finset.notMem_empty x.1 x.2),
      right_inv := fun () ↦ rfl }
  let PUnit : Unit → Unit → PMF Unit := fun _ _ ↦ PMF.pure ()
  let rSafe : Unit → Unit → ℝ := fun _ _ ↦ 0
  have hb_eq : prob.mdp.initialBelief.map eS = prodPMF halfAB (PMF.pure ()) := by
    ext ⟨s₁, u⟩
    cases u
    dsimp only [prob, example1SensorProblem]
    simp only [PMF.map_comp, prodPMF_apply, PMF.pure_apply, ↓reduceIte, mul_one]
    rw [PMF.map_apply, tsum_eq_single s₁]
    · simp only [Function.comp_apply, eS, singleCoordUnitEquiv, Equiv.coe_fn_mk, ↓reduceIte]
    · intro y hy
      simp only [Function.comp_apply, eS, singleCoordUnitEquiv, Equiv.coe_fn_mk,
        Prod.mk.injEq, and_true, hy.symm, ↓reduceIte]
  have hcongr := optPolicyReturn_congr_equiv eS eA eO
    prob.mdp.initialBelief prob.mdp.transition prob.mdp.reward
    (fun s ↦ piPMF fun j : (∅ : Finset (Fin prob.numSensors)) ↦ prob.sensorKernel j.1 s)
    (fun s a ↦ prodPMF (gadgetTransition s.1 a.1) (PUnit s.2 a.2))
    (fun s a ↦ gadgetReward R δ s.1 a.1)
    (fun _ ↦ PMF.pure ())
    (fun s a ↦ by
      ext ⟨s'₁, u'⟩
      cases u'
      dsimp only [prob, example1SensorProblem]
      simp only [PMF.map_comp, PUnit, prodPMF_apply, PMF.pure_apply, ↓reduceIte, mul_one]
      rw [PMF.map_apply, tsum_eq_single s'₁]
      · simp only [Function.comp_apply, eS, eA, singleCoordUnitEquiv, Equiv.coe_fn_mk, ↓reduceIte]
      · intro y hy
        simp only [Function.comp_apply, eS, singleCoordUnitEquiv, Equiv.coe_fn_mk,
          Prod.mk.injEq, and_true, hy.symm, ↓reduceIte])
    (fun _ _ ↦ rfl)
    (fun s ↦ by
      ext ⟨⟩
      simp only [eO, PMF.pure_apply, ↓reduceIte]
      rw [PMF.map_apply]
      simp only [↓reduceIte]
      exact (PMF.tsum_coe _).symm)
    prob.mdp.discount
  rw [hb_eq] at hcongr
  refine hcongr.symm.trans ?_
  dsimp only [prob, example1SensorProblem]
  refine le_antisymm ?_ ?_
  · have hV_unit : ProbabilityTheory.optValue PUnit rSafe hγ₀ hγ₁ = 0 := by
      refine (optValue_unique PUnit rSafe hγ₀ hγ₁ ?_).symm
      ext ⟨⟩
      rw [optBellmanOp_apply]
      have hsup : ((Finset.univ : Finset Unit).sup' Finset.univ_nonempty
          fun a ↦ bellmanActionVal PUnit rSafe γ 0 () a) = bellmanActionVal PUnit rSafe γ 0 () () :=
        le_antisymm (Finset.sup'_le _ _ fun u _ ↦ by cases u; exact le_rfl)
          (Finset.le_sup' (fun a ↦ bellmanActionVal PUnit rSafe γ 0 () a) (Finset.mem_univ ()))
      rw [hsup, bellmanActionVal_def]
      simp [PUnit, rSafe]
    have hbound := optPolicyReturn_le_of_unobserved halfAB (PMF.pure ())
      gadgetTransition PUnit (fun s a ↦ gadgetReward R δ s.1 a.1) rSafe
      (fun _ ↦ PMF.pure ()) hγ₀ hγ₁ 0 GadgetVertex.IsSafe (fun s ↦ s = .C) (fun s ↦ s = .D)
      (fun s₁ s₂ a₂ hs₁ ↦ by simp [rSafe, gadgetReward_safe_zero R δ hs₁])
      (fun s₁ a₁ s₁' hs₁ hs₁' ↦ by
        subst hs₁
        rw [gadgetTransition_C_closed a₁, PMF.mem_support_pure_iff] at hs₁'
        exact hs₁')
      (fun s₁ a₁ s₁' hs₁ hs₁' ↦ by
        subst hs₁
        rw [gadgetTransition_D_closed a₁, PMF.mem_support_pure_iff] at hs₁'
        exact hs₁')
      hR le_rfl hδ (by simp [mul_nonneg hδ hR])
      (fun s₁ s₂ a₁ a₂ hs₁ ↦ by subst hs₁; simp [rSafe, gadgetReward_C])
      (fun s₁ s₂ a₁ a₂ hs₁ ↦ by subst hs₁; dsimp only [rSafe]; rw [gadgetReward_D]; linarith)
      (fun s₁ hs₁ ↦ (mem_support_halfAB_iff s₁).mp hs₁)
      halfAB_bind_gadgetTransition_zero
      (fun a₁ ha₁ ↦ by
        obtain ⟨g, b, hdisj, hcov, hg, hb, hgood, hbad⟩ := gadget_gamble_hyps R δ a₁ ha₁
        exact ⟨g, b, hdisj, hcov, hg, hb,
          fun s₁ hs₁ ↦ ⟨(hgood s₁ hs₁).1, fun _ _ ↦ by
            dsimp only [rSafe]; rw [zero_add]; exact (hgood s₁ hs₁).2⟩,
          fun s₁ hs₁ ↦ ⟨(hbad s₁ hs₁).1, fun _ _ ↦ by
            dsimp only [rSafe]; linarith [(hbad s₁ hs₁).2]⟩⟩)
    rw [hV_unit] at hbound
    simpa using hbound
  · let π₀ : RandHistoryPolicy (Fin 3 × Unit) Unit := fun _ _ ↦ PMF.pure (0, ())
    rw [optPolicyReturn_def]
    refine le_csSup ?_ ⟨π₀, ?_⟩
    · refine ⟨∑ s : GadgetVertex × Unit, ((prodPMF halfAB (PMF.pure ())) s).toReal *
          ProbabilityTheory.optValue
            (fun (s : GadgetVertex × Unit) (a : Fin 3 × Unit) ↦
              prodPMF (gadgetTransition s.1 a.1) (PUnit s.2 a.2))
            (fun (s : GadgetVertex × Unit) (a : Fin 3 × Unit) ↦
              gadgetReward R δ s.1 a.1) hγ₀ hγ₁ s, ?_⟩
      rintro _ ⟨π, rfl⟩
      exact policyReturn_le_optValue _ _ _ _ hγ₀ hγ₁ π
    · have htrunc0 : ∀ n : ℕ,
          truncatedReturn (prodPMF halfAB (PMF.pure ()))
            (fun s a ↦ prodPMF (gadgetTransition s.1 a.1) (PUnit s.2 a.2))
            (fun s a ↦ gadgetReward R δ s.1 a.1) (fun _ ↦ PMF.pure ()) γ π₀ n = 0 := by
        intro n
        have hstep0 : ∀ t : ℕ,
            stepExpectedReward (prodPMF halfAB (PMF.pure ()))
              (fun s a ↦ prodPMF (gadgetTransition s.1 a.1) (PUnit s.2 a.2))
              (fun s a ↦ gadgetReward R δ s.1 a.1) (fun _ ↦ PMF.pure ()) π₀ t = 0 := by
          intro t
          rw [stepExpectedReward_def]
          refine Finset.sum_eq_zero fun sa _ ↦ ?_
          by_cases hsa : sa ∈ (stateActionPMF (prodPMF halfAB (PMF.pure ()))
              (fun s a ↦ prodPMF (gadgetTransition s.1 a.1) (PUnit s.2 a.2))
              (fun s a ↦ gadgetReward R δ s.1 a.1) (fun _ ↦ PMF.pure ()) π₀ t).support
          · have hsafe_t : ∀ m : ℕ, ∀ p ∈ (stateHistoryPMF (prodPMF halfAB (PMF.pure ()))
                (fun s a ↦ prodPMF (gadgetTransition s.1 a.1) (PUnit s.2 a.2))
                (fun s a ↦ gadgetReward R δ s.1 a.1) (fun _ ↦ PMF.pure ()) π₀ m).support,
                p.1.1.IsSafe := by
              intro m
              induction m with
              | zero =>
                intro p hp
                rw [stateHistoryPMF_zero, PMF.mem_support_bind_iff] at hp
                rcases hp with ⟨s₀, hs₀, hp_eq⟩
                rw [PMF.mem_support_map_iff] at hp_eq
                rcases hp_eq with ⟨o, _, rfl⟩
                rw [mem_support_prodPMF_iff] at hs₀
                exact (mem_support_halfAB_iff s₀.1).mp hs₀.1
              | succ m ihm =>
                intro p hp
                rw [stateHistoryPMF_succ, PMF.mem_support_bind_iff] at hp
                rcases hp with ⟨⟨s₀, h₀⟩, hs₀, ha⟩
                rw [PMF.mem_support_bind_iff] at ha
                rcases ha with ⟨a, ha, hs'⟩
                rw [PMF.mem_support_bind_iff] at hs'
                rcases hs' with ⟨s', hs', hp_eq⟩
                rw [PMF.mem_support_map_iff] at hp_eq
                rcases hp_eq with ⟨o', _, rfl⟩
                have ha_eq : a = (0, ()) := by simpa [π₀] using ha
                subst ha_eq
                have hs₀_safe : s₀.1.IsSafe := ihm (s₀, h₀) hs₀
                rw [mem_support_prodPMF_iff] at hs'
                have hs'1 := hs'.1
                cases hs₀_safe_c : s₀.1 with
                | A =>
                  rw [hs₀_safe_c] at hs'1
                  exact (mem_support_halfAB_iff s'.1).mp hs'1
                | B =>
                  rw [hs₀_safe_c] at hs'1
                  exact (mem_support_halfAB_iff s'.1).mp hs'1
                | C => simp [hs₀_safe_c] at hs₀_safe
                | D => simp [hs₀_safe_c] at hs₀_safe
            rw [stateActionPMF_def, PMF.mem_support_bind_iff] at hsa
            rcases hsa with ⟨⟨u, h⟩, hu, ha⟩
            rw [PMF.mem_support_map_iff] at ha
            rcases ha with ⟨⟨a₁, a₂⟩, ha, rfl⟩
            have ha_eq : (a₁, a₂) = (0, ()) := by simpa [π₀] using ha
            injection ha_eq with ha₁ ha₂
            subst ha₁ ha₂
            have hsafe := hsafe_t t (u, h) hu
            dsimp only
            rw [gadgetReward_safe_zero R δ hsafe, mul_zero]
          · have hp0 := (PMF.mem_support_iff _ _).not.mp hsa
            push Not at hp0
            simp [hp0]
        rw [truncatedReturn_def]
        simp [hstep0]
      have htend := truncatedReturn_tendsto_policyReturn (prodPMF halfAB (PMF.pure ()))
        (fun s a ↦ prodPMF (gadgetTransition s.1 a.1) (PUnit s.2 a.2))
        (fun s a ↦ gadgetReward R δ s.1 a.1) (fun _ ↦ PMF.pure ()) hγ₀ hγ₁ π₀
      have hconst : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
      rw [funext htrunc0] at htend
      exact tendsto_nhds_unique htend hconst

/-- `Lemma \ref{lma1}` part (ii), trajectory safety: when the sensor is NOT installed (`Γ = ∅`,
so the observation kernel `fun _ ↦ z₀` is state-independent) and `R > 0`, `δ > 0`, `0 < γ < 1`,
every optimal unobserved policy attaining optimal return `0` ensures that the state $s_t$ never
enters $\{C, D\}$ (`s ≠ .C ∧ s ≠ .D`) at any epoch $t \in \mathbb{N}$ (in particular $t > 0$). -/
theorem lemma1_unobserved_state_not_CD {R δ γ : ℝ}
    (hR : 0 < R) (hδ : 0 < δ) (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    {O : Type*} [Finite O] (z₀ : PMF O)
    (π : RandHistoryPolicy (Fin 3) O)
    (hopt : policyReturn halfAB gadgetTransition (gadgetReward R δ) (fun _ ↦ z₀) γ π = 0)
    (t : ℕ) {s : GadgetVertex}
    (hs : s ∈ (stateDist halfAB gadgetTransition (gadgetReward R δ) (fun _ ↦ z₀) π t).support) :
    s ≠ .C ∧ s ≠ .D := by
  let eS : GadgetVertex ≃ GadgetVertex × Unit :=
    { toFun := fun x ↦ (x, ()), invFun := Prod.fst,
      left_inv := fun _ ↦ rfl, right_inv := fun ⟨_, u⟩ ↦ by cases u; rfl }
  let eA : Fin 3 ≃ Fin 3 × Unit :=
    { toFun := fun a ↦ (a, ()), invFun := Prod.fst,
      left_inv := fun _ ↦ rfl, right_inv := fun ⟨_, u⟩ ↦ by cases u; rfl }
  let PUnit : Unit → Unit → PMF Unit := fun _ _ ↦ PMF.pure ()
  let rSafe : Unit → Unit → ℝ := fun _ _ ↦ 0
  have hb_eq : halfAB.map eS = prodPMF halfAB (PMF.pure ()) := by
    ext ⟨s₁, u⟩
    cases u
    rw [PMF.map_apply, tsum_eq_single s₁]
    · simp [eS, prodPMF_apply]
    · intro y hy; simp [eS, Ne.symm hy]
  have hret := policyReturn_map_equiv eS eA (Equiv.refl O)
    halfAB gadgetTransition (gadgetReward R δ) (fun _ ↦ z₀)
    (fun p a ↦ prodPMF (gadgetTransition p.1 a.1) (PUnit p.2 a.2))
    (fun p a ↦ gadgetReward R δ p.1 a.1)
    (fun _ ↦ z₀)
    (fun u a ↦ by
      ext ⟨u', v'⟩
      cases v'
      rw [PMF.map_apply, tsum_eq_single u']
      · simp [eS, eA, PUnit, prodPMF_apply]
      · intro y hy; simp [eS, Ne.symm hy])
    (fun _ _ ↦ rfl)
    (fun _ ↦ (PMF.map_id _).symm)
    γ π
  rw [hb_eq, hopt] at hret
  have hV_unit : ProbabilityTheory.optValue PUnit rSafe hγ₀.le hγ₁ = 0 := by
    refine (optValue_unique PUnit rSafe hγ₀.le hγ₁ ?_).symm
    ext ⟨⟩
    rw [optBellmanOp_apply]
    have hsup : ((Finset.univ : Finset Unit).sup' Finset.univ_nonempty
        fun a ↦ bellmanActionVal PUnit rSafe γ 0 () a) = bellmanActionVal PUnit rSafe γ 0 () () :=
      le_antisymm (Finset.sup'_le _ _ fun u _ ↦ by cases u; exact le_rfl)
        (Finset.le_sup' (fun a ↦ bellmanActionVal PUnit rSafe γ 0 () a) (Finset.mem_univ ()))
    rw [hsup, bellmanActionVal_def]
    simp [PUnit, rSafe]
  have hopt' :
      policyReturn (prodPMF halfAB (PMF.pure ()))
        (fun p a ↦ prodPMF (gadgetTransition p.1 a.1) (PUnit p.2 a.2))
        (fun p a ↦ gadgetReward R δ p.1 a.1) (fun _ ↦ z₀) γ
        (mapHistoryPolicy eA (Equiv.refl O) π) =
      ∑ u : Unit, (PMF.pure () u).toReal *
        ProbabilityTheory.optValue PUnit rSafe hγ₀.le hγ₁ u := by
    rw [hV_unit]
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero]
    exact hret
  have hdist_map :
      stateDist (prodPMF halfAB (PMF.pure ()))
        (fun p a ↦ prodPMF (gadgetTransition p.1 a.1) (PUnit p.2 a.2))
        (fun p a ↦ gadgetReward R δ p.1 a.1) (fun _ ↦ z₀)
        (mapHistoryPolicy eA (Equiv.refl O) π) t =
      (stateDist halfAB gadgetTransition (gadgetReward R δ) (fun _ ↦ z₀) π t).map eS := by
    rw [← hb_eq]
    exact stateDist_map_equiv eS eA (Equiv.refl O)
      halfAB gadgetTransition (gadgetReward R δ) (fun _ ↦ z₀)
      (fun p a ↦ prodPMF (gadgetTransition p.1 a.1) (PUnit p.2 a.2))
      (fun p a ↦ gadgetReward R δ p.1 a.1) (fun _ ↦ z₀)
      (fun u a ↦ by
        ext ⟨u', v'⟩
        cases v'
        rw [PMF.map_apply, tsum_eq_single u']
        · simp [eS, eA, PUnit, prodPMF_apply]
        · intro y hy; simp [eS, Ne.symm hy])
      (fun _ _ ↦ rfl)
      (fun _ ↦ (PMF.map_id _).symm) π t
  have hs_pair : (s, ()) ∈ (stateDist (prodPMF halfAB (PMF.pure ()))
      (fun p a ↦ prodPMF (gadgetTransition p.1 a.1) (PUnit p.2 a.2))
      (fun p a ↦ gadgetReward R δ p.1 a.1) (fun _ ↦ z₀)
      (mapHistoryPolicy eA (Equiv.refl O) π) t).support := by
    rw [hdist_map, PMF.mem_support_map_iff]
    exact ⟨s, hs, rfl⟩
  have hsafe := unobserved_safe_always_of_policyReturn_eq halfAB (PMF.pure ())
    gadgetTransition PUnit (fun p a ↦ gadgetReward R δ p.1 a.1) rSafe
    (fun _ ↦ z₀) hγ₀ hγ₁ 0 GadgetVertex.IsSafe (fun x ↦ x = .C) (fun x ↦ x = .D)
    (fun s₁ s₂ a₂ hs₁ ↦ by simp [rSafe, gadgetReward_safe_zero R δ hs₁])
    (fun s₁ a₁ s₁' hs₁ hs₁' ↦ by
      subst hs₁
      rw [gadgetTransition_C_closed a₁, PMF.mem_support_pure_iff] at hs₁'
      exact hs₁')
    (fun s₁ a₁ s₁' hs₁ hs₁' ↦ by
      subst hs₁
      rw [gadgetTransition_D_closed a₁, PMF.mem_support_pure_iff] at hs₁'
      exact hs₁')
    hR.le le_rfl hδ.le (by nlinarith)
    (fun s₁ s₂ a₁ a₂ hs₁ ↦ by subst hs₁; simp [rSafe, gadgetReward_C])
    (fun s₁ s₂ a₁ a₂ hs₁ ↦ by subst hs₁; dsimp only [rSafe]; rw [gadgetReward_D]; linarith)
    (fun s₁ hs₁ ↦ (mem_support_halfAB_iff s₁).mp hs₁)
    halfAB_bind_gadgetTransition_zero
    (fun a₁ ha₁ ↦ by
      obtain ⟨g, b, hdisj, hcov, hg, hb, hgood, hbad⟩ := gadget_gamble_hyps R δ a₁ ha₁
      exact ⟨g, b, hdisj, hcov, hg, hb,
        fun s₁ hs₁ ↦ ⟨(hgood s₁ hs₁).1, fun _ _ ↦ by
          dsimp only [rSafe]; rw [zero_add]; exact (hgood s₁ hs₁).2⟩,
        fun s₁ hs₁ ↦ ⟨(hbad s₁ hs₁).1, fun _ _ ↦ by
          dsimp only [rSafe]; linarith [(hbad s₁ hs₁).2]⟩⟩)
    (mapHistoryPolicy eA (Equiv.refl O) π) hopt' t (s, ()) hs_pair
  exact (GadgetVertex.isSafe_iff_ne_CD s).mp hsafe

/-- Boundary counterexample (`README.md`, `## Formalization Notes` Item 1): `Lemma \ref{lma1}`
item (i) (`main.tex` line 285) asserts $V^*(s) = R / (1 - \gamma)$ and $s_t = C$ for all $t > 0$
(and line 572 explicitly claims reward $+R$ `if s = C or s = D`). Starting from initial state
$s_0 = D$ with $R = 1, \delta = 1, \gamma = 1/2$, we have $V^*(D) = -4 \neq 2 = R / (1 - \gamma)$
and $s_t = D \neq C$ for every $t > 0$ under every policy $\pi$. -/
theorem lemma1_stateD_counterexample :
    let hγ₀ : (0 : ℝ) ≤ 1 / 2 := by norm_num
    let hγ₁ : (1 / 2 : ℝ) < 1 := by norm_num
    ProbabilityTheory.optValue gadgetTransition (gadgetReward 1 1) hγ₀ hγ₁ GadgetVertex.D ≠
      (1 : ℝ) / (1 - 1 / 2) ∧
    ∀ {O : Type*} (Z : GadgetVertex → PMF O) (π : RandHistoryPolicy (Fin 3) O) (t : ℕ),
      0 < t →
      GadgetVertex.C ∉ (stateDist (PMF.pure GadgetVertex.D) gadgetTransition
        (gadgetReward 1 1) Z π t).support := by
  refine ⟨?_, ?_⟩
  · rw [optValue_gadgetTransition (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      gadgetOptValue_D]
    norm_num
  · intro O Z π t _
    have hD_only : ∀ m : ℕ, ∀ s ∈ (stateDist (PMF.pure GadgetVertex.D) gadgetTransition
        (gadgetReward 1 1) Z π m).support, s = GadgetVertex.D := by
      intro m
      induction m with
      | zero =>
        intro s hs
        simpa [stateDist_zero] using hs
      | succ m ih =>
        intro s hs
        rw [stateDist_succ, PMF.mem_support_bind_iff] at hs
        rcases hs with ⟨⟨u, a⟩, hua, hnext⟩
        dsimp only at hnext
        have hu : u ∈ (stateDist (PMF.pure GadgetVertex.D) gadgetTransition
            (gadgetReward 1 1) Z π m).support := by
          rw [stateDist_def, PMF.mem_support_map_iff]
          exact ⟨(u, a), hua, rfl⟩
        obtain rfl : u = GadgetVertex.D := ih u hu
        rw [gadgetTransition_D_closed a, PMF.mem_support_pure_iff] at hnext
        exact hnext
    intro hC
    have heq := hD_only t GadgetVertex.C hC
    cases heq

end Papers.arxiv_2407_07310
