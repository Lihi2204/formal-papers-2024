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
public import Papers.arxiv_2407_07310.ActuatorSelection

import Mathlib.Tactic.FinCases

/-!
# Example 2 and Lemma 2: Single-Variable Actuator Selection (`Appendix B.2`)

Formalizes `Example 2` ($\tilde{\mathcal{M}}$) and `Lemma \ref{lma2}` of `arXiv:2407.07310v3`:

* `example2ActuatorProblem`: canonical `ActuatorSelectionProblem` for $\tilde{\mathcal{M}}$ on
  state space $\{A, B, C, D\}$, default action $a_d = 0$, full action set $\{0, 1, 2\}$ when
  the actuator is installed, deterministic initial state $s_0 = A$ (`main.tex` line 586), and
  transition kernel `gadgetTransition` (matching `main.tex` lines 250–269, 586).
* `example2ActuatorProblemSelfLoop`: variant with `gadgetTransitionSelfLoop`
  ($\mathcal{T}_0 = I_4$), witnessing `IsSelfLoopDefault` (`Section 2.2`, line 216).
* `lemma2_installed_value` and `lemma2_installed_state_eq_C`: `Lemma \ref{lma2}` item (i) — when
  the actuator is installed ($\Upsilon = \{0\}$), optimal return from $s_0 = A$ is
  $R / (1 - \gamma)$ and every optimal policy ensures $s_t = C$ for all $t > 0$.
* `lemma2_uninstalled_value` and `lemma2_uninstalled_state_not_CD`: `Lemma \ref{lma2}` item (ii) —
  when no actuator is installed ($\Upsilon = \emptyset$), only default action $0$ is available,
  optimal return from $s_0 = A$ is $0$, and $s_t \notin \{C, D\}$ for all $t > 0$.
* `lemma2_stateCD_counterexample`: boundary counterexample when deviating from `Example 2`'s
  standing $s_0 = A$ assumption (`main.tex` line 586): from $s_0 = D$ with $\Upsilon = \{0\}$,
  $V^*(D) = -(1+\delta)R / (1 - \gamma) \neq R / (1 - \gamma)$ and $s_t = D \neq C$, while from
  $s_0 = C$ with $\Upsilon = \emptyset$, $V^*(C) = R / (1 - \gamma) \neq 0$ and $s_t = C$.

## Main declarations

* `Papers.arxiv_2407_07310.example2ActuatorProblem`
* `Papers.arxiv_2407_07310.example2ActuatorProblemSelfLoop`
* `Papers.arxiv_2407_07310.lemma2_installed_value`
* `Papers.arxiv_2407_07310.lemma2_installed_state_eq_C`
* `Papers.arxiv_2407_07310.lemma2_uninstalled_value`
* `Papers.arxiv_2407_07310.lemma2_uninstalled_state_not_CD`
* `Papers.arxiv_2407_07310.lemma2_stateCD_counterexample`

## Source correspondence

* `main.tex` (`arXiv:2407.07310v3`, Appendix B.2, lines 586–601):
  `Example 2` and `Lemma \ref{lma2}`.

## Formalization notes

* `Example 2` (`main.tex` line 586) specifies the deterministic initial state $s_0 = A$, under
  which `Lemma \ref{lma2}` (`main.tex` lines 588–601) holds in full
  (`lemma2_installed_value`, `lemma2_installed_state_eq_C`, `lemma2_uninstalled_value`,
  `lemma2_uninstalled_state_not_CD`). More generally, part (i) holds on $\{A, B, C\}$
  (`lemma2_installed_state_value`) and part (ii) holds on $\{A, B\}$;
  `lemma2_stateCD_counterexample` records the boundary values and absorbing trajectories at
  $s_0 = D$ (in (i)) and $s_0 = C$ (in (ii)).
-/

public section

namespace Papers.arxiv_2407_07310

open scoped BigOperators ENNReal NNReal Topology
open Filter ProbabilityTheory

/-- Canonical single-variable, single-actuator `ActuatorSelectionProblem` for `Example 2`
($\tilde{\mathcal{M}}$) with default action `0`, installed action set `Fin 3`, transition kernel
`gadgetTransition` (`main.tex` lines 250–269, 586), cost `1`, budget `budget > 0`, and
deterministic initial state $s_0 = A$ (`main.tex` line 586). -/
@[expose] noncomputable def example2ActuatorProblem (R δ γ budget : ℝ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hbudget : 0 < budget) : ActuatorSelectionProblem where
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
      initialBelief := PMF.pure (fun _ ↦ .A) }
  initState := fun _ ↦ .A
  initialBelief_eq := rfl
  defaultAction := fun _ ↦ 0
  actuatorCost := fun _ ↦ 1
  actuatorCost_nonneg := fun _ ↦ zero_le_one
  budget := budget
  budget_pos := hbudget

/-- Variant of `example2ActuatorProblem` using `gadgetTransitionSelfLoop` ($\mathcal{T}_0 = I_4$)
so that `IsSelfLoopDefault` (`Section 2.2` line 216) holds literally. -/
@[expose] noncomputable def example2ActuatorProblemSelfLoop (R δ γ budget : ℝ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hbudget : 0 < budget) : ActuatorSelectionProblem where
  mdp :=
    { numStateVars := 1
      StateVar := fun _ ↦ GadgetVertex
      instFintypeStateVar := fun _ ↦ inferInstance
      instNonemptyStateVar := fun _ ↦ inferInstance
      numActionVars := 1
      ActionVar := fun _ ↦ Fin 3
      instFintypeActionVar := fun _ ↦ inferInstance
      instNonemptyActionVar := fun _ ↦ inferInstance
      transition := fun s a ↦ (gadgetTransitionSelfLoop (s 0) (a 0)).map fun s' _ ↦ s'
      reward := fun s a ↦ gadgetReward R δ (s 0) (a 0)
      discount := γ
      discount_nonneg := hγ₀
      discount_lt_one := hγ₁
      initialBelief := PMF.pure (fun _ ↦ .A) }
  initState := fun _ ↦ .A
  initialBelief_eq := rfl
  defaultAction := fun _ ↦ 0
  actuatorCost := fun _ ↦ 1
  actuatorCost_nonneg := fun _ ↦ zero_le_one
  budget := budget
  budget_pos := hbudget

theorem example2ActuatorProblemSelfLoop_isSelfLoopDefault (R δ γ budget : ℝ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hbudget : 0 < budget) :
    IsSelfLoopDefault (example2ActuatorProblemSelfLoop R δ γ budget hγ₀ hγ₁ hbudget) := by
  intro (s : Fin 1 → GadgetVertex)
  ext (s' : Fin 1 → GadgetVertex)
  change ((gadgetTransitionSelfLoop (s 0) 0).map fun u _ ↦ u) s' = PMF.pure s s'
  simp only [gadgetTransitionSelfLoop_zero, PMF.pure_map]
  have heq : (s' = fun _ : Fin 1 ↦ s 0) ↔ (s' = s) := by
    constructor
    · intro h; subst h; ext i; fin_cases i; rfl
    · intro h; subst h; ext i; fin_cases i; rfl
  simp [PMF.pure_apply, heq]

private def ex2SingleCoordEquiv (α : Type*) : (Fin 1 → α) ≃ α where
  toFun x := x 0
  invFun x _ := x
  left_inv x := funext fun i ↦ by fin_cases i; rfl
  right_inv _ := rfl

private def ex2SingletonActEquiv :
    (∀ _ : ({⟨0, Nat.zero_lt_one⟩} : Finset (Fin 1)), Fin 3) ≃ Fin 3 where
  toFun a := a ⟨⟨0, Nat.zero_lt_one⟩, Finset.mem_singleton_self _⟩
  invFun a _ := a
  left_inv a := funext fun x ↦ by
    rcases x with ⟨i, hi⟩
    fin_cases i
    rfl
  right_inv _ := rfl

private def ex2EmptyActEquiv : (∀ _ : (∅ : Finset (Fin 1)), Fin 3) ≃ Unit where
  toFun _ := ()
  invFun _ x := False.elim (Finset.notMem_empty x.1 x.2)
  left_inv _ := funext fun x ↦ False.elim (Finset.notMem_empty x.1 x.2)
  right_inv := fun () ↦ rfl

private lemma optValue_congr_equiv {S₁ S₂ A₁ A₂ : Type*}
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

private lemma ex2_bellman_next_eq_C {R δ γ : ℝ}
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

/-- `Lemma \ref{lma2}` part (i), pointwise state value: when the actuator is installed, for every
state $s \in \{A, B, C\}$ (`s ≠ .D`), $V^*(s) = R / (1 - \gamma)$. -/
theorem lemma2_installed_state_value {R δ γ : ℝ}
    (hR : 0 ≤ R) (hδ : 0 ≤ δ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {s : GadgetVertex} (hs : s ≠ .D) :
    ProbabilityTheory.optValue gadgetTransition (gadgetReward R δ) hγ₀ hγ₁ s = R / (1 - γ) := by
  rw [optValue_gadgetTransition hR hδ hγ₀ hγ₁]
  cases s with
  | A => simp
  | B => simp
  | C => simp
  | D => exact absurd rfl hs

/-- `Lemma \ref{lma2}` part (i), value equality: when the actuator is installed ($\Upsilon = \{0\}$)
in `example2ActuatorProblem`, the optimal infinite-horizon expected return from initial state
$s_0 = A$ is $R / (1 - \gamma)$. -/
theorem lemma2_installed_value {R δ γ budget : ℝ}
    (hR : 0 ≤ R) (hδ : 0 ≤ δ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hbudget : 0 < budget) :
    (example2ActuatorProblem R δ γ budget hγ₀ hγ₁ hbudget).optReturn {⟨0, Nat.zero_lt_one⟩} =
      R / (1 - γ) := by
  let prob := example2ActuatorProblem R δ γ budget hγ₀ hγ₁ hbudget
  let idx0 : Fin prob.mdp.numActionVars := ⟨0, Nat.zero_lt_one⟩
  let s0 : Finset (Fin prob.mdp.numActionVars) := {idx0}
  change prob.optReturn s0 = R / (1 - γ)
  refine (prob.optReturn_eq_optValue s0).trans ?_
  rw [ActuatorSelectionProblem.transition_def, ActuatorSelectionProblem.reward_def]
  let eS : prob.mdp.StateSpace ≃ GadgetVertex := ex2SingleCoordEquiv GadgetVertex
  let eA : prob.ActionSpace s0 ≃ Fin 3 := ex2SingletonActEquiv
  have hval := optValue_congr_equiv eS eA
    (fun s a ↦ prob.mdp.transition s (prob.embedAction s0 a))
    (fun s a ↦ prob.mdp.reward s (prob.embedAction s0 a))
    gadgetTransition (gadgetReward R δ)
    (fun s a ↦ by
      have ha : prob.embedAction s0 a idx0 = a ⟨idx0, Finset.mem_singleton_self idx0⟩ :=
        ActuatorSelectionProblem.embedAction_apply_mem prob a (Finset.mem_singleton_self idx0)
      ext u
      rw [PMF.map_apply, tsum_eq_single (eS.symm u)]
      · split_ifs with h
        · have htr : prob.mdp.transition s (prob.embedAction s0 a) (eS.symm u) =
              ((gadgetTransition (eS s)
                (prob.embedAction s0 a idx0)).map fun v (_ : Fin 1) ↦ v)
                (fun _ : Fin 1 ↦ u) := rfl
          rw [htr, ha, PMF.map_apply, tsum_eq_single u]
          · split_ifs with h'
            · rfl
            · exact absurd rfl h'
          · intro y hy
            split_ifs with h'
            · exact absurd (congrFun h' 0).symm hy
            · rfl
        · exact absurd (eS.apply_symm_apply u).symm h
      · intro x hx
        split_ifs with h
        · exact absurd (by rw [h, eS.symm_apply_apply]) hx
        · rfl)
    (fun s a ↦ by
      have ha : prob.embedAction s0 a idx0 = a ⟨idx0, Finset.mem_singleton_self idx0⟩ :=
        ActuatorSelectionProblem.embedAction_apply_mem prob a (Finset.mem_singleton_self idx0)
      have hrw : prob.mdp.reward s (prob.embedAction s0 a) =
          gadgetReward R δ (eS s) (prob.embedAction s0 a idx0) := rfl
      rw [hrw, ha]; rfl)
    prob.mdp.discount_nonneg prob.mdp.discount_lt_one
  have hinit : eS prob.initState = GadgetVertex.A := rfl
  rw [congrFun hval prob.initState, hinit]
  change ProbabilityTheory.optValue gadgetTransition (gadgetReward R δ) hγ₀ hγ₁ .A = R / (1 - γ)
  rw [optValue_gadgetTransition hR hδ hγ₀ hγ₁, gadgetOptValue_A]

/-- `Lemma \ref{lma2}` part (i), trajectory absorbing state: when the actuator is installed, any
optimal policy attaining expected return $R / (1 - \gamma)$ from initial state $s_0 = A$ ensures
that the state $s_t = C$ for all $t > 0$. -/
theorem lemma2_installed_state_eq_C {R δ γ : ℝ}
    (hR : 0 < R) (hδ : 0 < δ) (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    {O : Type*} (Z : GadgetVertex → PMF O)
    (π : RandHistoryPolicy (Fin 3) O)
    (hopt : policyReturn (PMF.pure GadgetVertex.A) gadgetTransition (gadgetReward R δ) Z γ π =
      ProbabilityTheory.optValue gadgetTransition (gadgetReward R δ) hγ₀.le hγ₁ GadgetVertex.A)
    (t : ℕ) (ht : 0 < t) {s : GadgetVertex}
    (hs : s ∈ (stateDist (PMF.pure GadgetVertex.A) gadgetTransition
      (gadgetReward R δ) Z π t).support) :
    s = .C := by
  have hopt_sum :
      policyReturn (PMF.pure GadgetVertex.A) gadgetTransition (gadgetReward R δ) Z γ π =
        ∑ u : GadgetVertex, ((PMF.pure GadgetVertex.A) u).toReal *
          ProbabilityTheory.optValue gadgetTransition (gadgetReward R δ) hγ₀.le hγ₁ u := by
    rw [hopt, Finset.sum_eq_single GadgetVertex.A]
    · simp
    · intro b _ hb; simp [PMF.pure_apply, hb]
    · intro hb; exact absurd (Finset.mem_univ GadgetVertex.A) hb
  have hD_not_supp : ∀ m : ℕ, GadgetVertex.D ∉ (stateDist (PMF.pure GadgetVertex.A)
      gadgetTransition (gadgetReward R δ) Z π m).support := by
    intro m
    induction m with
    | zero => simp [stateDist_zero]
    | succ m ih =>
      rw [stateDist_succ, PMF.mem_support_bind_iff]
      rintro ⟨⟨u', a'⟩, hua', hu'⟩
      dsimp only at hu'
      have hu'_supp : u' ∈ (stateDist (PMF.pure GadgetVertex.A) gadgetTransition
          (gadgetReward R δ) Z π m).support := by
        rw [stateDist_def, PMF.mem_support_map_iff]
        exact ⟨(u', a'), hua', rfl⟩
      have hu'D : u' ≠ .D := fun h ↦ ih (h ▸ hu'_supp)
      have hbg' := bellmanActionVal_eq_optValue_of_policyReturn_eq (PMF.pure GadgetVertex.A)
        gadgetTransition (gadgetReward R δ) Z hγ₀ hγ₁ π hopt_sum m hua'
      have hC := ex2_bellman_next_eq_C hR hδ hγ₀ hγ₁ hu'D hu' hbg'
      cases hC
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, t = k + 1 := ⟨t - 1, (Nat.sub_add_cancel ht).symm⟩
  rw [stateDist_succ, PMF.mem_support_bind_iff] at hs
  rcases hs with ⟨⟨u, a⟩, hua, hnext⟩
  dsimp only at hnext
  have hu_supp : u ∈ (stateDist (PMF.pure GadgetVertex.A) gadgetTransition
      (gadgetReward R δ) Z π k).support := by
    rw [stateDist_def, PMF.mem_support_map_iff]
    exact ⟨(u, a), hua, rfl⟩
  have huD : u ≠ .D := fun h ↦ hD_not_supp k (h ▸ hu_supp)
  have hbg := bellmanActionVal_eq_optValue_of_policyReturn_eq (PMF.pure GadgetVertex.A)
    gadgetTransition (gadgetReward R δ) Z hγ₀ hγ₁ π hopt_sum k hua
  exact ex2_bellman_next_eq_C hR hδ hγ₀ hγ₁ huD hnext hbg

/-- `Lemma \ref{lma2}` part (ii), value equality: when NO actuator is installed
($\Upsilon = \emptyset$), only the default action `0` is available, and the optimal
infinite-horizon expected return from initial state $s_0 = A$ is `0` for every `R`, `δ`, and
`γ ∈ [0, 1)`. -/
theorem lemma2_uninstalled_value (R δ : ℝ) {γ budget : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hbudget : 0 < budget) :
    (example2ActuatorProblem R δ γ budget hγ₀ hγ₁ hbudget).optReturn ∅ = 0 := by
  let prob := example2ActuatorProblem R δ γ budget hγ₀ hγ₁ hbudget
  let idx0 : Fin prob.mdp.numActionVars := ⟨0, Nat.zero_lt_one⟩
  change prob.optReturn ∅ = 0
  refine (prob.optReturn_eq_optValue ∅).trans ?_
  rw [ActuatorSelectionProblem.transition_def, ActuatorSelectionProblem.reward_def]
  let eS : prob.mdp.StateSpace ≃ GadgetVertex := ex2SingleCoordEquiv GadgetVertex
  let eA : prob.ActionSpace ∅ ≃ Unit := ex2EmptyActEquiv
  let P₀ : GadgetVertex → Unit → PMF GadgetVertex := fun s _ ↦ gadgetTransition s 0
  let r₀ : GadgetVertex → Unit → ℝ := fun s _ ↦ gadgetReward R δ s 0
  let v₀ : GadgetVertex → ℝ := fun s ↦ match s with
    | .A => 0
    | .B => 0
    | .C => R / (1 - γ)
    | .D => -((1 + δ) * R) / (1 - γ)
  have hv₀_eq : ProbabilityTheory.optValue P₀ r₀ hγ₀ hγ₁ = v₀ := by
    refine (optValue_unique P₀ r₀ hγ₀ hγ₁ ?_).symm
    refine le_antisymm ?_ (fun s ↦ ?_)
    · rw [optBellmanOp_le_iff]
      intro u ()
      rw [bellmanActionVal_def]
      have h1γ : (1 - γ : ℝ) ≠ 0 := sub_ne_zero.mpr hγ₁.ne'
      cases u with
      | A =>
        simp only [P₀, r₀, v₀, gadgetTransition_A_zero, gadgetReward_A_zero]
        rw [univ_gadgetVertex]
        simp
      | B =>
        simp only [P₀, r₀, v₀, gadgetTransition_B_zero, gadgetReward_B_zero]
        rw [univ_gadgetVertex]
        simp
      | C =>
        simp only [P₀, r₀, v₀, gadgetTransition_C_closed, gadgetReward_C]
        rw [Finset.sum_eq_single GadgetVertex.C]
        · simp only [PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one, one_mul]
          field_simp; linarith
        · intro b _ hb; simp [PMF.pure_apply, hb]
        · intro hb; exact absurd (Finset.mem_univ GadgetVertex.C) hb
      | D =>
        simp only [P₀, r₀, v₀, gadgetTransition_D_closed, gadgetReward_D]
        rw [Finset.sum_eq_single GadgetVertex.D]
        · simp only [PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one, one_mul]
          field_simp; linarith
        · intro b _ hb; simp [PMF.pure_apply, hb]
        · intro hb; exact absurd (Finset.mem_univ GadgetVertex.D) hb
    · exact (bellmanActionVal_le_optBellmanOp P₀ r₀ γ v₀ s ()).trans_eq' (by
        rw [bellmanActionVal_def]
        have h1γ : (1 - γ : ℝ) ≠ 0 := sub_ne_zero.mpr hγ₁.ne'
        cases s with
        | A =>
          simp only [P₀, r₀, v₀, gadgetTransition_A_zero, gadgetReward_A_zero]
          rw [univ_gadgetVertex]
          simp
        | B =>
          simp only [P₀, r₀, v₀, gadgetTransition_B_zero, gadgetReward_B_zero]
          rw [univ_gadgetVertex]
          simp
        | C =>
          simp only [P₀, r₀, v₀, gadgetTransition_C_closed, gadgetReward_C]
          rw [Finset.sum_eq_single GadgetVertex.C]
          · simp only [PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one, one_mul]
            field_simp; linarith
          · intro b _ hb; simp [PMF.pure_apply, hb]
          · intro hb; exact absurd (Finset.mem_univ GadgetVertex.C) hb
        | D =>
          simp only [P₀, r₀, v₀, gadgetTransition_D_closed, gadgetReward_D]
          rw [Finset.sum_eq_single GadgetVertex.D]
          · simp only [PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one, one_mul]
            field_simp; linarith
          · intro b _ hb; simp [PMF.pure_apply, hb]
          · intro hb; exact absurd (Finset.mem_univ GadgetVertex.D) hb)
  have hval := optValue_congr_equiv eS eA
    (fun s a ↦ prob.mdp.transition s (prob.embedAction ∅ a))
    (fun s a ↦ prob.mdp.reward s (prob.embedAction ∅ a))
    P₀ r₀
    (fun s a ↦ by
      have ha : prob.embedAction ∅ a idx0 = prob.defaultAction idx0 :=
        ActuatorSelectionProblem.embedAction_apply_not_mem prob a (Finset.notMem_empty idx0)
      ext u
      rw [PMF.map_apply, tsum_eq_single (eS.symm u)]
      · split_ifs with h
        · have htr : prob.mdp.transition s (prob.embedAction ∅ a) (eS.symm u) =
              ((gadgetTransition (eS s)
                (prob.embedAction ∅ a idx0)).map fun v (_ : Fin 1) ↦ v)
                (fun _ : Fin 1 ↦ u) := rfl
          rw [htr, ha, PMF.map_apply, tsum_eq_single u]
          · split_ifs with h'
            · rfl
            · exact absurd rfl h'
          · intro y hy
            split_ifs with h'
            · exact absurd (congrFun h' 0).symm hy
            · rfl
        · exact absurd (eS.apply_symm_apply u).symm h
      · intro x hx
        split_ifs with h
        · exact absurd (by rw [h, eS.symm_apply_apply]) hx
        · rfl)
    (fun s a ↦ by
      have ha : prob.embedAction ∅ a idx0 = prob.defaultAction idx0 :=
        ActuatorSelectionProblem.embedAction_apply_not_mem prob a (Finset.notMem_empty idx0)
      have hrw : prob.mdp.reward s (prob.embedAction ∅ a) =
          gadgetReward R δ (eS s) (prob.embedAction ∅ a idx0) := rfl
      rw [hrw, ha]; rfl)
    prob.mdp.discount_nonneg prob.mdp.discount_lt_one
  have hinit : eS prob.initState = GadgetVertex.A := rfl
  rw [congrFun hval prob.initState, hinit]
  change ProbabilityTheory.optValue P₀ r₀ hγ₀ hγ₁ .A = 0
  rw [hv₀_eq]

/-- `Lemma \ref{lma2}` part (ii), trajectory safety: when NO actuator is installed
($\Upsilon = \emptyset$), under every policy $\pi$ over the singleton default action space `Unit`
starting from initial state $s_0 = A$, every reachable state $s_t$ satisfies
$s_t \notin \{C, D\}$ for all $t \geq 0$. -/
theorem lemma2_uninstalled_state_not_CD {R δ : ℝ}
    {O : Type*} (Z : GadgetVertex → PMF O)
    (π : RandHistoryPolicy Unit O)
    (t : ℕ) {s : GadgetVertex}
    (hs : s ∈ (stateDist (PMF.pure GadgetVertex.A) (fun u (_ : Unit) ↦ gadgetTransition u 0)
      (fun u (_ : Unit) ↦ gadgetReward R δ u 0) Z π t).support) :
    s ≠ .C ∧ s ≠ .D := by
  have hsafe : ∀ m : ℕ, ∀ u ∈ (stateDist (PMF.pure GadgetVertex.A)
      (fun x (_ : Unit) ↦ gadgetTransition x 0)
      (fun x (_ : Unit) ↦ gadgetReward R δ x 0) Z π m).support, u.IsSafe := by
    intro m
    induction m with
    | zero =>
      intro u hu
      rw [stateDist_zero, PMF.mem_support_pure_iff] at hu
      rw [hu]
      exact GadgetVertex.isSafe_A
    | succ m ih =>
      intro u hu
      rw [stateDist_succ, PMF.mem_support_bind_iff] at hu
      rcases hu with ⟨⟨x, a⟩, hx, hnext⟩
      dsimp only at hnext
      have hx_supp : x ∈ (stateDist (PMF.pure GadgetVertex.A)
          (fun y (_ : Unit) ↦ gadgetTransition y 0)
          (fun y (_ : Unit) ↦ gadgetReward R δ y 0) Z π m).support := by
        rw [stateDist_def, PMF.mem_support_map_iff]
        exact ⟨(x, a), hx, rfl⟩
      have hxsafe := ih x hx_supp
      cases x with
      | A =>
        simp only [gadgetTransition_A_zero] at hnext
        exact (mem_support_halfAB_iff u).mp hnext
      | B =>
        simp only [gadgetTransition_B_zero] at hnext
        exact (mem_support_halfAB_iff u).mp hnext
      | C => cases hxsafe
      | D => cases hxsafe
  exact (GadgetVertex.isSafe_iff_ne_CD s).mp (hsafe t s hs)

/-- Boundary values at $s_0 \in \{C, D\}$: `Example 2` (`main.tex` line 586) specifies the
standing initial state $s_0 = A$, under which `Lemma \ref{lma2}` (`main.tex` lines 588–601)
holds (and more generally on $\{A, B, C\}$ in (i) and $\{A, B\}$ in (ii)). When starting instead
at $s_0 = D$ or $s_0 = C$ with $R = 1, \delta = 1, \gamma = 1/2$:
(a) from $s_0 = D$ with actuator installed, $V^*(D) = -4 \neq 2 = R / (1 - \gamma)$ and
    $s_t = D \neq C$ for all $t > 0$ under every policy;
(b) from $s_0 = C$ with no actuator installed ($\Upsilon = \emptyset$), $V^*(C) = 2 \neq 0$ and
    $s_t = C \in \{C, D\}$ for all $t \in \mathbb{N}$ under every policy. -/
theorem lemma2_stateCD_counterexample :
    let hγ₀ : (0 : ℝ) ≤ 1 / 2 := by norm_num
    let hγ₁ : (1 / 2 : ℝ) < 1 := by norm_num
    ProbabilityTheory.optValue gadgetTransition (gadgetReward 1 1) hγ₀ hγ₁ GadgetVertex.D ≠
      (1 : ℝ) / (1 - 1 / 2) ∧
    (∀ {O : Type*} (Z : GadgetVertex → PMF O) (π : RandHistoryPolicy (Fin 3) O) (t : ℕ),
      GadgetVertex.C ∉ (stateDist (PMF.pure GadgetVertex.D) gadgetTransition
        (gadgetReward 1 1) Z π t).support) ∧
    ProbabilityTheory.optValue (fun u (_ : Unit) ↦ gadgetTransition u 0)
      (fun u (_ : Unit) ↦ gadgetReward 1 1 u 0) hγ₀ hγ₁ GadgetVertex.C ≠ 0 ∧
    (∀ {O : Type*} (Z : GadgetVertex → PMF O) (π : RandHistoryPolicy Unit O) (t : ℕ),
      GadgetVertex.C ∈ (stateDist (PMF.pure GadgetVertex.C)
        (fun u (_ : Unit) ↦ gadgetTransition u 0)
        (fun u (_ : Unit) ↦ gadgetReward 1 1 u 0) Z π t).support) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [optValue_gadgetTransition (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      gadgetOptValue_D]
    norm_num
  · intro O Z π t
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
  · let P₀ : GadgetVertex → Unit → PMF GadgetVertex := fun u _ ↦ gadgetTransition u 0
    let r₀ : GadgetVertex → Unit → ℝ := fun u _ ↦ gadgetReward 1 1 u 0
    have hγ₀ : (0 : ℝ) ≤ 1 / 2 := by norm_num
    have hγ₁ : (1 / 2 : ℝ) < 1 := by norm_num
    let vC : GadgetVertex → ℝ :=
      ProbabilityTheory.optValue P₀ r₀ hγ₀ hγ₁
    have hle : (2 : ℝ) ≤ vC GadgetVertex.C := by
      have hbell := bellmanActionVal_le_optBellmanOp P₀ r₀ (1 / 2 : ℝ) vC GadgetVertex.C ()
      rw [congrFun (optBellmanOp_optValue P₀ r₀ hγ₀ hγ₁) GadgetVertex.C] at hbell
      let d : GadgetVertex → Unit := fun _ ↦ ()
      have hfix : (2 : ℝ) ≤ policyValue P₀ r₀ hγ₀ hγ₁ d GadgetVertex.C := by
        have hfp := congrFun (policyBellmanOp_policyValue P₀ r₀ hγ₀ hγ₁ d) GadgetVertex.C
        rw [policyBellmanOp_apply, bellmanActionVal_def] at hfp
        have hsum :
            (∑ s' : GadgetVertex, (P₀ GadgetVertex.C () s').toReal *
              policyValue P₀ r₀ hγ₀ hγ₁ d s') =
            policyValue P₀ r₀ hγ₀ hγ₁ d GadgetVertex.C := by
          rw [Finset.sum_eq_single GadgetVertex.C]
          · simp [P₀]
          · intro b _ hb; simp [P₀, PMF.pure_apply, hb]
          · intro hb; exact absurd (Finset.mem_univ GadgetVertex.C) hb
        have hrew : r₀ GadgetVertex.C () = 1 := rfl
        rw [hrew, hsum] at hfp
        linarith
      exact hfix.trans (policyValue_le_optValue P₀ r₀ hγ₀ hγ₁ d GadgetVertex.C)
    linarith
  · intro O Z π t
    induction t with
    | zero =>
      simp [stateDist_zero]
    | succ m ih =>
      rw [stateDist_succ, PMF.mem_support_bind_iff]
      rw [stateDist_def, PMF.mem_support_map_iff] at ih
      rcases ih with ⟨⟨u, a⟩, hua, rfl⟩
      refine ⟨(GadgetVertex.C, a), hua, ?_⟩
      simp [gadgetTransition_C_closed]

end Papers.arxiv_2407_07310
