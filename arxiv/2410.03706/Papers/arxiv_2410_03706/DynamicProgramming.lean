module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Krame Kadurha, "Topological
   Foundations of Reinforcement Learning", arXiv:2410.03706 (v1),
   https://arxiv.org/abs/2410.03706. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03706.MarkovDecisionProcess

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Dynamic Programming Algorithms for Finite Markov Decision Processes

Formalization of Section 3.3.1 ("Dynamic Programming based algorithms or Model-based algorithms")
of Chapter 3 ("Overview on Reinforcement Learning", `chapter2.tex`, lines 193–340, compiled as
Chapter 3 in `main.tex`) of David Krame Kadurha,
*Topological Foundations of Reinforcement Learning*, `arXiv:2410.03706v1`, under standard Lean
axioms, built on `Papers.arxiv_2410_03706.MarkovDecisionProcess` and
`PaperLib.Probability.Decision.MarkovDecisionProcess.Basic`.

## Main declarations

- **Synchronous iterative policy evaluation**: `policyEvalIter`, `policyEvalIter_zero`,
  `policyEvalIter_succ`, `tendsto_policyEvalIter`, `norm_randPolicyBellmanOp_sub_stateValueFn_le`,
  `norm_policyEvalIter_sub_stateValueFn_le_of_step_lt`.
- **Gauss–Seidel in-place policy evaluation (Algorithm `alg:policy_evaluation`)**:
  `policyEvalInPlaceStep`, `policyEvalInPlacePrefix`, `policyEvalInPlaceSweep`,
  `policyEvalInPlaceSweep_stateValueFn`, `norm_policyEvalInPlaceSweep_sub_le`,
  `contractingWith_policyEvalInPlaceSweep`, `isFixedPt_policyEvalInPlaceSweep_iff`,
  `policyEvalInPlaceIter`, `tendsto_policyEvalInPlaceIter`, `policyEvalInPlaceSweepDelta`,
  `policyEvalInPlaceSweepDelta_eq_norm`,
  `norm_policyEvalInPlaceIter_sub_stateValueFn_le_of_delta_lt`.
- **Policy improvement & policy iteration (Algorithm `alg:policy_improvement`)**:
  `improvedPolicy`, `policyProb_improvedPolicy`,
  `randPolicyBellmanOp_improvedPolicy_eq_optBellmanOp`, `policyLe_improvedPolicy`, `policyIter`,
  `policyLe_policyIter_succ`.
- **Value iteration**: `valueIter`, `valueIter_zero`, `valueIter_succ`,
  `norm_valueIter_sub_optimalStateValueFn_le`, `tendsto_valueIter`.

## Source correspondence

Corresponds to Section 3.3.1 (`chapter2.tex:193–340`, Eq. (3.3.1), Eq. `eq:QvalueBetter`,
Algorithms `alg:policy_evaluation` and `alg:policy_improvement`, Figures `fig:policyIteration` and
`fig:ValueIteration`):
- Synchronous & in-place policy evaluation (`alg:policy_evaluation`, `chapter2.tex:200–226`):
  `policyEvalIter`, `tendsto_policyEvalIter`, `policyEvalInPlaceSweep`,
  `contractingWith_policyEvalInPlaceSweep`, `tendsto_policyEvalInPlaceIter`,
  `policyEvalInPlaceSweepDelta_eq_norm`,
  `norm_policyEvalInPlaceIter_sub_stateValueFn_le_of_delta_lt`.
- Greedy policy improvement & policy iteration (`alg:policy_improvement`, `chapter2.tex:254–331`):
  `improvedPolicy`, `policyProb_improvedPolicy`,
  `randPolicyBellmanOp_improvedPolicy_eq_optBellmanOp`, `policyLe_improvedPolicy`, `policyIter`,
  `policyLe_policyIter_succ`.
- Value iteration (`chapter2.tex:332–338`): `valueIter`, `valueIter_succ`,
  `norm_valueIter_sub_optimalStateValueFn_le`, `tendsto_valueIter`.

## Formalization Notes

None.
-/

public section
noncomputable section
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2410_03706

/-! ### Section 3.3.1: Synchronous Policy Evaluation, In-Place Sweep, Policy/Value Iteration -/

section SynchronousPolicyEvaluation

variable {S A : Type*} [Fintype S] [Fintype A]

/-- Iterative policy evaluation sequence $v_\pi^k = (T^\pi)^k v_0$ computing successive
synchronous Bellman backups for a stochastic policy $\pi$. -/
def policyEvalIter (P : S → A → PMF S) (r : S → A → ℝ) (γ : ℝ) (π : S → PMF A)
    (v₀ : S → ℝ) (k : ℕ) : S → ℝ :=
  (ProbabilityTheory.randPolicyBellmanOp P r γ π)^[k] v₀

lemma policyEvalIter_def (P : S → A → PMF S) (r : S → A → ℝ) (γ : ℝ) (π : S → PMF A)
    (v₀ : S → ℝ) (k : ℕ) :
    policyEvalIter P r γ π v₀ k = (ProbabilityTheory.randPolicyBellmanOp P r γ π)^[k] v₀ := (rfl)

@[simp, grind =]
lemma policyEvalIter_zero (P : S → A → PMF S) (r : S → A → ℝ) (γ : ℝ) (π : S → PMF A)
    (v₀ : S → ℝ) : policyEvalIter P r γ π v₀ 0 = v₀ := (rfl)

/-- One-step recurrence of iterative policy evaluation:
$v_\pi^{k+1}(s) = \sum_{a \in \mathcal{A}} \pi(a \mid s)\left(r(s, a) + \gamma \sum_{s' \in
\mathcal{S}} p(s' \mid s, a)\,v_\pi^k(s')\right)$. -/
theorem policyEvalIter_succ (P : S → A → PMF S) (r : S → A → ℝ) (γ : ℝ) (π : S → PMF A)
    (v₀ : S → ℝ) (k : ℕ) (s : S) :
    policyEvalIter P r γ π v₀ (k + 1) s =
      ∑ a : A, policyProb π s a *
        (r s a + γ * ∑ s' : S, (P s a s').toReal * policyEvalIter P r γ π v₀ k s') := by
  rw [policyEvalIter_def, Function.iterate_succ_apply',
    ProbabilityTheory.randPolicyBellmanOp_apply]
  simp_rw [ProbabilityTheory.bellmanActionVal_def, ← policyProb_def π, ← policyEvalIter_def]

/-- Iterative policy evaluation $v_\pi^k$ converges to the exact state-value function $v_\pi$ as
$k \to \infty$ from any initialization $v_0$. -/
theorem tendsto_policyEvalIter (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (π : S → PMF A) (v₀ : S → ℝ) :
    Filter.Tendsto (policyEvalIter P r γ π v₀) Filter.atTop
      (𝓝 (stateValueFn P r hγ₀ hγ₁ π)) := by
  have hfn : policyEvalIter P r γ π v₀ =
      fun k ↦ (ProbabilityTheory.randPolicyBellmanOp P r γ π)^[k] v₀ :=
    funext (policyEvalIter_def P r γ π v₀)
  rw [hfn, stateValueFn_def, ProbabilityTheory.randPolicyValue_def]
  exact (ProbabilityTheory.contractingWith_randPolicyBellmanOp P r hγ₀ hγ₁ π
    ).tendsto_iterate_fixedPoint v₀

/-- A posteriori error bound for a single policy-evaluation sweep:
$\|T^\pi v - v_\pi\|_\infty \le \frac{\gamma}{1 - \gamma} \|T^\pi v - v\|_\infty$. -/
theorem norm_randPolicyBellmanOp_sub_stateValueFn_le (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) (v : S → ℝ) :
    ‖ProbabilityTheory.randPolicyBellmanOp P r γ π v - stateValueFn P r hγ₀ hγ₁ π‖ ≤
      γ / (1 - γ) * ‖ProbabilityTheory.randPolicyBellmanOp P r γ π v - v‖ := by
  set T := ProbabilityTheory.randPolicyBellmanOp P r γ π
  have hfp : T (stateValueFn P r hγ₀ hγ₁ π) = stateValueFn P r hγ₀ hγ₁ π := by
    rw [stateValueFn_def]
    exact ProbabilityTheory.randPolicyBellmanOp_randPolicyValue P r hγ₀ hγ₁ π
  set vStar := stateValueFn P r hγ₀ hγ₁ π
  have h1 : ‖T v - vStar‖ ≤ γ * ‖v - vStar‖ := by
    calc
      ‖T v - vStar‖ = ‖T v - T vStar‖ := by rw [hfp]
      _ ≤ γ * ‖v - vStar‖ :=
        ProbabilityTheory.norm_randPolicyBellmanOp_sub_le P r hγ₀ π v vStar
  have h2 : ‖v - vStar‖ ≤ ‖v - T v‖ + ‖T v - vStar‖ :=
    norm_sub_le_norm_sub_add_norm_sub v (T v) vStar
  rw [norm_sub_rev v (T v)] at h2
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  rw [div_mul_eq_mul_div, le_div_iff₀ h1γ]
  nlinarith

/-- Stopping-criterion guarantee for synchronous policy evaluation: if the maximum state-value
change at sweep $k$ satisfies $\|v_\pi^{k+1} - v_\pi^k\|_\infty < \varepsilon$, then
$v_\pi^{k+1}$ is within $\frac{\gamma}{1 - \gamma}\,\varepsilon$ of $v_\pi$. -/
theorem norm_policyEvalIter_sub_stateValueFn_le_of_step_lt (P : S → A → PMF S) (r : S → A → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) (v₀ : S → ℝ) (k : ℕ) {ε : ℝ}
    (hδ : ‖policyEvalIter P r γ π v₀ (k + 1) - policyEvalIter P r γ π v₀ k‖ < ε) :
    ‖policyEvalIter P r γ π v₀ (k + 1) - stateValueFn P r hγ₀ hγ₁ π‖ ≤
      γ / (1 - γ) * ε := by
  have hstep : policyEvalIter P r γ π v₀ (k + 1) =
      ProbabilityTheory.randPolicyBellmanOp P r γ π (policyEvalIter P r γ π v₀ k) :=
    Function.iterate_succ_apply' (ProbabilityTheory.randPolicyBellmanOp P r γ π) k v₀
  rw [hstep] at hδ ⊢
  refine (norm_randPolicyBellmanOp_sub_stateValueFn_le P r hγ₀ hγ₁ π _).trans ?_
  exact mul_le_mul_of_nonneg_left hδ.le (div_nonneg hγ₀ (sub_nonneg.mpr hγ₁.le))

end SynchronousPolicyEvaluation

/-! ### Algorithm `alg:policy_evaluation`: Gauss–Seidel In-Place Policy Evaluation Sweep -/

section InPlacePolicyEvaluation

variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S]

/-- Single in-place Gauss–Seidel update at state $s$ (`chapter2.tex:218`): replaces the entry
$v(s)$ with $(T^\pi v)(s)$ while preserving $v(s')$ for $s' \ne s$. -/
def policyEvalInPlaceStep (P : S → A → PMF S) (r : S → A → ℝ) (γ : ℝ) (π : S → PMF A)
    (v : S → ℝ) (s : S) : S → ℝ :=
  Function.update v s (ProbabilityTheory.randPolicyBellmanOp P r γ π v s)

lemma policyEvalInPlaceStep_def (P : S → A → PMF S) (r : S → A → ℝ) (γ : ℝ) (π : S → PMF A)
    (v : S → ℝ) (s : S) :
    policyEvalInPlaceStep P r γ π v s =
      Function.update v s (ProbabilityTheory.randPolicyBellmanOp P r γ π v s) := (rfl)

@[simp, grind =]
lemma policyEvalInPlaceStep_same (P : S → A → PMF S) (r : S → A → ℝ) (γ : ℝ) (π : S → PMF A)
    (v : S → ℝ) (s : S) :
    policyEvalInPlaceStep P r γ π v s s =
      ProbabilityTheory.randPolicyBellmanOp P r γ π v s :=
  Function.update_self s _ v

@[simp, grind =]
lemma policyEvalInPlaceStep_ne (P : S → A → PMF S) (r : S → A → ℝ) (γ : ℝ) (π : S → PMF A)
    (v : S → ℝ) {s s' : S} (hne : s' ≠ s) :
    policyEvalInPlaceStep P r γ π v s s' = v s' :=
  Function.update_of_ne hne _ v

/-- First $k$ in-place state updates of an enumeration `e : Fin n ≃ S` in one Gauss–Seidel
sweep. -/
def policyEvalInPlacePrefix (P : S → A → PMF S) (r : S → A → ℝ) (γ : ℝ) (π : S → PMF A)
    {n : ℕ} (e : Fin n ≃ S) : ℕ → (S → ℝ) → (S → ℝ)
  | 0, v => v
  | k + 1, v =>
    if hk : k < n then
      policyEvalInPlaceStep P r γ π (policyEvalInPlacePrefix P r γ π e k v) (e ⟨k, hk⟩)
    else
      policyEvalInPlacePrefix P r γ π e k v

lemma policyEvalInPlacePrefix_zero (P : S → A → PMF S) (r : S → A → ℝ) (γ : ℝ) (π : S → PMF A)
    {n : ℕ} (e : Fin n ≃ S) (v : S → ℝ) : policyEvalInPlacePrefix P r γ π e 0 v = v := (rfl)

lemma policyEvalInPlacePrefix_succ_of_lt (P : S → A → PMF S) (r : S → A → ℝ) (γ : ℝ)
    (π : S → PMF A) {n : ℕ} (e : Fin n ≃ S) {k : ℕ} (hk : k < n) (v : S → ℝ) :
    policyEvalInPlacePrefix P r γ π e (k + 1) v =
      policyEvalInPlaceStep P r γ π (policyEvalInPlacePrefix P r γ π e k v) (e ⟨k, hk⟩) := by
  simp [policyEvalInPlacePrefix, hk]

/-- Full Gauss–Seidel in-place sweep over all states `S` in order `e : Fin (Fintype.card S) ≃ S`,
formalizing the inner `for` loop of Algorithm `alg:policy_evaluation` (`chapter2.tex:216–220`). -/
def policyEvalInPlaceSweep (P : S → A → PMF S) (r : S → A → ℝ) (γ : ℝ) (π : S → PMF A)
    (e : Fin (Fintype.card S) ≃ S) (v : S → ℝ) : S → ℝ :=
  policyEvalInPlacePrefix P r γ π e (Fintype.card S) v

lemma policyEvalInPlaceSweep_def (P : S → A → PMF S) (r : S → A → ℝ) (γ : ℝ) (π : S → PMF A)
    (e : Fin (Fintype.card S) ≃ S) (v : S → ℝ) :
    policyEvalInPlaceSweep P r γ π e v = policyEvalInPlacePrefix P r γ π e (Fintype.card S) v :=
  (rfl)

private lemma policyEvalInPlacePrefix_unvisited_eq (P : S → A → PMF S) (r : S → A → ℝ) (γ : ℝ)
    (π : S → PMF A) {n : ℕ} (e : Fin n ≃ S) (v : S → ℝ) {k : ℕ} (hk : k ≤ n) (j : ℕ)
    (hjk : k ≤ j) (hjn : j < n) :
    policyEvalInPlacePrefix P r γ π e k v (e ⟨j, hjn⟩) = v (e ⟨j, hjn⟩) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hkn : k < n := Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk
    rw [policyEvalInPlacePrefix_succ_of_lt _ _ _ _ _ hkn]
    have hne : e ⟨j, hjn⟩ ≠ e ⟨k, hkn⟩ := by
      intro heq
      have hfin := e.injective heq
      have hval : j = k := congr_arg Fin.val hfin
      omega
    rw [policyEvalInPlaceStep_ne _ _ _ _ _ hne]
    exact ih (Nat.le_of_lt hkn) (Nat.le_of_succ_le hjk)

private lemma policyEvalInPlacePrefix_visited_eq (P : S → A → PMF S) (r : S → A → ℝ) (γ : ℝ)
    (π : S → PMF A) {n : ℕ} (e : Fin n ≃ S) (v : S → ℝ) {k m : ℕ} (hkm : k ≤ m) (hm : m ≤ n)
    (j : ℕ) (hjk : j < k) (hjn : j < n) :
    policyEvalInPlacePrefix P r γ π e m v (e ⟨j, hjn⟩) =
      policyEvalInPlacePrefix P r γ π e k v (e ⟨j, hjn⟩) := by
  induction m with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; rfl
  | succ m ih =>
    by_cases hkm' : k = m + 1
    · subst hkm'; rfl
    · have hle : k ≤ m := by omega
      have hmn : m < n := Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm
      rw [policyEvalInPlacePrefix_succ_of_lt _ _ _ _ _ hmn]
      have hne : e ⟨j, hjn⟩ ≠ e ⟨m, hmn⟩ := by
        intro heq
        have hval : j = m := congr_arg Fin.val (e.injective heq)
        omega
      rw [policyEvalInPlaceStep_ne _ _ _ _ _ hne]
      exact ih hle (Nat.le_of_lt hmn)

/-- Every fixed point of $T^\pi$ is fixed by every Gauss–Seidel prefix step and sweep. -/
private lemma policyEvalInPlacePrefix_of_fixedPt (P : S → A → PMF S) (r : S → A → ℝ) (γ : ℝ)
    (π : S → PMF A) {n : ℕ} (e : Fin n ≃ S) {v : S → ℝ}
    (hv : ProbabilityTheory.randPolicyBellmanOp P r γ π v = v) (k : ℕ) :
    policyEvalInPlacePrefix P r γ π e k v = v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases hk : k < n
    · rw [policyEvalInPlacePrefix_succ_of_lt _ _ _ _ _ hk, ih, policyEvalInPlaceStep_def, hv]
      exact Function.update_eq_self _ v
    · simp [policyEvalInPlacePrefix, hk, ih]

/-- The exact state-value function $v_\pi$ is a fixed point of the Gauss–Seidel sweep. -/
@[simp]
theorem policyEvalInPlaceSweep_stateValueFn (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) (e : Fin (Fintype.card S) ≃ S) :
    policyEvalInPlaceSweep P r γ π e (stateValueFn P r hγ₀ hγ₁ π) =
      stateValueFn P r hγ₀ hγ₁ π := by
  rw [policyEvalInPlaceSweep_def]
  refine policyEvalInPlacePrefix_of_fixedPt P r γ π e ?_ (Fintype.card S)
  rw [stateValueFn_def]
  exact ProbabilityTheory.randPolicyBellmanOp_randPolicyValue P r hγ₀ hγ₁ π

private lemma policyEvalInPlacePrefix_contraction_aux (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (π : S → PMF A) {n : ℕ} (e : Fin n ≃ S) (v w : S → ℝ)
    (k : ℕ) (hk : k ≤ n) :
    ‖policyEvalInPlacePrefix P r γ π e k v - policyEvalInPlacePrefix P r γ π e k w‖ ≤
      ‖v - w‖ ∧
    ∀ j : ℕ, j < k → ∀ hj : j < n,
      |policyEvalInPlacePrefix P r γ π e k v (e ⟨j, hj⟩) -
        policyEvalInPlacePrefix P r γ π e k w (e ⟨j, hj⟩)| ≤ γ * ‖v - w‖ := by
  induction k with
  | zero =>
    refine ⟨le_rfl, fun j hj _ ↦ False.elim (Nat.not_lt_zero j hj)⟩
  | succ k ih =>
    have hkn : k < n := Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk
    obtain ⟨ih_norm, ih_pt⟩ := ih (Nat.le_of_lt hkn)
    set u := policyEvalInPlacePrefix P r γ π e k v
    set z := policyEvalInPlacePrefix P r γ π e k w
    set s₀ := e ⟨k, hkn⟩
    have hstep_s₀ :
        |policyEvalInPlaceStep P r γ π u s₀ s₀ - policyEvalInPlaceStep P r γ π z s₀ s₀| ≤
          γ * ‖v - w‖ := by
      rw [policyEvalInPlaceStep_same, policyEvalInPlaceStep_same]
      have hpt :
          ‖ProbabilityTheory.randPolicyBellmanOp P r γ π u s₀ -
            ProbabilityTheory.randPolicyBellmanOp P r γ π z s₀‖ ≤
            ‖ProbabilityTheory.randPolicyBellmanOp P r γ π u -
              ProbabilityTheory.randPolicyBellmanOp P r γ π z‖ :=
        norm_le_pi_norm (ProbabilityTheory.randPolicyBellmanOp P r γ π u -
          ProbabilityTheory.randPolicyBellmanOp P r γ π z) s₀
      rw [Real.norm_eq_abs] at hpt
      have hcon := (ProbabilityTheory.norm_randPolicyBellmanOp_sub_le P r hγ₀ π u z).trans
        (mul_le_mul_of_nonneg_left ih_norm hγ₀)
      exact hpt.trans hcon
    have hnorm' : ‖policyEvalInPlaceStep P r γ π u s₀ - policyEvalInPlaceStep P r γ π z s₀‖ ≤
        ‖v - w‖ := by
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg (v - w))).mpr fun s ↦ ?_
      rw [Pi.sub_apply, Real.norm_eq_abs]
      by_cases hs : s = s₀
      · subst hs
        exact hstep_s₀.trans (mul_le_of_le_one_left (norm_nonneg (v - w)) hγ₁)
      · rw [policyEvalInPlaceStep_ne _ _ _ _ _ hs, policyEvalInPlaceStep_ne _ _ _ _ _ hs]
        have hus : ‖(u - z) s‖ ≤ ‖u - z‖ := norm_le_pi_norm (u - z) s
        rw [Pi.sub_apply, Real.norm_eq_abs] at hus
        exact hus.trans ih_norm
    refine ⟨?_, ?_⟩
    · simpa [policyEvalInPlacePrefix_succ_of_lt _ _ _ _ _ hkn, u, z, s₀] using hnorm'
    · intro j hj hjn
      simp_rw [policyEvalInPlacePrefix_succ_of_lt _ _ _ _ _ hkn]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjk | hjk_eq
      · have hne : e ⟨j, hjn⟩ ≠ e ⟨k, hkn⟩ := by
          intro heq
          have hval : j = k := congr_arg Fin.val (e.injective heq)
          omega
        rw [policyEvalInPlaceStep_ne _ _ _ _ _ hne, policyEvalInPlaceStep_ne _ _ _ _ _ hne]
        exact ih_pt j hjk hjn
      · subst hjk_eq
        simpa [u, z, s₀] using hstep_s₀

/-- Contraction of one full Gauss–Seidel sweep `policyEvalInPlaceSweep` in the supremum norm with
factor $\gamma$: $\|T_{\mathrm{GS}}^\pi v - T_{\mathrm{GS}}^\pi w\|_\infty \le \gamma
\|v - w\|_\infty$. -/
theorem norm_policyEvalInPlaceSweep_sub_le (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (π : S → PMF A) (e : Fin (Fintype.card S) ≃ S) (v w : S → ℝ) :
    ‖policyEvalInPlaceSweep P r γ π e v - policyEvalInPlaceSweep P r γ π e w‖ ≤
      γ * ‖v - w‖ := by
  have haux := (policyEvalInPlacePrefix_contraction_aux P r hγ₀ hγ₁ π e v w
    (Fintype.card S) le_rfl).2
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hγ₀ (norm_nonneg (v - w)))).mpr fun s ↦ ?_
  rw [Pi.sub_apply, Real.norm_eq_abs]
  simp_rw [policyEvalInPlaceSweep_def]
  have he : e (e.symm s) = s := e.apply_symm_apply s
  have hpt := haux (e.symm s).1 (e.symm s).2 (e.symm s).2
  simpa only [Fin.eta, he] using hpt

/-- The Gauss–Seidel policy-evaluation sweep operator `policyEvalInPlaceSweep` is a strict
$\gamma$-contraction on $(S \to \mathbb{R}, \|\cdot\|_\infty)$ for $\gamma \in [0, 1)$. -/
theorem contractingWith_policyEvalInPlaceSweep (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) (e : Fin (Fintype.card S) ≃ S) :
    ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) (policyEvalInPlaceSweep P r γ π e) :=
  ⟨Subtype.mk_lt_mk.mpr hγ₁, LipschitzWith.of_dist_le_mul fun v w ↦ by
    change dist (policyEvalInPlaceSweep P r γ π e v) (policyEvalInPlaceSweep P r γ π e w) ≤
      γ * dist v w
    simpa [dist_eq_norm] using norm_policyEvalInPlaceSweep_sub_le P r hγ₀ hγ₁.le π e v w⟩

/-- A value vector $v : S \to \mathbb{R}$ is a fixed point of the Gauss–Seidel sweep if and only
if it equals $v_\pi$ (equivalently, if and only if $T^\pi v = v$). -/
theorem isFixedPt_policyEvalInPlaceSweep_iff (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) (e : Fin (Fintype.card S) ≃ S) (v : S → ℝ) :
    policyEvalInPlaceSweep P r γ π e v = v ↔ v = stateValueFn P r hγ₀ hγ₁ π := by
  constructor
  · intro hv
    have hc := contractingWith_policyEvalInPlaceSweep P r hγ₀ hγ₁ π e
    have h1 := hc.fixedPoint_unique hv
    have h2 := hc.fixedPoint_unique (policyEvalInPlaceSweep_stateValueFn P r hγ₀ hγ₁ π e)
    exact h1.trans h2.symm
  · rintro rfl
    exact policyEvalInPlaceSweep_stateValueFn P r hγ₀ hγ₁ π e

/-- Gauss–Seidel in-place iterative policy evaluation sequence $v_k = (T_{\mathrm{GS}}^\pi)^k v_0$
executing `k` full in-place sweeps (Algorithm `alg:policy_evaluation`, `chapter2.tex:214–224`). -/
def policyEvalInPlaceIter (P : S → A → PMF S) (r : S → A → ℝ) (γ : ℝ) (π : S → PMF A)
    (e : Fin (Fintype.card S) ≃ S) (v₀ : S → ℝ) (k : ℕ) : S → ℝ :=
  (policyEvalInPlaceSweep P r γ π e)^[k] v₀

lemma policyEvalInPlaceIter_def (P : S → A → PMF S) (r : S → A → ℝ) (γ : ℝ) (π : S → PMF A)
    (e : Fin (Fintype.card S) ≃ S) (v₀ : S → ℝ) (k : ℕ) :
    policyEvalInPlaceIter P r γ π e v₀ k = (policyEvalInPlaceSweep P r γ π e)^[k] v₀ := (rfl)

@[simp, grind =]
lemma policyEvalInPlaceIter_zero (P : S → A → PMF S) (r : S → A → ℝ) (γ : ℝ) (π : S → PMF A)
    (e : Fin (Fintype.card S) ≃ S) (v₀ : S → ℝ) :
    policyEvalInPlaceIter P r γ π e v₀ 0 = v₀ := (rfl)

/-- Convergence of Gauss–Seidel in-place policy evaluation (Algorithm `alg:policy_evaluation`) to
the exact state-value function $v_\pi$ from any initialization $v_0$. -/
theorem tendsto_policyEvalInPlaceIter (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (π : S → PMF A) (e : Fin (Fintype.card S) ≃ S) (v₀ : S → ℝ) :
    Filter.Tendsto (policyEvalInPlaceIter P r γ π e v₀) Filter.atTop
      (𝓝 (stateValueFn P r hγ₀ hγ₁ π)) := by
  have hc := contractingWith_policyEvalInPlaceSweep P r hγ₀ hγ₁ π e
  have hfp : hc.fixedPoint (policyEvalInPlaceSweep P r γ π e) = stateValueFn P r hγ₀ hγ₁ π :=
    (hc.fixedPoint_unique (policyEvalInPlaceSweep_stateValueFn P r hγ₀ hγ₁ π e)).symm
  rw [← hfp]
  exact hc.tendsto_iterate_fixedPoint v₀

/-- Running maximum $\delta_k$ accumulated during the inner `for` loop of Algorithm
`alg:policy_evaluation` (`chapter2.tex:215–220`):
$\delta \gets \max(\delta, |v_{\mathrm{old}}(s) - v_{\mathrm{new}}(s)|)$. -/
def policyEvalInPlacePrefixDelta (P : S → A → PMF S) (r : S → A → ℝ) (γ : ℝ) (π : S → PMF A)
    {n : ℕ} (e : Fin n ≃ S) (v : S → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
    if hk : k < n then
      let u := policyEvalInPlacePrefix P r γ π e k v
      let u' := policyEvalInPlacePrefix P r γ π e (k + 1) v
      max (policyEvalInPlacePrefixDelta P r γ π e v k) (|u (e ⟨k, hk⟩) - u' (e ⟨k, hk⟩)|)
    else
      policyEvalInPlacePrefixDelta P r γ π e v k

/-- Sweep residual $\delta$ computed after visiting all states `S` in Algorithm
`alg:policy_evaluation` (`chapter2.tex:215–221`). -/
def policyEvalInPlaceSweepDelta (P : S → A → PMF S) (r : S → A → ℝ) (γ : ℝ) (π : S → PMF A)
    (e : Fin (Fintype.card S) ≃ S) (v : S → ℝ) : ℝ :=
  policyEvalInPlacePrefixDelta P r γ π e v (Fintype.card S)

private lemma policyEvalInPlacePrefixDelta_eq (P : S → A → PMF S) (r : S → A → ℝ) (γ : ℝ)
    (π : S → PMF A) {n : ℕ} (e : Fin n ≃ S) (v : S → ℝ) (k : ℕ) (hk : k ≤ n) :
    0 ≤ policyEvalInPlacePrefixDelta P r γ π e v k ∧
      (∀ j : ℕ, ∀ hj : j < n, j < k →
        |v (e ⟨j, hj⟩) - policyEvalInPlacePrefix P r γ π e k v (e ⟨j, hj⟩)| ≤
          policyEvalInPlacePrefixDelta P r γ π e v k) ∧
      (∀ d : ℝ, (∀ j : ℕ, ∀ hj : j < n, j < k →
        |v (e ⟨j, hj⟩) - policyEvalInPlacePrefix P r γ π e k v (e ⟨j, hj⟩)| ≤ d) → 0 ≤ d →
        policyEvalInPlacePrefixDelta P r γ π e v k ≤ d) := by
  induction k with
  | zero =>
    exact ⟨le_rfl, fun j _ hj ↦ False.elim (Nat.not_lt_zero j hj), fun _ _ hd ↦ hd⟩
  | succ k ih =>
    have hkn : k < n := Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk
    obtain ⟨ih0, ih_le, ih_lub⟩ := ih (Nat.le_of_lt hkn)
    have hdelta : policyEvalInPlacePrefixDelta P r γ π e v (k + 1) =
        max (policyEvalInPlacePrefixDelta P r γ π e v k)
          (|policyEvalInPlacePrefix P r γ π e k v (e ⟨k, hkn⟩) -
            policyEvalInPlacePrefix P r γ π e (k + 1) v (e ⟨k, hkn⟩)|) := by
      simp [policyEvalInPlacePrefixDelta, hkn]
    have hpre : policyEvalInPlacePrefix P r γ π e k v (e ⟨k, hkn⟩) = v (e ⟨k, hkn⟩) :=
      policyEvalInPlacePrefix_unvisited_eq P r γ π e v (Nat.le_of_lt hkn) k le_rfl hkn
    refine ⟨hdelta ▸ le_max_of_le_left ih0, ?_, ?_⟩
    · intro j hj hjk1
      rw [hdelta]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hjk1 with hjk | rfl
      · have heq := policyEvalInPlacePrefix_visited_eq P r γ π e v (Nat.le_succ k) hk j hjk hj
        rw [heq]
        exact le_max_of_le_left (ih_le j hj hjk)
      · rw [hpre]
        exact le_max_right _ _
    · intro d hd hd0
      rw [hdelta]
      refine max_le (ih_lub d (fun j hj hjk ↦ ?_) hd0) ?_
      · have heq := policyEvalInPlacePrefix_visited_eq P r γ π e v (Nat.le_succ k) hk j hjk hj
        rw [← heq]
        exact hd j hj (Nat.lt_succ_of_lt hjk)
      · rw [hpre]
        exact hd k hkn (Nat.lt_succ_self k)

/-- The loop maximum $\delta$ tracked in Algorithm `alg:policy_evaluation` (`chapter2.tex:215–220`)
equals the supremum norm $\|T_{\mathrm{GS}}^\pi v - v\|_\infty$ of the sweep change. -/
theorem policyEvalInPlaceSweepDelta_eq_norm (P : S → A → PMF S) (r : S → A → ℝ) (γ : ℝ)
    (π : S → PMF A) (e : Fin (Fintype.card S) ≃ S) (v : S → ℝ) :
    policyEvalInPlaceSweepDelta P r γ π e v =
      ‖policyEvalInPlaceSweep P r γ π e v - v‖ := by
  obtain ⟨h0, hle, hlub⟩ := policyEvalInPlacePrefixDelta_eq P r γ π e v (Fintype.card S) le_rfl
  apply le_antisymm
  · refine hlub ‖policyEvalInPlaceSweep P r γ π e v - v‖ (fun j hj _ ↦ ?_) (norm_nonneg _)
    rw [abs_sub_comm, ← policyEvalInPlaceSweep_def]
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (policyEvalInPlaceSweep P r γ π e v - v) _
  · refine (pi_norm_le_iff_of_nonneg h0).mpr fun s ↦ ?_
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_sub_comm, policyEvalInPlaceSweep_def]
    have hpt := hle (e.symm s).1 (e.symm s).2 (e.symm s).2
    simpa only [Fin.eta, e.apply_symm_apply] using hpt

/-- Stopping-criterion error bound for Gauss–Seidel in-place policy evaluation
(`alg:policy_evaluation`, `chapter2.tex:221–223`): when $\delta = \|v_{k+1} - v_k\|_\infty <
\varepsilon$, the post-sweep estimate $v_{k+1}$ is within $\frac{\gamma}{1 - \gamma}\,\varepsilon$
of the true state-value function $v_\pi$. -/
theorem norm_policyEvalInPlaceIter_sub_stateValueFn_le_of_delta_lt (P : S → A → PMF S)
    (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A)
    (e : Fin (Fintype.card S) ≃ S) (v₀ : S → ℝ) (k : ℕ) {ε : ℝ}
    (hδ : policyEvalInPlaceSweepDelta P r γ π e (policyEvalInPlaceIter P r γ π e v₀ k) < ε) :
    ‖policyEvalInPlaceIter P r γ π e v₀ (k + 1) - stateValueFn P r hγ₀ hγ₁ π‖ ≤
      γ / (1 - γ) * ε := by
  rw [policyEvalInPlaceSweepDelta_eq_norm] at hδ
  set T := policyEvalInPlaceSweep P r γ π e
  set v := policyEvalInPlaceIter P r γ π e v₀ k
  set vStar := stateValueFn P r hγ₀ hγ₁ π
  have hsucc : policyEvalInPlaceIter P r γ π e v₀ (k + 1) = T v :=
    Function.iterate_succ_apply' T k v₀
  have hfp : T vStar = vStar := policyEvalInPlaceSweep_stateValueFn P r hγ₀ hγ₁ π e
  have h1 : ‖T v - vStar‖ ≤ γ * ‖v - vStar‖ := by
    calc
      ‖T v - vStar‖ = ‖T v - T vStar‖ := by rw [hfp]
      _ ≤ γ * ‖v - vStar‖ := norm_policyEvalInPlaceSweep_sub_le P r hγ₀ hγ₁.le π e v vStar
  have h2 : ‖v - vStar‖ ≤ ‖T v - v‖ + ‖T v - vStar‖ := by
    rw [norm_sub_rev (T v) v]
    exact norm_sub_le_norm_sub_add_norm_sub v (T v) vStar
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hmain : ‖T v - vStar‖ ≤ γ / (1 - γ) * ‖T v - v‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ h1γ]
    nlinarith
  rw [hsucc]
  exact hmain.trans (mul_le_mul_of_nonneg_left hδ.le (div_nonneg hγ₀ h1γ.le))

end InPlacePolicyEvaluation

/-! ### Policy Improvement, Policy Iteration, and Value Iteration (`chapter2.tex:254–338`) -/

section PolicyAndValueIteration

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]

/-- Greedy deterministic policy improvement operator producing the stochastic policy
$\pi'(a \mid s) = \mathbf{1}_{a = a_*(s)}$ where $a_*(s) \in \arg\max_a
\left(r(s, a) + \gamma \sum_{s'} p(s' \mid s, a)\,v(s')\right)$. -/
def improvedPolicy (P : S → A → PMF S) (r : S → A → ℝ) (γ : ℝ) (v : S → ℝ) : S → PMF A :=
  deterministicToStochastic (ProbabilityTheory.greedyPolicy P r γ v)

lemma improvedPolicy_def (P : S → A → PMF S) (r : S → A → ℝ) (γ : ℝ) (v : S → ℝ) :
    improvedPolicy P r γ v =
      deterministicToStochastic (ProbabilityTheory.greedyPolicy P r γ v) := (rfl)

/-- Explicit 0/1 action probability assignment of greedy policy improvement
(`alg:policy_improvement`, lines 10–15): $\pi'(a \mid s) = 1$ if $a = a_*(s)$ and $0$
otherwise. -/
theorem policyProb_improvedPolicy [DecidableEq A] (P : S → A → PMF S) (r : S → A → ℝ) (γ : ℝ)
    (v : S → ℝ) (s : S) (a : A) :
    policyProb (improvedPolicy P r γ v) s a =
      if a = ProbabilityTheory.greedyPolicy P r γ v s then 1 else 0 :=
  policyProb_deterministicToStochastic (ProbabilityTheory.greedyPolicy P r γ v) s a

/-- Evaluating the randomized Bellman operator along `improvedPolicy P r γ v` at $v$ attains the
optimal Bellman backup $T^* v$. -/
@[simp, grind =]
theorem randPolicyBellmanOp_improvedPolicy_eq_optBellmanOp (P : S → A → PMF S) (r : S → A → ℝ)
    (γ : ℝ) (v : S → ℝ) :
    ProbabilityTheory.randPolicyBellmanOp P r γ (improvedPolicy P r γ v) v =
      ProbabilityTheory.optBellmanOp P r γ v := by
  rw [improvedPolicy_def, deterministicToStochastic_def, ProbabilityTheory.randPolicyBellmanOp_pure]
  exact ProbabilityTheory.isGreedyPolicy_iff.mp
    (ProbabilityTheory.isGreedyPolicy_greedyPolicy P r γ v)

/-- Policy improvement guarantee: for any stochastic stationary policy $\pi$, the greedy improved
policy $\pi' = \mathrm{improvedPolicy}(v_\pi)$ dominates $\pi$ in the policy ordering `PolicyLe`
($v_\pi(s) \le v_{\pi'}(s)$ for all $s \in \mathcal{S}$). -/
theorem policyLe_improvedPolicy (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (π : S → PMF A) :
    PolicyLe P r hγ₀ hγ₁ π (improvedPolicy P r γ (stateValueFn P r hγ₀ hγ₁ π)) := by
  rw [policyLe_iff]
  intro s
  rw [stateValueFn_def, stateValueFn_def]
  refine ProbabilityTheory.le_randPolicyValue_of_le_randPolicyBellmanOp P r hγ₀ hγ₁ _ ?_ s
  rw [← stateValueFn_def, randPolicyBellmanOp_improvedPolicy_eq_optBellmanOp]
  have hle := ProbabilityTheory.randPolicyBellmanOp_le_optBellmanOp P r γ π
    (stateValueFn P r hγ₀ hγ₁ π)
  rw [stateValueFn_def, ProbabilityTheory.randPolicyBellmanOp_randPolicyValue] at hle
  rw [stateValueFn_def]
  exact hle

/-- Policy iteration sequence $\pi_{k+1} = \mathrm{improvedPolicy}(v_{\pi_k})$ alternating exact
policy evaluation and greedy policy improvement from an initial policy $\pi_0$. -/
def policyIter (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π₀ : S → PMF A) (k : ℕ) : S → PMF A :=
  (fun π ↦ improvedPolicy P r γ (stateValueFn P r hγ₀ hγ₁ π))^[k] π₀

/-- Every step of policy iteration monotonically improves the policy under `PolicyLe`. -/
theorem policyLe_policyIter_succ (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (π₀ : S → PMF A) (k : ℕ) :
    PolicyLe P r hγ₀ hγ₁ (policyIter P r hγ₀ hγ₁ π₀ k) (policyIter P r hγ₀ hγ₁ π₀ (k + 1)) := by
  rw [policyIter, policyIter, Function.iterate_succ_apply']
  exact policyLe_improvedPolicy P r hγ₀ hγ₁ _

/-- Value iteration sequence $v_k = (T^*)^k v_0$ combining policy evaluation and greedy policy
improvement into a single optimal Bellman backup step. -/
def valueIter (P : S → A → PMF S) (r : S → A → ℝ) (γ : ℝ) (v₀ : S → ℝ) (k : ℕ) : S → ℝ :=
  (ProbabilityTheory.optBellmanOp P r γ)^[k] v₀

lemma valueIter_def (P : S → A → PMF S) (r : S → A → ℝ) (γ : ℝ) (v₀ : S → ℝ) (k : ℕ) :
    valueIter P r γ v₀ k = (ProbabilityTheory.optBellmanOp P r γ)^[k] v₀ := (rfl)

@[simp, grind =]
lemma valueIter_zero (P : S → A → PMF S) (r : S → A → ℝ) (γ : ℝ) (v₀ : S → ℝ) :
    valueIter P r γ v₀ 0 = v₀ := (rfl)

/-- One-step recurrence of value iteration:
$v_{k+1}(s) = \max_{a \in \mathcal{A}}\left(r(s, a) + \gamma \sum_{s' \in \mathcal{S}}
p(s' \mid s, a)\,v_k(s')\right)$. -/
theorem valueIter_succ (P : S → A → PMF S) (r : S → A → ℝ) (γ : ℝ) (v₀ : S → ℝ) (k : ℕ) (s : S) :
    valueIter P r γ v₀ (k + 1) s =
      Finset.univ.sup' Finset.univ_nonempty
        (fun a ↦ r s a + γ * ∑ s' : S, (P s a s').toReal * valueIter P r γ v₀ k s') := by
  rw [valueIter_def, Function.iterate_succ_apply', ProbabilityTheory.optBellmanOp_apply]
  simp_rw [ProbabilityTheory.bellmanActionVal_def, ← valueIter_def]

/-- Geometric error bound for value iteration:
$\|v_k - v_*\|_\infty \le \frac{\gamma^k}{1 - \gamma} \|v_1 - v_0\|_\infty$. -/
theorem norm_valueIter_sub_optimalStateValueFn_le (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (v₀ : S → ℝ) (k : ℕ) :
    ‖valueIter P r γ v₀ k - optimalStateValueFn P r hγ₀ hγ₁‖ ≤
      γ ^ k / (1 - γ) * ‖valueIter P r γ v₀ 1 - v₀‖ := by
  rw [valueIter_def, valueIter_def, Function.iterate_one, optimalStateValueFn_def]
  exact ProbabilityTheory.norm_iterate_optBellmanOp_sub_optValue_le P r hγ₀ hγ₁ v₀ k

/-- Value iteration $v_k$ converges to the optimal state-value function $v_*$ as $k \to \infty$
from any initialization $v_0$. -/
theorem tendsto_valueIter (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (v₀ : S → ℝ) :
    Filter.Tendsto (valueIter P r γ v₀) Filter.atTop
      (𝓝 (optimalStateValueFn P r hγ₀ hγ₁)) := by
  have hfn : valueIter P r γ v₀ = fun k ↦ (ProbabilityTheory.optBellmanOp P r γ)^[k] v₀ :=
    funext (valueIter_def P r γ v₀)
  rw [hfn, optimalStateValueFn_def, ProbabilityTheory.optValue_def]
  exact (ProbabilityTheory.contractingWith_optBellmanOp P r hγ₀ hγ₁).tendsto_iterate_fixedPoint v₀

end PolicyAndValueIteration

end Papers.arxiv_2410_03706

end
end
