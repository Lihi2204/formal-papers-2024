module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stef Baas, Aleida Braaksma, Richard J.
   Boucherie, "Constrained Markov decision processes for response-adaptive procedures in
   clinical trials with binary outcomes", arXiv:2401.15694 (v1),
   https://arxiv.org/abs/2401.15694. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_15694.LinearProgram
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Minimax Lagrangian Duality and Backward Recursion

This module formalizes Theorem 8 and the exact backward recursion over
$\{1 - p, 1/2, p\}$ from Section 3.3 of `arXiv:2401.15694v1`: the minimax Lagrangian dual
`cmdpLagrangian`, strong duality, KKT sufficiency (repaired with primal feasibility), finite-horizon
Bellman recursion on $\{1 - p, 1/2, p\}$, attainment by `bellmanLagrangianPolicy`, and errata
counterexamples for the literal $V_c / n$ normalization and omitted KKT feasibility condition.
For convexity, subdifferential membership, cutting-plane Algorithm 1 finite termination, uniqueness,
and the joint non-vacuity witness, see `Papers.arxiv_2401_15694.CuttingPlane`. All results are
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2401_15694.lagrangianStepReward`,
  `Papers.arxiv_2401_15694.cmdpLagrangian`,
  `Papers.arxiv_2401_15694.cmdpLagrangianLiteral`: Per-epoch Lagrangian step reward with
  repaired $V_c / (n + 1)$ normalization, dual objective $L(\boldsymbol{\lambda})$, and the
  literal $V_c / n$ formula from the source display.
* `Papers.arxiv_2401_15694.cmdpDualMin_eq_cmdpOptimalValue`,
  `Papers.arxiv_2401_15694.sInf_cmdpLagrangian_eq_cmdpOptimalValue`,
  `Papers.arxiv_2401_15694.isOptimalCMDP_of_kkt`: Theorem 8 minimax strong duality and KKT
  sufficiency (with primal feasibility).
* `Papers.arxiv_2401_15694.bellmanValue`, `Papers.arxiv_2401_15694.bellmanQVal`,
  `Papers.arxiv_2401_15694.bellmanPolicy`,
  `Papers.arxiv_2401_15694.bellmanValue_eq_sSup_expectedTotalReward`,
  `Papers.arxiv_2401_15694.bellmanLagrangianPolicy`: Finite-horizon backward recursion over
  $\{1 - p, 1/2, p\}$ and attainment of `cmdpLagrangian`.
* `Papers.arxiv_2401_15694.cmdpLagrangianLiteral_ne_optimalValue_counterexample`,
  `Papers.arxiv_2401_15694.kkt_without_feasibility_not_optimal_counterexample`: Errata
  counterexamples for Section 3.3.

## Source correspondence

* Section 3.3 (`CMDP_for_RA_binary_arxiv.tex`, lines 554–564, 566–589, 604–605): all
  declarations in this module.

## Formalization Notes

* Section 3.3 (`CMDP_for_RA_binary_arxiv.tex`, lines 561, 563): `cmdpLagrangianLiteral` divides
  $V_c$ by $n$ rather than $n + 1$ over $t \in \{0, \dots, n\}$, failing duality even at
  $n = 1, p = 1$ (`cmdpLagrangianLiteral_ne_optimalValue_counterexample`).
* Section 3.3 (lines 563–564): Theorem 8 omits primal feasibility of $\hat{\pi}$ when claiming
  KKT sufficiency (`kkt_without_feasibility_not_optimal_counterexample`).
-/

public section

namespace Papers.arxiv_2401_15694

/-! ### 1. Minimax Lagrangian Dual and Theorem 8 -/

/-- Per-epoch Lagrangian step reward at multiplier vector `lam : C → ℝ`, normalizing each
constraint bound $V_c$ by $n + 1$ across the $n + 1$ decision epochs $t \in \{0, \dots, n\}$. -/
noncomputable def lagrangianStepReward {C : Type*} (Cset : Finset C) (n : ℕ)
    (q : ArmCounts → ℝ) (r : ArmCounts → ℝ → ℝ) (qc : C → ArmCounts → ℝ)
    (rc : C → ArmCounts → ℝ → ℝ) (Vc lam : C → ℝ) (x : ArmCounts) (δ : ℝ) : ℝ :=
  r x δ + ∑ c ∈ Cset, lam c * (Vc c / (n + 1 : ℝ) - transformedReward q (qc c) (rc c) x δ)

theorem lagrangianStepReward_def {C : Type*} (Cset : Finset C) (n : ℕ)
    (q : ArmCounts → ℝ) (r : ArmCounts → ℝ → ℝ) (qc : C → ArmCounts → ℝ)
    (rc : C → ArmCounts → ℝ → ℝ) (Vc lam : C → ℝ) :
    lagrangianStepReward Cset n q r qc rc Vc lam = fun x δ ↦
      r x δ + ∑ c ∈ Cset, lam c * (Vc c / (n + 1 : ℝ) - transformedReward q (qc c) (rc c) x δ) :=
  by rfl

@[simp]
theorem lagrangianStepReward_apply {C : Type*} (Cset : Finset C) (n : ℕ)
    (q : ArmCounts → ℝ) (r : ArmCounts → ℝ → ℝ) (qc : C → ArmCounts → ℝ)
    (rc : C → ArmCounts → ℝ → ℝ) (Vc lam : C → ℝ) (x : ArmCounts) (δ : ℝ) :
    lagrangianStepReward Cset n q r qc rc Vc lam x δ =
      r x δ + ∑ c ∈ Cset, lam c * (Vc c / (n + 1 : ℝ) - transformedReward q (qc c) (rc c) x δ) :=
  by rfl

/-- Literal Lagrangian step reward from the source display, dividing $V_c$ by $n$ rather than
$n + 1$. -/
noncomputable def lagrangianStepRewardLiteral {C : Type*} (Cset : Finset C) (n : ℕ)
    (q : ArmCounts → ℝ) (r : ArmCounts → ℝ → ℝ) (qc : C → ArmCounts → ℝ)
    (rc : C → ArmCounts → ℝ → ℝ) (Vc lam : C → ℝ) (x : ArmCounts) (δ : ℝ) : ℝ :=
  r x δ + ∑ c ∈ Cset, lam c * (Vc c / (n : ℝ) - transformedReward q (qc c) (rc c) x δ)

theorem lagrangianStepRewardLiteral_def {C : Type*} (Cset : Finset C) (n : ℕ)
    (q : ArmCounts → ℝ) (r : ArmCounts → ℝ → ℝ) (qc : C → ArmCounts → ℝ)
    (rc : C → ArmCounts → ℝ → ℝ) (Vc lam : C → ℝ) :
    lagrangianStepRewardLiteral Cset n q r qc rc Vc lam = fun x δ ↦
      r x δ + ∑ c ∈ Cset, lam c * (Vc c / (n : ℝ) - transformedReward q (qc c) (rc c) x δ) := by
  rfl

@[simp]
theorem lagrangianStepRewardLiteral_apply {C : Type*} (Cset : Finset C) (n : ℕ)
    (q : ArmCounts → ℝ) (r : ArmCounts → ℝ → ℝ) (qc : C → ArmCounts → ℝ)
    (rc : C → ArmCounts → ℝ → ℝ) (Vc lam : C → ℝ) (x : ArmCounts) (δ : ℝ) :
    lagrangianStepRewardLiteral Cset n q r qc rc Vc lam x δ =
      r x δ + ∑ c ∈ Cset, lam c * (Vc c / (n : ℝ) - transformedReward q (qc c) (rc c) x δ) := by
  rfl

/-- Lagrangian dual function $L(\boldsymbol{\lambda}) = \sup_{\pi \text{ admissible}}
\mathbb{E}^\pi[\sum_{t=0}^n r(\boldsymbol{X}_t, \delta_t) + \sum_{c \in \mathcal{C}}
\lambda_c (V_c / (n + 1) - \tilde{r}_c(\boldsymbol{X}_t, \delta_t))]$. -/
noncomputable def cmdpLagrangian {C : Type*} (Cset : Finset C) (n : ℕ) (p : ℝ)
    (q : ArmCounts → ℝ) (r : ArmCounts → ℝ → ℝ) (qc : C → ArmCounts → ℝ)
    (rc : C → ArmCounts → ℝ → ℝ) (Vc lam : C → ℝ) : ℝ :=
  sSup (expectedTotalReward n q (lagrangianStepReward Cset n q r qc rc Vc lam) ''
    {π : MarkovPolicy | IsAdmissiblePolicy p π})

theorem cmdpLagrangian_def {C : Type*} (Cset : Finset C) (n : ℕ) (p : ℝ)
    (q : ArmCounts → ℝ) (r : ArmCounts → ℝ → ℝ) (qc : C → ArmCounts → ℝ)
    (rc : C → ArmCounts → ℝ → ℝ) (Vc lam : C → ℝ) :
    cmdpLagrangian Cset n p q r qc rc Vc lam =
      sSup (expectedTotalReward n q (lagrangianStepReward Cset n q r qc rc Vc lam) ''
        {π : MarkovPolicy | IsAdmissiblePolicy p π}) := by rfl

/-- Literal Lagrangian dual function $L_{\mathrm{lit}}(\boldsymbol{\lambda})$ dividing $V_c$ by
$n$ as printed in the source display. -/
noncomputable def cmdpLagrangianLiteral {C : Type*} (Cset : Finset C) (n : ℕ) (p : ℝ)
    (q : ArmCounts → ℝ) (r : ArmCounts → ℝ → ℝ) (qc : C → ArmCounts → ℝ)
    (rc : C → ArmCounts → ℝ → ℝ) (Vc lam : C → ℝ) : ℝ :=
  sSup (expectedTotalReward n q (lagrangianStepRewardLiteral Cset n q r qc rc Vc lam) ''
    {π : MarkovPolicy | IsAdmissiblePolicy p π})

theorem cmdpLagrangianLiteral_def {C : Type*} (Cset : Finset C) (n : ℕ) (p : ℝ)
    (q : ArmCounts → ℝ) (r : ArmCounts → ℝ → ℝ) (qc : C → ArmCounts → ℝ)
    (rc : C → ArmCounts → ℝ → ℝ) (Vc lam : C → ℝ) :
    cmdpLagrangianLiteral Cset n p q r qc rc Vc lam =
      sSup (expectedTotalReward n q (lagrangianStepRewardLiteral Cset n q r qc rc Vc lam) ''
        {π : MarkovPolicy | IsAdmissiblePolicy p π}) := by rfl

/-- At every epoch $t \le n$, the induced state occupancy weights $g_t^\pi(\boldsymbol{x})
q(\boldsymbol{x})$ sum to $1$ over $\mathcal{X}_t$. -/
theorem sum_stateSpaceAt_pathWeight_mul_q {n t : ℕ} (ht : t ≤ n) {q : ArmCounts → ℝ}
    (hq : IsMarginalLikelihood n q) (π : MarkovPolicy) :
    ∑ x ∈ stateSpaceAt t, pathWeight π t x * q x = 1 := by
  induction t with
  | zero =>
    rw [stateSpaceAt_zero, Finset.sum_singleton, pathWeight_zero]
    simp [(isMarginalLikelihood_def n q |>.mp hq).1]
  | succ t ih =>
    have htlt : t < n := by omega
    have hcongr : ∀ xNext ∈ stateSpaceAt (t + 1),
        pathWeight π (t + 1) xNext * q xNext =
          ∑ x ∈ stateSpaceAt t,
            (pathWeight π t x * q x) * marginalPredictiveTransition q xNext x (π x) :=
      fun xNext _ ↦ (sum_pathWeight_mul_marginalPredictiveTransition hq htlt π xNext).symm
    rw [Finset.sum_congr rfl hcongr, Finset.sum_comm]
    have hinner : ∀ x ∈ stateSpaceAt t,
        ∑ xNext ∈ stateSpaceAt (t + 1),
          (pathWeight π t x * q x) * marginalPredictiveTransition q xNext x (π x) =
        pathWeight π t x * q x := fun x hx ↦ by
      rw [← Finset.mul_sum, sum_marginalPredictiveTransition_eq_one hq htlt hx, mul_one]
    rw [Finset.sum_congr rfl hinner]
    exact ih (by omega)

/-- Expected total reward of a constant step reward $K$ over $n + 1$ epochs equals $(n + 1) K$. -/
theorem expectedTotalReward_const (n : ℕ) {q : ArmCounts → ℝ} (hq : IsMarginalLikelihood n q)
    (K : ℝ) (π : MarkovPolicy) :
    expectedTotalReward n q (fun _ _ ↦ K) π = (n + 1 : ℝ) * K := by
  rw [expectedTotalReward_def]
  have hterm : ∀ t ∈ Finset.range (n + 1),
      ∑ x ∈ stateSpaceAt t, pathWeight π t x * q x * K = K := fun t ht ↦ by
    have ht' : t ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    rw [← Finset.sum_mul, sum_stateSpaceAt_pathWeight_mul_q ht' hq π, one_mul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast; ring

/-- Expansion of `expectedTotalReward` for `lagrangianStepReward` into the primal objective plus
constraint penalties. -/
theorem expectedTotalReward_lagrangianStepReward {C : Type*} (Cset : Finset C) (n : ℕ)
    {q : ArmCounts → ℝ} (hq : IsMarginalLikelihood n q) (r : ArmCounts → ℝ → ℝ)
    (qc : C → ArmCounts → ℝ) (rc : C → ArmCounts → ℝ → ℝ) (Vc lam : C → ℝ)
    (π : MarkovPolicy) :
    expectedTotalReward n q (lagrangianStepReward Cset n q r qc rc Vc lam) π =
      expectedTotalReward n q r π +
        ∑ c ∈ Cset, lam c *
          (Vc c - expectedTotalReward n q (transformedReward q (qc c) (rc c)) π) := by
  rw [lagrangianStepReward_def, expectedTotalReward_add_reward]
  congr 1
  rw [expectedTotalReward_def]
  simp_rw [Finset.mul_sum]
  have hinner : ∀ t : ℕ,
      (∑ x ∈ stateSpaceAt t, ∑ c ∈ Cset,
        pathWeight π t x * q x *
          (lam c * (Vc c / (n + 1 : ℝ) - transformedReward q (qc c) (rc c) x (π x)))) =
      ∑ c ∈ Cset, ∑ x ∈ stateSpaceAt t,
        pathWeight π t x * q x *
          (lam c * (Vc c / (n + 1 : ℝ) - transformedReward q (qc c) (rc c) x (π x))) :=
    fun _ ↦ Finset.sum_comm
  simp_rw [hinner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hfact : ∑ t ∈ Finset.range (n + 1), ∑ x ∈ stateSpaceAt t,
      pathWeight π t x * q x *
        (lam c * (Vc c / (n + 1 : ℝ) - transformedReward q (qc c) (rc c) x (π x))) =
      lam c * (expectedTotalReward n q (fun _ _ ↦ Vc c / (n + 1 : ℝ)) π -
        expectedTotalReward n q (transformedReward q (qc c) (rc c)) π) := by
    rw [expectedTotalReward_def, expectedTotalReward_def, mul_sub, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hfact, expectedTotalReward_const n hq (Vc c / (n + 1 : ℝ)) π,
    mul_div_cancel₀ _ (Nat.cast_add_one_ne_zero n)]

/-- `lagrangianStepReward` preserves action-affinity whenever `r` and all `rc c` (`c ∈ Cset`) are
action-affine. -/
theorem isActionAffine_lagrangianStepReward {C : Type*} (Cset : Finset C) (n : ℕ)
    (q : ArmCounts → ℝ) {r : ArmCounts → ℝ → ℝ} (hr : IsActionAffine n r)
    (qc : C → ArmCounts → ℝ) {rc : C → ArmCounts → ℝ → ℝ}
    (hrc : ∀ c ∈ Cset, IsActionAffine n (rc c)) (Vc lam : C → ℝ) :
    IsActionAffine n (lagrangianStepReward Cset n q r qc rc Vc lam) := by
  classical
  rw [isActionAffine_def] at hr ⊢
  refine ⟨fun x ↦ ?_, fun x hx δ₁ δ₂ ↦ ?_⟩
  · rcases hr.1 x with ⟨a₀, b₀, h₀⟩
    have htr : ∀ c : C, ∃ a b : ℝ, ∀ δ : ℝ,
        c ∈ Cset → transformedReward q (qc c) (rc c) x δ = a * δ + b := fun c ↦ by
      by_cases hc : c ∈ Cset
      · rcases (isActionAffine_def n _ |>.mp
          ((hrc c hc).transformedReward q (qc c))).1 x with ⟨a, b, hab⟩
        exact ⟨a, b, fun δ _ ↦ hab δ⟩
      · exact ⟨0, 0, fun _ h ↦ absurd h hc⟩
    choose ac bc hcb using htr
    refine ⟨a₀ - ∑ c ∈ Cset, lam c * ac c,
      b₀ + ∑ c ∈ Cset, lam c * (Vc c / (n + 1 : ℝ) - bc c), fun δ ↦ ?_⟩
    simp only [lagrangianStepReward_apply, h₀ δ]
    have hsum : ∑ c ∈ Cset,
        lam c * (Vc c / (n + 1 : ℝ) - transformedReward q (qc c) (rc c) x δ) =
        (∑ c ∈ Cset, lam c * (Vc c / (n + 1 : ℝ) - bc c)) -
          (∑ c ∈ Cset, lam c * ac c) * δ := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      rw [hcb c δ hc]; ring
    rw [hsum]; ring
  · simp only [lagrangianStepReward_apply, hr.2 x hx δ₁ δ₂]
    congr 1
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    have haff := (isActionAffine_def n _ |>.mp ((hrc c hc).transformedReward q (qc c))).2 x hx δ₁ δ₂
    rw [haff]

/-- For any $p \le 1$, valid marginal likelihood $q$, and action-affine step reward $r'$, the
expected total reward over $p$-admissible Markov policies is bounded above. -/
theorem expectedTotalReward_bddAbove_of_isActionAffine (n : ℕ) {p : ℝ} (hp1 : p ≤ 1)
    {q : ArmCounts → ℝ} (hq : IsMarginalLikelihood n q) {r' : ArmCounts → ℝ → ℝ}
    (hr' : IsActionAffine n r') :
    BddAbove (expectedTotalReward n q r' '' {π : MarkovPolicy | IsAdmissiblePolicy p π}) := by
  refine ⟨∑ t ∈ Finset.range (n + 1), ∑ x ∈ stateSpaceAt t, (|r' x 1| + |r' x 0|), ?_⟩
  rintro _ ⟨π, hπ, rfl⟩
  rw [Set.mem_ofPred_eq] at hπ
  rw [expectedTotalReward_def]
  refine Finset.sum_le_sum fun t ht ↦ Finset.sum_le_sum fun x hx ↦ ?_
  have ht' : t ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  have hxs : x ∈ stateSpace n := by
    rw [mem_stateSpace]
    rcases mem_stateSpaceAt.mp hx with ⟨h1, h2, h3⟩
    exact ⟨h1, h2, by omega⟩
  have hw0 : 0 ≤ pathWeight π t x * q x :=
    mul_nonneg (pathWeight_nonneg hp1 hπ t x) ((isMarginalLikelihood_def n q |>.mp hq).2.1 x hxs)
  have hw1 : pathWeight π t x * q x ≤ 1 := by
    rw [← sum_stateSpaceAt_pathWeight_mul_q ht' hq π]
    refine Finset.single_le_sum (f := fun y ↦ pathWeight π t y * q y) (fun y hy ↦ ?_) hx
    have hys : y ∈ stateSpace n := by
      rw [mem_stateSpace]
      rcases mem_stateSpaceAt.mp hy with ⟨h1, h2, h3⟩
      exact ⟨h1, h2, by omega⟩
    exact mul_nonneg (pathWeight_nonneg hp1 hπ t y)
      ((isMarginalLikelihood_def n q |>.mp hq).2.1 y hys)
  have h01 : 0 ≤ π x ∧ π x ≤ 1 := ⟨hπ.nonneg hp1 x, hπ.le_one hp1 x⟩
  have hrew : r' x (π x) ≤ |r' x 1| + |r' x 0| := by
    have hcc := hr'.convex_combo x (π x) 1 0
    rw [mul_one, mul_zero, add_zero] at hcc
    rw [hcc]
    calc π x * r' x 1 + (1 - π x) * r' x 0
        ≤ π x * |r' x 1| + (1 - π x) * |r' x 0| :=
          add_le_add (mul_le_mul_of_nonneg_left (le_abs_self _) h01.1)
            (mul_le_mul_of_nonneg_left (le_abs_self _) (sub_nonneg.mpr h01.2))
      _ ≤ 1 * |r' x 1| + 1 * |r' x 0| :=
          add_le_add (mul_le_mul_of_nonneg_right h01.2 (abs_nonneg _))
            (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
      _ = |r' x 1| + |r' x 0| := by ring
  calc pathWeight π t x * q x * r' x (π x)
      ≤ pathWeight π t x * q x * (|r' x 1| + |r' x 0|) :=
        mul_le_mul_of_nonneg_left hrew hw0
    _ ≤ 1 * (|r' x 1| + |r' x 0|) :=
        mul_le_mul_of_nonneg_right hw1 (add_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = |r' x 1| + |r' x 0| := one_mul _

/-- Weak duality for the CMDP Lagrangian: whenever the CMDP is feasible, for every nonnegative
multiplier vector $\boldsymbol{\lambda} \ge \boldsymbol{0}$, $V \le L(\boldsymbol{\lambda})$. -/
theorem cmdpOptimalValue_le_cmdpLagrangian {C : Type*} (Cset : Finset C) (n : ℕ) {p : ℝ}
    (hp1 : p ≤ 1) {q : ArmCounts → ℝ} (hq : IsMarginalLikelihood n q) {r : ArmCounts → ℝ → ℝ}
    (hr : IsActionAffine n r) {qc : C → ArmCounts → ℝ}
    (habs : ∀ c ∈ Cset, ∀ x ∈ stateSpace n, q x = 0 → qc c x = 0)
    {rc : C → ArmCounts → ℝ → ℝ} (hrc : ∀ c ∈ Cset, IsActionAffine n (rc c)) (Vc : C → ℝ)
    {lam : C → ℝ} (hlam : ∀ c ∈ Cset, 0 ≤ lam c)
    (hfeas : ∃ π : MarkovPolicy, IsFeasibleCMDP Cset n p qc rc Vc π) :
    cmdpOptimalValue Cset n p q r qc rc Vc ≤ cmdpLagrangian Cset n p q r qc rc Vc lam := by
  rcases hfeas with ⟨π₀, hπ₀⟩
  rw [cmdpOptimalValue_def]
  refine csSup_le ⟨expectedTotalReward n q r π₀, ⟨π₀, hπ₀, rfl⟩⟩ ?_
  rintro _ ⟨π, hπ, rfl⟩
  rw [Set.mem_ofPred_eq] at hπ
  have hπ' := (isFeasibleCMDP_def ..).mp hπ
  have hpen : 0 ≤ ∑ c ∈ Cset, lam c *
      (Vc c - expectedTotalReward n q (transformedReward q (qc c) (rc c)) π) := by
    refine Finset.sum_nonneg fun c hc ↦ mul_nonneg (hlam c hc) ?_
    rw [← expectedTotalReward_eq_transformedReward (isMarginalLikelihood_def n q |>.mp hq).2.1
      (habs c hc) (rc c) π]
    linarith [hπ'.2 c hc]
  have hleL : expectedTotalReward n q r π ≤
      expectedTotalReward n q (lagrangianStepReward Cset n q r qc rc Vc lam) π := by
    rw [expectedTotalReward_lagrangianStepReward Cset n hq]
    linarith
  have hbdd := expectedTotalReward_bddAbove_of_isActionAffine n hp1 hq
    (isActionAffine_lagrangianStepReward Cset n q hr qc hrc Vc lam)
  exact hleL.trans (le_csSup hbdd ⟨π, hπ'.1, rfl⟩)

/-- Theorem 8 (minimax strong duality): under feasibility and $q(\boldsymbol{x}) = 0 \implies
q_c(\boldsymbol{x}) = 0$, there exists $\boldsymbol{\lambda}^* \ge \boldsymbol{0}$
minimizing $L(\boldsymbol{\lambda})$ over $\mathbb{R}_+^{\mathcal{C}}$ with
$L(\boldsymbol{\lambda}^*) = V$. -/
theorem cmdpDualMin_eq_cmdpOptimalValue {C : Type*} (Cset : Finset C) (n : ℕ) {p : ℝ}
    (hp12 : 1 / 2 ≤ p) (hp1 : p ≤ 1) {q : ArmCounts → ℝ} (hq : IsMarginalLikelihood n q)
    {r : ArmCounts → ℝ → ℝ} (hr : IsActionAffine n r) {qc : C → ArmCounts → ℝ}
    (habs : ∀ c ∈ Cset, ∀ x ∈ stateSpace n, q x = 0 → qc c x = 0)
    {rc : C → ArmCounts → ℝ → ℝ} (hrc : ∀ c ∈ Cset, IsActionAffine n (rc c)) {Vc : C → ℝ}
    (hfeas : ∃ π : MarkovPolicy, IsFeasibleCMDP Cset n p qc rc Vc π) :
    ∃ lamStar : C → ℝ,
      (∀ c : C, 0 ≤ lamStar c) ∧
      IsMinOn (cmdpLagrangian Cset n p q r qc rc Vc) {lam | ∀ c ∈ Cset, 0 ≤ lam c} lamStar ∧
      cmdpLagrangian Cset n p q r qc rc Vc lamStar = cmdpOptimalValue Cset n p q r qc rc Vc := by
  obtain ⟨_, lamStar, _, hlam_nn, _, hsaddle⟩ :=
    exists_nonneg_multipliers_saddle_eq_optimalValue Cset n hp12 hp1 hq hr habs hrc hfeas
  have hadm : IsAdmissiblePolicy p (fun _ ↦ 1 / 2) := by
    rw [isAdmissiblePolicy_iff]; intro _; constructor <;> linarith
  have hLe : cmdpLagrangian Cset n p q r qc rc Vc lamStar ≤
      cmdpOptimalValue Cset n p q r qc rc Vc := by
    rw [cmdpLagrangian_def]
    refine csSup_le ⟨_, ⟨fun _ ↦ 1 / 2, hadm, rfl⟩⟩ ?_
    rintro _ ⟨π, hπ, rfl⟩
    rw [Set.mem_ofPred_eq] at hπ
    rw [expectedTotalReward_lagrangianStepReward Cset n hq]
    exact hsaddle π hπ
  have hGe : cmdpOptimalValue Cset n p q r qc rc Vc ≤
      cmdpLagrangian Cset n p q r qc rc Vc lamStar :=
    cmdpOptimalValue_le_cmdpLagrangian Cset n hp1 hq hr habs hrc Vc
      (fun c _ ↦ hlam_nn c) hfeas
  have hEq : cmdpLagrangian Cset n p q r qc rc Vc lamStar =
      cmdpOptimalValue Cset n p q r qc rc Vc := le_antisymm hLe hGe
  refine ⟨lamStar, hlam_nn, fun lam hlam ↦ ?_, hEq⟩
  rw [Set.mem_ofPred_eq] at hlam
  rw [hEq]
  exact cmdpOptimalValue_le_cmdpLagrangian Cset n hp1 hq hr habs hrc Vc hlam hfeas

/-- Infimal dual characterization of Theorem 8: $\inf_{\boldsymbol{\lambda} \ge
\boldsymbol{0}} L(\boldsymbol{\lambda}) = V$. -/
theorem sInf_cmdpLagrangian_eq_cmdpOptimalValue {C : Type*} (Cset : Finset C) (n : ℕ) {p : ℝ}
    (hp12 : 1 / 2 ≤ p) (hp1 : p ≤ 1) {q : ArmCounts → ℝ} (hq : IsMarginalLikelihood n q)
    {r : ArmCounts → ℝ → ℝ} (hr : IsActionAffine n r) {qc : C → ArmCounts → ℝ}
    (habs : ∀ c ∈ Cset, ∀ x ∈ stateSpace n, q x = 0 → qc c x = 0)
    {rc : C → ArmCounts → ℝ → ℝ} (hrc : ∀ c ∈ Cset, IsActionAffine n (rc c)) {Vc : C → ℝ}
    (hfeas : ∃ π : MarkovPolicy, IsFeasibleCMDP Cset n p qc rc Vc π) :
    sInf (cmdpLagrangian Cset n p q r qc rc Vc '' {lam | ∀ c ∈ Cset, 0 ≤ lam c}) =
      cmdpOptimalValue Cset n p q r qc rc Vc := by
  obtain ⟨lamStar, hnn, hmin, hEq⟩ :=
    cmdpDualMin_eq_cmdpOptimalValue Cset n hp12 hp1 hq hr habs hrc hfeas
  have hleast : IsLeast (cmdpLagrangian Cset n p q r qc rc Vc '' {lam | ∀ c ∈ Cset, 0 ≤ lam c})
      (cmdpLagrangian Cset n p q r qc rc Vc lamStar) := by
    refine ⟨⟨lamStar, fun c _ ↦ hnn c, rfl⟩, ?_⟩
    rintro _ ⟨lam, hlam, rfl⟩
    exact hmin hlam
  rw [hleast.csInf_eq, hEq]

/-- Theorem 8 (KKT sufficiency, repaired with primal feasibility): if $\boldsymbol{\lambda} \ge
\boldsymbol{0}$, $\hat{\pi}$ is CMDP-feasible, $\hat{\pi}$ maximizes the Lagrangian at
$\boldsymbol{\lambda}$, and complementary slackness holds, then $\hat{\pi}$ is CMDP-optimal. -/
theorem isOptimalCMDP_of_kkt {C : Type*} (Cset : Finset C) (n : ℕ) {p : ℝ} (hp1 : p ≤ 1)
    {q : ArmCounts → ℝ} (hq : IsMarginalLikelihood n q) {r : ArmCounts → ℝ → ℝ}
    (hr : IsActionAffine n r) {qc : C → ArmCounts → ℝ}
    (habs : ∀ c ∈ Cset, ∀ x ∈ stateSpace n, q x = 0 → qc c x = 0)
    {rc : C → ArmCounts → ℝ → ℝ} (hrc : ∀ c ∈ Cset, IsActionAffine n (rc c)) {Vc lam : C → ℝ}
    {πHat : MarkovPolicy} (hlam : ∀ c ∈ Cset, 0 ≤ lam c)
    (hfeas : IsFeasibleCMDP Cset n p qc rc Vc πHat)
    (hmax : expectedTotalReward n q (lagrangianStepReward Cset n q r qc rc Vc lam) πHat =
      cmdpLagrangian Cset n p q r qc rc Vc lam)
    (hkkt : ∑ c ∈ Cset, lam c *
      (Vc c - expectedTotalReward n q (transformedReward q (qc c) (rc c)) πHat) = 0) :
    IsOptimalCMDP Cset n p q r qc rc Vc πHat := by
  rw [isOptimalCMDP_def]
  refine ⟨hfeas, fun π' hπ' ↦ ?_⟩
  have hπ'_def := (isFeasibleCMDP_def ..).mp hπ'
  have hpen : 0 ≤ ∑ c ∈ Cset, lam c *
      (Vc c - expectedTotalReward n q (transformedReward q (qc c) (rc c)) π') := by
    refine Finset.sum_nonneg fun c hc ↦ mul_nonneg (hlam c hc) ?_
    rw [← expectedTotalReward_eq_transformedReward (isMarginalLikelihood_def n q |>.mp hq).2.1
      (habs c hc) (rc c) π']
    linarith [hπ'_def.2 c hc]
  have hbdd := expectedTotalReward_bddAbove_of_isActionAffine n hp1 hq
    (isActionAffine_lagrangianStepReward Cset n q hr qc hrc Vc lam)
  have hleL : expectedTotalReward n q (lagrangianStepReward Cset n q r qc rc Vc lam) π' ≤
      cmdpLagrangian Cset n p q r qc rc Vc lam :=
    le_csSup hbdd ⟨π', hπ'_def.1, rfl⟩
  have hL_π' : expectedTotalReward n q r π' ≤
      expectedTotalReward n q (lagrangianStepReward Cset n q r qc rc Vc lam) π' := by
    rw [expectedTotalReward_lagrangianStepReward Cset n hq]
    linarith
  have hL_πHat : expectedTotalReward n q (lagrangianStepReward Cset n q r qc rc Vc lam) πHat =
      expectedTotalReward n q r πHat := by
    rw [expectedTotalReward_lagrangianStepReward Cset n hq, hkkt, add_zero]
  linarith

/-- Uniform $n = 1$ marginal likelihood assigning $1$ at initial state and $1/2$ at epoch $1$,
used in $n = 1$ counterexamples. -/
noncomputable def uniformMarginal1 (x : ArmCounts) : ℝ :=
  if x = initialCounts then 1 else 1 / 2

theorem uniformMarginal1_def (x : ArmCounts) :
    uniformMarginal1 x = if x = initialCounts then 1 else 1 / 2 := by rfl

/-- `uniformMarginal1` satisfies `IsMarginalLikelihood 1`. -/
lemma isMarginalLikelihood_uniformMarginal1 :
    IsMarginalLikelihood 1 uniformMarginal1 := by
  rw [isMarginalLikelihood_def]
  refine ⟨by simp [uniformMarginal1], fun _ _ ↦ by
    dsimp only [uniformMarginal1]; split_ifs <;> norm_num, fun x hx a ↦ ?_⟩
  rw [mem_nonTerminalStateSpace] at hx
  have hx0 : x = initialCounts := by ext <;> simp <;> omega
  subst hx0
  cases a <;> simp [uniformMarginal1, ArmCounts.ext_iff] <;> norm_num

theorem expectedTotalReward_one_init (q : ArmCounts → ℝ) (hq0 : q initialCounts = 1)
    {r : ArmCounts → ℝ → ℝ} (hr1 : ∀ x ∈ stateSpaceAt 1, r x = fun _ ↦ 0) (π : MarkovPolicy) :
    expectedTotalReward 1 q r π = r initialCounts (π initialCounts) := by
  rw [expectedTotalReward_def, Finset.sum_range_succ, Finset.sum_range_one, stateSpaceAt_zero,
    Finset.sum_singleton, pathWeight_zero, hq0]
  have hzero : ∑ x ∈ stateSpaceAt 1, pathWeight π 1 x * q x * r x (π x) = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by rw [hr1 x hx]; simp
  rw [hzero]; simp

/-- Theorem 8 erratum 1 counterexample: at $n = 1, p = 1$, `cmdpLagrangianLiteral` divides $V_c$
by $n = 1$ across both epochs $t \in \{0, 1\}$, yielding dual infimum $1 \neq 1/2 = V$. -/
theorem cmdpLagrangianLiteral_ne_optimalValue_counterexample :
    let Cset : Finset Unit := {()}
    let q : ArmCounts → ℝ := uniformMarginal1
    let r : ArmCounts → ℝ → ℝ := fun x δ ↦ if x = initialCounts then δ else 0
    let qc : Unit → ArmCounts → ℝ := fun _ ↦ q
    let rc : Unit → ArmCounts → ℝ → ℝ := fun _ x δ ↦ if x = initialCounts then δ else 0
    let Vc : Unit → ℝ := fun _ ↦ 1 / 2
    IsMarginalLikelihood 1 q ∧
      IsActionAffine 1 r ∧
      (∀ c ∈ Cset, ∀ x ∈ stateSpace 1, q x = 0 → qc c x = 0) ∧
      (∀ c ∈ Cset, IsActionAffine 1 (rc c)) ∧
      (∃ π, IsFeasibleCMDP Cset 1 1 qc rc Vc π) ∧
      sInf (cmdpLagrangianLiteral Cset 1 1 q r qc rc Vc '' {lam | ∀ c ∈ Cset, 0 ≤ lam c}) = 1 ∧
      cmdpOptimalValue Cset 1 1 q r qc rc Vc = 1 / 2 ∧
      sInf (cmdpLagrangianLiteral Cset 1 1 q r qc rc Vc '' {lam | ∀ c ∈ Cset, 0 ≤ lam c}) ≠
        cmdpOptimalValue Cset 1 1 q r qc rc Vc := by
  intro Cset q r qc rc Vc
  have hq : IsMarginalLikelihood 1 q := isMarginalLikelihood_uniformMarginal1
  have hq0 : q initialCounts = 1 := (isMarginalLikelihood_def 1 q |>.mp hq).1
  have hqpos : ∀ x, 0 < q x := fun x ↦ by dsimp [q, uniformMarginal1]; split_ifs <;> norm_num
  have hx1_ne : ∀ x ∈ stateSpaceAt 1, x ≠ initialCounts := fun x hx h ↦ by
    have := (mem_stateSpaceAt.mp (h ▸ hx)).2.2; simp at this
  have hr : IsActionAffine 1 r := by
    rw [isActionAffine_def]
    refine ⟨fun x ↦ ?_, fun x hx _ _ ↦ by simp [r, hx1_ne x hx]⟩
    by_cases hx0 : x = initialCounts
    · exact ⟨1, 0, fun δ ↦ by simp [r, hx0]⟩
    · exact ⟨0, 0, fun δ ↦ by simp [r, hx0]⟩
  have hrc : ∀ c ∈ Cset, IsActionAffine 1 (rc c) := fun _ _ ↦ hr
  have hrew : ∀ π, expectedTotalReward 1 q r π = π initialCounts := fun π ↦ by
    rw [expectedTotalReward_one_init q hq0 (fun x hx ↦ by ext δ; simp [r, hx1_ne x hx])]
    simp [r]
  have hcons : ∀ π, expectedTotalReward 1 (qc ()) (rc ()) π = π initialCounts := hrew
  have hV : cmdpOptimalValue Cset 1 1 q r qc rc Vc = 1 / 2 := by
    rw [cmdpOptimalValue_def]
    have hgreatest : IsGreatest
        (expectedTotalReward 1 q r '' {π : MarkovPolicy | IsFeasibleCMDP Cset 1 1 qc rc Vc π})
        (1 / 2) := by
      refine ⟨⟨fun _ ↦ 1 / 2, (isFeasibleCMDP_def ..).mpr ⟨by
        rw [isAdmissiblePolicy_iff]; intro _; norm_num, fun c hc ↦ ?_⟩, ?_⟩, ?_⟩
      · rw [Finset.mem_singleton] at hc; subst hc; rw [hcons]
      · rw [hrew]
      · rintro _ ⟨π, hπ, rfl⟩
        rw [Set.mem_ofPred_eq, isFeasibleCMDP_def] at hπ
        rw [hrew]
        simpa [hcons, Vc] using hπ.2 () (by simp [Cset])
    exact hgreatest.csSup_eq
  have hLlit : ∀ lam : Unit → ℝ, 0 ≤ lam () →
      cmdpLagrangianLiteral Cset 1 1 q r qc rc Vc lam = max 1 (lam ()) := by
    intro lam hlam
    have htr : transformedReward q (qc ()) (rc ()) = rc () := by
      ext x δ; rw [transformedReward_of_pos _ (hqpos x)]; dsimp [qc]
      exact mul_div_cancel_right₀ _ (ne_of_gt (hqpos x))
    have hval : ∀ π : MarkovPolicy,
        expectedTotalReward 1 q (lagrangianStepRewardLiteral Cset 1 q r qc rc Vc lam) π =
          lam () + (1 - lam ()) * π initialCounts := fun π ↦ by
      rw [expectedTotalReward_def, Finset.sum_range_succ, Finset.sum_range_one, stateSpaceAt_zero,
        Finset.sum_singleton, pathWeight_zero, hq0]
      have h1 : ∑ x ∈ stateSpaceAt 1,
          pathWeight π 1 x * q x *
            lagrangianStepRewardLiteral Cset 1 q r qc rc Vc lam x (π x) =
          ∑ x ∈ stateSpaceAt 1, pathWeight π 1 x * q x * (lam () * (1 / 2)) :=
        Finset.sum_congr rfl fun x hx ↦ by
          simp [lagrangianStepRewardLiteral_apply, Cset, r, htr, rc, Vc, hx1_ne x hx]
      rw [h1, ← Finset.sum_mul,
        sum_stateSpaceAt_pathWeight_mul_q (le_refl 1) hq π]
      simp only [lagrangianStepRewardLiteral_apply, Cset, Finset.sum_singleton, r, htr, rc, Vc,
        ↓reduceIte, Nat.cast_one, div_one, one_mul]
      ring
    rw [cmdpLagrangianLiteral_def]
    by_cases hle : lam () ≤ 1
    · have hgt : IsGreatest
          (expectedTotalReward 1 q (lagrangianStepRewardLiteral Cset 1 q r qc rc Vc lam) ''
            {π : MarkovPolicy | IsAdmissiblePolicy 1 π}) 1 := by
        refine ⟨⟨fun _ ↦ 1, (isAdmissiblePolicy_iff 1 _).mpr fun _ ↦ by norm_num, ?_⟩, ?_⟩
        · rw [hval]; ring
        · rintro _ ⟨π, hπ, rfl⟩
          rw [Set.mem_ofPred_eq, isAdmissiblePolicy_iff] at hπ
          have h01 := hπ initialCounts
          rw [hval]; nlinarith
      rw [hgt.csSup_eq, max_eq_left hle]
    · have hgt : IsGreatest
          (expectedTotalReward 1 q (lagrangianStepRewardLiteral Cset 1 q r qc rc Vc lam) ''
            {π : MarkovPolicy | IsAdmissiblePolicy 1 π}) (lam ()) := by
        refine ⟨⟨fun _ ↦ 0, (isAdmissiblePolicy_iff 1 _).mpr fun _ ↦ by norm_num, ?_⟩, ?_⟩
        · rw [hval]; ring
        · rintro _ ⟨π, hπ, rfl⟩
          rw [Set.mem_ofPred_eq, isAdmissiblePolicy_iff] at hπ
          have h01 := hπ initialCounts
          rw [hval]; nlinarith
      rw [hgt.csSup_eq, max_eq_right (le_of_not_ge hle)]
  have hsInf : sInf
      (cmdpLagrangianLiteral Cset 1 1 q r qc rc Vc '' {lam | ∀ c ∈ Cset, 0 ≤ lam c}) = 1 := by
    have hleast : IsLeast
        (cmdpLagrangianLiteral Cset 1 1 q r qc rc Vc '' {lam | ∀ c ∈ Cset, 0 ≤ lam c}) 1 := by
      refine ⟨⟨fun _ ↦ 0, fun _ _ ↦ le_rfl, ?_⟩, ?_⟩
      · rw [hLlit _ le_rfl]; norm_num
      · rintro _ ⟨lam, hlam, rfl⟩
        rw [Set.mem_ofPred_eq] at hlam
        rw [hLlit lam (hlam () (by simp [Cset]))]
        exact le_max_left _ _
    exact hleast.csInf_eq
  refine ⟨hq, hr, fun _ _ x _ h0 ↦ absurd h0 (ne_of_gt (hqpos x)), hrc,
    ⟨fun _ ↦ 0, (isFeasibleCMDP_def ..).mpr ⟨(isAdmissiblePolicy_iff 1 _).mpr fun _ ↦ by norm_num,
      fun c hc ↦ ?_⟩⟩, hsInf, hV, ?_⟩
  · rw [Finset.mem_singleton] at hc; subst hc; rw [hcons]; dsimp [Vc]; norm_num
  · rw [hsInf, hV]; norm_num

/-- Theorem 8 erratum 2 counterexample: at $n = 1, p = 1$, $(\hat{\boldsymbol{\lambda}} = 0,
\hat{\pi} \equiv 1)$ minimizes $L$ with $L(0) = V = 0$ and satisfies complementary slackness
`KKTcond`, yet $\hat{\pi}$ is infeasible and therefore not CMDP-optimal. -/
theorem kkt_without_feasibility_not_optimal_counterexample :
    let Cset : Finset Unit := {()}
    let q : ArmCounts → ℝ := uniformMarginal1
    let r : ArmCounts → ℝ → ℝ := fun _ _ ↦ 0
    let qc : Unit → ArmCounts → ℝ := fun _ ↦ q
    let rc : Unit → ArmCounts → ℝ → ℝ := fun _ x δ ↦ if x = initialCounts then δ else 0
    let Vc : Unit → ℝ := fun _ ↦ 1 / 2
    let lam : Unit → ℝ := fun _ ↦ 0
    let πHat : MarkovPolicy := fun _ ↦ 1
    IsMarginalLikelihood 1 q ∧
      IsActionAffine 1 r ∧
      (∀ c ∈ Cset, ∀ x ∈ stateSpace 1, q x = 0 → qc c x = 0) ∧
      (∀ c ∈ Cset, IsActionAffine 1 (rc c)) ∧
      (∃ π, IsFeasibleCMDP Cset 1 1 qc rc Vc π) ∧
      (∀ c, 0 ≤ lam c) ∧
      IsAdmissiblePolicy 1 πHat ∧
      IsMinOn (cmdpLagrangian Cset 1 1 q r qc rc Vc) {l | ∀ c ∈ Cset, 0 ≤ l c} lam ∧
      expectedTotalReward 1 q (lagrangianStepReward Cset 1 q r qc rc Vc lam) πHat =
        cmdpLagrangian Cset 1 1 q r qc rc Vc lam ∧
      cmdpLagrangian Cset 1 1 q r qc rc Vc lam = cmdpOptimalValue Cset 1 1 q r qc rc Vc ∧
      (∑ c ∈ Cset, lam c *
        (Vc c - expectedTotalReward 1 q (transformedReward q (qc c) (rc c)) πHat) = 0) ∧
      ¬ IsFeasibleCMDP Cset 1 1 qc rc Vc πHat ∧
      ¬ IsOptimalCMDP Cset 1 1 q r qc rc Vc πHat := by
  intro Cset q r qc rc Vc lam πHat
  have hq : IsMarginalLikelihood 1 q := isMarginalLikelihood_uniformMarginal1
  have hq0 : q initialCounts = 1 := (isMarginalLikelihood_def 1 q |>.mp hq).1
  have hqpos : ∀ x, 0 < q x := fun x ↦ by dsimp [q, uniformMarginal1]; split_ifs <;> norm_num
  have hx1_ne : ∀ x ∈ stateSpaceAt 1, x ≠ initialCounts := fun x hx h ↦ by
    have := (mem_stateSpaceAt.mp (h ▸ hx)).2.2; simp at this
  have hr : IsActionAffine 1 r :=
    (isActionAffine_def ..).mpr ⟨fun _ ↦ ⟨0, 0, fun _ ↦ by ring⟩, fun _ _ _ _ ↦ rfl⟩
  have hrc : ∀ c ∈ Cset, IsActionAffine 1 (rc c) := fun _ _ ↦ by
    rw [isActionAffine_def]
    refine ⟨fun x ↦ ?_, fun x hx _ _ ↦ by simp [rc, hx1_ne x hx]⟩
    by_cases hx0 : x = initialCounts
    · exact ⟨1, 0, fun δ ↦ by simp [rc, hx0]⟩
    · exact ⟨0, 0, fun δ ↦ by simp [rc, hx0]⟩
  have hrew0 : ∀ π, expectedTotalReward 1 q r π = 0 := fun π ↦ by
    simp [expectedTotalReward_def, r]
  have hcons : ∀ π, expectedTotalReward 1 (qc ()) (rc ()) π = π initialCounts := fun π ↦ by
    rw [expectedTotalReward_one_init q hq0 (fun x hx ↦ by ext δ; simp [rc, hx1_ne x hx])]
    simp [rc]
  have hfeas0 : IsFeasibleCMDP Cset 1 1 qc rc Vc (fun _ ↦ 0) :=
    (isFeasibleCMDP_def ..).mpr ⟨(isAdmissiblePolicy_iff 1 _).mpr fun _ ↦ by norm_num,
      fun c hc ↦ by rw [Finset.mem_singleton] at hc; subst hc; rw [hcons]; dsimp [Vc]; norm_num⟩
  have hV : cmdpOptimalValue Cset 1 1 q r qc rc Vc = 0 := by
    rw [cmdpOptimalValue_def]
    have hgt : IsGreatest
        (expectedTotalReward 1 q r '' {π : MarkovPolicy | IsFeasibleCMDP Cset 1 1 qc rc Vc π})
        0 := ⟨⟨fun _ ↦ 0, hfeas0, hrew0 _⟩, by rintro _ ⟨π, _, rfl⟩; rw [hrew0]⟩
    exact hgt.csSup_eq
  have hL0 : ∀ π,
      expectedTotalReward 1 q (lagrangianStepReward Cset 1 q r qc rc Vc lam) π = 0 := fun π ↦ by
    rw [expectedTotalReward_lagrangianStepReward Cset 1 hq]
    rw [hrew0]; simp [lam]
  have hLval : cmdpLagrangian Cset 1 1 q r qc rc Vc lam = 0 := by
    rw [cmdpLagrangian_def]
    have hgt : IsGreatest
        (expectedTotalReward 1 q (lagrangianStepReward Cset 1 q r qc rc Vc lam) ''
          {π : MarkovPolicy | IsAdmissiblePolicy 1 π}) 0 :=
      ⟨⟨πHat, (isAdmissiblePolicy_iff 1 _).mpr fun _ ↦ by norm_num, hL0 _⟩,
        by rintro _ ⟨π, _, rfl⟩; rw [hL0]⟩
    exact hgt.csSup_eq
  have hmin : IsMinOn (cmdpLagrangian Cset 1 1 q r qc rc Vc) {l | ∀ c ∈ Cset, 0 ≤ l c} lam := by
    intro l hl
    rw [Set.mem_ofPred_eq] at hl
    rw [hLval, ← hV]
    exact cmdpOptimalValue_le_cmdpLagrangian Cset 1 le_rfl hq hr
      (fun _ _ x _ h0 ↦ absurd h0 (ne_of_gt (hqpos x))) hrc Vc hl ⟨_, hfeas0⟩
  have hnfeas : ¬ IsFeasibleCMDP Cset 1 1 qc rc Vc πHat := fun h ↦ by
    have := (isFeasibleCMDP_def ..).mp h |>.2 () (by simp [Cset])
    rw [hcons] at this; dsimp [πHat, Vc] at this; norm_num at this
  refine ⟨hq, hr, fun _ _ x _ h0 ↦ absurd h0 (ne_of_gt (hqpos x)), hrc, ⟨_, hfeas0⟩,
    fun _ ↦ le_rfl, (isAdmissiblePolicy_iff 1 _).mpr fun _ ↦ by norm_num, hmin,
    by rw [hL0, hLval], by rw [hLval, hV], by simp [Cset, lam], hnfeas,
    fun hopt ↦ hnfeas ((isOptimalCMDP_def ..).mp hopt).1⟩

/-! ### 2. Backward Recursion on `{1 - p, 1 / 2, p}` and Optimality -/

/-- Finite-horizon Bellman value function $V_t(\boldsymbol{x})$ defined by backward recursion
over the extremal actions $\{1 - p, p\}$ for $t < n$ and terminal reward $r(\boldsymbol{x},
1/2)$ at $t \ge n$. -/
noncomputable def bellmanValue (n : ℕ) (q : ArmCounts → ℝ) (rew : ArmCounts → ℝ → ℝ) (p : ℝ)
    (t : ℕ) (x : ArmCounts) : ℝ :=
  if t < n then
    let qVal : ℝ → ℝ := fun δ ↦
      rew x δ + ∑ xNext ∈ stateSpaceAt (t + 1),
        marginalPredictiveTransition q xNext x δ * bellmanValue n q rew p (t + 1) xNext
    max (qVal p) (qVal (1 - p))
  else
    rew x (1 / 2)
termination_by n - t
decreasing_by omega

/-- One-step Bellman action-value function $Q_t(\boldsymbol{x}, \delta)$. -/
noncomputable def bellmanQVal (n : ℕ) (q : ArmCounts → ℝ) (rew : ArmCounts → ℝ → ℝ) (p : ℝ)
    (t : ℕ) (x : ArmCounts) (δ : ℝ) : ℝ :=
  if t < n then
    rew x δ + ∑ xNext ∈ stateSpaceAt (t + 1),
      marginalPredictiveTransition q xNext x δ * bellmanValue n q rew p (t + 1) xNext
  else
    rew x (1 / 2)

theorem bellmanQVal_def (n : ℕ) (q : ArmCounts → ℝ) (rew : ArmCounts → ℝ → ℝ) (p : ℝ)
    (t : ℕ) (x : ArmCounts) (δ : ℝ) :
    bellmanQVal n q rew p t x δ =
      if t < n then
        rew x δ + ∑ xNext ∈ stateSpaceAt (t + 1),
          marginalPredictiveTransition q xNext x δ * bellmanValue n q rew p (t + 1) xNext
      else
        rew x (1 / 2) := by rfl

theorem bellmanValue_of_lt {n t : ℕ} (ht : t < n) (q : ArmCounts → ℝ) (rew : ArmCounts → ℝ → ℝ)
    (p : ℝ) (x : ArmCounts) :
    bellmanValue n q rew p t x =
      max (bellmanQVal n q rew p t x p) (bellmanQVal n q rew p t x (1 - p)) := by
  conv_lhs => rw [bellmanValue]
  simp only [ht, ↓reduceIte, bellmanQVal_def]

theorem bellmanValue_of_ge {n t : ℕ} (ht : n ≤ t) (q : ArmCounts → ℝ) (rew : ArmCounts → ℝ → ℝ)
    (p : ℝ) (x : ArmCounts) :
    bellmanValue n q rew p t x = rew x (1 / 2) := by
  conv_lhs => rw [bellmanValue]
  simp [not_lt_of_ge ht]

/-- Under action-affinity, `bellmanQVal` preserves affine combinations in the action $\delta$. -/
theorem bellmanQVal_convex_combo {n : ℕ} (q : ArmCounts → ℝ) {rew : ArmCounts → ℝ → ℝ}
    (hrew : IsActionAffine n rew) (p : ℝ) (t : ℕ) (x : ArmCounts) (α δ₁ δ₂ : ℝ) :
    bellmanQVal n q rew p t x (α * δ₁ + (1 - α) * δ₂) =
      α * bellmanQVal n q rew p t x δ₁ + (1 - α) * bellmanQVal n q rew p t x δ₂ := by
  rw [bellmanQVal_def, bellmanQVal_def, bellmanQVal_def]
  split_ifs
  · rw [hrew.convex_combo x α δ₁ δ₂]
    simp_rw [marginalPredictiveTransition_convex_combo, add_mul, Finset.sum_add_distrib,
      mul_assoc, ← Finset.mul_sum]
    ring
  · ring

/-- Advantage gap $Q(\boldsymbol{x}, p) - Q(\boldsymbol{x}, 1 - p)$ at state $\boldsymbol{x}$ for
general step reward `rew`. -/
noncomputable def bellmanQValDiff (n : ℕ) (q : ArmCounts → ℝ) (rew : ArmCounts → ℝ → ℝ) (p : ℝ)
    (x : ArmCounts) : ℝ :=
  bellmanQVal n q rew p x.totalAllocations x p -
    bellmanQVal n q rew p x.totalAllocations x (1 - p)

theorem bellmanQValDiff_def (n : ℕ) (q : ArmCounts → ℝ) (rew : ArmCounts → ℝ → ℝ) (p : ℝ)
    (x : ArmCounts) :
    bellmanQValDiff n q rew p x =
      bellmanQVal n q rew p x.totalAllocations x p -
        bellmanQVal n q rew p x.totalAllocations x (1 - p) := by rfl

/-- Backward-recursion Markov policy choosing $p$ when $Q(\boldsymbol{x}, 1 - p) <
Q(\boldsymbol{x}, p)$, $1 - p$ when $Q(\boldsymbol{x}, p) < Q(\boldsymbol{x}, 1 - p)$, and
$1/2$ on ties (and on terminal states). -/
noncomputable def bellmanPolicy (n : ℕ) (q : ArmCounts → ℝ) (rew : ArmCounts → ℝ → ℝ) (p : ℝ)
    (x : ArmCounts) : ℝ :=
  if x.totalAllocations < n then
    let qP := bellmanQVal n q rew p x.totalAllocations x p
    let qD := bellmanQVal n q rew p x.totalAllocations x (1 - p)
    if qD < qP then p else if qP < qD then 1 - p else 1 / 2
  else 1 / 2

theorem bellmanPolicy_def (n : ℕ) (q : ArmCounts → ℝ) (rew : ArmCounts → ℝ → ℝ) (p : ℝ) :
    bellmanPolicy n q rew p = fun x ↦
      if x.totalAllocations < n then
        let qP := bellmanQVal n q rew p x.totalAllocations x p
        let qD := bellmanQVal n q rew p x.totalAllocations x (1 - p)
        if qD < qP then p else if qP < qD then 1 - p else 1 / 2
      else 1 / 2 := by rfl

@[simp]
theorem bellmanPolicy_apply (n : ℕ) (q : ArmCounts → ℝ) (rew : ArmCounts → ℝ → ℝ) (p : ℝ)
    (x : ArmCounts) :
    bellmanPolicy n q rew p x =
      if x.totalAllocations < n then
        let qP := bellmanQVal n q rew p x.totalAllocations x p
        let qD := bellmanQVal n q rew p x.totalAllocations x (1 - p)
        if qD < qP then p else if qP < qD then 1 - p else 1 / 2
      else 1 / 2 := by rfl

/-- Every value taken by `bellmanPolicy` lies in $\{1 - p, 1/2, p\}$. -/
theorem bellmanPolicy_mem_three_values (n : ℕ) (q : ArmCounts → ℝ) (rew : ArmCounts → ℝ → ℝ)
    (p : ℝ) (x : ArmCounts) :
    bellmanPolicy n q rew p x ∈ ({1 - p, 1 / 2, p} : Set ℝ) := by
  rw [bellmanPolicy_apply]
  dsimp only
  split_ifs
  · exact Or.inr (Or.inr rfl)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inl rfl)

/-- For $1/2 \le p$, `bellmanPolicy` is $p$-admissible. -/
theorem isAdmissiblePolicy_bellmanPolicy (n : ℕ) (q : ArmCounts → ℝ) (rew : ArmCounts → ℝ → ℝ)
    {p : ℝ} (hp12 : 1 / 2 ≤ p) : IsAdmissiblePolicy p (bellmanPolicy n q rew p) := by
  rw [isAdmissiblePolicy_iff]
  intro x
  rcases bellmanPolicy_mem_three_values n q rew p x with h | h | h <;> rw [h] <;>
    constructor <;> linarith

/-- Recursive value-to-go $V_t^\pi(\boldsymbol{x})$ of a Markov policy $\pi$ from epoch $t$
to horizon $n$. -/
noncomputable def policyValueToGo (n : ℕ) (q : ArmCounts → ℝ) (rew : ArmCounts → ℝ → ℝ)
    (π : MarkovPolicy) (t : ℕ) (x : ArmCounts) : ℝ :=
  if t < n then
    rew x (π x) + ∑ xNext ∈ stateSpaceAt (t + 1),
      marginalPredictiveTransition q xNext x (π x) * policyValueToGo n q rew π (t + 1) xNext
  else
    rew x (π x)
termination_by n - t
decreasing_by omega

theorem policyValueToGo_of_lt {n t : ℕ} (ht : t < n) (q : ArmCounts → ℝ)
    (rew : ArmCounts → ℝ → ℝ) (π : MarkovPolicy) (x : ArmCounts) :
    policyValueToGo n q rew π t x =
      rew x (π x) + ∑ xNext ∈ stateSpaceAt (t + 1),
        marginalPredictiveTransition q xNext x (π x) * policyValueToGo n q rew π (t + 1) xNext := by
  conv_lhs => rw [policyValueToGo]
  simp only [ht, ↓reduceIte]

theorem policyValueToGo_of_ge {n t : ℕ} (ht : n ≤ t) (q : ArmCounts → ℝ)
    (rew : ArmCounts → ℝ → ℝ) (π : MarkovPolicy) (x : ArmCounts) :
    policyValueToGo n q rew π t x = rew x (π x) := by
  conv_lhs => rw [policyValueToGo]
  simp [not_lt_of_ge ht]

private lemma sum_pathWeight_mul_policyValueToGo {n : ℕ} {q : ArmCounts → ℝ}
    (hq : IsMarginalLikelihood n q) (rew : ArmCounts → ℝ → ℝ) (π : MarkovPolicy) :
    ∀ k ≤ n,
      ∑ x ∈ stateSpaceAt (n - k),
        (pathWeight π (n - k) x * q x) * policyValueToGo n q rew π (n - k) x =
      ∑ s ∈ Finset.Ico (n - k) (n + 1),
        ∑ x ∈ stateSpaceAt s, pathWeight π s x * q x * rew x (π x) := by
  intro k hk
  induction k with
  | zero =>
    rw [Nat.sub_zero, Nat.Ico_succ_singleton, Finset.sum_singleton]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [policyValueToGo_of_ge (le_refl n), mul_assoc]
  | succ k ih =>
    have hk' : k ≤ n := by omega
    have ht : n - (k + 1) < n := by omega
    have hsucc : n - (k + 1) + 1 = n - k := by omega
    have hterm : ∀ x ∈ stateSpaceAt (n - (k + 1)),
        (pathWeight π (n - (k + 1)) x * q x) * policyValueToGo n q rew π (n - (k + 1)) x =
        pathWeight π (n - (k + 1)) x * q x * rew x (π x) +
          ∑ xNext ∈ stateSpaceAt (n - k),
            ((pathWeight π (n - (k + 1)) x * q x) *
              marginalPredictiveTransition q xNext x (π x)) *
                policyValueToGo n q rew π (n - k) xNext := fun x _ ↦ by
      rw [policyValueToGo_of_lt ht, hsucc, mul_add, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun xNext _ ↦ by ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_comm]
    have hrec : ∑ xNext ∈ stateSpaceAt (n - k), ∑ x ∈ stateSpaceAt (n - (k + 1)),
        ((pathWeight π (n - (k + 1)) x * q x) * marginalPredictiveTransition q xNext x (π x)) *
          policyValueToGo n q rew π (n - k) xNext =
        ∑ xNext ∈ stateSpaceAt (n - k),
          (pathWeight π (n - k) xNext * q xNext) * policyValueToGo n q rew π (n - k) xNext := by
      refine Finset.sum_congr rfl fun xNext _ ↦ ?_
      rw [← Finset.sum_mul]
      have hs := sum_pathWeight_mul_marginalPredictiveTransition hq ht π xNext
      rw [hsucc] at hs
      rw [hs]
    have hbot := Finset.sum_eq_sum_Ico_succ_bot (by omega : n - (k + 1) < n + 1)
      (fun s ↦ ∑ x ∈ stateSpaceAt s, pathWeight π s x * q x * rew x (π x))
    rw [hsucc] at hbot
    rw [hrec, ih hk', hbot]

/-- Expected total reward equals the initial Bellman policy value-to-go $V_0^\pi(\boldsymbol{X}_0)$
for every Markov policy $\pi$. -/
theorem expectedTotalReward_eq_policyValueToGo (n : ℕ) {q : ArmCounts → ℝ}
    (hq : IsMarginalLikelihood n q) (rew : ArmCounts → ℝ → ℝ) (π : MarkovPolicy) :
    expectedTotalReward n q rew π = policyValueToGo n q rew π 0 initialCounts := by
  have h := sum_pathWeight_mul_policyValueToGo hq rew π n (le_refl n)
  rw [Nat.sub_self, Nat.Ico_zero_eq_range, stateSpaceAt_zero, Finset.sum_singleton,
    pathWeight_zero, ite_eq_left rfl, (isMarginalLikelihood_def n q |>.mp hq).1,
    mul_one, one_mul] at h
  rw [expectedTotalReward_def, ← h]

theorem bellmanQVal_le_bellmanValue_of_mem {n t : ℕ} (ht : t < n) (q : ArmCounts → ℝ)
    {rew : ArmCounts → ℝ → ℝ} (hrew : IsActionAffine n rew) {p : ℝ} {x : ArmCounts}
    {δ : ℝ} (hδ1 : 1 - p ≤ δ) (hδ2 : δ ≤ p) :
    bellmanQVal n q rew p t x δ ≤ bellmanValue n q rew p t x := by
  rw [bellmanValue_of_lt ht]
  by_cases hp12 : 1 / 2 < p
  · have hpos : 0 < 2 * p - 1 := by linarith
    let α := (δ - (1 - p)) / (2 * p - 1)
    have hα0 : 0 ≤ α := div_nonneg (by linarith) hpos.le
    have h1α0 : 0 ≤ 1 - α := by
      dsimp [α]; rw [sub_nonneg, div_le_one hpos]; linarith
    have hcombo : α * p + (1 - α) * (1 - p) = δ := by
      dsimp [α]
      have hne : 2 * p - 1 ≠ 0 := hpos.ne'
      rw [show α * p + (1 - α) * (1 - p) =
          (δ - (1 - p)) * (2 * p - 1) / (2 * p - 1) + (1 - p) by ring]
      rw [mul_div_cancel_right₀ _ hne]; ring
    have hcc := bellmanQVal_convex_combo q hrew p t x α p (1 - p)
    rw [hcombo] at hcc
    rw [hcc]
    calc α * bellmanQVal n q rew p t x p + (1 - α) * bellmanQVal n q rew p t x (1 - p)
        ≤ α * max (bellmanQVal n q rew p t x p) (bellmanQVal n q rew p t x (1 - p)) +
            (1 - α) * max (bellmanQVal n q rew p t x p) (bellmanQVal n q rew p t x (1 - p)) :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hα0)
            (mul_le_mul_of_nonneg_left (le_max_right _ _) h1α0)
      _ = max (bellmanQVal n q rew p t x p) (bellmanQVal n q rew p t x (1 - p)) := by ring
  · have hδp : δ = p := by linarith
    rw [hδp]
    exact le_max_left _ _

/-- Every $p$-admissible Markov policy is bounded above pointwise by `bellmanValue`. -/
theorem policyValueToGo_le_bellmanValue {n : ℕ} {p : ℝ} (hp1 : p ≤ 1) {q : ArmCounts → ℝ}
    (hq : IsMarginalLikelihood n q) {rew : ArmCounts → ℝ → ℝ} (hrew : IsActionAffine n rew)
    {π : MarkovPolicy} (hπ : IsAdmissiblePolicy p π) :
    ∀ k ≤ n, ∀ x ∈ stateSpaceAt (n - k),
      policyValueToGo n q rew π (n - k) x ≤ bellmanValue n q rew p (n - k) x := by
  intro k hk
  induction k with
  | zero =>
    intro x hx
    rw [Nat.sub_zero] at hx ⊢
    rw [policyValueToGo_of_ge (le_refl n), bellmanValue_of_ge (le_refl n),
      (isActionAffine_def n rew |>.mp hrew).2 x hx (π x) (1 / 2)]
  | succ k ih =>
    intro x hx
    have hk' : k ≤ n := by omega
    have ht : n - (k + 1) < n := by omega
    have hsucc : n - (k + 1) + 1 = n - k := by omega
    have hxnt : x ∈ nonTerminalStateSpace n := by
      rw [mem_nonTerminalStateSpace]
      rcases mem_stateSpaceAt.mp hx with ⟨h1, h2, h3⟩
      exact ⟨h1, h2, by omega⟩
    have hπx := (isAdmissiblePolicy_iff p π |>.mp hπ) x
    have h01 : π x ∈ Set.Icc (0 : ℝ) 1 := ⟨hπ.nonneg hp1 x, hπ.le_one hp1 x⟩
    have hstep : policyValueToGo n q rew π (n - (k + 1)) x ≤
        bellmanQVal n q rew p (n - (k + 1)) x (π x) := by
      rw [policyValueToGo_of_lt ht, bellmanQVal_def, ite_eq_left ht, hsucc]
      refine add_le_add_right (Finset.sum_le_sum fun xNext hxNext ↦ ?_) _
      exact mul_le_mul_of_nonneg_left (ih hk' xNext hxNext)
        (marginalPredictiveTransition_nonneg hq hxnt xNext h01)
    exact hstep.trans (bellmanQVal_le_bellmanValue_of_mem ht q hrew hπx.1 hπx.2)

/-- `bellmanPolicy` attains `bellmanValue` at every reachable epoch and state. -/
theorem policyValueToGo_bellmanPolicy_eq {n : ℕ} {q : ArmCounts → ℝ}
    {rew : ArmCounts → ℝ → ℝ} (hrew : IsActionAffine n rew) (p : ℝ) :
    ∀ k ≤ n, ∀ x ∈ stateSpaceAt (n - k),
      policyValueToGo n q rew (bellmanPolicy n q rew p) (n - k) x =
        bellmanValue n q rew p (n - k) x := by
  intro k hk
  induction k with
  | zero =>
    intro x hx
    rw [Nat.sub_zero] at hx ⊢
    rw [policyValueToGo_of_ge (le_refl n), bellmanValue_of_ge (le_refl n),
      (isActionAffine_def n rew |>.mp hrew).2 x hx _ (1 / 2)]
  | succ k ih =>
    intro x hx
    have hk' : k ≤ n := by omega
    have ht : n - (k + 1) < n := by omega
    have hsucc : n - (k + 1) + 1 = n - k := by omega
    have htot : x.totalAllocations = n - (k + 1) :=
      ArmCounts.totalAllocations_eq_of_mem_stateSpaceAt hx
    rw [policyValueToGo_of_lt ht, hsucc]
    have hsum : ∑ xNext ∈ stateSpaceAt (n - k),
        marginalPredictiveTransition q xNext x (bellmanPolicy n q rew p x) *
          policyValueToGo n q rew (bellmanPolicy n q rew p) (n - k) xNext =
        ∑ xNext ∈ stateSpaceAt (n - k),
          marginalPredictiveTransition q xNext x (bellmanPolicy n q rew p x) *
            bellmanValue n q rew p (n - k) xNext :=
      Finset.sum_congr rfl fun xNext hxNext ↦ by rw [ih hk' xNext hxNext]
    rw [hsum, ← hsucc, show rew x (bellmanPolicy n q rew p x) +
        ∑ xNext ∈ stateSpaceAt (n - (k + 1) + 1),
          marginalPredictiveTransition q xNext x (bellmanPolicy n q rew p x) *
            bellmanValue n q rew p (n - (k + 1) + 1) xNext =
        bellmanQVal n q rew p (n - (k + 1)) x (bellmanPolicy n q rew p x) by
      rw [bellmanQVal_def, ite_eq_left ht]]
    rw [bellmanValue_of_lt ht, bellmanPolicy_apply, htot, ite_eq_left ht]
    dsimp only
    split_ifs with h1 h2
    · exact (max_eq_left h1.le).symm
    · exact (max_eq_right h2.le).symm
    · have heq : bellmanQVal n q rew p (n - (k + 1)) x p =
          bellmanQVal n q rew p (n - (k + 1)) x (1 - p) := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
      have hmid : (1 / 2 : ℝ) * p + (1 - 1 / 2) * (1 - p) = 1 / 2 := by ring
      have hcc := bellmanQVal_convex_combo q hrew p (n - (k + 1)) x (1 / 2) p (1 - p)
      rw [hmid, heq] at hcc
      rw [hcc, heq, max_self]; ring

/-- Finite-horizon Bellman optimality equation: `bellmanValue n q rew p 0 initialCounts` equals
the supremum of `expectedTotalReward n q rew π` over $p$-admissible Markov policies, attained by
`bellmanPolicy n q rew p`. -/
theorem bellmanValue_eq_sSup_expectedTotalReward (n : ℕ) {p : ℝ} (hp12 : 1 / 2 ≤ p)
    (hp1 : p ≤ 1) {q : ArmCounts → ℝ} (hq : IsMarginalLikelihood n q)
    {rew : ArmCounts → ℝ → ℝ} (hrew : IsActionAffine n rew) :
    bellmanValue n q rew p 0 initialCounts =
        sSup (expectedTotalReward n q rew '' {π : MarkovPolicy | IsAdmissiblePolicy p π}) ∧
      expectedTotalReward n q rew (bellmanPolicy n q rew p) =
        sSup (expectedTotalReward n q rew '' {π : MarkovPolicy | IsAdmissiblePolicy p π}) := by
  have hpol : expectedTotalReward n q rew (bellmanPolicy n q rew p) =
      bellmanValue n q rew p 0 initialCounts := by
    rw [expectedTotalReward_eq_policyValueToGo n hq]
    have h := policyValueToGo_bellmanPolicy_eq (q := q) hrew p n (le_refl n) initialCounts
    rw [Nat.sub_self, stateSpaceAt_zero] at h
    exact h (Finset.mem_singleton_self _)
  have hgt : IsGreatest
      (expectedTotalReward n q rew '' {π : MarkovPolicy | IsAdmissiblePolicy p π})
      (bellmanValue n q rew p 0 initialCounts) := by
    refine ⟨⟨bellmanPolicy n q rew p, isAdmissiblePolicy_bellmanPolicy n q rew hp12, hpol⟩, ?_⟩
    rintro _ ⟨π, hπ, rfl⟩
    rw [Set.mem_ofPred_eq] at hπ
    rw [expectedTotalReward_eq_policyValueToGo n hq]
    have h := policyValueToGo_le_bellmanValue hp1 hq hrew hπ n (le_refl n) initialCounts
    rw [Nat.sub_self, stateSpaceAt_zero] at h
    exact h (Finset.mem_singleton_self _)
  exact ⟨hgt.csSup_eq.symm, hpol.trans hgt.csSup_eq.symm⟩

/-- Bellman optimal policy $\pi^*_{\boldsymbol{\lambda}}$ for the Lagrangian step reward at
multiplier vector $\boldsymbol{\lambda}$. -/
noncomputable def bellmanLagrangianPolicy {C : Type*} (Cset : Finset C) (n : ℕ) (p : ℝ)
    (q : ArmCounts → ℝ) (r : ArmCounts → ℝ → ℝ) (qc : C → ArmCounts → ℝ)
    (rc : C → ArmCounts → ℝ → ℝ) (Vc lam : C → ℝ) : MarkovPolicy :=
  bellmanPolicy n q (lagrangianStepReward Cset n q r qc rc Vc lam) p

theorem bellmanLagrangianPolicy_def {C : Type*} (Cset : Finset C) (n : ℕ) (p : ℝ)
    (q : ArmCounts → ℝ) (r : ArmCounts → ℝ → ℝ) (qc : C → ArmCounts → ℝ)
    (rc : C → ArmCounts → ℝ → ℝ) (Vc lam : C → ℝ) :
    bellmanLagrangianPolicy Cset n p q r qc rc Vc lam =
      bellmanPolicy n q (lagrangianStepReward Cset n q r qc rc Vc lam) p := by rfl

/-- `bellmanLagrangianPolicy` only takes values in $\{1 - p, 1/2, p\}$. -/
theorem bellmanLagrangianPolicy_mem_three_values {C : Type*} (Cset : Finset C) (n : ℕ) (p : ℝ)
    (q : ArmCounts → ℝ) (r : ArmCounts → ℝ → ℝ) (qc : C → ArmCounts → ℝ)
    (rc : C → ArmCounts → ℝ → ℝ) (Vc lam : C → ℝ) (x : ArmCounts) :
    bellmanLagrangianPolicy Cset n p q r qc rc Vc lam x ∈ ({1 - p, 1 / 2, p} : Set ℝ) :=
  bellmanPolicy_mem_three_values n q (lagrangianStepReward Cset n q r qc rc Vc lam) p x

/-- For $1/2 \le p$, `bellmanLagrangianPolicy` is $p$-admissible. -/
theorem isAdmissiblePolicy_bellmanLagrangianPolicy {C : Type*} (Cset : Finset C) (n : ℕ)
    {p : ℝ} (hp12 : 1 / 2 ≤ p) (q : ArmCounts → ℝ) (r : ArmCounts → ℝ → ℝ)
    (qc : C → ArmCounts → ℝ) (rc : C → ArmCounts → ℝ → ℝ) (Vc lam : C → ℝ) :
    IsAdmissiblePolicy p (bellmanLagrangianPolicy Cset n p q r qc rc Vc lam) :=
  isAdmissiblePolicy_bellmanPolicy n q _ hp12

/-- `bellmanLagrangianPolicy` attains `cmdpLagrangian Cset n p q r qc rc Vc lam`. -/
theorem expectedTotalReward_bellmanLagrangianPolicy_eq {C : Type*} (Cset : Finset C) (n : ℕ)
    {p : ℝ} (hp12 : 1 / 2 ≤ p) (hp1 : p ≤ 1) {q : ArmCounts → ℝ}
    (hq : IsMarginalLikelihood n q) {r : ArmCounts → ℝ → ℝ} (hr : IsActionAffine n r)
    (qc : C → ArmCounts → ℝ) {rc : C → ArmCounts → ℝ → ℝ}
    (hrc : ∀ c ∈ Cset, IsActionAffine n (rc c)) (Vc lam : C → ℝ) :
    expectedTotalReward n q (lagrangianStepReward Cset n q r qc rc Vc lam)
        (bellmanLagrangianPolicy Cset n p q r qc rc Vc lam) =
      cmdpLagrangian Cset n p q r qc rc Vc lam := by
  rw [bellmanLagrangianPolicy_def, cmdpLagrangian_def]
  exact (bellmanValue_eq_sSup_expectedTotalReward n hp12 hp1 hq
    (isActionAffine_lagrangianStepReward Cset n q hr qc hrc Vc lam)).2

/-- Bellman Q-value advantage difference $Q(\boldsymbol{x}, p) - Q(\boldsymbol{x}, 1 - p)$ for
the Lagrangian step reward at multiplier $\boldsymbol{\lambda}$. -/
noncomputable def bellmanQDiff {C : Type*} (Cset : Finset C) (n : ℕ) (p : ℝ)
    (q : ArmCounts → ℝ) (r : ArmCounts → ℝ → ℝ) (qc : C → ArmCounts → ℝ)
    (rc : C → ArmCounts → ℝ → ℝ) (Vc lam : C → ℝ) (x : ArmCounts) : ℝ :=
  bellmanQValDiff n q (lagrangianStepReward Cset n q r qc rc Vc lam) p x

theorem bellmanQDiff_def {C : Type*} (Cset : Finset C) (n : ℕ) (p : ℝ)
    (q : ArmCounts → ℝ) (r : ArmCounts → ℝ → ℝ) (qc : C → ArmCounts → ℝ)
    (rc : C → ArmCounts → ℝ → ℝ) (Vc lam : C → ℝ) (x : ArmCounts) :
    bellmanQDiff Cset n p q r qc rc Vc lam x =
      bellmanQValDiff n q (lagrangianStepReward Cset n q r qc rc Vc lam) p x := by rfl


end Papers.arxiv_2401_15694
