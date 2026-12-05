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

public import Papers.arxiv_2401_15694.MinimaxSolution
public import Papers.arxiv_2401_15694.BayesianLikelihood
public import TauCeti.Analysis.Convex.Subdifferential
public import PaperLib.Optimization.Benders.IntegerLShaped
public import Mathlib.Analysis.Convex.Function
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Convexity, Subdifferential, Cutting-Plane Algorithm 1, and Uniqueness

This module continues Section 3.3 of `arXiv:2401.15694v1` from
`Papers.arxiv_2401_15694.MinimaxSolution`: finite discrete candidate policy envelope
`DiscreteCandidatePolicy`, convexity of `cmdpLagrangian`, subdifferential membership via
`TauCeti.subdifferential`, finite termination of Kelley/L-shaped cutting-plane Algorithm 1 via
`Optimization.cuttingPlane_finite_termination`, relative optimality gap bounds, tie-free
uniqueness, uniqueness and stopping errata counterexamples, and a joint
non-vacuity witness at $n = 2, p = 3/4$. All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2401_15694.DiscreteCandidatePolicy`,
  `Papers.arxiv_2401_15694.cmdpLagrangian_eq_sup'_policyLagEval`,
  `Papers.arxiv_2401_15694.convexOn_cmdpLagrangian`: Finite affine envelope and convexity of
  `cmdpLagrangian`.
* `Papers.arxiv_2401_15694.bellmanSubgradient`,
  `Papers.arxiv_2401_15694.bellmanSubgradient_mem_subdifferential`: Bellman subgradient oracle
  and `TauCeti.subdifferential` membership.
* `Papers.arxiv_2401_15694.cuttingPlane_cmdp_finite_termination`,
  `Papers.arxiv_2401_15694.cuttingPlane_cmdp_kelley_termination`,
  `Papers.arxiv_2401_15694.relativeOptimalityGap_le_of_dual_bound`: Algorithm 1 finite
  termination in at most $3^{|\mathcal{X}|}$ iterations and optimality-gap certificates.
* `Papers.arxiv_2401_15694.unique_optimal_of_kkt_strictBellman`,
  `Papers.arxiv_2401_15694.kkt_extremal_values_not_unique_counterexample`,
  `Papers.arxiv_2401_15694.cuttingPlane_nonpositive_optimalValue_erratum_counterexample`,
  `Papers.arxiv_2401_15694.joint_nonvacuity_cmdp_witness`: Tie-free uniqueness, Section 3.3
  errata counterexamples, and joint non-vacuity witness at $n = 2, p = 3/4$.

## Source correspondence

* Section 3.3 (`CMDP_for_RA_binary_arxiv.tex`, lines 604–606, 608, 610,
  613–627, 629–635): all declarations in this module.

## Formalization Notes

* Section 3.3 (line 606): $\nabla L(\boldsymbol{\lambda})_c$ omits the expectation
  $\mathbb{E}^{\pi^*_{\boldsymbol{\lambda}}}$ around the constraint sum; `bellmanSubgradient`
  formalizes the intended subgradient `expectedTotalReward`.
* Section 3.3 (line 610): $\hat{\pi}(\boldsymbol{x}) \in \{1 - p, p\}$ together with KKT does
  not imply uniqueness without strict Bellman gaps
  (`kkt_extremal_values_not_unique_counterexample`).
* Section 3.3 (lines 623, 627, 629–631): Algorithm 1 assumes $V > 0$ via master LP constraint
  $x_1 \ge 0$ and stopping rule $L(\boldsymbol{\lambda}^*) \le 0$, failing on feasible CMDPs
  with $V \le 0$ (`cuttingPlane_nonpositive_optimalValue_erratum_counterexample`).
-/

public section

namespace Papers.arxiv_2401_15694

/-! ### 3. Finite Policy Envelope, Convexity, and Subdifferential -/

/-- Finite policy space $\mathcal{P} = \mathcal{X} \to \{1 - p, 1/2, p\}$ represented as maps
from $\{x \in \mathcal{X}\}$ to `Fin 3` (`0 ↦ 1 - p`, `1 ↦ 1/2`, `2 ↦ p`). -/
abbrev DiscreteCandidatePolicy (n : ℕ) := {x : ArmCounts // x ∈ stateSpace n} → Fin 3

/-- Action decoder mapping `Fin 3` indices `0, 1, 2` to `1 - p`, `1 / 2`, and `p`. -/
noncomputable def decodeDiscreteAction (p : ℝ) : Fin 3 → ℝ
  | 0 => 1 - p
  | 1 => 1 / 2
  | 2 => p

@[simp] theorem decodeDiscreteAction_zero (p : ℝ) : decodeDiscreteAction p 0 = 1 - p := by rfl
@[simp] theorem decodeDiscreteAction_one (p : ℝ) : decodeDiscreteAction p 1 = 1 / 2 := by rfl
@[simp] theorem decodeDiscreteAction_two (p : ℝ) : decodeDiscreteAction p 2 = p := by rfl

/-- Embed a discrete candidate policy $\sigma \in \mathcal{P}$ as a `MarkovPolicy`. -/
noncomputable def toMarkovPolicy (n : ℕ) (p : ℝ) (σ : DiscreteCandidatePolicy n) (x : ArmCounts) :
    ℝ :=
  if hx : x ∈ stateSpace n then decodeDiscreteAction p (σ ⟨x, hx⟩) else 1 / 2

theorem toMarkovPolicy_def (n : ℕ) (p : ℝ) (σ : DiscreteCandidatePolicy n) :
    toMarkovPolicy n p σ = fun x ↦
      if hx : x ∈ stateSpace n then decodeDiscreteAction p (σ ⟨x, hx⟩) else 1 / 2 := by rfl

@[simp]
theorem toMarkovPolicy_apply (n : ℕ) (p : ℝ) (σ : DiscreteCandidatePolicy n) (x : ArmCounts) :
    toMarkovPolicy n p σ x =
      if hx : x ∈ stateSpace n then decodeDiscreteAction p (σ ⟨x, hx⟩) else 1 / 2 := by rfl

/-- For $1/2 \le p$, every embedded discrete policy `toMarkovPolicy n p σ` is $p$-admissible. -/
theorem isAdmissiblePolicy_toMarkovPolicy (n : ℕ) {p : ℝ} (hp12 : 1 / 2 ≤ p)
    (σ : DiscreteCandidatePolicy n) : IsAdmissiblePolicy p (toMarkovPolicy n p σ) := by
  rw [isAdmissiblePolicy_iff]
  intro x
  rw [toMarkovPolicy_apply]
  by_cases hx : x ∈ stateSpace n
  · rw [dite_eq_left hx]
    generalize σ ⟨x, hx⟩ = d
    fin_cases d <;>
    · dsimp only [decodeDiscreteAction]; constructor <;> linarith
  · rw [dite_eq_right hx]
    constructor <;> linarith

private lemma pathWeight_congr_stateSpace {n : ℕ} {π₁ π₂ : MarkovPolicy}
    (h : ∀ x ∈ stateSpace n, π₁ x = π₂ x) :
    ∀ t ≤ n, ∀ x ∈ stateSpaceAt t, pathWeight π₁ t x = pathWeight π₂ t x := by
  intro t ht
  induction t with
  | zero =>
    intro x _
    rw [pathWeight_zero, pathWeight_zero]
  | succ t ih =>
    intro xNext _
    rw [pathWeight_succ, pathWeight_succ]
    refine Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    have hxs : x ∈ stateSpace n := by
      rw [mem_stateSpace]; rcases mem_stateSpaceAt.mp hx with ⟨h1, h2, h3⟩; exact ⟨h1, h2, by omega⟩
    rw [ih (by omega) x hx, actionAllocationProb_def, actionAllocationProb_def, h x hxs]

/-- Two Markov policies agreeing on $\mathcal{X}$ induce identical `expectedTotalReward`. -/
theorem expectedTotalReward_congr_stateSpace (n : ℕ) (q : ArmCounts → ℝ)
    (rew : ArmCounts → ℝ → ℝ) {π₁ π₂ : MarkovPolicy}
    (h : ∀ x ∈ stateSpace n, π₁ x = π₂ x) :
    expectedTotalReward n q rew π₁ = expectedTotalReward n q rew π₂ := by
  rw [expectedTotalReward_def, expectedTotalReward_def]
  refine Finset.sum_congr rfl fun t ht ↦ Finset.sum_congr rfl fun x hx ↦ ?_
  have ht' : t ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  have hxs : x ∈ stateSpace n := by
    rw [mem_stateSpace]; rcases mem_stateSpaceAt.mp hx with ⟨h1, h2, h3⟩; exact ⟨h1, h2, by omega⟩
  rw [pathWeight_congr_stateSpace h t ht' x hx, h x hxs]

/-- Any $\{1 - p, 1/2, p\}$-valued Markov policy agrees on $\mathcal{X}$ with a discrete policy
in `DiscreteCandidatePolicy n`. -/
theorem exists_discreteCandidatePolicy_eqOn_stateSpace (n : ℕ) (p : ℝ) {π : MarkovPolicy}
    (hπ : ∀ x ∈ stateSpace n, π x ∈ ({1 - p, 1 / 2, p} : Set ℝ)) :
    ∃ σ : DiscreteCandidatePolicy n, ∀ x ∈ stateSpace n, toMarkovPolicy n p σ x = π x := by
  classical
  refine ⟨fun ⟨x, _⟩ ↦ if π x = p then 2 else if π x = 1 - p then 0 else 1, fun x hx ↦ ?_⟩
  rw [toMarkovPolicy_apply, dite_eq_left hx]
  dsimp only
  rcases hπ x hx with hD | hM | hP
  · split_ifs with hp
    · simp [hp]
    · simp [hD]
  · split_ifs with hp hd
    · simp [hp]
    · simp [hd]
    · simp [hM]
  · simp only [Set.mem_singleton_iff] at hP
    rw [ite_eq_left hP]
    simp [hP]

/-- Discrete representation of `bellmanLagrangianPolicy` in `DiscreteCandidatePolicy n`. -/
noncomputable def discreteBellmanPolicy {C : Type*} (Cset : Finset C) (n : ℕ) (p : ℝ)
    (q : ArmCounts → ℝ) (r : ArmCounts → ℝ → ℝ) (qc : C → ArmCounts → ℝ)
    (rc : C → ArmCounts → ℝ → ℝ) (Vc lam : C → ℝ) : DiscreteCandidatePolicy n :=
  fun ⟨x, _⟩ ↦
    if x.totalAllocations < n then
      let qP := bellmanQVal n q (lagrangianStepReward Cset n q r qc rc Vc lam) p
        x.totalAllocations x p
      let qD := bellmanQVal n q (lagrangianStepReward Cset n q r qc rc Vc lam) p
        x.totalAllocations x (1 - p)
      if qD < qP then 2 else if qP < qD then 0 else 1
    else 1

theorem toMarkovPolicy_discreteBellmanPolicy {C : Type*} (Cset : Finset C) (n : ℕ) (p : ℝ)
    (q : ArmCounts → ℝ) (r : ArmCounts → ℝ → ℝ) (qc : C → ArmCounts → ℝ)
    (rc : C → ArmCounts → ℝ → ℝ) (Vc lam : C → ℝ) {x : ArmCounts} (hx : x ∈ stateSpace n) :
    toMarkovPolicy n p (discreteBellmanPolicy Cset n p q r qc rc Vc lam) x =
      bellmanLagrangianPolicy Cset n p q r qc rc Vc lam x := by
  rw [toMarkovPolicy_apply, dite_eq_left hx, discreteBellmanPolicy, bellmanLagrangianPolicy_def,
    bellmanPolicy_apply]
  dsimp only
  split_ifs <;> simp

/-- Affine evaluation $\boldsymbol{\lambda} \mapsto L(\sigma, \boldsymbol{\lambda})$ of a
discrete policy $\sigma \in \mathcal{P}$ in the Lagrangian objective. -/
noncomputable def policyLagEval {C : Type*} (Cset : Finset C) (n : ℕ) (p : ℝ)
    (q : ArmCounts → ℝ) (r : ArmCounts → ℝ → ℝ) (qc : C → ArmCounts → ℝ)
    (rc : C → ArmCounts → ℝ → ℝ) (Vc : C → ℝ) (σ : DiscreteCandidatePolicy n)
    (lam : C → ℝ) : ℝ :=
  expectedTotalReward n q (lagrangianStepReward Cset n q r qc rc Vc lam) (toMarkovPolicy n p σ)

theorem policyLagEval_def {C : Type*} (Cset : Finset C) (n : ℕ) (p : ℝ)
    (q : ArmCounts → ℝ) (r : ArmCounts → ℝ → ℝ) (qc : C → ArmCounts → ℝ)
    (rc : C → ArmCounts → ℝ → ℝ) (Vc : C → ℝ) (σ : DiscreteCandidatePolicy n)
    (lam : C → ℝ) :
    policyLagEval Cset n p q r qc rc Vc σ lam =
      expectedTotalReward n q (lagrangianStepReward Cset n q r qc rc Vc lam)
        (toMarkovPolicy n p σ) := by rfl

/-- Explicit affine formula for `policyLagEval` as a function of `lam`. -/
theorem policyLagEval_eq_affine {C : Type*} (Cset : Finset C) (n : ℕ) (p : ℝ)
    {q : ArmCounts → ℝ} (hq : IsMarginalLikelihood n q) (r : ArmCounts → ℝ → ℝ)
    (qc : C → ArmCounts → ℝ) (rc : C → ArmCounts → ℝ → ℝ) (Vc : C → ℝ)
    (σ : DiscreteCandidatePolicy n) (lam : C → ℝ) :
    policyLagEval Cset n p q r qc rc Vc σ lam =
      expectedTotalReward n q r (toMarkovPolicy n p σ) +
        ∑ c ∈ Cset, lam c * (Vc c -
          expectedTotalReward n q (transformedReward q (qc c) (rc c)) (toMarkovPolicy n p σ)) := by
  rw [policyLagEval_def, expectedTotalReward_lagrangianStepReward Cset n hq]

/-- Nonemptiness of the finite discrete candidate policy space `DiscreteCandidatePolicy n`. -/
lemma discreteCandidatePolicy_nonempty (n : ℕ) :
    (Finset.univ : Finset (DiscreteCandidatePolicy n)).Nonempty :=
  ⟨fun _ ↦ 1, Finset.mem_univ _⟩

/-- `cmdpLagrangian` equals the finite pointwise maximum of `policyLagEval σ lam` over
`DiscreteCandidatePolicy n`. -/
theorem cmdpLagrangian_eq_sup'_policyLagEval {C : Type*} (Cset : Finset C) (n : ℕ) {p : ℝ}
    (hp12 : 1 / 2 ≤ p) (hp1 : p ≤ 1) {q : ArmCounts → ℝ} (hq : IsMarginalLikelihood n q)
    {r : ArmCounts → ℝ → ℝ} (hr : IsActionAffine n r) (qc : C → ArmCounts → ℝ)
    {rc : C → ArmCounts → ℝ → ℝ} (hrc : ∀ c ∈ Cset, IsActionAffine n (rc c))
    (Vc lam : C → ℝ) :
    cmdpLagrangian Cset n p q r qc rc Vc lam =
      Finset.univ.sup' (discreteCandidatePolicy_nonempty n)
        (fun σ ↦ policyLagEval Cset n p q r qc rc Vc σ lam) := by
  have hbdd := expectedTotalReward_bddAbove_of_isActionAffine n hp1 hq
    (isActionAffine_lagrangianStepReward Cset n q hr qc hrc Vc lam)
  have hle : Finset.univ.sup' (discreteCandidatePolicy_nonempty n)
      (fun σ ↦ policyLagEval Cset n p q r qc rc Vc σ lam) ≤
      cmdpLagrangian Cset n p q r qc rc Vc lam := by
    refine Finset.sup'_le _ _ fun σ _ ↦ ?_
    rw [cmdpLagrangian_def, policyLagEval_def]
    exact le_csSup hbdd ⟨toMarkovPolicy n p σ, isAdmissiblePolicy_toMarkovPolicy n hp12 σ, rfl⟩
  have hge : cmdpLagrangian Cset n p q r qc rc Vc lam ≤
      Finset.univ.sup' (discreteCandidatePolicy_nonempty n)
        (fun σ ↦ policyLagEval Cset n p q r qc rc Vc σ lam) := by
    let σStar := discreteBellmanPolicy Cset n p q r qc rc Vc lam
    rw [← expectedTotalReward_bellmanLagrangianPolicy_eq Cset n hp12 hp1 hq hr qc hrc Vc lam,
      ← expectedTotalReward_congr_stateSpace n q _
        (fun _ hx ↦ toMarkovPolicy_discreteBellmanPolicy Cset n p q r qc rc Vc lam hx),
      ← policyLagEval_def]
    exact Finset.le_sup' (fun σ ↦ policyLagEval Cset n p q r qc rc Vc σ lam) (Finset.mem_univ σStar)
  exact le_antisymm hge hle

/-- Convexity of the Lagrangian dual function $L(\boldsymbol{\lambda})$ on
$\mathbb{R}^{\mathcal{C}}$. -/
theorem convexOn_cmdpLagrangian {C : Type*} (Cset : Finset C) (n : ℕ) {p : ℝ}
    (hp12 : 1 / 2 ≤ p) (hp1 : p ≤ 1) {q : ArmCounts → ℝ} (hq : IsMarginalLikelihood n q)
    {r : ArmCounts → ℝ → ℝ} (hr : IsActionAffine n r) (qc : C → ArmCounts → ℝ)
    {rc : C → ArmCounts → ℝ → ℝ} (hrc : ∀ c ∈ Cset, IsActionAffine n (rc c)) (Vc : C → ℝ) :
    ConvexOn ℝ Set.univ (cmdpLagrangian Cset n p q r qc rc Vc) := by
  refine ⟨convex_univ, fun lam₁ _ lam₂ _ a b ha hb hab ↦ ?_⟩
  let σStar := discreteBellmanPolicy Cset n p q r qc rc Vc (a • lam₁ + b • lam₂)
  have hEval : cmdpLagrangian Cset n p q r qc rc Vc (a • lam₁ + b • lam₂) =
      policyLagEval Cset n p q r qc rc Vc σStar (a • lam₁ + b • lam₂) := by
    rw [← expectedTotalReward_bellmanLagrangianPolicy_eq Cset n hp12 hp1 hq hr qc hrc Vc _,
      ← expectedTotalReward_congr_stateSpace n q _
        (fun _ hx ↦ toMarkovPolicy_discreteBellmanPolicy Cset n p q r qc rc Vc _ hx),
      ← policyLagEval_def]
  have h1 : policyLagEval Cset n p q r qc rc Vc σStar lam₁ ≤
      cmdpLagrangian Cset n p q r qc rc Vc lam₁ := by
    rw [cmdpLagrangian_eq_sup'_policyLagEval Cset n hp12 hp1 hq hr qc hrc Vc lam₁]
    exact Finset.le_sup' (fun σ ↦ policyLagEval Cset n p q r qc rc Vc σ lam₁) (Finset.mem_univ _)
  have h2 : policyLagEval Cset n p q r qc rc Vc σStar lam₂ ≤
      cmdpLagrangian Cset n p q r qc rc Vc lam₂ := by
    rw [cmdpLagrangian_eq_sup'_policyLagEval Cset n hp12 hp1 hq hr qc hrc Vc lam₂]
    exact Finset.le_sup' (fun σ ↦ policyLagEval Cset n p q r qc rc Vc σ lam₂) (Finset.mem_univ _)
  have haff : policyLagEval Cset n p q r qc rc Vc σStar (a • lam₁ + b • lam₂) =
      a * policyLagEval Cset n p q r qc rc Vc σStar lam₁ +
        b * policyLagEval Cset n p q r qc rc Vc σStar lam₂ := by
    rw [policyLagEval_eq_affine Cset n p hq, policyLagEval_eq_affine Cset n p hq,
      policyLagEval_eq_affine Cset n p hq]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hs : ∑ c ∈ Cset, (a * lam₁ c + b * lam₂ c) * (Vc c -
        expectedTotalReward n q (transformedReward q (qc c) (rc c)) (toMarkovPolicy n p σStar)) =
        a * ∑ c ∈ Cset, lam₁ c * (Vc c - expectedTotalReward n q
          (transformedReward q (qc c) (rc c)) (toMarkovPolicy n p σStar)) +
        b * ∑ c ∈ Cset, lam₂ c * (Vc c - expectedTotalReward n q
          (transformedReward q (qc c) (rc c)) (toMarkovPolicy n p σStar)) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ ↦ by ring
    rw [hs]
    have hrew : expectedTotalReward n q r (toMarkovPolicy n p σStar) =
        a * expectedTotalReward n q r (toMarkovPolicy n p σStar) +
          b * expectedTotalReward n q r (toMarkovPolicy n p σStar) := by
      calc expectedTotalReward n q r (toMarkovPolicy n p σStar)
          = (a + b) * expectedTotalReward n q r (toMarkovPolicy n p σStar) := by rw [hab, one_mul]
        _ = a * expectedTotalReward n q r (toMarkovPolicy n p σStar) +
              b * expectedTotalReward n q r (toMarkovPolicy n p σStar) := by ring
    conv_lhs => rw [hrew]
    ring
  rw [hEval, haff]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)

/-- Bilinear pairing $(u, v) \mapsto \sum_{c \in \mathcal{C}} u_c v_c$ on `C → ℝ`. -/
noncomputable def dotProductBilinear {C : Type*} (Cset : Finset C) :
    (C → ℝ) →ₗ[ℝ] (C → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v : C → ℝ ↦ ∑ c ∈ Cset, u c * v c)
    (fun u₁ u₂ v ↦ by simp_rw [Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (fun a u v ↦ by simp_rw [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum])
    (fun u v₁ v₂ ↦ by simp_rw [Pi.add_apply, mul_add, Finset.sum_add_distrib])
    (fun a u v ↦ by simp_rw [Pi.smul_apply, smul_eq_mul, mul_left_comm, Finset.mul_sum])

theorem dotProductBilinear_def {C : Type*} (Cset : Finset C) (u v : C → ℝ) :
    dotProductBilinear Cset u v = ∑ c ∈ Cset, u c * v c := by rfl

@[simp]
theorem dotProductBilinear_apply {C : Type*} (Cset : Finset C) (u v : C → ℝ) :
    dotProductBilinear Cset u v = ∑ c ∈ Cset, u c * v c := by rfl

/-- Subgradient vector $\nabla L(\boldsymbol{\lambda})_c = V_c -
\mathbb{E}^{\pi^*_{\boldsymbol{\lambda}}}[\sum_{t=0}^n \tilde{r}_c(\boldsymbol{X}_t,
\delta_t)]$ induced by the Bellman Lagrangian policy. -/
noncomputable def bellmanSubgradient {C : Type*} (Cset : Finset C) (n : ℕ) (p : ℝ)
    (q : ArmCounts → ℝ) (r : ArmCounts → ℝ → ℝ) (qc : C → ArmCounts → ℝ)
    (rc : C → ArmCounts → ℝ → ℝ) (Vc lam : C → ℝ) (c : C) : ℝ := by
  classical
  exact if c ∈ Cset then
    Vc c - expectedTotalReward n q (transformedReward q (qc c) (rc c))
      (bellmanLagrangianPolicy Cset n p q r qc rc Vc lam)
  else 0

theorem bellmanSubgradient_def {C : Type*} (Cset : Finset C) (n : ℕ) (p : ℝ)
    (q : ArmCounts → ℝ) (r : ArmCounts → ℝ → ℝ) (qc : C → ArmCounts → ℝ)
    (rc : C → ArmCounts → ℝ → ℝ) (Vc lam : C → ℝ) :
    bellmanSubgradient Cset n p q r qc rc Vc lam = fun c ↦ by
      classical
      exact if c ∈ Cset then
        Vc c - expectedTotalReward n q (transformedReward q (qc c) (rc c))
          (bellmanLagrangianPolicy Cset n p q r qc rc Vc lam)
      else 0 := by rfl

@[simp]
theorem bellmanSubgradient_apply {C : Type*} (Cset : Finset C) (n : ℕ) (p : ℝ)
    (q : ArmCounts → ℝ) (r : ArmCounts → ℝ → ℝ) (qc : C → ArmCounts → ℝ)
    (rc : C → ArmCounts → ℝ → ℝ) (Vc lam : C → ℝ) (c : C) [Decidable (c ∈ Cset)] :
    bellmanSubgradient Cset n p q r qc rc Vc lam c =
      if c ∈ Cset then
        Vc c - expectedTotalReward n q (transformedReward q (qc c) (rc c))
          (bellmanLagrangianPolicy Cset n p q r qc rc Vc lam)
      else 0 := by
  dsimp only [bellmanSubgradient]
  split_ifs <;> rfl

/-- Direct subgradient inequality for `bellmanSubgradient` on `cmdpLagrangian`. -/
theorem bellmanSubgradient_ineq {C : Type*} (Cset : Finset C) (n : ℕ) {p : ℝ} (hp12 : 1 / 2 ≤ p)
    (hp1 : p ≤ 1) {q : ArmCounts → ℝ} (hq : IsMarginalLikelihood n q)
    {r : ArmCounts → ℝ → ℝ} (hr : IsActionAffine n r) (qc : C → ArmCounts → ℝ)
    {rc : C → ArmCounts → ℝ → ℝ} (hrc : ∀ c ∈ Cset, IsActionAffine n (rc c)) (Vc lam lam' : C → ℝ) :
    cmdpLagrangian Cset n p q r qc rc Vc lam +
        dotProductBilinear Cset (lam' - lam) (bellmanSubgradient Cset n p q r qc rc Vc lam) ≤
      cmdpLagrangian Cset n p q r qc rc Vc lam' := by
  classical
  let π := bellmanLagrangianPolicy Cset n p q r qc rc Vc lam
  have hdot : dotProductBilinear Cset (lam' - lam)
      (bellmanSubgradient Cset n p q r qc rc Vc lam) =
      ∑ c ∈ Cset, (lam' c - lam c) *
        (Vc c - expectedTotalReward n q (transformedReward q (qc c) (rc c)) π) := by
    rw [dotProductBilinear_apply]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    simp only [Pi.sub_apply, bellmanSubgradient_apply, ite_eq_left hc, π]
  rw [← expectedTotalReward_bellmanLagrangianPolicy_eq Cset n hp12 hp1 hq hr qc hrc Vc lam, hdot,
    expectedTotalReward_lagrangianStepReward Cset n hq]
  have hsum : expectedTotalReward n q r π +
      ∑ c ∈ Cset, lam c * (Vc c - expectedTotalReward n q (transformedReward q (qc c) (rc c)) π) +
      ∑ c ∈ Cset, (lam' c - lam c) *
        (Vc c - expectedTotalReward n q (transformedReward q (qc c) (rc c)) π) =
      expectedTotalReward n q (lagrangianStepReward Cset n q r qc rc Vc lam') π := by
    rw [expectedTotalReward_lagrangianStepReward Cset n hq, add_assoc, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun c _ ↦ by ring
  rw [hsum, cmdpLagrangian_def]
  have hbdd := expectedTotalReward_bddAbove_of_isActionAffine n hp1 hq
    (isActionAffine_lagrangianStepReward Cset n q hr qc hrc Vc lam')
  exact le_csSup hbdd
    ⟨π, isAdmissiblePolicy_bellmanLagrangianPolicy Cset n hp12 q r qc rc Vc lam, rfl⟩

/-- `bellmanSubgradient` belongs to the `TauCeti.subdifferential` of `cmdpLagrangian` with
respect to `dotProductBilinear Cset`. -/
theorem bellmanSubgradient_mem_subdifferential {C : Type*} (Cset : Finset C) (n : ℕ) {p : ℝ}
    (hp12 : 1 / 2 ≤ p) (hp1 : p ≤ 1) {q : ArmCounts → ℝ} (hq : IsMarginalLikelihood n q)
    {r : ArmCounts → ℝ → ℝ} (hr : IsActionAffine n r) (qc : C → ArmCounts → ℝ)
    {rc : C → ArmCounts → ℝ → ℝ} (hrc : ∀ c ∈ Cset, IsActionAffine n (rc c))
    (Vc lam : C → ℝ) :
    bellmanSubgradient Cset n p q r qc rc Vc lam ∈
      TauCeti.subdifferential (dotProductBilinear Cset)
        (fun l ↦ (cmdpLagrangian Cset n p q r qc rc Vc l : EReal)) lam :=
  (TauCeti.mem_subdifferential_coe_iff (dotProductBilinear Cset)
    (cmdpLagrangian Cset n p q r qc rc Vc)).mpr
    (bellmanSubgradient_ineq Cset n hp12 hp1 hq hr qc hrc Vc lam)

/-! ### 4. Algorithm 1 Finite Termination, Optimality Gap, and Uniqueness -/

/-- The discrete candidate policy pool `Set.univ : Set (DiscreteCandidatePolicy n)` is finite. -/
theorem finite_discreteCandidatePolicy (n : ℕ) :
    (Set.univ : Set (DiscreteCandidatePolicy n)).Finite :=
  Set.toFinite _

/-- The cardinality of the discrete candidate policy pool equals $3^{|\mathcal{X}|}$. -/
theorem ncard_univ_discreteCandidatePolicy (n : ℕ) :
    (Set.univ : Set (DiscreteCandidatePolicy n)).ncard = 3 ^ numStates n := by
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_coe, numStates_def]

/-- Kelley's cutting-plane affine lower model generated by `bellmanSubgradient` at `lam₀` equals
`policyLagEval` for `discreteBellmanPolicy` at `lam₀`. -/
theorem kelleyCut_eq_policyLagEval {C : Type*} (Cset : Finset C) (n : ℕ) {p : ℝ}
    (hp12 : 1 / 2 ≤ p) (hp1 : p ≤ 1) {q : ArmCounts → ℝ} (hq : IsMarginalLikelihood n q)
    {r : ArmCounts → ℝ → ℝ} (hr : IsActionAffine n r) (qc : C → ArmCounts → ℝ)
    {rc : C → ArmCounts → ℝ → ℝ} (hrc : ∀ c ∈ Cset, IsActionAffine n (rc c))
    (Vc lam₀ lam : C → ℝ) :
    cmdpLagrangian Cset n p q r qc rc Vc lam₀ +
        dotProductBilinear Cset (lam - lam₀)
          (bellmanSubgradient Cset n p q r qc rc Vc lam₀) =
      policyLagEval Cset n p q r qc rc Vc
        (discreteBellmanPolicy Cset n p q r qc rc Vc lam₀) lam := by
  classical
  let σ₀ := discreteBellmanPolicy Cset n p q r qc rc Vc lam₀
  have hcongr : ∀ rew', expectedTotalReward n q rew'
      (bellmanLagrangianPolicy Cset n p q r qc rc Vc lam₀) =
      expectedTotalReward n q rew' (toMarkovPolicy n p σ₀) := fun rew' ↦
    (expectedTotalReward_congr_stateSpace n q rew'
      (fun _ hx ↦ toMarkovPolicy_discreteBellmanPolicy Cset n p q r qc rc Vc lam₀ hx)).symm
  rw [← expectedTotalReward_bellmanLagrangianPolicy_eq Cset n hp12 hp1 hq hr qc hrc Vc lam₀,
    hcongr _, expectedTotalReward_lagrangianStepReward Cset n hq,
    policyLagEval_eq_affine Cset n p hq]
  rw [dotProductBilinear_apply]
  have hsub : ∑ c ∈ Cset, (lam - lam₀) c * bellmanSubgradient Cset n p q r qc rc Vc lam₀ c =
      ∑ c ∈ Cset, (lam c - lam₀ c) * (Vc c -
        expectedTotalReward n q (transformedReward q (qc c) (rc c)) (toMarkovPolicy n p σ₀)) := by
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    rw [Pi.sub_apply, bellmanSubgradient_apply, ite_eq_left hc, hcongr _]
  rw [hsub, add_assoc, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun c _ ↦ by ring

/-- Algorithm 1 finite termination (via `Optimization.cuttingPlane_finite_termination`): any
cutting-plane iterate sequence `(x₁ t, lam t, σ t)` drawing cuts from `DiscreteCandidatePolicy n`
never repeats a cut on non-terminated iterations and terminates in at most $3^{|\mathcal{X}|}$
steps. -/
theorem cuttingPlane_cmdp_finite_termination {C : Type*} (Cset : Finset C) (n : ℕ) (p : ℝ)
    (q : ArmCounts → ℝ) (r : ArmCounts → ℝ → ℝ) (qc : C → ArmCounts → ℝ)
    (rc : C → ArmCounts → ℝ → ℝ) (Vc : C → ℝ)
    (x₁ : ℕ → ℝ) (lam : ℕ → C → ℝ) (σ : ℕ → DiscreteCandidatePolicy n) (done : ℕ → Prop)
    (hCut : ∀ s t, s < t → ¬ done s →
      policyLagEval Cset n p q r qc rc Vc (σ s) (lam t) ≤ x₁ t)
    (hStep : ∀ t, ¬ done t →
      policyLagEval Cset n p q r qc rc Vc (σ t) (lam t) =
        cmdpLagrangian Cset n p q r qc rc Vc (lam t) ∧
      x₁ t < cmdpLagrangian Cset n p q r qc rc Vc (lam t)) :
    let nonterm : Set ℕ := {t | ¬ done t}
    Set.InjOn σ nonterm ∧
      nonterm.Finite ∧
      nonterm.ncard ≤ 3 ^ numStates n ∧
      ∃ T ≤ 3 ^ numStates n, done T := by
  have h := Optimization.cuttingPlane_finite_termination (finite_discreteCandidatePolicy n)
    (fun s l ↦ policyLagEval Cset n p q r qc rc Vc s l) lam x₁ σ done hCut
    (fun t ht ↦ ⟨Set.mem_univ _, (hStep t ht).1.symm ▸ (hStep t ht).2⟩)
  simpa only [ncard_univ_discreteCandidatePolicy] using h

/-- Kelley LP gap-threshold termination for Algorithm 1 using `bellmanSubgradient` cuts and
stopping tolerance $\varepsilon_{\mathrm{tol}} \ge 0$. -/
theorem cuttingPlane_cmdp_kelley_termination {C : Type*} (Cset : Finset C) (n : ℕ) {p : ℝ}
    (hp12 : 1 / 2 ≤ p) (hp1 : p ≤ 1) {q : ArmCounts → ℝ} (hq : IsMarginalLikelihood n q)
    {r : ArmCounts → ℝ → ℝ} (hr : IsActionAffine n r) (qc : C → ArmCounts → ℝ)
    {rc : C → ArmCounts → ℝ → ℝ} (hrc : ∀ c ∈ Cset, IsActionAffine n (rc c)) (Vc : C → ℝ)
    {ε_tol : ℝ} (hε : 0 ≤ ε_tol) (x₁ fStar : ℕ → ℝ) (lam : ℕ → C → ℝ) (done : ℕ → Prop)
    (hfStar : ∀ t, ¬ done t → fStar t ≤ cmdpLagrangian Cset n p q r qc rc Vc (lam t))
    (hCut : ∀ s t, s < t → ¬ done s →
      cmdpLagrangian Cset n p q r qc rc Vc (lam s) +
        dotProductBilinear Cset (lam t - lam s)
          (bellmanSubgradient Cset n p q r qc rc Vc (lam s)) ≤ x₁ t)
    (hGap : ∀ t, ¬ done t → ε_tol < fStar t - x₁ t) :
    let σ : ℕ → DiscreteCandidatePolicy n :=
      fun t ↦ discreteBellmanPolicy Cset n p q r qc rc Vc (lam t)
    let nonterm : Set ℕ := {t | ¬ done t}
    Set.InjOn σ nonterm ∧
      nonterm.Finite ∧
      nonterm.ncard ≤ 3 ^ numStates n ∧
      ∃ T ≤ 3 ^ numStates n, done T := by
  refine cuttingPlane_cmdp_finite_termination Cset n p q r qc rc Vc x₁ lam
    (fun t ↦ discreteBellmanPolicy Cset n p q r qc rc Vc (lam t)) done ?_ ?_
  · intro s t hst hs
    rw [← kelleyCut_eq_policyLagEval Cset n hp12 hp1 hq hr qc hrc Vc (lam s) (lam t)]
    exact hCut s t hst hs
  · intro t ht
    refine ⟨?_, ?_⟩
    · rw [policyLagEval_def, expectedTotalReward_congr_stateSpace n q _
        (fun _ hx ↦ toMarkovPolicy_discreteBellmanPolicy Cset n p q r qc rc Vc (lam t) hx),
        expectedTotalReward_bellmanLagrangianPolicy_eq Cset n hp12 hp1 hq hr qc hrc Vc (lam t)]
    · linarith [hε, hGap t ht, hfStar t ht]

/-- Relative optimality gap $(V - \hat{V}) / V$ of a candidate policy reward $\hat{V}$ with
respect to the optimal CMDP value $V$. -/
noncomputable def relativeOptimalityGap (V Vhat : ℝ) : ℝ := (V - Vhat) / V

theorem relativeOptimalityGap_def (V Vhat : ℝ) :
    relativeOptimalityGap V Vhat = (V - Vhat) / V := by rfl

/-- Any feasible policy $\hat{\pi}$ has nonnegative `relativeOptimalityGap` when $V > 0$. -/
theorem relativeOptimalityGap_nonneg {C : Type*} (Cset : Finset C) (n : ℕ) {p : ℝ} (hp1 : p ≤ 1)
    {q : ArmCounts → ℝ} (hq : IsMarginalLikelihood n q) {r : ArmCounts → ℝ → ℝ}
    (hr : IsActionAffine n r) {qc : C → ArmCounts → ℝ} {rc : C → ArmCounts → ℝ → ℝ}
    {Vc : C → ℝ} {πHat : MarkovPolicy} (hV : 0 < cmdpOptimalValue Cset n p q r qc rc Vc)
    (hfeas : IsFeasibleCMDP Cset n p qc rc Vc πHat) :
    0 ≤ relativeOptimalityGap (cmdpOptimalValue Cset n p q r qc rc Vc)
      (expectedTotalReward n q r πHat) := by
  have hbdd : BddAbove (expectedTotalReward n q r ''
      {π : MarkovPolicy | IsFeasibleCMDP Cset n p qc rc Vc π}) :=
    (expectedTotalReward_bddAbove_of_isActionAffine n hp1 hq hr).mono
      (Set.image_mono fun _ h ↦ ((isFeasibleCMDP_def ..).mp h).1)
  have hle : expectedTotalReward n q r πHat ≤ cmdpOptimalValue Cset n p q r qc rc Vc := by
    rw [cmdpOptimalValue_def]
    exact le_csSup hbdd ⟨πHat, hfeas, rfl⟩
  rw [relativeOptimalityGap_def]
  exact div_nonneg (sub_nonneg.mpr hle) hV.le

/-- Upper bound on `relativeOptimalityGap` from any dual multiplier $\boldsymbol{\lambda} \ge
\boldsymbol{0}$ when $V > 0$ and $\hat{\pi}$ is feasible. -/
theorem relativeOptimalityGap_le_of_dual_bound {C : Type*} (Cset : Finset C) (n : ℕ) {p : ℝ}
    (hp1 : p ≤ 1) {q : ArmCounts → ℝ} (hq : IsMarginalLikelihood n q)
    {r : ArmCounts → ℝ → ℝ} (hr : IsActionAffine n r) {qc : C → ArmCounts → ℝ}
    (habs : ∀ c ∈ Cset, ∀ x ∈ stateSpace n, q x = 0 → qc c x = 0)
    {rc : C → ArmCounts → ℝ → ℝ} (hrc : ∀ c ∈ Cset, IsActionAffine n (rc c))
    {Vc lam : C → ℝ} {πHat : MarkovPolicy}
    (hV : 0 < cmdpOptimalValue Cset n p q r qc rc Vc) (hlam : ∀ c ∈ Cset, 0 ≤ lam c)
    (hfeas : IsFeasibleCMDP Cset n p qc rc Vc πHat)
    {ε : ℝ} (hgap : cmdpLagrangian Cset n p q r qc rc Vc lam - expectedTotalReward n q r πHat ≤ ε) :
    relativeOptimalityGap (cmdpOptimalValue Cset n p q r qc rc Vc)
        (expectedTotalReward n q r πHat) ≤
      ε / cmdpOptimalValue Cset n p q r qc rc Vc := by
  have hweak := cmdpOptimalValue_le_cmdpLagrangian Cset n hp1 hq hr habs hrc Vc hlam ⟨πHat, hfeas⟩
  rw [relativeOptimalityGap_def]
  exact div_le_div_of_nonneg_right (by linarith) hV.le

private lemma eq_of_bellmanQVal_eq_max {n t : ℕ} (_ht : t < n) (q : ArmCounts → ℝ)
    {rew : ArmCounts → ℝ → ℝ} (hrew : IsActionAffine n rew) {p : ℝ} (x : ArmCounts) {δ : ℝ}
    (hδ1 : 1 - p ≤ δ) (hδ2 : δ ≤ p)
    (hdiff : bellmanQVal n q rew p t x p - bellmanQVal n q rew p t x (1 - p) ≠ 0)
    (heq : bellmanQVal n q rew p t x δ =
      max (bellmanQVal n q rew p t x p) (bellmanQVal n q rew p t x (1 - p))) :
    δ = if bellmanQVal n q rew p t x (1 - p) < bellmanQVal n q rew p t x p then p else 1 - p := by
  have hp12 : 1 / 2 < p := by
    by_contra hle
    have hp : p = 1 / 2 := by linarith
    have h0 : bellmanQVal n q rew p t x p - bellmanQVal n q rew p t x (1 - p) = 0 := by
      rw [show 1 - p = p by linarith, sub_self]
    exact hdiff h0
  have hpos : 0 < 2 * p - 1 := by linarith
  let α := (δ - (1 - p)) / (2 * p - 1)
  have hα0 : 0 ≤ α := div_nonneg (by linarith) hpos.le
  have h1α0 : 0 ≤ 1 - α := by dsimp [α]; rw [sub_nonneg, div_le_one hpos]; linarith
  have hcombo : α * p + (1 - α) * (1 - p) = δ := by
    dsimp [α]
    have hne : 2 * p - 1 ≠ 0 := hpos.ne'
    rw [show ((δ - (1 - p)) / (2 * p - 1)) * p +
        (1 - (δ - (1 - p)) / (2 * p - 1)) * (1 - p) =
        (δ - (1 - p)) * (2 * p - 1) / (2 * p - 1) + (1 - p) by ring]
    rw [mul_div_cancel_right₀ _ hne]; ring
  have hcc := bellmanQVal_convex_combo q hrew p t x α p (1 - p)
  rw [hcombo] at hcc
  rcases lt_trichotomy (bellmanQVal n q rew p t x (1 - p)) (bellmanQVal n q rew p t x p) with
      hDP | hEq | hPD
  · rw [ite_eq_left hDP]; rw [max_eq_left hDP.le, hcc] at heq
    have hmul : (1 - α) * (bellmanQVal n q rew p t x p - bellmanQVal n q rew p t x (1 - p)) = 0 :=
      by linarith
    rcases mul_eq_zero.mp hmul with h1α | hzero
    · have hα1 : α = 1 := by linarith
      dsimp [α] at hα1; rw [div_eq_one_iff_eq hpos.ne'] at hα1; linarith
    · exact absurd hzero hdiff
  · exact absurd (sub_eq_zero.mpr hEq.symm) hdiff
  · rw [ite_eq_right (not_lt.mpr hPD.le)]; rw [max_eq_right hPD.le, hcc] at heq
    have hmul : α * (bellmanQVal n q rew p t x (1 - p) - bellmanQVal n q rew p t x p) = 0 :=
      by linarith
    rcases mul_eq_zero.mp hmul with hα | hzero
    · dsimp [α] at hα; rw [div_eq_zero_iff] at hα
      rcases hα with h0 | h0
      · linarith
      · exact absurd h0 hpos.ne'
    · exact absurd (sub_eq_zero.mpr (sub_eq_zero.mp hzero).symm) hdiff

/-- Tie-free uniqueness criterion for Theorem 8: if $(\boldsymbol{\lambda}, \hat{\pi})$
satisfies KKT and primal feasibility and `bellmanQDiff` is strictly nonzero on every non-terminal
state $\boldsymbol{x} \in \mathcal{X}_{<n}$, then every optimal CMDP policy $\pi'$ agrees with
$\hat{\pi}$ on every positive-occupancy reachable state. -/
theorem unique_optimal_of_kkt_strictBellman {C : Type*} {Cset : Finset C} {n : ℕ} {p : ℝ}
    (hp1 : p ≤ 1) {q : ArmCounts → ℝ} (hq : IsMarginalLikelihood n q)
    {r : ArmCounts → ℝ → ℝ} (hr : IsActionAffine n r)
    {qc : C → ArmCounts → ℝ} (habs : ∀ c ∈ Cset, ∀ x ∈ stateSpace n, q x = 0 → qc c x = 0)
    {rc : C → ArmCounts → ℝ → ℝ} (hrc : ∀ c ∈ Cset, IsActionAffine n (rc c))
    {Vc lam : C → ℝ} {πHat : MarkovPolicy}
    (hlam : ∀ c ∈ Cset, 0 ≤ lam c) (hfeas : IsFeasibleCMDP Cset n p qc rc Vc πHat)
    (hmax : expectedTotalReward n q (lagrangianStepReward Cset n q r qc rc Vc lam) πHat =
      cmdpLagrangian Cset n p q r qc rc Vc lam)
    (hkkt : ∑ c ∈ Cset, lam c *
      (Vc c - expectedTotalReward n q (transformedReward q (qc c) (rc c)) πHat) = 0)
    (hstrict : ∀ x ∈ nonTerminalStateSpace n,
      bellmanQDiff Cset n p q r qc rc Vc lam x ≠ 0) :
    ∀ π' : MarkovPolicy, IsOptimalCMDP Cset n p q r qc rc Vc π' →
      ∀ x ∈ nonTerminalStateSpace n,
        0 < pathWeight πHat x.totalAllocations x * q x → π' x = πHat x := by
  intro π' hopt'
  have hoptHat := isOptimalCMDP_of_kkt Cset n hp1 hq hr habs hrc hlam hfeas hmax hkkt
  have hπHat_adm := (isFeasibleCMDP_def ..).mp hfeas |>.1
  have hhp12 : 1 / 2 ≤ p := by
    have h0 := (isAdmissiblePolicy_iff p πHat |>.mp hπHat_adm) initialCounts
    linarith
  have hπ'_feas := (isOptimalCMDP_def ..).mp hopt' |>.1
  have hπ'_def := (isFeasibleCMDP_def ..).mp hπ'_feas
  have hrew_eq : expectedTotalReward n q r π' = expectedTotalReward n q r πHat :=
    le_antisymm (((isOptimalCMDP_def ..).mp hoptHat).2 π' hπ'_feas)
      (((isOptimalCMDP_def ..).mp hopt').2 πHat hfeas)
  let rew := lagrangianStepReward Cset n q r qc rc Vc lam
  have hrew : IsActionAffine n rew := isActionAffine_lagrangianStepReward Cset n q hr qc hrc Vc lam
  have hmax' : expectedTotalReward n q rew π' = cmdpLagrangian Cset n p q r qc rc Vc lam := by
    have hbdd := expectedTotalReward_bddAbove_of_isActionAffine n hp1 hq hrew
    have hle : expectedTotalReward n q rew π' ≤ cmdpLagrangian Cset n p q r qc rc Vc lam := by
      rw [cmdpLagrangian_def]; exact le_csSup hbdd ⟨π', hπ'_def.1, rfl⟩
    have hpen : 0 ≤ ∑ c ∈ Cset, lam c *
        (Vc c - expectedTotalReward n q (transformedReward q (qc c) (rc c)) π') := by
      refine Finset.sum_nonneg fun c hc ↦ mul_nonneg (hlam c hc) ?_
      rw [← expectedTotalReward_eq_transformedReward (isMarginalLikelihood_def n q |>.mp hq).2.1
        (habs c hc) (rc c) π']
      linarith [hπ'_def.2 c hc]
    have hge : cmdpLagrangian Cset n p q r qc rc Vc lam ≤ expectedTotalReward n q rew π' := by
      rw [← hmax, expectedTotalReward_lagrangianStepReward Cset n hq, hkkt, add_zero, ← hrew_eq,
        expectedTotalReward_lagrangianStepReward Cset n hq]
      linarith
    exact le_antisymm hle hge
  have hbell := (bellmanValue_eq_sSup_expectedTotalReward n hhp12 hp1 hq hrew).1
  rw [← cmdpLagrangian_def] at hbell
  have hv0Hat : policyValueToGo n q rew πHat 0 initialCounts =
      bellmanValue n q rew p 0 initialCounts := by
    rw [← expectedTotalReward_eq_policyValueToGo n hq rew πHat, hmax, hbell]
  have hv0' : policyValueToGo n q rew π' 0 initialCounts =
      bellmanValue n q rew p 0 initialCounts := by
    rw [← expectedTotalReward_eq_policyValueToGo n hq rew π', hmax', hbell]
  have hstep : ∀ {t : ℕ} (ht : t < n) {x : ArmCounts} (hx : x ∈ stateSpaceAt t)
      {π : MarkovPolicy} (hπ : IsAdmissiblePolicy p π)
      (hval : policyValueToGo n q rew π t x = bellmanValue n q rew p t x),
      (π x = if bellmanQVal n q rew p t x (1 - p) < bellmanQVal n q rew p t x p then p
        else 1 - p) ∧
      ∀ xNext ∈ stateSpaceAt (t + 1),
        0 < marginalPredictiveTransition q xNext x (π x) →
          policyValueToGo n q rew π (t + 1) xNext = bellmanValue n q rew p (t + 1) xNext := by
    intro t ht x hx π hπ hval
    have htot : x.totalAllocations = t := ArmCounts.totalAllocations_eq_of_mem_stateSpaceAt hx
    have hxnt : x ∈ nonTerminalStateSpace n := by
      rw [mem_nonTerminalStateSpace]; rcases mem_stateSpaceAt.mp hx with ⟨h1, h2, h3⟩
      exact ⟨h1, h2, by omega⟩
    have hπx := (isAdmissiblePolicy_iff p π |>.mp hπ) x
    have h01 : π x ∈ Set.Icc (0 : ℝ) 1 := ⟨hπ.nonneg hp1 x, hπ.le_one hp1 x⟩
    have hle_next : ∀ xNext ∈ stateSpaceAt (t + 1),
        policyValueToGo n q rew π (t + 1) xNext ≤ bellmanValue n q rew p (t + 1) xNext :=
      fun xNext hxNext ↦ by
        have h := policyValueToGo_le_bellmanValue hp1 hq hrew hπ (n - (t + 1)) (by omega) xNext
        rw [show n - (n - (t + 1)) = t + 1 by omega] at h
        exact h hxNext
    have h1 : policyValueToGo n q rew π t x ≤ bellmanQVal n q rew p t x (π x) := by
      rw [policyValueToGo_of_lt ht, bellmanQVal_def, ite_eq_left ht]
      refine add_le_add_right (Finset.sum_le_sum fun xNext hxNext ↦ ?_) _
      exact mul_le_mul_of_nonneg_left (hle_next xNext hxNext)
        (marginalPredictiveTransition_nonneg hq hxnt xNext h01)
    have h2 : bellmanQVal n q rew p t x (π x) ≤ bellmanValue n q rew p t x :=
      bellmanQVal_le_bellmanValue_of_mem ht q hrew hπx.1 hπx.2
    have hqeq : bellmanQVal n q rew p t x (π x) =
        max (bellmanQVal n q rew p t x p) (bellmanQVal n q rew p t x (1 - p)) := by
      rw [← bellmanValue_of_lt ht]; linarith
    have hdiff : bellmanQVal n q rew p t x p - bellmanQVal n q rew p t x (1 - p) ≠ 0 := by
      have hs := hstrict x hxnt
      rwa [bellmanQDiff_def, bellmanQValDiff_def, htot] at hs
    refine ⟨eq_of_bellmanQVal_eq_max ht q hrew x hπx.1 hπx.2 hdiff hqeq, fun xNext hxNext hpos ↦ ?_⟩
    have hsum0 : ∑ y ∈ stateSpaceAt (t + 1),
        marginalPredictiveTransition q y x (π x) *
          (bellmanValue n q rew p (t + 1) y - policyValueToGo n q rew π (t + 1) y) = 0 := by
      have heq1 : policyValueToGo n q rew π t x = bellmanQVal n q rew p t x (π x) := by linarith
      rw [policyValueToGo_of_lt ht, bellmanQVal_def, ite_eq_left ht] at heq1
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      linarith
    have hnonneg : ∀ y ∈ stateSpaceAt (t + 1),
        0 ≤ marginalPredictiveTransition q y x (π x) *
          (bellmanValue n q rew p (t + 1) y - policyValueToGo n q rew π (t + 1) y) := fun y hy ↦
      mul_nonneg (marginalPredictiveTransition_nonneg hq hxnt y h01)
        (sub_nonneg.mpr (hle_next y hy))
    have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0 xNext hxNext
    rcases mul_eq_zero.mp hterm0 with h0 | h0
    · exact absurd h0 hpos.ne'
    · linarith
  have hind : ∀ t ≤ n, ∀ x ∈ stateSpaceAt t,
      pathWeight π' t x * q x = pathWeight πHat t x * q x ∧
      (0 < pathWeight πHat t x * q x →
        policyValueToGo n q rew πHat t x = bellmanValue n q rew p t x ∧
        policyValueToGo n q rew π' t x = bellmanValue n q rew p t x) := by
    intro t ht
    induction t with
    | zero =>
      intro x hx
      rw [stateSpaceAt_zero, Finset.mem_singleton] at hx; subst hx
      refine ⟨by simp [pathWeight_zero], fun _ ↦ ⟨hv0Hat, hv0'⟩⟩
    | succ t ih =>
      have htlt : t < n := by omega
      have hact : ∀ x ∈ stateSpaceAt t, 0 < pathWeight πHat t x * q x → π' x = πHat x :=
        fun x hx hpos ↦ by
          have ⟨hHat, h'⟩ := (ih (by omega) x hx).2 hpos
          rw [(hstep htlt hx hπ'_def.1 h').1, (hstep htlt hx hπHat_adm hHat).1]
      intro y hy
      have hocc : pathWeight π' (t + 1) y * q y = pathWeight πHat (t + 1) y * q y := by
        rw [← sum_pathWeight_mul_marginalPredictiveTransition hq htlt π' y,
          ← sum_pathWeight_mul_marginalPredictiveTransition hq htlt πHat y]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hxs : x ∈ stateSpace n := by
          rw [mem_stateSpace]; rcases mem_stateSpaceAt.mp hx with ⟨h1, h2, h3⟩
          exact ⟨h1, h2, by omega⟩
        have hw0 : 0 ≤ pathWeight πHat t x * q x :=
          mul_nonneg (pathWeight_nonneg hp1 hπHat_adm t x)
            ((isMarginalLikelihood_def n q |>.mp hq).2.1 x hxs)
        rw [(ih (by omega) x hx).1]
        rcases eq_or_lt_of_le hw0 with h0 | hpos
        · rw [← h0, zero_mul, zero_mul]
        · rw [hact x hx hpos]
      refine ⟨hocc, fun hpos ↦ ?_⟩
      rw [← sum_pathWeight_mul_marginalPredictiveTransition hq htlt πHat y] at hpos
      have hex : ∃ x ∈ stateSpaceAt t,
          0 < pathWeight πHat t x * q x * marginalPredictiveTransition q y x (πHat x) := by
        by_contra hnone
        push Not at hnone
        exact not_le_of_gt hpos (Finset.sum_nonpos hnone)
      rcases hex with ⟨x, hx, hterm_pos⟩
      have hxnt : x ∈ nonTerminalStateSpace n := by
        rw [mem_nonTerminalStateSpace]; rcases mem_stateSpaceAt.mp hx with ⟨h1, h2, h3⟩
        exact ⟨h1, h2, by omega⟩
      have hxs := mem_stateSpace_of_mem_nonTerminalStateSpace hxnt
      have hw0 : 0 ≤ pathWeight πHat t x * q x :=
        mul_nonneg (pathWeight_nonneg hp1 hπHat_adm t x)
          ((isMarginalLikelihood_def n q |>.mp hq).2.1 x hxs)
      have hm0 : 0 ≤ marginalPredictiveTransition q y x (πHat x) :=
        marginalPredictiveTransition_nonneg hq hxnt y
          ⟨hπHat_adm.nonneg hp1 x, hπHat_adm.le_one hp1 x⟩
      have hw_pos : 0 < pathWeight πHat t x * q x := by
        by_contra hle
        have h0 : pathWeight πHat t x * q x = 0 := le_antisymm (not_lt.mp hle) hw0
        rw [h0, zero_mul] at hterm_pos; exact lt_irrefl _ hterm_pos
      have hm_pos : 0 < marginalPredictiveTransition q y x (πHat x) := by
        by_contra hle
        have h0 : marginalPredictiveTransition q y x (πHat x) = 0 := le_antisymm (not_lt.mp hle) hm0
        rw [h0, mul_zero] at hterm_pos; exact lt_irrefl _ hterm_pos
      have ⟨hHat, h'⟩ := (ih (by omega) x hx).2 hw_pos
      have hpeq := hact x hx hw_pos
      exact ⟨(hstep htlt hx hπHat_adm hHat).2 y hy hm_pos,
        (hstep htlt hx hπ'_def.1 h').2 y hy (hpeq ▸ hm_pos)⟩
  intro x hx hpos
  have hxlt : x.totalAllocations < n := by
    rw [ArmCounts.totalAllocations_def]; exact (mem_nonTerminalStateSpace.mp hx).2.2
  have hxat : x ∈ stateSpaceAt x.totalAllocations :=
    mem_stateSpaceAt_totalAllocations (mem_stateSpace_of_mem_nonTerminalStateSpace hx)
  have ⟨hHat, h'⟩ := (hind x.totalAllocations hxlt.le x hxat).2 hpos
  rw [(hstep hxlt hxat hπ'_def.1 h').1, (hstep hxlt hxat hπHat_adm hHat).1]

/-- Literal uniqueness erratum counterexample (line 610): at $n = 1, p = 1$ with the uniform
Beta prior `uniformBetaPrior`, `(lam = 0, πHat ≡ 1)` satisfies KKT, primal feasibility, and
`πHat x ∈ {1 - p, p}` everywhere, yet `π' ≡ 0` is also optimal and differs from `πHat` at the
positive-occupancy initial state. -/
theorem kkt_extremal_values_not_unique_counterexample :
    let Cset : Finset Unit := {()}
    let prior := uniformBetaPrior
    let q : ArmCounts → ℝ := betaBinomialMarginalLikelihood prior
    let r : ArmCounts → ℝ → ℝ := posteriorMeanReward 1 prior
    let qc : Unit → ArmCounts → ℝ := fun _ ↦ q
    let rc : Unit → ArmCounts → ℝ → ℝ := fun _ ↦ r
    let Vc : Unit → ℝ := fun _ ↦ 1 / 2
    let lam : Unit → ℝ := fun _ ↦ 0
    let πHat : MarkovPolicy := fun _ ↦ 1
    let π' : MarkovPolicy := fun _ ↦ 0
    IsMarginalLikelihood 1 q ∧
      IsActionAffine 1 r ∧
      (∀ c ∈ Cset, IsActionAffine 1 (rc c)) ∧
      (∀ c, 0 ≤ lam c) ∧
      IsFeasibleCMDP Cset 1 1 qc rc Vc πHat ∧
      expectedTotalReward 1 q (lagrangianStepReward Cset 1 q r qc rc Vc lam) πHat =
        cmdpLagrangian Cset 1 1 q r qc rc Vc lam ∧
      (∑ c ∈ Cset, lam c *
        (Vc c - expectedTotalReward 1 q (transformedReward q (qc c) (rc c)) πHat) = 0) ∧
      (∀ x, πHat x ∈ ({1 - (1 : ℝ), 1} : Set ℝ)) ∧
      IsOptimalCMDP Cset 1 1 q r qc rc Vc πHat ∧
      IsOptimalCMDP Cset 1 1 q r qc rc Vc π' ∧
      initialCounts ∈ nonTerminalStateSpace 1 ∧
      0 < pathWeight πHat initialCounts.totalAllocations initialCounts * q initialCounts ∧
      π' initialCounts ≠ πHat initialCounts := by
  intro Cset prior q r qc rc Vc lam πHat π'
  have hprior := isPosBetaPrior_uniformBetaPrior
  have hq := isMarginalLikelihood_betaBinomialMarginalLikelihood hprior 1
  have hq0 : q initialCounts = 1 := (isMarginalLikelihood_def 1 q |>.mp hq).1
  have hr := isActionAffine_posteriorMeanReward 1 prior
  have hrew : ∀ π, expectedTotalReward 1 q r π = 1 / 2 := fun π ↦ by
    rw [expectedTotalReward_one_init q hq0 (fun x hx ↦ by
      ext δ; exact posteriorMeanReward_of_mem_stateSpaceAt_self prior hx δ)]
    simp [r, posteriorMeanReward_of_lt prior (by simp : initialCounts.totalAllocations < 1),
      posteriorSuccessProb_def, prior, uniformBetaPrior_s0, uniformBetaPrior_f0]
    ring
  have hfeas : ∀ π, IsAdmissiblePolicy 1 π → IsFeasibleCMDP Cset 1 1 qc rc Vc π := fun π hπ ↦
    (isFeasibleCMDP_def ..).mpr ⟨hπ, fun c hc ↦ by
      rw [Finset.mem_singleton] at hc; subst hc; dsimp [qc, rc, Vc]; rw [hrew]⟩
  have hopt : ∀ π, IsAdmissiblePolicy 1 π → IsOptimalCMDP Cset 1 1 q r qc rc Vc π := fun π hπ ↦
    (isOptimalCMDP_def ..).mpr ⟨hfeas π hπ, fun π₂ _ ↦ by rw [hrew, hrew]⟩
  have hL0 : ∀ π,
      expectedTotalReward 1 q (lagrangianStepReward Cset 1 q r qc rc Vc lam) π = 1 / 2 :=
    fun π ↦ by rw [expectedTotalReward_lagrangianStepReward Cset 1 hq, hrew]; simp [lam]
  have hLval : cmdpLagrangian Cset 1 1 q r qc rc Vc lam = 1 / 2 := by
    rw [cmdpLagrangian_def]
    have hgt : IsGreatest
        (expectedTotalReward 1 q (lagrangianStepReward Cset 1 q r qc rc Vc lam) ''
          {π : MarkovPolicy | IsAdmissiblePolicy 1 π}) (1 / 2) :=
      ⟨⟨πHat, (isAdmissiblePolicy_iff 1 _).mpr fun _ ↦ by norm_num, hL0 _⟩,
        by rintro _ ⟨π, _, rfl⟩; rw [hL0]⟩
    exact hgt.csSup_eq
  have hHat_adm : IsAdmissiblePolicy 1 πHat :=
    (isAdmissiblePolicy_iff 1 _).mpr fun _ ↦ by norm_num
  have h'_adm : IsAdmissiblePolicy 1 π' :=
    (isAdmissiblePolicy_iff 1 _).mpr fun _ ↦ by norm_num
  refine ⟨hq, hr, fun _ _ ↦ hr, fun _ ↦ le_rfl, hfeas πHat hHat_adm, by rw [hL0, hLval],
    by simp [Cset, lam], fun _ ↦ by simp [πHat], hopt πHat hHat_adm, hopt π' h'_adm,
    by simp [mem_nonTerminalStateSpace], by simp [pathWeight_zero, hq0],
    by simp [π', πHat]⟩

/-- Algorithm 1 stopping erratum counterexample (`CMDP_for_RA_binary_arxiv.tex`, lines 623, 627,
629–631): Algorithm 1 assumes $V > 0$, enforcing $x_1 \ge 0$ in the master LP and aborting with
$f^* = -\infty$ whenever $L(\boldsymbol{\lambda}^*) \le 0$. In this feasible $n = 1, p = 1$ CMDP
with $V = -1/2 < 0$, $L(0) = 1/2 > 0$, every dual minimizer satisfies $L(\boldsymbol{\lambda}^*)
= V = -1/2 \le 0$, and the exact Kelley iterate $\lambda_1 = 1/2$ already gives
$L(1/2) = 0 \le 0$. -/
theorem cuttingPlane_nonpositive_optimalValue_erratum_counterexample :
    let Cset : Finset Unit := {()}
    let q : ArmCounts → ℝ := uniformMarginal1
    let r : ArmCounts → ℝ → ℝ := fun x δ ↦ if x = initialCounts then δ - 1 / 2 else 0
    let qc : Unit → ArmCounts → ℝ := fun _ ↦ q
    let rc : Unit → ArmCounts → ℝ → ℝ := fun _ x δ ↦ if x = initialCounts then δ else 0
    let Vc : Unit → ℝ := fun _ ↦ 0
    IsMarginalLikelihood 1 q ∧
      IsActionAffine 1 r ∧
      (∀ c ∈ Cset, ∀ x ∈ stateSpace 1, q x = 0 → qc c x = 0) ∧
      (∀ c ∈ Cset, IsActionAffine 1 (rc c)) ∧
      (∃ π, IsFeasibleCMDP Cset 1 1 qc rc Vc π) ∧
      cmdpOptimalValue Cset 1 1 q r qc rc Vc = -(1 / 2) ∧
      0 < cmdpLagrangian Cset 1 1 q r qc rc Vc (fun _ ↦ 0) ∧
      cmdpLagrangian Cset 1 1 q r qc rc Vc (fun _ ↦ 1 / 2) ≤ 0 ∧
      (∀ lamStar : Unit → ℝ,
        IsMinOn (cmdpLagrangian Cset 1 1 q r qc rc Vc) {l | ∀ c ∈ Cset, 0 ≤ l c} lamStar →
        cmdpLagrangian Cset 1 1 q r qc rc Vc lamStar ≤ 0) := by
  intro Cset q r qc rc Vc
  have hq : IsMarginalLikelihood 1 q := isMarginalLikelihood_uniformMarginal1
  have hq0 : q initialCounts = 1 := (isMarginalLikelihood_def 1 q |>.mp hq).1
  have hqpos : ∀ x, 0 < q x := fun x ↦ by
    dsimp [q]; rw [uniformMarginal1_def]; split_ifs <;> norm_num
  have hx1_ne : ∀ x ∈ stateSpaceAt 1, x ≠ initialCounts := fun x hx h ↦ by
    have := (mem_stateSpaceAt.mp (h ▸ hx)).2.2; simp at this
  have hr : IsActionAffine 1 r := by
    rw [isActionAffine_def]
    refine ⟨fun x ↦ ?_, fun x hx _ _ ↦ by simp [r, hx1_ne x hx]⟩
    by_cases hx0 : x = initialCounts
    · exact ⟨1, -(1 / 2), fun δ ↦ by simp [r, hx0]; ring⟩
    · exact ⟨0, 0, fun δ ↦ by simp [r, hx0]⟩
  have hrc : ∀ c ∈ Cset, IsActionAffine 1 (rc c) := fun _ _ ↦ by
    rw [isActionAffine_def]
    refine ⟨fun x ↦ ?_, fun x hx _ _ ↦ by simp [rc, hx1_ne x hx]⟩
    by_cases hx0 : x = initialCounts
    · exact ⟨1, 0, fun δ ↦ by simp [rc, hx0]⟩
    · exact ⟨0, 0, fun δ ↦ by simp [rc, hx0]⟩
  have hrew : ∀ π, expectedTotalReward 1 q r π = π initialCounts - 1 / 2 := fun π ↦ by
    rw [expectedTotalReward_one_init q hq0 (fun x hx ↦ by ext δ; simp [r, hx1_ne x hx])]
    simp [r]
  have hcons : ∀ π, expectedTotalReward 1 (qc ()) (rc ()) π = π initialCounts := fun π ↦ by
    rw [expectedTotalReward_one_init q hq0 (fun x hx ↦ by ext δ; simp [rc, hx1_ne x hx])]
    simp [rc]
  have hfeas0 : IsFeasibleCMDP Cset 1 1 qc rc Vc (fun _ ↦ 0) :=
    (isFeasibleCMDP_def ..).mpr ⟨(isAdmissiblePolicy_iff 1 _).mpr fun _ ↦ by norm_num,
      fun c hc ↦ by rw [Finset.mem_singleton] at hc; subst hc; rw [hcons]⟩
  have hV : cmdpOptimalValue Cset 1 1 q r qc rc Vc = -(1 / 2) := by
    rw [cmdpOptimalValue_def]
    have hgt : IsGreatest
        (expectedTotalReward 1 q r '' {π : MarkovPolicy | IsFeasibleCMDP Cset 1 1 qc rc Vc π})
        (-(1 / 2)) := by
      refine ⟨⟨fun _ ↦ 0, hfeas0, by rw [hrew]; norm_num⟩, ?_⟩
      rintro _ ⟨π, hπ, rfl⟩
      rw [Set.mem_ofPred_eq, isFeasibleCMDP_def] at hπ
      have hnonneg : 0 ≤ π initialCounts := hπ.1.nonneg le_rfl initialCounts
      have hle0 : π initialCounts ≤ 0 := by simpa [hcons, Vc] using hπ.2 () (by simp [Cset])
      rw [hrew]; linarith
    exact hgt.csSup_eq
  have htr : transformedReward q (qc ()) (rc ()) = rc () := by
    ext x δ; rw [transformedReward_of_pos _ (hqpos x)]; dsimp [qc]
    exact mul_div_cancel_right₀ _ (ne_of_gt (hqpos x))
  have hLag : ∀ lam : Unit → ℝ, expectedTotalReward 1 q
      (lagrangianStepReward Cset 1 q r qc rc Vc lam) (fun _ ↦ 1) = 1 / 2 - lam () ∧
      ∀ π, expectedTotalReward 1 q (lagrangianStepReward Cset 1 q r qc rc Vc lam) π =
        -(1 / 2) + (1 - lam ()) * π initialCounts := fun lam ↦ by
    have hform : ∀ π, expectedTotalReward 1 q (lagrangianStepReward Cset 1 q r qc rc Vc lam) π =
        -(1 / 2) + (1 - lam ()) * π initialCounts := fun π ↦ by
      rw [expectedTotalReward_lagrangianStepReward Cset 1 hq, hrew, Finset.sum_singleton, htr,
        hcons]
      dsimp [Vc]; ring
    exact ⟨by rw [hform]; ring, hform⟩
  have hL0 : cmdpLagrangian Cset 1 1 q r qc rc Vc (fun _ ↦ 0) = 1 / 2 := by
    rw [cmdpLagrangian_def]
    have hgt : IsGreatest
        (expectedTotalReward 1 q (lagrangianStepReward Cset 1 q r qc rc Vc (fun _ ↦ 0)) ''
          {π : MarkovPolicy | IsAdmissiblePolicy 1 π}) (1 / 2) := by
      refine ⟨⟨fun _ ↦ 1, (isAdmissiblePolicy_iff 1 _).mpr fun _ ↦ by norm_num, ?_⟩, ?_⟩
      · rw [(hLag _).1]; norm_num
      · rintro _ ⟨π, hπ, rfl⟩
        rw [Set.mem_ofPred_eq, isAdmissiblePolicy_iff] at hπ
        have h01 := hπ initialCounts
        rw [(hLag _).2]; nlinarith
    exact hgt.csSup_eq
  have hLhalf : cmdpLagrangian Cset 1 1 q r qc rc Vc (fun _ ↦ 1 / 2) = 0 := by
    rw [cmdpLagrangian_def]
    have hgt : IsGreatest
        (expectedTotalReward 1 q (lagrangianStepReward Cset 1 q r qc rc Vc (fun _ ↦ 1 / 2)) ''
          {π : MarkovPolicy | IsAdmissiblePolicy 1 π}) 0 := by
      refine ⟨⟨fun _ ↦ 1, (isAdmissiblePolicy_iff 1 _).mpr fun _ ↦ by norm_num, ?_⟩, ?_⟩
      · rw [(hLag _).1]; norm_num
      · rintro _ ⟨π, hπ, rfl⟩
        rw [Set.mem_ofPred_eq, isAdmissiblePolicy_iff] at hπ
        have h01 := hπ initialCounts
        rw [(hLag _).2]; nlinarith
    exact hgt.csSup_eq
  have hLmin : ∀ lamStar : Unit → ℝ,
      IsMinOn (cmdpLagrangian Cset 1 1 q r qc rc Vc) {l | ∀ c ∈ Cset, 0 ≤ l c} lamStar →
      cmdpLagrangian Cset 1 1 q r qc rc Vc lamStar ≤ 0 := fun lamStar hmin ↦ by
    have h1 : (fun _ : Unit ↦ (1 : ℝ)) ∈ {l | ∀ c ∈ Cset, 0 ≤ l c} := fun _ _ ↦ by norm_num
    have hL1 : cmdpLagrangian Cset 1 1 q r qc rc Vc (fun _ ↦ 1) = -(1 / 2) := by
      rw [cmdpLagrangian_def]
      have hgt : IsGreatest
          (expectedTotalReward 1 q (lagrangianStepReward Cset 1 q r qc rc Vc (fun _ ↦ 1)) ''
            {π : MarkovPolicy | IsAdmissiblePolicy 1 π}) (-(1 / 2)) := by
        refine ⟨⟨fun _ ↦ 0, (isAdmissiblePolicy_iff 1 _).mpr fun _ ↦ by norm_num, ?_⟩, ?_⟩
        · rw [(hLag _).2]; ring
        · rintro _ ⟨π, hπ, rfl⟩
          rw [Set.mem_ofPred_eq, isAdmissiblePolicy_iff] at hπ
          have h01 := hπ initialCounts
          rw [(hLag _).2]; linarith [h01.1]
      exact hgt.csSup_eq
    exact (hmin h1).trans (by rw [hL1]; norm_num)
  exact ⟨hq, hr, fun _ _ x _ h0 ↦ absurd h0 (ne_of_gt (hqpos x)), hrc, ⟨_, hfeas0⟩, hV,
    by rw [hL0]; norm_num, by rw [hLhalf], hLmin⟩

/-! ### 5. Joint Non-Vacuity Witness at `n = 2, p = 3 / 4` -/

private lemma stateSpaceAt_one_eq :
    stateSpaceAt 1 = {deltaSuccess .C, deltaFailure .C, deltaSuccess .D, deltaFailure .D} := by
  ext x
  simp only [mem_stateSpaceAt, Finset.mem_insert, Finset.mem_singleton, ArmCounts.ext_iff,
    deltaSuccess_C, deltaFailure_C, deltaSuccess_D, deltaFailure_D]
  omega

private lemma nonTerminalStateSpace_two_eq :
    nonTerminalStateSpace 2 =
      {initialCounts, deltaSuccess .C, deltaFailure .C, deltaSuccess .D, deltaFailure .D} := by
  ext x
  simp only [mem_nonTerminalStateSpace, Finset.mem_insert, Finset.mem_singleton, ArmCounts.ext_iff,
    initialCounts_sC, initialCounts_sD, initialCounts_nC, initialCounts_nD,
    deltaSuccess_C, deltaFailure_C, deltaSuccess_D, deltaFailure_D]
  omega

/-- Joint non-vacuity witness at $n = 2, p = 3/4$ with $\mathrm{Beta}(1, 2)$ prior and a
nontrivial binding expected control-arm allocation constraint $V_1 = 13/24$: simultaneously
certifies primal feasibility, strict optimality ($V = 97/144 > 0$), KKT conditions at
$\lambda = 1/9$, at most $|\mathcal{C}| = 1$ randomized state (in fact $0$), Bellman recursion
equality, and tie-free uniqueness on all $5$ non-terminal states. -/
theorem joint_nonvacuity_cmdp_witness :
    let Cset : Finset Unit := {()}
    let prior : BetaPrior := ⟨fun _ ↦ 1, fun _ ↦ 2⟩
    let q : ArmCounts → ℝ := betaBinomialMarginalLikelihood prior
    let r : ArmCounts → ℝ → ℝ := posteriorMeanReward 2 prior
    let qc : Unit → ArmCounts → ℝ := fun _ ↦ q
    let rc : Unit → ArmCounts → ℝ → ℝ := fun _ x δ ↦ if x.totalAllocations < 2 then δ else 0
    let Vc : Unit → ℝ := fun _ ↦ 13 / 24
    let lam : Unit → ℝ := fun _ ↦ 1 / 9
    let πHat : MarkovPolicy := bellmanLagrangianPolicy Cset 2 (3 / 4) q r qc rc Vc lam
    IsPosBetaPrior prior ∧
      (∀ x ∈ stateSpace 2, q x = priorMarginalLikelihood (betaPriorMeasure prior) x) ∧
      IsMarginalLikelihood 2 q ∧
      IsActionAffine 2 r ∧
      (∀ c ∈ Cset, IsActionAffine 2 (rc c)) ∧
      ¬ IsFeasibleCMDP Cset 2 (3 / 4) qc rc Vc (fun _ ↦ 1 / 2) ∧
      IsFeasibleCMDP Cset 2 (3 / 4) qc rc Vc πHat ∧
      expectedTotalReward 2 (qc ()) (rc ()) πHat = Vc () ∧
      (∀ c, 0 ≤ lam c) ∧
      IsMinOn (cmdpLagrangian Cset 2 (3 / 4) q r qc rc Vc) {l | ∀ c ∈ Cset, 0 ≤ l c} lam ∧
      expectedTotalReward 2 q (lagrangianStepReward Cset 2 q r qc rc Vc lam) πHat =
        cmdpLagrangian Cset 2 (3 / 4) q r qc rc Vc lam ∧
      (∑ c ∈ Cset, lam c *
        (Vc c - expectedTotalReward 2 q (transformedReward q (qc c) (rc c)) πHat) = 0) ∧
      IsOptimalCMDP Cset 2 (3 / 4) q r qc rc Vc πHat ∧
      cmdpOptimalValue Cset 2 (3 / 4) q r qc rc Vc = 97 / 144 ∧
      bellmanValue 2 q (lagrangianStepReward Cset 2 q r qc rc Vc lam) (3 / 4) 0 initialCounts =
        97 / 144 ∧
      (nonTerminalStateSpace 2 |>.filter fun x ↦
        πHat x ∈ Set.Ioo (1 - (3 / 4 : ℝ)) (3 / 4)).card ≤ Cset.card ∧
      (∀ x ∈ nonTerminalStateSpace 2, bellmanQDiff Cset 2 (3 / 4) q r qc rc Vc lam x ≠ 0) ∧
      (∀ π', IsOptimalCMDP Cset 2 (3 / 4) q r qc rc Vc π' →
        ∀ x ∈ nonTerminalStateSpace 2,
          0 < pathWeight πHat x.totalAllocations x * q x ∧ π' x = πHat x) := by
  intro Cset prior q r qc rc Vc lam πHat
  have hprior : IsPosBetaPrior prior := by rw [isPosBetaPrior_iff]; norm_num [prior]
  have hq_eq : ∀ x ∈ stateSpace 2, q x = priorMarginalLikelihood (betaPriorMeasure prior) x :=
    fun x hx ↦ by
      rcases mem_stateSpace.mp hx with ⟨hsC, hsD, _⟩
      exact (priorMarginalLikelihood_betaPriorMeasure_eq hprior hsC hsD).symm
  have hq := isMarginalLikelihood_betaBinomialMarginalLikelihood hprior 2
  have hqpos : ∀ x, 0 < q x := fun x ↦ betaBinomialMarginalLikelihood_pos hprior x
  have hr := isActionAffine_posteriorMeanReward 2 prior
  have hrc : ∀ c ∈ Cset, IsActionAffine 2 (rc c) := fun _ _ ↦ by
    rw [isActionAffine_def]
    refine ⟨fun x ↦ ?_, fun x hx _ _ ↦ ?_⟩
    · by_cases hlt : x.totalAllocations < 2
      · exact ⟨1, 0, fun δ ↦ by dsimp only [rc]; rw [ite_eq_left hlt]; ring⟩
      · exact ⟨0, 0, fun δ ↦ by dsimp only [rc]; rw [ite_eq_right hlt]; ring⟩
    · have ht := ArmCounts.totalAllocations_eq_of_mem_stateSpaceAt hx
      have ht' : ¬ x.totalAllocations < 2 := by omega
      dsimp only [rc]; rw [ite_eq_right ht', ite_eq_right ht']
  have hq0 : q initialCounts = 1 := betaBinomialMarginalLikelihood_initialCounts prior
  have hqsC : q (deltaSuccess .C) = 1 / 3 := by
    have h := betaBinomialMarginalLikelihood_add_deltaSuccess prior initialCounts .C
    rw [initialCounts_add, betaBinomialMarginalLikelihood_initialCounts, one_mul,
      posteriorSuccessProb_def] at h
    rw [show q = betaBinomialMarginalLikelihood prior by rfl, h]
    norm_num [posteriorSuccesses_def, posteriorTrials_def, prior]
  have hqfC : q (deltaFailure .C) = 2 / 3 := by
    have h := betaBinomialMarginalLikelihood_add_deltaFailure hprior .C
      (by simp : initialCounts.sC ≤ initialCounts.nC)
      (by simp : initialCounts.sD ≤ initialCounts.nD)
    rw [initialCounts_add, betaBinomialMarginalLikelihood_initialCounts, one_mul,
      one_sub_posteriorSuccessProb_eq hprior] at h
    rw [show q = betaBinomialMarginalLikelihood prior by rfl, h]
    norm_num [posteriorFailures_def, posteriorTrials_def, prior]
  have hqsD : q (deltaSuccess .D) = 1 / 3 := by
    have h := betaBinomialMarginalLikelihood_add_deltaSuccess prior initialCounts .D
    rw [initialCounts_add, betaBinomialMarginalLikelihood_initialCounts, one_mul,
      posteriorSuccessProb_def] at h
    rw [show q = betaBinomialMarginalLikelihood prior by rfl, h]
    norm_num [posteriorSuccesses_def, posteriorTrials_def, prior]
  have hqfD : q (deltaFailure .D) = 2 / 3 := by
    have h := betaBinomialMarginalLikelihood_add_deltaFailure hprior .D
      (by simp : initialCounts.sC ≤ initialCounts.nC)
      (by simp : initialCounts.sD ≤ initialCounts.nD)
    rw [initialCounts_add, betaBinomialMarginalLikelihood_initialCounts, one_mul,
      one_sub_posteriorSuccessProb_eq hprior] at h
    rw [show q = betaBinomialMarginalLikelihood prior by rfl, h]
    norm_num [posteriorFailures_def, posteriorTrials_def, prior]
  have hr0 : ∀ δ, r initialCounts δ = 1 / 3 := fun δ ↦ by
    rw [show r = posteriorMeanReward 2 prior by rfl,
      posteriorMeanReward_of_lt prior (by simp : initialCounts.totalAllocations < 2),
      posteriorSuccessProb_def, posteriorSuccessProb_def]
    simp only [posteriorSuccesses_def, posteriorTrials_def, prior]
    norm_num; ring
  have hrsC : ∀ δ, r (deltaSuccess .C) δ = δ * (1 / 2) + (1 - δ) * (1 / 3) := fun δ ↦ by
    rw [show r = posteriorMeanReward 2 prior by rfl,
      posteriorMeanReward_of_lt prior (by simp : (deltaSuccess .C).totalAllocations < 2),
      posteriorSuccessProb_def, posteriorSuccessProb_def]
    simp only [posteriorSuccesses_def, posteriorTrials_def, deltaSuccess_C, prior]
    norm_num
  have hrfC : ∀ δ, r (deltaFailure .C) δ = δ * (1 / 4) + (1 - δ) * (1 / 3) := fun δ ↦ by
    rw [show r = posteriorMeanReward 2 prior by rfl,
      posteriorMeanReward_of_lt prior (by simp : (deltaFailure .C).totalAllocations < 2),
      posteriorSuccessProb_def, posteriorSuccessProb_def]
    simp only [posteriorSuccesses_def, posteriorTrials_def, deltaFailure_C, prior]
    norm_num
  have hrsD : ∀ δ, r (deltaSuccess .D) δ = δ * (1 / 3) + (1 - δ) * (1 / 2) := fun δ ↦ by
    rw [show r = posteriorMeanReward 2 prior by rfl,
      posteriorMeanReward_of_lt prior (by simp : (deltaSuccess .D).totalAllocations < 2),
      posteriorSuccessProb_def, posteriorSuccessProb_def]
    simp only [posteriorSuccesses_def, posteriorTrials_def, deltaSuccess_D, prior]
    norm_num
  have hrfD : ∀ δ, r (deltaFailure .D) δ = δ * (1 / 3) + (1 - δ) * (1 / 4) := fun δ ↦ by
    rw [show r = posteriorMeanReward 2 prior by rfl,
      posteriorMeanReward_of_lt prior (by simp : (deltaFailure .D).totalAllocations < 2),
      posteriorSuccessProb_def, posteriorSuccessProb_def]
    simp only [posteriorSuccesses_def, posteriorTrials_def, deltaFailure_D, prior]
    norm_num
  have htr : transformedReward q (qc ()) (rc ()) = rc () := by
    ext x δ; rw [transformedReward_of_pos _ (hqpos x)]; dsimp [qc]
    exact mul_div_cancel_right₀ _ (ne_of_gt (hqpos x))
  let rew := lagrangianStepReward Cset 2 q r qc rc Vc lam
  have hrew : IsActionAffine 2 rew := isActionAffine_lagrangianStepReward Cset 2 q hr qc hrc Vc lam
  have hrew2 : ∀ x ∈ stateSpaceAt 2, ∀ δ, rew x δ = 13 / 648 := fun x hx δ ↦ by
    have ht := ArmCounts.totalAllocations_eq_of_mem_stateSpaceAt hx
    simp only [rew, lagrangianStepReward_apply, Cset, Finset.sum_singleton, htr,
      r, posteriorMeanReward_of_mem_stateSpaceAt_self prior hx, rc, ht, lt_self_iff_false,
      ↓reduceIte, lam, Vc]
    norm_num
  have hbv2 : ∀ x ∈ stateSpaceAt 2, bellmanValue 2 q rew (3 / 4) 2 x = 13 / 648 := fun x hx ↦ by
    rw [bellmanValue_of_ge (le_refl 2), hrew2 x hx]
  have hsum2 : ∀ x ∈ stateSpaceAt 1, ∀ δ,
      ∑ xNext ∈ stateSpaceAt 2,
        marginalPredictiveTransition q xNext x δ * bellmanValue 2 q rew (3 / 4) 2 xNext =
      13 / 648 := fun x hx δ ↦ by
    have h1 : ∀ xNext ∈ stateSpaceAt 2,
        marginalPredictiveTransition q xNext x δ * bellmanValue 2 q rew (3 / 4) 2 xNext =
          marginalPredictiveTransition q xNext x δ * (13 / 648) := fun xNext hxNext ↦ by
      rw [hbv2 xNext hxNext]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_mul,
      sum_marginalPredictiveTransition_eq_one hq (by omega : 1 < 2) hx δ, one_mul]
  have hq1_eq : ∀ x ∈ stateSpaceAt 1, ∀ δ,
      bellmanQVal 2 q rew (3 / 4) 1 x δ =
        r x δ - (1 / 9) * δ + (1 / 9) * (13 / 72) + 13 / 648 := fun x hx δ ↦ by
    have ht : x.totalAllocations = 1 := ArmCounts.totalAllocations_eq_of_mem_stateSpaceAt hx
    rw [bellmanQVal_def, ite_eq_left (by omega : 1 < 2), hsum2 x hx δ]
    simp only [rew, lagrangianStepReward_apply, Cset, Finset.sum_singleton, htr, rc, ht,
      (by omega : 1 < 2), ↓reduceIte, lam, Vc]
    ring
  have hqsC_val : ∀ δ, bellmanQVal 2 q rew (3 / 4) 1 (deltaSuccess .C) δ =
      1 / 3 + (1 / 18) * δ + 13 / 324 := fun δ ↦ by
    rw [hq1_eq _ (by simp [stateSpaceAt_one_eq]) δ, hrsC δ]; ring
  have hqfC_val : ∀ δ, bellmanQVal 2 q rew (3 / 4) 1 (deltaFailure .C) δ =
      1 / 3 - (7 / 36) * δ + 13 / 324 := fun δ ↦ by
    rw [hq1_eq _ (by simp [stateSpaceAt_one_eq]) δ, hrfC δ]; ring
  have hqsD_val : ∀ δ, bellmanQVal 2 q rew (3 / 4) 1 (deltaSuccess .D) δ =
      1 / 2 - (5 / 18) * δ + 13 / 324 := fun δ ↦ by
    rw [hq1_eq _ (by simp [stateSpaceAt_one_eq]) δ, hrsD δ]; ring
  have hqfD_val : ∀ δ, bellmanQVal 2 q rew (3 / 4) 1 (deltaFailure .D) δ =
      1 / 4 - (1 / 36) * δ + 13 / 324 := fun δ ↦ by
    rw [hq1_eq _ (by simp [stateSpaceAt_one_eq]) δ, hrfD δ]; ring
  have hbv_sC : bellmanValue 2 q rew (3 / 4) 1 (deltaSuccess .C) = 269 / 648 := by
    rw [bellmanValue_of_lt (by omega : 1 < 2), hqsC_val, hqsC_val]; norm_num
  have hbv_fC : bellmanValue 2 q rew (3 / 4) 1 (deltaFailure .C) = 421 / 1296 := by
    rw [bellmanValue_of_lt (by omega : 1 < 2), hqfC_val, hqfC_val]; norm_num
  have hbv_sD : bellmanValue 2 q rew (3 / 4) 1 (deltaSuccess .D) = 305 / 648 := by
    rw [bellmanValue_of_lt (by omega : 1 < 2), hqsD_val, hqsD_val]; norm_num
  have hbv_fD : bellmanValue 2 q rew (3 / 4) 1 (deltaFailure .D) = 367 / 1296 := by
    rw [bellmanValue_of_lt (by omega : 1 < 2), hqfD_val, hqfD_val]; norm_num
  have hm0_sC : ∀ δ, marginalPredictiveTransition q (deltaSuccess .C) initialCounts δ = δ / 3 :=
    fun δ ↦ by
      rw [marginalPredictiveTransition_def, ite_eq_left (hqpos initialCounts)]
      rw [initialCounts_add, initialCounts_add, initialCounts_add, initialCounts_add,
        ite_eq_left rfl, hqsC, hq0]
      ring
  have hm0_fC : ∀ δ, marginalPredictiveTransition q (deltaFailure .C) initialCounts δ =
      2 * δ / 3 := fun δ ↦ by
    rw [marginalPredictiveTransition_def, ite_eq_left (hqpos initialCounts)]
    have hne1 : deltaFailure .C ≠ deltaSuccess .C := by simp [ArmCounts.ext_iff]
    rw [initialCounts_add, initialCounts_add, initialCounts_add, initialCounts_add,
      ite_eq_right hne1, ite_eq_left rfl, hqfC, hq0]
    ring
  have hm0_sD : ∀ δ, marginalPredictiveTransition q (deltaSuccess .D) initialCounts δ =
      (1 - δ) / 3 := fun δ ↦ by
    rw [marginalPredictiveTransition_def, ite_eq_left (hqpos initialCounts)]
    have hne1 : deltaSuccess .D ≠ deltaSuccess .C := by simp [ArmCounts.ext_iff]
    have hne2 : deltaSuccess .D ≠ deltaFailure .C := by simp [ArmCounts.ext_iff]
    rw [initialCounts_add, initialCounts_add, initialCounts_add, initialCounts_add,
      ite_eq_right hne1, ite_eq_right hne2, ite_eq_left rfl, hqsD, hq0]
    ring
  have hm0_fD : ∀ δ, marginalPredictiveTransition q (deltaFailure .D) initialCounts δ =
      2 * (1 - δ) / 3 := fun δ ↦ by
    rw [marginalPredictiveTransition_def, ite_eq_left (hqpos initialCounts)]
    have hne1 : deltaFailure .D ≠ deltaSuccess .C := by simp [ArmCounts.ext_iff]
    have hne2 : deltaFailure .D ≠ deltaFailure .C := by simp [ArmCounts.ext_iff]
    have hne3 : deltaFailure .D ≠ deltaSuccess .D := by simp [ArmCounts.ext_iff]
    rw [initialCounts_add, initialCounts_add, initialCounts_add, initialCounts_add,
      ite_eq_right hne1, ite_eq_right hne2, ite_eq_right hne3, ite_eq_left rfl, hqfD, hq0]
    ring
  have hsum1 : ∀ δ, ∑ xNext ∈ stateSpaceAt 1,
      marginalPredictiveTransition q xNext initialCounts δ *
        bellmanValue 2 q rew (3 / 4) 1 xNext =
      115 / 324 * δ + 28 / 81 * (1 - δ) := fun δ ↦ by
    rw [stateSpaceAt_one_eq]
    rw [Finset.sum_insert (by simp [ArmCounts.ext_iff]),
      Finset.sum_insert (by simp [ArmCounts.ext_iff]),
      Finset.sum_insert (by simp [ArmCounts.ext_iff]),
      Finset.sum_singleton]
    rw [hm0_sC, hm0_fC, hm0_sD, hm0_fD, hbv_sC, hbv_fC, hbv_sD, hbv_fD]
    ring
  have htot0 : initialCounts.totalAllocations = 0 := by simp [ArmCounts.totalAllocations_def]
  have hq0_val : ∀ δ, bellmanQVal 2 q rew (3 / 4) 0 initialCounts δ =
      1 / 3 + 13 / 648 - (1 / 9) * δ + (115 / 324 * δ + 28 / 81 * (1 - δ)) := fun δ ↦ by
    rw [bellmanQVal_def, ite_eq_left (by omega : 0 < 2), hsum1 δ]
    simp only [rew, lagrangianStepReward_apply, Cset, Finset.sum_singleton, htr, hr0, rc,
      htot0, lam, Vc]
    rw [ite_eq_left (by omega : 0 < 2)]
    ring
  have hbv0 : bellmanValue 2 q rew (3 / 4) 0 initialCounts = 97 / 144 := by
    rw [bellmanValue_of_lt (by omega : 0 < 2), hq0_val, hq0_val]; norm_num
  have htot_sC : (deltaSuccess .C).totalAllocations = 1 := by
    simp [ArmCounts.totalAllocations_def]
  have htot_fC : (deltaFailure .C).totalAllocations = 1 := by
    simp [ArmCounts.totalAllocations_def]
  have htot_sD : (deltaSuccess .D).totalAllocations = 1 := by
    simp [ArmCounts.totalAllocations_def]
  have htot_fD : (deltaFailure .D).totalAllocations = 1 := by
    simp [ArmCounts.totalAllocations_def]
  have hpi_vals : πHat initialCounts = 1 / 4 ∧ πHat (deltaSuccess .C) = 3 / 4 ∧
      πHat (deltaFailure .C) = 1 / 4 ∧ πHat (deltaSuccess .D) = 1 / 4 ∧
      πHat (deltaFailure .D) = 1 / 4 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [πHat]
      rw [bellmanLagrangianPolicy_def, bellmanPolicy_apply, htot0, ite_eq_left (by omega : 0 < 2)]
      dsimp only; rw [hq0_val (3 / 4), hq0_val (1 - 3 / 4)]; norm_num
    · dsimp only [πHat]
      rw [bellmanLagrangianPolicy_def, bellmanPolicy_apply, htot_sC, ite_eq_left (by omega : 1 < 2)]
      dsimp only; rw [hqsC_val (3 / 4), hqsC_val (1 - 3 / 4)]; norm_num
    · dsimp only [πHat]
      rw [bellmanLagrangianPolicy_def, bellmanPolicy_apply, htot_fC, ite_eq_left (by omega : 1 < 2)]
      dsimp only; rw [hqfC_val (3 / 4), hqfC_val (1 - 3 / 4)]; norm_num
    · dsimp only [πHat]
      rw [bellmanLagrangianPolicy_def, bellmanPolicy_apply, htot_sD, ite_eq_left (by omega : 1 < 2)]
      dsimp only; rw [hqsD_val (3 / 4), hqsD_val (1 - 3 / 4)]; norm_num
    · dsimp only [πHat]
      rw [bellmanLagrangianPolicy_def, bellmanPolicy_apply, htot_fD, ite_eq_left (by omega : 1 < 2)]
      dsimp only; rw [hqfD_val (3 / 4), hqfD_val (1 - 3 / 4)]; norm_num
  have hp12 : (1 / 2 : ℝ) ≤ 3 / 4 := by norm_num
  have hp1 : (3 / 4 : ℝ) ≤ 1 := by norm_num
  have hπHat_adm : IsAdmissiblePolicy (3 / 4) πHat :=
    isAdmissiblePolicy_bellmanLagrangianPolicy Cset 2 hp12 q r qc rc Vc lam
  have hpw1 : ∀ π : MarkovPolicy,
      pathWeight π 1 (deltaSuccess .C) = π initialCounts ∧
      pathWeight π 1 (deltaFailure .C) = π initialCounts ∧
      pathWeight π 1 (deltaSuccess .D) = 1 - π initialCounts ∧
      pathWeight π 1 (deltaFailure .D) = 1 - π initialCounts := fun π ↦ by
    have hstep : ∀ y, pathWeight π 1 y =
        ∑ a : Arm, actionAllocationProb π initialCounts a *
          if y = deltaSuccess a ∨ y = deltaFailure a then 1 else 0 := fun y ↦ by
      rw [pathWeight_succ, stateSpaceAt_zero, Finset.sum_singleton, pathWeight_zero,
        ite_eq_left rfl]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [initialCounts_add, initialCounts_add]; split_ifs <;> ring
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · rw [hstep, sum_arm, actionAllocationProb_C, actionAllocationProb_D]
      simp [ArmCounts.ext_iff]
  have hcon_eq : ∀ π : MarkovPolicy,
      expectedTotalReward 2 (qc ()) (rc ()) π =
        π initialCounts +
          π initialCounts * (1 / 3) * π (deltaSuccess .C) +
          π initialCounts * (2 / 3) * π (deltaFailure .C) +
          (1 - π initialCounts) * (1 / 3) * π (deltaSuccess .D) +
          (1 - π initialCounts) * (2 / 3) * π (deltaFailure .D) := fun π ↦ by
    rw [expectedTotalReward_def, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, stateSpaceAt_zero, Finset.sum_singleton, pathWeight_zero,
      ite_eq_left rfl]
    have h2 : ∑ x ∈ stateSpaceAt 2, pathWeight π 2 x * qc () x * rc () x (π x) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        have ht := ArmCounts.totalAllocations_eq_of_mem_stateSpaceAt hx
        dsimp only [rc]; rw [ht]; simp
    rw [h2, add_zero, stateSpaceAt_one_eq,
      Finset.sum_insert (by simp [ArmCounts.ext_iff]),
      Finset.sum_insert (by simp [ArmCounts.ext_iff]),
      Finset.sum_insert (by simp [ArmCounts.ext_iff]),
      Finset.sum_singleton]
    rcases hpw1 π with ⟨hsC, hfC, hsD, hfD⟩
    dsimp [qc]
    simp only [hq0, hqsC, hqfC, hqsD, hqfD, hsC, hfC, hsD, hfD, rc, htot0, htot_sC, htot_fC,
      htot_sD, htot_fD, (by omega : 1 < 2), ↓reduceIte]
    rw [ite_eq_left (by omega : 0 < 2)]
    ring
  have hER_nfeas : ¬ IsFeasibleCMDP Cset 2 (3 / 4) qc rc Vc (fun _ ↦ 1 / 2) := fun h ↦ by
    have hc := (isFeasibleCMDP_def ..).mp h |>.2 () (by simp [Cset])
    rw [hcon_eq] at hc; dsimp [Vc] at hc; norm_num at hc
  have hcon_πHat : expectedTotalReward 2 (qc ()) (rc ()) πHat = Vc () := by
    rw [hcon_eq, hpi_vals.1, hpi_vals.2.1, hpi_vals.2.2.1, hpi_vals.2.2.2.1, hpi_vals.2.2.2.2]
    dsimp [Vc]; norm_num
  have hfeas_πHat : IsFeasibleCMDP Cset 2 (3 / 4) qc rc Vc πHat :=
    (isFeasibleCMDP_def ..).mpr ⟨hπHat_adm, fun c hc ↦ by
      rw [Finset.mem_singleton] at hc; subst hc; rw [hcon_πHat]⟩
  have hmax_πHat : expectedTotalReward 2 q rew πHat =
      cmdpLagrangian Cset 2 (3 / 4) q r qc rc Vc lam :=
    expectedTotalReward_bellmanLagrangianPolicy_eq Cset 2 hp12 hp1 hq hr qc hrc Vc lam
  have hLlam : cmdpLagrangian Cset 2 (3 / 4) q r qc rc Vc lam = 97 / 144 := by
    rw [cmdpLagrangian_def, ← (bellmanValue_eq_sSup_expectedTotalReward 2 hp12 hp1 hq hrew).1, hbv0]
  have hkkt_πHat : ∑ c ∈ Cset, lam c *
      (Vc c - expectedTotalReward 2 q (transformedReward q (qc c) (rc c)) πHat) = 0 := by
    rw [Finset.sum_singleton, htr, hcon_πHat, sub_self, mul_zero]
  have hopt_πHat : IsOptimalCMDP Cset 2 (3 / 4) q r qc rc Vc πHat :=
    isOptimalCMDP_of_kkt Cset 2 hp1 hq hr
      (fun _ _ x _ h0 ↦ absurd h0 (ne_of_gt (hqpos x))) hrc
      (fun _ _ ↦ by dsimp [lam]; norm_num) hfeas_πHat hmax_πHat hkkt_πHat
  have hmin_lam : IsMinOn (cmdpLagrangian Cset 2 (3 / 4) q r qc rc Vc)
      {l | ∀ c ∈ Cset, 0 ≤ l c} lam := by
    intro l hl
    rw [Set.mem_ofPred_eq] at hl
    have hle : expectedTotalReward 2 q r πHat ≤ cmdpLagrangian Cset 2 (3 / 4) q r qc rc Vc l := by
      have hweak := cmdpOptimalValue_le_cmdpLagrangian Cset 2 hp1 hq hr
        (fun _ _ x _ h0 ↦ absurd h0 (ne_of_gt (hqpos x))) hrc Vc hl ⟨πHat, hfeas_πHat⟩
      have hbdd : BddAbove (expectedTotalReward 2 q r ''
          {π : MarkovPolicy | IsFeasibleCMDP Cset 2 (3 / 4) qc rc Vc π}) :=
        (expectedTotalReward_bddAbove_of_isActionAffine 2 hp1 hq hr).mono
          (Set.image_mono fun _ h ↦ ((isFeasibleCMDP_def ..).mp h).1)
      have hleV : expectedTotalReward 2 q r πHat ≤ cmdpOptimalValue Cset 2 (3 / 4) q r qc rc Vc :=
        by rw [cmdpOptimalValue_def]; exact le_csSup hbdd ⟨πHat, hfeas_πHat, rfl⟩
      exact hleV.trans hweak
    have heq_r : expectedTotalReward 2 q r πHat =
        cmdpLagrangian Cset 2 (3 / 4) q r qc rc Vc lam := by
      have hE := expectedTotalReward_lagrangianStepReward Cset 2 hq r qc rc Vc lam πHat
      change expectedTotalReward 2 q rew πHat = _ at hE
      rw [hmax_πHat, hkkt_πHat, add_zero] at hE
      exact hE.symm
    exact heq_r.symm.trans_le hle
  have hV_val : cmdpOptimalValue Cset 2 (3 / 4) q r qc rc Vc = 97 / 144 := by
    have hgt : IsGreatest
        (expectedTotalReward 2 q r '' {π : MarkovPolicy | IsFeasibleCMDP Cset 2 (3 / 4) qc rc Vc π})
        (expectedTotalReward 2 q r πHat) :=
      ⟨⟨πHat, hfeas_πHat, rfl⟩, by
        rintro _ ⟨π, hπ, rfl⟩; exact ((isOptimalCMDP_def ..).mp hopt_πHat).2 π hπ⟩
    have hE := expectedTotalReward_lagrangianStepReward Cset 2 hq r qc rc Vc lam πHat
    change expectedTotalReward 2 q rew πHat = _ at hE
    rw [cmdpOptimalValue_def, hgt.csSup_eq, ← hLlam, ← hmax_πHat, hE, hkkt_πHat, add_zero]
  have hcard_rand : (nonTerminalStateSpace 2 |>.filter fun x ↦
      πHat x ∈ Set.Ioo (1 - (3 / 4 : ℝ)) (3 / 4)).card ≤ Cset.card := by
    have hempty : (nonTerminalStateSpace 2 |>.filter fun x ↦
        πHat x ∈ Set.Ioo (1 - (3 / 4 : ℝ)) (3 / 4)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x hx
      rw [nonTerminalStateSpace_two_eq] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · rw [hpi_vals.1]; simp [Set.mem_Ioo]; norm_num
      · rw [hpi_vals.2.1]; simp [Set.mem_Ioo]
      · rw [hpi_vals.2.2.1]; simp [Set.mem_Ioo]; norm_num
      · rw [hpi_vals.2.2.2.1]; simp [Set.mem_Ioo]; norm_num
      · rw [hpi_vals.2.2.2.2]; simp [Set.mem_Ioo]; norm_num
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le _
  have hstrict : ∀ x ∈ nonTerminalStateSpace 2,
      bellmanQDiff Cset 2 (3 / 4) q r qc rc Vc lam x ≠ 0 := by
    intro x hx
    rw [nonTerminalStateSpace_two_eq] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · rw [bellmanQDiff_def, bellmanQValDiff_def, htot0]
      change bellmanQVal 2 q rew (3 / 4) 0 initialCounts (3 / 4) -
        bellmanQVal 2 q rew (3 / 4) 0 initialCounts (1 - 3 / 4) ≠ 0
      rw [hq0_val, hq0_val]; norm_num
    · rw [bellmanQDiff_def, bellmanQValDiff_def, htot_sC]
      change bellmanQVal 2 q rew (3 / 4) 1 (deltaSuccess .C) (3 / 4) -
        bellmanQVal 2 q rew (3 / 4) 1 (deltaSuccess .C) (1 - 3 / 4) ≠ 0
      rw [hqsC_val, hqsC_val]; norm_num
    · rw [bellmanQDiff_def, bellmanQValDiff_def, htot_fC]
      change bellmanQVal 2 q rew (3 / 4) 1 (deltaFailure .C) (3 / 4) -
        bellmanQVal 2 q rew (3 / 4) 1 (deltaFailure .C) (1 - 3 / 4) ≠ 0
      rw [hqfC_val, hqfC_val]; norm_num
    · rw [bellmanQDiff_def, bellmanQValDiff_def, htot_sD]
      change bellmanQVal 2 q rew (3 / 4) 1 (deltaSuccess .D) (3 / 4) -
        bellmanQVal 2 q rew (3 / 4) 1 (deltaSuccess .D) (1 - 3 / 4) ≠ 0
      rw [hqsD_val, hqsD_val]; norm_num
    · rw [bellmanQDiff_def, bellmanQValDiff_def, htot_fD]
      change bellmanQVal 2 q rew (3 / 4) 1 (deltaFailure .D) (3 / 4) -
        bellmanQVal 2 q rew (3 / 4) 1 (deltaFailure .D) (1 - 3 / 4) ≠ 0
      rw [hqfD_val, hqfD_val]; norm_num
  have huniq : ∀ π', IsOptimalCMDP Cset 2 (3 / 4) q r qc rc Vc π' →
      ∀ x ∈ nonTerminalStateSpace 2,
        0 < pathWeight πHat x.totalAllocations x * q x ∧ π' x = πHat x := by
    intro π' hopt' x hx
    have hpos : 0 < pathWeight πHat x.totalAllocations x * q x := by
      have hx' := hx
      rw [nonTerminalStateSpace_two_eq] at hx'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
      rcases hx' with rfl | rfl | rfl | rfl | rfl
      · rw [htot0, pathWeight_zero, ite_eq_left rfl, hq0]; norm_num
      · rw [htot_sC, (hpw1 πHat).1, hpi_vals.1, hqsC]; norm_num
      · rw [htot_fC, (hpw1 πHat).2.1, hpi_vals.1, hqfC]; norm_num
      · rw [htot_sD, (hpw1 πHat).2.2.1, hpi_vals.1, hqsD]; norm_num
      · rw [htot_fD, (hpw1 πHat).2.2.2, hpi_vals.1, hqfD]; norm_num
    refine ⟨hpos, unique_optimal_of_kkt_strictBellman hp1 hq hr
      (fun _ _ y _ h0 ↦ absurd h0 (ne_of_gt (hqpos y))) hrc
      (fun _ _ ↦ by dsimp [lam]; norm_num) hfeas_πHat hmax_πHat hkkt_πHat hstrict π' hopt' x
      hx hpos⟩
  exact ⟨hprior, hq_eq, hq, hr, hrc, hER_nfeas, hfeas_πHat, hcon_πHat,
    fun _ ↦ by dsimp [lam]; norm_num, hmin_lam, hmax_πHat, hkkt_πHat, hopt_πHat, hV_val, hbv0,
    hcard_rand, hstrict, huniq⟩

end Papers.arxiv_2401_15694
