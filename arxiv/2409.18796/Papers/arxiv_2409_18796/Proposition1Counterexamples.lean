module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyed Mohammad Azimi-Abarghouyi, Nicola
   Bastianello, Karl H. Johansson, Viktoria Fodor, "Hierarchical Federated ADMM",
   arXiv:2409.18796 (v1), https://arxiv.org/abs/2409.18796v1. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2409_18796/README.md.
-/

public import Papers.arxiv_2409_18796.HierF2ADMM
public import Papers.arxiv_2409_18796.QuadraticAnalysis

/-!
# Counterexamples to the Literal Statement of Proposition 1

This module formalizes three `sorry`-free disproofs of the literal statement of Section VI,
Proposition 1 (`HierFADMM_NetworkingLetters.tex`, lines 473–478) of Azimi-Abarghouyi,
Bastianello, Johansson, and Fodor, *Hierarchical Federated ADMM* (`arXiv:2409.18796v1`), under
standard Lean axioms:

1. **Unconstrained learning rate for `HierFADMM` ($L = 1$, $\mu = 1$)**: A single-cluster,
   single-client 1D strongly convex quadratic instance with $\tau(t) = 2(t + 1) \to \infty$ whose
   `HierFADMM` iterates remain stationary at $w^t = w_1^t = 1 \neq 0 = w^*$.
2. **Unconstrained learning rate for `HierF2ADMM` ($L = 1$, $\mu = 1/2$, $\sigma_1 = 1$,
   $\sigma_{11} = 1$)**: On the same strongly convex quadratic instance with $\tau(t) = 2(t + 1)$,
   each inner `HierF2ADMM` step maps $w_1 \mapsto 1 - w_1$ independently of the client dual
   multiplier $\pi_{11}$, so even rollouts leave $(W^t, \Pi^t) = (1, 0)$ stationary and fail to
   converge to $w^* = 0$.
3. **Irreducible client drift for `HierFADMM` ($L = 2$, every $\mu \in (0, 1/4)$)**: A
   single-cluster, two-client strongly convex quadratic instance with heterogeneous client losses
   $f_{11}(w) = \frac{1}{2}(w - 1)^2$ and $f_{21}(w) = \frac{3}{2}(w + 1)^2$ whose global optimum
   is $w^* = -1/2$. For every $\mu \in (0, 1/4)$ (including the Table I value $\mu = 0.01$), every
   diverging schedule $\tau(t) \to \infty$, and every initial state, no `HierFADMM` trajectory can
   converge to the global optimum because multi-step local gradient descent contracts toward a
   strictly biased fixed point $> -1/2$.

## Main declarations

* `Papers.arxiv_2409_18796.prop1CounterexampleState`,
  `Papers.arxiv_2409_18796.isTopConsensusSolution_prop1Counterexample_iff`,
  `Papers.arxiv_2409_18796.prop1Counterexample_error_not_tendsto_zero`,
  `Papers.arxiv_2409_18796.prop1Counterexample_not_converge_to_solution`,
  `Papers.arxiv_2409_18796.proposition_1_hierFADMM_counterexample_stepsize`: `HierFADMM`
  step-size counterexample ($L = 1$, $\mu = 1$).
* `Papers.arxiv_2409_18796.prop1F2SigmaKc`,
  `Papers.arxiv_2409_18796.prop1F2_intraSetStep_fst`,
  `Papers.arxiv_2409_18796.prop1F2_intraSetRollout_even_fst`,
  `Papers.arxiv_2409_18796.prop1F2CounterexampleState`,
  `Papers.arxiv_2409_18796.prop1F2CounterexampleState_W_Pi`,
  `Papers.arxiv_2409_18796.proposition_1_hierF2ADMM_counterexample_stepsize`: `HierF2ADMM`
  step-size counterexample ($L = 1$, $\mu = 1/2$).
* `Papers.arxiv_2409_18796.driftN`, `Papers.arxiv_2409_18796.driftCounterexampleDkc`,
  `Papers.arxiv_2409_18796.driftCounterexampleSigma`,
  `Papers.arxiv_2409_18796.driftCounterexampleObj`,
  `Papers.arxiv_2409_18796.driftCounterexample_hypotheses`,
  `Papers.arxiv_2409_18796.globalObj_driftCounterexample`,
  `Papers.arxiv_2409_18796.isTopConsensusSolution_driftCounterexample_iff`,
  `Papers.arxiv_2409_18796.driftContraction`, `Papers.arxiv_2409_18796.driftOffset`,
  `Papers.arxiv_2409_18796.driftFixedPt`,
  `Papers.arxiv_2409_18796.hierFADMMIntraSetStep_driftCounterexample`,
  `Papers.arxiv_2409_18796.hierFADMMIntraSetRollout_driftCounterexample`,
  `Papers.arxiv_2409_18796.driftFixedPt_at_opt_gt`,
  `Papers.arxiv_2409_18796.proposition_1_hierFADMM_counterexample_clientDrift`,
  `Papers.arxiv_2409_18796.proposition_1_hierFADMM_counterexample_clientDrift_table1Mu`,
  `Papers.arxiv_2409_18796.proposition_1_hierFADMM_counterexample_clientDrift_witness`:
  `HierFADMM` client-drift counterexample ($L = 2$, all $\mu \in (0, 1/4)$).

## Source correspondence

* Section VI, Proposition 1 and Equation (24) (`HierFADMM_NetworkingLetters.tex`, lines 473–478):
  `proposition_1_hierFADMM_counterexample_stepsize`,
  `proposition_1_hierF2ADMM_counterexample_stepsize`,
  `proposition_1_hierFADMM_counterexample_clientDrift`.
* Section VII, Table I (`HierFADMM_NetworkingLetters.tex`, lines 496–511):
  `proposition_1_hierFADMM_counterexample_clientDrift_table1Mu`,
  `proposition_1_hierFADMM_counterexample_clientDrift_witness`.
-/

public section

namespace Papers.arxiv_2409_18796

open Real Set Finset Filter Topology InnerProductSpace
open scoped RealInnerProductSpace Gradient

/-! ### Counterexample 1: `HierFADMM` with Unconstrained Learning Rate ($L = 1$, $\mu = 1$) -/

/-- Counterexample dataset sizes $D_{11} = 1$ for $C = 1$, $N_1 = 1$. -/
def prop1CounterexampleDkc : ∀ _ : Fin 1, Fin 1 → ℝ := fun _ _ ↦ 1

/-- Definitional expansion of `prop1CounterexampleDkc`. -/
theorem prop1CounterexampleDkc_def :
    prop1CounterexampleDkc = fun (_ : Fin 1) (_ : Fin 1) ↦ (1 : ℝ) := by rfl

/-- Counterexample ADMM penalty parameter $\sigma_1 = 1$ for $C = 1$. -/
def prop1CounterexampleSigma : Fin 1 → ℝ := fun _ ↦ 1

/-- Definitional expansion of `prop1CounterexampleSigma`. -/
theorem prop1CounterexampleSigma_def :
    prop1CounterexampleSigma = fun (_ : Fin 1) ↦ (1 : ℝ) := by rfl

/-- Counterexample 1D quadratic client objective $f_{11}(w) = \frac{1}{2}w^2$ on
$E = \mathbb{R}$. -/
noncomputable def prop1CounterexampleObj : ∀ _ : Fin 1, Fin 1 → ℝ → ℝ :=
  fun _ _ ↦ quadraticClientObj 1 (0 : ℝ)

/-- Definitional expansion of `prop1CounterexampleObj`. -/
theorem prop1CounterexampleObj_def :
    prop1CounterexampleObj = fun (_ : Fin 1) (_ : Fin 1) ↦ quadraticClientObj 1 (0 : ℝ) := by rfl

/-- In the step-size counterexample, `clusterSize` equals $1$. -/
@[simp]
theorem prop1Counterexample_clusterSize (c : Fin 1) :
    clusterSize prop1CounterexampleDkc c = 1 := by
  simp [clusterSize_def, prop1CounterexampleDkc_def]

/-- In the step-size counterexample, `totalSize` equals $1$. -/
theorem prop1Counterexample_totalSize : totalSize prop1CounterexampleDkc = 1 := by simp

/-- All standing and convexity hypotheses hold for the step-size counterexample instance: positive
dataset sizes, positive ADMM penalty $\sigma_1 > 0$, closed epigraph, convexity, and $1$-strong
convexity. -/
theorem prop1Counterexample_hypotheses :
    (∀ c : Fin 1, ∀ k : Fin 1, 0 < prop1CounterexampleDkc c k) ∧
      (∀ c : Fin 1, 0 < prop1CounterexampleSigma c) ∧
      (∀ c : Fin 1, ∀ k : Fin 1,
        IsClosed {p : ℝ × ℝ | prop1CounterexampleObj c k p.1 ≤ p.2}) ∧
      (∀ c : Fin 1, ∀ k : Fin 1, ConvexOn ℝ Set.univ (prop1CounterexampleObj c k)) ∧
      (∀ c : Fin 1, ∀ k : Fin 1, StrongConvexOn Set.univ 1 (prop1CounterexampleObj c k)) := by
  exact ⟨fun _ _ ↦ zero_lt_one, fun _ ↦ zero_lt_one,
    fun _ _ ↦ isClosed_epigraph_quadraticClientObj 1 (0 : ℝ),
    fun _ _ ↦ convexOn_quadraticClientObj zero_le_one (0 : ℝ),
    fun _ _ ↦ strongConvexOn_quadraticClientObj 1 (0 : ℝ)⟩

/-- The unique solution of the top-layer consensus problem for the step-size counterexample
instance is $w^* = 0$ and $W_c^* = 0$. -/
theorem isTopConsensusSolution_prop1Counterexample_iff (wStar : ℝ) (WStar : Fin 1 → ℝ) :
    IsTopConsensusSolution prop1CounterexampleDkc prop1CounterexampleObj wStar WStar ↔
      wStar = 0 ∧ ∀ c : Fin 1, WStar c = 0 := by
  exact isTopConsensusSolution_quadraticClientObj_iff_all prop1CounterexampleDkc zero_lt_one
    (fun _ ↦ zero_lt_one) (fun _ _ ↦ zero_lt_one) zero_lt_one (0 : ℝ) wStar WStar

/-- The schedule $\tau(t) = 2(t + 1)$ diverges to $\infty$ as $t \to \infty$. -/
theorem tendsto_prop1CounterexampleSchedule_atTop :
    Tendsto (fun t : ℕ ↦ 2 * (t + 1)) atTop atTop :=
  tendsto_atTop_mono (fun t : ℕ ↦ by dsimp; omega) tendsto_id

/-- For $\mu = 1$, the effective intra-set step rate of the step-size counterexample equals $2$. -/
@[simp]
theorem prop1Counterexample_stepRate :
    quadraticIntraSetStepRate prop1CounterexampleDkc 1 prop1CounterexampleSigma 1 0 = 2 := by
  norm_num [quadraticIntraSetStepRate_def, prop1CounterexampleSigma_def]

/-- One full global `HierFADMM` step on the step-size counterexample with $\mu = 1$ and
$\tau = 2(t + 1)$ maps $(W^t = 1, \Pi^t = 0)$ back to $(w^{t+1} = 1, W^{t+1} = 1,
\Pi^{t+1} = 0)$. -/
theorem prop1Counterexample_globalStep_fixed (t : ℕ) :
    hierFADMMGlobalStep prop1CounterexampleDkc prop1CounterexampleObj
        prop1CounterexampleSigma 1 1 (2 * (t + 1)) (fun _ ↦ (1 : ℝ)) (fun _ ↦ (0 : ℝ)) =
      (1, fun _ ↦ 1, fun _ ↦ 0) := by
  have hcloud :
      hierFADMMCloudAgg prop1CounterexampleSigma (fun _ ↦ (1 : ℝ)) (fun _ ↦ (0 : ℝ)) = 1 := by
    rw [hierFADMMCloudAgg_fin_one (by norm_num [prop1CounterexampleSigma_def])]; norm_num
  have hexact :
      quadraticIntraSetExactMin prop1CounterexampleDkc 1 (0 : ℝ) prop1CounterexampleSigma 0 1 0 =
        1 / 2 := by norm_num [quadraticIntraSetExactMin_def, prop1CounterexampleSigma_def]
  have hroll :
      hierFADMMIntraSetRollout prop1CounterexampleDkc prop1CounterexampleObj
          prop1CounterexampleSigma 1 1 (2 * (t + 1)) 0 1 0 1 = 1 := by
    have hsub :=
      hierFADMMIntraSetRollout_quadratic_sub_exactMin prop1CounterexampleDkc 1 (0 : ℝ)
        prop1CounterexampleSigma 1 (2 * (t + 1)) 0 zero_lt_one
        (fun _ ↦ by norm_num [prop1CounterexampleDkc_def]) (by simp) (by simp)
        (by norm_num [prop1CounterexampleSigma_def]) 1 0 1
    have hpow : (1 - (2 : ℝ)) ^ (2 * (t + 1)) = 1 := by
      rw [show (1 : ℝ) - 2 = -1 by ring, pow_mul, neg_one_sq, one_pow]
    rw [hexact, prop1Counterexample_stepRate, hpow, one_smul] at hsub
    rw [prop1CounterexampleObj_def]; linarith
  have hdual : hierFADMMDualUpdate prop1CounterexampleSigma 0 (1 : ℝ) 1 0 = 0 := by
    norm_num [hierFADMMDualUpdate_def, prop1CounterexampleSigma_def]
  rw [hierFADMMGlobalStep_def]; dsimp only; rw [hcloud]; ext <;> simp [Fin.eq_zero, hroll, hdual]

/-- The `HierFADMM` trajectory $(W^t, \Pi^t)$ for the step-size counterexample initialized at
$W^0 = 1$, $\Pi^0 = 0$ with learning rate $\mu = 1$ and schedule $\tau(t) = 2(t + 1)$. -/
noncomputable def prop1CounterexampleState : ℕ → (Fin 1 → ℝ) × (Fin 1 → ℝ)
  | 0 => (fun _ ↦ 1, fun _ ↦ 0)
  | t + 1 =>
    let prev := prop1CounterexampleState t
    let step :=
      hierFADMMGlobalStep prop1CounterexampleDkc prop1CounterexampleObj
        prop1CounterexampleSigma 1 1 (2 * (t + 1)) prev.1 prev.2
    (step.2.1, step.2.2)

/-- At every outer iteration $t \in \mathbb{N}$, `prop1CounterexampleState t` remains stationary at
$(W^t = 1, \Pi^t = 0)$. -/
theorem prop1CounterexampleState_eq (t : ℕ) :
    prop1CounterexampleState t = (fun _ ↦ 1, fun _ ↦ 0) := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [prop1CounterexampleState, ih, prop1Counterexample_globalStep_fixed]

/-- For every $t \in \mathbb{N}$, the cluster model iterate is $w_1^t = 1$. -/
@[simp]
theorem prop1CounterexampleState_W (t : ℕ) : (prop1CounterexampleState t).1 0 = 1 := by
  rw [prop1CounterexampleState_eq]

/-- For every $t \in \mathbb{N}$, the dual multiplier iterate is $\pi_1^t = 0$. -/
@[simp]
theorem prop1CounterexampleState_Pi (t : ℕ) : (prop1CounterexampleState t).2 0 = 0 := by
  rw [prop1CounterexampleState_eq]

/-- For every $t \in \mathbb{N}$, the cloud-aggregated model parameter is $w^{t+1} = 1$. -/
@[simp]
theorem prop1CounterexampleState_cloudAgg (t : ℕ) :
    hierFADMMCloudAgg prop1CounterexampleSigma
        (prop1CounterexampleState t).1 (prop1CounterexampleState t).2 = 1 := by
  rw [prop1CounterexampleState_eq]; dsimp only
  rw [hierFADMMCloudAgg_fin_one (by norm_num [prop1CounterexampleSigma_def])]; norm_num

/-- For every $t \in \mathbb{N}$, the exact intra-set subproblem minimizer is
$\hat{w}_1^{t+1} = 1 / 2$, so the additive subproblem error $e_1^t = w_1^{t+1} - \hat{w}_1^{t+1}$
is identically $1 / 2$. -/
theorem prop1CounterexampleState_error_eq_half (t : ℕ) :
    (prop1CounterexampleState (t + 1)).1 0 -
        quadraticIntraSetExactMin prop1CounterexampleDkc 1 (0 : ℝ) prop1CounterexampleSigma 0
          (hierFADMMCloudAgg prop1CounterexampleSigma
            (prop1CounterexampleState t).1 (prop1CounterexampleState t).2)
          ((prop1CounterexampleState t).2 0) =
      1 / 2 := by
  rw [prop1CounterexampleState_W, prop1CounterexampleState_cloudAgg, prop1CounterexampleState_Pi]
  norm_num [quadraticIntraSetExactMin_def, prop1CounterexampleSigma_def]

/-- The constant subproblem approximation error $e_1^t = 1 / 2$ does not converge to $0$ as
$t \to \infty$ despite $\tau(t) = 2(t + 1) \to \infty$. -/
theorem prop1Counterexample_error_not_tendsto_zero :
    ¬ Tendsto (fun _ : ℕ ↦ (1 / 2 : ℝ)) atTop (nhds 0) := by
  intro h; have heq : (1 / 2 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds h; norm_num at heq

/-- The stationary limit $(1, c \mapsto 1)$ of the step-size counterexample trajectory is not an
optimal solution of the top-layer consensus problem. -/
theorem prop1Counterexample_not_converge_to_solution :
    ¬ IsTopConsensusSolution prop1CounterexampleDkc prop1CounterexampleObj 1 (fun _ ↦ 1) := by
  rw [isTopConsensusSolution_prop1Counterexample_iff]; rintro ⟨h, _⟩; norm_num at h

/-- Unified disproof for `HierFADMM` without a step-size constraint: all standing, regularity,
convexity, strong-convexity, and diverging-schedule hypotheses hold on a single-cluster strongly
convex quadratic instance, yet the `HierFADMM` trajectory with $L = 1$ and $\mu = 1$ does not
converge to any optimal solution of the top-layer consensus problem. -/
theorem proposition_1_hierFADMM_counterexample_stepsize :
    ((∀ c : Fin 1, ∀ k : Fin 1, 0 < prop1CounterexampleDkc c k) ∧
      (∀ c : Fin 1, 0 < prop1CounterexampleSigma c) ∧
      (∀ c : Fin 1, ∀ k : Fin 1,
        IsClosed {p : ℝ × ℝ | prop1CounterexampleObj c k p.1 ≤ p.2}) ∧
      (∀ c : Fin 1, ∀ k : Fin 1, ConvexOn ℝ Set.univ (prop1CounterexampleObj c k)) ∧
      (∀ c : Fin 1, ∀ k : Fin 1, StrongConvexOn Set.univ 1 (prop1CounterexampleObj c k))) ∧
    Tendsto (fun t : ℕ ↦ 2 * (t + 1)) atTop atTop ∧
    ¬ ∃ (wStar : ℝ) (WStar : Fin 1 → ℝ),
        IsTopConsensusSolution prop1CounterexampleDkc prop1CounterexampleObj wStar WStar ∧
        Tendsto
          (fun t ↦ hierFADMMCloudAgg prop1CounterexampleSigma
            (prop1CounterexampleState t).1 (prop1CounterexampleState t).2)
          atTop (𝓝 wStar) ∧
        ∀ c : Fin 1, Tendsto (fun t ↦ (prop1CounterexampleState t).1 c) atTop (𝓝 (WStar c)) := by
  refine ⟨prop1Counterexample_hypotheses, tendsto_prop1CounterexampleSchedule_atTop, ?_⟩
  rintro ⟨wStar, WStar, hsol, hcloud, _⟩
  have hwStar : wStar = 0 :=
    ((isTopConsensusSolution_prop1Counterexample_iff wStar WStar).mp hsol).1
  simp_rw [prop1CounterexampleState_cloudAgg, hwStar] at hcloud
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hcloud
  norm_num at h10

/-! ### Counterexample 2: `HierF2ADMM` with Unconstrained Learning Rate ($L = 1$, $\mu = 1/2$) -/

/-- Counterexample client ADMM penalty parameter $\sigma_{11} = 1$ for $C = 1$, $N_1 = 1$. -/
def prop1F2SigmaKc : ∀ _ : Fin 1, Fin 1 → ℝ := fun _ _ ↦ 1

/-- Definitional expansion of `prop1F2SigmaKc`. -/
theorem prop1F2SigmaKc_def :
    prop1F2SigmaKc = fun (_ : Fin 1) (_ : Fin 1) ↦ (1 : ℝ) := by rfl

/-- One inner `HierF2ADMM` iteration at $w = 1$, $\pi_1 = 0$, $\mu = 1/2$, $L = 1$, $\sigma_1 = 1$,
$\sigma_{11} = 1$ maps the edge model component $w_1 \mapsto 1 - w_1$, completely independently of
the client dual multiplier $\pi_{11}$. -/
theorem prop1F2_intraSetStep_fst (state : ℝ × (Fin 1 → ℝ)) :
    (hierF2ADMMIntraSetStep prop1CounterexampleDkc prop1CounterexampleObj
        prop1CounterexampleSigma prop1F2SigmaKc (1 / 2) 1 0 1 0 state).1 =
      1 - state.1 := by
  rw [hierF2ADMMIntraSetStep_def]
  dsimp only
  rw [hierF2ADMMEdgeAgg_def, Fin.sum_univ_one, Fin.sum_univ_one, hierF2ADMMClientDualUpdate_def,
    hierF2ADMMLocalRollout_one, hierF2ADMMLocalStep_def, prop1Counterexample_totalSize,
    prop1Counterexample_clusterSize]
  simp only [prop1CounterexampleDkc_def, prop1CounterexampleSigma_def, prop1F2SigmaKc_def,
    prop1CounterexampleObj_def, gradient_quadraticClientObj, smul_eq_mul, Nat.cast_one]
  ring

/-- An even number $2k$ of inner `HierF2ADMM` iterations at $w = 1$, $\pi_1 = 0$, $\mu = 1/2$,
$L = 1$ returns the edge model component to its initial value $w_{\mathrm{init}}$. -/
theorem prop1F2_intraSetRollout_even_fst (k : ℕ) (wInit : ℝ) (Pi_cInit : Fin 1 → ℝ) :
    (hierF2ADMMIntraSetRollout prop1CounterexampleDkc prop1CounterexampleObj
        prop1CounterexampleSigma prop1F2SigmaKc (1 / 2) 1 (2 * k) 0 1 0 wInit Pi_cInit).1 =
      wInit := by
  induction k with
  | zero => simp [hierF2ADMMIntraSetRollout_zero]
  | succ k ih =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, hierF2ADMMIntraSetRollout_succ,
      prop1F2_intraSetStep_fst, hierF2ADMMIntraSetRollout_succ, prop1F2_intraSetStep_fst, ih]
    ring

/-- The `HierF2ADMM` trajectory $(W^t, \Pi^t, \Pi_{\mathrm{client}}^t)$ initialized at $W^0 = 1$,
$\Pi^0 = 0$, $\Pi_{\mathrm{client}}^0 = 0$ with $\mu = 1/2$, $L = 1$, $\sigma_1 = 1$,
$\sigma_{11} = 1$, and schedule $\tau(t) = 2(t + 1)$. -/
noncomputable def prop1F2CounterexampleState :
    ℕ → (Fin 1 → ℝ) × (Fin 1 → ℝ) × (∀ _ : Fin 1, Fin 1 → ℝ)
  | 0 => (fun _ ↦ 1, fun _ ↦ 0, fun _ _ ↦ 0)
  | t + 1 =>
    let prev := prop1F2CounterexampleState t
    let step :=
      hierF2ADMMGlobalStep prop1CounterexampleDkc prop1CounterexampleObj
        prop1CounterexampleSigma prop1F2SigmaKc (1 / 2) 1 (2 * (t + 1)) prev.1 prev.2.1 prev.2.2
    (step.2.1, step.2.2.1, step.2.2.2)

/-- At every outer iteration $t \in \mathbb{N}$, the top-layer edge model and dual multiplier in
`prop1F2CounterexampleState t` remain stationary at $(W^t = 1, \Pi^t = 0)$. -/
theorem prop1F2CounterexampleState_W_Pi (t : ℕ) :
    (prop1F2CounterexampleState t).1 = (fun _ ↦ 1) ∧
      (prop1F2CounterexampleState t).2.1 = (fun _ ↦ 0) := by
  induction t with
  | zero => exact ⟨rfl, rfl⟩
  | succ t ih =>
    rcases ih with ⟨hW, hPi⟩
    change (hierF2ADMMGlobalStep prop1CounterexampleDkc prop1CounterexampleObj
        prop1CounterexampleSigma prop1F2SigmaKc (1 / 2) 1 (2 * (t + 1))
        (prop1F2CounterexampleState t).1 (prop1F2CounterexampleState t).2.1
        (prop1F2CounterexampleState t).2.2).2.1 = (fun _ ↦ 1) ∧
      (hierF2ADMMGlobalStep prop1CounterexampleDkc prop1CounterexampleObj
        prop1CounterexampleSigma prop1F2SigmaKc (1 / 2) 1 (2 * (t + 1))
        (prop1F2CounterexampleState t).1 (prop1F2CounterexampleState t).2.1
        (prop1F2CounterexampleState t).2.2).2.2.1 = (fun _ ↦ 0)
    rw [hW, hPi, hierF2ADMMGlobalStep_def]
    dsimp only
    have hcloud :
        hierFADMMCloudAgg prop1CounterexampleSigma (fun _ ↦ (1 : ℝ)) (fun _ ↦ (0 : ℝ)) = 1 := by
      rw [hierFADMMCloudAgg_fin_one (by norm_num [prop1CounterexampleSigma_def])]; norm_num
    rw [hcloud]
    have hWNext :
        (fun c : Fin 1 ↦
          (hierF2ADMMIntraSetRollout prop1CounterexampleDkc prop1CounterexampleObj
            prop1CounterexampleSigma prop1F2SigmaKc (1 / 2) 1 (2 * (t + 1)) c 1 0 1
            ((prop1F2CounterexampleState t).2.2 c)).1) = fun _ ↦ (1 : ℝ) := by
      funext c
      rw [Fin.eq_zero c]
      exact prop1F2_intraSetRollout_even_fst (t + 1) 1 ((prop1F2CounterexampleState t).2.2 0)
    refine ⟨hWNext, ?_⟩
    funext c
    rw [Fin.eq_zero c, prop1F2_intraSetRollout_even_fst (t + 1) 1
      ((prop1F2CounterexampleState t).2.2 0)]
    norm_num [hierFADMMDualUpdate_def, prop1CounterexampleSigma_def]

/-- Unified disproof for `HierF2ADMM` without a step-size constraint: all standing, positivity,
regularity, convexity, strong-convexity, and diverging-schedule hypotheses hold on a single-cluster
strongly convex quadratic instance, yet the `HierF2ADMM` trajectory with $L = 1$ and $\mu = 1/2$
does not converge to any optimal solution of the top-layer consensus problem. -/
theorem proposition_1_hierF2ADMM_counterexample_stepsize :
    ((∀ c : Fin 1, ∀ k : Fin 1, 0 < prop1CounterexampleDkc c k) ∧
      (∀ c : Fin 1, 0 < prop1CounterexampleSigma c) ∧
      (∀ c : Fin 1, ∀ k : Fin 1, 0 < prop1F2SigmaKc c k) ∧
      (0 : ℝ) < 1 / 2 ∧
      (∀ c : Fin 1, ∀ k : Fin 1,
        IsClosed {p : ℝ × ℝ | prop1CounterexampleObj c k p.1 ≤ p.2}) ∧
      (∀ c : Fin 1, ∀ k : Fin 1, ConvexOn ℝ Set.univ (prop1CounterexampleObj c k)) ∧
      (∀ c : Fin 1, ∀ k : Fin 1, StrongConvexOn Set.univ 1 (prop1CounterexampleObj c k))) ∧
    Tendsto (fun t : ℕ ↦ 2 * (t + 1)) atTop atTop ∧
    ¬ ∃ (wStar : ℝ) (WStar : Fin 1 → ℝ),
        IsTopConsensusSolution prop1CounterexampleDkc prop1CounterexampleObj wStar WStar ∧
        Tendsto
          (fun t ↦ hierFADMMCloudAgg prop1CounterexampleSigma
            (prop1F2CounterexampleState t).1 (prop1F2CounterexampleState t).2.1)
          atTop (𝓝 wStar) ∧
        ∀ c : Fin 1, Tendsto (fun t ↦ (prop1F2CounterexampleState t).1 c) atTop (𝓝 (WStar c)) := by
  rcases prop1Counterexample_hypotheses with ⟨hD, hσ, hcl, hconv, hsc⟩
  refine ⟨⟨hD, hσ, fun _ _ ↦ zero_lt_one, by norm_num, hcl, hconv, hsc⟩,
    tendsto_prop1CounterexampleSchedule_atTop, ?_⟩
  rintro ⟨wStar, WStar, hsol, hcloud, _⟩
  have hwStar : wStar = 0 :=
    ((isTopConsensusSolution_prop1Counterexample_iff wStar WStar).mp hsol).1
  have hconst : ∀ t : ℕ,
      hierFADMMCloudAgg prop1CounterexampleSigma
        (prop1F2CounterexampleState t).1 (prop1F2CounterexampleState t).2.1 = 1 := by
    intro t
    rw [(prop1F2CounterexampleState_W_Pi t).1, (prop1F2CounterexampleState_W_Pi t).2,
      hierFADMMCloudAgg_fin_one (by norm_num [prop1CounterexampleSigma_def])]
    norm_num
  simp_rw [hconst, hwStar] at hcloud
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hcloud
  norm_num at h10

/-! ### Counterexample 3: `HierFADMM` Irreducible Client Drift ($L = 2$, all $\mu \in (0, 1/4)$) -/

/-- Number of clients per cluster ($N_1 = 2$) for the $L = 2$ client-drift counterexample. -/
abbrev driftN : Fin 1 → ℕ := fun _ ↦ 2

/-- Definitional expansion of `driftN`. -/
theorem driftN_def : driftN = fun (_ : Fin 1) ↦ 2 := by rfl

/-- Uniform client dataset sizes $D_{11} = D_{21} = 1$ for the client-drift counterexample. -/
def driftCounterexampleDkc : ∀ c : Fin 1, Fin (driftN c) → ℝ := fun _ _ ↦ 1

/-- Definitional expansion of `driftCounterexampleDkc`. -/
theorem driftCounterexampleDkc_def (c : Fin 1) (k : Fin (driftN c)) :
    driftCounterexampleDkc c k = 1 := by rfl

/-- Cluster ADMM penalty parameter $\sigma_1 = 1$ for the client-drift counterexample. -/
def driftCounterexampleSigma : Fin 1 → ℝ := fun _ ↦ 1

/-- Definitional expansion of `driftCounterexampleSigma`. -/
theorem driftCounterexampleSigma_def :
    driftCounterexampleSigma = fun (_ : Fin 1) ↦ (1 : ℝ) := by rfl

/-- Heterogeneous 1D strongly convex quadratic client objectives on $E = \mathbb{R}$:
$f_{11}(w) = \frac{1}{2}(w - 1)^2$ for $k = 0$ and $f_{21}(w) = \frac{3}{2}(w + 1)^2$ for
$k = 1$. -/
noncomputable def driftCounterexampleObj (c : Fin 1) (k : Fin (driftN c)) : ℝ → ℝ :=
  if k = 0 then quadraticClientObj 1 (1 : ℝ) else quadraticClientObj 3 (-1 : ℝ)

/-- Definitional expansion of `driftCounterexampleObj`. -/
theorem driftCounterexampleObj_def (c : Fin 1) (k : Fin (driftN c)) :
    driftCounterexampleObj c k =
      if k = 0 then quadraticClientObj 1 (1 : ℝ) else quadraticClientObj 3 (-1 : ℝ) := by rfl

/-- Evaluation of `driftCounterexampleObj` at client $k = 0$. -/
@[simp]
theorem driftCounterexampleObj_zero (c : Fin 1) :
    driftCounterexampleObj c 0 = quadraticClientObj 1 (1 : ℝ) := by
  simp [driftCounterexampleObj_def]

/-- Evaluation of `driftCounterexampleObj` at client $k = 1$. -/
@[simp]
theorem driftCounterexampleObj_one (c : Fin 1) :
    driftCounterexampleObj c 1 = quadraticClientObj 3 (-1 : ℝ) := by
  simp [driftCounterexampleObj_def]

/-- In the client-drift counterexample, `clusterSize` equals $2$. -/
@[simp]
theorem driftCounterexample_clusterSize (c : Fin 1) :
    clusterSize driftCounterexampleDkc c = 2 := by
  rw [clusterSize_def]
  have hN : driftN c = 2 := rfl
  change ∑ k : Fin 2, (1 : ℝ) = 2
  norm_num

/-- In the client-drift counterexample, `totalSize` equals $2$. -/
theorem driftCounterexample_totalSize : totalSize driftCounterexampleDkc = 2 := by
  rw [totalSize_fin_one, driftCounterexample_clusterSize]

private theorem strongConvexOn_one_of_three (wStar : ℝ) :
    StrongConvexOn Set.univ 1 (quadraticClientObj 3 wStar) := by
  refine ⟨convex_univ, fun u hu v hv a b ha hb hab ↦ ?_⟩
  have hsc := (strongConvexOn_quadraticClientObj 3 wStar).2 hu hv ha hb hab
  have hdiff : 0 ≤ a * b * ‖u - v‖ ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  linarith

/-- All standing and convexity hypotheses hold for the client-drift counterexample instance:
positive dataset sizes, positive ADMM penalty $\sigma_1 > 0$, closed epigraphs, convexity, and
$1$-strong convexity for every client. -/
theorem driftCounterexample_hypotheses :
    (∀ c : Fin 1, ∀ k : Fin (driftN c), 0 < driftCounterexampleDkc c k) ∧
      (∀ c : Fin 1, 0 < driftCounterexampleSigma c) ∧
      (∀ c : Fin 1, ∀ k : Fin (driftN c),
        IsClosed {p : ℝ × ℝ | driftCounterexampleObj c k p.1 ≤ p.2}) ∧
      (∀ c : Fin 1, ∀ k : Fin (driftN c),
        ConvexOn ℝ Set.univ (driftCounterexampleObj c k)) ∧
      (∀ c : Fin 1, ∀ k : Fin (driftN c),
        StrongConvexOn Set.univ 1 (driftCounterexampleObj c k)) := by
  refine ⟨fun _ _ ↦ zero_lt_one, fun _ ↦ zero_lt_one, ?_, ?_, ?_⟩
  · intro c k
    rw [driftCounterexampleObj_def]
    split_ifs
    · exact isClosed_epigraph_quadraticClientObj 1 (1 : ℝ)
    · exact isClosed_epigraph_quadraticClientObj 3 (-1 : ℝ)
  · intro c k
    rw [driftCounterexampleObj_def]
    split_ifs
    · exact convexOn_quadraticClientObj zero_le_one (1 : ℝ)
    · exact convexOn_quadraticClientObj (by norm_num) (-1 : ℝ)
  · intro c k
    rw [driftCounterexampleObj_def]
    split_ifs
    · exact strongConvexOn_quadraticClientObj 1 (1 : ℝ)
    · exact strongConvexOn_one_of_three (-1 : ℝ)

/-- Closed-form expression for the global objective of the client-drift counterexample:
$F(w) = (w + 1/2)^2 + 3/4$. -/
theorem globalObj_driftCounterexample (w : ℝ) :
    globalObj driftCounterexampleDkc driftCounterexampleObj w = (w + 1 / 2) ^ 2 + 3 / 4 := by
  rw [globalObj_def, Fin.sum_univ_one, driftCounterexample_clusterSize,
    driftCounterexample_totalSize, div_self two_ne_zero, one_mul, intraSetObj_def,
    driftCounterexample_clusterSize]
  change ∑ k : Fin 2, (driftCounterexampleDkc 0 k / 2) * driftCounterexampleObj 0 k w =
    (w + 1 / 2) ^ 2 + 3 / 4
  rw [Fin.sum_univ_two]
  simp only [driftCounterexampleDkc_def, driftCounterexampleObj_zero, driftCounterexampleObj_one,
    quadraticClientObj_def, Real.norm_eq_abs, sq_abs]
  ring

/-- The unique solution of the top-layer consensus problem for the client-drift counterexample
instance is $w^* = -1/2$ and $W_c^* = -1/2$. -/
theorem isTopConsensusSolution_driftCounterexample_iff (wStar : ℝ) (WStar : Fin 1 → ℝ) :
    IsTopConsensusSolution driftCounterexampleDkc driftCounterexampleObj wStar WStar ↔
      wStar = -1 / 2 ∧ ∀ c : Fin 1, WStar c = -1 / 2 := by
  rw [isTopConsensusSolution_iff_isGlobalMinimizer, isGlobalMinimizer_iff]
  simp_rw [globalObj_driftCounterexample]
  constructor
  · rintro ⟨hW, hmin⟩
    have hle : (wStar + 1 / 2) ^ 2 + 3 / 4 ≤ ((-1 / 2 : ℝ) + 1 / 2) ^ 2 + 3 / 4 := hmin (-1 / 2)
    have hsq : (wStar + 1 / 2) ^ 2 ≤ 0 := by linarith
    have hzero : wStar + 1 / 2 = 0 := sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
    have hw : wStar = -1 / 2 := by linarith
    exact ⟨hw, fun c ↦ by rw [hW c, hw]⟩
  · rintro ⟨rfl, hW⟩
    refine ⟨hW, fun u ↦ ?_⟩
    nlinarith [sq_nonneg (u + 1 / 2)]

/-- Linear contraction factor $1 - 6\mu + 10\mu^2$ of one $L = 2$ intra-set `HierFADMM` step on
the client-drift counterexample. -/
def driftContraction (μ : ℝ) : ℝ := 1 - 6 * μ + 10 * μ ^ 2

/-- Definitional expansion of `driftContraction`. -/
theorem driftContraction_def (μ : ℝ) : driftContraction μ = 1 - 6 * μ + 10 * μ ^ 2 := by rfl

/-- Constant affine offset $-\mu((2 - 3\mu)(\pi - w) + (2 - 5\mu))$ of one $L = 2$ intra-set
`HierFADMM` step on the client-drift counterexample. -/
def driftOffset (μ w π_c : ℝ) : ℝ := -μ * ((2 - 3 * μ) * (π_c - w) + (2 - 5 * μ))

/-- Definitional expansion of `driftOffset`. -/
theorem driftOffset_def (μ w π_c : ℝ) :
    driftOffset μ w π_c = -μ * ((2 - 3 * μ) * (π_c - w) + (2 - 5 * μ)) := by rfl

/-- Fixed point of the $L = 2$ intra-set affine map `u ↦ driftContraction μ * u + driftOffset μ w
π_c` on the client-drift counterexample. -/
noncomputable def driftFixedPt (μ w π_c : ℝ) : ℝ :=
  driftOffset μ w π_c / (1 - driftContraction μ)

/-- Definitional expansion of `driftFixedPt`. -/
theorem driftFixedPt_def (μ w π_c : ℝ) :
    driftFixedPt μ w π_c = driftOffset μ w π_c / (1 - driftContraction μ) := by rfl

/-- Exact affine formula for one $L = 2$ intra-set `HierFADMM` step on the client-drift
counterexample. -/
theorem hierFADMMIntraSetStep_driftCounterexample (μ w π_c u : ℝ) :
    hierFADMMIntraSetStep driftCounterexampleDkc driftCounterexampleObj
        driftCounterexampleSigma μ 2 0 w π_c u =
      driftContraction μ * u + driftOffset μ w π_c := by
  rw [hierFADMMIntraSetStep_def, hierFedEdgeAgg_def, driftCounterexample_clusterSize]
  rw [Fin.sum_univ_two]
  have hstep0 : ∀ v : ℝ,
      hierFADMMLocalStep driftCounterexampleDkc driftCounterexampleObj
          driftCounterexampleSigma μ 0 0 w π_c v =
        (1 - 2 * μ) * v - μ * (π_c - w - 1) := by
    intro v
    rw [hierFADMMLocalStep_def, driftCounterexample_totalSize]
    simp only [driftCounterexampleDkc_def, driftCounterexampleSigma_def,
      driftCounterexampleObj_zero, gradient_quadraticClientObj, smul_eq_mul]
    norm_num
    ring
  have hstep1 : ∀ v : ℝ,
      hierFADMMLocalStep driftCounterexampleDkc driftCounterexampleObj
          driftCounterexampleSigma μ 0 1 w π_c v =
        (1 - 4 * μ) * v - μ * (π_c - w + 3) := by
    intro v
    rw [hierFADMMLocalStep_def, driftCounterexample_totalSize]
    simp only [driftCounterexampleDkc_def, driftCounterexampleSigma_def, driftCounterexampleObj_one,
      gradient_quadraticClientObj, smul_eq_mul]
    norm_num
    ring
  rw [hierFADMMLocalRollout_succ, hierFADMMLocalRollout_one, hstep0, hstep0,
    hierFADMMLocalRollout_succ, hierFADMMLocalRollout_one, hstep1, hstep1]
  simp only [driftCounterexampleDkc_def, smul_eq_mul, driftContraction_def, driftOffset_def]
  ring

/-- For every $\mu \in (0, 1/4)$, the $L = 2$ intra-set contraction factor satisfies
$0 < \mathrm{driftContraction}(\mu) < 1$. -/
theorem driftContraction_bounds {μ : ℝ} (hμ0 : 0 < μ) (hμ4 : μ < 1 / 4) :
    0 < driftContraction μ ∧ driftContraction μ < 1 := by
  rw [driftContraction_def]
  constructor
  · nlinarith [sq_nonneg (μ - 3 / 10)]
  · nlinarith

/-- Closed-form $\tau$-step rollout of `HierFADMM` ($L = 2$) on the client-drift counterexample
for every $\mu \in (0, 1/4)$. -/
theorem hierFADMMIntraSetRollout_driftCounterexample (μ : ℝ) (hμ0 : 0 < μ) (hμ4 : μ < 1 / 4)
    (τ : ℕ) (w π_c wInit : ℝ) :
    hierFADMMIntraSetRollout driftCounterexampleDkc driftCounterexampleObj
        driftCounterexampleSigma μ 2 τ 0 w π_c wInit =
      driftFixedPt μ w π_c + driftContraction μ ^ τ * (wInit - driftFixedPt μ w π_c) := by
  have hlt1 : driftContraction μ < 1 := (driftContraction_bounds hμ0 hμ4).2
  have hne : 1 - driftContraction μ ≠ 0 := by linarith
  induction τ with
  | zero => simp [hierFADMMIntraSetRollout_zero]
  | succ τ ih =>
    rw [hierFADMMIntraSetRollout_succ, hierFADMMIntraSetStep_driftCounterexample, ih,
      driftFixedPt_def, pow_succ']
    field_simp
    ring

/-- At the unique global optimum $(w^*, \pi^*) = (-1/2, 0)$, the $L = 2$ intra-set fixed point is
strictly greater than $-1/2$ for every $\mu \in (0, 1/4)$, quantifying the irreducible client
drift. -/
theorem driftFixedPt_at_opt_gt {μ : ℝ} (hμ0 : 0 < μ) (hμ4 : μ < 1 / 4) :
    -1 / 2 < driftFixedPt μ (-1 / 2) 0 := by
  have hlt1 : driftContraction μ < 1 := (driftContraction_bounds hμ0 hμ4).2
  have hden : 0 < 1 - driftContraction μ := by linarith
  rw [driftFixedPt_def, lt_div_iff₀ hden, driftContraction_def, driftOffset_def]
  nlinarith

/-- Universal $L = 2$ client-drift disproof for `HierFADMM`: for every learning rate
$\mu \in (0, 1/4)$, every diverging schedule $\tau(t) \to \infty$, and every trajectory
$(W^t, \Pi^t)$ evolving according to `hierFADMMGlobalStep`, the iterates cannot converge to any
optimal solution of the top-layer consensus problem. -/
theorem proposition_1_hierFADMM_counterexample_clientDrift {μ : ℝ} (hμ0 : 0 < μ) (hμ4 : μ < 1 / 4)
    {τ : ℕ → ℕ} (hτ : Tendsto τ atTop atTop) (W Pi : ℕ → Fin 1 → ℝ)
    (hStep : ∀ t : ℕ,
      let step := hierFADMMGlobalStep driftCounterexampleDkc driftCounterexampleObj
        driftCounterexampleSigma μ 2 (τ t) (W t) (Pi t)
      W (t + 1) = step.2.1 ∧ Pi (t + 1) = step.2.2) :
    ¬ ∃ (wStar : ℝ) (WStar : Fin 1 → ℝ),
        IsTopConsensusSolution driftCounterexampleDkc driftCounterexampleObj wStar WStar ∧
        Tendsto (fun t ↦ hierFADMMCloudAgg driftCounterexampleSigma (W t) (Pi t)) atTop
          (𝓝 wStar) ∧
        ∀ c : Fin 1, Tendsto (fun t ↦ W t c) atTop (𝓝 (WStar c)) := by
  rintro ⟨wStar, WStar, hsol, hcloud, hW⟩
  rcases (isTopConsensusSolution_driftCounterexample_iff wStar WStar).mp hsol with ⟨hwStar, hWStar⟩
  have hW0 : Tendsto (fun t ↦ W t 0) atTop (𝓝 (-1 / 2 : ℝ)) := by
    simpa [hWStar 0] using hW 0
  have hwLim : Tendsto (fun t ↦ hierFADMMCloudAgg driftCounterexampleSigma (W t) (Pi t)) atTop
      (𝓝 (-1 / 2 : ℝ)) := by
    simpa [hwStar] using hcloud
  have hcloud_eq : ∀ t : ℕ,
      hierFADMMCloudAgg driftCounterexampleSigma (W t) (Pi t) = W t 0 + Pi t 0 := by
    intro t
    rw [hierFADMMCloudAgg_fin_one (by norm_num [driftCounterexampleSigma_def])]
    simp [driftCounterexampleSigma_def]
  have hPiLim : Tendsto (fun t ↦ Pi t 0) atTop (𝓝 (0 : ℝ)) := by
    have hsub := hwLim.sub hW0
    have hzero : (-1 / 2 : ℝ) - (-1 / 2 : ℝ) = 0 := by norm_num
    rw [hzero] at hsub
    refine hsub.congr fun t ↦ ?_
    rw [hcloud_eq t]
    ring
  have hfpLim :
      Tendsto
        (fun t ↦ driftFixedPt μ (hierFADMMCloudAgg driftCounterexampleSigma (W t) (Pi t)) (Pi t 0))
        atTop (𝓝 (driftFixedPt μ (-1 / 2) 0)) := by
    simp only [driftFixedPt_def, driftOffset_def]
    exact
      ((((hPiLim.sub hwLim).const_mul (2 - 3 * μ)).add
        tendsto_const_nhds).const_mul (-μ)).div_const (1 - driftContraction μ)
  have hbounds := driftContraction_bounds hμ0 hμ4
  have habs : |driftContraction μ| < 1 := by
    rw [abs_of_pos hbounds.1]
    exact hbounds.2
  have hpowLim : Tendsto (fun t : ℕ ↦ driftContraction μ ^ (τ t)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_pow_comp_atTop_zero habs hτ
  have hnextLim : Tendsto (fun t ↦ W (t + 1) 0) atTop (𝓝 (driftFixedPt μ (-1 / 2) 0)) := by
    have hprod :
        Tendsto
          (fun t ↦
            driftFixedPt μ (hierFADMMCloudAgg driftCounterexampleSigma (W t) (Pi t)) (Pi t 0) +
              driftContraction μ ^ (τ t) *
                (hierFADMMCloudAgg driftCounterexampleSigma (W t) (Pi t) -
                  driftFixedPt μ (hierFADMMCloudAgg driftCounterexampleSigma (W t) (Pi t))
                    (Pi t 0)))
          atTop
          (𝓝 (driftFixedPt μ (-1 / 2) 0 + 0 * (-1 / 2 - driftFixedPt μ (-1 / 2) 0))) :=
      hfpLim.add (hpowLim.mul (hwLim.sub hfpLim))
    rw [zero_mul, add_zero] at hprod
    refine hprod.congr fun t ↦ ?_
    have hWt : W (t + 1) 0 =
        hierFADMMIntraSetRollout driftCounterexampleDkc driftCounterexampleObj
          driftCounterexampleSigma μ 2 (τ t) 0
          (hierFADMMCloudAgg driftCounterexampleSigma (W t) (Pi t)) (Pi t 0)
          (hierFADMMCloudAgg driftCounterexampleSigma (W t) (Pi t)) := by
      have h1 := congrFun (hStep t).1 0
      simpa [hierFADMMGlobalStep_def] using h1
    rw [hWt, hierFADMMIntraSetRollout_driftCounterexample μ hμ0 hμ4]
  have hshiftLim : Tendsto (fun t ↦ W (t + 1) 0) atTop (𝓝 (-1 / 2 : ℝ)) :=
    (tendsto_add_atTop_iff_nat 1).mpr hW0
  have heq : driftFixedPt μ (-1 / 2) 0 = -1 / 2 := tendsto_nhds_unique hnextLim hshiftLim
  have hgt : -1 / 2 < driftFixedPt μ (-1 / 2) 0 := driftFixedPt_at_opt_gt hμ0 hμ4
  linarith

/-- Specialization of the $L = 2$ client-drift disproof to the benchmark learning rate
$\mu = 0.01$. -/
theorem proposition_1_hierFADMM_counterexample_clientDrift_table1Mu
    {τ : ℕ → ℕ} (hτ : Tendsto τ atTop atTop) (W Pi : ℕ → Fin 1 → ℝ)
    (hStep : ∀ t : ℕ,
      let step := hierFADMMGlobalStep driftCounterexampleDkc driftCounterexampleObj
        driftCounterexampleSigma table1LearningRate 2 (τ t) (W t) (Pi t)
      W (t + 1) = step.2.1 ∧ Pi (t + 1) = step.2.2) :
    ¬ ∃ (wStar : ℝ) (WStar : Fin 1 → ℝ),
        IsTopConsensusSolution driftCounterexampleDkc driftCounterexampleObj wStar WStar ∧
        Tendsto (fun t ↦ hierFADMMCloudAgg driftCounterexampleSigma (W t) (Pi t)) atTop
          (𝓝 wStar) ∧
        ∀ c : Fin 1, Tendsto (fun t ↦ W t c) atTop (𝓝 (WStar c)) :=
  proposition_1_hierFADMM_counterexample_clientDrift
    (by change (0 : ℝ) < 0.01; norm_num)
    (by change (0.01 : ℝ) < 1 / 4; norm_num) hτ W Pi hStep

/-- Joint standing-hypothesis and trajectory witness for the $L = 2$ client-drift disproof at the
Table I learning rate $\mu = 0.01$: all standing positivity, closed-epigraph, convexity, and
strong-convexity hypotheses hold, there exists a diverging schedule $\tau(t) = t + 1 \to \infty$
and an explicit `HierFADMM` trajectory $(W^t, \Pi^t)$, and the trajectory does not converge to any
solution of the top-layer consensus problem. -/
theorem proposition_1_hierFADMM_counterexample_clientDrift_witness :
    ((∀ c : Fin 1, ∀ k : Fin (driftN c), 0 < driftCounterexampleDkc c k) ∧
      (∀ c : Fin 1, 0 < driftCounterexampleSigma c) ∧
      (∀ c : Fin 1, ∀ k : Fin (driftN c),
        IsClosed {p : ℝ × ℝ | driftCounterexampleObj c k p.1 ≤ p.2}) ∧
      (∀ c : Fin 1, ∀ k : Fin (driftN c), ConvexOn ℝ Set.univ (driftCounterexampleObj c k)) ∧
      (∀ c : Fin 1, ∀ k : Fin (driftN c),
        StrongConvexOn Set.univ 1 (driftCounterexampleObj c k))) ∧
    0 < table1LearningRate ∧
    table1LearningRate < 1 / 4 ∧
    ∃ (τ : ℕ → ℕ) (W Pi : ℕ → Fin 1 → ℝ),
      Tendsto τ atTop atTop ∧
      (∀ t : ℕ,
        let step := hierFADMMGlobalStep driftCounterexampleDkc driftCounterexampleObj
          driftCounterexampleSigma table1LearningRate 2 (τ t) (W t) (Pi t)
        W (t + 1) = step.2.1 ∧ Pi (t + 1) = step.2.2) ∧
      ¬ ∃ (wStar : ℝ) (WStar : Fin 1 → ℝ),
          IsTopConsensusSolution driftCounterexampleDkc driftCounterexampleObj wStar WStar ∧
          Tendsto (fun t ↦ hierFADMMCloudAgg driftCounterexampleSigma (W t) (Pi t)) atTop
            (𝓝 wStar) ∧
          ∀ c : Fin 1, Tendsto (fun t ↦ W t c) atTop (𝓝 (WStar c)) := by
  let τ : ℕ → ℕ := fun t ↦ t + 1
  let step : ℕ → (Fin 1 → ℝ) × (Fin 1 → ℝ) → (Fin 1 → ℝ) × (Fin 1 → ℝ) := fun t st ↦
    let next := hierFADMMGlobalStep driftCounterexampleDkc driftCounterexampleObj
      driftCounterexampleSigma table1LearningRate 2 (τ t) st.1 st.2
    (next.2.1, next.2.2)
  let traj : ℕ → (Fin 1 → ℝ) × (Fin 1 → ℝ) :=
    Nat.rec (fun _ ↦ 0, fun _ ↦ 0) (fun t st ↦ step t st)
  let W : ℕ → Fin 1 → ℝ := fun t ↦ (traj t).1
  let Pi : ℕ → Fin 1 → ℝ := fun t ↦ (traj t).2
  have hτ : Tendsto τ atTop atTop :=
    tendsto_atTop_mono (fun t : ℕ ↦ by dsimp [τ]; omega) tendsto_id
  have hStep : ∀ t : ℕ,
      let s := hierFADMMGlobalStep driftCounterexampleDkc driftCounterexampleObj
        driftCounterexampleSigma table1LearningRate 2 (τ t) (W t) (Pi t)
      W (t + 1) = s.2.1 ∧ Pi (t + 1) = s.2.2 :=
    fun _ ↦ ⟨rfl, rfl⟩
  refine ⟨driftCounterexample_hypotheses, table1LearningRate_pos,
    by rw [table1LearningRate_def]; norm_num, τ, W, Pi, hτ, hStep,
    proposition_1_hierFADMM_counterexample_clientDrift_table1Mu hτ W Pi hStep⟩

end Papers.arxiv_2409_18796
