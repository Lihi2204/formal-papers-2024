module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunus Emre Demirci, Ali Devran Kara, Serdar
   Yüksel, "Refined Bounds on Near Optimality Finite Window Policies in POMDPs and Their
   Reinforcement Learning", arXiv:2409.04351, https://arxiv.org/abs/2409.04351v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Control.BellmanDuality
public import PaperLib.Probability.MarkovChain.HarrisErgodic
public import PaperLib.Probability.StochasticApproximation.QLearning
public import Papers.arxiv_2409_04351.HilbertContraction
public import Papers.arxiv_2409_04351.WassersteinContraction

/-!
# Finite-Window Q-Learning and Near-Optimality of Q-Greedy Policies

Formalizes Section 7 (`L1291–1375`) of Demirci, Kara, and Yüksel (`arXiv:2409.04351v1`) under
standard Lean axioms:
- `qLearningStepSize`, `qLearningStep`, `explorationActionMeasure`, `explorationStep`,
  `explorationKernel`, and `QLearningExplorationAssump`: asynchronous finite-window Q-learning
  iteration (`eq. Q_l_alg_finite`) and exploration / positive Harris recurrence assumptions
  (`Assumption Q_assumption_finite`).
- `approxQBellmanOp`, `contractingWith_approxQBellmanOp`, `approxOptimalQ`,
  `approxOptimalValue_eq_inf_approxOptimalQ`, `IsQGreedyPolicy`, and
  `approxOptimalValue_eq_qGreedyPolicy`: Q-Bellman contraction, unique fixed point $Q^*$,
  equivalence $J_\beta^N(I) = \min_u Q^*(I, u)$, and optimality of Q-greedy policies.
- `qGreedyPolicy_loss_le_wasserstein_geometric`, `qGreedyPolicy_loss_tendsto_zero_of_wasserstein`,
  `qGreedyPolicy_loss_le_hilbert_geometric`, and `qGreedyPolicy_loss_tendsto_zero_of_hilbert`:
  geometric near-optimality bounds and asymptotic convergence to zero for Q-greedy policies
  under Wasserstein and Hilbert projective filter stability.
- `approxWindowMDPKernel`, `approxOptimalQ_eq_mdpOptimalQValue`, and
  `eventually_isQGreedyPolicy_of_tendsto`: bridge between `approxOptimalQ` and the finite MDP
  Q-Bellman optimality operator `mdpOptimalQValue` (`BellmanDuality`), plus eventual Q-greediness
  of any convergent Q-table sequence.

(The Section 8.2 machine repair case studies live in `MachineRepair.lean`, and trajectory-level
almost-sure Q-learning convergence under `QLearningExplorationAssump` lives in
`LearningChain.lean`.)

## Main declarations

- `Papers.arxiv_2409_04351.qLearningStepSize`, `Papers.arxiv_2409_04351.qLearningStep`,
  `Papers.arxiv_2409_04351.explorationKernel`,
  `Papers.arxiv_2409_04351.QLearningExplorationAssump`: finite-window Q-learning update,
  exploration Markov kernel, and positive Harris recurrence assumptions.
- `Papers.arxiv_2409_04351.approxQBellmanOp`, `Papers.arxiv_2409_04351.approxOptimalQ`,
  `Papers.arxiv_2409_04351.IsQGreedyPolicy`: Q-Bellman operator, fixed point, and Q-greedy policy.
- `Papers.arxiv_2409_04351.qGreedyPolicy_loss_le_wasserstein_geometric`,
  `Papers.arxiv_2409_04351.qGreedyPolicy_loss_le_hilbert_geometric`: near-optimality of Q-greedy
  policies.
- `Papers.arxiv_2409_04351.approxWindowMDPKernel`,
  `Papers.arxiv_2409_04351.approxOptimalQ_eq_mdpOptimalQValue`,
  `Papers.arxiv_2409_04351.eventually_isQGreedyPolicy_of_tendsto`: finite MDP Q-Bellman duality
  and eventual Q-greediness.

## Source correspondence

Labels refer to `Refined_Window_L.tex` (`arXiv:2409.04351v1`):
- Equation `\label{Q_l_alg_finite}` (`L1307–1313`): `qLearningStep`.
- Assumption `\label{Q_assumption_finite}` (`L1319–1337`): `qLearningStepSize`,
  `explorationKernel`, `QLearningExplorationAssump`.
- Theorem `L1338–1363` and Remark `L1364–1369`: `approxQBellmanOp`, `approxOptimalQ`,
  `approxOptimalValue_eq_inf_approxOptimalQ`, `IsQGreedyPolicy`,
  `qGreedyPolicy_loss_le_wasserstein_geometric`, `qGreedyPolicy_loss_le_hilbert_geometric`,
  `eventually_isQGreedyPolicy_of_tendsto`.

## Formalization Notes

None in Section 7 (Section 8.2 discrepancies are documented in `MachineRepair.lean`, `Errata.lean`,
and `Papers/arxiv_2409_04351/README.md`).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology BigOperators BoundedContinuousFunction

namespace Papers.arxiv_2409_04351

/-! ### Section 7: Finite-Window Q-Learning and Near-Optimality of Q-Greedy Policies -/

section FiniteWindowQLearning

section StepSize

variable {Y U : Type*}

/-- Asynchronous visitation-count learning rate $\alpha_t(I, u)$ equal to
$(1 + \sum_{k=0}^t \mathbf{1}_{\{I_k = I, u_k = u\}})^{-1}$ when $(I_t, u_t) = (I, u)$ and $0$
otherwise. -/
noncomputable def qLearningStepSize {N : ℕ}
    (trajI : ℕ → InfoWindow Y U N) (trajU : ℕ → U) (t : ℕ)
    (I : InfoWindow Y U N) (u : U) : ℝ := by
  classical
  exact if trajI t = I ∧ trajU t = u then
    1 / (1 + (((Finset.range (t + 1)).filter fun k ↦ trajI k = I ∧ trajU k = u).card : ℝ))
  else 0

lemma qLearningStepSize_of_mem {N : ℕ}
    (trajI : ℕ → InfoWindow Y U N) (trajU : ℕ → U) {t : ℕ}
    {I : InfoWindow Y U N} {u : U} (ht : trajI t = I ∧ trajU t = u) :
    qLearningStepSize trajI trajU t I u =
      1 / (1 + ∑ k ∈ Finset.range (t + 1),
        ({k' : ℕ | trajI k' = I ∧ trajU k' = u}.indicator (fun _ ↦ (1 : ℝ)) k)) := by
  classical
  unfold qLearningStepSize
  simp only [ht, and_self, ↓reduceIte]
  congr 2
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : trajI k = I ∧ trajU k = u <;> simp [hk]

lemma qLearningStepSize_of_notMem {N : ℕ}
    (trajI : ℕ → InfoWindow Y U N) (trajU : ℕ → U) {t : ℕ}
    {I : InfoWindow Y U N} {u : U} (ht : ¬ (trajI t = I ∧ trajU t = u)) :
    qLearningStepSize trajI trajU t I u = 0 := by
  classical
  unfold qLearningStepSize
  simp only [ht, ↓reduceIte]

lemma qLearningStepSize_nonneg {N : ℕ}
    (trajI : ℕ → InfoWindow Y U N) (trajU : ℕ → U) (t : ℕ)
    (I : InfoWindow Y U N) (u : U) :
    0 ≤ qLearningStepSize trajI trajU t I u := by
  classical
  unfold qLearningStepSize; split_ifs
  · positivity
  · exact le_rfl

lemma qLearningStepSize_le_one {N : ℕ}
    (trajI : ℕ → InfoWindow Y U N) (trajU : ℕ → U) (t : ℕ)
    (I : InfoWindow Y U N) (u : U) :
    qLearningStepSize trajI trajU t I u ≤ 1 := by
  classical
  unfold qLearningStepSize; split_ifs
  · have hden : (1 : ℝ) ≤
        1 + (((Finset.range (t + 1)).filter fun k ↦ trajI k = I ∧ trajU k = u).card : ℝ) := by
      linarith [Nat.cast_nonneg (α := ℝ)
        (((Finset.range (t + 1)).filter fun k ↦ trajI k = I ∧ trajU k = u).card)]
    exact div_le_one_of_le₀ hden (by linarith)
  · exact zero_le_one

end StepSize

/-- Dirac belief $\delta_x \in \mathcal{P}(\mathbb{X})$ at state $x \in \mathbb{X}$. -/
noncomputable def pointBelief {X : Type*} [MeasurableSpace X] (x : X) : BeliefSpace X :=
  ⟨Measure.dirac x, inferInstance⟩

@[simp] lemma pointBelief_coe {X : Type*} [MeasurableSpace X] (x : X) :
    ((pointBelief x : BeliefSpace X) : Measure X) = Measure.dirac x := by
  unfold pointBelief; rfl

variable {X Y U : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]

/-- One-step asynchronous finite-window Q-learning update on `InfoWindow Y U N × U → ℝ` with
step-size table `α`, realized next observation `yNext`, and discount factor `β`. -/
noncomputable def qLearningStep [MeasurableSingletonClass Y] [Fintype U] [Nonempty U]
    (m : POMDPModel X Y U) (zStar : BeliefSpace X) (β : ℝ) {N : ℕ}
    (α : InfoWindow Y U N → U → ℝ) (yNext : Y)
    (Q : InfoWindow Y U N → U → ℝ) (I : InfoWindow Y U N) (u : U) : ℝ :=
  (1 - α I u) * Q I u +
    α I u * (approxWindowCost m zStar I u +
      β * Finset.univ.inf' Finset.univ_nonempty fun v : U ↦ Q (shiftInfoWindow I u yNext) v)

lemma qLearningStep_def [MeasurableSingletonClass Y] [Fintype U] [Nonempty U]
    (m : POMDPModel X Y U) (zStar : BeliefSpace X) (β : ℝ) {N : ℕ}
    (α : InfoWindow Y U N → U → ℝ) (yNext : Y)
    (Q : InfoWindow Y U N → U → ℝ) (I : InfoWindow Y U N) (u : U) :
    qLearningStep m zStar β α yNext Q I u =
      (1 - α I u) * Q I u + α I u * (approxWindowCost m zStar I u +
        β * Finset.univ.inf' Finset.univ_nonempty fun v : U ↦ Q (shiftInfoWindow I u yNext) v) := by
  unfold qLearningStep; rfl

lemma qLearningStep_of_alpha_eq_zero [MeasurableSingletonClass Y]
    [Fintype U] [Nonempty U] (m : POMDPModel X Y U) (zStar : BeliefSpace X) (β : ℝ) {N : ℕ}
    {α : InfoWindow Y U N → U → ℝ} (yNext : Y) (Q : InfoWindow Y U N → U → ℝ)
    {I : InfoWindow Y U N} {u : U} (hα : α I u = 0) :
    qLearningStep m zStar β α yNext Q I u = Q I u := by
  simp [qLearningStep_def, hα]

/-- Exploration action probability measure $\sum_{u \in \mathbb{U}} \sigma(u) \delta_u$ on `U`. -/
noncomputable def explorationActionMeasure [Fintype U] (σ : U → ℝ) : Measure U :=
  ∑ u : U, ENNReal.ofReal (σ u) • Measure.dirac u

lemma explorationActionMeasure_def [Fintype U] (σ : U → ℝ) :
    explorationActionMeasure σ = ∑ u : U, ENNReal.ofReal (σ u) • Measure.dirac u := by
  unfold explorationActionMeasure; rfl

lemma isFiniteMeasure_explorationActionMeasure [Fintype U] (σ : U → ℝ) :
    IsFiniteMeasure (explorationActionMeasure σ) where
  measure_univ_lt_top := by
    simp only [explorationActionMeasure, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
      Pi.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top

lemma isProbabilityMeasure_explorationActionMeasure [Fintype U] {σ : U → ℝ}
    (hσ₀ : ∀ u : U, 0 ≤ σ u) (hσ₁ : ∑ u : U, σ u = 1) :
    IsProbabilityMeasure (explorationActionMeasure σ) where
  measure_univ := by
    simp only [explorationActionMeasure, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
      Pi.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun u _ ↦ hσ₀ u), hσ₁, ENNReal.ofReal_one]

/-- One-step state distribution transition
$\sum_{u \in \mathbb{U}} \sigma(u) (\mathcal{T}_u \circ_m z)$ induced by a randomized exploration
policy selecting action $u$ with probability $\sigma(u)$. -/
noncomputable def explorationStep [Fintype U]
    (m : POMDPModel X Y U) (σ : U → ℝ) (z : BeliefSpace X) : Measure X :=
  ∑ u : U, ENNReal.ofReal (σ u) • ((beliefStep m z u : BeliefSpace X) : Measure X)

lemma explorationStep_def [Fintype U]
    (m : POMDPModel X Y U) (σ : U → ℝ) (z : BeliefSpace X) :
    explorationStep m σ z =
      ∑ u : U, ENNReal.ofReal (σ u) • ((beliefStep m z u : BeliefSpace X) : Measure X) := by
  unfold explorationStep; rfl

/-- True state Markov kernel $\sum_{u \in \mathbb{U}} \sigma(u) \mathcal{T}(\cdot \mid x, u)$
on `X` induced by a randomized memoryless exploration policy $\sigma$. -/
noncomputable def explorationKernel [Fintype U]
    (m : POMDPModel X Y U) (σ : U → ℝ) : Kernel X X :=
  m.transKernel ∘ₖ (Kernel.id ×ₖ Kernel.const X (explorationActionMeasure σ))

lemma isMarkovKernel_explorationKernel [Fintype U] (m : POMDPModel X Y U) {σ : U → ℝ}
    (hσ₀ : ∀ u : U, 0 ≤ σ u) (hσ₁ : ∑ u : U, σ u = 1) :
    IsMarkovKernel (explorationKernel m σ) := by
  have : IsProbabilityMeasure (explorationActionMeasure σ) :=
    isProbabilityMeasure_explorationActionMeasure hσ₀ hσ₁
  unfold explorationKernel
  infer_instance

lemma explorationKernel_apply [Fintype U] (m : POMDPModel X Y U) (σ : U → ℝ)
    (x : X) {A : Set X} (hA : MeasurableSet A) :
    explorationKernel m σ x A = ∑ u : U, ENNReal.ofReal (σ u) * actionKernel m u x A := by
  have : IsFiniteMeasure (explorationActionMeasure σ) :=
    isFiniteMeasure_explorationActionMeasure σ
  rw [explorationKernel, Kernel.comp_apply' _ _ _ hA,
    Kernel.lintegral_id_prod (m.transKernel.measurable_coe hA), Kernel.const_apply]
  rw [explorationActionMeasure, lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hm : Measurable fun a : U ↦ m.transKernel (x, a) A :=
    (m.transKernel.measurable_coe hA).comp (measurable_const.prodMk measurable_id)
  rw [lintegral_smul_measure, lintegral_dirac' u hm, smul_eq_mul, actionKernel_apply]

lemma explorationKernel_comp_eq_explorationStep [Fintype U] (m : POMDPModel X Y U)
    (σ : U → ℝ) (z : BeliefSpace X) :
    (explorationKernel m σ) ∘ₘ (z : Measure X) = explorationStep m σ z := by
  ext A hA
  rw [Measure.bind_apply hA (explorationKernel m σ).measurable.aemeasurable]
  simp_rw [explorationKernel_apply m σ _ hA]
  rw [lintegral_finsetSum _ fun u _ ↦
    ((actionKernel m u).measurable_coe hA).const_mul (ENNReal.ofReal (σ u))]
  rw [explorationStep_def, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [lintegral_const_mul _ ((actionKernel m u).measurable_coe hA), FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, beliefStep_coe,
    Measure.bind_apply hA (actionKernel m u).measurable.aemeasurable]

/-- Exploration, positive Harris recurrence, and observation positivity assumptions for
finite-window Q-learning (`Assumption Q_assumption_finite`). -/
structure QLearningExplorationAssump [Fintype U]
    (m : POMDPModel X Y U) where
  /-- Exploration action probabilities $\sigma(u) > 0$. -/
  sigma : U → ℝ
  /-- Strict positivity of every exploration action probability. -/
  sigma_pos : ∀ u : U, 0 < sigma u
  /-- Normalization $\sum_{u \in \mathbb{U}} \sigma(u) = 1$. -/
  sum_sigma : ∑ u : U, sigma u = 1
  /-- Stationary invariant probability measure $\pi_\gamma^*$ of the true state process under
  $\sigma$. -/
  invariantMeasure : BeliefSpace X
  /-- Invariance of $\pi_\gamma^*$ under the exploration transition operator. -/
  invariantMeasure_spec :
    explorationStep m sigma invariantMeasure = (invariantMeasure : Measure X)
  /-- Positive Harris recurrence of the true state Markov kernel `explorationKernel m sigma`
  with respect to `invariantMeasure`. -/
  harrisRecurrent :
    let _ := isMarkovKernel_explorationKernel m (fun u ↦ (sigma_pos u).le) sum_sigma
    (explorationKernel m sigma).IsHarrisRecurrent (invariantMeasure : Measure X)
  /-- Strict positivity $Q(\{y\} \mid x) > 0$ of observation likelihoods. -/
  obs_pos : ∀ (x : X) (y : Y), 0 < obsLikelihood m y x

lemma isMarkovKernel_explorationKernel_of_assump [Fintype U] {m : POMDPModel X Y U}
    (h : QLearningExplorationAssump m) :
    IsMarkovKernel (explorationKernel m h.sigma) :=
  isMarkovKernel_explorationKernel m (fun u ↦ (h.sigma_pos u).le) h.sum_sigma

lemma QLearningExplorationAssump.invariant [Fintype U] {m : POMDPModel X Y U}
    (h : QLearningExplorationAssump m) :
    (explorationKernel m h.sigma).Invariant (h.invariantMeasure : Measure X) := by
  rw [ProbabilityTheory.Kernel.Invariant]
  exact (explorationKernel_comp_eq_explorationStep m h.sigma h.invariantMeasure).trans
    h.invariantMeasure_spec

theorem QLearningExplorationAssump.invariantMeasure_unique [Fintype U] {m : POMDPModel X Y U}
    (h : QLearningExplorationAssump m) (z : BeliefSpace X)
    (hz : explorationStep m h.sigma z = (z : Measure X)) :
    z = h.invariantMeasure := by
  have : IsMarkovKernel (explorationKernel m h.sigma) :=
    isMarkovKernel_explorationKernel m (fun u ↦ (h.sigma_pos u).le) h.sum_sigma
  have hz_inv : (explorationKernel m h.sigma).Invariant (z : Measure X) := by
    rw [ProbabilityTheory.Kernel.Invariant]
    exact (explorationKernel_comp_eq_explorationStep m h.sigma z).trans hz
  exact ProbabilityMeasure.toMeasure_injective
    (h.harrisRecurrent.eq_of_invariant h.invariant hz_inv)

section QBellman

variable [Fintype Y] [MeasurableSingletonClass Y] [Fintype U] [Nonempty U]

/-- Q-Bellman optimality operator $T_Q^N$ for the approximate finite-window MDP on
`InfoWindow Y U N → U → ℝ`. -/
noncomputable def approxQBellmanOp (m : POMDPModel X Y U) (zStar : BeliefSpace X)
    (β : ℝ) {N : ℕ} (Q : InfoWindow Y U N → U → ℝ)
    (I : InfoWindow Y U N) (u : U) : ℝ :=
  approxWindowCost m zStar I u +
    β * ∑ y' : Y,
      (Finset.univ.inf' Finset.univ_nonempty fun v : U ↦ Q (shiftInfoWindow I u y') v) *
        approxWindowObsProb m zStar I u y'

lemma approxQBellmanOp_def (m : POMDPModel X Y U) (zStar : BeliefSpace X)
    (β : ℝ) {N : ℕ} (Q : InfoWindow Y U N → U → ℝ)
    (I : InfoWindow Y U N) (u : U) :
    approxQBellmanOp m zStar β Q I u =
      approxWindowCost m zStar I u +
        β * ∑ y' : Y,
          (Finset.univ.inf' Finset.univ_nonempty fun v : U ↦ Q (shiftInfoWindow I u y') v) *
            approxWindowObsProb m zStar I u y' := by
  unfold approxQBellmanOp; rfl

private lemma inf'_sub_inf'_le_q {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f g : ι → ℝ) :
    |s.inf' hs f - s.inf' hs g| ≤ s.sup' hs fun i ↦ |f i - g i| := by
  rw [abs_le]; refine ⟨?_, ?_⟩
  · rw [neg_le_sub_iff_le_add]
    suffices h : s.inf' hs g - (s.sup' hs fun i ↦ |f i - g i|) ≤ s.inf' hs f by linarith
    refine Finset.le_inf' hs f fun i hi ↦ ?_
    have hgi := Finset.inf'_le g hi
    have hdiff : g i - f i ≤ s.sup' hs fun j ↦ |f j - g j| := (le_abs_self (g i - f i)).trans
      (by simpa only [abs_sub_comm] using Finset.le_sup' (fun j ↦ |f j - g j|) hi)
    linarith
  · rw [sub_le_iff_le_add]
    suffices h : s.inf' hs f - (s.sup' hs fun i ↦ |f i - g i|) ≤ s.inf' hs g by linarith
    refine Finset.le_inf' hs g fun i hi ↦ ?_
    have hfi := Finset.inf'_le f hi
    have hdiff : f i - g i ≤ s.sup' hs fun j ↦ |f j - g j| :=
      (le_abs_self (f i - g i)).trans (Finset.le_sup' (fun j ↦ |f j - g j|) hi)
    linarith

/-- Banach contraction of `approxQBellmanOp` with Lipschitz constant $\beta \in [0, 1)$. -/
theorem contractingWith_approxQBellmanOp (m : POMDPModel X Y U) (zStar : BeliefSpace X)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (N : ℕ) :
    ContractingWith ⟨β, hβ₀⟩ (approxQBellmanOp m zStar β (N := N)) := by
  refine ⟨hβ₁, LipschitzWith.of_dist_le_mul fun Q₁ Q₂ ↦ ?_⟩
  change dist (approxQBellmanOp m zStar β Q₁) (approxQBellmanOp m zStar β Q₂) ≤ β * dist Q₁ Q₂
  rw [dist_pi_le_iff (mul_nonneg hβ₀ dist_nonneg)]; intro I
  rw [dist_pi_le_iff (mul_nonneg hβ₀ dist_nonneg)]; intro u
  rw [Real.dist_eq, approxQBellmanOp_def, approxQBellmanOp_def,
    add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg hβ₀]
  refine mul_le_mul_of_nonneg_left ?_ hβ₀
  calc
    |∑ y' : Y,
        (Finset.univ.inf' Finset.univ_nonempty fun v : U ↦ Q₁ (shiftInfoWindow I u y') v) *
          approxWindowObsProb m zStar I u y' -
      ∑ y' : Y,
        (Finset.univ.inf' Finset.univ_nonempty fun v : U ↦ Q₂ (shiftInfoWindow I u y') v) *
          approxWindowObsProb m zStar I u y'|
        = |∑ y' : Y,
            ((Finset.univ.inf' Finset.univ_nonempty fun v : U ↦ Q₁ (shiftInfoWindow I u y') v) -
              (Finset.univ.inf' Finset.univ_nonempty fun v : U ↦ Q₂ (shiftInfoWindow I u y') v)) *
              approxWindowObsProb m zStar I u y'| := by
          rw [← Finset.sum_sub_distrib]
          exact congrArg abs (Finset.sum_congr rfl fun y' _ ↦ by ring)
    _ ≤ ∑ y' : Y,
          |((Finset.univ.inf' Finset.univ_nonempty fun v : U ↦ Q₁ (shiftInfoWindow I u y') v) -
              (Finset.univ.inf' Finset.univ_nonempty fun v : U ↦ Q₂ (shiftInfoWindow I u y') v)) *
            approxWindowObsProb m zStar I u y'| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ y' : Y, dist Q₁ Q₂ * approxWindowObsProb m zStar I u y' := by
          refine Finset.sum_le_sum fun y' _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (approxWindowObsProb_nonneg m zStar I u y')]
          refine mul_le_mul_of_nonneg_right ?_ (approxWindowObsProb_nonneg m zStar I u y')
          refine (inf'_sub_inf'_le_q Finset.univ Finset.univ_nonempty _ _).trans
            (Finset.sup'_le Finset.univ_nonempty _ fun v _ ↦ ?_)
          rw [← Real.dist_eq]
          have h1 := dist_le_pi_dist (Q₁ (shiftInfoWindow I u y'))
            (Q₂ (shiftInfoWindow I u y')) v
          exact h1.trans (dist_le_pi_dist Q₁ Q₂ (shiftInfoWindow I u y'))
    _ = dist Q₁ Q₂ := by rw [← Finset.mul_sum, sum_approxWindowObsProb, mul_one]

/-- Optimal finite-window Q-function $Q^* : \mathbb{Y}^{N+1} \times \mathbb{U}^N \times \mathbb{U}
\to \mathbb{R}$, defined as the unique Banach fixed point of `approxQBellmanOp`. -/
noncomputable def approxOptimalQ (m : POMDPModel X Y U) (zStar : BeliefSpace X)
    (β : ℝ) (N : ℕ) : InfoWindow Y U N → U → ℝ :=
  if h : 0 ≤ β ∧ β < 1 then
    ContractingWith.fixedPoint (approxQBellmanOp m zStar β (N := N))
      (contractingWith_approxQBellmanOp m zStar h.1 h.2 N)
  else 0

theorem approxOptimalQ_fixedPt (m : POMDPModel X Y U) (zStar : BeliefSpace X)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (N : ℕ) :
    approxQBellmanOp m zStar β (approxOptimalQ m zStar β N) =
      approxOptimalQ m zStar β N := by
  have h : 0 ≤ β ∧ β < 1 := ⟨hβ₀, hβ₁⟩
  simp only [approxOptimalQ, h, and_self, ↓reduceDIte]
  exact ContractingWith.fixedPoint_isFixedPt (contractingWith_approxQBellmanOp m zStar hβ₀ hβ₁ N)

/-- Equivalence $J_\beta^N(I) = \min_{u \in \mathbb{U}} Q^*(I, u)$ between the approximate
finite-window optimal value function and the minimum of the optimal Q-function. -/
theorem approxOptimalValue_eq_inf_approxOptimalQ (m : POMDPModel X Y U) (zStar : BeliefSpace X)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (N : ℕ) (I : InfoWindow Y U N) :
    approxOptimalValue m zStar β N I =
      Finset.univ.inf' Finset.univ_nonempty fun u : U ↦ approxOptimalQ m zStar β N I u := by
  let VQ : InfoWindow Y U N → ℝ := fun J ↦
    Finset.univ.inf' Finset.univ_nonempty fun u : U ↦ approxOptimalQ m zStar β N J u
  have hfpQ := approxOptimalQ_fixedPt m zStar hβ₀ hβ₁ N
  have hfpV : Function.IsFixedPt (approxBellmanOp m zStar β (N := N)) VQ := by
    ext J
    have hcongr :
        (fun u : U ↦ approxWindowCost m zStar J u +
          β * ∑ y' : Y, VQ (shiftInfoWindow J u y') * approxWindowObsProb m zStar J u y') =
        fun u : U ↦ approxOptimalQ m zStar β N J u := by
      ext u; rw [← congrFun (congrFun hfpQ J) u, approxQBellmanOp_def]
    change (Finset.univ.inf' Finset.univ_nonempty fun u : U ↦ approxWindowCost m zStar J u +
      β * ∑ y' : Y, VQ (shiftInfoWindow J u y') * approxWindowObsProb m zStar J u y') = VQ J
    rw [hcongr]
  have heq1 := ContractingWith.fixedPoint_unique
    (contractingWith_approxBellmanOp m zStar hβ₀ hβ₁ N)
    (approxOptimalValue_fixedPt m zStar hβ₀ hβ₁ N)
  have heq2 := ContractingWith.fixedPoint_unique
    (contractingWith_approxBellmanOp m zStar hβ₀ hβ₁ N) hfpV
  exact congrFun (heq1.trans heq2.symm) I

/-- A stationary window policy $\gamma^N : \mathbb{Y}^{N+1} \times \mathbb{U}^N \to \mathbb{U}$ is
Q-greedy if $\gamma^N(I) \in \argmin_{u \in \mathbb{U}} Q^*(I, u)$ for every window $I$. -/
def IsQGreedyPolicy (m : POMDPModel X Y U) (zStar : BeliefSpace X)
    (β : ℝ) (N : ℕ) (γN : InfoWindow Y U N → U) : Prop :=
  ∀ I u, approxOptimalQ m zStar β N I (γN I) ≤ approxOptimalQ m zStar β N I u

/-- Any Q-greedy policy $\gamma^N$ achieves the optimal approximate value
$J_\beta^N(I) = Q^*(I, \gamma^N(I))$. -/
theorem approxOptimalValue_eq_qGreedyPolicy (m : POMDPModel X Y U) (zStar : BeliefSpace X)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (N : ℕ) {γN : InfoWindow Y U N → U}
    (hγN : IsQGreedyPolicy m zStar β N γN) (I : InfoWindow Y U N) :
    approxOptimalValue m zStar β N I = approxOptimalQ m zStar β N I (γN I) := by
  rw [approxOptimalValue_eq_inf_approxOptimalQ m zStar hβ₀ hβ₁]
  exact le_antisymm
    (Finset.inf'_le (fun u : U ↦ approxOptimalQ m zStar β N I u) (Finset.mem_univ (γN I)))
    (Finset.le_inf' Finset.univ_nonempty _ fun u _ ↦ hγN I u)

/-- Policy-evaluation Bellman equation satisfied by any Q-greedy policy $\gamma^N$. -/
theorem approxOptimalValue_eq_qGreedyPolicy_bellman (m : POMDPModel X Y U) (zStar : BeliefSpace X)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (N : ℕ)
    {γN : InfoWindow Y U N → U} (hγN : IsQGreedyPolicy m zStar β N γN)
    (I : InfoWindow Y U N) :
    approxOptimalValue m zStar β N I =
      approxWindowCost m zStar I (γN I) +
        β * ∑ y' : Y,
          approxOptimalValue m zStar β N (shiftInfoWindow I (γN I) y') *
            approxWindowObsProb m zStar I (γN I) y' := by
  rw [approxOptimalValue_eq_qGreedyPolicy m zStar hβ₀ hβ₁ N hγN I,
    ← congrFun (congrFun (approxOptimalQ_fixedPt m zStar hβ₀ hβ₁ N) I) (γN I),
    approxQBellmanOp_def]
  simp_rw [← approxOptimalValue_eq_inf_approxOptimalQ m zStar hβ₀ hβ₁]

omit [Fintype U] [Nonempty U] in
private lemma abs_sum_mul_obsProb_le (m : POMDPModel X Y U) (z : BeliefSpace X) (u : U)
    {f : Y → ℝ} {M : ℝ} (hf : ∀ y' : Y, |f y'| ≤ M) :
    |∑ y' : Y, f y' * obsProb m z u y'| ≤ M := by
  calc
    _ ≤ ∑ y' : Y, |f y' * obsProb m z u y'| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ y' : Y, M * obsProb m z u y' := Finset.sum_le_sum fun y' _ ↦ by
          rw [abs_mul, abs_of_nonneg (obsProb_nonneg m z u y')]
          exact mul_le_mul_of_nonneg_right (hf y') (obsProb_nonneg m z u y')
    _ = M := by rw [← Finset.mul_sum, sum_obsProb, mul_one]

/-- Linear policy-evaluation Bellman operator on `DiscreteExtWindow X Y U N →ᵇ ℝ` induced by
an arbitrary stationary finite-window policy $\gamma^N : \mathrm{InfoWindow}\ Y\ U\ N \to U$. -/
noncomputable def extStationaryPolicyBoundedOp (m : POMDPModel X Y U)
    {N : ℕ} (γN : InfoWindow Y U N → U) {β C : ℝ} (hbound : ∀ x u, |m.cost x u| ≤ C)
    (W : DiscreteExtWindow X Y U N →ᵇ ℝ) : DiscreteExtWindow X Y U N →ᵇ ℝ where
  toFun zHat :=
    let uN := γN zHat.val.2
    beliefCost m (windowBelief m zHat.val.1 zHat.val.2) uN +
      β * ∑ y' : Y, W ⟨stepExtWindow m zHat.val uN y'⟩ *
        obsProb m (windowBelief m zHat.val.1 zHat.val.2) uN y'
  continuous_toFun := continuous_of_discreteTopology
  map_bounded' := by
    refine ⟨2 * (max C 0 + |β| * ‖W‖), fun z₁ z₂ ↦ ?_⟩
    have hsingle : ∀ zHat : DiscreteExtWindow X Y U N,
        |beliefCost m (windowBelief m zHat.val.1 zHat.val.2) (γN zHat.val.2) +
          β * ∑ y' : Y, W ⟨stepExtWindow m zHat.val (γN zHat.val.2) y'⟩ *
            obsProb m (windowBelief m zHat.val.1 zHat.val.2) (γN zHat.val.2) y'| ≤
          max C 0 + |β| * ‖W‖ := fun zHat ↦
      (abs_add_le _ _).trans (add_le_add ((abs_beliefCost_le m _ _ fun x ↦ hbound x _).trans
        (le_max_left C 0)) (by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left
            (abs_sum_mul_obsProb_le m _ _ fun y' ↦ W.norm_coe_le_norm _) (abs_nonneg β)))
    rw [Real.dist_eq]
    exact (abs_sub _ _).trans ((add_le_add (hsingle z₁) (hsingle z₂)).trans_eq (by ring))

omit [Fintype U] [Nonempty U] in
theorem contractingWith_extStationaryPolicyBoundedOp (m : POMDPModel X Y U)
    {N : ℕ} (γN : InfoWindow Y U N → U) {β C : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hbound : ∀ x u, |m.cost x u| ≤ C) :
    ContractingWith ⟨β, hβ₀⟩ (extStationaryPolicyBoundedOp m γN (β := β) hbound) := by
  refine ⟨hβ₁, LipschitzWith.of_dist_le_mul fun V W ↦ ?_⟩
  change dist (extStationaryPolicyBoundedOp m γN hbound V)
    (extStationaryPolicyBoundedOp m γN hbound W) ≤ β * dist V W
  rw [BoundedContinuousFunction.dist_le (mul_nonneg hβ₀ dist_nonneg)]; intro zHat
  rw [Real.dist_eq]; dsimp only [extStationaryPolicyBoundedOp, BoundedContinuousFunction.coe_mk]
  set uN := γN zHat.val.2
  rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg hβ₀]
  refine mul_le_mul_of_nonneg_left ?_ hβ₀
  have hrew : (∑ y' : Y, V ⟨stepExtWindow m zHat.val uN y'⟩ *
      obsProb m (windowBelief m zHat.val.1 zHat.val.2) uN y') -
    (∑ y' : Y, W ⟨stepExtWindow m zHat.val uN y'⟩ *
      obsProb m (windowBelief m zHat.val.1 zHat.val.2) uN y') =
    ∑ y' : Y, (V ⟨stepExtWindow m zHat.val uN y'⟩ - W ⟨stepExtWindow m zHat.val uN y'⟩) *
      obsProb m (windowBelief m zHat.val.1 zHat.val.2) uN y' := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun y' _ ↦ by ring
  rw [hrew]
  exact abs_sum_mul_obsProb_le m _ uN fun y' ↦ by
    rw [← Real.dist_eq]; exact BoundedContinuousFunction.dist_coe_le_dist _

/-- Infinite-horizon discounted cost $J_\beta(\hat{z}_0, \gamma^N)$ incurred when applying a
stationary finite-window policy $\gamma^N : \mathrm{InfoWindow}\ Y\ U\ N \to U$ to the true
POMDP starting from extended window state $\hat{z}_0 = (z_0^-, I_0^N)$. -/
noncomputable def extStationaryPolicyValue (m : POMDPModel X Y U)
    {N : ℕ} (γN : InfoWindow Y U N → U) (β C : ℝ) (zHat : ExtWindowState X Y U N) : ℝ := by
  classical
  exact if h : (0 ≤ β ∧ β < 1) ∧ ∀ x u, |m.cost x u| ≤ C then
    have : Nonempty (DiscreteExtWindow X Y U N) := ⟨⟨zHat⟩⟩
    (ContractingWith.fixedPoint (α := DiscreteExtWindow X Y U N →ᵇ ℝ)
      (extStationaryPolicyBoundedOp m γN (β := β) h.2)
      (contractingWith_extStationaryPolicyBoundedOp m γN h.1.1 h.1.2 h.2)) ⟨zHat⟩
  else 0

omit [Fintype U] [Nonempty U] in
theorem extStationaryPolicyValue_eq (m : POMDPModel X Y U)
    {N : ℕ} (γN : InfoWindow Y U N → U) {β C : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hbound : ∀ x u, |m.cost x u| ≤ C) (zHat : ExtWindowState X Y U N) :
    extStationaryPolicyValue m γN β C zHat =
      let uN := γN zHat.2
      beliefCost m (windowBelief m zHat.1 zHat.2) uN +
        β * ∑ y' : Y, extStationaryPolicyValue m γN β C (stepExtWindow m zHat uN y') *
          obsProb m (windowBelief m zHat.1 zHat.2) uN y' := by
  classical
  have : Nonempty (DiscreteExtWindow X Y U N) := ⟨⟨zHat⟩⟩
  have hfp := ContractingWith.fixedPoint_isFixedPt (α := DiscreteExtWindow X Y U N →ᵇ ℝ)
    (contractingWith_extStationaryPolicyBoundedOp m γN (β := β) hβ₀ hβ₁ hbound)
  have hval : ∀ w : ExtWindowState X Y U N, extStationaryPolicyValue m γN β C w =
      (ContractingWith.fixedPoint (α := DiscreteExtWindow X Y U N →ᵇ ℝ)
        (extStationaryPolicyBoundedOp m γN (β := β) hbound)
        (contractingWith_extStationaryPolicyBoundedOp m γN (β := β) hβ₀ hβ₁ hbound)) ⟨w⟩ := by
    intro w; unfold extStationaryPolicyValue; split_ifs with hcond
    · rfl
    · exact False.elim (hcond ⟨⟨hβ₀, hβ₁⟩, hbound⟩)
  rw [hval zHat]; conv_lhs => rw [← hfp]
  simp only [extStationaryPolicyBoundedOp, BoundedContinuousFunction.coe_mk, hval]

omit [Fintype U] in
lemma abs_extStationaryPolicyValue_le (m : POMDPModel X Y U)
    {N : ℕ} (γN : InfoWindow Y U N → U) {β C : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hbound : ∀ x u, |m.cost x u| ≤ C) (zHat : ExtWindowState X Y U N) :
    |extStationaryPolicyValue m γN β C zHat| ≤ C / (1 - β) := by
  classical
  have h1β : 0 < 1 - β := sub_pos.mpr hβ₁
  have : Nonempty (DiscreteExtWindow X Y U N) := ⟨⟨zHat⟩⟩
  have hfp := ContractingWith.fixedPoint_isFixedPt (α := DiscreteExtWindow X Y U N →ᵇ ℝ)
    (contractingWith_extStationaryPolicyBoundedOp m γN (β := β) hβ₀ hβ₁ hbound)
  set V := ContractingWith.fixedPoint (α := DiscreteExtWindow X Y U N →ᵇ ℝ)
    (extStationaryPolicyBoundedOp m γN (β := β) hbound)
    (contractingWith_extStationaryPolicyBoundedOp m γN (β := β) hβ₀ hβ₁ hbound)
  have hval : extStationaryPolicyValue m γN β C zHat = V ⟨zHat⟩ := by
    unfold extStationaryPolicyValue; split_ifs with hcond
    · rfl
    · exact False.elim (hcond ⟨⟨hβ₀, hβ₁⟩, hbound⟩)
  have hM : ‖V‖ ≤ C + β * ‖V‖ := by
    have : Nonempty X := nonempty_of_isProbabilityMeasure (zHat.1 : Measure X)
    calc
      ‖V‖ = ‖extStationaryPolicyBoundedOp m γN (β := β) hbound V‖ := congrArg norm hfp.symm
      _ ≤ C + β * ‖V‖ := by
            rw [BoundedContinuousFunction.norm_le (add_nonneg ((abs_nonneg (m.cost
              (Classical.arbitrary X) (Classical.arbitrary U))).trans (hbound _ _))
              (mul_nonneg hβ₀ (norm_nonneg V)))]
            intro w
            change |beliefCost m (windowBelief m w.val.1 w.val.2) (γN w.val.2) +
              β * ∑ y' : Y, V ⟨stepExtWindow m w.val (γN w.val.2) y'⟩ *
                obsProb m (windowBelief m w.val.1 w.val.2) (γN w.val.2) y'| ≤ C + β * ‖V‖
            exact (abs_add_le _ _).trans (add_le_add (abs_beliefCost_le m _ _ fun x ↦ hbound x _)
              (by
                rw [abs_mul, abs_of_nonneg hβ₀]
                exact mul_le_mul_of_nonneg_left
                  (abs_sum_mul_obsProb_le m _ _ fun y' ↦ V.norm_coe_le_norm _) hβ₀))
  rw [hval]; exact (V.norm_coe_le_norm ⟨zHat⟩).trans ((le_div_iff₀ h1β).mpr (by linarith))

omit [Fintype U] [Nonempty U] in
private lemma initWindowExpectation_nonneg (m : POMDPModel X Y U) (z₀ : BeliefSpace X)
    (γ : ∀ k : ℕ, InfoWindow Y U k → U) (N : ℕ) {f : InfoWindow Y U N → ℝ}
    (hf : ∀ I, 0 ≤ f I) : 0 ≤ initWindowExpectation m z₀ γ N f := by
  have h := initWindowExpectation_add_le m z₀ γ N 0 0 f fun I ↦ by simpa using hf I
  linarith

private lemma maxWindowStepExpectation_one_sum_le (m : POMDPModel X Y U) {N : ℕ}
    {β : ℝ} (hβ₀ : 0 ≤ β) (s : Finset ℕ) (f : ℕ → ExtWindowState X Y U N → ℝ)
    (zHat : ExtWindowState X Y U N) :
    maxWindowStepExpectation m 1 (fun w ↦ ∑ t ∈ s, β ^ t * f t w) zHat ≤
      ∑ t ∈ s, β ^ t * maxWindowStepExpectation m 1 (f t) zHat := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [maxWindowStepExpectation_const m 1 0 zHat]
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      refine (maxWindowStepExpectation_add_le m 1 _ _ zHat).trans (add_le_add ?_ ih)
      rw [maxWindowStepExpectation_const_mul m 1 (pow_nonneg hβ₀ a)]

private lemma maxInitWindowExpectation_add_le (m : POMDPModel X Y U) (z₀ : BeliefSpace X) :
    ∀ (N : ℕ) (f₁ f₂ : InfoWindow Y U N → ℝ),
      maxInitWindowExpectation m z₀ N (fun I₀ ↦ f₁ I₀ + f₂ I₀) ≤
        maxInitWindowExpectation m z₀ N f₁ + maxInitWindowExpectation m z₀ N f₂
  | 0, _, _ => by
      simp only [maxInitWindowExpectation, mul_add, Finset.sum_add_distrib]
      exact le_rfl
  | M + 1, f₁, f₂ => by
      simp only [maxInitWindowExpectation]
      refine (maxInitWindowExpectation_mono m z₀ M fun I ↦ ?_).trans
        (maxInitWindowExpectation_add_le m z₀ M _ _)
      refine Finset.sup'_le Finset.univ_nonempty _ fun u hu ↦ ?_
      have h1u := Finset.le_sup' (fun v : U ↦ ∑ y' : Y,
        obsProb m (windowBelief m z₀ I) v y' * f₁ (appendInfoWindow I v y')) hu
      have h2u := Finset.le_sup' (fun v : U ↦ ∑ y' : Y,
        obsProb m (windowBelief m z₀ I) v y' * f₂ (appendInfoWindow I v y')) hu
      simp only [mul_add, Finset.sum_add_distrib]; exact add_le_add h1u h2u

private lemma maxInitWindowExpectation_sum_le (m : POMDPModel X Y U) (z₀ : BeliefSpace X)
    (N : ℕ) {β : ℝ} (hβ₀ : 0 ≤ β) (s : Finset ℕ) (f : ℕ → InfoWindow Y U N → ℝ) :
    maxInitWindowExpectation m z₀ N (fun I₀ ↦ ∑ t ∈ s, β ^ t * f t I₀) ≤
      ∑ t ∈ s, β ^ t * maxInitWindowExpectation m z₀ N (f t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [maxInitWindowExpectation_const m z₀ N 0]
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      refine (maxInitWindowExpectation_add_le m z₀ N _ _).trans (add_le_add ?_ ih)
      rw [maxInitWindowExpectation_const_mul m z₀ N (pow_nonneg hβ₀ a)]

omit [Fintype Y] [Fintype U] [Nonempty U] in
private lemma cost_diff_le_wasserstein [MetricSpace X] [CompactSpace X] [BorelSpace X]
    {m : POMDPModel X Y U} (h : MainAssumption m) (zStar : BeliefSpace X) {N : ℕ}
    (zHat : ExtWindowState X Y U N) (u : U) :
    |beliefCost m (windowBelief m zHat.1 zHat.2) u - approxWindowCost m zStar zHat.2 u| ≤
      (h.costLip : ℝ) *
        wassersteinOneDist (windowBelief m zHat.1 zHat.2) (windowBelief m zStar zHat.2) := by
  change |beliefCost m (windowBelief m zHat.1 zHat.2) u -
      beliefCost m (windowBelief m zStar zHat.2) u| ≤ _
  rw [beliefCost_def, beliefCost_def]
  have hlip : LipschitzWith h.costLip (fun x : X ↦ m.cost x u) := by
    rw [lipschitzWith_iff_dist_le_mul]; intro x x'; rw [Real.dist_eq]; exact h.cost_lipschitz x x' u
  exact abs_integral_sub_integral_le_mul_wassersteinOneDist _ _ hlip

omit [Fintype Y] [Fintype U] [Nonempty U] in
private lemma cost_diff_le_tv (m : POMDPModel X Y U) (zStar : BeliefSpace X) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ x u, |m.cost x u| ≤ C) {N : ℕ} (zHat : ExtWindowState X Y U N) (u : U) :
    |beliefCost m (windowBelief m zHat.1 zHat.2) u - approxWindowCost m zStar zHat.2 u| ≤
      C * tvDist ((windowBelief m zHat.1 zHat.2 : BeliefSpace X) : Measure X)
        ((windowBelief m zStar zHat.2 : BeliefSpace X) : Measure X) := by
  change |beliefCost m (windowBelief m zHat.1 zHat.2) u -
      beliefCost m (windowBelief m zStar zHat.2) u| ≤ _
  rw [beliefCost_def, beliefCost_def, ← measureEval_apply, ← measureEval_apply, mul_comm]
  have hbm : IsBoundedMeasurable (fun x : X ↦ m.cost x u) :=
    ⟨m.measurable_cost.comp (measurable_id.prodMk measurable_const), C, fun x ↦ hbound x u⟩
  exact (abs_measureEval_sub_le_tvDist_mul_supNorm _ _ hbm).trans
    (mul_le_mul_of_nonneg_left (supNorm_le_of_nonneg hC fun x ↦ hbound x u) tvDist_nonneg)

omit [Fintype U] [Nonempty U] in
private lemma obsProb_tv_le (m : POMDPModel X Y U) (z₁ z₂ : BeliefSpace X) (u : U) :
    ∑ y' : Y, |obsProb m z₁ u y' - obsProb m z₂ u y'| ≤
      tvDist (z₁ : Measure X) (z₂ : Measure X) := by
  classical
  let f : Y → ℝ := fun y' ↦ if obsProb m z₂ u y' ≤ obsProb m z₁ u y' then 1 else -1
  have hf_abs : ∀ y' : Y, |f y'| ≤ 1 := fun y' ↦ by dsimp only [f]; split_ifs <;> norm_num
  let φ : X → ℝ := fun x₁ ↦ ∑ y' : Y, f y' * obsLikelihood m y' x₁
  have hφ_bound : ∀ x₁ : X, |φ x₁| ≤ 1 := fun x₁ ↦
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun y' _ ↦ by
      rw [abs_mul, abs_of_nonneg (obsLikelihood_nonneg m y' x₁)]
      exact (mul_le_mul_of_nonneg_right (hf_abs y') (obsLikelihood_nonneg m y' x₁)).trans_eq
        (one_mul _)).trans_eq (sum_obsLikelihood_eq_one m x₁))
  have hφ_bm : IsBoundedMeasurable φ :=
    ⟨Finset.measurable_sum _ fun y' _ ↦ measurable_const.mul (measurable_obsLikelihood m y'),
     1, hφ_bound⟩
  have hsingle : ∀ z : BeliefSpace X,
      ∑ y' : Y, f y' * obsProb m z u y' =
        measureEval ((beliefStep m z u : BeliefSpace X) : Measure X) φ := by
    intro z
    have hint_sum : ∀ s : Finset Y,
        Integrable (fun x₁ ↦ ∑ y' ∈ s, f y' * obsLikelihood m y' x₁)
          ((beliefStep m z u : BeliefSpace X) : Measure X) ∧
        ∑ y' ∈ s, ∫ x₁, f y' * obsLikelihood m y' x₁
          ∂((beliefStep m z u : BeliefSpace X) : Measure X) =
        ∫ x₁, (∑ y' ∈ s, f y' * obsLikelihood m y' x₁)
          ∂((beliefStep m z u : BeliefSpace X) : Measure X) := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
          have hint_a := (integrable_obsLikelihood m (beliefStep m z u) a).const_mul (f a)
          refine ⟨by simp only [Finset.sum_insert ha]; exact hint_a.add ih.1, ?_⟩
          rw [Finset.sum_insert ha, ih.2, ← integral_add hint_a ih.1]
          exact integral_congr_ae (Filter.Eventually.of_forall fun x₁ ↦ by
            simp [Finset.sum_insert ha])
    rw [measureEval_apply, ← (hint_sum Finset.univ).2]
    exact Finset.sum_congr rfl fun y' _ ↦ by
      rw [obsProb_def, initObsProb_def, measureEval_apply, integral_const_mul]
  have habs_eq : ∑ y' : Y, |obsProb m z₁ u y' - obsProb m z₂ u y'| =
      ∑ y' : Y, f y' * obsProb m z₁ u y' - ∑ y' : Y, f y' * obsProb m z₂ u y' := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun y' _ ↦ ?_
    dsimp only [f]; split_ifs with hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]; ring
    · rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hle))]; ring
  rw [habs_eq, hsingle z₁, hsingle z₂]
  have hstep_tv : tvDist ((beliefStep m z₁ u : BeliefSpace X) : Measure X)
      ((beliefStep m z₂ u : BeliefSpace X) : Measure X) ≤
      tvDist (z₁ : Measure X) (z₂ : Measure X) := by
    rw [beliefStep_coe, beliefStep_coe]; exact tvDist_comp_le (actionKernel m u) (by simp)
  exact (le_abs_self _).trans ((abs_measureEval_sub_le_tvDist_mul_supNorm _ _ hφ_bm).trans
    ((mul_le_mul hstep_tv (supNorm_le_of_nonneg zero_le_one hφ_bound)
      (supNorm_nonneg φ) tvDist_nonneg).trans_eq (mul_one _)))

private lemma abs_bellman_step_diff_le (m : POMDPModel X Y U) (zStar : BeliefSpace X)
    {β C : ℝ} (hβ₀ : 0 ≤ β) (hC : 0 ≤ C) {N : ℕ}
    {VTrue VApprox : ExtWindowState X Y U N → ℝ} (hVApprox : ∀ w, |VApprox w| ≤ C)
    {costDiff obsDiff : ℝ} (zHat : ExtWindowState X Y U N) (u : U)
    (hcost : |beliefCost m (windowBelief m zHat.1 zHat.2) u - approxWindowCost m zStar zHat.2 u| ≤
      costDiff)
    (hobs : ∑ y' : Y, |obsProb m (windowBelief m zHat.1 zHat.2) u y' -
      approxWindowObsProb m zStar zHat.2 u y'| ≤ obsDiff) :
    |(beliefCost m (windowBelief m zHat.1 zHat.2) u +
        β * ∑ y' : Y, VTrue (stepExtWindow m zHat u y') *
          obsProb m (windowBelief m zHat.1 zHat.2) u y') -
      (approxWindowCost m zStar zHat.2 u +
        β * ∑ y' : Y, VApprox (stepExtWindow m zHat u y') *
          approxWindowObsProb m zStar zHat.2 u y')| ≤
      (costDiff + β * C * obsDiff) +
        β * maxWindowStepExpectation m 1 (fun w ↦ |VTrue w - VApprox w|) zHat := by
  have hsplit : (beliefCost m (windowBelief m zHat.1 zHat.2) u +
      β * ∑ y' : Y, VTrue (stepExtWindow m zHat u y') *
        obsProb m (windowBelief m zHat.1 zHat.2) u y') -
    (approxWindowCost m zStar zHat.2 u +
      β * ∑ y' : Y, VApprox (stepExtWindow m zHat u y') *
        approxWindowObsProb m zStar zHat.2 u y') =
    (beliefCost m (windowBelief m zHat.1 zHat.2) u - approxWindowCost m zStar zHat.2 u) +
      β * (∑ y' : Y, VApprox (stepExtWindow m zHat u y') *
        (obsProb m (windowBelief m zHat.1 zHat.2) u y' -
          approxWindowObsProb m zStar zHat.2 u y')) +
      β * (∑ y' : Y, (VTrue (stepExtWindow m zHat u y') - VApprox (stepExtWindow m zHat u y')) *
        obsProb m (windowBelief m zHat.1 zHat.2) u y') := by
    simp only [mul_sub, sub_mul, Finset.sum_sub_distrib]; ring
  have hobs_term : |∑ y' : Y, VApprox (stepExtWindow m zHat u y') *
      (obsProb m (windowBelief m zHat.1 zHat.2) u y' -
        approxWindowObsProb m zStar zHat.2 u y')| ≤ C * obsDiff :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun y' _ ↦ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hVApprox _) (abs_nonneg _)).trans
      ((Finset.mul_sum _ _ _).symm.trans_le (mul_le_mul_of_nonneg_left hobs hC)))
  have hnext_term :
      |∑ y' : Y, (VTrue (stepExtWindow m zHat u y') - VApprox (stepExtWindow m zHat u y')) *
        obsProb m (windowBelief m zHat.1 zHat.2) u y'| ≤
        maxWindowStepExpectation m 1 (fun w ↦ |VTrue w - VApprox w|) zHat := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_congr rfl fun y' _ ↦ by
      rw [abs_mul, abs_of_nonneg (obsProb_nonneg m _ u y'), mul_comm]).trans_le ?_)
    exact Finset.le_sup' (f := fun v : U ↦
      ∑ y' : Y, obsProb m (windowBelief m zHat.1 zHat.2) v y' *
        |VTrue (stepExtWindow m zHat v y') - VApprox (stepExtWindow m zHat v y')|)
      (Finset.mem_univ u)
  rw [hsplit]
  refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hβ₀]
  linarith [hcost, mul_le_mul_of_nonneg_left hobs_term hβ₀,
    mul_le_mul_of_nonneg_left hnext_term hβ₀]

private lemma oneStep_qGreedy_approx_diff_le_wasserstein [MetricSpace X] [CompactSpace X]
    [BorelSpace X] {m : POMDPModel X Y U} (h : MainAssumption m)
    (zStar : BeliefSpace X) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) {N : ℕ}
    {γN : InfoWindow Y U N → U} (hγN : IsQGreedyPolicy m zStar β N γN)
    (zHat : ExtWindowState X Y U N) :
    |extStationaryPolicyValue m γN β h.costBound zHat - extApproxValue m zStar β zHat| ≤
      ((h.costLip : ℝ) + (h.alpha : ℝ) * β * (h.costBound / (1 - β))) *
        wassersteinOneDist (windowBelief m zHat.1 zHat.2) (windowBelief m zStar zHat.2) +
        β * maxWindowStepExpectation m 1
          (fun w ↦ |extStationaryPolicyValue m γN β h.costBound w - extApproxValue m zStar β w|)
          zHat := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ₁
  have happ : extApproxValue m zStar β zHat = approxWindowCost m zStar zHat.2 (γN zHat.2) +
      β * ∑ y' : Y, extApproxValue m zStar β (stepExtWindow m zHat (γN zHat.2) y') *
        approxWindowObsProb m zStar zHat.2 (γN zHat.2) y' :=
    approxOptimalValue_eq_qGreedyPolicy_bellman m zStar hβ₀ hβ₁ N hγN zHat.2
  rw [extStationaryPolicyValue_eq m γN hβ₀ hβ₁ h.cost_bounded zHat, happ]
  have hb := abs_bellman_step_diff_le m zStar hβ₀ (div_nonneg h.costBound_nonneg h1β.le)
    (VTrue := extStationaryPolicyValue m γN β h.costBound) (VApprox := extApproxValue m zStar β)
    (fun w ↦ abs_approxOptimalValue_le m zStar hβ₀ hβ₁ h.cost_bounded N w.2)
    zHat (γN zHat.2) (cost_diff_le_wasserstein h zStar zHat (γN zHat.2))
    (obsProb_tvDist_le_alpha_mul_wassersteinOne h.trans_tv_lipschitz
      (windowBelief m zHat.1 zHat.2) (windowBelief m zStar zHat.2) (γN zHat.2))
  refine hb.trans_eq ?_; ring

private lemma pointwise_diff_le_discounted_partial_sum (m : POMDPModel X Y U)
    {β K M : ℝ} (hβ₀ : 0 ≤ β) (hK : 0 ≤ K) {N : ℕ}
    {f g : ExtWindowState X Y U N → ℝ} {w : ExtWindowState X Y U N → ℝ}
    (hinit : ∀ zHat, |f zHat - g zHat| ≤ M)
    (hstep : ∀ zHat, |f zHat - g zHat| ≤
      K * w zHat + β * maxWindowStepExpectation m 1 (fun u' ↦ |f u' - g u'|) zHat) :
    ∀ (T : ℕ) (zHat : ExtWindowState X Y U N),
      |f zHat - g zHat| ≤
        K * ∑ t ∈ Finset.range T, β ^ t * maxWindowStepExpectation m t w zHat + β ^ T * M
  | 0, zHat => by
      simp only [Finset.range_zero, Finset.sum_empty, mul_zero, zero_add, pow_zero, one_mul]
      exact hinit zHat
  | T + 1, zHat => by
      have hih := pointwise_diff_le_discounted_partial_sum m hβ₀ hK hinit hstep T
      have hstep_expect : maxWindowStepExpectation m 1 (fun u' ↦ |f u' - g u'|) zHat ≤
          K * ∑ t ∈ Finset.range T, β ^ t * maxWindowStepExpectation m (t + 1) w zHat +
            β ^ T * M := by
        refine (maxWindowStepExpectation_mono m 1 hih zHat).trans ?_
        refine (maxWindowStepExpectation_add_le m 1 _ _ zHat).trans ?_
        rw [maxWindowStepExpectation_const_mul m 1 hK, maxWindowStepExpectation_const m 1]
        refine add_le_add (mul_le_mul_of_nonneg_left ?_ hK) le_rfl
        refine (maxWindowStepExpectation_one_sum_le m hβ₀ (Finset.range T)
          (fun t u' ↦ maxWindowStepExpectation m t w u') zHat).trans_eq ?_
        exact Finset.sum_congr rfl fun t _ ↦ by
          rw [← maxWindowStepExpectation_succ_left m t w zHat]
      have hm0 : maxWindowStepExpectation m 0 w zHat = w zHat := rfl
      have hsum_succ : ∑ t ∈ Finset.range (T + 1), β ^ t * maxWindowStepExpectation m t w zHat =
          w zHat + β * ∑ t ∈ Finset.range T, β ^ t * maxWindowStepExpectation m (t + 1) w zHat := by
        rw [Finset.sum_range_succ', pow_zero, one_mul, hm0, Finset.mul_sum, add_comm]
        exact congrArg (w zHat + ·) (Finset.sum_congr rfl fun t _ ↦ by rw [pow_succ']; ring)
      rw [hsum_succ]
      exact ((hstep zHat).trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hstep_expect hβ₀))).trans_eq (by rw [pow_succ']; ring)

private lemma geometric_discounted_expectation_bound (m : POMDPModel X Y U) (z₀ : BeliefSpace X)
    (γ : ∀ k : ℕ, InfoWindow Y U k → U) (M : ℕ)
    {β K C0 B : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hK : 0 ≤ K) (hB : 0 ≤ B)
    {f g : ExtWindowState X Y U M → ℝ} {w : ExtWindowState X Y U M → ℝ}
    (hf : ∀ zHat, |f zHat| ≤ C0) (hg : ∀ zHat, |g zHat| ≤ C0)
    (hstep : ∀ zHat, |f zHat - g zHat| ≤
      K * w zHat + β * maxWindowStepExpectation m 1 (fun u' ↦ |f u' - g u'|) zHat)
    (hw : ∀ t : ℕ, maxInitWindowExpectation m z₀ M
      (fun I₀ ↦ maxWindowStepExpectation m t w (z₀, I₀)) ≤ B) :
    initWindowExpectation m z₀ γ M (fun I₀ ↦ |f (z₀, I₀) - g (z₀, I₀)|) ≤ (K / (1 - β)) * B := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ₁
  have ht1 : Filter.Tendsto (fun T : ℕ ↦ (K / (1 - β)) * B + β ^ T * (2 * C0))
      Filter.atTop (𝓝 ((K / (1 - β)) * B + 0)) := Filter.Tendsto.add tendsto_const_nhds
    (by
      simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hβ₀ hβ₁).mul_const (2 * C0))
  rw [add_zero] at ht1
  refine ge_of_tendsto' ht1 fun T ↦ ?_
  refine (initWindowExpectation_le_max m z₀ γ M _).trans ?_
  refine (maxInitWindowExpectation_mono m z₀ M fun I₀ ↦
    pointwise_diff_le_discounted_partial_sum m hβ₀ hK (M := 2 * C0)
      (fun zHat ↦ (abs_sub _ _).trans ((add_le_add (hf zHat) (hg zHat)).trans_eq (by ring)))
      hstep T (z₀, I₀)).trans ?_
  refine (maxInitWindowExpectation_add_le m z₀ M _ _).trans ?_
  rw [maxInitWindowExpectation_const_mul m z₀ M hK, maxInitWindowExpectation_const m z₀ M]
  refine (add_le_add (mul_le_mul_of_nonneg_left
    ((maxInitWindowExpectation_sum_le m z₀ M hβ₀ (Finset.range T)
      (fun t I₀ ↦ maxWindowStepExpectation m t w (z₀, I₀))).trans
      (Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left (hw t) (pow_nonneg hβ₀ t))) hK)
    le_rfl).trans (add_le_add ?_ le_rfl)
  have hsum_le : ∑ t ∈ Finset.range T, β ^ t * B ≤ B * (1 - β)⁻¹ := by
    rw [← Finset.sum_mul, geom_sum_eq hβ₁.ne]
    have hfrac : (β ^ T - 1) / (β - 1) ≤ (1 - β)⁻¹ := by
      have hrew : (β ^ T - 1) / (β - 1) = (1 - β ^ T) / (1 - β) := by rw [← neg_div_neg_eq]; ring_nf
      rw [hrew, div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr h1β.le) (sub_le_self 1 (pow_nonneg hβ₀ T))
    exact (mul_le_mul_of_nonneg_right hfrac hB).trans_eq (mul_comm _ _)
  exact (mul_le_mul_of_nonneg_left hsum_le hK).trans_eq (by rw [div_eq_mul_inv]; ring)

/-- Near-optimality of any Q-greedy finite-window policy $\gamma^N$ under `MainAssumption`:
$$E_{z_0^-}^{\gamma}\left[\left|J_\beta(\hat{z}_0, \gamma^N) - J_\beta^*(\hat{z}_0)\right|\right]
\le \frac{2 (K_1 (1 - \beta) + \alpha \beta \|c\|_\infty)}{(1 - \beta)^2} \, D
\left(\frac{\alpha D (2 - \delta(Q))}{2}\right)^N.$$ -/
theorem qGreedyPolicy_loss_le_wasserstein_geometric [MetricSpace X] [CompactSpace X]
    [BorelSpace X] {m : POMDPModel X Y U} (h : MainAssumption m)
    (z₀ zStar : BeliefSpace X) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (N : ℕ)
    {γN : InfoWindow Y U N → U} (hγN : IsQGreedyPolicy m zStar β N γN)
    (γ : ∀ k : ℕ, InfoWindow Y U k → U) :
    initWindowExpectation m z₀ γ N (fun I₀ ↦
      |extStationaryPolicyValue m γN β h.costBound (z₀, I₀) -
        extOptimalValue m β h.costBound (z₀, I₀)|) ≤
      (2 * ((h.costLip : ℝ) * (1 - β) + (h.alpha : ℝ) * β * h.costBound) / (1 - β) ^ 2) *
        (stateDiam X *
          ((h.alpha : ℝ) * (stateDiam X / 2) * (2 - dobrushinErgodicCoeff m.obsKernel)) ^ N) := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ₁
  set K : ℝ := (h.costLip : ℝ) + (h.alpha : ℝ) * β * (h.costBound / (1 - β))
  have hK_nonneg : 0 ≤ K := add_nonneg h.costLip.coe_nonneg
    (mul_nonneg (mul_nonneg h.alpha.coe_nonneg hβ₀) (div_nonneg h.costBound_nonneg h1β.le))
  set B : ℝ := stateDiam X *
    ((h.alpha : ℝ) * (stateDiam X / 2) * (2 - dobrushinErgodicCoeff m.obsKernel)) ^ N
  have hB_nonneg : 0 ≤ B := by
    have hdob := dobrushinErgodicCoeff_le_one m.obsKernel
    exact mul_nonneg (stateDiam_nonneg X) (pow_nonneg
      (mul_nonneg (mul_nonneg h.alpha.coe_nonneg (div_nonneg (stateDiam_nonneg X) zero_le_two))
        (by linarith)) N)
  have hK_div : (K / (1 - β)) * B =
      (((h.costLip : ℝ) * (1 - β) + (h.alpha : ℝ) * β * h.costBound) / (1 - β) ^ 2) * B := by
    dsimp only [K]; field_simp [h1β.ne']
  have hpol_app := (geometric_discounted_expectation_bound m z₀ γ N hβ₀ hβ₁ hK_nonneg hB_nonneg
    (f := extStationaryPolicyValue m γN β h.costBound) (g := extApproxValue m zStar β)
    (abs_extStationaryPolicyValue_le m γN hβ₀ hβ₁ h.cost_bounded)
    (fun zHat ↦ abs_approxOptimalValue_le m zStar hβ₀ hβ₁ h.cost_bounded N zHat.2)
    (oneStep_qGreedy_approx_diff_le_wasserstein h zStar hβ₀ hβ₁ hγN)
    (fun t ↦ expectedWassersteinStability_le_geometric h z₀ zStar N t)).trans_eq hK_div
  have happ_opt := value_diff_le_wasserstein_geometric h z₀ zStar hβ₀ hβ₁ N γ
  have h2C :
      (2 * ((h.costLip : ℝ) * (1 - β) + (h.alpha : ℝ) * β * h.costBound) / (1 - β) ^ 2) * B =
        (((h.costLip : ℝ) * (1 - β) + (h.alpha : ℝ) * β * h.costBound) / (1 - β) ^ 2) * B +
          (((h.costLip : ℝ) * (1 - β) + (h.alpha : ℝ) * β * h.costBound) / (1 - β) ^ 2) * B := by
    ring
  rw [h2C]
  exact (initWindowExpectation_add_le m z₀ γ N _ _ _ fun I₀ ↦ abs_sub_le _ _ _).trans
    (add_le_add hpol_app happ_opt)

/-- Asymptotic optimality of Q-greedy policies under Wasserstein filter contraction:
whenever $\alpha \frac{D}{2} (2 - \delta(Q)) < 1$, the expected performance loss of any sequence
of Q-greedy policies converges to $0$ as $N \to \infty$. -/
theorem qGreedyPolicy_loss_tendsto_zero_of_wasserstein [MetricSpace X] [CompactSpace X]
    [BorelSpace X] {m : POMDPModel X Y U} (h : MainAssumption m)
    (z₀ zStar : BeliefSpace X) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hcontr : (h.alpha : ℝ) * (stateDiam X / 2) * (2 - dobrushinErgodicCoeff m.obsKernel) < 1)
    (γSeq : ∀ N : ℕ, InfoWindow Y U N → U)
    (hγSeq : ∀ N : ℕ, IsQGreedyPolicy m zStar β N (γSeq N))
    (γ : ∀ k : ℕ, InfoWindow Y U k → U) :
    Filter.Tendsto
      (fun N : ℕ ↦ initWindowExpectation m z₀ γ N (fun I₀ ↦
        |extStationaryPolicyValue m (γSeq N) β h.costBound (z₀, I₀) -
          extOptimalValue m β h.costBound (z₀, I₀)|))
      Filter.atTop (𝓝 0) := by
  set ρ : ℝ := (h.alpha : ℝ) * (stateDiam X / 2) * (2 - dobrushinErgodicCoeff m.obsKernel)
  have hρ₀ : 0 ≤ ρ := by
    have hdob := dobrushinErgodicCoeff_le_one m.obsKernel
    exact mul_nonneg (mul_nonneg h.alpha.coe_nonneg
      (div_nonneg (stateDiam_nonneg X) zero_le_two)) (by linarith)
  set C0 : ℝ :=
    (2 * ((h.costLip : ℝ) * (1 - β) + (h.alpha : ℝ) * β * h.costBound) / (1 - β) ^ 2) *
      stateDiam X
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ₀ hcontr).const_mul C0)
    (fun N ↦ initWindowExpectation_nonneg m z₀ γ N fun _ ↦ abs_nonneg _)
    (fun N ↦ (qGreedyPolicy_loss_le_wasserstein_geometric h z₀ zStar hβ₀ hβ₁ N (hγSeq N) γ).trans_eq
      (by dsimp only [C0]; ring))

private lemma oneStep_qGreedy_approx_diff_le_tv (m : POMDPModel X Y U)
    (zStar : BeliefSpace X) {β C : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hC : 0 ≤ C)
    (hbound : ∀ x u, |m.cost x u| ≤ C) {N : ℕ}
    {γN : InfoWindow Y U N → U} (hγN : IsQGreedyPolicy m zStar β N γN)
    (zHat : ExtWindowState X Y U N) :
    |extStationaryPolicyValue m γN β C zHat - extApproxValue m zStar β zHat| ≤
      (C / (1 - β)) * tvDist ((windowBelief m zHat.1 zHat.2 : BeliefSpace X) : Measure X)
          ((windowBelief m zStar zHat.2 : BeliefSpace X) : Measure X) +
        β * maxWindowStepExpectation m 1
          (fun w ↦ |extStationaryPolicyValue m γN β C w - extApproxValue m zStar β w|) zHat := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ₁
  have happ : extApproxValue m zStar β zHat = approxWindowCost m zStar zHat.2 (γN zHat.2) +
      β * ∑ y' : Y, extApproxValue m zStar β (stepExtWindow m zHat (γN zHat.2) y') *
        approxWindowObsProb m zStar zHat.2 (γN zHat.2) y' :=
    approxOptimalValue_eq_qGreedyPolicy_bellman m zStar hβ₀ hβ₁ N hγN zHat.2
  rw [extStationaryPolicyValue_eq m γN hβ₀ hβ₁ hbound zHat, happ]
  have hb := abs_bellman_step_diff_le m zStar hβ₀ (div_nonneg hC h1β.le)
    (VTrue := extStationaryPolicyValue m γN β C) (VApprox := extApproxValue m zStar β)
    (fun w ↦ abs_approxOptimalValue_le m zStar hβ₀ hβ₁ hbound N w.2)
    zHat (γN zHat.2) (cost_diff_le_tv m zStar hC hbound zHat (γN zHat.2))
    (obsProb_tv_le m (windowBelief m zHat.1 zHat.2) (windowBelief m zStar zHat.2) (γN zHat.2))
  refine hb.trans_eq ?_
  set d := tvDist ((windowBelief m zHat.1 zHat.2 : BeliefSpace X) : Measure X)
    ((windowBelief m zStar zHat.2 : BeliefSpace X) : Measure X)
  have hcoeff : C + β * (C / (1 - β)) = C / (1 - β) := by field_simp [h1β.ne']; ring
  linarith [show C * d + β * (C / (1 - β)) * d = (C + β * (C / (1 - β))) * d by ring,
    congrArg (· * d) hcoeff]

private lemma oneStep_approx_opt_diff_le_tv (m : POMDPModel X Y U)
    (zStar : BeliefSpace X) {β C : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hC : 0 ≤ C)
    (hbound : ∀ x u, |m.cost x u| ≤ C) {N : ℕ} (zHat : ExtWindowState X Y U N) :
    |extApproxValue m zStar β zHat - extOptimalValue m β C zHat| ≤
      (C / (1 - β)) * tvDist ((windowBelief m zHat.1 zHat.2 : BeliefSpace X) : Measure X)
          ((windowBelief m zStar zHat.2 : BeliefSpace X) : Measure X) +
        β * maxWindowStepExpectation m 1
          (fun w ↦ |extApproxValue m zStar β w - extOptimalValue m β C w|) zHat := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ₁
  have happrox : extApproxValue m zStar β zHat =
      Finset.univ.inf' Finset.univ_nonempty fun u ↦
        approxWindowCost m zStar zHat.2 u +
          β * ∑ y' : Y, extApproxValue m zStar β (stepExtWindow m zHat u y') *
            approxWindowObsProb m zStar zHat.2 u y' := by
    change approxOptimalValue m zStar β N zHat.2 = _
    rw [← congrFun (approxOptimalValue_fixedPt m zStar hβ₀ hβ₁ N) zHat.2]; rfl
  have hopt : extOptimalValue m β C zHat =
      Finset.univ.inf' Finset.univ_nonempty fun u ↦
        beliefCost m (windowBelief m zHat.1 zHat.2) u +
          β * ∑ y' : Y, extOptimalValue m β C (stepExtWindow m zHat u y') *
            obsProb m (windowBelief m zHat.1 zHat.2) u y' := by
    change optimalBeliefValue m β C (windowBelief m zHat.1 zHat.2) = _
    rw [optimalBeliefValue_eq_inf m hβ₀ hβ₁ hbound]
    refine Finset.inf'_congr Finset.univ_nonempty rfl fun u _ ↦ ?_
    congr 1; congr 1
    refine Finset.sum_congr rfl fun y' _ ↦ ?_
    rw [stepExtWindow_def]
    change optimalBeliefValue m β C (bayesFilter m (windowBelief m zHat.1 zHat.2) u y') *
        obsProb m (windowBelief m zHat.1 zHat.2) u y' =
      optimalBeliefValue m β C
        (windowBelief m (predictorUpdate m zHat.1 (zHat.2.1 0) (oldestAction zHat.2 u))
          (shiftInfoWindow zHat.2 u y')) *
        obsProb m (windowBelief m zHat.1 zHat.2) u y'
    rw [windowBelief_shift]
  rw [happrox, hopt, abs_sub_comm]
  refine (inf'_sub_inf'_le_q Finset.univ Finset.univ_nonempty _ _).trans
    (Finset.sup'_le Finset.univ_nonempty _ fun u _ ↦ ?_)
  have hb := abs_bellman_step_diff_le m zStar hβ₀ (div_nonneg hC h1β.le)
    (VTrue := extOptimalValue m β C) (VApprox := extApproxValue m zStar β)
    (fun w ↦ abs_approxOptimalValue_le m zStar hβ₀ hβ₁ hbound N w.2)
    zHat u (cost_diff_le_tv m zStar hC hbound zHat u)
    (obsProb_tv_le m (windowBelief m zHat.1 zHat.2) (windowBelief m zStar zHat.2) u)
  have habs_symm :
      (fun w : ExtWindowState X Y U N ↦ |extOptimalValue m β C w - extApproxValue m zStar β w|) =
      (fun w : ExtWindowState X Y U N ↦ |extApproxValue m zStar β w - extOptimalValue m β C w|) :=
    funext fun w ↦ abs_sub_comm _ _
  rw [habs_symm] at hb
  refine hb.trans_eq ?_
  set d := tvDist ((windowBelief m zHat.1 zHat.2 : BeliefSpace X) : Measure X)
    ((windowBelief m zStar zHat.2 : BeliefSpace X) : Measure X)
  have hcoeff : C + β * (C / (1 - β)) = C / (1 - β) := by field_simp [h1β.ne']; ring
  linarith [show C * d + β * (C / (1 - β)) * d = (C + β * (C / (1 - β))) * d by ring,
    congrArg (· * d) hcoeff]

private lemma maxInit_maxStep_windowBeliefTvDist_succ_le (m : POMDPModel X Y U)
    (h : MixingKernelAssumption m) (z₀ zStar : BeliefSpace X) (N t : ℕ) :
    maxInitWindowExpectation m z₀ (N + 1) (fun I₀ ↦
      maxWindowStepExpectation m t
        (fun zHat ↦ tvDist ((windowBelief m zHat.1 zHat.2 : BeliefSpace X) : Measure X)
          ((windowBelief m zStar zHat.2 : BeliefSpace X) : Measure X)) (z₀, I₀)) ≤
      (supHilbertContractionRate h) ^ N * ((2 / Real.log 3) * hilbertInitDiameter h) := by
  have hpoint : ∀ zHat : ExtWindowState X Y U (N + 1),
      tvDist ((windowBelief m zHat.1 zHat.2 : BeliefSpace X) : Measure X)
        ((windowBelief m zStar zHat.2 : BeliefSpace X) : Measure X) ≤
        (supHilbertContractionRate h) ^ N * ((2 / Real.log 3) * hilbertInitDiameter h) := by
    intro zHat
    have hcomp := comparableMeasures_windowBelief_succ m h zHat.1 zStar N zHat.2
    have htv := tvDist_le_two_div_log_three_mul_hilbertProjDist
      ((windowBelief m zHat.1 zHat.2 : BeliefSpace X) : Measure X)
      ((windowBelief m zStar zHat.2 : BeliefSpace X) : Measure X) hcomp
    have hh := hilbertProjDist_windowBelief_succ_le_const m h zHat.1 zStar N zHat.2
    have hlog3 : 0 ≤ 2 / Real.log 3 := div_nonneg zero_le_two (Real.log_nonneg (by norm_num))
    exact htv.trans ((mul_le_mul_of_nonneg_left hh hlog3).trans_eq (by ring))
  exact (maxInitWindowExpectation_mono m z₀ (N + 1) fun I₀ ↦
    (maxWindowStepExpectation_mono m t hpoint (z₀, I₀)).trans_eq
      (maxWindowStepExpectation_const m t _ _)).trans_eq
    (maxInitWindowExpectation_const m z₀ (N + 1) _)

/-- Near-optimality of any Q-greedy finite-window policy $\gamma^{N+1}$ under
`MixingKernelAssumption`:
$$E_{z_0^-}^{\gamma}\left[\left|J_\beta(\hat{z}_0, \gamma^{N+1}) -
J_\beta^*(\hat{z}_0)\right|\right] \le
\frac{2 \|c\|_\infty}{(1 - \beta)^2} r^N \left(\frac{2}{\log 3} H_0\right).$$ -/
theorem qGreedyPolicy_loss_le_hilbert_geometric (m : POMDPModel X Y U)
    (h : MixingKernelAssumption m) (z₀ zStar : BeliefSpace X)
    {β C : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hbound : ∀ x u, |m.cost x u| ≤ C)
    (N : ℕ) {γN : InfoWindow Y U (N + 1) → U}
    (hγN : IsQGreedyPolicy m zStar β (N + 1) γN) (γ : ∀ k : ℕ, InfoWindow Y U k → U) :
    initWindowExpectation m z₀ γ (N + 1) (fun I₀ ↦
      |extStationaryPolicyValue m γN β C (z₀, I₀) - extOptimalValue m β C (z₀, I₀)|) ≤
      (2 * C / (1 - β) ^ 2) *
        ((supHilbertContractionRate h) ^ N * ((2 / Real.log 3) * hilbertInitDiameter h)) := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure (z₀ : Measure X)
  have hC : 0 ≤ C := (abs_nonneg (m.cost (Classical.arbitrary X) (Classical.arbitrary U))).trans
    (hbound _ _)
  have h1β : 0 < 1 - β := sub_pos.mpr hβ₁
  set K : ℝ := C / (1 - β)
  have hK_nonneg : 0 ≤ K := div_nonneg hC h1β.le
  set B : ℝ := (supHilbertContractionRate h) ^ N * ((2 / Real.log 3) * hilbertInitDiameter h)
  have hB_nonneg : 0 ≤ B := mul_nonneg (pow_nonneg (supHilbertContractionRate_nonneg h) N)
    (mul_nonneg (div_nonneg zero_le_two (Real.log_nonneg (by norm_num)))
      (hilbertInitDiameter_nonneg h))
  have hK_div : (K / (1 - β)) * B = (C / (1 - β) ^ 2) * B := by
    dsimp only [K]; field_simp [h1β.ne']
  have hpol_app := (geometric_discounted_expectation_bound m z₀ γ (N + 1)
    hβ₀ hβ₁ hK_nonneg hB_nonneg
    (f := extStationaryPolicyValue m γN β C) (g := extApproxValue m zStar β)
    (abs_extStationaryPolicyValue_le m γN hβ₀ hβ₁ hbound)
    (fun zHat ↦ abs_approxOptimalValue_le m zStar hβ₀ hβ₁ hbound (N + 1) zHat.2)
    (oneStep_qGreedy_approx_diff_le_tv m zStar hβ₀ hβ₁ hC hbound hγN)
    (maxInit_maxStep_windowBeliefTvDist_succ_le m h z₀ zStar N)).trans_eq hK_div
  have happ_opt := (geometric_discounted_expectation_bound m z₀ γ (N + 1)
    hβ₀ hβ₁ hK_nonneg hB_nonneg
    (f := extApproxValue m zStar β) (g := extOptimalValue m β C)
    (fun zHat ↦ abs_approxOptimalValue_le m zStar hβ₀ hβ₁ hbound (N + 1) zHat.2)
    (fun zHat ↦ abs_optimalBeliefValue_le m hβ₀ hβ₁ hbound _)
    (oneStep_approx_opt_diff_le_tv m zStar hβ₀ hβ₁ hC hbound)
    (maxInit_maxStep_windowBeliefTvDist_succ_le m h z₀ zStar N)).trans_eq hK_div
  have h2C : (2 * C / (1 - β) ^ 2) * B = (C / (1 - β) ^ 2) * B + (C / (1 - β) ^ 2) * B := by ring
  rw [h2C]
  exact (initWindowExpectation_add_le m z₀ γ (N + 1) _ _ _ fun I₀ ↦ abs_sub_le _ _ _).trans
    (add_le_add hpol_app happ_opt)

/-- Asymptotic optimality of Q-greedy policies under Hilbert projective filter contraction:
under `MixingKernelAssumption`, the expected performance loss of any sequence of Q-greedy
policies converges to $0$ as $N \to \infty$. -/
theorem qGreedyPolicy_loss_tendsto_zero_of_hilbert (m : POMDPModel X Y U)
    (h : MixingKernelAssumption m) (z₀ zStar : BeliefSpace X)
    {β C : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hbound : ∀ x u, |m.cost x u| ≤ C)
    (γSeq : ∀ N : ℕ, InfoWindow Y U (N + 1) → U)
    (hγSeq : ∀ N : ℕ, IsQGreedyPolicy m zStar β (N + 1) (γSeq N))
    (γ : ∀ k : ℕ, InfoWindow Y U k → U) :
    Filter.Tendsto
      (fun N : ℕ ↦ initWindowExpectation m z₀ γ (N + 1) (fun I₀ ↦
        |extStationaryPolicyValue m (γSeq N) β C (z₀, I₀) - extOptimalValue m β C (z₀, I₀)|))
      Filter.atTop (𝓝 0) := by
  set r : ℝ := supHilbertContractionRate h
  have hr₀ : 0 ≤ r := supHilbertContractionRate_nonneg h
  have hr₁ : r < 1 := supHilbertContractionRate_lt_one h
  set C0 : ℝ := (2 * C / (1 - β) ^ 2) * ((2 / Real.log 3) * hilbertInitDiameter h)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr₀ hr₁).const_mul C0)
    (fun N ↦ initWindowExpectation_nonneg m z₀ γ (N + 1) fun _ ↦ abs_nonneg _)
    (fun N ↦ (qGreedyPolicy_loss_le_hilbert_geometric m h z₀ zStar hβ₀ hβ₁ hbound N
      (hγSeq N) γ).trans_eq (by dsimp only [C0]; ring))

end QBellman

/-! ### Approximate Finite-Window MDP Kernel and Eventual Q-Greedy Optimality -/

section FiniteWindowMDPBridge

variable [Fintype Y] [MeasurableSingletonClass Y] [Fintype U] [Nonempty U]

/-- Transition probability matrix $P^N(J \mid I, u)$ on `InfoWindow Y U N` for the approximate
finite-window MDP, assigning `approxWindowObsProb m zStar I u y'` when
$J = \mathrm{shiftInfoWindow}\ I\ u\ y'$ and `0` otherwise. -/
noncomputable def approxWindowMDPKernel (m : POMDPModel X Y U) (zStar : BeliefSpace X)
    (N : ℕ) (I : InfoWindow Y U N) (u : U) (J : InfoWindow Y U N) : ℝ := by
  classical
  exact if J = shiftInfoWindow I u (J.1 (Fin.last N)) then
    approxWindowObsProb m zStar I u (J.1 (Fin.last N))
  else 0

omit [Fintype Y] [Fintype U] [Nonempty U] in
lemma approxWindowMDPKernel_shift (m : POMDPModel X Y U) (zStar : BeliefSpace X)
    (N : ℕ) (I : InfoWindow Y U N) (u : U) (y' : Y) :
    approxWindowMDPKernel m zStar N I u (shiftInfoWindow I u y') =
      approxWindowObsProb m zStar I u y' := by
  classical
  simp [approxWindowMDPKernel]

omit [Nonempty U] in
lemma sum_approxWindowMDPKernel_mul (m : POMDPModel X Y U) (zStar : BeliefSpace X)
    (N : ℕ) (I : InfoWindow Y U N) (u : U) (f : InfoWindow Y U N → ℝ) :
    ∑ J : InfoWindow Y U N, approxWindowMDPKernel m zStar N I u J * f J =
      ∑ y' : Y, approxWindowObsProb m zStar I u y' * f (shiftInfoWindow I u y') := by
  classical
  have hbij : ∀ (g : InfoWindow Y U N → ℝ),
      (∑ J : InfoWindow Y U N, if J = shiftInfoWindow I u (J.1 (Fin.last N)) then g J else 0) =
        ∑ y' : Y, g (shiftInfoWindow I u y') := by
    intro g
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun J _ ↦ J.1 (Fin.last N)) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro J₁ h₁ J₂ h₂ heq
      rw [Finset.mem_filter] at h₁ h₂
      rw [h₁.2, h₂.2, heq]
    · intro y' _
      refine ⟨shiftInfoWindow I u y', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · simp
      · simp
    · intro J hJ
      rw [Finset.mem_filter] at hJ
      exact congrArg g hJ.2
  calc
    ∑ J : InfoWindow Y U N, approxWindowMDPKernel m zStar N I u J * f J
        = ∑ J : InfoWindow Y U N,
            if J = shiftInfoWindow I u (J.1 (Fin.last N)) then
              approxWindowObsProb m zStar I u (J.1 (Fin.last N)) * f J
            else 0 := by
          refine Finset.sum_congr rfl fun J _ ↦ ?_
          dsimp only [approxWindowMDPKernel]; split_ifs <;> simp
    _ = ∑ y' : Y, approxWindowObsProb m zStar I u y' * f (shiftInfoWindow I u y') := by
          simpa using hbij fun J ↦ approxWindowObsProb m zStar I u (J.1 (Fin.last N)) * f J

omit [Nonempty U] in
lemma isMDPTransitionKernel_approxWindowMDPKernel (m : POMDPModel X Y U)
    (zStar : BeliefSpace X) (N : ℕ) :
    IsMDPTransitionKernel (approxWindowMDPKernel m zStar N) := by
  rw [isMDPTransitionKernel_iff]
  refine fun u ↦ ⟨fun I J ↦ ?_, fun I ↦ ?_⟩
  · classical
    dsimp only [approxWindowMDPKernel]; split_ifs
    · exact approxWindowObsProb_nonneg m zStar I u _
    · exact le_rfl
  · simpa [sum_approxWindowObsProb] using
      sum_approxWindowMDPKernel_mul m zStar N I u (fun _ ↦ 1)

theorem approxOptimalQ_eq_mdpOptimalQValue (m : POMDPModel X Y U) (zStar : BeliefSpace X)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (N : ℕ) (I : InfoWindow Y U N) (u : U) :
    approxOptimalQ m zStar β N I u =
      mdpOptimalQValue (approxWindowMDPKernel m zStar N) (approxWindowCost m zStar) β (I, u) := by
  have hP := isMDPTransitionKernel_approxWindowMDPKernel m zStar N
  have hfp : mdpBellmanQOp (approxWindowMDPKernel m zStar N) (approxWindowCost m zStar) β
      (fun p : InfoWindow Y U N × U ↦ approxOptimalQ m zStar β N p.1 p.2) =
      fun p ↦ approxOptimalQ m zStar β N p.1 p.2 := by
    ext ⟨J, v⟩
    rw [mdpBellmanQOp_apply, ← congrFun (congrFun (approxOptimalQ_fixedPt m zStar hβ₀ hβ₁ N) J) v,
      approxQBellmanOp_def]
    congr 2
    rw [sum_approxWindowMDPKernel_mul]
    refine Finset.sum_congr rfl fun y' _ ↦ ?_
    dsimp only; ring
  exact congrFun (eq_mdpOptimalQValue_of_fixedPt hP (approxWindowCost m zStar) hβ₀ hβ₁ hfp) (I, u)

/-- Any sequence of finite-window Q-tables converging pointwise to `approxOptimalQ` yields greedy
policies that eventually lie in $\argmin_u Q^*(I, u)$ (`IsQGreedyPolicy`) and achieve the exact
optimal value of the approximate finite-window MDP. -/
theorem eventually_isQGreedyPolicy_of_tendsto (m : POMDPModel X Y U) (zStar : BeliefSpace X)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (N : ℕ) {Q : ℕ → InfoWindow Y U N → U → ℝ}
    (hQ : ∀ I u, Filter.Tendsto (fun t ↦ Q t I u) Filter.atTop (𝓝 (approxOptimalQ m zStar β N I u)))
    {π : ℕ → InfoWindow Y U N → U}
    (hπ : ∀ t I u, Q t I (π t I) ≤ Q t I u) :
    ∀ᶠ t in Filter.atTop, IsQGreedyPolicy m zStar β N (π t) := by
  have hgap : ∀ I : InfoWindow Y U N, ∃ δ > 0, ∀ u : U,
      (∀ v, approxOptimalQ m zStar β N I u ≤ approxOptimalQ m zStar β N I v) ∨
        approxOptimalValue m zStar β N I + δ ≤ approxOptimalQ m zStar β N I u := by
    intro I
    let Sbad : Finset U := Finset.univ.filter fun u ↦
      ¬ ∀ v : U, approxOptimalQ m zStar β N I u ≤ approxOptimalQ m zStar β N I v
    by_cases hne : Sbad.Nonempty
    · obtain ⟨umin, humin_mem, humin_le⟩ :=
        Finset.exists_min_image Sbad (fun u ↦ approxOptimalQ m zStar β N I u) hne
      have hnot : ∃ v, approxOptimalQ m zStar β N I v < approxOptimalQ m zStar β N I umin := by
        simpa [Sbad] using humin_mem
      obtain ⟨v₀, hv₀⟩ := hnot
      have hmin_le : approxOptimalValue m zStar β N I ≤ approxOptimalQ m zStar β N I v₀ := by
        rw [approxOptimalValue_eq_inf_approxOptimalQ m zStar hβ₀ hβ₁]
        exact Finset.inf'_le _ (Finset.mem_univ v₀)
      refine ⟨approxOptimalQ m zStar β N I umin - approxOptimalValue m zStar β N I,
        by linarith, fun u ↦ ?_⟩
      by_cases hu : ∀ v : U, approxOptimalQ m zStar β N I u ≤ approxOptimalQ m zStar β N I v
      · exact Or.inl hu
      · right
        have hu_mem : u ∈ Sbad := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩
        linarith [humin_le u hu_mem]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine ⟨1, zero_lt_one, fun u ↦ Or.inl ?_⟩
      have hmem : u ∉ Sbad := by rw [hne]; exact Finset.notMem_empty u
      simpa [Sbad] using hmem
  choose δ hδ_pos hδ_spec using hgap
  have hevI : ∀ I : InfoWindow Y U N, ∀ᶠ t in Filter.atTop,
      ∀ u, approxOptimalQ m zStar β N I (π t I) ≤ approxOptimalQ m zStar β N I u := by
    intro I
    obtain ⟨uStar, _, huStar_min⟩ := Finset.exists_min_image (Finset.univ : Finset U)
      (fun u ↦ approxOptimalQ m zStar β N I u) Finset.univ_nonempty
    have huStar_val : approxOptimalQ m zStar β N I uStar = approxOptimalValue m zStar β N I := by
      rw [approxOptimalValue_eq_inf_approxOptimalQ m zStar hβ₀ hβ₁]
      exact le_antisymm
        (Finset.le_inf' Finset.univ_nonempty _ fun v _ ↦ huStar_min v (Finset.mem_univ v))
        (Finset.inf'_le _ (Finset.mem_univ uStar))
    have hclose : ∀ u : U, ∀ᶠ t in Filter.atTop,
        |Q t I u - approxOptimalQ m zStar β N I u| < δ I / 3 := fun u ↦
      (Metric.tendsto_nhds.mp (hQ I u) (δ I / 3)
        (div_pos (hδ_pos I) (by norm_num))).mono
        fun t ht ↦ by simpa [Real.dist_eq] using ht
    filter_upwards [Filter.eventually_all.mpr hclose] with t ht
    rcases hδ_spec I (π t I) with hgood | hbad
    · exact hgood
    · exfalso
      have h1 := abs_lt.mp (ht (π t I))
      have h2 := abs_lt.mp (ht uStar)
      have h3 := hπ t I uStar
      linarith [hδ_pos I, huStar_val]
  simpa only [IsQGreedyPolicy] using Filter.eventually_all.mpr hevI

/-- Pointwise convergence of finite-window Q-tables implies the greedy deterministic policy value
on the approximate MDP eventually equals `mdpOptimalValue`. -/
theorem eventually_mdpPolicyValue_qGreedy_eq_of_tendsto (m : POMDPModel X Y U)
    (zStar : BeliefSpace X) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (N : ℕ)
    {Q : ℕ → InfoWindow Y U N → U → ℝ}
    (hQ : ∀ I u, Filter.Tendsto (fun t ↦ Q t I u) Filter.atTop (𝓝 (approxOptimalQ m zStar β N I u)))
    {π : ℕ → InfoWindow Y U N → U}
    (hπ : ∀ t I u, Q t I (π t I) ≤ Q t I u) :
    ∀ᶠ t in Filter.atTop,
      mdpPolicyValue (approxWindowMDPKernel m zStar N) (approxWindowCost m zStar) β
          (deterministicPolicyMatrix (π t)) =
        mdpOptimalValue (approxWindowMDPKernel m zStar N) (approxWindowCost m zStar) β := by
  have hP := isMDPTransitionKernel_approxWindowMDPKernel m zStar N
  refine eventually_mdpPolicyValue_greedy_eq_of_tendsto hP (approxWindowCost m zStar) hβ₀ hβ₁
    (Q := fun t p ↦ Q t p.1 p.2) ?_ ?_
  · rintro ⟨I, u⟩
    simpa only [approxOptimalQ_eq_mdpOptimalQValue m zStar hβ₀ hβ₁ N] using hQ I u
  · intro t I
    exact le_antisymm
      (Finset.le_inf' Finset.univ_nonempty _ fun u _ ↦ hπ t I u)
      (Finset.inf'_le (fun v ↦ Q t I v) (Finset.mem_univ (π t I)))

end FiniteWindowMDPBridge

end FiniteWindowQLearning

end Papers.arxiv_2409_04351
