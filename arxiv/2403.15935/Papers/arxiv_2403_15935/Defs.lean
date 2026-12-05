module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fnu Hairi, Zifan Zhang, Jia Liu, "Sample
   and Communication Efficient Fully Decentralized MARL Policy Evaluation via a New Approach:
   Local TD update", arXiv:2403.15935, https://arxiv.org/abs/2403.15935. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import TauCeti.Probability.Kernel.PMF
public import TauCeti.Probability.MarkovChain.Period

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Definitions for Decentralized Local-TD MARL Policy Evaluation (`arXiv:2403.15935`)

This module formalizes the system model, technical assumptions, algorithms, and steady-state
quantities from Fnu Hairi, Zifan Zhang, and Jia Liu, *"Sample and Communication Efficient Fully
Decentralized MARL Policy Evaluation via a New Approach: Local TD update"* (`arXiv:2403.15935`,
Sections 3–5 and Appendix A).

## Main definitions

* `NetworkedMultiAgentMDP`: Definition 1 (`def: model`), the five-tuple
  `(\mathcal{S}, \{\mathcal{A}^i\}_{i \in \mathcal{N}}, P, \{r^i\}_{i \in \mathcal{N}},
  \mathcal{G})`.
* `jointPolicy`, `stateTransitionPMF`, `stateTransitionMatrix`, `stateKernel`, `stateActionKernel`,
  `trajectoryLaw`: the induced Markov chain and trajectory distribution via Mathlib's
  `ProbabilityTheory.Kernel.trajMeasure`.
* `IsIrreducibleAperiodic`, `HasBoundedRewards`, `IsConsensusWeightMatrix`, `IsValidFeatureMap`:
  Assumptions 1–4 (`ass: dis`, `ass: r_bou`, `ass: gra`, `ass: fea`).
* `steadyStateObj`, `tdMatrix`, `tdVector`, `tdFixedPoint`, `augmentedMatrix`, `matL2Norm`,
  `SatisfiesMixingTime`: the average-reward objective `J_\pi`, TD matrix `\Psi`, drift vector `b`,
  ODE fixed point `w^*`, augmented ODE matrix `\tilde{\Psi}`, `\ell_2` matrix norm, and
  mixing-time criterion.
* `localTDRound`, `localTDW`, `localTDMu`, `localTDAvgW`, `localTDAvgMu`, `consensusErrorVec`,
  `consensusErrorMatrix`: Algorithm 1 (`alg: local_average`) and its consensus error `Q_{l,k}`.
* `singleAgentTD`, `singleAgentW`, `singleAgentMu`: Algorithm 2 (`alg: sa_average`).
* `consensusKappa1`, `consensusKappa2`, `consensusRho`: explicit constants of Lemma 1.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators ENNReal RealInnerProductSpace

namespace Papers.arxiv_2403_15935

/-! ### System Model (Section 3.1, Definition 1) -/

/-- Joint action space `\mathcal{A} = \prod_{i \in \mathcal{N}} \mathcal{A}^i`. -/
abbrev JointAct {N : ℕ} (Act : Fin N → Type*) : Type _ :=
  ∀ i : Fin N, Act i

/-- Decentralized local policies `\pi = \{\pi^i\}_{i \in \mathcal{N}}`, where each agent `i`
maps a global state `s` to a distribution over its local action set `\mathcal{A}^i`. -/
abbrev LocalPolicy (N : ℕ) (S : Type*) (Act : Fin N → Type*) : Type _ :=
  ∀ i : Fin N, S → PMF (Act i)

/-- **Definition 1 (`def: model`)**: A networked multi-agent Markov decision process
`(\mathcal{S}, \{\mathcal{A}^i\}_{i \in \mathcal{N}}, P, \{r^i\}_{i \in \mathcal{N}}, \mathcal{G})`
with `N` agents, global state space `S`, local action spaces `Act i`, state transition kernel
`transition`, deterministic local rewards `reward`, and undirected communication graph `network`. -/
@[ext]
structure NetworkedMultiAgentMDP (N : ℕ) (S : Type*) (Act : Fin N → Type*) where
  /-- Global state transition probability `P(\cdot \mid s, a)`. -/
  transition : S → JointAct Act → PMF S
  /-- Deterministic local reward function `r^i(s, a)` for each agent `i`. -/
  reward : ∀ _i : Fin N, S → JointAct Act → ℝ
  /-- Undirected communication network `\mathcal{G} = (\mathcal{N}, \mathcal{E})`. -/
  network : SimpleGraph (Fin N)

section InducedMarkovChain

variable {N : ℕ} {S : Type*} {Act : Fin N → Type*}

/-- The product joint policy `\pi(a \mid s) = \prod_{i=1}^N \pi^i(a^i \mid s)` on finite action
spaces. -/
def jointPolicy [∀ i, Fintype (Act i)] (π : LocalPolicy N S Act) (s : S) :
    PMF (JointAct Act) :=
  ⟨fun a ↦ ∏ i : Fin N, π i s (a i), by
    have hsum : ∑ a : JointAct Act, ∏ i : Fin N, π i s (a i) =
        ∏ i : Fin N, ∑ x : Act i, π i s x := by
      classical
      simpa using (Fintype.prod_sum (fun i (x : Act i) ↦ π i s x)).symm
    have hone : ∑ a : JointAct Act, ∏ i : Fin N, π i s (a i) = 1 := by
      rw [hsum]
      refine Finset.prod_eq_one fun i _ ↦ ?_
      have hi := (π i s).tsum_coe
      rwa [tsum_fintype] at hi
    rw [← hone]
    exact hasSum_fintype _⟩

/-- Evaluation of the joint policy probability mass function. -/
theorem jointPolicy_apply [∀ i, Fintype (Act i)] (π : LocalPolicy N S Act) (s : S)
    (a : JointAct Act) : jointPolicy π s a = ∏ i : Fin N, π i s (a i) := by
  rfl

/-- The global average reward `\bar{r}(s, a) = \frac{1}{N} \sum_{i \in \mathcal{N}} r^i(s, a)`. -/
def avgReward (mdp : NetworkedMultiAgentMDP N S Act) (s : S) (a : JointAct Act) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, mdp.reward i s a

/-- Evaluation of `avgReward`. -/
theorem avgReward_eq (mdp : NetworkedMultiAgentMDP N S Act) (s : S) (a : JointAct Act) :
    avgReward mdp s a = (N : ℝ)⁻¹ * ∑ i : Fin N, mdp.reward i s a := by
  rfl

/-- Expected average reward at state `s` under joint policy `\pi`:
`\bar{R}(s) = \sum_{a \in \mathcal{A}} \pi(a \mid s) \bar{r}(s, a)`. -/
def expectedAvgReward [∀ i, Fintype (Act i)] (mdp : NetworkedMultiAgentMDP N S Act)
    (π : LocalPolicy N S Act) (s : S) : ℝ :=
  ∑ a : JointAct Act, (jointPolicy π s a).toReal * avgReward mdp s a

/-- Evaluation of `expectedAvgReward`. -/
theorem expectedAvgReward_eq [∀ i, Fintype (Act i)] (mdp : NetworkedMultiAgentMDP N S Act)
    (π : LocalPolicy N S Act) (s : S) :
    expectedAvgReward mdp π s =
      ∑ a : JointAct Act, (jointPolicy π s a).toReal * avgReward mdp s a := by
  rfl

/-- State transition PMF induced by policy `\pi`:
`P^\pi(s' \mid s) = \sum_{a \in \mathcal{A}} \pi(a \mid s) P(s' \mid s, a)`. -/
def stateTransitionPMF [∀ i, Fintype (Act i)] (mdp : NetworkedMultiAgentMDP N S Act)
    (π : LocalPolicy N S Act) (s : S) : PMF S :=
  (jointPolicy π s).bind (mdp.transition s)

/-- Evaluation of `stateTransitionPMF` as a finite sum over joint actions. -/
theorem stateTransitionPMF_apply [∀ i, Fintype (Act i)] (mdp : NetworkedMultiAgentMDP N S Act)
    (π : LocalPolicy N S Act) (s s' : S) :
    stateTransitionPMF mdp π s s' =
      ∑ a : JointAct Act, jointPolicy π s a * mdp.transition s a s' := by
  simp [stateTransitionPMF, PMF.bind_apply, tsum_fintype]

/-- Real-valued transition matrix `P^\pi \in \mathbb{R}^{|\mathcal{S}| \times |\mathcal{S}|}`
induced by policy `\pi`. -/
def stateTransitionMatrix [∀ i, Fintype (Act i)] (mdp : NetworkedMultiAgentMDP N S Act)
    (π : LocalPolicy N S Act) : Matrix S S ℝ :=
  Matrix.of fun s s' ↦ (stateTransitionPMF mdp π s s').toReal

/-- Entry evaluation of `stateTransitionMatrix`. -/
theorem stateTransitionMatrix_apply [∀ i, Fintype (Act i)] (mdp : NetworkedMultiAgentMDP N S Act)
    (π : LocalPolicy N S Act) (s s' : S) :
    stateTransitionMatrix mdp π s s' = (stateTransitionPMF mdp π s s').toReal := by
  rfl

/-- Every entry of `stateTransitionMatrix` is nonnegative. -/
theorem stateTransitionMatrix_nonneg [∀ i, Fintype (Act i)] (mdp : NetworkedMultiAgentMDP N S Act)
    (π : LocalPolicy N S Act) (s s' : S) :
    0 ≤ stateTransitionMatrix mdp π s s' :=
  ENNReal.toReal_nonneg

/-- `stateTransitionMatrix` is row-stochastic. -/
theorem stateTransitionMatrix_mem_rowStochastic [Fintype S] [DecidableEq S]
    [∀ i, Fintype (Act i)] (mdp : NetworkedMultiAgentMDP N S Act) (π : LocalPolicy N S Act) :
    stateTransitionMatrix mdp π ∈ rowStochastic ℝ S := by
  rw [mem_rowStochastic]
  refine ⟨fun s s' ↦ ENNReal.toReal_nonneg, ?_⟩
  ext s
  simp only [mulVec, dotProduct, Pi.one_apply, mul_one, stateTransitionMatrix_apply]
  have hne : ∀ s' ∈ (Finset.univ : Finset S), stateTransitionPMF mdp π s s' ≠ ⊤ :=
    fun s' _ ↦ PMF.apply_ne_top _ _
  rw [← ENNReal.toReal_sum hne]
  have hsum : ∑ s' : S, stateTransitionPMF mdp π s s' = 1 := by
    have h := (stateTransitionPMF mdp π s).tsum_coe
    rwa [tsum_fintype] at h
  rw [hsum, ENNReal.toReal_one]

/-- Markov kernel on the state space `S` induced by policy `\pi`. -/
def stateKernel [Fintype S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    [∀ i, Fintype (Act i)] (mdp : NetworkedMultiAgentMDP N S Act)
    (π : LocalPolicy N S Act) : Kernel S S :=
  Kernel.ofPMF (stateTransitionPMF mdp π)

/-- `stateKernel` equals `Kernel.ofPMF (stateTransitionPMF mdp π)`. -/
theorem stateKernel_eq [Fintype S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    [∀ i, Fintype (Act i)] (mdp : NetworkedMultiAgentMDP N S Act) (π : LocalPolicy N S Act) :
    stateKernel mdp π = Kernel.ofPMF (stateTransitionPMF mdp π) := by
  rfl

/-- `stateKernel` is a Markov kernel. -/
instance instIsMarkovKernelStateKernel [Fintype S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    [∀ i, Fintype (Act i)] (mdp : NetworkedMultiAgentMDP N S Act) (π : LocalPolicy N S Act) :
    IsMarkovKernel (stateKernel mdp π) := by
  unfold stateKernel
  infer_instance

/-- One-step state-action transition PMF: given `(s_t, a_t)`, draw
`s_{t+1} \sim P(\cdot \mid s_t, a_t)` and then `a_{t+1} \sim \pi(\cdot \mid s_{t+1})`. -/
def stateActionStep [∀ i, Fintype (Act i)] (mdp : NetworkedMultiAgentMDP N S Act)
    (π : LocalPolicy N S Act) (sa : S × JointAct Act) : PMF (S × JointAct Act) :=
  (mdp.transition sa.1 sa.2).bind fun s' ↦ (jointPolicy π s').map fun a' ↦ (s', a')

/-- Evaluation of `stateActionStep` at `(s', a')`. -/
theorem stateActionStep_apply [Finite S] [∀ i, Fintype (Act i)]
    (mdp : NetworkedMultiAgentMDP N S Act) (π : LocalPolicy N S Act)
    (sa sa' : S × JointAct Act) :
    stateActionStep mdp π sa sa' = mdp.transition sa.1 sa.2 sa'.1 * jointPolicy π sa'.1 sa'.2 := by
  classical
  have : Fintype S := Fintype.ofFinite S
  simp only [stateActionStep, PMF.bind_apply, PMF.map_apply, tsum_fintype]
  rw [Finset.sum_eq_single sa'.1]
  · rw [Finset.sum_eq_single sa'.2]
    · rcases sa' with ⟨s', a'⟩
      simp
    · intro b _ hb
      have hne : ¬ sa' = (sa'.1, b) := fun h ↦ hb (congrArg Prod.snd h).symm
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ sa'.2) h
  · intro s _ hs
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun b _ ↦ ?_)
    have hne : sa' ≠ (s, b) := fun h ↦ hs (congrArg Prod.fst h).symm
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ sa'.1) h

/-- Initial state-action distribution when starting at deterministic state `s₀` and sampling
`a₀ \sim \pi(\cdot \mid s₀)`. -/
def initStateActionPMF [∀ i, Fintype (Act i)] (π : LocalPolicy N S Act) (s₀ : S) :
    PMF (S × JointAct Act) :=
  (jointPolicy π s₀).map fun a₀ ↦ (s₀, a₀)

/-- Evaluation of `initStateActionPMF`. -/
theorem initStateActionPMF_apply [DecidableEq S] [∀ i, Fintype (Act i)]
    (π : LocalPolicy N S Act) (s₀ : S) (sa : S × JointAct Act) :
    initStateActionPMF π s₀ sa = if sa.1 = s₀ then jointPolicy π s₀ sa.2 else 0 := by
  classical
  simp only [initStateActionPMF, PMF.map_apply, tsum_fintype]
  by_cases h : sa.1 = s₀
  · simp only [h, ↓reduceIte]
    rw [Finset.sum_eq_single sa.2]
    · rcases sa with ⟨s, a⟩
      dsimp only at h ⊢
      subst h
      simp
    · intro b _ hb
      have hne : sa ≠ (s₀, b) := fun heq ↦ hb (congrArg Prod.snd heq).symm
      simp [hne]
    · intro hm
      exact absurd (Finset.mem_univ sa.2) hm
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    have hne : sa ≠ (s₀, b) := fun heq ↦ h (congrArg Prod.fst heq)
    simp [hne]

/-- Markov transition kernel on `S × JointAct Act` for the joint state-action trajectory. -/
def stateActionKernel [Fintype S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    [∀ i, Fintype (Act i)] [∀ i, MeasurableSpace (Act i)] [∀ i, DiscreteMeasurableSpace (Act i)]
    (mdp : NetworkedMultiAgentMDP N S Act) (π : LocalPolicy N S Act) :
    Kernel (S × JointAct Act) (S × JointAct Act) :=
  Kernel.ofPMF (stateActionStep mdp π)

/-- `stateActionKernel` equals `Kernel.ofPMF (stateActionStep mdp π)`. -/
theorem stateActionKernel_eq [Fintype S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    [∀ i, Fintype (Act i)] [∀ i, MeasurableSpace (Act i)] [∀ i, DiscreteMeasurableSpace (Act i)]
    (mdp : NetworkedMultiAgentMDP N S Act) (π : LocalPolicy N S Act) :
    stateActionKernel mdp π = Kernel.ofPMF (stateActionStep mdp π) := by
  rfl

/-- `stateActionKernel` is a Markov kernel. -/
instance instIsMarkovKernelStateActionKernel [Fintype S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] [∀ i, Fintype (Act i)] [∀ i, MeasurableSpace (Act i)]
    [∀ i, DiscreteMeasurableSpace (Act i)] (mdp : NetworkedMultiAgentMDP N S Act)
    (π : LocalPolicy N S Act) : IsMarkovKernel (stateActionKernel mdp π) := by
  unfold stateActionKernel
  infer_instance

/-- Time-homogeneous history-indexed transition kernel on `S × JointAct Act`, lifting
`stateActionKernel` to finite prefixes `Iic n → S × JointAct Act` via the last coordinate. -/
def stateActionPrefixKernel [Fintype S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    [∀ i, Fintype (Act i)] [∀ i, MeasurableSpace (Act i)] [∀ i, DiscreteMeasurableSpace (Act i)]
    (mdp : NetworkedMultiAgentMDP N S Act) (π : LocalPolicy N S Act) (n : ℕ) :
    Kernel (∀ _ : Finset.Iic n, S × JointAct Act) (S × JointAct Act) :=
  (stateActionKernel mdp π).comap (fun w ↦ w ⟨n, Finset.mem_Iic.mpr le_rfl⟩)
    (measurable_pi_apply _)

/-- `stateActionPrefixKernel` is a Markov kernel. -/
instance instIsMarkovKernelStateActionPrefixKernel [Fintype S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] [∀ i, Fintype (Act i)] [∀ i, MeasurableSpace (Act i)]
    [∀ i, DiscreteMeasurableSpace (Act i)] (mdp : NetworkedMultiAgentMDP N S Act)
    (π : LocalPolicy N S Act) (n : ℕ) :
    IsMarkovKernel (stateActionPrefixKernel mdp π n) := by
  unfold stateActionPrefixKernel
  infer_instance

/-- Evaluation of `stateActionPrefixKernel`. -/
theorem stateActionPrefixKernel_eq [Fintype S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    [∀ i, Fintype (Act i)] [∀ i, MeasurableSpace (Act i)] [∀ i, DiscreteMeasurableSpace (Act i)]
    (mdp : NetworkedMultiAgentMDP N S Act) (π : LocalPolicy N S Act) (n : ℕ) :
    stateActionPrefixKernel mdp π n =
      (stateActionKernel mdp π).comap (fun w ↦ w ⟨n, Finset.mem_Iic.mpr le_rfl⟩)
        (measurable_pi_apply _) := by
  rfl

/-- The probability law on infinite trajectories
`\omega : \mathbb{N} \to \mathcal{S} \times \mathcal{A}` generated by policy `\pi` starting from
state `s₀`, built via Mathlib's Ionescu–Tulcea trajectory measure
`ProbabilityTheory.Kernel.trajMeasure`. -/
def trajectoryLaw [Fintype S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    [∀ i, Fintype (Act i)] [∀ i, MeasurableSpace (Act i)] [∀ i, DiscreteMeasurableSpace (Act i)]
    (mdp : NetworkedMultiAgentMDP N S Act) (π : LocalPolicy N S Act) (s₀ : S) :
    Measure (ℕ → S × JointAct Act) :=
  Kernel.trajMeasure (X := fun _ : ℕ ↦ S × JointAct Act)
    (initStateActionPMF π s₀).toMeasure (stateActionPrefixKernel mdp π)

/-- `trajectoryLaw` equals the Ionescu–Tulcea `trajMeasure`. -/
theorem trajectoryLaw_eq [Fintype S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    [∀ i, Fintype (Act i)] [∀ i, MeasurableSpace (Act i)] [∀ i, DiscreteMeasurableSpace (Act i)]
    (mdp : NetworkedMultiAgentMDP N S Act) (π : LocalPolicy N S Act) (s₀ : S) :
    trajectoryLaw mdp π s₀ =
      Kernel.trajMeasure (X := fun _ : ℕ ↦ S × JointAct Act)
        (initStateActionPMF π s₀).toMeasure (stateActionPrefixKernel mdp π) := by
  rfl

/-- `trajectoryLaw` is a probability measure. -/
instance instIsProbabilityMeasureTrajectoryLaw [Fintype S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] [∀ i, Fintype (Act i)] [∀ i, MeasurableSpace (Act i)]
    [∀ i, DiscreteMeasurableSpace (Act i)] (mdp : NetworkedMultiAgentMDP N S Act)
    (π : LocalPolicy N S Act) (s₀ : S) :
    IsProbabilityMeasure (trajectoryLaw mdp π s₀) := by
  unfold trajectoryLaw
  infer_instance

end InducedMarkovChain

/-! ### Technical Assumptions (Section 3.2, Assumptions 1–4) -/

section Assumptions

variable {N n : ℕ} {S : Type*} {Act : Fin N → Type*}

/-- **Assumption 1 (`ass: dis`)**: The induced state Markov chain `\{s_t\}_{t \ge 0}` is
irreducible and aperiodic, formalized using `ProbabilityTheory.Kernel.IsIrreducible` and
`ProbabilityTheory.Kernel.IsAperiodic`. -/
def IsIrreducibleAperiodic [Fintype S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    [∀ i, Fintype (Act i)] (mdp : NetworkedMultiAgentMDP N S Act)
    (π : LocalPolicy N S Act) : Prop :=
  Kernel.IsIrreducible Measure.count (stateKernel mdp π) ∧ (stateKernel mdp π).IsAperiodic

/-- Characterization of `IsIrreducibleAperiodic`. -/
theorem isIrreducibleAperiodic_iff [Fintype S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    [∀ i, Fintype (Act i)] (mdp : NetworkedMultiAgentMDP N S Act) (π : LocalPolicy N S Act) :
    IsIrreducibleAperiodic mdp π ↔
      Kernel.IsIrreducible Measure.count (stateKernel mdp π) ∧
        (stateKernel mdp π).IsAperiodic := by
  rfl

/-- **Assumption 2 (`ass: r_bou`)**: Local rewards `r^i(s, a)` are uniformly bounded by
`r_{\max} > 0`. -/
def HasBoundedRewards (mdp : NetworkedMultiAgentMDP N S Act) (rMax : ℝ) : Prop :=
  0 < rMax ∧ ∀ (i : Fin N) (s : S) (a : JointAct Act), |mdp.reward i s a| ≤ rMax

/-- Characterization of `HasBoundedRewards`. -/
theorem hasBoundedRewards_iff (mdp : NetworkedMultiAgentMDP N S Act) (rMax : ℝ) :
    HasBoundedRewards mdp rMax ↔
      0 < rMax ∧ ∀ (i : Fin N) (s : S) (a : JointAct Act), |mdp.reward i s a| ≤ rMax := by
  rfl

/-- **Assumption 3 (`ass: gra`)**: `A \in \mathbb{R}^{N \times N}` is a doubly stochastic
consensus weight matrix for the connected communication network `\mathcal{G}` with positive
threshold `\eta > 0` on self-loops and edges, and zero on non-edges. -/
def IsConsensusWeightMatrix (mdp : NetworkedMultiAgentMDP N S Act)
    (A : Matrix (Fin N) (Fin N) ℝ) (η : ℝ) : Prop :=
  0 < η ∧ mdp.network.Connected ∧ A ∈ doublyStochastic ℝ (Fin N) ∧
    (∀ i : Fin N, η ≤ A i i) ∧
    ∀ i j : Fin N, i ≠ j →
      (mdp.network.Adj i j → η ≤ A i j) ∧ (¬ mdp.network.Adj i j → A i j = 0)

/-- Characterization of `IsConsensusWeightMatrix`. -/
theorem isConsensusWeightMatrix_iff (mdp : NetworkedMultiAgentMDP N S Act)
    (A : Matrix (Fin N) (Fin N) ℝ) (η : ℝ) :
    IsConsensusWeightMatrix mdp A η ↔
      0 < η ∧ mdp.network.Connected ∧ A ∈ doublyStochastic ℝ (Fin N) ∧
        (∀ i : Fin N, η ≤ A i i) ∧
        ∀ i j : Fin N, i ≠ j →
          (mdp.network.Adj i j → η ≤ A i j) ∧ (¬ mdp.network.Adj i j → A i j = 0) := by
  rfl

/-- The feature matrix `\Phi \in \mathbb{R}^{|\mathcal{S}| \times n}` whose `s`-th row is
`\phi(s)^\top`. -/
def featureMatrix (φ : S → EuclideanSpace ℝ (Fin n)) : Matrix S (Fin n) ℝ :=
  Matrix.of fun s j ↦ φ s j

/-- Entry evaluation of `featureMatrix`. -/
theorem featureMatrix_apply (φ : S → EuclideanSpace ℝ (Fin n)) (s : S) (j : Fin n) :
    featureMatrix φ s j = φ s j := by
  rfl

/-- **Assumption 4 (`ass: fea`)**: Feature vectors satisfy `\|\phi(s)\|_2 \le 1` for all `s`,
`\Phi` has full column rank, and `\Phi u \neq \mathbf{1}` for all `u \in \mathbb{R}^n`. -/
def IsValidFeatureMap (φ : S → EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ s : S, ‖φ s‖ ≤ 1) ∧ Function.Injective (featureMatrix φ).mulVec ∧
    ∀ u : Fin n → ℝ, featureMatrix φ *ᵥ u ≠ fun _ ↦ (1 : ℝ)

/-- Characterization of `IsValidFeatureMap`. -/
theorem isValidFeatureMap_iff (φ : S → EuclideanSpace ℝ (Fin n)) :
    IsValidFeatureMap φ ↔
      (∀ s : S, ‖φ s‖ ≤ 1) ∧ Function.Injective (featureMatrix φ).mulVec ∧
        ∀ u : Fin n → ℝ, featureMatrix φ *ᵥ u ≠ fun _ ↦ (1 : ℝ) := by
  rfl

end Assumptions

/-! ### Induced `\ell_2` Matrix Operator Norm -/

section MatrixNorm

variable {m k l : Type*} [Fintype m] [Fintype k] [Fintype l]

/-- The induced `\ell_2` operator norm `\|M\|_2` of a real matrix `M \in \mathbb{R}^{m \times k}`,
defined via `Matrix.toEuclideanLin` as a continuous linear map between Euclidean spaces (coinciding
with `Matrix.instL2OpNormedAddCommGroup` by `Matrix.l2_opNorm_def`). -/
def matL2Norm [DecidableEq k] (M : Matrix m k ℝ) : ℝ :=
  ‖(Matrix.toEuclideanLin (𝕜 := ℝ) (m := m) (n := k)).trans
    LinearMap.toContinuousLinearMap M‖

/-- `matL2Norm` coincides with `‖M‖` under `Matrix.instL2OpNormedAddCommGroup`. -/
theorem matL2Norm_eq_l2OpNorm [DecidableEq k] (M : Matrix m k ℝ) :
    let _ := Matrix.instL2OpNormedAddCommGroup (m := m) (n := k) (𝕜 := ℝ)
    matL2Norm M = ‖M‖ := by
  dsimp only
  rw [matL2Norm, Matrix.l2_opNorm_def]

/-- `matL2Norm` is nonnegative. -/
theorem matL2Norm_nonneg [DecidableEq k] (M : Matrix m k ℝ) : 0 ≤ matL2Norm M := by
  rw [matL2Norm]
  exact norm_nonneg _

/-- `matL2Norm` of the zero matrix is `0`. -/
@[simp]
theorem matL2Norm_zero [DecidableEq k] : matL2Norm (0 : Matrix m k ℝ) = 0 := by
  rw [matL2Norm, map_zero, norm_zero]

/-- `matL2Norm` of the identity matrix is at most `1`. -/
theorem matL2Norm_one_le [DecidableEq m] : matL2Norm (1 : Matrix m m ℝ) ≤ 1 := by
  rw [matL2Norm]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  have h1 : (Matrix.toEuclideanLin (𝕜 := ℝ) (1 : Matrix m m ℝ)) x = x := by
    simp [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  change ‖(Matrix.toEuclideanLin (𝕜 := ℝ) (1 : Matrix m m ℝ)) x‖ ≤ ‖x‖
  rw [h1]

/-- Triangle inequality for `matL2Norm`. -/
theorem matL2Norm_add_le [DecidableEq k] (A B : Matrix m k ℝ) :
    matL2Norm (A + B) ≤ matL2Norm A + matL2Norm B := by
  rw [matL2Norm, matL2Norm, matL2Norm, map_add]
  exact norm_add_le _ _

/-- Scalar homogeneity of `matL2Norm`. -/
theorem matL2Norm_smul [DecidableEq k] (c : ℝ) (A : Matrix m k ℝ) :
    matL2Norm (c • A) = |c| * matL2Norm A := by
  rw [matL2Norm, matL2Norm, map_smul, norm_smul, Real.norm_eq_abs]

/-- Submultiplicativity of `matL2Norm`. -/
theorem matL2Norm_mul_le [DecidableEq k] [DecidableEq l] (A : Matrix m k ℝ) (B : Matrix k l ℝ) :
    matL2Norm (A * B) ≤ matL2Norm A * matL2Norm B := by
  let _ := Matrix.instL2OpNormedAddCommGroup (m := m) (n := l) (𝕜 := ℝ)
  let _ := Matrix.instL2OpNormedAddCommGroup (m := m) (n := k) (𝕜 := ℝ)
  let _ := Matrix.instL2OpNormedAddCommGroup (m := k) (n := l) (𝕜 := ℝ)
  simpa only [matL2Norm_eq_l2OpNorm] using Matrix.l2_opNorm_mul A B

/-- Operator-norm vector bound `\|A x\|_2 \le \|A\|_2 \|x\|_2`. -/
theorem norm_toLp_mulVec_le_matL2Norm [DecidableEq k] (A : Matrix m k ℝ)
    (x : EuclideanSpace ℝ k) :
    ‖WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ≤ matL2Norm A * ‖x‖ := by
  let _ := Matrix.instL2OpNormedAddCommGroup (m := m) (n := k) (𝕜 := ℝ)
  rw [matL2Norm_eq_l2OpNorm]
  simpa using Matrix.l2_opNorm_mulVec A x

/-- Upper bound for `matL2Norm` from a uniform Euclidean vector bound. -/
theorem matL2Norm_le_of_mulVec [DecidableEq k] (A : Matrix m k ℝ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x : EuclideanSpace ℝ k, ‖WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ≤ C * ‖x‖) :
    matL2Norm A ≤ C := by
  rw [matL2Norm]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x ↦ ?_
  have heq : (Matrix.toEuclideanLin (𝕜 := ℝ) A) x = WithLp.toLp 2 (A *ᵥ x.ofLp) := by
    rfl
  change ‖(Matrix.toEuclideanLin (𝕜 := ℝ) A) x‖ ≤ C * ‖x‖
  rw [heq]
  exact h x

/-- Frobenius-to-operator bound `\|A\|_2 \le \sqrt{\sum_{i,j} A_{ij}^2}`. -/
theorem matL2Norm_le_sqrt_sum_sq [DecidableEq k] (A : Matrix m k ℝ) :
    matL2Norm A ≤ Real.sqrt (∑ i : m, ∑ j : k, A i j ^ 2) := by
  refine matL2Norm_le_of_mulVec A (Real.sqrt_nonneg _) fun x ↦ ?_
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  have hnn : 0 ≤ ∑ i : m, ∑ j : k, A i j ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg (A i j)
  rw [← Real.sqrt_mul hnn (∑ j : k, ‖x.ofLp j‖ ^ 2)]
  refine Real.sqrt_le_sqrt ?_
  simp only [Real.norm_eq_abs, sq_abs, Matrix.mulVec, dotProduct]
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ A i j) (fun j ↦ x.ofLp j)

/-- Squared Frobenius norm is bounded by `|m| \|A\|_2^2` (used in Theorem 1, Eq. 2052). -/
theorem sum_sum_sq_le_card_mul_matL2Norm_sq [DecidableEq k] (A : Matrix m k ℝ) :
    ∑ i : m, ∑ j : k, A i j ^ 2 ≤ (Fintype.card m : ℝ) * matL2Norm A ^ 2 := by
  classical
  have hrow : ∀ i : m, ∑ j : k, A i j ^ 2 ≤ matL2Norm A ^ 2 := fun i ↦ by
    let e : EuclideanSpace ℝ m := EuclideanSpace.single i (1 : ℝ)
    have he : ‖e‖ = 1 := by simp [e]
    let _ := Matrix.instL2OpNormedAddCommGroup (m := m) (n := k) (𝕜 := ℝ)
    let _ := Matrix.instL2OpNormedAddCommGroup (m := k) (n := m) (𝕜 := ℝ)
    have hT : matL2Norm Aᵀ = matL2Norm A := by
      rw [matL2Norm_eq_l2OpNorm, matL2Norm_eq_l2OpNorm]
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose A
    have hmul := norm_toLp_mulVec_le_matL2Norm Aᵀ e
    rw [hT, he, mul_one] at hmul
    have hvec : ‖WithLp.toLp 2 (Aᵀ *ᵥ e.ofLp)‖ ^ 2 = ∑ j : k, A i j ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hcoord : (Aᵀ *ᵥ e.ofLp) j = A i j := by
        simp [Matrix.mulVec, dotProduct, e, PiLp.single_apply]
      change ‖(Aᵀ *ᵥ e.ofLp) j‖ ^ 2 = A i j ^ 2
      rw [hcoord, Real.norm_eq_abs, sq_abs]
    rw [← hvec]
    exact pow_le_pow_left₀ (norm_nonneg _) hmul 2
  calc ∑ i : m, ∑ j : k, A i j ^ 2
      ≤ ∑ _i : m, matL2Norm A ^ 2 := Finset.sum_le_sum fun i _ ↦ hrow i
    _ = (Fintype.card m : ℝ) * matL2Norm A ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Entrywise bound `|A_{ij}| \le \|A\|_2`. -/
theorem abs_apply_le_matL2Norm [DecidableEq k] (A : Matrix m k ℝ) (i : m) (j : k) :
    |A i j| ≤ matL2Norm A := by
  let e : EuclideanSpace ℝ k := EuclideanSpace.single j (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  have h1 : |A i j| = ‖(WithLp.toLp 2 (A *ᵥ e.ofLp)) i‖ := by
    have hcoord : (A *ᵥ e.ofLp) i = A i j := by
      simp [Matrix.mulVec, dotProduct, e, PiLp.single_apply]
    change |A i j| = ‖(A *ᵥ e.ofLp) i‖
    rw [hcoord, Real.norm_eq_abs]
  calc |A i j| = ‖(WithLp.toLp 2 (A *ᵥ e.ofLp)) i‖ := h1
    _ ≤ ‖WithLp.toLp 2 (A *ᵥ e.ofLp)‖ := PiLp.norm_apply_le _ i
    _ ≤ matL2Norm A * ‖e‖ := norm_toLp_mulVec_le_matL2Norm A e
    _ = matL2Norm A := by rw [he, mul_one]

/-- Finite-sum triangle inequality for `matL2Norm`. -/
theorem matL2Norm_sum_le {ι : Type*} [DecidableEq k] (s : Finset ι) (f : ι → Matrix m k ℝ) :
    matL2Norm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, matL2Norm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (matL2Norm_add_le _ _).trans (by gcongr)

end MatrixNorm

/-! ### Steady-State Quantities (Sections 3.1 & 5) -/

section SteadyState

variable {N n : ℕ} {S : Type*} {Act : Fin N → Type*}

/-- Stationary average reward objective (Eq. 1, `eq: steady_obj`):
`J_\pi = \sum_{s \in \mathcal{S}} d(s) \sum_{a \in \mathcal{A}} \pi(a \mid s) \bar{r}(s, a)`. -/
def steadyStateObj [Fintype S] [∀ i, Fintype (Act i)] (mdp : NetworkedMultiAgentMDP N S Act)
    (π : LocalPolicy N S Act) (d : S → ℝ) : ℝ :=
  ∑ s : S, d s * expectedAvgReward mdp π s

/-- Evaluation of `steadyStateObj`. -/
theorem steadyStateObj_eq [Fintype S] [∀ i, Fintype (Act i)]
    (mdp : NetworkedMultiAgentMDP N S Act) (π : LocalPolicy N S Act) (d : S → ℝ) :
    steadyStateObj mdp π d = ∑ s : S, d s * expectedAvgReward mdp π s := by
  rfl

/-- The average-reward TD(0) drift matrix `\Psi = \Phi^\top D^s (P^\pi - I) \Phi =
\mathbb{E}_d[\phi(s)(\phi(s') - \phi(s))^\top]` appearing in the TD(0) updates, ODE (Eq. 10),
and Lyapunov analysis (Appendix A). -/
def tdMatrix [Fintype S] [∀ i, Fintype (Act i)] (mdp : NetworkedMultiAgentMDP N S Act)
    (π : LocalPolicy N S Act) (φ : S → EuclideanSpace ℝ (Fin n)) (d : S → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j k ↦
    ∑ s : S, ∑ s' : S,
      d s * stateTransitionMatrix mdp π s s' * (φ s j * (φ s' k - φ s k))

/-- Literal transposed expression from Eq. (5) (`eq: Psi_def`),
`\mathbb{E}_d[(\phi(s') - \phi(s))\phi(s)^\top]`, retained solely to document the transpose
discrepancy on non-reversible Markov chains in `README.md` (`## Formalization Notes`). -/
def tdMatrixEq5 [Fintype S] [∀ i, Fintype (Act i)] (mdp : NetworkedMultiAgentMDP N S Act)
    (π : LocalPolicy N S Act) (φ : S → EuclideanSpace ℝ (Fin n)) (d : S → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (tdMatrix mdp π φ d)ᵀ

/-- `tdMatrixEq5` is the transpose of `tdMatrix`. -/
theorem tdMatrixEq5_eq_transpose [Fintype S] [∀ i, Fintype (Act i)]
    (mdp : NetworkedMultiAgentMDP N S Act) (π : LocalPolicy N S Act)
    (φ : S → EuclideanSpace ℝ (Fin n)) (d : S → ℝ) :
    tdMatrixEq5 mdp π φ d = (tdMatrix mdp π φ d)ᵀ := by
  rfl

/-- Entry evaluation of `tdMatrix`. -/
theorem tdMatrix_apply [Fintype S] [∀ i, Fintype (Act i)] (mdp : NetworkedMultiAgentMDP N S Act)
    (π : LocalPolicy N S Act) (φ : S → EuclideanSpace ℝ (Fin n)) (d : S → ℝ) (j k : Fin n) :
    tdMatrix mdp π φ d j k =
      ∑ s : S, ∑ s' : S,
        d s * stateTransitionMatrix mdp π s s' * (φ s j * (φ s' k - φ s k)) := by
  rfl

/-- `tdMatrix` in matrix-product form `\Phi^\top D^s (P^\pi - I) \Phi`. -/
theorem tdMatrix_eq_mul [Fintype S] [DecidableEq S] [∀ i, Fintype (Act i)]
    (mdp : NetworkedMultiAgentMDP N S Act) (π : LocalPolicy N S Act)
    (φ : S → EuclideanSpace ℝ (Fin n)) (d : S → ℝ) :
    tdMatrix mdp π φ d =
      (featureMatrix φ)ᵀ * diagonal d * (stateTransitionMatrix mdp π - 1) * featureMatrix φ := by
  ext j k
  simp only [tdMatrix_apply, Matrix.mul_apply, Matrix.transpose_apply, featureMatrix_apply,
    Matrix.diagonal_apply, Matrix.sub_apply, Matrix.one_apply]
  have hrow : ∀ s : S, ∑ s' : S, stateTransitionMatrix mdp π s s' = 1 := fun s ↦ by
    have h := (mem_rowStochastic.mp (stateTransitionMatrix_mem_rowStochastic mdp π)).2
    have hs := congrFun h s
    simpa [mulVec, dotProduct] using hs
  have h1 : ∀ s : S,
      ∑ s' : S, d s * stateTransitionMatrix mdp π s s' * (φ s j * (φ s' k - φ s k)) =
        ∑ s' : S, d s * φ s j *
          (stateTransitionMatrix mdp π s s' - if s = s' then 1 else 0) * φ s' k := fun s ↦ by
    have hlhs :
        ∑ s' : S, d s * stateTransitionMatrix mdp π s s' * (φ s j * (φ s' k - φ s k)) =
          d s * φ s j *
            ((∑ s' : S, stateTransitionMatrix mdp π s s' * φ s' k) -
              (∑ s' : S, stateTransitionMatrix mdp π s s') * φ s k) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s' _ ↦ ?_
      ring
    have hrhs :
        ∑ s' : S, d s * φ s j *
            (stateTransitionMatrix mdp π s s' - if s = s' then 1 else 0) * φ s' k =
          d s * φ s j *
            ((∑ s' : S, stateTransitionMatrix mdp π s s' * φ s' k) - φ s k) := by
      have hsplit :
          ∑ s' : S, d s * φ s j *
              (stateTransitionMatrix mdp π s s' - if s = s' then 1 else 0) * φ s' k =
            (∑ s' : S, d s * φ s j * (stateTransitionMatrix mdp π s s' * φ s' k)) -
              ∑ s' : S, d s * φ s j * ((if s = s' then 1 else 0) * φ s' k) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun s' _ ↦ ?_
        ring
      rw [hsplit, ← Finset.mul_sum, ← Finset.mul_sum]
      have hdelta : ∑ s' : S, (if s = s' then (1 : ℝ) else 0) * φ s' k = φ s k := by
        rw [Finset.sum_eq_single s]
        · simp
        · intro s' _ hs'
          simp [hs'.symm]
        · intro hm
          exact absurd (Finset.mem_univ s) hm
      rw [hdelta, mul_sub]
    rw [hlhs, hrow s, one_mul, hrhs]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hdiag : ∑ x : S, φ x j * (if x = s then d x else 0) = φ s j * d s := by
    rw [Finset.sum_eq_single s]
    · simp
    · intro x _ hx
      simp [hx]
    · intro hm
      exact absurd (Finset.mem_univ s) hm
  rw [hdiag]
  ring

/-- The stationary drift vector (Eq. 5, `eq: Psi_def`):
`b = \frac{1}{N} \mathbb{E}_d[\phi(s)(\sum_i r^i(s,a) - J_\pi)]`. -/
def tdVector [Fintype S] [∀ i, Fintype (Act i)] (mdp : NetworkedMultiAgentMDP N S Act)
    (π : LocalPolicy N S Act) (φ : S → EuclideanSpace ℝ (Fin n)) (d : S → ℝ) : Fin n → ℝ :=
  fun j ↦ ∑ s : S, d s * (expectedAvgReward mdp π s - steadyStateObj mdp π d) * φ s j

/-- Coordinate evaluation of `tdVector`. -/
theorem tdVector_apply [Fintype S] [∀ i, Fintype (Act i)] (mdp : NetworkedMultiAgentMDP N S Act)
    (π : LocalPolicy N S Act) (φ : S → EuclideanSpace ℝ (Fin n)) (d : S → ℝ) (j : Fin n) :
    tdVector mdp π φ d j =
      ∑ s : S, d s * (expectedAvgReward mdp π s - steadyStateObj mdp π d) * φ s j := by
  rfl

/-- The ODE fixed point `w^* = -\Psi^{-1} b` (Eq. 6 / `eq: ode`). -/
def tdFixedPoint [Fintype S] [∀ i, Fintype (Act i)] (mdp : NetworkedMultiAgentMDP N S Act)
    (π : LocalPolicy N S Act) (φ : S → EuclideanSpace ℝ (Fin n)) (d : S → ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (-((tdMatrix mdp π φ d)⁻¹ *ᵥ tdVector mdp π φ d))

/-- Underlying coordinate vector of `tdFixedPoint`. -/
theorem tdFixedPoint_ofLp [Fintype S] [∀ i, Fintype (Act i)]
    (mdp : NetworkedMultiAgentMDP N S Act) (π : LocalPolicy N S Act)
    (φ : S → EuclideanSpace ℝ (Fin n)) (d : S → ℝ) :
    (tdFixedPoint mdp π φ d).ofLp = -((tdMatrix mdp π φ d)⁻¹ *ᵥ tdVector mdp π φ d) := by
  rfl

/-- The augmented `(n+1) \times (n+1)` ODE matrix `\tilde{\Psi} = \bar{A}` of Eq. (10) and
Appendix A.2, with index `0` representing `\mu` and indices `j.succ` representing `w_j`. -/
def augmentedMatrix [Fintype S] [∀ i, Fintype (Act i)] (mdp : NetworkedMultiAgentMDP N S Act)
    (π : LocalPolicy N S Act) (φ : S → EuclideanSpace ℝ (Fin n)) (d : S → ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦
    Fin.cases
      (Fin.cases (-1) (fun _ ↦ 0) j)
      (fun i' ↦ Fin.cases (-(∑ s : S, d s * φ s i')) (fun j' ↦ tdMatrix mdp π φ d i' j') j)
      i

/-- `(0, 0)` block entry of `augmentedMatrix`. -/
@[simp]
theorem augmentedMatrix_zero_zero [Fintype S] [∀ i, Fintype (Act i)]
    (mdp : NetworkedMultiAgentMDP N S Act) (π : LocalPolicy N S Act)
    (φ : S → EuclideanSpace ℝ (Fin n)) (d : S → ℝ) :
    augmentedMatrix mdp π φ d 0 0 = -1 := by
  rfl

/-- `(0, j.succ)` block entry of `augmentedMatrix`. -/
@[simp]
theorem augmentedMatrix_zero_succ [Fintype S] [∀ i, Fintype (Act i)]
    (mdp : NetworkedMultiAgentMDP N S Act) (π : LocalPolicy N S Act)
    (φ : S → EuclideanSpace ℝ (Fin n)) (d : S → ℝ) (j : Fin n) :
    augmentedMatrix mdp π φ d 0 j.succ = 0 := by
  rfl

/-- `(i.succ, 0)` block entry of `augmentedMatrix`. -/
@[simp]
theorem augmentedMatrix_succ_zero [Fintype S] [∀ i, Fintype (Act i)]
    (mdp : NetworkedMultiAgentMDP N S Act) (π : LocalPolicy N S Act)
    (φ : S → EuclideanSpace ℝ (Fin n)) (d : S → ℝ) (i : Fin n) :
    augmentedMatrix mdp π φ d i.succ 0 = -(∑ s : S, d s * φ s i) := by
  rfl

/-- `(i.succ, j.succ)` block entry of `augmentedMatrix`. -/
@[simp]
theorem augmentedMatrix_succ_succ [Fintype S] [∀ i, Fintype (Act i)]
    (mdp : NetworkedMultiAgentMDP N S Act) (π : LocalPolicy N S Act)
    (φ : S → EuclideanSpace ℝ (Fin n)) (d : S → ℝ) (i j : Fin n) :
    augmentedMatrix mdp π φ d i.succ j.succ = tdMatrix mdp π φ d i j := by
  rfl

/-- `k`-step conditional expected TD matrix starting from state `s`,
`\mathbb{E}[\phi(s_k)(\phi(s_{k+1}) - \phi(s_k))^\top \mid s_0 = s]`. -/
def stepTDMatrix [Fintype S] [DecidableEq S] [∀ i, Fintype (Act i)]
    (mdp : NetworkedMultiAgentMDP N S Act) (π : LocalPolicy N S Act)
    (φ : S → EuclideanSpace ℝ (Fin n)) (s : S) (k : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j j' ↦
    ∑ u : S, ∑ v : S,
      (stateTransitionMatrix mdp π ^ k) s u * stateTransitionMatrix mdp π u v *
        (φ u j * (φ v j' - φ u j'))

/-- Entry evaluation of `stepTDMatrix`. -/
theorem stepTDMatrix_apply [Fintype S] [DecidableEq S] [∀ i, Fintype (Act i)]
    (mdp : NetworkedMultiAgentMDP N S Act) (π : LocalPolicy N S Act)
    (φ : S → EuclideanSpace ℝ (Fin n)) (s : S) (k : ℕ) (j j' : Fin n) :
    stepTDMatrix mdp π φ s k j j' =
      ∑ u : S, ∑ v : S,
        (stateTransitionMatrix mdp π ^ k) s u * stateTransitionMatrix mdp π u v *
          (φ u j * (φ v j' - φ u j')) := by
  rfl

/-- Mixing-time condition (Eq. 6, `eq: mixing time`): for all `s \in \mathcal{S}` and `k \ge \tau`,
`\|\Psi - \mathbb{E}[\phi(s_k)(\phi(s_{k+1}) - \phi(s_k))^\top \mid s_0 = s]\|_2 \le \beta`. -/
def SatisfiesMixingTime [Fintype S] [DecidableEq S] [∀ i, Fintype (Act i)]
    (mdp : NetworkedMultiAgentMDP N S Act) (π : LocalPolicy N S Act)
    (φ : S → EuclideanSpace ℝ (Fin n)) (d : S → ℝ) (β : ℝ) (τ : ℕ) : Prop :=
  ∀ (s : S) (k : ℕ), τ ≤ k →
    matL2Norm (tdMatrix mdp π φ d - stepTDMatrix mdp π φ s k) ≤ β

/-- Characterization of `SatisfiesMixingTime`. -/
theorem satisfiesMixingTime_iff [Fintype S] [DecidableEq S] [∀ i, Fintype (Act i)]
    (mdp : NetworkedMultiAgentMDP N S Act) (π : LocalPolicy N S Act)
    (φ : S → EuclideanSpace ℝ (Fin n)) (d : S → ℝ) (β : ℝ) (τ : ℕ) :
    SatisfiesMixingTime mdp π φ d β τ ↔
      ∀ (s : S) (k : ℕ), τ ≤ k →
        matL2Norm (tdMatrix mdp π φ d - stepTDMatrix mdp π φ s k) ≤ β := by
  rfl

end SteadyState

/-! ### Algorithm 1 (Local TD Update) and Algorithm 2 (Single-Agent TD) -/

section Algorithms

variable {N n : ℕ} {S : Type*} {Act : Fin N → Type*}

/-- One TD(0) update step on `(w, \mu)` given feature map `\phi`, step size `\beta`,
reward `r`, current state `s`, and next state `s'`:
`\delta = r - \mu + \langle \phi(s'), w \rangle - \langle \phi(s), w \rangle`,
`\mu' = (1 - \beta)\mu + \beta r`, `w' = w + \beta \delta \phi(s)`. -/
def tdUpdateStep (φ : S → EuclideanSpace ℝ (Fin n)) (β r : ℝ) (s s' : S)
    (w : EuclideanSpace ℝ (Fin n)) (μ : ℝ) : EuclideanSpace ℝ (Fin n) × ℝ :=
  let δ := r - μ + ⟪φ s', w⟫ - ⟪φ s, w⟫
  (w + (β * δ) • φ s, (1 - β) * μ + β * r)

/-- First component (`w`) of `tdUpdateStep`. -/
theorem tdUpdateStep_fst (φ : S → EuclideanSpace ℝ (Fin n)) (β r : ℝ) (s s' : S)
    (w : EuclideanSpace ℝ (Fin n)) (μ : ℝ) :
    (tdUpdateStep φ β r s s' w μ).1 =
      w + (β * (r - μ + ⟪φ s', w⟫ - ⟪φ s, w⟫)) • φ s := by
  rfl

/-- Second component (`\mu`) of `tdUpdateStep`. -/
theorem tdUpdateStep_snd (φ : S → EuclideanSpace ℝ (Fin n)) (β r : ℝ) (s s' : S)
    (w : EuclideanSpace ℝ (Fin n)) (μ : ℝ) :
    (tdUpdateStep φ β r s s' w μ).2 = (1 - β) * μ + β * r := by
  rfl

/-- Inner loop of Algorithm 1 (`alg: local_average`): starting from agent parameters `(w, \mu)`
at the beginning of communication round `l`, perform `k` parallel local TD(0) steps along the
trajectory `\omega` (consuming transitions at global times `l K, \dots, l K + k - 1`). -/
def localTDInner (mdp : NetworkedMultiAgentMDP N S Act) (φ : S → EuclideanSpace ℝ (Fin n))
    (β : ℝ) (K : ℕ) (ω : ℕ → S × JointAct Act) (l : ℕ)
    (wInit : Fin N → EuclideanSpace ℝ (Fin n)) (μInit : Fin N → ℝ) :
    ℕ → (Fin N → EuclideanSpace ℝ (Fin n)) × (Fin N → ℝ)
  | 0 => (wInit, μInit)
  | k + 1 =>
      let prev := localTDInner mdp φ β K ω l wInit μInit k
      let t := l * K + k
      let s := (ω t).1
      let a := (ω t).2
      let s' := (ω (t + 1)).1
      (fun i ↦ (tdUpdateStep φ β (mdp.reward i s a) s s' (prev.1 i) (prev.2 i)).1,
       fun i ↦ (tdUpdateStep φ β (mdp.reward i s a) s s' (prev.1 i) (prev.2 i)).2)

/-- Outer loop of Algorithm 1 (`alg: local_average`): agent parameters `(w_{l,0}, \mu_{l,0})`
after `l` communication rounds, each consisting of `K` local TD(0) steps followed by consensus
aggregation `w^i_{l+1,0} = \sum_j A_{ij} w^j_{l,K}` (with `\mu^i` not averaged across agents). -/
def localTDRound (mdp : NetworkedMultiAgentMDP N S Act) (φ : S → EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin N) (Fin N) ℝ) (β : ℝ) (K : ℕ) (ω : ℕ → S × JointAct Act)
    (w₀ : Fin N → EuclideanSpace ℝ (Fin n)) (μ₀ : Fin N → ℝ) :
    ℕ → (Fin N → EuclideanSpace ℝ (Fin n)) × (Fin N → ℝ)
  | 0 => (w₀, μ₀)
  | l + 1 =>
      let prev := localTDRound mdp φ A β K ω w₀ μ₀ l
      let post := localTDInner mdp φ β K ω l prev.1 prev.2 K
      (fun i ↦ ∑ j : Fin N, A i j • post.1 j, post.2)

/-- Value-function parameter `w^i_{l, k}` of agent `i` at round `l` and local step `k` in
Algorithm 1 (`alg: local_average`). -/
def localTDW (mdp : NetworkedMultiAgentMDP N S Act) (φ : S → EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin N) (Fin N) ℝ) (β : ℝ) (K : ℕ) (ω : ℕ → S × JointAct Act)
    (w₀ : Fin N → EuclideanSpace ℝ (Fin n)) (μ₀ : Fin N → ℝ) (l k : ℕ) (i : Fin N) :
    EuclideanSpace ℝ (Fin n) :=
  let start := localTDRound mdp φ A β K ω w₀ μ₀ l
  (localTDInner mdp φ β K ω l start.1 start.2 k).1 i

/-- Local average-reward tracker `\mu^i_{l, k}` of agent `i` at round `l` and local step `k`
in Algorithm 1 (`alg: local_average`). -/
def localTDMu (mdp : NetworkedMultiAgentMDP N S Act) (φ : S → EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin N) (Fin N) ℝ) (β : ℝ) (K : ℕ) (ω : ℕ → S × JointAct Act)
    (w₀ : Fin N → EuclideanSpace ℝ (Fin n)) (μ₀ : Fin N → ℝ) (l k : ℕ) (i : Fin N) : ℝ :=
  let start := localTDRound mdp φ A β K ω w₀ μ₀ l
  (localTDInner mdp φ β K ω l start.1 start.2 k).2 i

/-- At `k = 0`, `localTDW` reads the round-start parameter. -/
theorem localTDW_zero_step (mdp : NetworkedMultiAgentMDP N S Act)
    (φ : S → EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin N) (Fin N) ℝ) (β : ℝ) (K : ℕ)
    (ω : ℕ → S × JointAct Act) (w₀ : Fin N → EuclideanSpace ℝ (Fin n)) (μ₀ : Fin N → ℝ)
    (l : ℕ) (i : Fin N) :
    localTDW mdp φ A β K ω w₀ μ₀ l 0 i = (localTDRound mdp φ A β K ω w₀ μ₀ l).1 i := by
  rfl

/-- At `k = 0`, `localTDMu` reads the round-start reward tracker. -/
theorem localTDMu_zero_step (mdp : NetworkedMultiAgentMDP N S Act)
    (φ : S → EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin N) (Fin N) ℝ) (β : ℝ) (K : ℕ)
    (ω : ℕ → S × JointAct Act) (w₀ : Fin N → EuclideanSpace ℝ (Fin n)) (μ₀ : Fin N → ℝ)
    (l : ℕ) (i : Fin N) :
    localTDMu mdp φ A β K ω w₀ μ₀ l 0 i = (localTDRound mdp φ A β K ω w₀ μ₀ l).2 i := by
  rfl

/-- At `l = 0, k = 0`, `localTDW` equals the initial parameter `w₀`. -/
@[simp]
theorem localTDW_zero_zero (mdp : NetworkedMultiAgentMDP N S Act)
    (φ : S → EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin N) (Fin N) ℝ) (β : ℝ) (K : ℕ)
    (ω : ℕ → S × JointAct Act) (w₀ : Fin N → EuclideanSpace ℝ (Fin n)) (μ₀ : Fin N → ℝ)
    (i : Fin N) :
    localTDW mdp φ A β K ω w₀ μ₀ 0 0 i = w₀ i := by
  rfl

/-- At `l = 0, k = 0`, `localTDMu` equals the initial reward tracker `\mu₀`. -/
@[simp]
theorem localTDMu_zero_zero (mdp : NetworkedMultiAgentMDP N S Act)
    (φ : S → EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin N) (Fin N) ℝ) (β : ℝ) (K : ℕ)
    (ω : ℕ → S × JointAct Act) (w₀ : Fin N → EuclideanSpace ℝ (Fin n)) (μ₀ : Fin N → ℝ)
    (i : Fin N) :
    localTDMu mdp φ A β K ω w₀ μ₀ 0 0 i = μ₀ i := by
  rfl

/-- One local TD update step for `localTDW`. -/
theorem localTDW_step_succ (mdp : NetworkedMultiAgentMDP N S Act)
    (φ : S → EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin N) (Fin N) ℝ) (β : ℝ) (K : ℕ)
    (ω : ℕ → S × JointAct Act) (w₀ : Fin N → EuclideanSpace ℝ (Fin n)) (μ₀ : Fin N → ℝ)
    (l k : ℕ) (i : Fin N) :
    localTDW mdp φ A β K ω w₀ μ₀ l (k + 1) i =
      (tdUpdateStep φ β (mdp.reward i (ω (l * K + k)).1 (ω (l * K + k)).2)
        (ω (l * K + k)).1 (ω (l * K + k + 1)).1
        (localTDW mdp φ A β K ω w₀ μ₀ l k i)
        (localTDMu mdp φ A β K ω w₀ μ₀ l k i)).1 := by
  rfl

/-- One local TD update step for `localTDMu`. -/
theorem localTDMu_step_succ (mdp : NetworkedMultiAgentMDP N S Act)
    (φ : S → EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin N) (Fin N) ℝ) (β : ℝ) (K : ℕ)
    (ω : ℕ → S × JointAct Act) (w₀ : Fin N → EuclideanSpace ℝ (Fin n)) (μ₀ : Fin N → ℝ)
    (l k : ℕ) (i : Fin N) :
    localTDMu mdp φ A β K ω w₀ μ₀ l (k + 1) i =
      (1 - β) * localTDMu mdp φ A β K ω w₀ μ₀ l k i +
        β * mdp.reward i (ω (l * K + k)).1 (ω (l * K + k)).2 := by
  rfl

/-- Consensus step relation `w^i_{l+1, 0} = \sum_j A_{ij} w^j_{l, K}`. -/
theorem localTDW_succ_zero (mdp : NetworkedMultiAgentMDP N S Act)
    (φ : S → EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin N) (Fin N) ℝ) (β : ℝ) (K : ℕ)
    (ω : ℕ → S × JointAct Act) (w₀ : Fin N → EuclideanSpace ℝ (Fin n)) (μ₀ : Fin N → ℝ)
    (l : ℕ) (i : Fin N) :
    localTDW mdp φ A β K ω w₀ μ₀ (l + 1) 0 i =
      ∑ j : Fin N, A i j • localTDW mdp φ A β K ω w₀ μ₀ l K j := by
  rfl

/-- Continuity of `\mu^i` across consensus rounds: `\mu^i_{l+1, 0} = \mu^i_{l, K}`. -/
theorem localTDMu_succ_zero (mdp : NetworkedMultiAgentMDP N S Act)
    (φ : S → EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin N) (Fin N) ℝ) (β : ℝ) (K : ℕ)
    (ω : ℕ → S × JointAct Act) (w₀ : Fin N → EuclideanSpace ℝ (Fin n)) (μ₀ : Fin N → ℝ)
    (l : ℕ) (i : Fin N) :
    localTDMu mdp φ A β K ω w₀ μ₀ (l + 1) 0 i =
      localTDMu mdp φ A β K ω w₀ μ₀ l K i := by
  rfl

/-- Average parameter across agents `\bar{w}_{l,k} = \frac{1}{N} \sum_{i=1}^N w^i_{l,k}`. -/
def localTDAvgW (mdp : NetworkedMultiAgentMDP N S Act) (φ : S → EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin N) (Fin N) ℝ) (β : ℝ) (K : ℕ) (ω : ℕ → S × JointAct Act)
    (w₀ : Fin N → EuclideanSpace ℝ (Fin n)) (μ₀ : Fin N → ℝ) (l k : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  (N : ℝ)⁻¹ • ∑ i : Fin N, localTDW mdp φ A β K ω w₀ μ₀ l k i

/-- Evaluation of `localTDAvgW`. -/
theorem localTDAvgW_eq (mdp : NetworkedMultiAgentMDP N S Act)
    (φ : S → EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin N) (Fin N) ℝ) (β : ℝ) (K : ℕ)
    (ω : ℕ → S × JointAct Act) (w₀ : Fin N → EuclideanSpace ℝ (Fin n)) (μ₀ : Fin N → ℝ)
    (l k : ℕ) :
    localTDAvgW mdp φ A β K ω w₀ μ₀ l k =
      (N : ℝ)⁻¹ • ∑ i : Fin N, localTDW mdp φ A β K ω w₀ μ₀ l k i := by
  rfl

/-- Average reward tracker `\bar{\mu}_{l,k} = \frac{1}{N} \sum_{i=1}^N \mu^i_{l,k}`. -/
def localTDAvgMu (mdp : NetworkedMultiAgentMDP N S Act) (φ : S → EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin N) (Fin N) ℝ) (β : ℝ) (K : ℕ) (ω : ℕ → S × JointAct Act)
    (w₀ : Fin N → EuclideanSpace ℝ (Fin n)) (μ₀ : Fin N → ℝ) (l k : ℕ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, localTDMu mdp φ A β K ω w₀ μ₀ l k i

/-- Evaluation of `localTDAvgMu`. -/
theorem localTDAvgMu_eq (mdp : NetworkedMultiAgentMDP N S Act)
    (φ : S → EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin N) (Fin N) ℝ) (β : ℝ) (K : ℕ)
    (ω : ℕ → S × JointAct Act) (w₀ : Fin N → EuclideanSpace ℝ (Fin n)) (μ₀ : Fin N → ℝ)
    (l k : ℕ) :
    localTDAvgMu mdp φ A β K ω w₀ μ₀ l k =
      (N : ℝ)⁻¹ * ∑ i : Fin N, localTDMu mdp φ A β K ω w₀ μ₀ l k i := by
  rfl

/-- Consensus error vector `Q^i_{l,k} = w^i_{l,k} - \bar{w}_{l,k}` (Eq. `def: con_err`). -/
def consensusErrorVec (mdp : NetworkedMultiAgentMDP N S Act) (φ : S → EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin N) (Fin N) ℝ) (β : ℝ) (K : ℕ) (ω : ℕ → S × JointAct Act)
    (w₀ : Fin N → EuclideanSpace ℝ (Fin n)) (μ₀ : Fin N → ℝ) (l k : ℕ) (i : Fin N) :
    EuclideanSpace ℝ (Fin n) :=
  localTDW mdp φ A β K ω w₀ μ₀ l k i - localTDAvgW mdp φ A β K ω w₀ μ₀ l k

/-- Evaluation of `consensusErrorVec`. -/
theorem consensusErrorVec_eq (mdp : NetworkedMultiAgentMDP N S Act)
    (φ : S → EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin N) (Fin N) ℝ) (β : ℝ) (K : ℕ)
    (ω : ℕ → S × JointAct Act) (w₀ : Fin N → EuclideanSpace ℝ (Fin n)) (μ₀ : Fin N → ℝ)
    (l k : ℕ) (i : Fin N) :
    consensusErrorVec mdp φ A β K ω w₀ μ₀ l k i =
      localTDW mdp φ A β K ω w₀ μ₀ l k i - localTDAvgW mdp φ A β K ω w₀ μ₀ l k := by
  rfl

/-- Consensus error matrix `Q_{l,k} = [Q^1_{l,k}, \dots, Q^N_{l,k}] \in \mathbb{R}^{n \times N}`. -/
def consensusErrorMatrix (mdp : NetworkedMultiAgentMDP N S Act)
    (φ : S → EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin N) (Fin N) ℝ) (β : ℝ) (K : ℕ)
    (ω : ℕ → S × JointAct Act) (w₀ : Fin N → EuclideanSpace ℝ (Fin n)) (μ₀ : Fin N → ℝ)
    (l k : ℕ) : Matrix (Fin n) (Fin N) ℝ :=
  Matrix.of fun r i ↦ consensusErrorVec mdp φ A β K ω w₀ μ₀ l k i r

/-- Entry evaluation of `consensusErrorMatrix`. -/
theorem consensusErrorMatrix_apply (mdp : NetworkedMultiAgentMDP N S Act)
    (φ : S → EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin N) (Fin N) ℝ) (β : ℝ) (K : ℕ)
    (ω : ℕ → S × JointAct Act) (w₀ : Fin N → EuclideanSpace ℝ (Fin n)) (μ₀ : Fin N → ℝ)
    (l k : ℕ) (r : Fin n) (i : Fin N) :
    consensusErrorMatrix mdp φ A β K ω w₀ μ₀ l k r i =
      consensusErrorVec mdp φ A β K ω w₀ μ₀ l k i r := by
  rfl

/-- Initial consensus error matrix `Q_{0,0} \in \mathbb{R}^{n \times N}` built from `w₀`. -/
def initConsensusErrorMatrix (w₀ : Fin N → EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin N) ℝ :=
  Matrix.of fun r i ↦ (w₀ i - (N : ℝ)⁻¹ • ∑ j : Fin N, w₀ j) r

/-- Entry evaluation of `initConsensusErrorMatrix`. -/
theorem initConsensusErrorMatrix_apply (w₀ : Fin N → EuclideanSpace ℝ (Fin n))
    (r : Fin n) (i : Fin N) :
    initConsensusErrorMatrix w₀ r i = (w₀ i - (N : ℝ)⁻¹ • ∑ j : Fin N, w₀ j) r := by
  rfl

/-- At `(l, k) = (0, 0)`, `consensusErrorMatrix` equals `initConsensusErrorMatrix`. -/
theorem consensusErrorMatrix_zero_zero (mdp : NetworkedMultiAgentMDP N S Act)
    (φ : S → EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin N) (Fin N) ℝ) (β : ℝ) (K : ℕ)
    (ω : ℕ → S × JointAct Act) (w₀ : Fin N → EuclideanSpace ℝ (Fin n)) (μ₀ : Fin N → ℝ) :
    consensusErrorMatrix mdp φ A β K ω w₀ μ₀ 0 0 = initConsensusErrorMatrix w₀ := by
  ext r i
  rfl

/-- Constant `\kappa_1 = \frac{2 N^2 (1 + \eta^{-(N-1)})}{1 - \eta^{N-1}}` from Lemma 1. -/
def consensusKappa1 (N : ℕ) (η : ℝ) : ℝ :=
  2 * (N : ℝ) ^ 2 * (1 + (η ^ (N - 1))⁻¹) / (1 - η ^ (N - 1))

/-- Evaluation of `consensusKappa1`. -/
theorem consensusKappa1_eq (N : ℕ) (η : ℝ) :
    consensusKappa1 N η =
      2 * (N : ℝ) ^ 2 * (1 + (η ^ (N - 1))⁻¹) / (1 - η ^ (N - 1)) := by
  rfl

/-- Constant `\kappa_2 = 8 (1 + \eta^{-(N-1)}) N^{5/2} r_{\max}` from Lemma 1. -/
def consensusKappa2 (N : ℕ) (η rMax : ℝ) : ℝ :=
  8 * (1 + (η ^ (N - 1))⁻¹) * ((N : ℝ) ^ 2 * Real.sqrt N) * rMax

/-- Evaluation of `consensusKappa2`. -/
theorem consensusKappa2_eq (N : ℕ) (η rMax : ℝ) :
    consensusKappa2 N η rMax =
      8 * (1 + (η ^ (N - 1))⁻¹) * ((N : ℝ) ^ 2 * Real.sqrt N) * rMax := by
  rfl

/-- Contraction factor `\rho = (1 + 4 \beta K)(1 - \eta^{N-1})` from Lemma 1. -/
def consensusRho (N K : ℕ) (η β : ℝ) : ℝ :=
  (1 + 4 * β * (K : ℝ)) * (1 - η ^ (N - 1))

/-- Evaluation of `consensusRho`. -/
theorem consensusRho_eq (N K : ℕ) (η β : ℝ) :
    consensusRho N K η β = (1 + 4 * β * (K : ℝ)) * (1 - η ^ (N - 1)) := by
  rfl

/-- Algorithm 2 (`alg: sa_average`): single-agent average-reward TD(0) along a state-action
trajectory `\omega` with reward function `r`. -/
def singleAgentTD {A : Type*} (r : S → A → ℝ) (φ : S → EuclideanSpace ℝ (Fin n))
    (β : ℝ) (ω : ℕ → S × A) (w₀ : EuclideanSpace ℝ (Fin n)) (μ₀ : ℝ) :
    ℕ → EuclideanSpace ℝ (Fin n) × ℝ
  | 0 => (w₀, μ₀)
  | t + 1 =>
      let prev := singleAgentTD r φ β ω w₀ μ₀ t
      tdUpdateStep φ β (r (ω t).1 (ω t).2) (ω t).1 (ω (t + 1)).1 prev.1 prev.2

/-- Parameter `w_T` of Algorithm 2 (`alg: sa_average`). -/
def singleAgentW {A : Type*} (r : S → A → ℝ) (φ : S → EuclideanSpace ℝ (Fin n))
    (β : ℝ) (ω : ℕ → S × A) (w₀ : EuclideanSpace ℝ (Fin n)) (μ₀ : ℝ) (T : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  (singleAgentTD r φ β ω w₀ μ₀ T).1

/-- Reward tracker `\mu_T` of Algorithm 2 (`alg: sa_average`). -/
def singleAgentMu {A : Type*} (r : S → A → ℝ) (φ : S → EuclideanSpace ℝ (Fin n))
    (β : ℝ) (ω : ℕ → S × A) (w₀ : EuclideanSpace ℝ (Fin n)) (μ₀ : ℝ) (T : ℕ) : ℝ :=
  (singleAgentTD r φ β ω w₀ μ₀ T).2

/-- Base case `w_0` of `singleAgentW`. -/
@[simp]
theorem singleAgentW_zero {A : Type*} (r : S → A → ℝ) (φ : S → EuclideanSpace ℝ (Fin n))
    (β : ℝ) (ω : ℕ → S × A) (w₀ : EuclideanSpace ℝ (Fin n)) (μ₀ : ℝ) :
    singleAgentW r φ β ω w₀ μ₀ 0 = w₀ := by
  rfl

/-- Base case `\mu_0` of `singleAgentMu`. -/
@[simp]
theorem singleAgentMu_zero {A : Type*} (r : S → A → ℝ) (φ : S → EuclideanSpace ℝ (Fin n))
    (β : ℝ) (ω : ℕ → S × A) (w₀ : EuclideanSpace ℝ (Fin n)) (μ₀ : ℝ) :
    singleAgentMu r φ β ω w₀ μ₀ 0 = μ₀ := by
  rfl

/-- One-step recurrence for `singleAgentW`. -/
theorem singleAgentW_succ {A : Type*} (r : S → A → ℝ) (φ : S → EuclideanSpace ℝ (Fin n))
    (β : ℝ) (ω : ℕ → S × A) (w₀ : EuclideanSpace ℝ (Fin n)) (μ₀ : ℝ) (t : ℕ) :
    singleAgentW r φ β ω w₀ μ₀ (t + 1) =
      singleAgentW r φ β ω w₀ μ₀ t +
        (β * (r (ω t).1 (ω t).2 - singleAgentMu r φ β ω w₀ μ₀ t +
          ⟪φ (ω (t + 1)).1, singleAgentW r φ β ω w₀ μ₀ t⟫ -
          ⟪φ (ω t).1, singleAgentW r φ β ω w₀ μ₀ t⟫)) • φ (ω t).1 := by
  rfl

/-- One-step recurrence for `singleAgentMu`. -/
theorem singleAgentMu_succ {A : Type*} (r : S → A → ℝ) (φ : S → EuclideanSpace ℝ (Fin n))
    (β : ℝ) (ω : ℕ → S × A) (w₀ : EuclideanSpace ℝ (Fin n)) (μ₀ : ℝ) (t : ℕ) :
    singleAgentMu r φ β ω w₀ μ₀ (t + 1) =
      (1 - β) * singleAgentMu r φ β ω w₀ μ₀ t + β * r (ω t).1 (ω t).2 := by
  rfl

end Algorithms

end Papers.arxiv_2403_15935

end
end
