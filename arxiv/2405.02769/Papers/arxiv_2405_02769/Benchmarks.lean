module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youbang Sun, Tao Liu, P. R. Kumar, Shahin
   Shahrampour, "Linear Convergence of Independent Natural Policy Gradient in Games with Entropy
   Regularization", arXiv:2405.02769 (v1), https://arxiv.org/abs/2405.02769. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_02769.Convergence
import Mathlib.Tactic

/-!
# Experimental Game Benchmarks, Joint Non-Vacuity, and Markov-Game NPG Update

This module formalizes the three benchmark game settings and the Markov-game entropy-regularized
independent natural policy gradient (NPG) update rule from Section IV of *Linear Convergence of
Independent Natural Policy Gradient in Games with Entropy Regularization* (`arXiv:2405.02769v1`),
and provides intended-domain joint non-vacuity witnesses for Theorem 3.3 under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2405.02769».SynAction`, `Papers.«arxiv-2405.02769».paperLearningRate`,
  `Papers.«arxiv-2405.02769».qreGap_npgIter_paperLearningRate_le`,
  `Papers.«arxiv-2405.02769».synBenchmarkGame`, `Papers.«arxiv-2405.02769».synInitPolicy`,
  `Papers.«arxiv-2405.02769».synBenchmarkGame_qreGap_le`: 3-agent synthetic game setting with
  $|\mathcal{A}_1| = 3, |\mathcal{A}_2| = 4, |\mathcal{A}_3| = 5$, the learning rate
  $\eta_\tau = \frac{1}{2(\tau - 2 \sum_i |\mathcal{A}_i|)}$ (yielding constant one-step
  contraction factor $1 / 2$ whenever $\tau \ge 4 \sum_i |\mathcal{A}_i|$), and a joint
  intended-domain non-vacuity witness for Theorem 3.3.
* `Papers.«arxiv-2405.02769».RingAction`, `Papers.«arxiv-2405.02769».ringPolymatrixGame`,
  `Papers.«arxiv-2405.02769».sum_ringPolymatrixGame_reward_sub_half`,
  `Papers.«arxiv-2405.02769».ringZeroSumGame`,
  `Papers.«arxiv-2405.02769».ringZeroSumGame_qreGap_le`: 5-agent ring network zero-sum polymatrix
  game setting with $|\mathcal{A}_1| = \dots = |\mathcal{A}_5| = 10$ and pairwise zero-sum
  neighbor interactions along the 5-cycle.
* `Papers.«arxiv-2405.02769».markovNpgAgentStep`,
  `Papers.«arxiv-2405.02769».markovNpgAgentStep_eq_softmax`,
  `Papers.«arxiv-2405.02769».isPosProbDist_markovNpgAgentStep`,
  `Papers.«arxiv-2405.02769».markovNpgAgentStep_zero_gamma_eq_npgAgentStep`,
  `Papers.«arxiv-2405.02769».MarkovSynState`, `Papers.«arxiv-2405.02769».MarkovSynAction`:
  state-conditioned entropy-regularized independent NPG update rule for Markov games and its exact
  reduction to the static game NPG update when $\gamma = 0$.

## Source correspondence

* Section IV.A (`sec:syn-game`, lines 465–485): `SynAction`, `sum_card_synAction`,
  `paperLearningRate`, `npgContractionRate_paperLearningRate`,
  `qreGap_npgIter_paperLearningRate_le`, `synBenchmarkGame`, `synInitPolicy`,
  `synBenchmarkGame_qreGap_le`.
* Section IV.B (lines 489–500): `RingAction`, `sum_card_ringAction`, `ringPolymatrixGame`,
  `sum_ringPolymatrixGame_reward_sub_half`, `sum_ringPolymatrixGame_expectedReward_sub_half`,
  `ringEdgeMatrix`, `ringZeroSumGame`, `ringZeroSumGame_qreGap_le`.
* Section IV.C (`sec:markov-exps`, lines 505–519): `markovNpgAgentStep`, `markovNpgStep`,
  `markovNpgAgentStep_eq_softmax`, `isProportionalExp_markovNpgAgentStep`,
  `isPosProbDist_markovNpgAgentStep`, `isProbDist_markovNpgAgentStep`,
  `markovNpgAgentStep_zero_gamma_eq_npgAgentStep`, `MarkovSynState`, `MarkovSynAction`.
-/

public section

namespace Papers.arxiv_2405_02769

open ProbabilityTheory GameTheory

/-! ### Section IV.A: 3-Agent Synthetic Game Setting and Joint Non-Vacuity Witness -/

/-- Heterogeneous action spaces $|\mathcal{A}_1| = 3, |\mathcal{A}_2| = 4, |\mathcal{A}_3| = 5$
for the 3-agent synthetic game benchmark. -/
@[expose] def SynAction : Fin 3 → Type
  | ⟨0, _⟩ => Fin 3
  | ⟨1, _⟩ => Fin 4
  | ⟨2, _⟩ => Fin 5

instance instFintypeSynAction : ∀ i : Fin 3, Fintype (SynAction i)
  | ⟨0, _⟩ => inferInstanceAs (Fintype (Fin 3))
  | ⟨1, _⟩ => inferInstanceAs (Fintype (Fin 4))
  | ⟨2, _⟩ => inferInstanceAs (Fintype (Fin 5))

instance instDecidableEqSynAction : ∀ i : Fin 3, DecidableEq (SynAction i)
  | ⟨0, _⟩ => inferInstanceAs (DecidableEq (Fin 3))
  | ⟨1, _⟩ => inferInstanceAs (DecidableEq (Fin 4))
  | ⟨2, _⟩ => inferInstanceAs (DecidableEq (Fin 5))

@[expose] instance instNonemptySynAction : ∀ i : Fin 3, Nonempty (SynAction i)
  | ⟨0, _⟩ => inferInstanceAs (Nonempty (Fin 3))
  | ⟨1, _⟩ => inferInstanceAs (Nonempty (Fin 4))
  | ⟨2, _⟩ => inferInstanceAs (Nonempty (Fin 5))

instance instOfNatSynAction : ∀ (i : Fin 3) (n : ℕ), OfNat (SynAction i) n
  | ⟨0, _⟩, n => inferInstanceAs (OfNat (Fin 3) n)
  | ⟨1, _⟩, n => inferInstanceAs (OfNat (Fin 4) n)
  | ⟨2, _⟩, n => inferInstanceAs (OfNat (Fin 5) n)

@[simp] theorem card_synAction_zero : Fintype.card (SynAction 0) = 3 := by rfl
@[simp] theorem card_synAction_one : Fintype.card (SynAction 1) = 4 := by rfl
@[simp] theorem card_synAction_two : Fintype.card (SynAction 2) = 5 := by rfl

/-- Total action-space cardinality $\sum_{i=1}^3 |\mathcal{A}_i| = 3 + 4 + 5 = 12$ in the 3-agent
synthetic game benchmark. -/
theorem sum_card_synAction : ∑ i : Fin 3, Fintype.card (SynAction i) = 12 := by decide

theorem sum_card_synAction_real : ∑ i : Fin 3, (Fintype.card (SynAction i) : ℝ) = 12 := by
  exact_mod_cast sum_card_synAction

/-- The benchmark learning-rate schedule
$\eta_\tau = \frac{1}{2(\tau - 2 \sum_{i=1}^n |\mathcal{A}_i|)}$ used in the synthetic game
experiments (Section IV.A, `main.tex` line 471). -/
noncomputable def paperLearningRate (n : ℕ) (A : Fin n → Type*) [∀ i, Fintype (A i)]
    (τ : ℝ) : ℝ :=
  1 / (2 * (τ - 2 * ∑ i : Fin n, (Fintype.card (A i) : ℝ)))

theorem paperLearningRate_def (n : ℕ) (A : Fin n → Type*) [∀ i, Fintype (A i)] (τ : ℝ) :
    paperLearningRate n A τ =
      1 / (2 * (τ - 2 * ∑ i : Fin n, (Fintype.card (A i) : ℝ))) := by rfl

/-- Whenever $\tau \ge 4 \sum_{i=1}^n |\mathcal{A}_i|$ in a game with at least one agent and
nonempty action spaces, $\tau > 2 \sum_{i=1}^n |\mathcal{A}_i|$. -/
theorem two_mul_sum_card_lt_tau_of_four_mul_le {n : ℕ} [NeZero n] {A : Fin n → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {τ : ℝ} (hτ : 4 * (∑ i : Fin n, (Fintype.card (A i) : ℝ)) ≤ τ) :
    2 * (∑ i : Fin n, (Fintype.card (A i) : ℝ)) < τ := by
  have hpos : 0 < ∑ i : Fin n, (Fintype.card (A i) : ℝ) :=
    Finset.sum_pos (fun i _ ↦ Nat.cast_pos.mpr Fintype.card_pos) Finset.univ_nonempty
  linarith

/-- For $\tau > 2 \sum_{i=1}^n |\mathcal{A}_i|$, `paperLearningRate n A τ` is strictly positive. -/
theorem paperLearningRate_pos {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    {τ : ℝ} (hτ : 2 * (∑ i : Fin n, (Fintype.card (A i) : ℝ)) < τ) :
    0 < paperLearningRate n A τ := by
  rw [paperLearningRate_def]
  exact one_div_pos.mpr (by linarith)

/-- For $\tau > 2 \sum_{i=1}^n |\mathcal{A}_i|$, `paperLearningRate n A τ` satisfies
$\eta_\tau < \frac{1}{\tau - 2 \sum_{i=1}^n |\mathcal{A}_i|}$. -/
theorem paperLearningRate_lt_inv_tau_sub {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    {τ : ℝ} (hτ : 2 * (∑ i : Fin n, (Fintype.card (A i) : ℝ)) < τ) :
    paperLearningRate n A τ <
      1 / (τ - 2 * ∑ i : Fin n, (Fintype.card (A i) : ℝ)) := by
  rw [paperLearningRate_def]
  have hsub : 0 < τ - 2 * ∑ i : Fin n, (Fintype.card (A i) : ℝ) := by linarith
  exact one_div_lt_one_div_of_lt hsub (by linarith)

/-- Whenever $\tau \ge 4 \sum_{i=1}^n |\mathcal{A}_i|$, `paperLearningRate n A τ` satisfies
$\eta_\tau \le 1 / \tau$. -/
theorem paperLearningRate_le_inv_tau {n : ℕ} [NeZero n] {A : Fin n → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {τ : ℝ} (hτ : 4 * (∑ i : Fin n, (Fintype.card (A i) : ℝ)) ≤ τ) :
    paperLearningRate n A τ ≤ 1 / τ := by
  have hpos : 0 < ∑ i : Fin n, (Fintype.card (A i) : ℝ) :=
    Finset.sum_pos (fun i _ ↦ Nat.cast_pos.mpr Fintype.card_pos) Finset.univ_nonempty
  have hτ_pos : 0 < τ := by linarith
  rw [paperLearningRate_def]
  exact one_div_le_one_div_of_le hτ_pos (by linarith)

/-- Under $\eta_\tau = \frac{1}{2(\tau - 2 \sum_{i=1}^n |\mathcal{A}_i|)}$ with
$\tau > 2 \sum_{i=1}^n |\mathcal{A}_i|$, the one-step linear convergence factor
$1 - \eta_\tau \tau + 2 \eta_\tau \sum_{i=1}^n |\mathcal{A}_i|$ is identically $1 / 2$. -/
theorem npgContractionRate_paperLearningRate {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    {τ : ℝ} (hτ : 2 * (∑ i : Fin n, (Fintype.card (A i) : ℝ)) < τ) :
    1 - paperLearningRate n A τ * τ +
        2 * paperLearningRate n A τ * ∑ i : Fin n, (Fintype.card (A i) : ℝ) =
      1 / 2 := by
  rw [paperLearningRate_def]
  have hne : τ - 2 * ∑ i : Fin n, (Fintype.card (A i) : ℝ) ≠ 0 := by linarith
  field_simp [hne]
  ring

/-- With $\eta_\tau = \mathrm{paperLearningRate}\;n\;A\;\tau$ and
$\tau \ge 4 \sum_{i=1}^n |\mathcal{A}_i|$, independent NPG converges geometrically with factor
$(1 / 2)^k$. -/
theorem qreGap_npgIter_paperLearningRate_le {n : ℕ} [NeZero n] {A : Fin n → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (G : StrategicGame n A)
    {τ : ℝ} (hτ : 4 * (∑ i : Fin n, (Fintype.card (A i) : ℝ)) ≤ τ)
    {π₀ : ∀ j, A j → ℝ} (hπ₀ : IsPosJointPolicy π₀) (k : ℕ) :
    G.qreGap τ (G.npgIter τ (paperLearningRate n A τ) π₀ k) ≤
      2 * τ * (1 / 2) ^ k *
        Finset.univ.sup' Finset.univ_nonempty (fun i ↦
          ‖fun a_i ↦ Real.log (π₀ i a_i) - Real.log (G.qreBestResponse τ π₀ i a_i)‖) := by
  have hτ_lt := two_mul_sum_card_lt_tau_of_four_mul_le hτ
  have hbound := qreGap_npgIter_le G hτ_lt (paperLearningRate_pos hτ_lt)
    (paperLearningRate_le_inv_tau hτ) hπ₀ k
  rwa [npgContractionRate_paperLearningRate hτ_lt] at hbound

/-- Concrete 3-agent non-potential strategic game on `SynAction` ($3 \times 4 \times 5$) with
independent rewards in $[0, 1]$ for each agent. -/
noncomputable def synBenchmarkGame : StrategicGame 3 SynAction where
  reward i a :=
    if i = 0 then (if a 0 = 0 ∧ a 1 = 0 then 1 else 1 / 4)
    else if i = 1 then (if a 1 = 1 ∧ a 2 = 0 then 3 / 4 else 1 / 5)
    else (if a 2 = 2 ∧ a 0 = 0 then 4 / 5 else 1 / 10)
  reward_nonneg _ _ := by split_ifs <;> norm_num
  reward_le_one _ _ := by split_ifs <;> norm_num

/-- Every agent's reward in `synBenchmarkGame` is genuinely non-constant across joint actions. -/
theorem synBenchmarkGame_nonconstant :
    ∀ i : Fin 3, ∃ a b : ∀ j : Fin 3, SynAction j,
      synBenchmarkGame.reward i a ≠ synBenchmarkGame.reward i b := by
  let a₀ : ∀ j : Fin 3, SynAction j := fun _ ↦ 0
  let a₁ : ∀ j : Fin 3, SynAction j
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => 1
    | ⟨2, _⟩ => 0
  let a₂ : ∀ j : Fin 3, SynAction j
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 1
    | ⟨2, _⟩ => 2
  intro i
  fin_cases i
  · refine ⟨a₀, a₁, ?_⟩
    have ha : a₀ 0 = 0 ∧ a₀ 1 = 0 := ⟨rfl, rfl⟩
    have hb : a₁ 0 ≠ 0 := by decide
    simp [synBenchmarkGame, ha, hb]
  · refine ⟨a₁, a₀, ?_⟩
    have ha : a₁ 1 = 1 ∧ a₁ 2 = 0 := ⟨rfl, rfl⟩
    have hb : a₀ 1 ≠ 1 := by decide
    have h10 : ((1 : Fin 3) = 0) = False := by decide
    simp [synBenchmarkGame, h10, ha, hb]
    norm_num
  · refine ⟨a₂, a₀, ?_⟩
    have ha : a₂ 2 = 2 ∧ a₂ 0 = 0 := ⟨rfl, rfl⟩
    have hb : a₀ 2 ≠ 2 := by decide
    have h20 : ((2 : Fin 3) = 0) = False := by decide
    have h21 : ((2 : Fin 3) = 1) = False := by decide
    simp [synBenchmarkGame, h20, h21, ha, hb]
    norm_num

/-- Strictly positive non-uniform initial joint policy on `SynAction` ($3 \times 4 \times 5$). -/
noncomputable def synInitPolicy (i : Fin 3) (a : SynAction i) : ℝ :=
  if i = 0 then (if a = 0 then 1 / 2 else 1 / 4)
  else if i = 1 then (if a = 0 then 2 / 5 else 1 / 5)
  else (if a = 0 then 1 / 3 else 1 / 6)

theorem isPosProbDist_synInitPolicy (i : Fin 3) : IsPosProbDist (synInitPolicy i) := by
  rw [isPosProbDist_iff]
  refine ⟨fun a ↦ by unfold synInitPolicy; split_ifs <;> norm_num, ?_⟩
  unfold synInitPolicy
  fin_cases i
  · change ∑ a : Fin 3, (if (0 : Fin 3) = 0 then if a = 0 then (1 / 2 : ℝ) else 1 / 4
      else if (0 : Fin 3) = 1 then if a = 0 then 2 / 5 else 1 / 5
      else if a = 0 then 1 / 3 else 1 / 6) = 1
    rw [Fin.sum_univ_three]
    have h10 : ((1 : Fin 3) = 0) = False := by decide
    have h20 : ((2 : Fin 3) = 0) = False := by decide
    simp only [Fin.isValue, ↓reduceIte, h10, h20]
    norm_num
  · change ∑ a : Fin 4, (if (1 : Fin 3) = 0 then if a = 0 then (1 / 2 : ℝ) else 1 / 4
      else if (1 : Fin 3) = 1 then if a = 0 then 2 / 5 else 1 / 5
      else if a = 0 then 1 / 3 else 1 / 6) = 1
    rw [Fin.sum_univ_four]
    have h10_3 : ((1 : Fin 3) = 0) = False := by decide
    have h10 : ((1 : Fin 4) = 0) = False := by decide
    have h20 : ((2 : Fin 4) = 0) = False := by decide
    have h30 : ((3 : Fin 4) = 0) = False := by decide
    simp only [Fin.isValue, h10_3, ↓reduceIte, h10, h20, h30]
    norm_num
  · change ∑ a : Fin 5, (if (2 : Fin 3) = 0 then if a = 0 then (1 / 2 : ℝ) else 1 / 4
      else if (2 : Fin 3) = 1 then if a = 0 then 2 / 5 else 1 / 5
      else if a = 0 then 1 / 3 else 1 / 6) = 1
    rw [Fin.sum_univ_five]
    have h20_3 : ((2 : Fin 3) = 0) = False := by decide
    have h21_3 : ((2 : Fin 3) = 1) = False := by decide
    have h10 : ((1 : Fin 5) = 0) = False := by decide
    have h20 : ((2 : Fin 5) = 0) = False := by decide
    have h30 : ((3 : Fin 5) = 0) = False := by decide
    have h40 : ((4 : Fin 5) = 0) = False := by decide
    simp only [Fin.isValue, h20_3, h21_3, ↓reduceIte, h10, h20, h30, h40]
    norm_num

theorem isPosJointPolicy_synInitPolicy : IsPosJointPolicy synInitPolicy :=
  (isPosJointPolicy_iff _).mpr isPosProbDist_synInitPolicy

/-- Every agent's initial policy in `synInitPolicy` is non-uniform. -/
theorem synInitPolicy_nonuniform :
    ∀ i : Fin 3, ∃ a b : SynAction i, synInitPolicy i a ≠ synInitPolicy i b := by
  intro i
  refine ⟨0, 1, ?_⟩
  have h10 : (1 : SynAction i) ≠ 0 := by fin_cases i <;> decide
  unfold synInitPolicy
  split_ifs with hi0 hi1 ha hb <;> first | contradiction | norm_num

/-- For $\tau = 50$ in the 3-agent synthetic game ($\sum_{i=1}^3 |\mathcal{A}_i| = 12$),
`paperLearningRate 3 SynAction 50` equals $1 / 52$. -/
theorem paperLearningRate_synAction_fifty :
    paperLearningRate 3 SynAction 50 = 1 / 52 := by
  rw [paperLearningRate_def, sum_card_synAction_real]; norm_num

/-- Joint intended-domain non-vacuity and linear convergence witness for the 3-agent synthetic
game (`synBenchmarkGame`, $|\mathcal{A}_1| = 3, |\mathcal{A}_2| = 4, |\mathcal{A}_3| = 5$) with
$\tau = 50$ and $\eta_{50} = \mathrm{paperLearningRate}\;3\;\mathrm{SynAction}\;50 = 1 / 52$. -/
theorem synBenchmarkGame_qreGap_le (k : ℕ) :
    2 * (∑ i : Fin 3, (Fintype.card (SynAction i) : ℝ)) < 50 ∧
      0 < paperLearningRate 3 SynAction 50 ∧
      paperLearningRate 3 SynAction 50 ≤ 1 / 50 ∧
      paperLearningRate 3 SynAction 50 <
        1 / (50 - 2 * ∑ i : Fin 3, (Fintype.card (SynAction i) : ℝ)) ∧
      IsPosJointPolicy synInitPolicy ∧
      synBenchmarkGame.qreGap 50
          (synBenchmarkGame.npgIter 50 (1 / 52) synInitPolicy k) ≤
        100 * (1 / 2) ^ k *
          Finset.univ.sup' Finset.univ_nonempty (fun i ↦
            ‖fun a_i ↦ Real.log (synInitPolicy i a_i) -
              Real.log (synBenchmarkGame.qreBestResponse 50 synInitPolicy i a_i)‖) := by
  have hτ : 4 * (∑ i : Fin 3, (Fintype.card (SynAction i) : ℝ)) ≤ 50 := by
    rw [sum_card_synAction_real]; norm_num
  have hτ_lt := two_mul_sum_card_lt_tau_of_four_mul_le hτ
  refine ⟨hτ_lt, paperLearningRate_pos hτ_lt, paperLearningRate_le_inv_tau hτ,
    paperLearningRate_lt_inv_tau_sub hτ_lt, isPosJointPolicy_synInitPolicy, ?_⟩
  have hconv := qreGap_npgIter_paperLearningRate_le synBenchmarkGame hτ
    isPosJointPolicy_synInitPolicy k
  rw [paperLearningRate_synAction_fifty] at hconv
  simpa [show (2 : ℝ) * 50 = 100 by norm_num] using hconv

/-! ### Section IV.B: 5-Agent Ring Network Zero-Sum Polymatrix Game Setting -/

/-- Homogeneous 10-action spaces $|\mathcal{A}_1| = \dots = |\mathcal{A}_5| = 10$ for the 5-agent
ring network zero-sum polymatrix game setting. -/
abbrev RingAction : Fin 5 → Type := fun _ ↦ Fin 10

/-- Total action-space cardinality $\sum_{i=1}^5 |\mathcal{A}_i| = 5 \cdot 10 = 50$ for the 5-agent
ring network game. -/
theorem sum_card_ringAction : ∑ i : Fin 5, Fintype.card (RingAction i) = 50 := by decide

theorem sum_card_ringAction_real : ∑ i : Fin 5, (Fintype.card (RingAction i) : ℝ) = 50 := by
  exact_mod_cast sum_card_ringAction

/-- General 5-agent ring network zero-sum polymatrix strategic game constructor: each directed edge
$(i, i + 1 \bmod 5)$ of the 5-cycle carries a pairwise zero-sum matrix interaction
$M_i : \mathrm{Fin}\;10 \times \mathrm{Fin}\;10 \to [-1/4, 1/4]$, shifted by $1 / 2$ so that every
agent's total reward $r_i(\boldsymbol{a}) = \frac{1}{2} + M_i(a_i, a_{i+1}) -
M_{i-1}(a_{i-1}, a_i)$ lies in $[0, 1]$. -/
noncomputable def ringPolymatrixGame (M : Fin 5 → Fin 10 → Fin 10 → ℝ)
    (hM : ∀ i x y, |M i x y| ≤ 1 / 4) : StrategicGame 5 RingAction where
  reward i a := 1 / 2 + M i (a i) (a (i + 1)) - M (i - 1) (a (i - 1)) (a i)
  reward_nonneg i a := by
    have h1 := (abs_le.mp (hM i (a i) (a (i + 1)))).1
    have h2 := (abs_le.mp (hM (i - 1) (a (i - 1)) (a i))).2
    linarith
  reward_le_one i a := by
    have h1 := (abs_le.mp (hM i (a i) (a (i + 1)))).2
    have h2 := (abs_le.mp (hM (i - 1) (a (i - 1)) (a i))).1
    linarith

theorem ringPolymatrixGame_reward_apply (M : Fin 5 → Fin 10 → Fin 10 → ℝ)
    (hM : ∀ i x y, |M i x y| ≤ 1 / 4) (i : Fin 5) (a : ∀ j : Fin 5, RingAction j) :
    (ringPolymatrixGame M hM).reward i a =
      1 / 2 + M i (a i) (a (i + 1)) - M (i - 1) (a (i - 1)) (a i) := by rfl

/-- Network zero-sum conservation law for `ringPolymatrixGame`:
$\sum_{i=1}^5 (r_i(\boldsymbol{a}) - 1/2) = 0$. -/
theorem sum_ringPolymatrixGame_reward_sub_half (M : Fin 5 → Fin 10 → Fin 10 → ℝ)
    (hM : ∀ i x y, |M i x y| ≤ 1 / 4) (a : ∀ j : Fin 5, RingAction j) :
    ∑ i : Fin 5, ((ringPolymatrixGame M hM).reward i a - 1 / 2) = 0 := by
  simp only [ringPolymatrixGame_reward_apply, Fin.sum_univ_five, Fin.isValue]
  have h01 : (0 : Fin 5) + 1 = 1 := rfl
  have h11 : (1 : Fin 5) + 1 = 2 := rfl
  have h21 : (2 : Fin 5) + 1 = 3 := rfl
  have h31 : (3 : Fin 5) + 1 = 4 := rfl
  have h41 : (4 : Fin 5) + 1 = 0 := rfl
  have h0m : (0 : Fin 5) - 1 = 4 := rfl
  have h1m : (1 : Fin 5) - 1 = 0 := rfl
  have h2m : (2 : Fin 5) - 1 = 1 := rfl
  have h3m : (3 : Fin 5) - 1 = 2 := rfl
  have h4m : (4 : Fin 5) - 1 = 3 := rfl
  rw [h01, h11, h21, h31, h41, h0m, h1m, h2m, h3m, h4m]
  ring

/-- Expected-reward network zero-sum conservation law for `ringPolymatrixGame`:
$\sum_{i=1}^5 (r_i(\pi) - 1 / 2) = 0$. -/
theorem sum_ringPolymatrixGame_expectedReward_sub_half (M : Fin 5 → Fin 10 → Fin 10 → ℝ)
    (hM : ∀ i x y, |M i x y| ≤ 1 / 4) {π : ∀ j : Fin 5, RingAction j → ℝ}
    (hπ : IsJointPolicy π) :
    ∑ i : Fin 5, ((ringPolymatrixGame M hM).expectedReward i π - 1 / 2) = 0 := by
  have hagent : ∀ i : Fin 5, (ringPolymatrixGame M hM).expectedReward i π - 1 / 2 =
      ∑ a : ∀ j : Fin 5, RingAction j,
        jointDist π a * ((ringPolymatrixGame M hM).reward i a - 1 / 2) := fun i ↦ by
    have h1 : (ringPolymatrixGame M hM).expectedReward i π - 1 / 2 =
        (∑ a : ∀ j : Fin 5, RingAction j,
          jointDist π a * (ringPolymatrixGame M hM).reward i a) -
        (∑ a : ∀ j : Fin 5, RingAction j, jointDist π a) * (1 / 2) := by
      rw [expectedReward_eq_sum, sum_jointDist hπ, one_mul]
    rw [h1, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  simp_rw [hagent]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  rw [← Finset.mul_sum, sum_ringPolymatrixGame_reward_sub_half, mul_zero]

/-- Explicit anti-symmetric pairwise interaction matrix
$M_i(x, y) = \frac{x - y}{40} \in [-9/40, 9/40] \subseteq [-1/4, 1/4]$ on the 5-agent ring. -/
noncomputable def ringEdgeMatrix (_ : Fin 5) (x y : Fin 10) : ℝ :=
  ((x : ℕ) : ℝ) / 40 - ((y : ℕ) : ℝ) / 40

theorem ringEdgeMatrix_antisymm (i : Fin 5) (x y : Fin 10) :
    ringEdgeMatrix i x y = -ringEdgeMatrix i y x := by
  unfold ringEdgeMatrix; ring

theorem abs_ringEdgeMatrix_le (i : Fin 5) (x y : Fin 10) :
    |ringEdgeMatrix i x y| ≤ 1 / 4 := by
  unfold ringEdgeMatrix
  have hx0 : (0 : ℝ) ≤ (x : ℕ) := Nat.cast_nonneg _
  have hx9 : ((x : ℕ) : ℝ) ≤ 9 := by exact_mod_cast Nat.le_of_lt_succ x.isLt
  have hy0 : (0 : ℝ) ≤ (y : ℕ) := Nat.cast_nonneg _
  have hy9 : ((y : ℕ) : ℝ) ≤ 9 := by exact_mod_cast Nat.le_of_lt_succ y.isLt
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Concrete 5-agent ring network zero-sum polymatrix game with 10 actions per agent. -/
noncomputable def ringZeroSumGame : StrategicGame 5 RingAction :=
  ringPolymatrixGame ringEdgeMatrix abs_ringEdgeMatrix_le

theorem sum_ringZeroSumGame_reward_sub_half (a : ∀ j : Fin 5, RingAction j) :
    ∑ i : Fin 5, (ringZeroSumGame.reward i a - 1 / 2) = 0 :=
  sum_ringPolymatrixGame_reward_sub_half ringEdgeMatrix abs_ringEdgeMatrix_le a

/-- Every agent's reward in `ringZeroSumGame` is genuinely non-constant across joint actions. -/
theorem ringZeroSumGame_nonconstant :
    ∀ i : Fin 5, ∃ a b : ∀ j : Fin 5, RingAction j,
      ringZeroSumGame.reward i a ≠ ringZeroSumGame.reward i b := by
  intro i
  refine ⟨fun _ ↦ 0, Function.update (fun _ ↦ (0 : Fin 10)) i (1 : Fin 10), ?_⟩
  have h1 : i + 1 ≠ i := by fin_cases i <;> decide
  have h2 : i - 1 ≠ i := by fin_cases i <;> decide
  simp [ringZeroSumGame, ringPolymatrixGame_reward_apply, ringEdgeMatrix, h1, h2]
  norm_num

/-- Linear convergence of independent NPG on the 5-agent ring network zero-sum polymatrix game
`ringZeroSumGame` with $\tau = 200$ and $\eta_{200} = 1 / 200$. -/
theorem ringZeroSumGame_qreGap_le {π₀ : ∀ j : Fin 5, RingAction j → ℝ}
    (hπ₀ : IsPosJointPolicy π₀) (k : ℕ) :
    ringZeroSumGame.qreGap 200 (ringZeroSumGame.npgIter 200 (1 / 200) π₀ k) ≤
      400 * (1 / 2) ^ k *
        Finset.univ.sup' Finset.univ_nonempty (fun i ↦
          ‖fun a_i ↦ Real.log (π₀ i a_i) -
            Real.log (ringZeroSumGame.qreBestResponse 200 π₀ i a_i)‖) := by
  have hτ : 4 * (∑ i : Fin 5, (Fintype.card (RingAction i) : ℝ)) ≤ 200 := by
    rw [sum_card_ringAction_real]; norm_num
  have hlr : paperLearningRate 5 RingAction 200 = 1 / 200 := by
    rw [paperLearningRate_def, sum_card_ringAction_real]; norm_num
  have hconv := qreGap_npgIter_paperLearningRate_le ringZeroSumGame hτ hπ₀ k
  rw [hlr] at hconv
  simpa [show (2 : ℝ) * 200 = 400 by norm_num] using hconv

/-! ### Section IV.C: Entropy-Regularized Independent NPG Update in Markov Games -/

/-- Single-agent entropy-regularized independent natural policy gradient update in a Markov game
with state space $S$, discount factor $\gamma \in [0, 1)$, regularization factor $\tau$, learning
rate $\eta$, and marginalized advantage function $\bar{A}_i^k(s, a_i)$:
$$\pi_i^{k+1}(a_i \mid s) =
\frac{\pi_i^k(a_i \mid s)^{1 - \eta \tau}
  \exp\left(\frac{\eta}{1 - \gamma} \bar{A}_i^k(s, a_i)\right)}
{\sum_{b \in \mathcal{A}_i} \pi_i^k(b \mid s)^{1 - \eta \tau}
  \exp\left(\frac{\eta}{1 - \gamma} \bar{A}_i^k(s, b)\right)}.$$ -/
noncomputable def markovNpgAgentStep {S : Type*} {n : ℕ} {A : Fin n → Type*}
    [∀ i, Fintype (A i)] (τ η γ : ℝ)
    (barA : ∀ i : Fin n, S → A i → ℝ) (π : ∀ i : Fin n, S → A i → ℝ)
    (i : Fin n) (s : S) (a_i : A i) : ℝ :=
  (π i s a_i) ^ (1 - η * τ) * Real.exp ((η / (1 - γ)) * barA i s a_i) /
    ∑ b : A i, (π i s b) ^ (1 - η * τ) * Real.exp ((η / (1 - γ)) * barA i s b)

theorem markovNpgAgentStep_def {S : Type*} {n : ℕ} {A : Fin n → Type*}
    [∀ i, Fintype (A i)] (τ η γ : ℝ)
    (barA : ∀ i : Fin n, S → A i → ℝ) (π : ∀ i : Fin n, S → A i → ℝ)
    (i : Fin n) (s : S) (a_i : A i) :
    markovNpgAgentStep τ η γ barA π i s a_i =
      (π i s a_i) ^ (1 - η * τ) * Real.exp ((η / (1 - γ)) * barA i s a_i) /
        ∑ b : A i, (π i s b) ^ (1 - η * τ) * Real.exp ((η / (1 - γ)) * barA i s b) := by rfl

/-- Simultaneous multi-agent Markov NPG update across all agents $i \in [n]$ and states $s \in S$.
-/
noncomputable def markovNpgStep {S : Type*} {n : ℕ} {A : Fin n → Type*}
    [∀ i, Fintype (A i)] (τ η γ : ℝ)
    (barA : ∀ i : Fin n, S → A i → ℝ) (π : ∀ i : Fin n, S → A i → ℝ)
    (i : Fin n) (s : S) : A i → ℝ :=
  markovNpgAgentStep τ η γ barA π i s

theorem markovNpgStep_def {S : Type*} {n : ℕ} {A : Fin n → Type*}
    [∀ i, Fintype (A i)] (τ η γ : ℝ)
    (barA : ∀ i : Fin n, S → A i → ℝ) (π : ∀ i : Fin n, S → A i → ℝ)
    (i : Fin n) (s : S) :
    markovNpgStep τ η γ barA π i s = markovNpgAgentStep τ η γ barA π i s := by rfl

/-- For any strictly positive state-conditioned policy $\pi_i(\cdot \mid s)$, the Markov-game NPG
update coincides with the `Finset.softmax` distribution of
$(1 - \eta \tau) \log \pi_i(a_i \mid s) + \frac{\eta}{1 - \gamma} \bar{A}_i(s, a_i)$. -/
theorem markovNpgAgentStep_eq_softmax {S : Type*} {n : ℕ} {A : Fin n → Type*}
    [∀ i, Fintype (A i)] (τ η γ : ℝ)
    (barA : ∀ i : Fin n, S → A i → ℝ) {π : ∀ i : Fin n, S → A i → ℝ}
    {i : Fin n} {s : S} (hπ : IsPosProbDist (π i s)) :
    markovNpgAgentStep τ η γ barA π i s =
      (Finset.univ : Finset (A i)).softmax (fun a_i ↦ (1 - η * τ) * Real.log (π i s a_i) +
        (η / (1 - γ)) * barA i s a_i) := by
  have hterm : ∀ b : A i,
      (π i s b) ^ (1 - η * τ) * Real.exp ((η / (1 - γ)) * barA i s b) =
        Real.exp ((1 - η * τ) * Real.log (π i s b) + (η / (1 - γ)) * barA i s b) := fun b ↦ by
    rw [Real.rpow_def_of_pos (hπ.pos b), mul_comm (Real.log (π i s b)) (1 - η * τ), ← Real.exp_add]
  ext a_i
  simp only [markovNpgAgentStep_def, Finset.softmax_apply, hterm]

/-- The Markov-game NPG update satisfies the exponential proportionality relation. -/
theorem isProportionalExp_markovNpgAgentStep {S : Type*} {n : ℕ} {A : Fin n → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (τ η γ : ℝ)
    (barA : ∀ i : Fin n, S → A i → ℝ) {π : ∀ i : Fin n, S → A i → ℝ}
    {i : Fin n} {s : S} (hπ : IsPosProbDist (π i s)) :
    IsProportionalExp (markovNpgAgentStep τ η γ barA π i s)
      (fun a_i ↦ (1 - η * τ) * Real.log (π i s a_i) + (η / (1 - γ)) * barA i s a_i) := by
  rw [markovNpgAgentStep_eq_softmax τ η γ barA hπ]
  exact isProportionalExp_softmax _

/-- The Markov-game NPG update preserves strict positivity and simplex normalization at every
state $s \in S$. -/
theorem isPosProbDist_markovNpgAgentStep {S : Type*} {n : ℕ} {A : Fin n → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (τ η γ : ℝ)
    (barA : ∀ i : Fin n, S → A i → ℝ) {π : ∀ i : Fin n, S → A i → ℝ}
    {i : Fin n} {s : S} (hπ : IsPosProbDist (π i s)) :
    IsPosProbDist (markovNpgAgentStep τ η γ barA π i s) := by
  rw [markovNpgAgentStep_eq_softmax τ η γ barA hπ]
  exact isPosProbDist_softmax _

theorem isProbDist_markovNpgAgentStep {S : Type*} {n : ℕ} {A : Fin n → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (τ η γ : ℝ)
    (barA : ∀ i : Fin n, S → A i → ℝ) {π : ∀ i : Fin n, S → A i → ℝ}
    {i : Fin n} {s : S} (hπ : IsPosProbDist (π i s)) :
    ProbabilityTheory.IsProbDist (markovNpgAgentStep τ η γ barA π i s) :=
  (isPosProbDist_markovNpgAgentStep τ η γ barA hπ).isProbDist

/-- When $\gamma = 0$ and the marginalized advantage function $\bar{A}_i(s, a_i)$ at state $s$
coincides with the static marginalized reward $\bar{r}_i(a_i)$ of a strategic game $G$, the
Markov-game NPG update reduces to the static-game NPG update `G.npgAgentStep τ η`. -/
theorem markovNpgAgentStep_zero_gamma_eq_npgAgentStep {S : Type*} {n : ℕ}
    {A : Fin n → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (G : StrategicGame n A) (τ η : ℝ)
    (barA : ∀ i : Fin n, S → A i → ℝ) (π : ∀ i : Fin n, S → A i → ℝ)
    (i : Fin n) (s : S)
    (hbarA : ∀ a_i : A i, barA i s a_i = G.marginalReward i (fun j ↦ π j s) a_i) :
    markovNpgAgentStep τ η 0 barA π i s = G.npgAgentStep τ η (fun j ↦ π j s) i := by
  ext a_i
  simp only [markovNpgAgentStep_def, npgAgentStep_def, sub_zero, div_one, hbarA]

/-- State space $|\mathcal{S}| = 5$ of the synthetic Markov game benchmark. -/
abbrev MarkovSynState : Type := Fin 5

/-- Action spaces $|\mathcal{A}_1| = |\mathcal{A}_2| = |\mathcal{A}_3| = 5$ of the 3-agent
synthetic Markov game benchmark. -/
abbrev MarkovSynAction : Fin 3 → Type := fun _ ↦ Fin 5

theorem card_markovSynState : Fintype.card MarkovSynState = 5 := by rfl

theorem sum_card_markovSynAction :
    ∑ i : Fin 3, Fintype.card (MarkovSynAction i) = 15 := by decide

end Papers.arxiv_2405_02769
