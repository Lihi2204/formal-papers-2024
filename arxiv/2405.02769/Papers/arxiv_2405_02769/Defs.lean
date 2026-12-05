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

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.Optimization.GameTheory.Basic
public import PaperLib.Optimization.GameTheory.NashEquilibrium
public import PaperLib.Optimization.GameTheory.RegularizedMatrixGame
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic

/-!
# Problem Formulation Definitions for Entropy-Regularized Multi-Agent Games

This module defines the multi-agent tabular strategic game model, decentralized policies,
expected and marginalized rewards, Nash equilibrium, Shannon entropy, entropy-regularized
rewards, Quantal Response Equilibrium (QRE), and Boltzmann best-response policies from Section II
of *Linear Convergence of Independent Natural Policy Gradient in Games with Entropy Regularization*
(`arXiv:2405.02769v1`), stated directly on canonical `Mathlib` and `PaperLib` carriers under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2405.02769».IsPosProbDist`, `isProbDist_iff_isSimplexWeightOn`,
  `Papers.«arxiv-2405.02769».IsProportionalExp`:
  strictly positive probability distributions on top of `ProbabilityTheory.IsProbDist` (bridged to
  `Finset.IsSimplexWeightOn` via `isProbDist_iff_isSimplexWeightOn`) and exponential
  proportionality $\pi(a) \propto \exp(\theta(a))$ bridged to `Finset.softmax`.
* `Papers.«arxiv-2405.02769».StrategicGame`, `Papers.«arxiv-2405.02769».IsJointPolicy`,
  `Papers.«arxiv-2405.02769».IsPosJointPolicy`, `Papers.«arxiv-2405.02769».jointDist`:
  $n$-agent tabular strategic games $\mathcal{G} = (n, \mathcal{A}, \{r_i\}_{i \in [n]})$ with
  rewards $r_i : \mathcal{A} \to [0, 1]$ and decentralized product policies.
* `Papers.«arxiv-2405.02769».StrategicGame.expectedReward`,
  `Papers.«arxiv-2405.02769».StrategicGame.marginalReward`: expected reward via
  `GameTheory.multilinearPayoff` and marginalized reward $\bar{r}_i(a_i)$.
* `Papers.«arxiv-2405.02769».StrategicGame.IsNashEquilibrium`,
  `Papers.«arxiv-2405.02769».StrategicGame.exists_isNashEquilibrium`: mixed Nash equilibrium via
  `GameTheory.IsNashEquilibriumOn` and Nash's existence theorem via
  `GameTheory.exists_isMixedNashEquilibrium`.
* `Papers.«arxiv-2405.02769».shannonEntropy`, `Papers.«arxiv-2405.02769».StrategicGame.regReward`,
  `Papers.«arxiv-2405.02769».StrategicGame.IsQRE`,
  `Papers.«arxiv-2405.02769».StrategicGame.qreBestResponse`: Shannon entropy via `Real.negMulLog`,
  entropy-regularized rewards, Quantal Response Equilibrium via `GameTheory.IsNashEquilibriumOn`,
  and Boltzmann best-response policies via `Finset.softmax`.

## Source correspondence

* Section II (lines 163–187): `StrategicGame`, `IsJointPolicy`, `jointDist`, `expectedReward`,
  `marginalReward`.
* Section II.A, Definition 2.1 (lines 192–203): `StrategicGame.IsNashEquilibrium`,
  `StrategicGame.exists_isNashEquilibrium`.
* Section II.B, Definition 2.2 (`def_QRE`, lines 204–223): `shannonEntropy`,
  `StrategicGame.regReward`, `StrategicGame.IsQRE`, `StrategicGame.qreBestResponse`.
-/

public section

namespace Papers.arxiv_2405_02769

open ProbabilityTheory GameTheory

/-! ### Strictly Positive Probability Distributions and Softmax Proportionality -/

/-- A function $p : \alpha \to \mathbb{R}$ belongs to the relative interior of the probability
simplex $\Delta(\alpha)$ when it is a `ProbabilityTheory.IsProbDist` with strictly positive
entries. -/
def IsPosProbDist {α : Type*} [Fintype α] (p : α → ℝ) : Prop :=
  ProbabilityTheory.IsProbDist p ∧ ∀ a, 0 < p a

theorem isPosProbDist_def {α : Type*} [Fintype α] (p : α → ℝ) :
    IsPosProbDist p = (ProbabilityTheory.IsProbDist p ∧ ∀ a, 0 < p a) := by rfl

@[simp, grind =] theorem isPosProbDist_iff {α : Type*} [Fintype α] {p : α → ℝ} :
    IsPosProbDist p ↔ (∀ a, 0 < p a) ∧ ∑ a : α, p a = 1 := by
  constructor
  · rintro ⟨hp, hpos⟩; exact ⟨hpos, hp.sum_eq_one⟩
  · rintro ⟨hpos, hsum⟩; exact ⟨⟨fun a ↦ (hpos a).le, hsum⟩, hpos⟩

theorem IsPosProbDist.isProbDist {α : Type*} [Fintype α] {p : α → ℝ} (hp : IsPosProbDist p) :
    ProbabilityTheory.IsProbDist p := hp.1

theorem IsPosProbDist.pos {α : Type*} [Fintype α] {p : α → ℝ} (hp : IsPosProbDist p) (a : α) :
    0 < p a := hp.2 a

theorem IsPosProbDist.nonneg {α : Type*} [Fintype α] {p : α → ℝ} (hp : IsPosProbDist p) (a : α) :
    0 ≤ p a := (hp.2 a).le

theorem IsPosProbDist.sum_eq_one {α : Type*} [Fintype α] {p : α → ℝ} (hp : IsPosProbDist p) :
    ∑ a : α, p a = 1 := hp.1.sum_eq_one

theorem IsPosProbDist.le_one {α : Type*} [Fintype α] {p : α → ℝ} (hp : IsPosProbDist p) (a : α) :
    p a ≤ 1 := hp.1.le_one a

theorem isPosProbDist_uniform {α : Type*} [Fintype α] [Nonempty α] :
    IsPosProbDist (fun _ : α ↦ (Fintype.card α : ℝ)⁻¹) :=
  ⟨GameTheory.isProbDist_uniform, fun _ ↦ inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)⟩

theorem isPosProbDist_softmax {α : Type*} [Fintype α] [Nonempty α] (θ : α → ℝ) :
    IsPosProbDist ((Finset.univ : Finset α).softmax θ) :=
  isPosProbDist_iff.mpr
    ⟨fun a ↦ Finset.softmax_pos Finset.univ_nonempty θ a,
      Finset.sum_softmax Finset.univ_nonempty θ⟩

theorem isProbDist_softmax {α : Type*} [Fintype α] [Nonempty α] (θ : α → ℝ) :
    ProbabilityTheory.IsProbDist ((Finset.univ : Finset α).softmax θ) :=
  (isPosProbDist_softmax θ).isProbDist

/-- Equivalence between `ProbabilityTheory.IsProbDist p` and `Finset.univ.IsSimplexWeightOn p`. -/
theorem isProbDist_iff_isSimplexWeightOn {α : Type*} [Fintype α] {p : α → ℝ} :
    ProbabilityTheory.IsProbDist p ↔ (Finset.univ : Finset α).IsSimplexWeightOn p := by
  simp [ProbabilityTheory.isProbDist_iff, Finset.isSimplexWeightOn_iff]

/-- The proportionality relation $\pi(a) \propto \exp(\theta(a))$, meaning that there exists a
strictly positive normalizing constant $c > 0$ such that $\pi(a) = c \exp(\theta(a))$ for all
$a \in \alpha$. -/
def IsProportionalExp {α : Type*} (π θ : α → ℝ) : Prop :=
  ∃ c > 0, ∀ a, π a = c * Real.exp (θ a)

theorem isProportionalExp_def {α : Type*} (π θ : α → ℝ) :
    IsProportionalExp π θ = (∃ c > 0, ∀ a, π a = c * Real.exp (θ a)) := by rfl

@[simp, grind =] theorem isProportionalExp_iff {α : Type*} {π θ : α → ℝ} :
    IsProportionalExp π θ ↔ ∃ c > 0, ∀ a, π a = c * Real.exp (θ a) := Iff.rfl

theorem isProportionalExp_softmax {α : Type*} [Fintype α] [Nonempty α] (θ : α → ℝ) :
    IsProportionalExp ((Finset.univ : Finset α).softmax θ) θ := by
  refine ⟨(∑ b : α, Real.exp (θ b))⁻¹, inv_pos.mpr (Finset.sum_exp_pos Finset.univ_nonempty θ),
    fun a ↦ ?_⟩
  rw [Finset.softmax_apply, div_eq_inv_mul]

theorem eq_softmax_of_isProbDist_of_isProportionalExp {α : Type*} [Fintype α] {π θ : α → ℝ}
    (hπ : ProbabilityTheory.IsProbDist π) (h : IsProportionalExp π θ) :
    π = (Finset.univ : Finset α).softmax θ := by
  rcases h with ⟨c, _, hc⟩
  have hsum : c * ∑ b : α, Real.exp (θ b) = 1 := by
    rw [Finset.mul_sum, ← hπ.sum_eq_one]
    exact Finset.sum_congr rfl fun b _ ↦ (hc b).symm
  have hZ : ∑ b : α, Real.exp (θ b) ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hsum; exact zero_ne_one hsum
  ext a
  rw [hc a, Finset.softmax_apply, eq_div_iff hZ, mul_right_comm, hsum, one_mul]

theorem isProbDist_and_isProportionalExp_iff_eq_softmax {α : Type*} [Fintype α] [Nonempty α]
    {π θ : α → ℝ} :
    ProbabilityTheory.IsProbDist π ∧ IsProportionalExp π θ ↔
      π = (Finset.univ : Finset α).softmax θ := by
  refine ⟨fun ⟨hπ, h⟩ ↦ eq_softmax_of_isProbDist_of_isProportionalExp hπ h, ?_⟩
  rintro rfl
  exact ⟨isProbDist_softmax θ, isProportionalExp_softmax θ⟩

/-! ### Multi-Agent Tabular Strategic Games, Decentralized Policies, and Rewards -/

/-- A multi-agent tabular strategic game $\mathcal{G} = (n, \mathcal{A}, \{r_i\}_{i \in [n]})$
with $n$ agents, finite nonempty individual action spaces $\mathcal{A}_i$, and individual reward
functions $r_i : \mathcal{A}_1 \times \dots \times \mathcal{A}_n \to [0, 1]$. -/
structure StrategicGame (n : ℕ) (A : Fin n → Type*)
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] where
  /-- Individual reward function $r_i : \mathcal{A} \to [0, 1]$ for agent $i$. -/
  reward : Fin n → (∀ i, A i) → ℝ
  /-- Every agent's reward is non-negative. -/
  reward_nonneg : ∀ i a, 0 ≤ reward i a
  /-- Every agent's reward is bounded above by $1$. -/
  reward_le_one : ∀ i a, reward i a ≤ 1

/-- A decentralized joint policy $\pi = (\pi_1, \dots, \pi_n) \in \prod_{i=1}^n \Delta(A_i)$
assigning a `ProbabilityTheory.IsProbDist` to each agent's action space. -/
def IsJointPolicy {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    (π : ∀ i, A i → ℝ) : Prop :=
  ∀ i, ProbabilityTheory.IsProbDist (π i)

@[simp, grind =] theorem isJointPolicy_iff {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    (π : ∀ i, A i → ℝ) : IsJointPolicy π ↔ ∀ i, ProbabilityTheory.IsProbDist (π i) := Iff.rfl

theorem IsJointPolicy.apply {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    {π : ∀ i, A i → ℝ} (hπ : IsJointPolicy π) (i : Fin n) :
    ProbabilityTheory.IsProbDist (π i) := hπ i

/-- A strictly positive decentralized joint policy with $\pi_i(a_i) > 0$ for all $i$ and $a_i$. -/
def IsPosJointPolicy {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    (π : ∀ i, A i → ℝ) : Prop :=
  ∀ i, IsPosProbDist (π i)

@[simp, grind =] theorem isPosJointPolicy_iff {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    (π : ∀ i, A i → ℝ) : IsPosJointPolicy π ↔ ∀ i, IsPosProbDist (π i) := Iff.rfl

theorem IsPosJointPolicy.apply {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    {π : ∀ i, A i → ℝ} (hπ : IsPosJointPolicy π) (i : Fin n) : IsPosProbDist (π i) := hπ i

theorem IsPosJointPolicy.isJointPolicy {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    {π : ∀ i, A i → ℝ} (hπ : IsPosJointPolicy π) : IsJointPolicy π :=
  fun i ↦ (hπ i).isProbDist

theorem IsJointPolicy.update {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    {π : ∀ i, A i → ℝ} (hπ : IsJointPolicy π) (i : Fin n) {π_i' : A i → ℝ}
    (hπ_i' : ProbabilityTheory.IsProbDist π_i') : IsJointPolicy (Function.update π i π_i') := by
  intro j; by_cases hj : j = i
  · subst hj; simpa using hπ_i'
  · simpa [Function.update_of_ne hj] using hπ j

theorem IsPosJointPolicy.update {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    {π : ∀ i, A i → ℝ} (hπ : IsPosJointPolicy π) (i : Fin n) {π_i' : A i → ℝ}
    (hπ_i' : IsPosProbDist π_i') : IsPosJointPolicy (Function.update π i π_i') := by
  intro j; by_cases hj : j = i
  · subst hj; simpa using hπ_i'
  · simpa [Function.update_of_ne hj] using hπ j

/-- The induced product distribution $\pi(\boldsymbol{a}) = \prod_{i=1}^n \pi_i(a_i)$ of a
decentralized multi-agent policy on the joint action space $\mathcal{A} = \prod_{i=1}^n A_i$. -/
def jointDist {n : ℕ} {A : Fin n → Type*} (π : ∀ i, A i → ℝ) (a : ∀ i, A i) : ℝ :=
  ∏ i : Fin n, π i (a i)

theorem jointDist_def {n : ℕ} {A : Fin n → Type*} (π : ∀ i, A i → ℝ) (a : ∀ i, A i) :
    jointDist π a = ∏ i : Fin n, π i (a i) := by rfl

theorem sum_jointDist_eq_prod_sum {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    (π : ∀ i, A i → ℝ) :
    ∑ a : ∀ i, A i, jointDist π a = ∏ i : Fin n, ∑ a_i : A i, π i a_i :=
  (Fintype.prod_sum π).symm

theorem jointDist_nonneg {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    {π : ∀ i, A i → ℝ} (hπ : IsJointPolicy π) (a : ∀ i, A i) : 0 ≤ jointDist π a :=
  Finset.prod_nonneg fun i _ ↦ (hπ i).nonneg (a i)

theorem sum_jointDist {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    {π : ∀ i, A i → ℝ} (hπ : IsJointPolicy π) : ∑ a : ∀ i, A i, jointDist π a = 1 := by
  rw [sum_jointDist_eq_prod_sum]; exact Finset.prod_eq_one fun i _ ↦ (hπ i).sum_eq_one

theorem isProbDist_jointDist {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    {π : ∀ i, A i → ℝ} (hπ : IsJointPolicy π) : ProbabilityTheory.IsProbDist (jointDist π) :=
  ⟨jointDist_nonneg hπ, sum_jointDist hπ⟩

theorem jointDist_update_eq_mul_prod_erase {n : ℕ} {A : Fin n → Type*}
    (π : ∀ j, A j → ℝ) (i : Fin n) (p : A i → ℝ) (a : ∀ j, A j) :
    jointDist (Function.update π i p) a =
      p (a i) * ∏ j ∈ Finset.univ.erase i, π j (a j) := by
  rw [jointDist_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- Expected reward $r_i(\pi) = \mathbb{E}_{\boldsymbol{a} \sim \pi}[r_i(\boldsymbol{a})]$ of
agent $i$ under joint policy $\pi$, defined directly via `GameTheory.multilinearPayoff`. -/
noncomputable def StrategicGame.expectedReward {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (G : StrategicGame n A) (i : Fin n) (π : ∀ j, A j → ℝ) : ℝ :=
  GameTheory.multilinearPayoff G.reward i π

theorem expectedReward_def {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (G : StrategicGame n A) (i : Fin n) (π : ∀ j, A j → ℝ) :
    G.expectedReward i π = GameTheory.multilinearPayoff G.reward i π := by rfl

theorem expectedReward_eq_sum {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (G : StrategicGame n A) (i : Fin n) (π : ∀ j, A j → ℝ) :
    G.expectedReward i π = ∑ a : ∀ j, A j, jointDist π a * G.reward i a := by
  rw [expectedReward_def, GameTheory.multilinearPayoff_apply]; rfl

theorem expectedReward_nonneg {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (G : StrategicGame n A) (i : Fin n) {π : ∀ j, A j → ℝ}
    (hπ : IsJointPolicy π) : 0 ≤ G.expectedReward i π := by
  rw [expectedReward_eq_sum]
  exact Finset.sum_nonneg fun a _ ↦ mul_nonneg (jointDist_nonneg hπ a) (G.reward_nonneg i a)

theorem expectedReward_le_one {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (G : StrategicGame n A) (i : Fin n) {π : ∀ j, A j → ℝ}
    (hπ : IsJointPolicy π) : G.expectedReward i π ≤ 1 := by
  rw [expectedReward_eq_sum]
  calc
    ∑ a : ∀ j, A j, jointDist π a * G.reward i a ≤ ∑ a : ∀ j, A j, jointDist π a * 1 :=
      Finset.sum_le_sum fun a _ ↦
        mul_le_mul_of_nonneg_left (G.reward_le_one i a) (jointDist_nonneg hπ a)
    _ = 1 := by simp [sum_jointDist hπ]

theorem abs_expectedReward_sub_le {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (G : StrategicGame n A) (i : Fin n) (π₁ π₂ : ∀ j, A j → ℝ) :
    |G.expectedReward i π₁ - G.expectedReward i π₂| ≤
      GameTheory.l1NormVec (jointDist π₁ - jointDist π₂) := by
  have hdiff : G.expectedReward i π₁ - G.expectedReward i π₂ =
      ∑ a : ∀ j, A j, (jointDist π₁ a - jointDist π₂ a) * G.reward i a := by
    rw [expectedReward_eq_sum, expectedReward_eq_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  rw [hdiff]
  calc
    |∑ a : ∀ j, A j, (jointDist π₁ a - jointDist π₂ a) * G.reward i a| ≤
        ∑ a : ∀ j, A j, |(jointDist π₁ a - jointDist π₂ a) * G.reward i a| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a : ∀ j, A j, |jointDist π₁ a - jointDist π₂ a| * |G.reward i a| := by
      simp only [abs_mul]
    _ ≤ ∑ a : ∀ j, A j, |jointDist π₁ a - jointDist π₂ a| * 1 := by
      refine Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [abs_of_nonneg (G.reward_nonneg i a)]; exact G.reward_le_one i a
    _ = GameTheory.l1NormVec (jointDist π₁ - jointDist π₂) := by
      simp [GameTheory.l1NormVec_apply]

/-- Marginalized reward $\bar{r}_i(a_i) = \mathbb{E}_{a_{-i} \sim \pi_{-i}}[r_i(a_i, a_{-i})]$
of agent $i$ with respect to the opponent policy profile $\pi_{-i}$, expressed as the expected
reward under the pure strategy `Pi.single a_i 1`. -/
noncomputable def StrategicGame.marginalReward {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (G : StrategicGame n A) (i : Fin n) (π : ∀ j, A j → ℝ)
    (a_i : A i) : ℝ := by
  classical exact G.expectedReward i (Function.update π i (Pi.single a_i 1))

theorem marginalReward_eq_expectedReward_single {n : ℕ} {A : Fin n → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (G : StrategicGame n A) (i : Fin n)
    [DecidableEq (A i)] (π : ∀ j, A j → ℝ) (a_i : A i) :
    G.marginalReward i π a_i = G.expectedReward i (Function.update π i (Pi.single a_i 1)) := by
  unfold StrategicGame.marginalReward
  congr 1; ext j b
  by_cases hj : j = i
  · subst hj; simp [Pi.single_apply]
  · simp [Function.update_of_ne hj]

theorem marginalReward_eq_sum_filter {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (G : StrategicGame n A) (i : Fin n) [DecidableEq (A i)]
    (π : ∀ j, A j → ℝ) (a_i : A i) :
    G.marginalReward i π a_i =
      ∑ a ∈ Finset.univ.filter (fun a : ∀ j, A j ↦ a i = a_i),
        (∏ j ∈ Finset.univ.erase i, π j (a j)) * G.reward i a := by
  rw [marginalReward_eq_expectedReward_single, expectedReward_eq_sum,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : ∀ j, A j ↦ a i = a_i)]
  have h1 : ∑ a ∈ Finset.univ.filter (fun a : ∀ j, A j ↦ a i = a_i),
      jointDist (Function.update π i (Pi.single a_i 1)) a * G.reward i a =
      ∑ a ∈ Finset.univ.filter (fun a : ∀ j, A j ↦ a i = a_i),
        (∏ j ∈ Finset.univ.erase i, π j (a j)) * G.reward i a := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    simp [jointDist_update_eq_mul_prod_erase, (Finset.mem_filter.mp ha).2]
  have h2 : ∑ a ∈ Finset.univ.filter (fun a : ∀ j, A j ↦ ¬a i = a_i),
      jointDist (Function.update π i (Pi.single a_i 1)) a * G.reward i a = 0 := by
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    simp [jointDist_update_eq_mul_prod_erase, (Finset.mem_filter.mp ha).2]
  rw [h1, h2, add_zero]

@[simp] theorem marginalReward_update_self {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (G : StrategicGame n A) (i : Fin n) (π : ∀ j, A j → ℝ)
    (π_i' : A i → ℝ) :
    G.marginalReward i (Function.update π i π_i') = G.marginalReward i π := by
  classical
  ext a_i
  rw [marginalReward_eq_expectedReward_single, marginalReward_eq_expectedReward_single,
    Function.update_idem]

theorem marginalReward_nonneg {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (G : StrategicGame n A) (i : Fin n) {π : ∀ j, A j → ℝ}
    (hπ : IsJointPolicy π) (a_i : A i) : 0 ≤ G.marginalReward i π a_i := by
  classical
  rw [marginalReward_eq_expectedReward_single]
  exact expectedReward_nonneg G i (hπ.update i (ProbabilityTheory.isProbDist_pi_single a_i))

theorem marginalReward_le_one {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (G : StrategicGame n A) (i : Fin n) {π : ∀ j, A j → ℝ}
    (hπ : IsJointPolicy π) (a_i : A i) : G.marginalReward i π a_i ≤ 1 := by
  classical
  rw [marginalReward_eq_expectedReward_single]
  exact expectedReward_le_one G i (hπ.update i (ProbabilityTheory.isProbDist_pi_single a_i))

/-- Decomposition of expected reward via the marginalized reward:
$r_i(\pi) = \langle \pi_i, \bar{r}_i(\pi) \rangle =
\sum_{a_i \in A_i} \pi_i(a_i) \bar{r}_i(a_i)$. -/
theorem expectedReward_eq_dotProduct_marginalReward {n : ℕ} {A : Fin n → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (G : StrategicGame n A) (i : Fin n)
    (π : ∀ j, A j → ℝ) :
    G.expectedReward i π = π i ⬝ᵥ G.marginalReward i π := by
  classical
  rw [dotProduct, expectedReward_eq_sum,
    ← Finset.sum_fiberwise_of_maps_to (g := fun a : ∀ j, A j ↦ a i)
      (fun a _ ↦ Finset.mem_univ (a i))]
  refine Finset.sum_congr rfl fun a_i _ ↦ ?_
  rw [marginalReward_eq_sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [← (Finset.mem_filter.mp ha).2, ← mul_assoc, jointDist_def,
    ← Finset.mul_prod_erase Finset.univ (fun j ↦ π j (a j)) (Finset.mem_univ i)]

theorem expectedReward_update_eq_dotProduct_marginalReward {n : ℕ} {A : Fin n → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (G : StrategicGame n A) (i : Fin n)
    (π : ∀ j, A j → ℝ) (π_i' : A i → ℝ) :
    G.expectedReward i (Function.update π i π_i') = π_i' ⬝ᵥ G.marginalReward i π := by
  rw [expectedReward_eq_dotProduct_marginalReward, Function.update_self, marginalReward_update_self]

/-! ### Nash Equilibrium, Shannon Entropy, and Quantal Response Equilibrium -/

/-- A joint policy $\pi^*$ is a Nash equilibrium of $\mathcal{G}$ (Definition 2.1), stated
directly as `GameTheory.IsNashEquilibriumOn` over the product of probability simplices
$\prod_i \{p \in \mathbb{R}^{A_i} \mid \mathrm{IsProbDist}(p)\}$ with payoff
`GameTheory.multilinearPayoff G.reward`. -/
def StrategicGame.IsNashEquilibrium {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (G : StrategicGame n A) (π : ∀ i, A i → ℝ) : Prop :=
  GameTheory.IsNashEquilibriumOn
    (fun i ↦ {p : A i → ℝ | ProbabilityTheory.IsProbDist p})
    (GameTheory.multilinearPayoff G.reward) π

theorem isNashEquilibrium_iff {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (G : StrategicGame n A) (π : ∀ i, A i → ℝ) :
    G.IsNashEquilibrium π ↔
      IsJointPolicy π ∧
        ∀ (i : Fin n) (π_i' : A i → ℝ), ProbabilityTheory.IsProbDist π_i' →
          G.expectedReward i (Function.update π i π_i') ≤ G.expectedReward i π := by rfl

/-- Existence of a mixed-strategy Nash equilibrium in every finite tabular strategic game
$\mathcal{G}$, directly via `GameTheory.exists_isMixedNashEquilibrium`. -/
theorem StrategicGame.exists_isNashEquilibrium {n : ℕ} {A : Fin n → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (G : StrategicGame n A) :
    ∃ π : ∀ i, A i → ℝ, G.IsNashEquilibrium π := by
  obtain ⟨σ, hσ⟩ := GameTheory.exists_isMixedNashEquilibrium G.reward
  refine ⟨fun i ↦ (σ i).weights, ?_⟩
  rw [isNashEquilibrium_iff]
  refine ⟨fun i ↦ ProbabilityTheory.isProbDist_weights (σ i), fun i π_i' hπ_i' ↦ ?_⟩
  obtain ⟨τ, hτ⟩ := ProbabilityTheory.isProbDist_iff_mem_stdSimplex.mp hπ_i'
  have hle := (GameTheory.isMixedNashEquilibrium_iff.mp hσ) i τ
  rw [GameTheory.mixedPayoff_eq_multilinearPayoff, GameTheory.mixedPayoff_eq_multilinearPayoff]
    at hle
  have hupd : (fun j ↦ (⇑(Function.update σ i τ j).weights : A j → ℝ)) =
      Function.update (fun j ↦ (⇑(σ j).weights : A j → ℝ)) i π_i' := by
    ext j a; by_cases hj : j = i
    · subst hj; simpa using congrFun hτ a
    · simp [Function.update_of_ne hj]
  rw [hupd] at hle
  exact hle

/-- The Shannon entropy $\mathcal{H}(p) = -\sum_{a \in \alpha} p(a) \log p(a)$ of a distribution
$p : \alpha \to \mathbb{R}$, expressed via Mathlib's `Real.negMulLog`. -/
noncomputable def shannonEntropy {α : Type*} [Fintype α] (p : α → ℝ) : ℝ :=
  ∑ a : α, Real.negMulLog (p a)

theorem shannonEntropy_def {α : Type*} [Fintype α] (p : α → ℝ) :
    shannonEntropy p = ∑ a : α, Real.negMulLog (p a) := by rfl

theorem shannonEntropy_eq_neg_sum {α : Type*} [Fintype α] (p : α → ℝ) :
    shannonEntropy p = -∑ a : α, p a * Real.log (p a) := by
  simp [shannonEntropy_def, Real.negMulLog]

theorem shannonEntropy_nonneg {α : Type*} [Fintype α] {p : α → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) : 0 ≤ shannonEntropy p := by
  rw [shannonEntropy_def]
  exact Finset.sum_nonneg fun a _ ↦ Real.negMulLog_nonneg (hp.nonneg a) (hp.le_one a)

/-- The entropy-regularized reward objective
$\hat{r}_i(\pi) = r_i(\pi) + \tau \mathcal{H}(\pi_i)$ for agent $i$ with regularization factor
$\tau \in \mathbb{R}$. -/
noncomputable def StrategicGame.regReward {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (G : StrategicGame n A) (τ : ℝ) (i : Fin n)
    (π : ∀ j, A j → ℝ) : ℝ :=
  G.expectedReward i π + τ * shannonEntropy (π i)

theorem regReward_def {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (G : StrategicGame n A) (τ : ℝ) (i : Fin n)
    (π : ∀ j, A j → ℝ) :
    G.regReward τ i π = G.expectedReward i π + τ * shannonEntropy (π i) := by rfl

@[simp] theorem regReward_zero_eq_expectedReward {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (G : StrategicGame n A) (i : Fin n) (π : ∀ j, A j → ℝ) :
    G.regReward 0 i π = G.expectedReward i π := by
  rw [regReward_def, zero_mul, add_zero]

theorem regReward_update_eq {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (G : StrategicGame n A) (τ : ℝ) (i : Fin n)
    (π : ∀ j, A j → ℝ) (π_i' : A i → ℝ) :
    G.regReward τ i (Function.update π i π_i') =
      π_i' ⬝ᵥ G.marginalReward i π + τ * shannonEntropy π_i' := by
  rw [regReward_def, expectedReward_update_eq_dotProduct_marginalReward, Function.update_self]

/-- A joint policy $\pi^*$ is a quantal response equilibrium (QRE, Definition 2.2) with
regularization factor $\tau$, stated directly via `GameTheory.IsNashEquilibriumOn` for the
entropy-regularized payoff `G.regReward τ`. -/
def StrategicGame.IsQRE {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (G : StrategicGame n A) (τ : ℝ) (π : ∀ i, A i → ℝ) : Prop :=
  GameTheory.IsNashEquilibriumOn
    (fun i ↦ {p : A i → ℝ | ProbabilityTheory.IsProbDist p}) (G.regReward τ) π

theorem isQRE_iff {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (G : StrategicGame n A) (τ : ℝ) (π : ∀ i, A i → ℝ) :
    G.IsQRE τ π ↔
      IsJointPolicy π ∧
        ∀ (i : Fin n) (π_i' : A i → ℝ), ProbabilityTheory.IsProbDist π_i' →
          G.regReward τ i (Function.update π i π_i') ≤ G.regReward τ i π := by rfl

@[simp] theorem isQRE_zero_iff_isNashEquilibrium {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (G : StrategicGame n A) (π : ∀ i, A i → ℝ) :
    G.IsQRE 0 π ↔ G.IsNashEquilibrium π := by
  rw [isQRE_iff, isNashEquilibrium_iff]
  simp only [regReward_zero_eq_expectedReward]

/-- The Boltzmann (logit) best-response policy
$\pi_i^*(a_i) = \frac{\exp(\bar{r}_i(a_i)/\tau)}{\sum_{b_i} \exp(\bar{r}_i(b_i)/\tau)}$
for agent $i$ against opponent policy profile $\pi_{-i}$, defined directly via `Finset.softmax`. -/
noncomputable def StrategicGame.qreBestResponse {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (G : StrategicGame n A) (τ : ℝ) (π : ∀ j, A j → ℝ)
    (i : Fin n) : A i → ℝ :=
  (Finset.univ : Finset (A i)).softmax (fun a_i ↦ G.marginalReward i π a_i / τ)

theorem qreBestResponse_def {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (G : StrategicGame n A) (τ : ℝ) (π : ∀ j, A j → ℝ) (i : Fin n) :
    G.qreBestResponse τ π i =
      (Finset.univ : Finset (A i)).softmax (fun a_i ↦ G.marginalReward i π a_i / τ) := by rfl

theorem isPosProbDist_qreBestResponse {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (G : StrategicGame n A) (τ : ℝ) (π : ∀ j, A j → ℝ) (i : Fin n) :
    IsPosProbDist (G.qreBestResponse τ π i) := isPosProbDist_softmax _

theorem isProbDist_qreBestResponse {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (G : StrategicGame n A) (τ : ℝ) (π : ∀ j, A j → ℝ) (i : Fin n) :
    ProbabilityTheory.IsProbDist (G.qreBestResponse τ π i) := isProbDist_softmax _

theorem isProportionalExp_qreBestResponse {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (G : StrategicGame n A) (τ : ℝ) (π : ∀ j, A j → ℝ) (i : Fin n) :
    IsProportionalExp (G.qreBestResponse τ π i) (fun a_i ↦ G.marginalReward i π a_i / τ) :=
  isProportionalExp_softmax _

@[simp] theorem qreBestResponse_update_self {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (G : StrategicGame n A) (τ : ℝ) (π : ∀ j, A j → ℝ)
    (i : Fin n) (π_i' : A i → ℝ) :
    G.qreBestResponse τ (Function.update π i π_i') i = G.qreBestResponse τ π i := by
  rw [qreBestResponse_def, qreBestResponse_def, marginalReward_update_self]

theorem log_qreBestResponse {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (G : StrategicGame n A) (τ : ℝ) (π : ∀ j, A j → ℝ)
    (i : Fin n) (a_i : A i) :
    Real.log (G.qreBestResponse τ π i a_i) =
      G.marginalReward i π a_i / τ -
        (Finset.univ : Finset (A i)).logSumExp (fun b ↦ G.marginalReward i π b / τ) := by
  rw [qreBestResponse_def]
  exact Finset.log_softmax Finset.univ_nonempty (fun b ↦ G.marginalReward i π b / τ) a_i

end Papers.arxiv_2405_02769
