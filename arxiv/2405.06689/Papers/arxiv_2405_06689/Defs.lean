module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikoto Kudo, Youhei Akimoto, "Policy
   Iteration for Two-Player General-Sum Stochastic Stackelberg Games", arXiv:2405.06689 (v1),
   https://arxiv.org/abs/2405.06689v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.MarkovDecisionProcess.Basic
public import PaperLib.Probability.MarkovGame.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import TauCeti.Probability.ProbabilityMassFunction.Finite

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Stochastic Stackelberg Games: Problem Setting and Solution Concepts

Formalization of Section 3 of Kudo and Akimoto,
*Policy Iteration for Two-Player General-Sum Stochastic Stackelberg Games* (`arXiv:2405.06689v1`):

- **Two-player general-sum stochastic Stackelberg games (`StochasticStackelbergGame`)**: finite
  state space `S`, finite leader and follower action spaces `A` and `B`, transition kernel
  `p : S → A → B → PMF S`, reward functions `rA rB : S → A → B → ℝ`, discount factors
  `γA, γB ∈ [0, 1)`, initial state distribution `ρ : PMF S`, and deterministic tie-breaking
  selector `tieBreak` on nonempty subsets of follower actions.
- **Stationary policies and stage marginalizations**: `LeaderPolicy S A`, `FollowerPolicy S B`,
  `DetLeaderPolicy S A`, `DetFollowerPolicy S B`, marginalized rewards `marginalRewardA`,
  `marginalRewardB`, and marginalized transition kernel `marginalTrans`.
- **State value functions**: `followerValue` and `leaderValue`, characterized both as unique
  Bellman fixed points and as infinite-horizon discounted trajectory series via
  `ProbabilityTheory.mgRegPolicyValue`.
- **Follower best responses and Stackelberg equilibrium**: optimal follower value
  `followerOptValue`, best-response action set `bestResponseActions`, best-response policy set
  `bestResponseSet`, tie-broken best response `bestResponseAction` and `bestResponse`,
  leader value under best-response follower `leaderBestResponseValue`, SE value function
  `seValue`, and stationary Stackelberg equilibrium (`IsSSEPolicy`).

## Main declarations

- `Papers.arxiv_2405_06689.StochasticStackelbergGame`,
  `Papers.arxiv_2405_06689.StochasticStackelbergGame.ofLinearOrder`.
- `Papers.arxiv_2405_06689.LeaderPolicy`, `Papers.arxiv_2405_06689.FollowerPolicy`,
  `Papers.arxiv_2405_06689.DetLeaderPolicy`, `Papers.arxiv_2405_06689.DetFollowerPolicy`,
  `Papers.arxiv_2405_06689.ValueFn`.
- `Papers.arxiv_2405_06689.marginalRewardA`, `Papers.arxiv_2405_06689.marginalRewardB`,
  `Papers.arxiv_2405_06689.marginalTrans`.
- `Papers.arxiv_2405_06689.followerValue`, `Papers.arxiv_2405_06689.leaderValue`,
  `Papers.arxiv_2405_06689.followerOptValue`, `Papers.arxiv_2405_06689.bestResponseActions`,
  `Papers.arxiv_2405_06689.bestResponseSet`, `Papers.arxiv_2405_06689.bestResponseAction`,
  `Papers.arxiv_2405_06689.bestResponse`, `Papers.arxiv_2405_06689.leaderBestResponseValue`,
  `Papers.arxiv_2405_06689.seValue`, `Papers.arxiv_2405_06689.IsSSEPolicy`.

## Source correspondence

- `arvix_submission.tex`, Section 3:
  `StochasticStackelbergGame`, `marginalRewardA`, `marginalRewardB`, `marginalTrans`,
  `followerValue`, `leaderValue`, `bestResponseActions`, `bestResponseSet`, `bestResponse`,
  `leaderBestResponseValue`, `seValue`, `IsSSEPolicy`.

## Formalization Notes

None for Section 3. See `README.md#formalization-notes`.
-/

public section
noncomputable section

namespace Papers.arxiv_2405_06689

open scoped BigOperators ENNReal NNReal
open Finset Matrix ProbabilityTheory

/-! ### Game Structure and Policy Spaces -/

/-- A two-player infinite-horizon discounted general-sum stochastic Stackelberg game with finite
state space `S`, leader action space `A`, follower action space `B`, transition kernel `p`,
immediate rewards `rA` and `rB`, discount rates `γA, γB ∈ [0, 1)`, initial distribution `ρ`, and
deterministic tie-breaking selector `tieBreak` on nonempty finite sets of follower actions. -/
@[ext]
structure StochasticStackelbergGame (S A B : Type*) where
  /-- Transition probability kernel $\hat{p}(s' \mid s, a, b)$. -/
  p : S → A → B → PMF S
  /-- Leader immediate reward $\hat{r}_A(s, a, b)$. -/
  rA : S → A → B → ℝ
  /-- Follower immediate reward $\hat{r}_B(s, a, b)$. -/
  rB : S → A → B → ℝ
  /-- Leader discount factor $\gamma_A \in [0, 1)$. -/
  γA : ℝ
  /-- Nonnegativity of $\gamma_A$. -/
  hγA₀ : 0 ≤ γA
  /-- Strict sub-unit bound $\gamma_A < 1$. -/
  hγA₁ : γA < 1
  /-- Follower discount factor $\gamma_B \in [0, 1)$. -/
  γB : ℝ
  /-- Nonnegativity of $\gamma_B$. -/
  hγB₀ : 0 ≤ γB
  /-- Strict sub-unit bound $\gamma_B < 1$. -/
  hγB₁ : γB < 1
  /-- Initial state distribution $\rho \in \Delta(\mathcal{S})$. -/
  ρ : PMF S
  /-- Deterministic tie-breaking rule on nonempty finite subsets of follower actions. -/
  tieBreak : S → {K : Finset B // K.Nonempty} → B
  /-- Soundness of the tie-breaker: the selected action belongs to the candidate subset. -/
  tieBreak_mem : ∀ s K, tieBreak s K ∈ K.1

section OfLinearOrder

variable {S A B : Type*} [LinearOrder B]
  (p : S → A → B → PMF S) (rA rB : S → A → B → ℝ)
  (γA : ℝ) (hγA₀ : 0 ≤ γA) (hγA₁ : γA < 1)
  (γB : ℝ) (hγB₀ : 0 ≤ γB) (hγB₁ : γB < 1) (ρ : PMF S)

/-- Construct a stochastic Stackelberg game using canonical `Finset.min'` deterministic
tie-breaking when the follower action space `B` carries a `LinearOrder`. -/
def StochasticStackelbergGame.ofLinearOrder : StochasticStackelbergGame S A B where
  p := p
  rA := rA
  rB := rB
  γA := γA
  hγA₀ := hγA₀
  hγA₁ := hγA₁
  γB := γB
  hγB₀ := hγB₀
  hγB₁ := hγB₁
  ρ := ρ
  tieBreak := fun _ K ↦ K.1.min' K.2
  tieBreak_mem := fun _ K ↦ Finset.min'_mem K.1 K.2

@[simp]
lemma tieBreak_ofLinearOrder (s : S) (K : {K : Finset B // K.Nonempty}) :
    (StochasticStackelbergGame.ofLinearOrder p rA rB γA hγA₀ hγA₁ γB hγB₀ hγB₁ ρ).tieBreak
      s K = K.1.min' K.2 := (rfl)

@[simp]
lemma p_ofLinearOrder :
    (StochasticStackelbergGame.ofLinearOrder p rA rB γA hγA₀ hγA₁ γB hγB₀ hγB₁ ρ).p = p := (rfl)

@[simp]
lemma rA_ofLinearOrder :
    (StochasticStackelbergGame.ofLinearOrder p rA rB γA hγA₀ hγA₁ γB hγB₀ hγB₁ ρ).rA = rA := (rfl)

@[simp]
lemma rB_ofLinearOrder :
    (StochasticStackelbergGame.ofLinearOrder p rA rB γA hγA₀ hγA₁ γB hγB₀ hγB₁ ρ).rB = rB := (rfl)

@[simp]
lemma γA_ofLinearOrder :
    (StochasticStackelbergGame.ofLinearOrder p rA rB γA hγA₀ hγA₁ γB hγB₀ hγB₁ ρ).γA = γA := (rfl)

@[simp]
lemma γB_ofLinearOrder :
    (StochasticStackelbergGame.ofLinearOrder p rA rB γA hγA₀ hγA₁ γB hγB₀ hγB₁ ρ).γB = γB := (rfl)

@[simp]
lemma ρ_ofLinearOrder :
    (StochasticStackelbergGame.ofLinearOrder p rA rB γA hγA₀ hγA₁ γB hγB₀ hγB₁ ρ).ρ = ρ := (rfl)

end OfLinearOrder

/-- Set $\mathcal{W}_A = \{f : \mathcal{S} \to \Delta(\mathcal{A})\}$ of stationary leader
policies. -/
abbrev LeaderPolicy (S A : Type*) := S → PMF A

/-- Set $\mathcal{W}_B = \{g : \mathcal{S} \to \Delta(\mathcal{B})\}$ of stationary follower
policies. -/
abbrev FollowerPolicy (S B : Type*) := S → PMF B

/-- Set $\mathcal{W}_A^d = \{f : \mathcal{S} \to \mathcal{A}\}$ of deterministic stationary
leader policies. -/
abbrev DetLeaderPolicy (S A : Type*) := S → A

/-- Set $\mathcal{W}_B^d = \{g : \mathcal{S} \to \mathcal{B}\}$ of deterministic stationary
follower policies. -/
abbrev DetFollowerPolicy (S B : Type*) := S → B

/-- Space $\mathcal{F}_{\mathcal{S}} = \{v : \mathcal{S} \to \mathbb{R}\}$ of real-valued state
value functions. -/
abbrev ValueFn (S : Type*) := S → ℝ

/-- Embed a deterministic leader policy into $\mathcal{W}_A$ via Dirac distributions. -/
def detLeaderPolicy {S A : Type*} (f : DetLeaderPolicy S A) : LeaderPolicy S A :=
  fun s ↦ PMF.pure (f s)

lemma detLeaderPolicy_def {S A : Type*} (f : DetLeaderPolicy S A) :
    detLeaderPolicy f = fun s ↦ PMF.pure (f s) := (rfl)

@[simp, grind =]
lemma detLeaderPolicy_apply {S A : Type*} (f : DetLeaderPolicy S A) (s : S) :
    detLeaderPolicy f s = PMF.pure (f s) := (rfl)

/-- Embed a deterministic follower policy into $\mathcal{W}_B$ via Dirac distributions. -/
def detFollowerPolicy {S B : Type*} (g : DetFollowerPolicy S B) : FollowerPolicy S B :=
  fun s ↦ PMF.pure (g s)

lemma detFollowerPolicy_def {S B : Type*} (g : DetFollowerPolicy S B) :
    detFollowerPolicy g = fun s ↦ PMF.pure (g s) := (rfl)

@[simp, grind =]
lemma detFollowerPolicy_apply {S B : Type*} (g : DetFollowerPolicy S B) (s : S) :
    detFollowerPolicy g s = PMF.pure (g s) := (rfl)

lemma detFollowerPolicy_injective {S B : Type*} :
    Function.Injective (detFollowerPolicy (S := S) (B := B)) := by
  classical
  intro g₁ g₂ h
  ext s
  by_contra hne
  have hs := DFunLike.congr_fun (congr_fun h s) (g₁ s)
  simp only [detFollowerPolicy_apply, PMF.pure_apply, ↓reduceIte, hne] at hs
  exact one_ne_zero hs

/-! ### Stage Marginalizations over Leader Action Distributions -/

section Marginalizations

variable {S A B : Type*} (G : StochasticStackelbergGame S A B)

/-- Leader stage reward $r_A(s, f_s, b) = \sum_{a \in \mathcal{A}} f_s(a)\,\hat{r}_A(s, a, b)$
marginalized over a leader action distribution $f_s \in \Delta(\mathcal{A})$. -/
def marginalRewardA [Fintype A] (s : S) (fs : PMF A) (b : B) : ℝ :=
  ∑ a : A, (fs a).toReal * G.rA s a b

lemma marginalRewardA_def [Fintype A] (s : S) (fs : PMF A) (b : B) :
    marginalRewardA G s fs b = ∑ a : A, (fs a).toReal * G.rA s a b := (rfl)

@[simp, grind =]
lemma marginalRewardA_pure [Fintype A] (s : S) (a : A) (b : B) :
    marginalRewardA G s (PMF.pure a) b = G.rA s a b := by
  classical
  simp [marginalRewardA, PMF.pure_apply, apply_ite ENNReal.toReal]

/-- Follower stage reward $r_B(s, f_s, b) = \sum_{a \in \mathcal{A}} f_s(a)\,\hat{r}_B(s, a, b)$
marginalized over a leader action distribution $f_s \in \Delta(\mathcal{A})$. -/
def marginalRewardB [Fintype A] (s : S) (fs : PMF A) (b : B) : ℝ :=
  ∑ a : A, (fs a).toReal * G.rB s a b

lemma marginalRewardB_def [Fintype A] (s : S) (fs : PMF A) (b : B) :
    marginalRewardB G s fs b = ∑ a : A, (fs a).toReal * G.rB s a b := (rfl)

@[simp, grind =]
lemma marginalRewardB_pure [Fintype A] (s : S) (a : A) (b : B) :
    marginalRewardB G s (PMF.pure a) b = G.rB s a b := by
  classical
  simp [marginalRewardB, PMF.pure_apply, apply_ite ENNReal.toReal]

/-- Transition distribution
$p(\cdot \mid s, f_s, b) = \sum_{a \in \mathcal{A}} f_s(a)\,\hat{p}(\cdot \mid s, a, b)$
marginalized over a leader action distribution $f_s \in \Delta(\mathcal{A})$. -/
def marginalTrans (s : S) (fs : PMF A) (b : B) : PMF S :=
  fs.bind (fun a ↦ G.p s a b)

lemma marginalTrans_def (s : S) (fs : PMF A) (b : B) :
    marginalTrans G s fs b = fs.bind (fun a ↦ G.p s a b) := (rfl)

@[simp, grind =]
lemma marginalTrans_pure (s : S) (a : A) (b : B) :
    marginalTrans G s (PMF.pure a) b = G.p s a b :=
  PMF.pure_bind _ _

@[simp, grind =]
lemma marginalTrans_apply_toReal [Fintype A] (s : S) (fs : PMF A) (b : B) (s' : S) :
    ((marginalTrans G s fs b) s').toReal =
      ∑ a : A, (fs a).toReal * (G.p s a b s').toReal := by
  rw [marginalTrans_def, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum (fun a _ ↦ ENNReal.mul_ne_top (fs.apply_ne_top a)
      ((G.p s a b).apply_ne_top s'))]
  exact Finset.sum_congr rfl fun a _ ↦ ENNReal.toReal_mul

lemma abs_marginalRewardA_le [Fintype A] {M : ℝ} (hM : ∀ s a b, |G.rA s a b| ≤ M)
    (s : S) (fs : PMF A) (b : B) :
    |marginalRewardA G s fs b| ≤ M := by
  rw [marginalRewardA_def]
  calc
    |∑ a : A, (fs a).toReal * G.rA s a b|
      ≤ ∑ a : A, |(fs a).toReal * G.rA s a b| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a : A, (fs a).toReal * |G.rA s a b| := Finset.sum_congr rfl fun a _ ↦ by
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ ≤ ∑ a : A, (fs a).toReal * M := Finset.sum_le_sum fun a _ ↦
        mul_le_mul_of_nonneg_left (hM s a b) ENNReal.toReal_nonneg
    _ = M := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

lemma abs_marginalRewardB_le [Fintype A] {M : ℝ} (hM : ∀ s a b, |G.rB s a b| ≤ M)
    (s : S) (fs : PMF A) (b : B) :
    |marginalRewardB G s fs b| ≤ M := by
  rw [marginalRewardB_def]
  calc
    |∑ a : A, (fs a).toReal * G.rB s a b|
      ≤ ∑ a : A, |(fs a).toReal * G.rB s a b| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a : A, (fs a).toReal * |G.rB s a b| := Finset.sum_congr rfl fun a _ ↦ by
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ ≤ ∑ a : A, (fs a).toReal * M := Finset.sum_le_sum fun a _ ↦
        mul_le_mul_of_nonneg_left (hM s a b) ENNReal.toReal_nonneg
    _ = M := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

end Marginalizations

/-! ### State Value Functions and Markov Game Series Equivalence -/

section KernelAndMatrices

variable {S A B : Type*} (G : StochasticStackelbergGame S A B)

/-- Real-valued Markov game transition kernel $(s, a, b, s') \mapsto \hat{p}(s' \mid s, a, b)$. -/
def realKernel : S → A → B → S → ℝ :=
  fun s a b s' ↦ (G.p s a b s').toReal

lemma realKernel_def : realKernel G = fun s a b s' ↦ (G.p s a b s').toReal := (rfl)

@[simp]
lemma realKernel_apply (s : S) (a : A) (b : B) (s' : S) :
    realKernel G s a b s' = (G.p s a b s').toReal := (rfl)

lemma isMarkovGameKernel_realKernel [Fintype S] : IsMarkovGameKernel (realKernel G) := by
  intro a b
  rw [isStochasticMatrix_iff]
  exact ⟨fun _ _ ↦ ENNReal.toReal_nonneg, fun s ↦ by simp [realKernel_apply, PMF.sum_toReal_eq_one]⟩

/-- Row-stochastic matrix representation of a stationary leader policy $f \in \mathcal{W}_A$. -/
def leaderPolicyMatrix (f : LeaderPolicy S A) : Matrix S A ℝ :=
  Matrix.of fun s a ↦ (f s a).toReal

lemma leaderPolicyMatrix_def (f : LeaderPolicy S A) :
    leaderPolicyMatrix f = Matrix.of fun s a ↦ (f s a).toReal := (rfl)

@[simp]
lemma leaderPolicyMatrix_apply (f : LeaderPolicy S A) (s : S) (a : A) :
    leaderPolicyMatrix f s a = (f s a).toReal := (rfl)

lemma isStochasticMatrix_leaderPolicyMatrix [Fintype A] (f : LeaderPolicy S A) :
    IsStochasticMatrix (leaderPolicyMatrix f) := by
  rw [isStochasticMatrix_iff]
  exact ⟨fun _ _ ↦ ENNReal.toReal_nonneg, fun s ↦ by simp [PMF.sum_toReal_eq_one]⟩

/-- Row-stochastic matrix representation of a stationary follower policy $g \in \mathcal{W}_B$. -/
def followerPolicyMatrix (g : FollowerPolicy S B) : Matrix S B ℝ :=
  Matrix.of fun s b ↦ (g s b).toReal

lemma followerPolicyMatrix_def (g : FollowerPolicy S B) :
    followerPolicyMatrix g = Matrix.of fun s b ↦ (g s b).toReal := (rfl)

@[simp]
lemma followerPolicyMatrix_apply (g : FollowerPolicy S B) (s : S) (b : B) :
    followerPolicyMatrix g s b = (g s b).toReal := (rfl)

lemma isStochasticMatrix_followerPolicyMatrix [Fintype B] (g : FollowerPolicy S B) :
    IsStochasticMatrix (followerPolicyMatrix g) := by
  rw [isStochasticMatrix_iff]
  exact ⟨fun _ _ ↦ ENNReal.toReal_nonneg, fun s ↦ by simp [PMF.sum_toReal_eq_one]⟩

end KernelAndMatrices

section StateValueFunctions

variable {S A B : Type*} [Fintype S] [Fintype A] [Fintype B]
  (G : StochasticStackelbergGame S A B)

/-- Follower's state value function $V_B^{fg} \in \mathcal{F}_{\mathcal{S}}$ for stationary
policy pair $(f, g) \in \mathcal{W}_A \times \mathcal{W}_B$. -/
def followerValue (f : LeaderPolicy S A) (g : FollowerPolicy S B) : ValueFn S :=
  randPolicyValue (fun s b ↦ marginalTrans G s (f s) b)
    (fun s b ↦ marginalRewardB G s (f s) b) G.hγB₀ G.hγB₁ g

lemma followerValue_def (f : LeaderPolicy S A) (g : FollowerPolicy S B) :
    followerValue G f g = randPolicyValue (fun s b ↦ marginalTrans G s (f s) b)
      (fun s b ↦ marginalRewardB G s (f s) b) G.hγB₀ G.hγB₁ g := (rfl)

/-- Leader's state value function $V_A^{fg} \in \mathcal{F}_{\mathcal{S}}$ for stationary policy
pair $(f, g) \in \mathcal{W}_A \times \mathcal{W}_B$. -/
def leaderValue (f : LeaderPolicy S A) (g : FollowerPolicy S B) : ValueFn S :=
  randPolicyValue (fun s b ↦ marginalTrans G s (f s) b)
    (fun s b ↦ marginalRewardA G s (f s) b) G.hγA₀ G.hγA₁ g

lemma leaderValue_def (f : LeaderPolicy S A) (g : FollowerPolicy S B) :
    leaderValue G f g = randPolicyValue (fun s b ↦ marginalTrans G s (f s) b)
      (fun s b ↦ marginalRewardA G s (f s) b) G.hγA₀ G.hγA₁ g := (rfl)

/-- Bellman expectation equation for `followerValue`. -/
lemma followerValue_eq_bellman (f : LeaderPolicy S A) (g : FollowerPolicy S B) :
    randPolicyBellmanOp (fun s b ↦ marginalTrans G s (f s) b)
      (fun s b ↦ marginalRewardB G s (f s) b) G.γB g (followerValue G f g) =
      followerValue G f g :=
  randPolicyBellmanOp_randPolicyValue _ _ G.hγB₀ G.hγB₁ g

/-- Pointwise Bellman expectation equation for `followerValue`. -/
lemma followerValue_apply (f : LeaderPolicy S A) (g : FollowerPolicy S B) (s : S) :
    followerValue G f g s =
      ∑ b : B, (g s b).toReal * (marginalRewardB G s (f s) b +
        G.γB * ∑ s' : S, ((marginalTrans G s (f s) b) s').toReal * followerValue G f g s') := by
  have h := congr_fun (followerValue_eq_bellman G f g) s
  rw [randPolicyBellmanOp_apply] at h
  simp_rw [bellmanActionVal_def] at h
  exact h.symm

/-- Bellman expectation equation for `leaderValue`. -/
lemma leaderValue_eq_bellman (f : LeaderPolicy S A) (g : FollowerPolicy S B) :
    randPolicyBellmanOp (fun s b ↦ marginalTrans G s (f s) b)
      (fun s b ↦ marginalRewardA G s (f s) b) G.γA g (leaderValue G f g) =
      leaderValue G f g :=
  randPolicyBellmanOp_randPolicyValue _ _ G.hγA₀ G.hγA₁ g

/-- Pointwise Bellman expectation equation for `leaderValue`. -/
lemma leaderValue_apply (f : LeaderPolicy S A) (g : FollowerPolicy S B) (s : S) :
    leaderValue G f g s =
      ∑ b : B, (g s b).toReal * (marginalRewardA G s (f s) b +
        G.γA * ∑ s' : S, ((marginalTrans G s (f s) b) s').toReal * leaderValue G f g s') := by
  have h := congr_fun (leaderValue_eq_bellman G f g) s
  rw [randPolicyBellmanOp_apply] at h
  simp_rw [bellmanActionVal_def] at h
  exact h.symm

/-- Uniqueness of `leaderValue`: any fixed point of the joint Bellman operator equals
`leaderValue G f g`. -/
lemma leaderValue_unique (f : LeaderPolicy S A) (g : FollowerPolicy S B) {v : ValueFn S}
    (hv : randPolicyBellmanOp (fun s b ↦ marginalTrans G s (f s) b)
      (fun s b ↦ marginalRewardA G s (f s) b) G.γA g v = v) :
    v = leaderValue G f g :=
  randPolicyValue_unique _ _ G.hγA₀ G.hγA₁ g hv

/-- Uniqueness of `followerValue`: any fixed point of the follower Bellman operator equals
`followerValue G f g`. -/
lemma followerValue_unique (f : LeaderPolicy S A) (g : FollowerPolicy S B) {v : ValueFn S}
    (hv : randPolicyBellmanOp (fun s b ↦ marginalTrans G s (f s) b)
      (fun s b ↦ marginalRewardB G s (f s) b) G.γB g v = v) :
    v = followerValue G f g :=
  randPolicyValue_unique _ _ G.hγB₀ G.hγB₁ g hv

/-- Superharmonic verification principle for `leaderValue`. -/
lemma leaderValue_le_of_bellman_le (f : LeaderPolicy S A) (g : FollowerPolicy S B)
    {v : ValueFn S}
    (hv : randPolicyBellmanOp (fun s b ↦ marginalTrans G s (f s) b)
      (fun s b ↦ marginalRewardA G s (f s) b) G.γA g v ≤ v) :
    leaderValue G f g ≤ v :=
  randPolicyValue_le_of_randPolicyBellmanOp_le _ _ G.hγA₀ G.hγA₁ g hv

/-- Subharmonic verification principle for `leaderValue`. -/
lemma le_leaderValue_of_le_bellman (f : LeaderPolicy S A) (g : FollowerPolicy S B)
    {v : ValueFn S}
    (hv : v ≤ randPolicyBellmanOp (fun s b ↦ marginalTrans G s (f s) b)
      (fun s b ↦ marginalRewardA G s (f s) b) G.γA g v) :
    v ≤ leaderValue G f g :=
  le_randPolicyValue_of_le_randPolicyBellmanOp _ _ G.hγA₀ G.hγA₁ g hv

lemma leaderValue_detFollower (f : LeaderPolicy S A) (g : DetFollowerPolicy S B) :
    leaderValue G f (detFollowerPolicy g) =
      policyValue (fun s b ↦ marginalTrans G s (f s) b)
        (fun s b ↦ marginalRewardA G s (f s) b) G.hγA₀ G.hγA₁ g := by
  rw [leaderValue_def, detFollowerPolicy_def, randPolicyValue_pure]

lemma followerValue_detFollower (f : LeaderPolicy S A) (g : DetFollowerPolicy S B) :
    followerValue G f (detFollowerPolicy g) =
      policyValue (fun s b ↦ marginalTrans G s (f s) b)
        (fun s b ↦ marginalRewardB G s (f s) b) G.hγB₀ G.hγB₁ g := by
  rw [followerValue_def, detFollowerPolicy_def, randPolicyValue_pure]

omit [Fintype S] in
private lemma bilinear_reward_sum_eq (r : S → A → B → ℝ)
    (f : LeaderPolicy S A) (g : FollowerPolicy S B) (s : S) :
    ∑ b : B, (g s b).toReal * ∑ a : A, (f s a).toReal * r s a b =
      ∑ a : A, ∑ b : B, (f s a).toReal * (g s b).toReal * r s a b := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ ↦ by ring

private lemma bilinear_trans_sum_eq (γ : ℝ) (v : ValueFn S)
    (f : LeaderPolicy S A) (g : FollowerPolicy S B) (s : S) :
    ∑ b : B, (g s b).toReal * (γ * ∑ s' : S,
      (∑ a : A, (f s a).toReal * (G.p s a b s').toReal) * v s') =
      γ * ∑ s' : S, (∑ a : A, ∑ b : B,
        (f s a).toReal * (g s b).toReal * (G.p s a b s').toReal) * v s' := by
  simp_rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

/-- Exact equivalence between `followerValue` and `mgRegPolicyValue` from
`PaperLib.Probability.MarkovGame.Basic`. -/
lemma followerValue_eq_mgRegPolicyValue [DecidableEq S]
    (f : LeaderPolicy S A) (g : FollowerPolicy S B) :
    followerValue G f g = mgRegPolicyValue (realKernel G) G.rB (fun _ ↦ 0) (fun _ ↦ 0)
      G.γB 0 (leaderPolicyMatrix f) (followerPolicyMatrix g) := by
  symm
  refine followerValue_unique G f g ?_
  ext s
  have hbell := mgRegPolicyValue_bellman_eq (isMarkovGameKernel_realKernel G) G.rB
    (fun _ ↦ 0) (fun _ ↦ 0) G.hγB₀ G.hγB₁ 0
    (isStochasticMatrix_leaderPolicyMatrix f) (isStochasticMatrix_followerPolicyMatrix g) s
  simp only [mgPolicyCost_apply, leaderPolicyMatrix_apply, followerPolicyMatrix_apply,
    mgRegTerm_apply, sub_zero, mul_zero, add_zero, mgPolicyTransitionMatrix_apply,
    realKernel_apply] at hbell
  rw [hbell, randPolicyBellmanOp_apply]
  simp_rw [bellmanActionVal_def, marginalRewardB_def, marginalTrans_apply_toReal, mul_add]
  rw [Finset.sum_add_distrib, bilinear_reward_sum_eq, bilinear_trans_sum_eq]

/-- Exact equivalence between `leaderValue` and `mgRegPolicyValue` from
`PaperLib.Probability.MarkovGame.Basic`. -/
lemma leaderValue_eq_mgRegPolicyValue [DecidableEq S]
    (f : LeaderPolicy S A) (g : FollowerPolicy S B) :
    leaderValue G f g = mgRegPolicyValue (realKernel G) G.rA (fun _ ↦ 0) (fun _ ↦ 0)
      G.γA 0 (leaderPolicyMatrix f) (followerPolicyMatrix g) := by
  symm
  refine leaderValue_unique G f g ?_
  ext s
  have hbell := mgRegPolicyValue_bellman_eq (isMarkovGameKernel_realKernel G) G.rA
    (fun _ ↦ 0) (fun _ ↦ 0) G.hγA₀ G.hγA₁ 0
    (isStochasticMatrix_leaderPolicyMatrix f) (isStochasticMatrix_followerPolicyMatrix g) s
  simp only [mgPolicyCost_apply, leaderPolicyMatrix_apply, followerPolicyMatrix_apply,
    mgRegTerm_apply, sub_zero, mul_zero, add_zero, mgPolicyTransitionMatrix_apply,
    realKernel_apply] at hbell
  rw [hbell, randPolicyBellmanOp_apply]
  simp_rw [bellmanActionVal_def, marginalRewardA_def, marginalTrans_apply_toReal, mul_add]
  rw [Finset.sum_add_distrib, bilinear_reward_sum_eq, bilinear_trans_sum_eq]

/-- Infinite-horizon discounted series representation
$V_A^{fg}(s) = \sum_{t=0}^\infty \gamma_A^t\,\mathbb{E}^{fg}[\hat{r}_A(s_t, a_t, b_t) \mid
s_0 = s]$. -/
theorem leaderValue_eq_tsum [DecidableEq S]
    (f : LeaderPolicy S A) (g : FollowerPolicy S B) (s : S) :
    leaderValue G f g s = ∑' t : ℕ, G.γA ^ t *
      (((mgPolicyTransitionMatrix (realKernel G) (leaderPolicyMatrix f)
        (followerPolicyMatrix g) ^ t) *ᵥ
        mgPolicyCost G.rA (leaderPolicyMatrix f) (followerPolicyMatrix g)) s) := by
  rw [leaderValue_eq_mgRegPolicyValue]
  simpa using mgRegPolicyValue_eq_tsum (isMarkovGameKernel_realKernel G) G.rA
    (fun _ ↦ 0) (fun _ ↦ 0) G.hγA₀ G.hγA₁ 0
    (isStochasticMatrix_leaderPolicyMatrix f) (isStochasticMatrix_followerPolicyMatrix g) s

/-- Infinite-horizon discounted series representation
$V_B^{fg}(s) = \sum_{t=0}^\infty \gamma_B^t\,\mathbb{E}^{fg}[\hat{r}_B(s_t, a_t, b_t) \mid
s_0 = s]$. -/
theorem followerValue_eq_tsum [DecidableEq S]
    (f : LeaderPolicy S A) (g : FollowerPolicy S B) (s : S) :
    followerValue G f g s = ∑' t : ℕ, G.γB ^ t *
      (((mgPolicyTransitionMatrix (realKernel G) (leaderPolicyMatrix f)
        (followerPolicyMatrix g) ^ t) *ᵥ
        mgPolicyCost G.rB (leaderPolicyMatrix f) (followerPolicyMatrix g)) s) := by
  rw [followerValue_eq_mgRegPolicyValue]
  simpa using mgRegPolicyValue_eq_tsum (isMarkovGameKernel_realKernel G) G.rB
    (fun _ ↦ 0) (fun _ ↦ 0) G.hγB₀ G.hγB₁ 0
    (isStochasticMatrix_leaderPolicyMatrix f) (isStochasticMatrix_followerPolicyMatrix g) s

/-- Uniform sup-norm bound on `leaderValue` across all policy pairs $(f, g)$. -/
theorem norm_leaderValue_le (f : LeaderPolicy S A) (g : FollowerPolicy S B) :
    ‖leaderValue G f g‖ ≤
      ‖(fun x : S × A × B ↦ G.rA x.1 x.2.1 x.2.2)‖ / (1 - G.γA) := by
  classical
  rw [leaderValue_eq_mgRegPolicyValue, mgRegPolicyValue_def]
  simp only [zero_smul, add_zero]
  have hx := isStochasticMatrix_leaderPolicyMatrix f
  have hy := isStochasticMatrix_followerPolicyMatrix g
  have hM := isStochasticMatrix_mgPolicyTransitionMatrix (isMarkovGameKernel_realKernel G) hx hy
  have hnorm := norm_one_sub_smul_inv_mulVec_le hM G.hγA₀ G.hγA₁
    (mgPolicyCost G.rA (leaderPolicyMatrix f) (followerPolicyMatrix g))
  refine hnorm.trans (div_le_div_of_nonneg_right ?_ (sub_nonneg.mpr G.hγA₁.le))
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro s
  rw [Real.norm_eq_abs]
  exact abs_mgPolicyCost_le hx hy
    (fun s' a b ↦ norm_le_pi_norm (fun x : S × A × B ↦ G.rA x.1 x.2.1 x.2.2) (s', a, b)) s

/-- Pointwise absolute bound on `leaderValue` across all policy pairs $(f, g)$ and states $s$. -/
theorem abs_leaderValue_le (f : LeaderPolicy S A) (g : FollowerPolicy S B) (s : S) :
    |leaderValue G f g s| ≤
      ‖(fun x : S × A × B ↦ G.rA x.1 x.2.1 x.2.2)‖ / (1 - G.γA) :=
  (Real.norm_eq_abs _ ▸ norm_le_pi_norm (leaderValue G f g) s).trans
    (norm_leaderValue_le G f g)

end StateValueFunctions

/-! ### Follower Best Responses, SE Value Function, and SSE Policies -/

section StackelbergEquilibrium

variable {S A B : Type*} [Fintype S] [Fintype A] [Fintype B] [Nonempty B]
  (G : StochasticStackelbergGame S A B)

/-- Optimal follower state value function $V_B^*(f) = \max_{g \in \mathcal{W}_B} V_B^{fg}$ for
a fixed stationary leader policy $f \in \mathcal{W}_A$. -/
def followerOptValue (f : LeaderPolicy S A) : ValueFn S :=
  optValue (fun s b ↦ marginalTrans G s (f s) b)
    (fun s b ↦ marginalRewardB G s (f s) b) G.hγB₀ G.hγB₁

lemma followerOptValue_def (f : LeaderPolicy S A) :
    followerOptValue G f = optValue (fun s b ↦ marginalTrans G s (f s) b)
      (fun s b ↦ marginalRewardB G s (f s) b) G.hγB₀ G.hγB₁ := (rfl)

/-- Bellman optimality equation for `followerOptValue`. -/
lemma followerOptValue_eq_bellman (f : LeaderPolicy S A) :
    optBellmanOp (fun s b ↦ marginalTrans G s (f s) b)
      (fun s b ↦ marginalRewardB G s (f s) b) G.γB (followerOptValue G f) =
      followerOptValue G f :=
  optBellmanOp_optValue _ _ G.hγB₀ G.hγB₁

/-- Uniqueness of `followerOptValue` as a fixed point of the follower's optimal Bellman
operator. -/
lemma followerOptValue_unique (f : LeaderPolicy S A) {v : ValueFn S}
    (hv : optBellmanOp (fun s b ↦ marginalTrans G s (f s) b)
      (fun s b ↦ marginalRewardB G s (f s) b) G.γB v = v) :
    v = followerOptValue G f :=
  optValue_unique _ _ G.hγB₀ G.hγB₁ hv

/-- Every follower policy $g \in \mathcal{W}_B$ is dominated coordinatewise by
`followerOptValue`. -/
theorem followerValue_le_followerOptValue (f : LeaderPolicy S A) (g : FollowerPolicy S B) :
    followerValue G f g ≤ followerOptValue G f :=
  randPolicyValue_le_optValue _ _ G.hγB₀ G.hγB₁ g

/-- Follower's one-step action-value under leader policy $f$ evaluated at `followerOptValue`. -/
def followerBestResponseQVal (f : LeaderPolicy S A) (s : S) (b : B) : ℝ :=
  bellmanActionVal (fun s b ↦ marginalTrans G s (f s) b)
    (fun s b ↦ marginalRewardB G s (f s) b) G.γB (followerOptValue G f) s b

lemma followerBestResponseQVal_def (f : LeaderPolicy S A) (s : S) (b : B) :
    followerBestResponseQVal G f s b =
      bellmanActionVal (fun s b ↦ marginalTrans G s (f s) b)
        (fun s b ↦ marginalRewardB G s (f s) b) G.γB (followerOptValue G f) s b := (rfl)

@[simp, grind =]
lemma followerBestResponseQVal_apply (f : LeaderPolicy S A) (s : S) (b : B) :
    followerBestResponseQVal G f s b =
      marginalRewardB G s (f s) b +
        G.γB * ∑ s' : S, ((marginalTrans G s (f s) b) s').toReal *
          followerOptValue G f s' := by
  rw [followerBestResponseQVal_def, bellmanActionVal_def]

/-- Set $R_B^*(s, f) = \argmax_{b \in \mathcal{B}} \{ r_B(s, f(s), b) + \gamma_B
\mathbb{E}_{s'}[V_B^*(f)(s')] \}$ of optimal follower actions at state $s$ against $f$. -/
def bestResponseActions (s : S) (f : LeaderPolicy S A) : Finset B := by
  classical
  exact Finset.univ.filter (fun b ↦
    followerBestResponseQVal G f s b =
      Finset.univ.sup' Finset.univ_nonempty (fun b' ↦ followerBestResponseQVal G f s b'))

@[simp, grind =]
lemma mem_bestResponseActions {s : S} {f : LeaderPolicy S A} {b : B} :
    b ∈ bestResponseActions G s f ↔
      ∀ b' : B, followerBestResponseQVal G f s b' ≤ followerBestResponseQVal G f s b := by
  classical
  rw [bestResponseActions, Finset.mem_filter]
  refine ⟨fun ⟨_, hb⟩ b' ↦ ?_, fun h ↦ ⟨Finset.mem_univ b, le_antisymm ?_ ?_⟩⟩
  · rw [hb]
    exact Finset.le_sup' (fun b' ↦ followerBestResponseQVal G f s b') (Finset.mem_univ b')
  · exact Finset.le_sup' (fun b' ↦ followerBestResponseQVal G f s b') (Finset.mem_univ b)
  · exact Finset.sup'_le Finset.univ_nonempty _ fun b' _ ↦ h b'

/-- Equivalent characterization of `bestResponseActions` in terms of `followerOptValue`. -/
lemma mem_bestResponseActions_iff_eq_optValue {s : S} {f : LeaderPolicy S A} {b : B} :
    b ∈ bestResponseActions G s f ↔
      followerBestResponseQVal G f s b = followerOptValue G f s := by
  have hbell := congr_fun (followerOptValue_eq_bellman G f) s
  rw [optBellmanOp_apply] at hbell
  rw [mem_bestResponseActions]
  refine ⟨fun h ↦ le_antisymm ?_ ?_, fun h b' ↦ ?_⟩
  · rw [← hbell]
    exact Finset.le_sup' _ (Finset.mem_univ b)
  · rw [← hbell]
    exact Finset.sup'_le Finset.univ_nonempty _ fun b' _ ↦ h b'
  · rw [h, ← hbell]
    exact Finset.le_sup' _ (Finset.mem_univ b')

/-- Nonemptiness of $R_B^*(s, f)$ for every state $s$ and leader policy $f$. -/
theorem bestResponseActions_nonempty (s : S) (f : LeaderPolicy S A) :
    (bestResponseActions G s f).Nonempty := by
  classical
  obtain ⟨b, hb, hsup⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun b ↦ followerBestResponseQVal G f s b)
  exact ⟨b, by rw [bestResponseActions, Finset.mem_filter]; exact ⟨hb, hsup.symm⟩⟩

/-- Set $R_B^*(f) = \{g \in \mathcal{W}_B^d \mid g(s) \in R_B^*(s, f)\ \forall s \in \mathcal{S}\}$
of deterministic follower best-response policies against $f \in \mathcal{W}_A$. -/
def bestResponseSet (f : LeaderPolicy S A) : Finset (DetFollowerPolicy S B) := by
  classical
  exact Finset.univ.filter (fun g ↦ ∀ s : S, g s ∈ bestResponseActions G s f)

@[simp, grind =]
lemma mem_bestResponseSet {f : LeaderPolicy S A} {g : DetFollowerPolicy S B} :
    g ∈ bestResponseSet G f ↔ ∀ s : S, g s ∈ bestResponseActions G s f := by
  classical
  simp [bestResponseSet]

/-- Nonemptiness of $R_B^*(f)$ for every stationary leader policy $f \in \mathcal{W}_A$. -/
theorem bestResponseSet_nonempty (f : LeaderPolicy S A) :
    (bestResponseSet G f).Nonempty :=
  ⟨fun s ↦ (bestResponseActions_nonempty G s f).choose,
    (mem_bestResponseSet G).mpr fun s ↦ (bestResponseActions_nonempty G s f).choose_spec⟩

/-- Deterministically tie-broken best-response follower action $R_B^*(s, f) \in \mathcal{B}$
at state $s$ against leader policy $f$. -/
def bestResponseAction (s : S) (f : LeaderPolicy S A) : B :=
  G.tieBreak s ⟨bestResponseActions G s f, bestResponseActions_nonempty G s f⟩

lemma bestResponseAction_def (s : S) (f : LeaderPolicy S A) :
    bestResponseAction G s f =
      G.tieBreak s ⟨bestResponseActions G s f, bestResponseActions_nonempty G s f⟩ := (rfl)

lemma bestResponseAction_mem (s : S) (f : LeaderPolicy S A) :
    bestResponseAction G s f ∈ bestResponseActions G s f :=
  G.tieBreak_mem s ⟨bestResponseActions G s f, bestResponseActions_nonempty G s f⟩

/-- Deterministically tie-broken best-response follower policy $R_B^*(f) \in \mathcal{W}_B^d$
against leader policy $f \in \mathcal{W}_A$. -/
def bestResponse (f : LeaderPolicy S A) : DetFollowerPolicy S B :=
  fun s ↦ bestResponseAction G s f

lemma bestResponse_def (f : LeaderPolicy S A) :
    bestResponse G f = fun s ↦ bestResponseAction G s f := (rfl)

@[simp, grind =]
lemma bestResponse_apply (f : LeaderPolicy S A) (s : S) :
    bestResponse G f s = bestResponseAction G s f := (rfl)

lemma bestResponse_mem (f : LeaderPolicy S A) :
    bestResponse G f ∈ bestResponseSet G f :=
  (mem_bestResponseSet G).mpr fun s ↦ bestResponseAction_mem G s f

/-- Uniqueness under singleton best-response assumption: if $R_B^*(s, f)$ has at most one
element, any best response equals `bestResponse G f`. -/
lemma bestResponse_unique_of_card_le_one {f : LeaderPolicy S A} {g : DetFollowerPolicy S B}
    (hg : g ∈ bestResponseSet G f) (huniq : ∀ s : S, (bestResponseActions G s f).card ≤ 1) :
    g = bestResponse G f := by
  ext s
  rw [mem_bestResponseSet] at hg
  exact Finset.card_le_one_iff.mp (huniq s) (hg s) (bestResponseAction_mem G s f)

/-- Any deterministic policy in $R_B^*(f)$ attains the optimal follower value $V_B^*(f)$. -/
theorem followerValue_eq_followerOptValue_of_mem {f : LeaderPolicy S A}
    {g : DetFollowerPolicy S B} (hg : g ∈ bestResponseSet G f) :
    followerValue G f (detFollowerPolicy g) = followerOptValue G f := by
  rw [followerValue_detFollower, followerOptValue_def]
  refine policyValue_eq_optValue_of_isGreedyPolicy _ _ G.hγB₀ G.hγB₁ ?_
  rw [isGreedyPolicy_iff_forall]
  intro s b
  exact (mem_bestResponseActions G).mp ((mem_bestResponseSet G).mp hg s) b

/-- The tie-broken best-response policy $R_B^*(f)$ attains the optimal follower value
$V_B^{f R_B^*(f)} = \max_{g \in \mathcal{W}_B} V_B^{fg}$. -/
@[simp]
theorem bestResponse_attains_followerOptValue (f : LeaderPolicy S A) :
    followerValue G f (detFollowerPolicy (bestResponse G f)) = followerOptValue G f :=
  followerValue_eq_followerOptValue_of_mem G (bestResponse_mem G f)

/-- Leader's state value function $V_A^{f\dag} := V_A^{f R_B^*(f)}$ under the best-response
follower. -/
def leaderBestResponseValue (f : LeaderPolicy S A) : ValueFn S :=
  leaderValue G f (detFollowerPolicy (bestResponse G f))

lemma leaderBestResponseValue_def (f : LeaderPolicy S A) :
    leaderBestResponseValue G f = leaderValue G f (detFollowerPolicy (bestResponse G f)) := (rfl)

/-- Pointwise Bellman fixed-point equation for $V_A^{f\dag}$. -/
lemma leaderBestResponseValue_apply (f : LeaderPolicy S A) (s : S) :
    leaderBestResponseValue G f s =
      marginalRewardA G s (f s) (bestResponse G f s) +
        G.γA * ∑ s' : S,
          ((marginalTrans G s (f s) (bestResponse G f s)) s').toReal *
            leaderBestResponseValue G f s' := by
  classical
  rw [leaderBestResponseValue_def, leaderValue_apply]
  simp only [detFollowerPolicy_apply, PMF.pure_apply, apply_ite ENNReal.toReal,
    ENNReal.toReal_one, ENNReal.toReal_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Uniqueness of $V_A^{f\dag}$ as a fixed point of the leader's deterministic-follower Bellman
operator under $(f, R_B^*(f))$. -/
lemma leaderBestResponseValue_unique (f : LeaderPolicy S A) {v : ValueFn S}
    (hv : policyBellmanOp (fun s b ↦ marginalTrans G s (f s) b)
      (fun s b ↦ marginalRewardA G s (f s) b) G.γA (bestResponse G f) v = v) :
    v = leaderBestResponseValue G f := by
  rw [leaderBestResponseValue_def, leaderValue_detFollower]
  exact policyValue_unique _ _ G.hγA₀ G.hγA₁ (bestResponse G f) hv

/-- Superharmonic verification principle for $V_A^{f\dag}$. -/
lemma leaderBestResponseValue_le_of_policyBellmanOp_le (f : LeaderPolicy S A) {v : ValueFn S}
    (hv : policyBellmanOp (fun s b ↦ marginalTrans G s (f s) b)
      (fun s b ↦ marginalRewardA G s (f s) b) G.γA (bestResponse G f) v ≤ v) :
    leaderBestResponseValue G f ≤ v := by
  rw [leaderBestResponseValue_def, leaderValue_detFollower]
  exact policyValue_le_of_policyBellmanOp_le _ _ G.hγA₀ G.hγA₁ (bestResponse G f) hv

/-- Subharmonic verification principle for $V_A^{f\dag}$. -/
lemma le_leaderBestResponseValue_of_le_policyBellmanOp (f : LeaderPolicy S A) {v : ValueFn S}
    (hv : v ≤ policyBellmanOp (fun s b ↦ marginalTrans G s (f s) b)
      (fun s b ↦ marginalRewardA G s (f s) b) G.γA (bestResponse G f) v) :
    v ≤ leaderBestResponseValue G f := by
  rw [leaderBestResponseValue_def, leaderValue_detFollower]
  exact le_policyValue_of_le_policyBellmanOp _ _ G.hγA₀ G.hγA₁ (bestResponse G f) hv

/-- Pointwise absolute bound on $V_A^{f\dag}(s)$ across all leader policies $f \in \mathcal{W}_A$.
-/
theorem abs_leaderBestResponseValue_le (f : LeaderPolicy S A) (s : S) :
    |leaderBestResponseValue G f s| ≤
      ‖(fun x : S × A × B ↦ G.rA x.1 x.2.1 x.2.2)‖ / (1 - G.γA) := by
  rw [leaderBestResponseValue_def]
  exact abs_leaderValue_le G f (detFollowerPolicy (bestResponse G f)) s

/-- Upper boundedness of $\{V_A^{f\dag}(s) \mid f \in \mathcal{W}_A\}$ for every state $s$. -/
theorem bddAbove_leaderBestResponseValue_apply (s : S) :
    BddAbove (Set.range (fun f : LeaderPolicy S A ↦ leaderBestResponseValue G f s)) := by
  refine ⟨‖(fun x : S × A × B ↦ G.rA x.1 x.2.1 x.2.2)‖ / (1 - G.γA), ?_⟩
  rintro y ⟨f, rfl⟩
  exact (le_abs_self _).trans (abs_leaderBestResponseValue_le G f s)

/-- SE value function $V_A^*(s) := \sup_{f \in \mathcal{W}_A} V_A^{f\dag}(s)$ (Section 3). -/
def seValue : ValueFn S :=
  fun s ↦ sSup (Set.range (fun f : LeaderPolicy S A ↦ leaderBestResponseValue G f s))

lemma seValue_def :
    seValue G =
      fun s ↦ sSup (Set.range (fun f : LeaderPolicy S A ↦ leaderBestResponseValue G f s)) := (rfl)

@[simp, grind =]
lemma seValue_apply (s : S) :
    seValue G s =
      sSup (Set.range (fun f : LeaderPolicy S A ↦ leaderBestResponseValue G f s)) := (rfl)

/-- Every reachable leader value $V_A^{f\dag}(s)$ is bounded above by the SE value $V_A^*(s)$. -/
theorem leaderBestResponseValue_le_seValue (f : LeaderPolicy S A) (s : S) :
    leaderBestResponseValue G f s ≤ seValue G s := by
  rw [seValue_apply]
  exact le_csSup (bddAbove_leaderBestResponseValue_apply G s) ⟨f, rfl⟩

/-- Stationary Stackelberg Equilibrium (SSE) policy: a stationary leader
policy $f^* \in \mathcal{W}_A$ satisfying $V_A^{f^*\dag}(s) = V_A^*(s)$ for all $s \in \mathcal{S}$.
-/
def IsSSEPolicy (f : LeaderPolicy S A) : Prop :=
  ∀ s : S, leaderBestResponseValue G f s = seValue G s

lemma isSSEPolicy_def (f : LeaderPolicy S A) :
    IsSSEPolicy G f = (∀ s : S, leaderBestResponseValue G f s = seValue G s) := (rfl)

@[simp, grind =]
lemma isSSEPolicy_iff {f : LeaderPolicy S A} :
    IsSSEPolicy G f ↔ ∀ s : S, leaderBestResponseValue G f s = seValue G s := (Iff.rfl)

/-- Universal maximization characterization of `IsSSEPolicy`:
$f^*$ is an SSE policy iff $V_A^{f\dag}(s) \le V_A^{f^*\dag}(s)$ for all $f \in \mathcal{W}_A$
and all $s \in \mathcal{S}$. -/
theorem isSSEPolicy_iff_forall_le [Nonempty A] {fStar : LeaderPolicy S A} :
    IsSSEPolicy G fStar ↔
      ∀ (f : LeaderPolicy S A) (s : S),
        leaderBestResponseValue G f s ≤ leaderBestResponseValue G fStar s := by
  rw [isSSEPolicy_iff]
  refine ⟨fun h f s ↦ (leaderBestResponseValue_le_seValue G f s).trans_eq (h s).symm, fun h s ↦ ?_⟩
  refine le_antisymm (leaderBestResponseValue_le_seValue G fStar s) ?_
  rw [seValue_apply]
  exact csSup_le (Set.range_nonempty _) (by rintro y ⟨f, rfl⟩; exact h f s)

end StackelbergEquilibrium

end Papers.arxiv_2405_06689

end
