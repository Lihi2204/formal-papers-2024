module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddhartha Banerjee, Alankrita Bhatt,
   Christina Lee Yu, "The SMART approach to instance-optimal online learning", arXiv:2402.17720
   (v1), https://arxiv.org/abs/2402.17720v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.OnlineRegret.CoverBinaryPrediction
public import PaperLib.Probability.Decision.OnlineRegret.Hedge
public import PaperLib.Probability.Decision.OnlineRegret.OnlineToBatch
public import PaperLib.Probability.RandomWalk.ReflectionPrinciple.OriginReturns
public import TauCeti.Analysis.Convex.StdSimplex

import Mathlib.Topology.Order.Compact

/-!
# Online Learning Foundations, Instance Optimality, and Follow-the-Leader Regret Traces

This module formalizes the foundational definitions, regret decompositions, canonical carrier
bridges, and binary lead-change identities of Siddhartha Banerjee, Alankrita Bhatt, and
Christina Lee Yu, *The SMART approach to instance-optimal online learning* (`arXiv:2402.17720v1`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2402_17720.prefixLoss`, `Papers.arxiv_2402_17720.optPrefixLoss`,
  `Papers.arxiv_2402_17720.learnerLoss`, `Papers.arxiv_2402_17720.onlineRegret`: cumulative
  prefix loss, hindsight optimal loss, learner loss, and general online regret.
- `Papers.arxiv_2402_17720.IsLeaderRule`, `Papers.arxiv_2402_17720.ftlFromLeader`,
  `Papers.arxiv_2402_17720.IsWCInstanceOptimal`, `Papers.arxiv_2402_17720.ftlTrace`,
  `Papers.arxiv_2402_17720.ftlIntervalTrace`: causal leader selection rules on an admissible
  loss family, Follow-the-Leader policies, worst-case-bound instance optimality, and monotone
  adapted FTL regret traces.
- `Papers.arxiv_2402_17720.onlineRegret_ftlFromLeader_eq_ftlTrace`,
  `Papers.arxiv_2402_17720.onlineRegret_eq_sum_prefixLoss_sub`: exact FTL regret trace
  decomposition and general action-shift regret decomposition.
- `Papers.arxiv_2402_17720.compactLeader`, `Papers.arxiv_2402_17720.finiteLeader`: canonical
  unconditional leader selectors on compact topological and finite action spaces.
- `Papers.arxiv_2402_17720.binaryMajorityLeader`, `Papers.arxiv_2402_17720.binaryFTL`,
  `Papers.arxiv_2402_17720.IsBinaryInstanceOptimal`,
  `Papers.arxiv_2402_17720.binaryLeadChanges`,
  `Papers.arxiv_2402_17720.ftlTrace_binary_eq_half_leadChanges`,
  `Papers.arxiv_2402_17720.binaryPredRegret_binaryFTL_eq_half_leadChanges`: Follow-the-Leader
  for binary prediction, instance optimality against `ProbabilityTheory.coverBinaryPredictor`,
  and exact half-lead-change FTL regret identities.
- `Papers.arxiv_2402_17720.simplexLinearLoss`, `Papers.arxiv_2402_17720.simplexLinearLosses`,
  `Papers.arxiv_2402_17720.pmfToStdSimplex`, `Papers.arxiv_2402_17720.simplexUniformLeader`:
  canonical bridges between expert prediction on `PMF E` (`ProbabilityTheory.externalRegret`) and
  linear losses on `Convexity.StdSimplex ℝ E`.

## Source correspondence

Corresponds to `arXiv:2402.17720v1`:
- `introduction_arxiv.tex`:
  - `\label{eq:regdefn}`: `Papers.arxiv_2402_17720.binaryMajorityLeader`,
    `Papers.arxiv_2402_17720.binaryFTL`.
  - `\label{def:instanceopt_binary}`: `Papers.arxiv_2402_17720.IsBinaryInstanceOptimal`,
    `Papers.arxiv_2402_17720.isBinaryInstanceOptimal_iff`.
  - `\label{eq:RegDefnGeneral}`: `Papers.arxiv_2402_17720.prefixLoss`,
    `Papers.arxiv_2402_17720.optPrefixLoss`, `Papers.arxiv_2402_17720.learnerLoss`,
    `Papers.arxiv_2402_17720.onlineRegret`, `Papers.arxiv_2402_17720.IsLeaderRule`,
    `Papers.arxiv_2402_17720.ftlFromLeader`.
  - `\label{def:instanceopt_wc}`: `Papers.arxiv_2402_17720.IsWCInstanceOptimal`,
    `Papers.arxiv_2402_17720.isWCInstanceOptimal_iff`.
- `twoapprox_arxiv.tex`:
  - `\label{lem:FTLRegret}`, `\label{eq:FTLRegEquality}`:
    `Papers.arxiv_2402_17720.ftlTrace`, `Papers.arxiv_2402_17720.ftlIntervalTrace`,
    `Papers.arxiv_2402_17720.onlineRegret_ftlFromLeader_eq_ftlTrace`,
    `Papers.arxiv_2402_17720.ftlTrace_congr`, `Papers.arxiv_2402_17720.ftlTrace_mono`,
    `Papers.arxiv_2402_17720.ftlTrace_le_onlineRegret`,
    `Papers.arxiv_2402_17720.sum_ftlIntervalTrace_le_onlineRegret`.
  - `\label{cor:BinPred}`: `Papers.arxiv_2402_17720.binaryLeadChanges`,
    `Papers.arxiv_2402_17720.ftlTrace_binary_eq_half_leadChanges`,
    `Papers.arxiv_2402_17720.binaryPredRegret_binaryFTL_eq_half_leadChanges`.
- `appendix_arxiv.tex`:
  - `\label{regret_decomp}`: `Papers.arxiv_2402_17720.onlineRegret_eq_sum_prefixLoss_sub`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators ENNReal NNReal
open Convexity Finset ProbabilityTheory

namespace Papers.arxiv_2402_17720

/-! ### General Online Learning Losses and Regret -/

section GeneralOnlineLearning

variable {A : Type*}

/-- Cumulative loss $\sum_{i < \min(t, n)} \ell_i(a)$ of fixed action $a \in A$ over the first
$t$ rounds of a horizon-$n$ loss sequence $\ell$. -/
def prefixLoss {n : ℕ} (ℓ : Fin n → A → ℝ) (t : ℕ) (a : A) : ℝ :=
  ∑ i : Fin n with i.1 < t, ℓ i a

lemma prefixLoss_def {n : ℕ} (ℓ : Fin n → A → ℝ) (t : ℕ) (a : A) :
    prefixLoss ℓ t a = ∑ i : Fin n with i.1 < t, ℓ i a := by rfl

@[simp, grind =]
lemma prefixLoss_zero {n : ℕ} (ℓ : Fin n → A → ℝ) (a : A) :
    prefixLoss ℓ 0 a = 0 := by
  simp [prefixLoss_def]

lemma prefixLoss_of_ge {n : ℕ} (ℓ : Fin n → A → ℝ) {t : ℕ} (ht : n ≤ t) (a : A) :
    prefixLoss ℓ t a = ∑ i : Fin n, ℓ i a := by
  rw [prefixLoss_def]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext i
  simp [i.2.trans_le ht]

@[simp, grind =]
lemma prefixLoss_self {n : ℕ} (ℓ : Fin n → A → ℝ) (a : A) :
    prefixLoss ℓ n a = ∑ i : Fin n, ℓ i a :=
  prefixLoss_of_ge ℓ le_rfl a

lemma prefixLoss_succ_of_lt {n : ℕ} (ℓ : Fin n → A → ℝ) {t : ℕ} (ht : t < n) (a : A) :
    prefixLoss ℓ (t + 1) a = prefixLoss ℓ t a + ℓ ⟨t, ht⟩ a := by
  simp only [prefixLoss_def]
  have hfilter : ({i : Fin n | i.1 < t + 1} : Finset (Fin n)) =
      insert ⟨t, ht⟩ ({i : Fin n | i.1 < t} : Finset (Fin n)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hfilter, Finset.sum_insert]
  · ring
  · simp

lemma prefixLoss_congr {n : ℕ} {ℓ₁ ℓ₂ : Fin n → A → ℝ} {t : ℕ}
    (h : ∀ i : Fin n, i.1 < t → ℓ₁ i = ℓ₂ i) (a : A) :
    prefixLoss ℓ₁ t a = prefixLoss ℓ₂ t a := by
  simp only [prefixLoss_def]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  exact congrFun (h i hi) a

lemma prefixLoss_nonneg {n : ℕ} {ℓ : Fin n → A → ℝ}
    (hℓ : ∀ i a, 0 ≤ ℓ i a) (t : ℕ) (a : A) :
    0 ≤ prefixLoss ℓ t a :=
  Finset.sum_nonneg fun i _ ↦ hℓ i a

lemma bddBelow_range_prefixLoss {n : ℕ} {ℓ : Fin n → A → ℝ}
    (hℓ : ∀ i a, 0 ≤ ℓ i a) (t : ℕ) :
    BddBelow (Set.range (prefixLoss ℓ t)) :=
  ⟨0, by rintro _ ⟨a, rfl⟩; exact prefixLoss_nonneg hℓ t a⟩

/-- Hindsight optimal prefix loss $\inf_{a \in A} L_t(a)$ up to round $t$. -/
noncomputable def optPrefixLoss {n : ℕ} (ℓ : Fin n → A → ℝ) (t : ℕ) : ℝ :=
  ⨅ a : A, prefixLoss ℓ t a

lemma optPrefixLoss_def {n : ℕ} (ℓ : Fin n → A → ℝ) (t : ℕ) :
    optPrefixLoss ℓ t = ⨅ a : A, prefixLoss ℓ t a := by rfl

@[simp]
lemma optPrefixLoss_zero [Nonempty A] {n : ℕ} (ℓ : Fin n → A → ℝ) :
    optPrefixLoss ℓ 0 = 0 := by
  simp [optPrefixLoss_def]

lemma optPrefixLoss_le {n : ℕ} {ℓ : Fin n → A → ℝ}
    (hℓ : ∀ i a, 0 ≤ ℓ i a) (t : ℕ) (a : A) :
    optPrefixLoss ℓ t ≤ prefixLoss ℓ t a :=
  ciInf_le (bddBelow_range_prefixLoss hℓ t) a

lemma le_optPrefixLoss [Nonempty A] {n : ℕ} {ℓ : Fin n → A → ℝ} {t : ℕ} {B : ℝ}
    (hB : ∀ a : A, B ≤ prefixLoss ℓ t a) :
    B ≤ optPrefixLoss ℓ t :=
  le_ciInf hB

lemma optPrefixLoss_nonneg [Nonempty A] {n : ℕ} {ℓ : Fin n → A → ℝ}
    (hℓ : ∀ i a, 0 ≤ ℓ i a) (t : ℕ) :
    0 ≤ optPrefixLoss ℓ t :=
  le_optPrefixLoss fun a ↦ prefixLoss_nonneg hℓ t a

lemma optPrefixLoss_eq_of_isMin {n : ℕ} {ℓ : Fin n → A → ℝ} {t : ℕ} {a₀ : A}
    (ha₀ : ∀ a : A, prefixLoss ℓ t a₀ ≤ prefixLoss ℓ t a) :
    optPrefixLoss ℓ t = prefixLoss ℓ t a₀ := by
  have : Nonempty A := ⟨a₀⟩
  have hbdd : BddBelow (Set.range (prefixLoss ℓ t)) :=
    ⟨prefixLoss ℓ t a₀, by rintro _ ⟨a, rfl⟩; exact ha₀ a⟩
  exact le_antisymm (ciInf_le hbdd a₀) (le_ciInf ha₀)

/-- Total loss $\sum_{t < n} \ell_t(a_t)$ incurred by an online policy `alg` on $\ell$. -/
def learnerLoss {n : ℕ} (alg : Fin n → (Fin n → A → ℝ) → A) (ℓ : Fin n → A → ℝ) : ℝ :=
  ∑ t : Fin n, ℓ t (alg t ℓ)

lemma learnerLoss_def {n : ℕ} (alg : Fin n → (Fin n → A → ℝ) → A) (ℓ : Fin n → A → ℝ) :
    learnerLoss alg ℓ = ∑ t : Fin n, ℓ t (alg t ℓ) := by rfl

@[simp, grind =]
lemma learnerLoss_zero (alg : Fin 0 → (Fin 0 → A → ℝ) → A) (ℓ : Fin 0 → A → ℝ) :
    learnerLoss alg ℓ = 0 := by
  simp [learnerLoss_def]

/-- General online learning regret $\sum_{t=0}^{n-1} \ell_t(a_t) - \inf_{a \in A} \sum_{t=0}^{n-1}
\ell_t(a)$ over horizon $n$. -/
noncomputable def onlineRegret {n : ℕ}
    (alg : Fin n → (Fin n → A → ℝ) → A) (ℓ : Fin n → A → ℝ) : ℝ :=
  learnerLoss alg ℓ - optPrefixLoss ℓ n

lemma onlineRegret_def {n : ℕ}
    (alg : Fin n → (Fin n → A → ℝ) → A) (ℓ : Fin n → A → ℝ) :
    onlineRegret alg ℓ = learnerLoss alg ℓ - optPrefixLoss ℓ n := by rfl

@[simp]
lemma onlineRegret_zero [Nonempty A]
    (alg : Fin 0 → (Fin 0 → A → ℝ) → A) (ℓ : Fin 0 → A → ℝ) :
    onlineRegret alg ℓ = 0 := by
  simp [onlineRegret_def]

lemma onlineRegret_le_iff [Nonempty A] {n : ℕ} {alg : Fin n → (Fin n → A → ℝ) → A}
    {ℓ : Fin n → A → ℝ} (hℓ : ∀ i a, 0 ≤ ℓ i a) {B : ℝ} :
    onlineRegret alg ℓ ≤ B ↔ ∀ a : A, learnerLoss alg ℓ - prefixLoss ℓ n a ≤ B := by
  rw [onlineRegret_def, sub_le_iff_le_add]
  constructor
  · intro h a
    have ha := optPrefixLoss_le hℓ n a
    linarith
  · intro h
    have hle : ∀ a : A, learnerLoss alg ℓ - B ≤ prefixLoss ℓ n a := fun a ↦ by
      have := h a
      linarith
    have := le_optPrefixLoss hle
    linarith

/-- Worst-case-bound instance optimality on an online learning setting $(A, L)$ with competitive
ratio $\gamma \ge 1$ relative to a reference policy `ftl` and worst-case regret bound $g_n$. -/
def IsWCInstanceOptimal {n : ℕ} (L : Set (A → ℝ))
    (ftl alg : Fin n → (Fin n → A → ℝ) → A) (g_n γ : ℝ) : Prop :=
  1 ≤ γ ∧ ∀ ℓ : Fin n → A → ℝ, (∀ t, ℓ t ∈ L) →
    onlineRegret alg ℓ ≤ γ * min (onlineRegret ftl ℓ) g_n

lemma isWCInstanceOptimal_def {n : ℕ} (L : Set (A → ℝ))
    (ftl alg : Fin n → (Fin n → A → ℝ) → A) (g_n γ : ℝ) :
    IsWCInstanceOptimal L ftl alg g_n γ =
      (1 ≤ γ ∧ ∀ ℓ : Fin n → A → ℝ, (∀ t, ℓ t ∈ L) →
        onlineRegret alg ℓ ≤ γ * min (onlineRegret ftl ℓ) g_n) := by rfl

@[simp]
lemma isWCInstanceOptimal_iff {n : ℕ} {L : Set (A → ℝ)}
    {ftl alg : Fin n → (Fin n → A → ℝ) → A} {g_n γ : ℝ} :
    IsWCInstanceOptimal L ftl alg g_n γ ↔
      1 ≤ γ ∧ ∀ ℓ : Fin n → A → ℝ, (∀ t, ℓ t ∈ L) →
        onlineRegret alg ℓ ≤ γ * min (onlineRegret ftl ℓ) g_n := by rfl

/-! ### Causal Leader Rules, Follow-the-Leader, and Regret Decomposition Lemmas -/

/-- A causal leader selection rule for loss family $L \subseteq \mathbb{R}^A$ assigns to each
prefix length $t \in \mathbb{N}$ and loss sequence $\ell$ an action $a^*_t$ depending only on
$(\ell_i)_{i < t}$ that minimizes $L_t$ whenever every round loss belongs to $L$. -/
def IsLeaderRule {n : ℕ} (L : Set (A → ℝ)) (leader : ℕ → (Fin n → A → ℝ) → A) : Prop :=
  (∀ (t : ℕ) (ℓ₁ ℓ₂ : Fin n → A → ℝ),
    (∀ i : Fin n, i.1 < t → ℓ₁ i = ℓ₂ i) → leader t ℓ₁ = leader t ℓ₂) ∧
  (∀ (t : ℕ) (ℓ : Fin n → A → ℝ),
    (∀ i, ℓ i ∈ L) → ∀ a : A, prefixLoss ℓ t (leader t ℓ) ≤ prefixLoss ℓ t a)

lemma isLeaderRule_def {n : ℕ} (L : Set (A → ℝ)) (leader : ℕ → (Fin n → A → ℝ) → A) :
    IsLeaderRule L leader =
      ((∀ (t : ℕ) (ℓ₁ ℓ₂ : Fin n → A → ℝ),
        (∀ i : Fin n, i.1 < t → ℓ₁ i = ℓ₂ i) → leader t ℓ₁ = leader t ℓ₂) ∧
      (∀ (t : ℕ) (ℓ : Fin n → A → ℝ),
        (∀ i, ℓ i ∈ L) → ∀ a : A, prefixLoss ℓ t (leader t ℓ) ≤ prefixLoss ℓ t a)) := by rfl

/-- Follow-the-Leader policy playing the prefix minimizer $a^*_t$ at 0-indexed round $t$. -/
def ftlFromLeader {n : ℕ} (leader : ℕ → (Fin n → A → ℝ) → A) :
    Fin n → (Fin n → A → ℝ) → A :=
  fun t ℓ ↦ leader t.1 ℓ

lemma ftlFromLeader_def {n : ℕ} (leader : ℕ → (Fin n → A → ℝ) → A) :
    ftlFromLeader leader = fun t ℓ ↦ leader t.1 ℓ := by rfl

@[simp, grind =]
lemma ftlFromLeader_apply {n : ℕ} (leader : ℕ → (Fin n → A → ℝ) → A)
    (t : Fin n) (ℓ : Fin n → A → ℝ) :
    ftlFromLeader leader t ℓ = leader t.1 ℓ := by rfl

/-- Follow-the-Leader induced by a causal leader rule is a causal schedule. -/
theorem isCausalSchedule_ftlFromLeader {n : ℕ} {L : Set (A → ℝ)}
    {leader : ℕ → (Fin n → A → ℝ) → A} (hL : IsLeaderRule L leader) :
    IsCausalSchedule (ftlFromLeader leader) := by
  rw [isCausalSchedule_iff]
  intro t ℓ₁ ℓ₂ h
  exact hL.1 t.1 ℓ₁ ℓ₂ fun s hs ↦ h s hs

/-- Anytime Follow-the-Leader regret trace
$\Sigma^{\mathrm{FTL}}_t = \sum_{i < \min(t, n)} (L_{i+1}(a^*_i) - L_{i+1}(a^*_{i+1}))$. -/
def ftlTrace {n : ℕ} (leader : ℕ → (Fin n → A → ℝ) → A)
    (ℓ : Fin n → A → ℝ) (t : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (min t n),
    (prefixLoss ℓ (i + 1) (leader i ℓ) - prefixLoss ℓ (i + 1) (leader (i + 1) ℓ))

lemma ftlTrace_def {n : ℕ} (leader : ℕ → (Fin n → A → ℝ) → A)
    (ℓ : Fin n → A → ℝ) (t : ℕ) :
    ftlTrace leader ℓ t = ∑ i ∈ Finset.range (min t n),
      (prefixLoss ℓ (i + 1) (leader i ℓ) - prefixLoss ℓ (i + 1) (leader (i + 1) ℓ)) := by rfl

@[simp, grind =]
lemma ftlTrace_zero {n : ℕ} (leader : ℕ → (Fin n → A → ℝ) → A) (ℓ : Fin n → A → ℝ) :
    ftlTrace leader ℓ 0 = 0 := by
  simp [ftlTrace_def]

lemma ftlTrace_of_ge {n : ℕ} (leader : ℕ → (Fin n → A → ℝ) → A)
    (ℓ : Fin n → A → ℝ) {t : ℕ} (ht : n ≤ t) :
    ftlTrace leader ℓ t = ftlTrace leader ℓ n := by
  simp [ftlTrace_def, Nat.min_eq_right ht]

lemma ftlTrace_succ_of_lt {n : ℕ} (leader : ℕ → (Fin n → A → ℝ) → A)
    (ℓ : Fin n → A → ℝ) {t : ℕ} (ht : t < n) :
    ftlTrace leader ℓ (t + 1) = ftlTrace leader ℓ t +
      (prefixLoss ℓ (t + 1) (leader t ℓ) - prefixLoss ℓ (t + 1) (leader (t + 1) ℓ)) := by
  have h1 : min (t + 1) n = t + 1 := Nat.min_eq_left (Nat.succ_le_of_lt ht)
  have h0 : min t n = t := Nat.min_eq_left ht.le
  rw [ftlTrace_def, ftlTrace_def, h1, h0, Finset.sum_range_succ]

/-- Interval Follow-the-Leader regret trace $\Sigma^{\mathrm{FTL}}_{t_1 : t_2}$ summing leader
switch increments over rounds $t_1 \le i < \min(t_2, n)$. -/
def ftlIntervalTrace {n : ℕ} (leader : ℕ → (Fin n → A → ℝ) → A)
    (ℓ : Fin n → A → ℝ) (t₁ t₂ : ℕ) : ℝ :=
  ∑ i ∈ Finset.Ico t₁ (min t₂ n),
    (prefixLoss ℓ (i + 1) (leader i ℓ) - prefixLoss ℓ (i + 1) (leader (i + 1) ℓ))

lemma ftlIntervalTrace_def {n : ℕ} (leader : ℕ → (Fin n → A → ℝ) → A)
    (ℓ : Fin n → A → ℝ) (t₁ t₂ : ℕ) :
    ftlIntervalTrace leader ℓ t₁ t₂ = ∑ i ∈ Finset.Ico t₁ (min t₂ n),
      (prefixLoss ℓ (i + 1) (leader i ℓ) - prefixLoss ℓ (i + 1) (leader (i + 1) ℓ)) := by rfl

@[simp]
lemma ftlIntervalTrace_zero_left {n : ℕ} (leader : ℕ → (Fin n → A → ℝ) → A)
    (ℓ : Fin n → A → ℝ) (t : ℕ) :
    ftlIntervalTrace leader ℓ 0 t = ftlTrace leader ℓ t := by
  simp [ftlIntervalTrace_def, ftlTrace_def]

@[simp]
lemma ftlIntervalTrace_of_le {n : ℕ} (leader : ℕ → (Fin n → A → ℝ) → A)
    (ℓ : Fin n → A → ℝ) {t₁ t₂ : ℕ} (h : t₂ ≤ t₁) :
    ftlIntervalTrace leader ℓ t₁ t₂ = 0 := by
  rw [ftlIntervalTrace_def, Finset.Ico_eq_empty_of_le ((Nat.min_le_left t₂ n).trans h)]
  simp

lemma ftlIntervalTrace_succ_of_lt {n : ℕ} (leader : ℕ → (Fin n → A → ℝ) → A)
    (ℓ : Fin n → A → ℝ) {t₁ t₂ : ℕ} (h₁₂ : t₁ ≤ t₂) (ht₂ : t₂ < n) :
    ftlIntervalTrace leader ℓ t₁ (t₂ + 1) = ftlIntervalTrace leader ℓ t₁ t₂ +
      (prefixLoss ℓ (t₂ + 1) (leader t₂ ℓ) - prefixLoss ℓ (t₂ + 1) (leader (t₂ + 1) ℓ)) := by
  have hm1 : min (t₂ + 1) n = t₂ + 1 := Nat.min_eq_left (Nat.succ_le_of_lt ht₂)
  have hm0 : min t₂ n = t₂ := Nat.min_eq_left ht₂.le
  rw [ftlIntervalTrace_def, ftlIntervalTrace_def, hm1, hm0, Finset.sum_Ico_succ_top h₁₂]

/-- General action-shift telescoping decomposition of online regret: for any action sequence
$(a_0, \dots, a_{n-1})$ extended by a hindsight minimizer $a_n = a^*_n$, total regret equals
$\sum_{i=0}^{n-1} (L_{i+1}(a_i) - L_{i+1}(a_{i+1}))$. -/
theorem onlineRegret_eq_sum_prefixLoss_sub {n : ℕ} (ℓ : Fin n → A → ℝ)
    (aExt : ℕ → A) {a_opt : A}
    (ha_opt : ∀ a : A, prefixLoss ℓ n a_opt ≤ prefixLoss ℓ n a)
    (ha_last : aExt n = a_opt) :
    (∑ t : Fin n, ℓ t (aExt t.1)) - optPrefixLoss ℓ n =
      ∑ i ∈ Finset.range n,
        (prefixLoss ℓ (i + 1) (aExt i) - prefixLoss ℓ (i + 1) (aExt (i + 1))) := by
  rw [optPrefixLoss_eq_of_isMin ha_opt]
  have hsum_fin : (∑ t : Fin n, ℓ t (aExt t.1)) =
      ∑ i ∈ Finset.range n, (prefixLoss ℓ (i + 1) (aExt i) - prefixLoss ℓ i (aExt i)) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦
      prefixLoss ℓ (i + 1) (aExt i) - prefixLoss ℓ i (aExt i))]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [prefixLoss_succ_of_lt ℓ t.2 (aExt t.1)]
    ring
  have htel : ∑ i ∈ Finset.range n,
      (prefixLoss ℓ (i + 1) (aExt (i + 1)) - prefixLoss ℓ i (aExt i)) =
      prefixLoss ℓ n (aExt n) - prefixLoss ℓ 0 (aExt 0) :=
    Finset.sum_range_sub (fun k ↦ prefixLoss ℓ k (aExt k)) n
  rw [hsum_fin, ← ha_last]
  have hzero : prefixLoss ℓ 0 (aExt 0) = 0 := prefixLoss_zero ℓ (aExt 0)
  have hsplit : ∑ i ∈ Finset.range n,
      (prefixLoss ℓ (i + 1) (aExt i) - prefixLoss ℓ i (aExt i)) =
      ∑ i ∈ Finset.range n,
        (prefixLoss ℓ (i + 1) (aExt i) - prefixLoss ℓ (i + 1) (aExt (i + 1))) +
      ∑ i ∈ Finset.range n,
        (prefixLoss ℓ (i + 1) (aExt (i + 1)) - prefixLoss ℓ i (aExt i)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  linarith

/-- Exact Follow-the-Leader regret decomposition:
$\mathrm{Reg}(\mathrm{FTL}, \ell^n) = \sum_{i=0}^{n-1} (L_{i+1}(a^*_i) - L_{i+1}(a^*_{i+1}))$. -/
theorem onlineRegret_ftlFromLeader_eq_ftlTrace {n : ℕ} {L : Set (A → ℝ)}
    {leader : ℕ → (Fin n → A → ℝ) → A} (hL : IsLeaderRule L leader)
    {ℓ : Fin n → A → ℝ} (hℓ : ∀ i, ℓ i ∈ L) :
    onlineRegret (ftlFromLeader leader) ℓ = ftlTrace leader ℓ n := by
  rw [onlineRegret_def, learnerLoss_def, ftlTrace_def, min_self]
  exact onlineRegret_eq_sum_prefixLoss_sub ℓ (fun i ↦ leader i ℓ) (hL.2 n ℓ hℓ) rfl

/-- Adaptedness of the FTL regret trace: $\Sigma^{\mathrm{FTL}}_t$ depends only on losses
strictly before round $t$. -/
theorem ftlTrace_congr {n : ℕ} {L : Set (A → ℝ)}
    {leader : ℕ → (Fin n → A → ℝ) → A} (hL : IsLeaderRule L leader)
    {ℓ₁ ℓ₂ : Fin n → A → ℝ} {t : ℕ}
    (h : ∀ i : Fin n, i.1 < t → ℓ₁ i = ℓ₂ i) :
    ftlTrace leader ℓ₁ t = ftlTrace leader ℓ₂ t := by
  simp only [ftlTrace_def]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  simp only [Finset.mem_range, lt_min_iff] at hi
  have hi1 : ∀ j : Fin n, j.1 < i + 1 → ℓ₁ j = ℓ₂ j := fun j hj ↦ h j (by omega)
  have hi0 : ∀ j : Fin n, j.1 < i → ℓ₁ j = ℓ₂ j := fun j hj ↦ h j (by omega)
  rw [hL.1 i ℓ₁ ℓ₂ hi0, hL.1 (i + 1) ℓ₁ ℓ₂ hi1,
    prefixLoss_congr hi1, prefixLoss_congr hi1]

/-- Adaptedness of the interval FTL regret trace: $\Sigma^{\mathrm{FTL}}_{t_1 : t_2}$ depends only
on losses strictly before round $t_2$. -/
theorem ftlIntervalTrace_congr {n : ℕ} {L : Set (A → ℝ)}
    {leader : ℕ → (Fin n → A → ℝ) → A} (hL : IsLeaderRule L leader)
    {ℓ₁ ℓ₂ : Fin n → A → ℝ} {t₁ t₂ : ℕ}
    (h : ∀ i : Fin n, i.1 < t₂ → ℓ₁ i = ℓ₂ i) :
    ftlIntervalTrace leader ℓ₁ t₁ t₂ = ftlIntervalTrace leader ℓ₂ t₁ t₂ := by
  simp only [ftlIntervalTrace_def]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  simp only [Finset.mem_Ico, lt_min_iff] at hi
  have hi1 : ∀ j : Fin n, j.1 < i + 1 → ℓ₁ j = ℓ₂ j := fun j hj ↦ h j (by omega)
  have hi0 : ∀ j : Fin n, j.1 < i → ℓ₁ j = ℓ₂ j := fun j hj ↦ h j (by omega)
  rw [hL.1 i ℓ₁ ℓ₂ hi0, hL.1 (i + 1) ℓ₁ ℓ₂ hi1,
    prefixLoss_congr hi1, prefixLoss_congr hi1]

lemma ftlStep_nonneg {n : ℕ} {L : Set (A → ℝ)}
    {leader : ℕ → (Fin n → A → ℝ) → A} (hL : IsLeaderRule L leader)
    {ℓ : Fin n → A → ℝ} (hℓ : ∀ i, ℓ i ∈ L) (i : ℕ) :
    0 ≤ prefixLoss ℓ (i + 1) (leader i ℓ) - prefixLoss ℓ (i + 1) (leader (i + 1) ℓ) :=
  sub_nonneg.mpr (hL.2 (i + 1) ℓ hℓ (leader i ℓ))

lemma ftlStep_le_loss {n : ℕ} {L : Set (A → ℝ)}
    {leader : ℕ → (Fin n → A → ℝ) → A} (hL : IsLeaderRule L leader)
    {ℓ : Fin n → A → ℝ} (hℓ : ∀ i, ℓ i ∈ L) (hℓ_nn : ∀ i a, 0 ≤ ℓ i a)
    {i : ℕ} (hi : i < n) :
    prefixLoss ℓ (i + 1) (leader i ℓ) - prefixLoss ℓ (i + 1) (leader (i + 1) ℓ) ≤
      ℓ ⟨i, hi⟩ (leader i ℓ) := by
  rw [prefixLoss_succ_of_lt ℓ hi (leader i ℓ), prefixLoss_succ_of_lt ℓ hi (leader (i + 1) ℓ)]
  have hmin := hL.2 i ℓ hℓ (leader (i + 1) ℓ)
  have hnn := hℓ_nn ⟨i, hi⟩ (leader (i + 1) ℓ)
  linarith

lemma ftlStep_le_one {n : ℕ} {L : Set (A → ℝ)}
    {leader : ℕ → (Fin n → A → ℝ) → A} (hL : IsLeaderRule L leader)
    {ℓ : Fin n → A → ℝ} (hℓ : ∀ i, ℓ i ∈ L) (hℓ_Icc : ∀ i a, ℓ i a ∈ Set.Icc 0 1)
    {i : ℕ} (hi : i < n) :
    prefixLoss ℓ (i + 1) (leader i ℓ) - prefixLoss ℓ (i + 1) (leader (i + 1) ℓ) ≤ 1 :=
  (ftlStep_le_loss hL hℓ (fun j a ↦ (hℓ_Icc j a).1) hi).trans (hℓ_Icc ⟨i, hi⟩ (leader i ℓ)).2

/-- Monotonicity of the FTL regret trace $\Sigma^{\mathrm{FTL}}_t$ in $t$. -/
theorem ftlTrace_mono {n : ℕ} {L : Set (A → ℝ)}
    {leader : ℕ → (Fin n → A → ℝ) → A} (hL : IsLeaderRule L leader)
    {ℓ : Fin n → A → ℝ} (hℓ : ∀ i, ℓ i ∈ L) :
    Monotone (ftlTrace leader ℓ) := by
  intro s t hst
  simp only [ftlTrace_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (min_le_min_right n hst))
    fun i _ _ ↦ ftlStep_nonneg hL hℓ i

/-- Nonnegativity of the FTL regret trace $\Sigma^{\mathrm{FTL}}_t$. -/
theorem ftlTrace_nonneg {n : ℕ} {L : Set (A → ℝ)}
    {leader : ℕ → (Fin n → A → ℝ) → A} (hL : IsLeaderRule L leader)
    {ℓ : Fin n → A → ℝ} (hℓ : ∀ i, ℓ i ∈ L) (t : ℕ) :
    0 ≤ ftlTrace leader ℓ t := by
  simpa using ftlTrace_mono hL hℓ (Nat.zero_le t)

/-- Nonnegativity of Follow-the-Leader regret on any admissible loss sequence. -/
theorem onlineRegret_ftlFromLeader_nonneg {n : ℕ} {L : Set (A → ℝ)}
    {leader : ℕ → (Fin n → A → ℝ) → A} (hL : IsLeaderRule L leader)
    {ℓ : Fin n → A → ℝ} (hℓ : ∀ i, ℓ i ∈ L) :
    0 ≤ onlineRegret (ftlFromLeader leader) ℓ := by
  rw [onlineRegret_ftlFromLeader_eq_ftlTrace hL hℓ]
  exact ftlTrace_nonneg hL hℓ n

/-- Anytime lower-bound property: $\Sigma^{\mathrm{FTL}}_t \le \mathrm{Reg}(\mathrm{FTL}, \ell^n)$
for every $t \in \mathbb{N}$. -/
theorem ftlTrace_le_onlineRegret {n : ℕ} {L : Set (A → ℝ)}
    {leader : ℕ → (Fin n → A → ℝ) → A} (hL : IsLeaderRule L leader)
    {ℓ : Fin n → A → ℝ} (hℓ : ∀ i, ℓ i ∈ L) (t : ℕ) :
    ftlTrace leader ℓ t ≤ onlineRegret (ftlFromLeader leader) ℓ := by
  rw [onlineRegret_ftlFromLeader_eq_ftlTrace hL hℓ]
  rcases le_total t n with htn | hnt
  · exact ftlTrace_mono hL hℓ htn
  · rw [ftlTrace_of_ge leader ℓ hnt]

/-- Nonnegativity of `ftlIntervalTrace` on any admissible loss sequence. -/
theorem ftlIntervalTrace_nonneg {n : ℕ} {L : Set (A → ℝ)}
    {leader : ℕ → (Fin n → A → ℝ) → A} (hL : IsLeaderRule L leader)
    {ℓ : Fin n → A → ℝ} (hℓ : ∀ i, ℓ i ∈ L) (t₁ t₂ : ℕ) :
    0 ≤ ftlIntervalTrace leader ℓ t₁ t₂ :=
  Finset.sum_nonneg fun i _ ↦ ftlStep_nonneg hL hℓ i

/-- Monotonicity of `ftlIntervalTrace` in its right endpoint. -/
theorem ftlIntervalTrace_mono_right {n : ℕ} {L : Set (A → ℝ)}
    {leader : ℕ → (Fin n → A → ℝ) → A} (hL : IsLeaderRule L leader)
    {ℓ : Fin n → A → ℝ} (hℓ : ∀ i, ℓ i ∈ L) (t₁ : ℕ) :
    Monotone (ftlIntervalTrace leader ℓ t₁) := by
  intro s t hst
  simp only [ftlIntervalTrace_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Ico_subset_Ico_right (min_le_min_right n hst))
    fun i _ _ ↦ ftlStep_nonneg hL hℓ i

/-- Under nonnegative losses, the interval FTL trace over $[t_1, t_2)$ is at most the cumulative
loss incurred by FTL over rounds $t_1 \le i < t_2$. -/
theorem ftlIntervalTrace_le_sum_loss {n : ℕ} {L : Set (A → ℝ)}
    {leader : ℕ → (Fin n → A → ℝ) → A} (hL : IsLeaderRule L leader)
    {ℓ : Fin n → A → ℝ} (hℓ : ∀ i, ℓ i ∈ L) (hℓ_nn : ∀ i a, 0 ≤ ℓ i a)
    (t₁ t₂ : ℕ) :
    ftlIntervalTrace leader ℓ t₁ t₂ ≤
      ∑ i : Fin n with t₁ ≤ i.1 ∧ i.1 < t₂, ℓ i (leader i.1 ℓ) := by
  rw [ftlIntervalTrace_def]
  have hrew : (∑ i : Fin n with t₁ ≤ i.1 ∧ i.1 < t₂, ℓ i (leader i.1 ℓ)) =
      ∑ x ∈ (Finset.Ico t₁ (min t₂ n)).attach,
        ℓ ⟨x.1, (Finset.mem_Ico.mp x.2).2.trans_le (Nat.min_le_right t₂ n)⟩ (leader x.1 ℓ) := by
    refine (Finset.sum_bij (fun x _ ↦ ⟨x.1, (Finset.mem_Ico.mp x.2).2.trans_le
      (Nat.min_le_right t₂ n)⟩) ?_ ?_ ?_ ?_).symm
    · intro x _
      have hx := Finset.mem_Ico.mp x.2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hx.1, hx.2.trans_le (Nat.min_le_left t₂ n)⟩
    · intro x₁ _ x₂ _ h
      exact Subtype.ext (Fin.mk.inj h)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨⟨j.1, Finset.mem_Ico.mpr ⟨hj.1, lt_min hj.2 j.2⟩⟩, Finset.mem_attach _ _, rfl⟩
    · intro x _; rfl
  rw [hrew, ← Finset.sum_attach (Finset.Ico t₁ (min t₂ n))
    (fun i ↦ prefixLoss ℓ (i + 1) (leader i ℓ) - prefixLoss ℓ (i + 1) (leader (i + 1) ℓ))]
  exact Finset.sum_le_sum fun x _ ↦
    ftlStep_le_loss hL hℓ hℓ_nn ((Finset.mem_Ico.mp x.2).2.trans_le (Nat.min_le_right t₂ n))

/-- Summing `ftlIntervalTrace` over pairwise disjoint intervals yields at most the full-horizon
FTL regret $\mathrm{Reg}(\mathrm{FTL}, \ell^n)$. -/
theorem sum_ftlIntervalTrace_le_onlineRegret {ι : Type*} (s : Finset ι) {n : ℕ}
    {L : Set (A → ℝ)} {leader : ℕ → (Fin n → A → ℝ) → A} (hL : IsLeaderRule L leader)
    {ℓ : Fin n → A → ℝ} (hℓ : ∀ i, ℓ i ∈ L)
    (a b : ι → ℕ)
    (hdisj : (s : Set ι).PairwiseDisjoint (fun z ↦ Finset.Ico (a z) (min (b z) n))) :
    ∑ z ∈ s, ftlIntervalTrace leader ℓ (a z) (b z) ≤ onlineRegret (ftlFromLeader leader) ℓ := by
  rw [onlineRegret_ftlFromLeader_eq_ftlTrace hL hℓ, ftlTrace_def, min_self]
  simp only [ftlIntervalTrace_def]
  rw [← Finset.sum_biUnion hdisj]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.biUnion_subset.mpr fun z _ i hi ↦
      Finset.mem_range.mpr ((Finset.mem_Ico.mp hi).2.trans_le (Nat.min_le_right _ _)))
    fun i _ _ ↦ ftlStep_nonneg hL hℓ i

end GeneralOnlineLearning

/-! ### Canonical Leader Selectors on Compact and Finite Action Spaces -/

section CompactLeader

/-- Family of all $[0, 1]$-valued loss functions on action space $A$. -/
def unitLosses (A : Type*) : Set (A → ℝ) :=
  {f | ∀ a : A, f a ∈ Set.Icc 0 1}

/-- Family of continuous $[0, 1]$-valued loss functions on topological action space $A$. -/
def continuousUnitLosses (A : Type*) [TopologicalSpace A] : Set (A → ℝ) :=
  {f | Continuous f ∧ ∀ a : A, f a ∈ Set.Icc 0 1}

/-- Canonical Follow-the-Leader selector choosing a prefix-loss minimizer whenever one exists. -/
noncomputable def compactLeader {A : Type*} [Nonempty A]
    {n : ℕ} (t : ℕ) (ℓ : Fin n → A → ℝ) : A := by
  classical
  exact if h : ∃ a₀ : A, ∀ a : A, prefixLoss ℓ t a₀ ≤ prefixLoss ℓ t a then
    Classical.choose h
  else
    Classical.arbitrary A

/-- On any nonempty compact topological action space, `compactLeader` unconditionally satisfies
`IsLeaderRule` for the family `continuousUnitLosses A` of continuous $[0, 1]$-valued losses. -/
theorem isLeaderRule_compactLeader {A : Type*} [TopologicalSpace A]
    [CompactSpace A] [Nonempty A] {n : ℕ} :
    IsLeaderRule (continuousUnitLosses A) (compactLeader (A := A) (n := n)) := by
  classical
  refine ⟨fun t ℓ₁ ℓ₂ h ↦ ?_, fun t ℓ hℓ a ↦ ?_⟩
  · have hpred : (∃ a₀ : A, ∀ a : A, prefixLoss ℓ₁ t a₀ ≤ prefixLoss ℓ₁ t a) ↔
        (∃ a₀ : A, ∀ a : A, prefixLoss ℓ₂ t a₀ ≤ prefixLoss ℓ₂ t a) := by
      simp only [prefixLoss_congr h]
    by_cases hex1 : ∃ a₀ : A, ∀ a : A, prefixLoss ℓ₁ t a₀ ≤ prefixLoss ℓ₁ t a
    · have hex2 : ∃ a₀ : A, ∀ a : A, prefixLoss ℓ₂ t a₀ ≤ prefixLoss ℓ₂ t a := hpred.mp hex1
      simp only [compactLeader, dite_eq_left_of_eq_true (eq_true hex1),
        dite_eq_left_of_eq_true (eq_true hex2)]
      congr 1
      ext a₀
      simp only [prefixLoss_congr h]
    · have hex2 : ¬ ∃ a₀ : A, ∀ a : A, prefixLoss ℓ₂ t a₀ ≤ prefixLoss ℓ₂ t a :=
        fun hh ↦ hex1 (hpred.mpr hh)
      simp only [compactLeader, dite_eq_right_of_eq_false (eq_false hex1),
        dite_eq_right_of_eq_false (eq_false hex2)]
  · have hcont : Continuous (prefixLoss ℓ t) := by
      have hsum_cont : ∀ s : Finset (Fin n), Continuous (fun a : A ↦ ∑ i ∈ s, ℓ i a) := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => simpa using continuous_const
        | insert j s hjs ih =>
          have hfn : (fun a : A ↦ ∑ i ∈ insert j s, ℓ i a) =
              fun a : A ↦ ℓ j a + ∑ i ∈ s, ℓ i a := by
            ext a; exact Finset.sum_insert hjs
          rw [hfn]
          exact (hℓ j).1.add ih
      exact hsum_cont _
    obtain ⟨a₀, _, ha₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.continuousOn
    have hmin : ∃ b : A, ∀ x : A, prefixLoss ℓ t b ≤ prefixLoss ℓ t x :=
      ⟨a₀, fun x ↦ ha₀ (Set.mem_univ x)⟩
    simp only [compactLeader, dite_eq_left_of_eq_true (eq_true hmin)]
    exact Classical.choose_spec hmin a

/-- Canonical Follow-the-Leader selector on a finite nonempty action space. -/
noncomputable def finiteLeader {A : Type*} [Fintype A] [Nonempty A] {n : ℕ}
    (t : ℕ) (ℓ : Fin n → A → ℝ) : A :=
  Classical.choose (Finset.exists_min_image Finset.univ (prefixLoss ℓ t) Finset.univ_nonempty)

/-- On any finite nonempty action space, `finiteLeader` unconditionally satisfies `IsLeaderRule`
for all $[0, 1]$-valued loss functions. -/
theorem isLeaderRule_finiteLeader {A : Type*} [Fintype A] [Nonempty A] {n : ℕ} :
    IsLeaderRule (unitLosses A) (finiteLeader (A := A) (n := n)) := by
  refine ⟨fun t ℓ₁ ℓ₂ h ↦ ?_, fun t ℓ _ a ↦ ?_⟩
  · have hfn : prefixLoss ℓ₁ t = prefixLoss ℓ₂ t := by
      ext x; exact prefixLoss_congr h x
    simp only [finiteLeader, hfn]
  · exact (Classical.choose_spec
      (Finset.exists_min_image Finset.univ (prefixLoss ℓ t) Finset.univ_nonempty)).2
      a (Finset.mem_univ a)

end CompactLeader

/-! ### Binary Prediction Setting, Instance Optimality, and Lead-Change Identity -/

section BinaryPrediction

/-- Absolute-error binary prediction loss $|x - y|$ for action $x \in [0, 1]$ and bit $y \in
\mathrm{Bool}$. -/
def binaryActionLoss (b : Bool) (x : Set.Icc (0 : ℝ) 1) : ℝ :=
  |(x : ℝ) - binaryBit b|

lemma binaryActionLoss_def (b : Bool) (x : Set.Icc (0 : ℝ) 1) :
    binaryActionLoss b x = |(x : ℝ) - binaryBit b| := by rfl

lemma binaryActionLoss_eq_ite (b : Bool) (x : Set.Icc (0 : ℝ) 1) :
    binaryActionLoss b x = if b then 1 - (x : ℝ) else (x : ℝ) := by
  rcases b with _ | _
  · simp [binaryActionLoss_def, abs_of_nonneg x.2.1]
  · have hle : (x : ℝ) - 1 ≤ 0 := by linarith [x.2.2]
    rw [binaryActionLoss_def, binaryBit_true, abs_of_nonpos hle]
    simp

lemma binaryActionLoss_mem_Icc (b : Bool) (x : Set.Icc (0 : ℝ) 1) :
    binaryActionLoss b x ∈ Set.Icc 0 1 := by
  rw [binaryActionLoss_eq_ite]
  rcases b with _ | _ <;> simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_Icc] <;>
    exact ⟨by linarith [x.2.1, x.2.2], by linarith [x.2.1, x.2.2]⟩

lemma prefixLoss_binaryActionLoss_eq {n : ℕ} (y : Fin n → Bool) (t : ℕ)
    (x : Set.Icc (0 : ℝ) 1) :
    prefixLoss (fun i ↦ binaryActionLoss (y i)) t x =
      (x : ℝ) * (#{i : Fin n | i.1 < t ∧ y i = false} : ℝ) +
      (1 - (x : ℝ)) * (#{i : Fin n | i.1 < t ∧ y i = true} : ℝ) := by
  rw [prefixLoss_def]
  have h1 : ∑ i : Fin n with i.1 < t, binaryActionLoss (y i) x =
      ∑ i : Fin n with i.1 < t,
        ((if y i = false then (x : ℝ) else 0) +
         (if y i = true then 1 - (x : ℝ) else 0)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [binaryActionLoss_eq_ite]
    rcases y i <;> simp
  rw [h1, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
  simp only [Finset.filter_filter, Finset.sum_const, nsmul_eq_mul]
  ring

lemma card_prefix_false_add_true {n : ℕ} (y : Fin n → Bool) (t : ℕ) :
    #{i : Fin n | i.1 < t ∧ y i = false} + #{i : Fin n | i.1 < t ∧ y i = true} = min t n := by
  have hpart : ({i : Fin n | i.1 < t} : Finset (Fin n)) =
      ({i : Fin n | i.1 < t ∧ y i = false} : Finset (Fin n)) ∪
      ({i : Fin n | i.1 < t ∧ y i = true} : Finset (Fin n)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    rcases y i <;> simp
  have hdisj : Disjoint ({i : Fin n | i.1 < t ∧ y i = false} : Finset (Fin n))
      ({i : Fin n | i.1 < t ∧ y i = true} : Finset (Fin n)) := by
    rw [Finset.disjoint_filter]
    intro i _ h0 h1
    exact Bool.false_ne_true (h0.2.symm.trans h1.2)
  have hcard : ({i : Fin n | i.1 < t} : Finset (Fin n)).card = min t n := by
    rw [← Finset.card_range (min t n)]
    refine Finset.card_bij (fun i _ ↦ i.1) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_range.mpr (lt_min hi i.2)
    · intro i₁ _ i₂ _ h; exact Fin.ext h
    · intro k hk
      have hkm := Finset.mem_range.mp hk
      exact ⟨⟨k, hkm.trans_le (Nat.min_le_right t n)⟩,
        by simp [hkm.trans_le (Nat.min_le_left t n)], rfl⟩
  rw [← Finset.card_union_of_disjoint hdisj, ← hpart, hcard]

/-- Majority-bit leader selector for binary prediction, breaking ties at $1/2$. -/
noncomputable def binaryMajorityLeader {n : ℕ} (y : Fin n → Bool) (t : ℕ) : ℝ :=
  let ones := #{i : Fin n | i.1 < t ∧ y i = true}
  let zeros := #{i : Fin n | i.1 < t ∧ y i = false}
  if ones < zeros then 0 else if zeros < ones then 1 else 1 / 2

lemma binaryMajorityLeader_def {n : ℕ} (y : Fin n → Bool) (t : ℕ) :
    binaryMajorityLeader y t =
      (let ones := #{i : Fin n | i.1 < t ∧ y i = true}
       let zeros := #{i : Fin n | i.1 < t ∧ y i = false}
       if ones < zeros then 0 else if zeros < ones then 1 else 1 / 2) := by rfl

@[simp]
lemma binaryMajorityLeader_zero {n : ℕ} (y : Fin n → Bool) :
    binaryMajorityLeader y 0 = 1 / 2 := by
  simp [binaryMajorityLeader_def]

lemma binaryMajorityLeader_mem_Icc {n : ℕ} (y : Fin n → Bool) (t : ℕ) :
    binaryMajorityLeader y t ∈ Set.Icc (0 : ℝ) 1 := by
  rw [binaryMajorityLeader_def]
  dsimp only
  split_ifs <;> constructor <;> norm_num

lemma binaryMajorityLeader_congr {n : ℕ} {y₁ y₂ : Fin n → Bool} {t : ℕ}
    (h : ∀ i : Fin n, i.1 < t → y₁ i = y₂ i) :
    binaryMajorityLeader y₁ t = binaryMajorityLeader y₂ t := by
  have h1 : ({i : Fin n | i.1 < t ∧ y₁ i = true} : Finset (Fin n)) =
      ({i : Fin n | i.1 < t ∧ y₂ i = true} : Finset (Fin n)) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_congr_right fun hi ↦ by rw [h i hi]
  have h0 : ({i : Fin n | i.1 < t ∧ y₁ i = false} : Finset (Fin n)) =
      ({i : Fin n | i.1 < t ∧ y₂ i = false} : Finset (Fin n)) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_congr_right fun hi ↦ by rw [h i hi]
  rw [binaryMajorityLeader_def, binaryMajorityLeader_def, h1, h0]

/-- Subtype-valued majority leader in `Set.Icc (0 : ℝ) 1`. -/
noncomputable def binaryMajorityLeaderIcc {n : ℕ} (y : Fin n → Bool) (t : ℕ) :
    Set.Icc (0 : ℝ) 1 :=
  ⟨binaryMajorityLeader y t, binaryMajorityLeader_mem_Icc y t⟩

lemma prefixLoss_binaryMajorityLeaderIcc_eq_min {n : ℕ} (y : Fin n → Bool) (t : ℕ) :
    prefixLoss (fun i ↦ binaryActionLoss (y i)) t (binaryMajorityLeaderIcc y t) =
      min (#{i : Fin n | i.1 < t ∧ y i = true} : ℝ)
          (#{i : Fin n | i.1 < t ∧ y i = false} : ℝ) := by
  rw [prefixLoss_binaryActionLoss_eq]
  change binaryMajorityLeader y t * _ + (1 - binaryMajorityLeader y t) * _ = _
  rw [binaryMajorityLeader_def]
  dsimp only
  set S := #{i : Fin n | i.1 < t ∧ y i = true}
  set Z := #{i : Fin n | i.1 < t ∧ y i = false}
  split_ifs with h1 h2
  · have hle : (S : ℝ) ≤ (Z : ℝ) := by exact_mod_cast h1.le
    rw [min_eq_left hle]; ring
  · have hle : (Z : ℝ) ≤ (S : ℝ) := by exact_mod_cast h2.le
    rw [min_eq_right hle]; ring
  · have heq : S = Z := by omega
    rw [heq, min_self]; ring

lemma prefixLoss_binaryMajorityLeaderIcc_le {n : ℕ} (y : Fin n → Bool) (t : ℕ)
    (x : Set.Icc (0 : ℝ) 1) :
    prefixLoss (fun i ↦ binaryActionLoss (y i)) t (binaryMajorityLeaderIcc y t) ≤
      prefixLoss (fun i ↦ binaryActionLoss (y i)) t x := by
  rw [prefixLoss_binaryMajorityLeaderIcc_eq_min, prefixLoss_binaryActionLoss_eq]
  set m := min (#{i : Fin n | i.1 < t ∧ y i = true} : ℝ)
      (#{i : Fin n | i.1 < t ∧ y i = false} : ℝ)
  have hmZ : m ≤ (#{i : Fin n | i.1 < t ∧ y i = false} : ℝ) := min_le_right _ _
  have hmS : m ≤ (#{i : Fin n | i.1 < t ∧ y i = true} : ℝ) := min_le_left _ _
  have hx0 : 0 ≤ (x : ℝ) := x.2.1
  have hx1 : 0 ≤ 1 - (x : ℝ) := by linarith [x.2.2]
  nlinarith

lemma optPrefixLoss_binaryActionLoss_eq {n : ℕ} (y : Fin n → Bool) :
    optPrefixLoss (fun i ↦ binaryActionLoss (y i)) n = binaryHindsightMinLoss y := by
  rw [optPrefixLoss_eq_of_isMin (prefixLoss_binaryMajorityLeaderIcc_le y n),
    prefixLoss_binaryMajorityLeaderIcc_eq_min, binaryHindsightMinLoss_eq_min_ones_zeros]
  have h1 : ({i : Fin n | i.1 < n ∧ y i = true} : Finset (Fin n)) =
      ({i : Fin n | y i = true} : Finset (Fin n)) := by
    ext i; simp
  have htot := card_prefix_false_add_true y n
  rw [min_self] at htot
  have h0 : (#{i : Fin n | i.1 < n ∧ y i = false} : ℝ) =
      (n : ℝ) - (#{i : Fin n | y i = true} : ℝ) := by
    rw [← h1]
    have : (#{i : Fin n | i.1 < n ∧ y i = false} : ℝ) +
        (#{i : Fin n | i.1 < n ∧ y i = true} : ℝ) = (n : ℝ) := by exact_mod_cast htot
    linarith
  rw [h1, h0]

/-- Follow-the-Leader binary predictor choosing the strict prefix majority bit with $1/2$
tie-breaking. -/
noncomputable def binaryFTL (n : ℕ) (t : Fin n) (y : Fin n → Bool) : ℝ :=
  binaryMajorityLeader y t.1

lemma binaryFTL_def (n : ℕ) (t : Fin n) (y : Fin n → Bool) :
    binaryFTL n t y = binaryMajorityLeader y t.1 := by rfl

/-- `binaryFTL` is a causal binary prediction schedule. -/
theorem isCausalSchedule_binaryFTL (n : ℕ) : IsCausalSchedule (binaryFTL n) := by
  rw [isCausalSchedule_iff]
  intro t y₁ y₂ h
  exact binaryMajorityLeader_congr fun s hs ↦ h s hs

/-- Predictions of `binaryFTL` lie in $[0, 1]$. -/
theorem binaryFTL_mem_Icc (n : ℕ) (t : Fin n) (y : Fin n → Bool) :
    binaryFTL n t y ∈ Set.Icc 0 1 :=
  binaryMajorityLeader_mem_Icc y t.1

/-- Instance optimality in binary prediction with competitive ratio $\gamma \ge 1$ relative to
`binaryFTL` and `ProbabilityTheory.coverBinaryPredictor`. -/
def IsBinaryInstanceOptimal {n : ℕ} (alg : Fin n → (Fin n → Bool) → ℝ) (γ : ℝ) : Prop :=
  1 ≤ γ ∧ ∀ y : Fin n → Bool,
    binaryPredRegret alg y ≤
      γ * min (binaryPredRegret (binaryFTL n) y) (binaryPredRegret (coverBinaryPredictor n) y)

lemma isBinaryInstanceOptimal_def {n : ℕ} (alg : Fin n → (Fin n → Bool) → ℝ) (γ : ℝ) :
    IsBinaryInstanceOptimal alg γ =
      (1 ≤ γ ∧ ∀ y : Fin n → Bool,
        binaryPredRegret alg y ≤
          γ * min (binaryPredRegret (binaryFTL n) y)
            (binaryPredRegret (coverBinaryPredictor n) y)) := by rfl

@[simp]
lemma isBinaryInstanceOptimal_iff {n : ℕ} {alg : Fin n → (Fin n → Bool) → ℝ} {γ : ℝ} :
    IsBinaryInstanceOptimal alg γ ↔
      1 ≤ γ ∧ ∀ y : Fin n → Bool,
        binaryPredRegret alg y ≤
          γ * min (binaryPredRegret (binaryFTL n) y) (coverMinimaxRegret n) := by
  simp only [isBinaryInstanceOptimal_def, binaryPredRegret_coverBinaryPredictor]

/-- Lead-change counter $c(y^t) = |\{0 \le j \le \min(t, n) : 2 \sum_{i < j} y_i = j\}|$ counting
prefix times up to $t$ where the numbers of ones and zeros are equal. -/
def binaryLeadChanges {n : ℕ} (y : Fin n → Bool) (t : ℕ) : ℕ :=
  ((Finset.range (min t n + 1)).filter fun j ↦
    2 * #{i : Fin n | i.1 < j ∧ y i = true} = j).card

lemma binaryLeadChanges_def {n : ℕ} (y : Fin n → Bool) (t : ℕ) :
    binaryLeadChanges y t =
      ((Finset.range (min t n + 1)).filter fun j ↦
        2 * #{i : Fin n | i.1 < j ∧ y i = true} = j).card := by rfl

lemma binaryLeadChanges_eq_originVisitCount_prefix {n t : ℕ} (y : Fin n → Bool) (ht : t ≤ n) :
    binaryLeadChanges y t =
      originVisitCount (fun i : Fin t ↦ y ⟨i.1, i.2.trans_le ht⟩) := by
  rw [binaryLeadChanges_def, Nat.min_eq_left ht, originVisitCount_eq_card_equal_prefix]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  refine and_congr_right fun hj ↦ ?_
  have hcard : #{i : Fin n | i.1 < j ∧ y i = true} =
      #{i : Fin t | i.1 < j ∧ y ⟨i.1, i.2.trans_le ht⟩ = true} := by
    refine Finset.card_bij (fun i hi ↦ ⟨i.1, ?_⟩) ?_ ?_ ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      omega
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi
    · intro i₁ _ i₂ _ h
      exact Fin.ext (Fin.mk.inj h)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨⟨i.1, i.2.trans_le ht⟩, by simp [hi], rfl⟩
  rw [hcard]

@[simp]
lemma binaryLeadChanges_self {n : ℕ} (y : Fin n → Bool) :
    binaryLeadChanges y n = originVisitCount y := by
  simpa using binaryLeadChanges_eq_originVisitCount_prefix y le_rfl

lemma one_le_binaryLeadChanges {n : ℕ} (y : Fin n → Bool) (t : ℕ) :
    1 ≤ binaryLeadChanges y t := by
  rw [binaryLeadChanges_def]
  exact Finset.card_pos.mpr ⟨0, by simp⟩

/-- Single-step increment of the binary FTL cumulative loss difference: equal to $1/2$ when the
prefix before round $i$ is tied ($2 S_i = i$) and $0$ otherwise. -/
lemma binary_ftl_step_eq {n : ℕ} (y : Fin n → Bool) {i : ℕ} (hi : i < n) :
    prefixLoss (fun r ↦ binaryActionLoss (y r)) (i + 1) (binaryMajorityLeaderIcc y i) -
      prefixLoss (fun r ↦ binaryActionLoss (y r)) (i + 1) (binaryMajorityLeaderIcc y (i + 1)) =
      if 2 * #{r : Fin n | r.1 < i ∧ y r = true} = i then (1 / 2 : ℝ) else 0 := by
  have htot_i : #{r : Fin n | r.1 < i ∧ y r = false} +
      #{r : Fin n | r.1 < i ∧ y r = true} = i := by
    simpa [Nat.min_eq_left hi.le] using card_prefix_false_add_true y i
  have hS_succ : #{r : Fin n | r.1 < i + 1 ∧ y r = true} =
      #{r : Fin n | r.1 < i ∧ y r = true} + if y ⟨i, hi⟩ = true then 1 else 0 := by
    have hpart : ({r : Fin n | r.1 < i + 1 ∧ y r = true} : Finset (Fin n)) =
        if y ⟨i, hi⟩ = true then
          insert ⟨i, hi⟩ ({r : Fin n | r.1 < i ∧ y r = true} : Finset (Fin n))
        else
          ({r : Fin n | r.1 < i ∧ y r = true} : Finset (Fin n)) := by
      split_ifs with hy
      · ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        constructor
        · rintro ⟨hr, hry⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
          · exact Or.inr ⟨hlt, hry⟩
          · exact Or.inl rfl
        · rintro (rfl | ⟨hlt, hry⟩)
          · exact ⟨Nat.lt_succ_self _, hy⟩
          · exact ⟨Nat.lt_succ_of_lt hlt, hry⟩
      · ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun ⟨hr, hry⟩ ↦ ⟨?_, hry⟩, fun ⟨hlt, hry⟩ ↦ ⟨Nat.lt_succ_of_lt hlt, hry⟩⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | heq
        · exact hlt
        · exfalso
          have hri : r = ⟨i, hi⟩ := Fin.ext heq
          exact hy (hri ▸ hry)
    rw [hpart]
    split_ifs with hy
    · rw [Finset.card_insert_of_notMem (by simp)]
    · simp
  have htot_succ : #{r : Fin n | r.1 < i + 1 ∧ y r = false} +
      #{r : Fin n | r.1 < i + 1 ∧ y r = true} = i + 1 := by
    simpa [Nat.min_eq_left (Nat.succ_le_of_lt hi)] using card_prefix_false_add_true y (i + 1)
  rw [prefixLoss_succ_of_lt _ hi, prefixLoss_binaryMajorityLeaderIcc_eq_min,
    prefixLoss_binaryMajorityLeaderIcc_eq_min]
  set S := #{r : Fin n | r.1 < i ∧ y r = true}
  set Z := #{r : Fin n | r.1 < i ∧ y r = false}
  set S' := #{r : Fin n | r.1 < i + 1 ∧ y r = true}
  set Z' := #{r : Fin n | r.1 < i + 1 ∧ y r = false}
  change min (S : ℝ) (Z : ℝ) + binaryActionLoss (y ⟨i, hi⟩) (binaryMajorityLeaderIcc y i) -
      min (S' : ℝ) (Z' : ℝ) = if 2 * S = i then (1 / 2 : ℝ) else 0
  rw [binaryActionLoss_eq_ite]
  change min (S : ℝ) (Z : ℝ) +
      (if y ⟨i, hi⟩ then 1 - binaryMajorityLeader y i else binaryMajorityLeader y i) -
      min (S' : ℝ) (Z' : ℝ) = if 2 * S = i then (1 / 2 : ℝ) else 0
  have hmaj : binaryMajorityLeader y i =
      if S < Z then 0 else if Z < S then 1 else 1 / 2 := by
    rw [binaryMajorityLeader_def]
  rw [hmaj]
  cases hyb : y ⟨i, hi⟩
  · have hS' : S' = S := by simpa [hyb] using hS_succ
    have hZ' : Z' = Z + 1 := by omega
    rw [hS', hZ']
    simp only [Bool.false_eq_true, ↓reduceIte]
    rcases lt_trichotomy S Z with hlt | hSZ | hgt
    · have h1 : (S : ℝ) ≤ (Z : ℝ) := by exact_mod_cast hlt.le
      have h2 : (S : ℝ) ≤ ((Z + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : S ≤ Z + 1)
      have hne : ¬ 2 * S = i := by omega
      simp only [hlt, hne, ↓reduceIte, min_eq_left h1, min_eq_left h2]
      ring
    · have hnot1 : ¬ S < Z := by omega
      have hnot2 : ¬ Z < S := by omega
      have heq : 2 * S = i := by omega
      have h2 : (Z : ℝ) ≤ ((Z + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : Z ≤ Z + 1)
      simp only [hnot1, hnot2, heq, ↓reduceIte]
      rw [hSZ, min_self, min_eq_left h2]
      ring
    · have hnot1 : ¬ S < Z := by omega
      have hne : ¬ 2 * S = i := by omega
      have h1 : (Z : ℝ) ≤ (S : ℝ) := by exact_mod_cast hgt.le
      have h2 : ((Z + 1 : ℕ) : ℝ) ≤ (S : ℝ) := by exact_mod_cast (by omega : Z + 1 ≤ S)
      simp only [hnot1, hgt, hne, ↓reduceIte, min_eq_right h1, min_eq_right h2]
      push_cast; ring
  · have hS' : S' = S + 1 := by simpa [hyb] using hS_succ
    have hZ' : Z' = Z := by omega
    rw [hS', hZ']
    simp only [↓reduceIte]
    rcases lt_trichotomy S Z with hlt | hSZ | hgt
    · have hne : ¬ 2 * S = i := by omega
      have h1 : (S : ℝ) ≤ (Z : ℝ) := by exact_mod_cast hlt.le
      have h2 : ((S + 1 : ℕ) : ℝ) ≤ (Z : ℝ) := by exact_mod_cast (by omega : S + 1 ≤ Z)
      simp only [hlt, hne, ↓reduceIte, min_eq_left h1, min_eq_left h2]
      push_cast; ring
    · have hnot1 : ¬ S < Z := by omega
      have hnot2 : ¬ Z < S := by omega
      have heq : 2 * S = i := by omega
      have h2 : (Z : ℝ) ≤ ((Z + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : Z ≤ Z + 1)
      simp only [hnot1, hnot2, heq, ↓reduceIte]
      rw [hSZ, min_self, min_eq_right h2]
      ring
    · have hnot1 : ¬ S < Z := by omega
      have hne : ¬ 2 * S = i := by omega
      have h1 : (Z : ℝ) ≤ (S : ℝ) := by exact_mod_cast hgt.le
      have h2 : (Z : ℝ) ≤ ((S + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : Z ≤ S + 1)
      simp only [hnot1, hgt, hne, ↓reduceIte, min_eq_right h1, min_eq_right h2]
      ring

/-- Exact binary FTL trace formula: for every $1 \le t \le n$, the anytime FTL regret trace up
to round $t$ equals $\frac{1}{2} c(y^{t-1})$. -/
theorem ftlTrace_binary_eq_half_leadChanges {n t : ℕ} (y : Fin n → Bool)
    (ht1 : 1 ≤ t) (htn : t ≤ n) :
    (∑ i ∈ Finset.range t,
      (prefixLoss (fun r ↦ binaryActionLoss (y r)) (i + 1) (binaryMajorityLeaderIcc y i) -
       prefixLoss (fun r ↦ binaryActionLoss (y r)) (i + 1)
         (binaryMajorityLeaderIcc y (i + 1)))) =
      (1 / 2 : ℝ) * (binaryLeadChanges y (t - 1) : ℝ) := by
  have hsum : (∑ i ∈ Finset.range t,
      (prefixLoss (fun r ↦ binaryActionLoss (y r)) (i + 1) (binaryMajorityLeaderIcc y i) -
       prefixLoss (fun r ↦ binaryActionLoss (y r)) (i + 1)
         (binaryMajorityLeaderIcc y (i + 1)))) =
      ∑ i ∈ Finset.range t,
        if 2 * #{r : Fin n | r.1 < i ∧ y r = true} = i then (1 / 2 : ℝ) else 0 :=
    Finset.sum_congr rfl fun i hi ↦
      binary_ftl_step_eq y ((Finset.mem_range.mp hi).trans_le htn)
  rw [hsum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, binaryLeadChanges_def]
  have hmin : min (t - 1) n + 1 = t := by omega
  rw [hmin]
  ring

/-- Exact binary Follow-the-Leader regret formula: for $n \ge 1$ and every $y \in \{0, 1\}^n$,
$\mathrm{Reg}(\mathrm{FTL}, y^n) = \frac{1}{2} c(y^{n-1})$. -/
theorem binaryPredRegret_binaryFTL_eq_half_leadChanges {n : ℕ} (hn : 1 ≤ n)
    (y : Fin n → Bool) :
    binaryPredRegret (binaryFTL n) y = (1 / 2 : ℝ) * (binaryLeadChanges y (n - 1) : ℝ) := by
  have hloss : binaryPredLoss (binaryFTL n) y =
      ∑ t : Fin n, binaryActionLoss (y t) (binaryMajorityLeaderIcc y t.1) := by
    rw [binaryPredLoss_def]
    rfl
  rw [binaryPredRegret_def, hloss, ← optPrefixLoss_binaryActionLoss_eq]
  have htel := onlineRegret_eq_sum_prefixLoss_sub (fun r ↦ binaryActionLoss (y r))
    (fun i ↦ binaryMajorityLeaderIcc y i) (prefixLoss_binaryMajorityLeaderIcc_le y n) rfl
  rw [htel, ftlTrace_binary_eq_half_leadChanges y hn le_rfl]

end BinaryPrediction

/-! ### Expert Simplex and `PMF` Bridges -/

section ExpertSimplex

variable {E : Type*} [Fintype E]

/-- Linear loss $\langle w, v \rangle = \sum_{e \in E} w_e v_e$ of a simplex weight vector
$w \in \Delta_E$ against per-expert loss vector $v \in \mathbb{R}^E$. -/
def simplexLinearLoss (v : E → ℝ) (w : Convexity.StdSimplex ℝ E) : ℝ :=
  ∑ e : E, w.weights e * v e

lemma simplexLinearLoss_def (v : E → ℝ) (w : Convexity.StdSimplex ℝ E) :
    simplexLinearLoss v w = ∑ e : E, w.weights e * v e := by rfl

variable (E) in
/-- Admissible family of $[0, 1]$-bounded linear expert losses on `Convexity.StdSimplex ℝ E`. -/
def simplexLinearLosses : Set (Convexity.StdSimplex ℝ E → ℝ) :=
  {f | ∃ v : E → ℝ, (∀ e, v e ∈ Set.Icc 0 1) ∧ f = simplexLinearLoss v}

lemma simplexLinearLoss_mem_Icc {v : E → ℝ} (hv : ∀ e, v e ∈ Set.Icc 0 1)
    (w : Convexity.StdSimplex ℝ E) :
    simplexLinearLoss v w ∈ Set.Icc 0 1 := by
  rw [simplexLinearLoss_def]
  have hsum1 : ∑ e : E, w.weights e = 1 := w.total_of_fintype
  refine ⟨Finset.sum_nonneg fun e _ ↦ mul_nonneg (w.weights_nonneg e) (hv e).1, ?_⟩
  calc
    ∑ e : E, w.weights e * v e ≤ ∑ e : E, w.weights e * 1 :=
      Finset.sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_left (hv e).2 (w.weights_nonneg e)
    _ = 1 := by simp [hsum1]

@[simp]
lemma simplexLinearLoss_single (v : E → ℝ) (e₀ : E) :
    simplexLinearLoss v (StdSimplex.single e₀) = v e₀ := by
  classical
  simp [simplexLinearLoss_def, Finsupp.single_apply]

lemma prefixLoss_simplexLinearLoss_eq {n : ℕ} (v : Fin n → E → ℝ) (t : ℕ)
    (w : Convexity.StdSimplex ℝ E) :
    prefixLoss (fun i ↦ simplexLinearLoss (v i)) t w =
      ∑ e : E, w.weights e * (∑ i : Fin n with i.1 < t, v i e) := by
  simp only [prefixLoss_def, simplexLinearLoss_def]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun e _ ↦ by rw [Finset.mul_sum]

lemma prefixLoss_linear_eq_sum_weights {n : ℕ} {ℓ : Fin n → Convexity.StdSimplex ℝ E → ℝ}
    (hℓ : ∀ i, ℓ i ∈ simplexLinearLosses E) (t : ℕ) (w : Convexity.StdSimplex ℝ E) :
    prefixLoss ℓ t w = ∑ e : E, w.weights e * prefixLoss ℓ t (StdSimplex.single e) := by
  choose v hv using hℓ
  have hfun : ℓ = fun i ↦ simplexLinearLoss (v i) := by
    ext i x; exact congrFun (hv i).2 x
  rw [hfun, prefixLoss_simplexLinearLoss_eq]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp [prefixLoss_def]

lemma optPrefixLoss_simplexLinearLoss_eq [Nonempty E] {n : ℕ} (v : Fin n → E → ℝ) (t : ℕ) :
    optPrefixLoss (fun i ↦ simplexLinearLoss (v i)) t =
      Finset.univ.inf' Finset.univ_nonempty (fun e : E ↦ ∑ i : Fin n with i.1 < t, v i e) := by
  obtain ⟨e₀, _, he₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun e : E ↦ ∑ i : Fin n with i.1 < t, v i e)
  have hsum_v : ∀ e : E, prefixLoss (fun i ↦ simplexLinearLoss (v i)) t (StdSimplex.single e) =
      ∑ i : Fin n with i.1 < t, v i e := fun e ↦ by simp [prefixLoss_def]
  rw [optPrefixLoss_eq_of_isMin (a₀ := StdSimplex.single e₀)]
  · rw [hsum_v, he₀]
  · intro w
    rw [hsum_v, prefixLoss_simplexLinearLoss_eq, ← he₀]
    have hsum1 : ∑ e : E, w.weights e = 1 := w.total_of_fintype
    set m := Finset.univ.inf' Finset.univ_nonempty
      (fun e : E ↦ ∑ i : Fin n with i.1 < t, v i e)
    calc
      m = (∑ e : E, w.weights e) * m := by rw [hsum1, one_mul]
      _ = ∑ e : E, w.weights e * m := Finset.sum_mul _ _ _
      _ ≤ ∑ e : E, w.weights e * (∑ i : Fin n with i.1 < t, v i e) :=
        Finset.sum_le_sum fun e _ ↦
          mul_le_mul_of_nonneg_left (Finset.inf'_le _ (Finset.mem_univ e)) (w.weights_nonneg e)

/-- Canonical conversion of a probability mass function $p : \mathrm{PMF}\,E$ into a point of
`Convexity.StdSimplex ℝ E`. -/
noncomputable def pmfToStdSimplex (p : PMF E) : Convexity.StdSimplex ℝ E where
  weights := Finsupp.equivFunOnFinite.symm (fun e ↦ (p e).toReal)
  nonneg _ := ENNReal.toReal_nonneg
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    have hsum_enn : ∑ e : E, p e = 1 := (hasSum_fintype p).unique p.2
    have hne_top : ∀ e ∈ (Finset.univ : Finset E), p e ≠ ⊤ := by
      intro e _
      have hle : p e ≤ 1 :=
        hsum_enn ▸ Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ e)
      exact ne_of_lt (lt_of_le_of_lt hle ENNReal.one_lt_top)
    have hto := congrArg ENNReal.toReal hsum_enn
    rwa [ENNReal.toReal_sum hne_top, ENNReal.toReal_one] at hto

@[simp]
lemma pmfToStdSimplex_weights_apply (p : PMF E) (e : E) :
    (pmfToStdSimplex p).weights e = (p e).toReal := by rfl

/-- Exact bridge between `onlineRegret` on `Convexity.StdSimplex ℝ E` and
`ProbabilityTheory.externalRegret` on `PMF E`. -/
theorem onlineRegret_pmfToStdSimplex_eq_externalRegret [Nonempty E] {n : ℕ}
    (v : Fin n → E → ℝ) (p : ℕ → PMF E) :
    onlineRegret (fun t _ ↦ pmfToStdSimplex (p t.1)) (fun t ↦ simplexLinearLoss (v t)) =
      externalRegret (fun t e ↦ if ht : t < n then v ⟨t, ht⟩ e else 0) p n := by
  rw [onlineRegret_def, learnerLoss_def, optPrefixLoss_simplexLinearLoss_eq,
    externalRegret_def, cumLearnerLoss_def]
  congr 1
  · rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp [simplexLinearLoss_def, t.2]
  · congr 1
    ext e
    rw [cumExpertLoss_def, ← Fin.sum_univ_eq_sum_range]
    have hfilt : ({i : Fin n | i.1 < n} : Finset (Fin n)) = Finset.univ := by
      ext i; simp
    rw [hfilt]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp [t.2]

private noncomputable def simplexUniformFromVec [Nonempty E] (g : E → ℝ) :
    Convexity.StdSimplex ℝ E := by
  classical
  let m := Finset.univ.inf' Finset.univ_nonempty g
  let mins : Finset E := Finset.univ.filter (fun e : E ↦ g e = m)
  have hne : mins.Nonempty := by
    obtain ⟨e₀, _, he₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty g
    exact ⟨e₀, Finset.mem_filter.mpr ⟨Finset.mem_univ e₀, he₀.symm⟩⟩
  exact StdSimplex.subBarycenter mins hne

private lemma sum_simplexUniformFromVec_mul [Nonempty E] (g : E → ℝ) :
    ∑ e : E, (simplexUniformFromVec g).weights e * g e =
      Finset.univ.inf' Finset.univ_nonempty g := by
  classical
  set m := Finset.univ.inf' Finset.univ_nonempty g
  set mins : Finset E := Finset.univ.filter (fun e : E ↦ g e = m)
  have hne : mins.Nonempty := by
    obtain ⟨e₀, _, he₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty g
    exact ⟨e₀, Finset.mem_filter.mpr ⟨Finset.mem_univ e₀, he₀.symm⟩⟩
  have hw : (simplexUniformFromVec g).weights =
      mins.sum (fun b ↦ Finsupp.single b (mins.card : ℝ)⁻¹) := by
    simp [simplexUniformFromVec, m, mins, StdSimplex.weights_subBarycenter]
  calc
    ∑ e : E, (simplexUniformFromVec g).weights e * g e
      = ∑ e : E, (∑ b ∈ mins, (Finsupp.single b (mins.card : ℝ)⁻¹ : E →₀ ℝ) e * g e) := by
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [hw, Finsupp.coe_finsetSum, Finset.sum_apply, Finset.sum_mul]
    _ = ∑ b ∈ mins, ∑ e : E, (Finsupp.single b (mins.card : ℝ)⁻¹ : E →₀ ℝ) e * g e :=
        Finset.sum_comm
    _ = ∑ b ∈ mins, (mins.card : ℝ)⁻¹ * m := by
        refine Finset.sum_congr rfl fun b hb ↦ ?_
        simp [Finsupp.single_apply, (Finset.mem_filter.mp hb).2]
    _ = m := by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
          mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hne.card_pos.ne'), one_mul]

/-- Symmetric Follow-the-Leader selector on `Convexity.StdSimplex ℝ E` assigning uniform weight
via `Convexity.StdSimplex.subBarycenter` across all experts minimizing cumulative prefix loss. -/
noncomputable def simplexUniformLeader [Nonempty E] {n : ℕ}
    (t : ℕ) (ℓ : Fin n → Convexity.StdSimplex ℝ E → ℝ) : Convexity.StdSimplex ℝ E :=
  simplexUniformFromVec (fun e : E ↦ prefixLoss ℓ t (StdSimplex.single e))

/-- `simplexUniformLeader` depends only on prefix losses strictly before round $t$. -/
theorem simplexUniformLeader_congr [Nonempty E] {n : ℕ}
    {ℓ₁ ℓ₂ : Fin n → Convexity.StdSimplex ℝ E → ℝ} {t : ℕ}
    (h : ∀ i : Fin n, i.1 < t → ℓ₁ i = ℓ₂ i) :
    simplexUniformLeader t ℓ₁ = simplexUniformLeader t ℓ₂ := by
  unfold simplexUniformLeader
  congr 1
  ext e
  exact prefixLoss_congr h (StdSimplex.single e)

/-- Prefix loss of `simplexUniformLeader` on linear expert losses equals the minimum expert
cumulative loss. -/
theorem prefixLoss_simplexUniformLeader_eq_min [Nonempty E] {n : ℕ}
    (v : Fin n → E → ℝ) (t : ℕ) :
    prefixLoss (fun i ↦ simplexLinearLoss (v i)) t
      (simplexUniformLeader t (fun i ↦ simplexLinearLoss (v i))) =
      Finset.univ.inf' Finset.univ_nonempty (fun e : E ↦ ∑ i : Fin n with i.1 < t, v i e) := by
  rw [prefixLoss_simplexLinearLoss_eq, simplexUniformLeader]
  have hfn : (fun e : E ↦ prefixLoss (fun i ↦ simplexLinearLoss (v i)) t (StdSimplex.single e)) =
      fun e : E ↦ ∑ i : Fin n with i.1 < t, v i e := by
    ext e; simp [prefixLoss_def]
  rw [hfn, sum_simplexUniformFromVec_mul]

/-- Linear loss of a nonempty subset barycenter on `Convexity.StdSimplex ℝ E`. -/
theorem simplexLinearLoss_subBarycenter_eq
    (S : Finset E) (hS : S.Nonempty) (v : E → ℝ) :
    simplexLinearLoss v (StdSimplex.subBarycenter S hS) =
      ∑ e ∈ S, (S.card : ℝ)⁻¹ * v e := by
  classical
  rw [simplexLinearLoss_def]
  have hw : (StdSimplex.subBarycenter (K := ℝ) S hS).weights =
      S.sum (fun m ↦ Finsupp.single m (S.card : ℝ)⁻¹) :=
    StdSimplex.weights_subBarycenter S hS
  calc ∑ e : E, (StdSimplex.subBarycenter S hS).weights e * v e
      = ∑ e : E, ∑ m ∈ S, (Finsupp.single m (S.card : ℝ)⁻¹ : E →₀ ℝ) e * v e :=
        Finset.sum_congr rfl fun e _ ↦ by
          rw [hw, Finsupp.coe_finsetSum, Finset.sum_apply, Finset.sum_mul]
    _ = ∑ m ∈ S, ∑ e : E, (Finsupp.single m (S.card : ℝ)⁻¹ : E →₀ ℝ) e * v e := Finset.sum_comm
    _ = ∑ m ∈ S, (S.card : ℝ)⁻¹ * v m :=
        Finset.sum_congr rfl fun m _ ↦ by simp [Finsupp.single_apply]

/-- Linear loss of `simplexUniformLeader` equals the uniform average over the set $S$ of
prefix-loss-minimizing experts. -/
theorem simplexLinearLoss_simplexUniformLeader_eq [Nonempty E]
    {n : ℕ} (v : Fin n → E → ℝ) (t : ℕ) (w : E → ℝ) (S : Finset E)
    (hS : ∀ e : E, e ∈ S ↔ (∑ i : Fin n with i.1 < t, v i e) =
      Finset.univ.inf' Finset.univ_nonempty
        (fun e' : E ↦ ∑ i : Fin n with i.1 < t, v i e')) :
    simplexLinearLoss w (simplexUniformLeader t (fun i ↦ simplexLinearLoss (v i))) =
      ∑ e ∈ S, (S.card : ℝ)⁻¹ * w e := by
  classical
  rw [simplexUniformLeader]
  have hfn : (fun e : E ↦ prefixLoss (fun i ↦ simplexLinearLoss (v i)) t
      (StdSimplex.single e)) = fun e : E ↦ ∑ i : Fin n with i.1 < t, v i e := by
    ext e; simp [prefixLoss_def]
  rw [hfn, simplexUniformFromVec]
  have hSeq : (Finset.univ.filter fun e : E ↦
      (∑ i : Fin n with i.1 < t, v i e) =
        Finset.univ.inf' Finset.univ_nonempty
          (fun e' : E ↦ ∑ i : Fin n with i.1 < t, v i e')) = S := by
    ext e; simp [hS]
  rw [simplexLinearLoss_subBarycenter_eq]
  simp only [hSeq]

/-- `simplexUniformLeader` unconditionally satisfies `IsLeaderRule` on `simplexLinearLosses E`. -/
theorem isLeaderRule_simplexUniformLeader [Nonempty E] {n : ℕ} :
    IsLeaderRule (simplexLinearLosses E) (simplexUniformLeader (E := E) (n := n)) := by
  refine ⟨fun t ℓ₁ ℓ₂ h ↦ simplexUniformLeader_congr h, fun t ℓ hℓ w ↦ ?_⟩
  choose v hv using hℓ
  have hfun : ℓ = fun i ↦ simplexLinearLoss (v i) := by
    ext i x; exact congrFun (hv i).2 x
  rw [hfun, prefixLoss_simplexUniformLeader_eq_min, ← optPrefixLoss_simplexLinearLoss_eq]
  exact optPrefixLoss_le (fun i x ↦ (simplexLinearLoss_mem_Icc (hv i).1 x).1) t w

end ExpertSimplex

end Papers.arxiv_2402_17720
