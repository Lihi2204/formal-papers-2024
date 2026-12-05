module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Apurva Dhingra, Ankur A. Kulkarni,
"Revisiting Common Randomness, No-signaling and Information Structure in Decentralized Control",
arXiv:2402.16862 (v1), https://arxiv.org/abs/2402.16862v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2402_16862/README.md.
-/

public import Papers.arxiv_2402_16862.Background

/-!
# No-Signaling and Posterior Distributions in Decentralized Control

This module formalizes Section 5 ("No-signaling and posterior distributions") of
Dhingra and Kulkarni, *Revisiting Common Randomness, No-signaling and Information Structure in
Decentralized Control* (`arXiv:2402.16862v1`), proved under standard Lean axioms.

Given a joint observation prior $P(A, B)$ and a bipartite strategy $P(X, Y \mid A, B)$, the induced
joint distribution on $A \times B \times X \times Y$ determines the observation marginals $P(A)$
and $P(B)$, the prior conditional beliefs $P(A \mid B)$ and $P(B \mid A)$, the observation-action
marginals $P(A, X)$ and $P(B, Y)$, and the posterior conditional distributions $P(A \mid B, Y)$ and
$P(B \mid A, X)$.

Proposition 5.1 establishes that a bipartite strategy $P(X, Y \mid A, B)$
satisfies the no-signaling conditions $P(X \mid A, B) = P(X \mid A)$ and
$P(Y \mid A, B) = P(Y \mid B)$ if and only if the agents' posterior beliefs about each other's
observations are invariant under conditioning on their own actions:
$$P(A \mid B, Y) = P(A \mid B), \qquad P(B \mid A, X) = P(B \mid A).$$
(The measure-theoretic `ProbabilityTheory.cond` and `InformationTheory.condMutualInfoRVReal`
formulations of Proposition 5.1 are proved in
`Papers.arxiv_2402_16862.InformationCharacterization`.)

## Main declarations
- `Papers.arxiv_2402_16862.IsObservationPrior`,
  `Papers.arxiv_2402_16862.IsStrictlyPositivePrior`:
  valid and strictly positive joint observation priors $P(A, B)$.
- `Papers.arxiv_2402_16862.priorA`, `Papers.arxiv_2402_16862.priorB`,
  `Papers.arxiv_2402_16862.priorAGivenB`, `Papers.arxiv_2402_16862.priorBGivenA`:
  observation marginals $P(A)$, $P(B)$ and conditional beliefs $P(A \mid B)$, $P(B \mid A)$.
- `Papers.arxiv_2402_16862.jointABXY`, `Papers.arxiv_2402_16862.jointAX`,
  `Papers.arxiv_2402_16862.jointBY`, `Papers.arxiv_2402_16862.posteriorAGivenBY`,
  `Papers.arxiv_2402_16862.posteriorBGivenAX`:
  induced 4-variable joint distribution $P(A, B, X, Y)$, observation-action marginals $P(A, X)$ and
  $P(B, Y)$, and posterior distributions $P(A \mid B, Y)$ and $P(B \mid A, X)$.
- `Papers.arxiv_2402_16862.IsPosteriorInvariant`:
  the posterior invariance condition requiring $P(A = a \mid B = b, Y = y) = P(A = a \mid B = b)$
  whenever $P(B = b, Y = y) \neq 0$ and $P(B = b \mid A = a, X = x) = P(B = b \mid A = a)$ whenever
  $P(A = a, X = x) \neq 0$.
- `Papers.arxiv_2402_16862.marginalY_eq_iff_posteriorAGivenBY_eq`,
  `Papers.arxiv_2402_16862.marginalX_eq_iff_posteriorBGivenAX_eq`:
  componentwise equivalences between each agent's no-signaling condition and posterior belief
  invariance.
- `Papers.arxiv_2402_16862.isNoSignalingStrategy_iff_isPosteriorInvariant`:
  Proposition 5.1, showing that under any strictly positive observation
  prior, a valid bipartite strategy is no-signaling if and only if it satisfies posterior
  invariance.
- `Papers.arxiv_2402_16862.isNoSignalingStrategy_iff_posterior_eq_of_marginal_pos`:
  unconditional form of Proposition 5.1 when all action marginals are strictly positive.

## Source correspondence
In `Active_CR_SCL_Version2.tex` (Section 5, lines 306–336) of
`arXiv:2402.16862v1`:
- Section 2.1 (line 138) & Section 5 (`\label{sec:ns}`, lines 306–315): `IsObservationPrior`,
  `IsStrictlyPositivePrior`, `priorA`, `priorB`, `priorAGivenB`, `priorBGivenA`, `jointABXY`,
  `jointAX`, `jointBY`, `posteriorAGivenBY`, `posteriorBGivenAX`, `IsPosteriorInvariant`.
- Proposition 5.1 (`\label{eq:posterior}`, lines 309–329):
  `marginalY_eq_iff_posteriorAGivenBY_eq`, `marginalX_eq_iff_posteriorBGivenAX_eq`,
  `isNoSignalingStrategy_iff_isPosteriorInvariant`,
  `IsNoSignalingStrategy.isPosteriorInvariant`,
  `isNoSignalingStrategy_iff_posterior_eq_of_marginal_pos`,
  `IsBehaviouralStrategy.isPosteriorInvariant`, `IsLocalStrategy.isPosteriorInvariant`.

## Formalization Notes
None.
-/

public section
noncomputable section

namespace Papers.arxiv_2402_16862

open scoped BigOperators

variable {A B X Y : Type*}

/-! ### Section 5.1: Observation Priors, Marginals, Conditionals, and Posteriors -/

/-- A joint table `pAB : A → B → ℝ` is a valid **observation prior** $P(A, B)$ if all its entries
are nonnegative and sum to $1$ over $(a, b) \in A \times B$. -/
def IsObservationPrior [Fintype A] [Fintype B] (pAB : A → B → ℝ) : Prop :=
  (∀ a b, 0 ≤ pAB a b) ∧ ∑ a : A, ∑ b : B, pAB a b = 1

/-- Definitional unfolding of `IsObservationPrior`. -/
lemma isObservationPrior_def [Fintype A] [Fintype B] (pAB : A → B → ℝ) :
    IsObservationPrior pAB = ((∀ a b, 0 ≤ pAB a b) ∧ ∑ a : A, ∑ b : B, pAB a b = 1) := by rfl

/-- Characterization of `IsObservationPrior` by nonnegativity and total mass $1$. -/
@[simp, grind =]
theorem isObservationPrior_iff [Fintype A] [Fintype B] {pAB : A → B → ℝ} :
    IsObservationPrior pAB ↔ (∀ a b, 0 ≤ pAB a b) ∧ ∑ a : A, ∑ b : B, pAB a b = 1 := by rfl

/-- Every entry of a valid observation prior is nonnegative. -/
theorem IsObservationPrior.nonneg [Fintype A] [Fintype B] {pAB : A → B → ℝ}
    (hp : IsObservationPrior pAB) (a : A) (b : B) : 0 ≤ pAB a b :=
  hp.1 a b

/-- The entries of a valid observation prior sum to $1$. -/
theorem IsObservationPrior.sum_eq_one [Fintype A] [Fintype B] {pAB : A → B → ℝ}
    (hp : IsObservationPrior pAB) : ∑ a : A, ∑ b : B, pAB a b = 1 :=
  hp.2

/-- The first observation alphabet $A$ is nonempty whenever a valid observation prior on
$A \times B$ exists. -/
theorem IsObservationPrior.nonempty_left [Fintype A] [Fintype B] {pAB : A → B → ℝ}
    (hp : IsObservationPrior pAB) : Nonempty A := by
  by_contra hA
  have : IsEmpty A := not_nonempty_iff.mp hA
  have h0 : (∑ a : A, ∑ b : B, pAB a b) = 0 := Finset.sum_of_isEmpty _
  linarith [hp.sum_eq_one]

/-- The second observation alphabet $B$ is nonempty whenever a valid observation prior on
$A \times B$ exists. -/
theorem IsObservationPrior.nonempty_right [Fintype A] [Fintype B] {pAB : A → B → ℝ}
    (hp : IsObservationPrior pAB) : Nonempty B := by
  by_contra hB
  have : IsEmpty B := not_nonempty_iff.mp hB
  have h0 : (∑ a : A, ∑ b : B, pAB a b) = 0 :=
    Finset.sum_eq_zero fun a _ ↦ Finset.sum_of_isEmpty _
  linarith [hp.sum_eq_one]

/-- A joint observation prior `pAB : A → B → ℝ` is **strictly positive** if it is a valid
observation prior and $P(A = a, B = b) > 0$ for all $(a, b) \in A \times B$. -/
def IsStrictlyPositivePrior [Fintype A] [Fintype B] (pAB : A → B → ℝ) : Prop :=
  IsObservationPrior pAB ∧ ∀ a b, 0 < pAB a b

/-- Definitional unfolding of `IsStrictlyPositivePrior`. -/
lemma isStrictlyPositivePrior_def [Fintype A] [Fintype B] (pAB : A → B → ℝ) :
    IsStrictlyPositivePrior pAB = (IsObservationPrior pAB ∧ ∀ a b, 0 < pAB a b) := by rfl

/-- Characterization of `IsStrictlyPositivePrior`. -/
@[simp, grind =]
theorem isStrictlyPositivePrior_iff [Fintype A] [Fintype B] {pAB : A → B → ℝ} :
    IsStrictlyPositivePrior pAB ↔ IsObservationPrior pAB ∧ ∀ a b, 0 < pAB a b := by rfl

/-- Every strictly positive prior is a valid observation prior. -/
theorem IsStrictlyPositivePrior.isObservationPrior [Fintype A] [Fintype B] {pAB : A → B → ℝ}
    (hp : IsStrictlyPositivePrior pAB) : IsObservationPrior pAB :=
  hp.1

/-- Every entry of a strictly positive prior is strictly positive. -/
theorem IsStrictlyPositivePrior.pos [Fintype A] [Fintype B] {pAB : A → B → ℝ}
    (hp : IsStrictlyPositivePrior pAB) (a : A) (b : B) : 0 < pAB a b :=
  hp.2 a b

/-- Every entry of a strictly positive prior is nonzero. -/
theorem IsStrictlyPositivePrior.ne_zero [Fintype A] [Fintype B] {pAB : A → B → ℝ}
    (hp : IsStrictlyPositivePrior pAB) (a : A) (b : B) : pAB a b ≠ 0 :=
  (hp.pos a b).ne'

/-- The first observation alphabet $A$ is nonempty under a strictly positive prior. -/
theorem IsStrictlyPositivePrior.nonempty_left [Fintype A] [Fintype B] {pAB : A → B → ℝ}
    (hp : IsStrictlyPositivePrior pAB) : Nonempty A :=
  hp.isObservationPrior.nonempty_left

/-- The second observation alphabet $B$ is nonempty under a strictly positive prior. -/
theorem IsStrictlyPositivePrior.nonempty_right [Fintype A] [Fintype B] {pAB : A → B → ℝ}
    (hp : IsStrictlyPositivePrior pAB) : Nonempty B :=
  hp.isObservationPrior.nonempty_right

/-- First-agent observation marginal $P(A = a) = \sum_{b \in B} P(A = a, B = b)$. -/
def priorA [Fintype B] (pAB : A → B → ℝ) (a : A) : ℝ :=
  ∑ b : B, pAB a b

/-- Definitional unfolding of `priorA`. -/
lemma priorA_def [Fintype B] (pAB : A → B → ℝ) :
    priorA pAB = fun a ↦ ∑ b : B, pAB a b := by rfl

/-- Evaluation of `priorA` as a sum over $B$. -/
@[simp, grind =]
theorem priorA_apply [Fintype B] (pAB : A → B → ℝ) (a : A) :
    priorA pAB a = ∑ b : B, pAB a b := by rfl

/-- The first-agent observation marginal of a valid observation prior is nonnegative. -/
theorem IsObservationPrior.priorA_nonneg [Fintype A] [Fintype B] {pAB : A → B → ℝ}
    (hp : IsObservationPrior pAB) (a : A) : 0 ≤ priorA pAB a :=
  Finset.sum_nonneg fun b _ ↦ hp.nonneg a b

/-- The first-agent observation marginal of a valid observation prior sums to $1$ over $A$. -/
theorem IsObservationPrior.sum_priorA_eq_one [Fintype A] [Fintype B] {pAB : A → B → ℝ}
    (hp : IsObservationPrior pAB) : ∑ a : A, priorA pAB a = 1 :=
  hp.sum_eq_one

/-- Under a strictly positive prior, every first-agent observation marginal $P(A = a)$ is strictly
positive. -/
theorem IsStrictlyPositivePrior.priorA_pos [Fintype A] [Fintype B] {pAB : A → B → ℝ}
    (hp : IsStrictlyPositivePrior pAB) (a : A) : 0 < priorA pAB a := by
  obtain ⟨b₀⟩ := hp.nonempty_right
  exact Finset.sum_pos' (fun b _ ↦ hp.isObservationPrior.nonneg a b)
    ⟨b₀, Finset.mem_univ b₀, hp.pos a b₀⟩

/-- Under a strictly positive prior, every first-agent observation marginal $P(A = a)$ is
nonzero. -/
theorem IsStrictlyPositivePrior.priorA_ne_zero [Fintype A] [Fintype B] {pAB : A → B → ℝ}
    (hp : IsStrictlyPositivePrior pAB) (a : A) : priorA pAB a ≠ 0 :=
  (hp.priorA_pos a).ne'

/-- Second-agent observation marginal $P(B = b) = \sum_{a \in A} P(A = a, B = b)$. -/
def priorB [Fintype A] (pAB : A → B → ℝ) (b : B) : ℝ :=
  ∑ a : A, pAB a b

/-- Definitional unfolding of `priorB`. -/
lemma priorB_def [Fintype A] (pAB : A → B → ℝ) :
    priorB pAB = fun b ↦ ∑ a : A, pAB a b := by rfl

/-- Evaluation of `priorB` as a sum over $A$. -/
@[simp, grind =]
theorem priorB_apply [Fintype A] (pAB : A → B → ℝ) (b : B) :
    priorB pAB b = ∑ a : A, pAB a b := by rfl

/-- The second-agent observation marginal of a valid observation prior is nonnegative. -/
theorem IsObservationPrior.priorB_nonneg [Fintype A] [Fintype B] {pAB : A → B → ℝ}
    (hp : IsObservationPrior pAB) (b : B) : 0 ≤ priorB pAB b :=
  Finset.sum_nonneg fun a _ ↦ hp.nonneg a b

/-- The second-agent observation marginal of a valid observation prior sums to $1$ over $B$. -/
theorem IsObservationPrior.sum_priorB_eq_one [Fintype A] [Fintype B] {pAB : A → B → ℝ}
    (hp : IsObservationPrior pAB) : ∑ b : B, priorB pAB b = 1 := by
  simp only [priorB_apply]
  rw [Finset.sum_comm]
  exact hp.sum_eq_one

/-- Under a strictly positive prior, every second-agent observation marginal $P(B = b)$ is strictly
positive. -/
theorem IsStrictlyPositivePrior.priorB_pos [Fintype A] [Fintype B] {pAB : A → B → ℝ}
    (hp : IsStrictlyPositivePrior pAB) (b : B) : 0 < priorB pAB b := by
  obtain ⟨a₀⟩ := hp.nonempty_left
  exact Finset.sum_pos' (fun a _ ↦ hp.isObservationPrior.nonneg a b)
    ⟨a₀, Finset.mem_univ a₀, hp.pos a₀ b⟩

/-- Under a strictly positive prior, every second-agent observation marginal $P(B = b)$ is
nonzero. -/
theorem IsStrictlyPositivePrior.priorB_ne_zero [Fintype A] [Fintype B] {pAB : A → B → ℝ}
    (hp : IsStrictlyPositivePrior pAB) (b : B) : priorB pAB b ≠ 0 :=
  (hp.priorB_pos b).ne'

/-- Prior conditional probability $P(A = a \mid B = b) = P(A = a, B = b) / P(B = b)$ of the first
agent's observation given the second agent's observation. -/
def priorAGivenB [Fintype A] (pAB : A → B → ℝ) (a : A) (b : B) : ℝ :=
  pAB a b / priorB pAB b

/-- Definitional unfolding of `priorAGivenB`. -/
lemma priorAGivenB_def [Fintype A] (pAB : A → B → ℝ) :
    priorAGivenB pAB = fun a b ↦ pAB a b / priorB pAB b := by rfl

/-- Evaluation of `priorAGivenB`. -/
@[simp, grind =]
theorem priorAGivenB_apply [Fintype A] (pAB : A → B → ℝ) (a : A) (b : B) :
    priorAGivenB pAB a b = pAB a b / priorB pAB b := by rfl

/-- Under a valid observation prior, $P(A = a \mid B = b) \ge 0$. -/
theorem IsObservationPrior.priorAGivenB_nonneg [Fintype A] [Fintype B] {pAB : A → B → ℝ}
    (hp : IsObservationPrior pAB) (a : A) (b : B) : 0 ≤ priorAGivenB pAB a b :=
  div_nonneg (hp.nonneg a b) (hp.priorB_nonneg b)

/-- Product rule $P(A = a \mid B = b) P(B = b) = P(A = a, B = b)$ when $P(B = b) \neq 0$. -/
theorem priorAGivenB_mul_priorB [Fintype A] (pAB : A → B → ℝ) (a : A) {b : B}
    (hb : priorB pAB b ≠ 0) :
    priorAGivenB pAB a b * priorB pAB b = pAB a b :=
  div_mul_cancel₀ (pAB a b) hb

/-- The conditional distribution $P(A = a \mid B = b)$ sums to $1$ over $a \in A$ whenever
$P(B = b) \neq 0$. -/
theorem sum_priorAGivenB_eq_one [Fintype A] (pAB : A → B → ℝ) {b : B}
    (hb : priorB pAB b ≠ 0) :
    ∑ a : A, priorAGivenB pAB a b = 1 := by
  simp only [priorAGivenB_apply, ← Finset.sum_div]
  exact div_self hb

/-- Under a strictly positive prior, $P(A = a \mid B = b)$ sums to $1$ over $a \in A$ for every
$b \in B$. -/
theorem IsStrictlyPositivePrior.sum_priorAGivenB_eq_one [Fintype A] [Fintype B]
    {pAB : A → B → ℝ} (hp : IsStrictlyPositivePrior pAB) (b : B) :
    ∑ a : A, priorAGivenB pAB a b = 1 :=
  Papers.arxiv_2402_16862.sum_priorAGivenB_eq_one pAB (hp.priorB_ne_zero b)

/-- Prior conditional probability $P(B = b \mid A = a) = P(A = a, B = b) / P(A = a)$ of the second
agent's observation given the first agent's observation. -/
def priorBGivenA [Fintype B] (pAB : A → B → ℝ) (b : B) (a : A) : ℝ :=
  pAB a b / priorA pAB a

/-- Definitional unfolding of `priorBGivenA`. -/
lemma priorBGivenA_def [Fintype B] (pAB : A → B → ℝ) :
    priorBGivenA pAB = fun b a ↦ pAB a b / priorA pAB a := by rfl

/-- Evaluation of `priorBGivenA`. -/
@[simp, grind =]
theorem priorBGivenA_apply [Fintype B] (pAB : A → B → ℝ) (b : B) (a : A) :
    priorBGivenA pAB b a = pAB a b / priorA pAB a := by rfl

/-- Under a valid observation prior, $P(B = b \mid A = a) \ge 0$. -/
theorem IsObservationPrior.priorBGivenA_nonneg [Fintype A] [Fintype B] {pAB : A → B → ℝ}
    (hp : IsObservationPrior pAB) (b : B) (a : A) : 0 ≤ priorBGivenA pAB b a :=
  div_nonneg (hp.nonneg a b) (hp.priorA_nonneg a)

/-- Product rule $P(B = b \mid A = a) P(A = a) = P(A = a, B = b)$ when $P(A = a) \neq 0$. -/
theorem priorBGivenA_mul_priorA [Fintype B] (pAB : A → B → ℝ) (b : B) {a : A}
    (ha : priorA pAB a ≠ 0) :
    priorBGivenA pAB b a * priorA pAB a = pAB a b :=
  div_mul_cancel₀ (pAB a b) ha

/-- The conditional distribution $P(B = b \mid A = a)$ sums to $1$ over $b \in B$ whenever
$P(A = a) \neq 0$. -/
theorem sum_priorBGivenA_eq_one [Fintype B] (pAB : A → B → ℝ) {a : A}
    (ha : priorA pAB a ≠ 0) :
    ∑ b : B, priorBGivenA pAB b a = 1 := by
  simp only [priorBGivenA_apply, ← Finset.sum_div]
  exact div_self ha

/-- Under a strictly positive prior, $P(B = b \mid A = a)$ sums to $1$ over $b \in B$ for every
$a \in A$. -/
theorem IsStrictlyPositivePrior.sum_priorBGivenA_eq_one [Fintype A] [Fintype B]
    {pAB : A → B → ℝ} (hp : IsStrictlyPositivePrior pAB) (a : A) :
    ∑ b : B, priorBGivenA pAB b a = 1 :=
  Papers.arxiv_2402_16862.sum_priorBGivenA_eq_one pAB (hp.priorA_ne_zero a)

/-- The 4-variable joint distribution
$P(A = a, B = b, X = x, Y = y) = P(A = a, B = b) P(x, y \mid a, b)$ induced by an observation prior
`pAB` and a bipartite strategy `P`. -/
def jointABXY (pAB : A → B → ℝ) (P : BipartiteStrategy A B X Y)
    (a : A) (b : B) (x : X) (y : Y) : ℝ :=
  pAB a b * P a b x y

/-- Definitional unfolding of `jointABXY`. -/
lemma jointABXY_def (pAB : A → B → ℝ) (P : BipartiteStrategy A B X Y) :
    jointABXY pAB P = fun a b x y ↦ pAB a b * P a b x y := by rfl

/-- Evaluation of `jointABXY`. -/
@[simp, grind =]
theorem jointABXY_apply (pAB : A → B → ℝ) (P : BipartiteStrategy A B X Y)
    (a : A) (b : B) (x : X) (y : Y) :
    jointABXY pAB P a b x y = pAB a b * P a b x y := by rfl

/-- Under a valid observation prior and valid bipartite strategy, all entries of `jointABXY` are
nonnegative. -/
theorem IsObservationPrior.jointABXY_nonneg [Fintype A] [Fintype B] [Fintype X] [Fintype Y]
    {pAB : A → B → ℝ} (hp : IsObservationPrior pAB)
    {P : BipartiteStrategy A B X Y} (hP : IsBipartiteStrategy P)
    (a : A) (b : B) (x : X) (y : Y) :
    0 ≤ jointABXY pAB P a b x y :=
  mul_nonneg (hp.nonneg a b) (hP.nonneg a b x y)

/-- Under a valid observation prior and valid bipartite strategy, `jointABXY` normalizes to $1$
over $A \times B \times X \times Y$. -/
theorem IsObservationPrior.sum_jointABXY_eq_one [Fintype A] [Fintype B] [Fintype X] [Fintype Y]
    {pAB : A → B → ℝ} (hp : IsObservationPrior pAB)
    {P : BipartiteStrategy A B X Y} (hP : IsBipartiteStrategy P) :
    ∑ a : A, ∑ b : B, ∑ x : X, ∑ y : Y, jointABXY pAB P a b x y = 1 := by
  simp_rw [jointABXY_apply, ← Finset.mul_sum, hP.sum_eq_one, mul_one]
  exact hp.sum_eq_one

/-- First-agent observation-action joint marginal
$P(A = a, X = x) = \sum_{b \in B} P(A = a, B = b) P(X = x \mid A = a, B = b)$. -/
def jointAX [Fintype B] [Fintype Y] (pAB : A → B → ℝ) (P : BipartiteStrategy A B X Y)
    (a : A) (x : X) : ℝ :=
  ∑ b : B, pAB a b * marginalX P a b x

/-- Definitional unfolding of `jointAX`. -/
lemma jointAX_def [Fintype B] [Fintype Y] (pAB : A → B → ℝ) (P : BipartiteStrategy A B X Y) :
    jointAX pAB P = fun a x ↦ ∑ b : B, pAB a b * marginalX P a b x := by rfl

/-- Evaluation of `jointAX`. -/
@[simp, grind =]
theorem jointAX_apply [Fintype B] [Fintype Y] (pAB : A → B → ℝ) (P : BipartiteStrategy A B X Y)
    (a : A) (x : X) :
    jointAX pAB P a x = ∑ b : B, pAB a b * marginalX P a b x := by rfl

/-- `jointAX` is the marginal of the 4-variable joint distribution `jointABXY` over $(b, y)$. -/
theorem jointAX_eq_sum_jointABXY [Fintype B] [Fintype Y]
    (pAB : A → B → ℝ) (P : BipartiteStrategy A B X Y) (a : A) (x : X) :
    jointAX pAB P a x = ∑ b : B, ∑ y : Y, jointABXY pAB P a b x y := by
  simp_rw [jointAX_apply, marginalX_apply, jointABXY_apply, Finset.mul_sum]

/-- Under a valid observation prior and valid bipartite strategy, $P(A = a, X = x) \ge 0$. -/
theorem IsObservationPrior.jointAX_nonneg [Fintype A] [Fintype B] [Fintype X] [Fintype Y]
    {pAB : A → B → ℝ} (hp : IsObservationPrior pAB)
    {P : BipartiteStrategy A B X Y} (hP : IsBipartiteStrategy P) (a : A) (x : X) :
    0 ≤ jointAX pAB P a x :=
  Finset.sum_nonneg fun b _ ↦ mul_nonneg (hp.nonneg a b) (hP.marginalX_nonneg a b x)

/-- Summing $P(A = a, X = x)$ over $x \in X$ recovers the observation marginal $P(A = a)$. -/
theorem IsBipartiteStrategy.sum_jointAX_eq_priorA [Fintype B] [Fintype X] [Fintype Y]
    (pAB : A → B → ℝ) {P : BipartiteStrategy A B X Y} (hP : IsBipartiteStrategy P) (a : A) :
    ∑ x : X, jointAX pAB P a x = priorA pAB a := by
  simp only [jointAX_apply, priorA_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← Finset.mul_sum, hP.sum_marginalX_eq_one a b, mul_one]

/-- Under a strictly positive prior and valid strategy, $P(A = a, X = x) = 0$ if and only if
$P(X = x \mid A = a, B = b) = 0$ for all $b \in B$. -/
theorem IsStrictlyPositivePrior.jointAX_eq_zero_iff [Fintype A] [Fintype B] [Fintype X] [Fintype Y]
    {pAB : A → B → ℝ} (hp : IsStrictlyPositivePrior pAB)
    {P : BipartiteStrategy A B X Y} (hP : IsBipartiteStrategy P) (a : A) (x : X) :
    jointAX pAB P a x = 0 ↔ ∀ b : B, marginalX P a b x = 0 := by
  rw [jointAX_apply, Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
    mul_nonneg (hp.isObservationPrior.nonneg a b) (hP.marginalX_nonneg a b x)]
  refine ⟨fun h b ↦ ?_, fun h b _ ↦ by rw [h b, mul_zero]⟩
  exact (mul_eq_zero.mp (h b (Finset.mem_univ b))).resolve_left (hp.ne_zero a b)

/-- Under a strictly positive prior and valid strategy, if $P(X = x \mid A = a, B = b) > 0$ for
some $b \in B$, then $P(A = a, X = x) > 0$. -/
theorem IsStrictlyPositivePrior.jointAX_pos_of_marginalX_pos
    [Fintype A] [Fintype B] [Fintype X] [Fintype Y]
    {pAB : A → B → ℝ} (hp : IsStrictlyPositivePrior pAB)
    {P : BipartiteStrategy A B X Y} (hP : IsBipartiteStrategy P)
    {a : A} {b : B} {x : X} (hx : 0 < marginalX P a b x) :
    0 < jointAX pAB P a x :=
  Finset.sum_pos' (fun b' _ ↦
    mul_nonneg (hp.isObservationPrior.nonneg a b') (hP.marginalX_nonneg a b' x))
    ⟨b, Finset.mem_univ b, mul_pos (hp.pos a b) hx⟩

/-- For a no-signaling strategy, $P(A = a, X = x) = P(A = a) P(X = x \mid A = a, B = b)$ for every
$b \in B$. -/
theorem IsNoSignalingStrategy.jointAX_eq_priorA_mul_marginalX [Fintype B] [Fintype X] [Fintype Y]
    (pAB : A → B → ℝ) {P : BipartiteStrategy A B X Y} (hP : IsNoSignalingStrategy P)
    (a : A) (b : B) (x : X) :
    jointAX pAB P a x = priorA pAB a * marginalX P a b x := by
  rw [jointAX_apply, priorA_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun b' _ ↦ by rw [hP.marginalX_eq a b' b x]

/-- Second-agent observation-action joint marginal
$P(B = b, Y = y) = \sum_{a \in A} P(A = a, B = b) P(Y = y \mid A = a, B = b)$. -/
def jointBY [Fintype A] [Fintype X] (pAB : A → B → ℝ) (P : BipartiteStrategy A B X Y)
    (b : B) (y : Y) : ℝ :=
  ∑ a : A, pAB a b * marginalY P a b y

/-- Definitional unfolding of `jointBY`. -/
lemma jointBY_def [Fintype A] [Fintype X] (pAB : A → B → ℝ) (P : BipartiteStrategy A B X Y) :
    jointBY pAB P = fun b y ↦ ∑ a : A, pAB a b * marginalY P a b y := by rfl

/-- Evaluation of `jointBY`. -/
@[simp, grind =]
theorem jointBY_apply [Fintype A] [Fintype X] (pAB : A → B → ℝ) (P : BipartiteStrategy A B X Y)
    (b : B) (y : Y) :
    jointBY pAB P b y = ∑ a : A, pAB a b * marginalY P a b y := by rfl

/-- `jointBY` is the marginal of the 4-variable joint distribution `jointABXY` over $(a, x)$. -/
theorem jointBY_eq_sum_jointABXY [Fintype A] [Fintype X]
    (pAB : A → B → ℝ) (P : BipartiteStrategy A B X Y) (b : B) (y : Y) :
    jointBY pAB P b y = ∑ a : A, ∑ x : X, jointABXY pAB P a b x y := by
  simp_rw [jointBY_apply, marginalY_apply, jointABXY_apply, Finset.mul_sum]

/-- Under a valid observation prior and valid bipartite strategy, $P(B = b, Y = y) \ge 0$. -/
theorem IsObservationPrior.jointBY_nonneg [Fintype A] [Fintype B] [Fintype X] [Fintype Y]
    {pAB : A → B → ℝ} (hp : IsObservationPrior pAB)
    {P : BipartiteStrategy A B X Y} (hP : IsBipartiteStrategy P) (b : B) (y : Y) :
    0 ≤ jointBY pAB P b y :=
  Finset.sum_nonneg fun a _ ↦ mul_nonneg (hp.nonneg a b) (hP.marginalY_nonneg a b y)

/-- Summing $P(B = b, Y = y)$ over $y \in Y$ recovers the observation marginal $P(B = b)$. -/
theorem IsBipartiteStrategy.sum_jointBY_eq_priorB [Fintype A] [Fintype X] [Fintype Y]
    (pAB : A → B → ℝ) {P : BipartiteStrategy A B X Y} (hP : IsBipartiteStrategy P) (b : B) :
    ∑ y : Y, jointBY pAB P b y = priorB pAB b := by
  simp only [jointBY_apply, priorB_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.mul_sum, hP.sum_marginalY_eq_one a b, mul_one]

/-- Under a strictly positive prior and valid strategy, $P(B = b, Y = y) = 0$ if and only if
$P(Y = y \mid A = a, B = b) = 0$ for all $a \in A$. -/
theorem IsStrictlyPositivePrior.jointBY_eq_zero_iff [Fintype A] [Fintype B] [Fintype X] [Fintype Y]
    {pAB : A → B → ℝ} (hp : IsStrictlyPositivePrior pAB)
    {P : BipartiteStrategy A B X Y} (hP : IsBipartiteStrategy P) (b : B) (y : Y) :
    jointBY pAB P b y = 0 ↔ ∀ a : A, marginalY P a b y = 0 := by
  rw [jointBY_apply, Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
    mul_nonneg (hp.isObservationPrior.nonneg a b) (hP.marginalY_nonneg a b y)]
  refine ⟨fun h a ↦ ?_, fun h a _ ↦ by rw [h a, mul_zero]⟩
  exact (mul_eq_zero.mp (h a (Finset.mem_univ a))).resolve_left (hp.ne_zero a b)

/-- Under a strictly positive prior and valid strategy, if $P(Y = y \mid A = a, B = b) > 0$ for
some $a \in A$, then $P(B = b, Y = y) > 0$. -/
theorem IsStrictlyPositivePrior.jointBY_pos_of_marginalY_pos
    [Fintype A] [Fintype B] [Fintype X] [Fintype Y]
    {pAB : A → B → ℝ} (hp : IsStrictlyPositivePrior pAB)
    {P : BipartiteStrategy A B X Y} (hP : IsBipartiteStrategy P)
    {a : A} {b : B} {y : Y} (hy : 0 < marginalY P a b y) :
    0 < jointBY pAB P b y :=
  Finset.sum_pos' (fun a' _ ↦
    mul_nonneg (hp.isObservationPrior.nonneg a' b) (hP.marginalY_nonneg a' b y))
    ⟨a, Finset.mem_univ a, mul_pos (hp.pos a b) hy⟩

/-- For a no-signaling strategy, $P(B = b, Y = y) = P(B = b) P(Y = y \mid A = a, B = b)$ for every
$a \in A$. -/
theorem IsNoSignalingStrategy.jointBY_eq_priorB_mul_marginalY [Fintype A] [Fintype X] [Fintype Y]
    (pAB : A → B → ℝ) {P : BipartiteStrategy A B X Y} (hP : IsNoSignalingStrategy P)
    (a : A) (b : B) (y : Y) :
    jointBY pAB P b y = priorB pAB b * marginalY P a b y := by
  rw [jointBY_apply, priorB_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a' _ ↦ by rw [hP.marginalY_eq a' a b y]

/-- Second agent's posterior distribution about the first agent's observation given
$(B = b, Y = y)$:
$P(A = a \mid B = b, Y = y) = P(A = a, B = b) P(Y = y \mid A = a, B = b) / P(B = b, Y = y)$. -/
def posteriorAGivenBY [Fintype A] [Fintype X] (pAB : A → B → ℝ) (P : BipartiteStrategy A B X Y)
    (a : A) (b : B) (y : Y) : ℝ :=
  (pAB a b * marginalY P a b y) / jointBY pAB P b y

/-- Definitional unfolding of `posteriorAGivenBY`. -/
lemma posteriorAGivenBY_def [Fintype A] [Fintype X]
    (pAB : A → B → ℝ) (P : BipartiteStrategy A B X Y) :
    posteriorAGivenBY pAB P = fun a b y ↦ (pAB a b * marginalY P a b y) / jointBY pAB P b y := by
  rfl

/-- Evaluation of `posteriorAGivenBY`. -/
@[simp, grind =]
theorem posteriorAGivenBY_apply [Fintype A] [Fintype X]
    (pAB : A → B → ℝ) (P : BipartiteStrategy A B X Y) (a : A) (b : B) (y : Y) :
    posteriorAGivenBY pAB P a b y = (pAB a b * marginalY P a b y) / jointBY pAB P b y := by rfl

/-- Under a valid observation prior and valid bipartite strategy,
$P(A = a \mid B = b, Y = y) \ge 0$. -/
theorem IsObservationPrior.posteriorAGivenBY_nonneg [Fintype A] [Fintype B] [Fintype X] [Fintype Y]
    {pAB : A → B → ℝ} (hp : IsObservationPrior pAB)
    {P : BipartiteStrategy A B X Y} (hP : IsBipartiteStrategy P) (a : A) (b : B) (y : Y) :
    0 ≤ posteriorAGivenBY pAB P a b y :=
  div_nonneg (mul_nonneg (hp.nonneg a b) (hP.marginalY_nonneg a b y)) (hp.jointBY_nonneg hP b y)

/-- The posterior distribution $P(A = a \mid B = b, Y = y)$ sums to $1$ over $a \in A$ whenever
$P(B = b, Y = y) \neq 0$. -/
theorem sum_posteriorAGivenBY_eq_one [Fintype A] [Fintype X]
    (pAB : A → B → ℝ) (P : BipartiteStrategy A B X Y) {b : B} {y : Y}
    (hby : jointBY pAB P b y ≠ 0) :
    ∑ a : A, posteriorAGivenBY pAB P a b y = 1 := by
  simp only [posteriorAGivenBY_apply, ← Finset.sum_div]
  exact div_self hby

/-- First agent's posterior distribution about the second agent's observation given
$(A = a, X = x)$:
$P(B = b \mid A = a, X = x) = P(A = a, B = b) P(X = x \mid A = a, B = b) / P(A = a, X = x)$. -/
def posteriorBGivenAX [Fintype B] [Fintype Y] (pAB : A → B → ℝ) (P : BipartiteStrategy A B X Y)
    (b : B) (a : A) (x : X) : ℝ :=
  (pAB a b * marginalX P a b x) / jointAX pAB P a x

/-- Definitional unfolding of `posteriorBGivenAX`. -/
lemma posteriorBGivenAX_def [Fintype B] [Fintype Y]
    (pAB : A → B → ℝ) (P : BipartiteStrategy A B X Y) :
    posteriorBGivenAX pAB P = fun b a x ↦ (pAB a b * marginalX P a b x) / jointAX pAB P a x := by
  rfl

/-- Evaluation of `posteriorBGivenAX`. -/
@[simp, grind =]
theorem posteriorBGivenAX_apply [Fintype B] [Fintype Y]
    (pAB : A → B → ℝ) (P : BipartiteStrategy A B X Y) (b : B) (a : A) (x : X) :
    posteriorBGivenAX pAB P b a x = (pAB a b * marginalX P a b x) / jointAX pAB P a x := by rfl

/-- Under a valid observation prior and valid bipartite strategy,
$P(B = b \mid A = a, X = x) \ge 0$. -/
theorem IsObservationPrior.posteriorBGivenAX_nonneg [Fintype A] [Fintype B] [Fintype X] [Fintype Y]
    {pAB : A → B → ℝ} (hp : IsObservationPrior pAB)
    {P : BipartiteStrategy A B X Y} (hP : IsBipartiteStrategy P) (b : B) (a : A) (x : X) :
    0 ≤ posteriorBGivenAX pAB P b a x :=
  div_nonneg (mul_nonneg (hp.nonneg a b) (hP.marginalX_nonneg a b x)) (hp.jointAX_nonneg hP a x)

/-- The posterior distribution $P(B = b \mid A = a, X = x)$ sums to $1$ over $b \in B$ whenever
$P(A = a, X = x) \neq 0$. -/
theorem sum_posteriorBGivenAX_eq_one [Fintype B] [Fintype Y]
    (pAB : A → B → ℝ) (P : BipartiteStrategy A B X Y) {a : A} {x : X}
    (hax : jointAX pAB P a x ≠ 0) :
    ∑ b : B, posteriorBGivenAX pAB P b a x = 1 := by
  simp only [posteriorBGivenAX_apply, ← Finset.sum_div]
  exact div_self hax

/-- A bipartite strategy `P` is **posterior-invariant** with respect to an observation prior `pAB`
if conditioning on any positive-probability observation-action realization leaves each agent's
posterior belief about the other agent's observation equal to the prior conditional belief:
- $P(A = a \mid B = b, Y = y) = P(A = a \mid B = b)$ whenever $P(B = b, Y = y) \neq 0$, and
- $P(B = b \mid A = a, X = x) = P(B = b \mid A = a)$ whenever $P(A = a, X = x) \neq 0$. -/
def IsPosteriorInvariant [Fintype A] [Fintype B] [Fintype X] [Fintype Y]
    (pAB : A → B → ℝ) (P : BipartiteStrategy A B X Y) : Prop :=
  (∀ a b y, jointBY pAB P b y ≠ 0 → posteriorAGivenBY pAB P a b y = priorAGivenB pAB a b) ∧
    (∀ a b x, jointAX pAB P a x ≠ 0 → posteriorBGivenAX pAB P b a x = priorBGivenA pAB b a)

/-- Definitional unfolding of `IsPosteriorInvariant`. -/
lemma isPosteriorInvariant_def [Fintype A] [Fintype B] [Fintype X] [Fintype Y]
    (pAB : A → B → ℝ) (P : BipartiteStrategy A B X Y) :
    IsPosteriorInvariant pAB P =
      ((∀ a b y, jointBY pAB P b y ≠ 0 → posteriorAGivenBY pAB P a b y = priorAGivenB pAB a b) ∧
        (∀ a b x, jointAX pAB P a x ≠ 0 →
          posteriorBGivenAX pAB P b a x = priorBGivenA pAB b a)) := by rfl

/-- Characterization of `IsPosteriorInvariant`. -/
@[simp, grind =]
theorem isPosteriorInvariant_iff [Fintype A] [Fintype B] [Fintype X] [Fintype Y]
    {pAB : A → B → ℝ} {P : BipartiteStrategy A B X Y} :
    IsPosteriorInvariant pAB P ↔
      (∀ a b y, jointBY pAB P b y ≠ 0 → posteriorAGivenBY pAB P a b y = priorAGivenB pAB a b) ∧
        (∀ a b x, jointAX pAB P a x ≠ 0 →
          posteriorBGivenAX pAB P b a x = priorBGivenA pAB b a) := by rfl

/-- First component of `IsPosteriorInvariant`: $P(A = a \mid B = b, Y = y) = P(A = a \mid B = b)$
whenever $P(B = b, Y = y) \neq 0$. -/
theorem IsPosteriorInvariant.posteriorAGivenBY_eq [Fintype A] [Fintype B] [Fintype X] [Fintype Y]
    {pAB : A → B → ℝ} {P : BipartiteStrategy A B X Y} (h : IsPosteriorInvariant pAB P)
    (a : A) (b : B) (y : Y) (hby : jointBY pAB P b y ≠ 0) :
    posteriorAGivenBY pAB P a b y = priorAGivenB pAB a b :=
  h.1 a b y hby

/-- Second component of `IsPosteriorInvariant`: $P(B = b \mid A = a, X = x) = P(B = b \mid A = a)$
whenever $P(A = a, X = x) \neq 0$. -/
theorem IsPosteriorInvariant.posteriorBGivenAX_eq [Fintype A] [Fintype B] [Fintype X] [Fintype Y]
    {pAB : A → B → ℝ} {P : BipartiteStrategy A B X Y} (h : IsPosteriorInvariant pAB P)
    (a : A) (b : B) (x : X) (hax : jointAX pAB P a x ≠ 0) :
    posteriorBGivenAX pAB P b a x = priorBGivenA pAB b a :=
  h.2 a b x hax

/-! ### Section 5.2: Equivalence of No-Signaling and Posterior Invariance -/

/-- Under any strictly positive observation prior `pAB`, a valid bipartite strategy `P` has
second-agent marginal $P(Y \mid A, B)$ independent of $A$ if and only if
$P(A = a \mid B = b, Y = y) = P(A = a \mid B = b)$ whenever $P(B = b, Y = y) \neq 0$. -/
theorem marginalY_eq_iff_posteriorAGivenBY_eq [Fintype A] [Fintype B] [Fintype X] [Fintype Y]
    {pAB : A → B → ℝ} (hp : IsStrictlyPositivePrior pAB)
    {P : BipartiteStrategy A B X Y} (hP : IsBipartiteStrategy P) :
    (∀ a a' b y, marginalY P a b y = marginalY P a' b y) ↔
      (∀ a b y, jointBY pAB P b y ≠ 0 → posteriorAGivenBY pAB P a b y = priorAGivenB pAB a b) := by
  constructor
  · intro hNSY a b y hby
    have hjoint : jointBY pAB P b y = priorB pAB b * marginalY P a b y := by
      rw [jointBY_apply, priorB_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun a' _ ↦ by rw [hNSY a' a b y]
    have hmY_ne : marginalY P a b y ≠ 0 := fun h0 ↦ hby (by rw [hjoint, h0, mul_zero])
    rw [posteriorAGivenBY_apply, priorAGivenB_apply, hjoint,
      mul_div_mul_right (pAB a b) (priorB pAB b) hmY_ne]
  · intro hPost a a' b y
    by_cases hby : jointBY pAB P b y = 0
    · have hall := (hp.jointBY_eq_zero_iff hP b y).mp hby
      rw [hall a, hall a']
    · have hb_ne : priorB pAB b ≠ 0 := hp.priorB_ne_zero b
      have h1 : marginalY P a b y = jointBY pAB P b y / priorB pAB b := by
        have ha := hPost a b y hby
        rw [posteriorAGivenBY_apply, priorAGivenB_apply, div_eq_iff hby] at ha
        exact mul_left_cancel₀ (hp.ne_zero a b) (by
          rw [ha, div_mul_eq_mul_div, mul_div_assoc])
      have h2 : marginalY P a' b y = jointBY pAB P b y / priorB pAB b := by
        have ha' := hPost a' b y hby
        rw [posteriorAGivenBY_apply, priorAGivenB_apply, div_eq_iff hby] at ha'
        exact mul_left_cancel₀ (hp.ne_zero a' b) (by
          rw [ha', div_mul_eq_mul_div, mul_div_assoc])
      exact h1.trans h2.symm

/-- Under any strictly positive observation prior `pAB`, a valid bipartite strategy `P` has
first-agent marginal $P(X \mid A, B)$ independent of $B$ if and only if
$P(B = b \mid A = a, X = x) = P(B = b \mid A = a)$ whenever $P(A = a, X = x) \neq 0$. -/
theorem marginalX_eq_iff_posteriorBGivenAX_eq [Fintype A] [Fintype B] [Fintype X] [Fintype Y]
    {pAB : A → B → ℝ} (hp : IsStrictlyPositivePrior pAB)
    {P : BipartiteStrategy A B X Y} (hP : IsBipartiteStrategy P) :
    (∀ a b b' x, marginalX P a b x = marginalX P a b' x) ↔
      (∀ a b x, jointAX pAB P a x ≠ 0 → posteriorBGivenAX pAB P b a x = priorBGivenA pAB b a) := by
  constructor
  · intro hNSX a b x hax
    have hjoint : jointAX pAB P a x = priorA pAB a * marginalX P a b x := by
      rw [jointAX_apply, priorA_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun b' _ ↦ by rw [hNSX a b' b x]
    have hmX_ne : marginalX P a b x ≠ 0 := fun h0 ↦ hax (by rw [hjoint, h0, mul_zero])
    rw [posteriorBGivenAX_apply, priorBGivenA_apply, hjoint,
      mul_div_mul_right (pAB a b) (priorA pAB a) hmX_ne]
  · intro hPost a b b' x
    by_cases hax : jointAX pAB P a x = 0
    · have hall := (hp.jointAX_eq_zero_iff hP a x).mp hax
      rw [hall b, hall b']
    · have h1 : marginalX P a b x = jointAX pAB P a x / priorA pAB a := by
        have hb := hPost a b x hax
        rw [posteriorBGivenAX_apply, priorBGivenA_apply, div_eq_iff hax] at hb
        exact mul_left_cancel₀ (hp.ne_zero a b) (by
          rw [hb, div_mul_eq_mul_div, mul_div_assoc])
      have h2 : marginalX P a b' x = jointAX pAB P a x / priorA pAB a := by
        have hb' := hPost a b' x hax
        rw [posteriorBGivenAX_apply, priorBGivenA_apply, div_eq_iff hax] at hb'
        exact mul_left_cancel₀ (hp.ne_zero a b') (by
          rw [hb', div_mul_eq_mul_div, mul_div_assoc])
      exact h1.trans h2.symm

/-- Under any strictly positive observation prior $P(A, B)$, a valid bipartite strategy
$P(X, Y \mid A, B)$ is no-signaling if and only if it is posterior-invariant:
$P(A \mid B, Y) = P(A \mid B)$ and $P(B \mid A, X) = P(B \mid A)$ on all positive-probability
observation-action pairs. -/
theorem isNoSignalingStrategy_iff_isPosteriorInvariant
    [Fintype A] [Fintype B] [Fintype X] [Fintype Y]
    {pAB : A → B → ℝ} (hp : IsStrictlyPositivePrior pAB)
    {P : BipartiteStrategy A B X Y} (hP : IsBipartiteStrategy P) :
    IsNoSignalingStrategy P ↔ IsPosteriorInvariant pAB P := by
  rw [isNoSignalingStrategy_iff, isPosteriorInvariant_iff, and_iff_right hP,
    marginalX_eq_iff_posteriorBGivenAX_eq hp hP, marginalY_eq_iff_posteriorAGivenBY_eq hp hP,
    and_comm]

/-- Every no-signaling strategy is posterior-invariant under any strictly positive observation
prior. -/
theorem IsNoSignalingStrategy.isPosteriorInvariant
    [Fintype A] [Fintype B] [Fintype X] [Fintype Y]
    {pAB : A → B → ℝ} (hp : IsStrictlyPositivePrior pAB)
    {P : BipartiteStrategy A B X Y} (hP : IsNoSignalingStrategy P) :
    IsPosteriorInvariant pAB P :=
  (isNoSignalingStrategy_iff_isPosteriorInvariant hp hP.isBipartiteStrategy).mp hP

/-- Every behavioural strategy ($\mathscr{B}$) is posterior-invariant under any strictly positive
observation prior. -/
theorem IsBehaviouralStrategy.isPosteriorInvariant
    [Fintype A] [Fintype B] [Fintype X] [Fintype Y]
    {pAB : A → B → ℝ} (hp : IsStrictlyPositivePrior pAB)
    {P : BipartiteStrategy A B X Y} (hP : IsBehaviouralStrategy P) :
    IsPosteriorInvariant pAB P :=
  hP.isNoSignalingStrategy.isPosteriorInvariant hp

/-- Every local strategy ($\mathscr{L}$) is posterior-invariant under any strictly positive
observation prior. -/
theorem IsLocalStrategy.isPosteriorInvariant
    [Fintype A] [Fintype B] [Fintype X] [Fintype Y]
    {pAB : A → B → ℝ} (hp : IsStrictlyPositivePrior pAB)
    {P : BipartiteStrategy A B X Y} (hP : IsLocalStrategy P) :
    IsPosteriorInvariant pAB P :=
  hP.isNoSignalingStrategy.isPosteriorInvariant hp

/-- When both action marginals $P(X = x \mid A = a, B = b)$ and $P(Y = y \mid A = a, B = b)$ are
strictly positive everywhere under a strictly positive observation prior, a valid bipartite strategy
is no-signaling if and only if the posterior equations
$P(A = a \mid B = b, Y = y) = P(A = a \mid B = b)$ and
$P(B = b \mid A = a, X = x) = P(B = b \mid A = a)$ hold unconditionally for all $(a, b, x, y)$. -/
theorem isNoSignalingStrategy_iff_posterior_eq_of_marginal_pos
    [Fintype A] [Fintype B] [Fintype X] [Fintype Y]
    {pAB : A → B → ℝ} (hp : IsStrictlyPositivePrior pAB)
    {P : BipartiteStrategy A B X Y} (hP : IsBipartiteStrategy P)
    (hX : ∀ a b x, 0 < marginalX P a b x) (hY : ∀ a b y, 0 < marginalY P a b y) :
    IsNoSignalingStrategy P ↔
      (∀ a b y, posteriorAGivenBY pAB P a b y = priorAGivenB pAB a b) ∧
        (∀ a b x, posteriorBGivenAX pAB P b a x = priorBGivenA pAB b a) := by
  rw [isNoSignalingStrategy_iff_isPosteriorInvariant hp hP, isPosteriorInvariant_iff]
  refine and_congr
    ⟨fun h a b y ↦ h a b y (hp.jointBY_pos_of_marginalY_pos hP (hY a b y)).ne',
      fun h a b y _ ↦ h a b y⟩
    ⟨fun h a b x ↦ h a b x (hp.jointAX_pos_of_marginalX_pos hP (hX a b x)).ne',
      fun h a b x _ ↦ h a b x⟩

end Papers.arxiv_2402_16862
