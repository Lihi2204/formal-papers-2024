module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Rodemann, "Towards Bayesian Data
   Selection", arXiv:2406.12560 (v2), https://arxiv.org/abs/2406.12560v2. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Decision-Theoretic Data Selection and Self-Training

This module formalizes the decision-theoretic framework for data selection and the iterative
self-training (pseudo-labeling) algorithm from Julian Rodemann, "Towards Bayesian Data Selection"
(`arXiv:2406.12560v2`):

1. **Canonical decision problems**: `DecisionProblem Action State` packaging an action space
   $\mathbb{A}$, a state-of-nature space $\Theta$, and a utility function
   $u : \mathbb{A} \times \Theta \to \mathbb{R}$, together with the Bayes expected-utility criterion
   $\Phi(a, \pi) = \mathbb{E}_\pi[u(a, \theta)]$ (`DecisionProblem.bayesCriterion`) and
   Bayes-optimality predicate (`DecisionProblem.IsBayesOptimal`).
2. **Unlabeled action spaces and sample augmentation**: encoding unlabeled observations
   $(x_i, \mathcal{Y}) \in \mathcal{X} \times 2^{\mathcal{Y}}$ (`unlabeledDatum`, `unlabeledPool`),
   the induced action space $\mathbb{A}_{\mathcal{U}}$ (`UnlabeledAction`), and one-point dataset
   augmentation $\mathcal{D} \cup (z, \hat{y}(z))$ (`augmentLabeled`).
3. **Self-training (pseudo-labeling) algorithm**: greedy argmax selection (`selectArgmaxIdx`),
   single-step update (`selfTrainingStep`), and multi-step iteration (`selfTrainingRun`,
   `selfTrainingFittedModel`) with exact size conservation and greedy optimality guarantees.

## Main declarations

- `Papers.arxiv_2406_12560.DecisionProblem`: canonical decision-theoretic triple
  $(\mathbb{A}, \Theta, u)$.
- `Papers.arxiv_2406_12560.DecisionProblem.bayesCriterion`,
  `Papers.arxiv_2406_12560.DecisionProblem.IsBayesOptimal`: expected utility under a belief
  distribution $\pi$ on $\Theta$ and Bayes-optimal actions.
- `Papers.arxiv_2406_12560.unlabeledDatum`, `Papers.arxiv_2406_12560.unlabeledPool`,
  `Papers.arxiv_2406_12560.UnlabeledAction`, `Papers.arxiv_2406_12560.augmentLabeled`:
  unlabeled candidate representation and dataset augmentation.
- `Papers.arxiv_2406_12560.SelfTrainingState`, `Papers.arxiv_2406_12560.selfTrainingStep`,
  `Papers.arxiv_2406_12560.selfTrainingRun`, `Papers.arxiv_2406_12560.selfTrainingFittedModel`:
  iterative self-training procedure and its optimality and conservation theorems.

## Source correspondence

- `sample.tex`: `\label{def:dec-probl}` (Definition 1,
  Canonical Decision Problem), `\label{sec:BPLS}` (Section 3 unlabeled pool $\mathcal{U}$ and
  action space $\mathbb{A}_{\mathcal{U}}$), `\label{alg:main}` (Algorithm 1, Self-Training /
  Pseudo-Labeling).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_12560

open MeasureTheory Set

/-! ### Canonical Decision Problems and the Bayes Criterion -/

section DecisionTheory

/-- Canonical decision-theoretic triple $(\mathbb{A}, \Theta, u)$ with action space `Action`,
state-of-nature space `State`, and utility function `utility : Action → State → ℝ`. -/
@[ext]
structure DecisionProblem (Action State : Type*) where
  /-- Utility $u(a, \theta) \in \mathbb{R}$ obtained by choosing action $a$ when the true state
  of nature is $\theta$. -/
  utility : Action → State → ℝ

namespace DecisionProblem

variable {Action State : Type*}

/-- The Bayes criterion
$\Phi(a, \pi) = \mathbb{E}_\pi[u(a, \theta)] = \int u(a, \theta)\,\mathrm{d}\pi(\theta)$
evaluating action `a` under belief measure `π` on `State`. -/
@[expose]
noncomputable def bayesCriterion (dp : DecisionProblem Action State) [MeasurableSpace State]
    (π : Measure State) (a : Action) : ℝ :=
  ∫ θ, dp.utility a θ ∂π

/-- Unfolding formula for `DecisionProblem.bayesCriterion`. -/
theorem bayesCriterion_def (dp : DecisionProblem Action State) [MeasurableSpace State]
    (π : Measure State) (a : Action) :
    dp.bayesCriterion π a = ∫ θ, dp.utility a θ ∂π := rfl

/-- Pointwise evaluation of `DecisionProblem.bayesCriterion`. -/
@[simp]
theorem bayesCriterion_apply (dp : DecisionProblem Action State) [MeasurableSpace State]
    (π : Measure State) (a : Action) :
    dp.bayesCriterion π a = ∫ θ, dp.utility a θ ∂π := rfl

/-- Monotonicity of the Bayes criterion with respect to pointwise dominated integrable utilities. -/
theorem bayesCriterion_mono_of_integrable {dp₁ dp₂ : DecisionProblem Action State}
    [MeasurableSpace State] {π : Measure State} {a : Action}
    (h₁ : Integrable (dp₁.utility a) π) (h₂ : Integrable (dp₂.utility a) π)
    (hle : ∀ θ, dp₁.utility a θ ≤ dp₂.utility a θ) :
    dp₁.bayesCriterion π a ≤ dp₂.bayesCriterion π a :=
  integral_mono h₁ h₂ hle

/-- Scaling the utility function by a real scalar scales the Bayes criterion identically. -/
theorem bayesCriterion_smul_utility (dp : DecisionProblem Action State) [MeasurableSpace State]
    (π : Measure State) (c : ℝ) (a : Action) :
    (⟨fun a' θ ↦ c * dp.utility a' θ⟩ : DecisionProblem Action State).bayesCriterion π a =
      c * dp.bayesCriterion π a := by
  simp only [bayesCriterion_apply]
  exact integral_const_mul c (dp.utility a)

/-- Adding a constant baseline to the utility function shifts the Bayes criterion by that constant
under any probability measure `π`. -/
theorem bayesCriterion_add_const_utility (dp : DecisionProblem Action State) [MeasurableSpace State]
    (π : Measure State) [IsProbabilityMeasure π] {a : Action}
    (hint : Integrable (dp.utility a) π) (d : ℝ) :
    (⟨fun a' θ ↦ dp.utility a' θ + d⟩ : DecisionProblem Action State).bayesCriterion π a =
      dp.bayesCriterion π a + d := by
  simp only [bayesCriterion_apply]
  rw [integral_add hint (integrable_const d), integral_const]
  simp

/-- An action `aStar` is Bayes-optimal for `(dp, π)` if it maximizes the Bayes criterion
$\Phi(\cdot, \pi)$ over all actions in `Action`. -/
@[expose]
def IsBayesOptimal (dp : DecisionProblem Action State) [MeasurableSpace State]
    (π : Measure State) (aStar : Action) : Prop :=
  ∀ a : Action, dp.bayesCriterion π a ≤ dp.bayesCriterion π aStar

/-- Unfolding formula for `DecisionProblem.IsBayesOptimal`. -/
theorem isBayesOptimal_def (dp : DecisionProblem Action State) [MeasurableSpace State]
    (π : Measure State) (aStar : Action) :
    dp.IsBayesOptimal π aStar = (∀ a : Action, dp.bayesCriterion π a ≤ dp.bayesCriterion π aStar) :=
  rfl

/-- Characterization of `DecisionProblem.IsBayesOptimal`. -/
@[simp]
theorem isBayesOptimal_iff (dp : DecisionProblem Action State) [MeasurableSpace State]
    (π : Measure State) (aStar : Action) :
    dp.IsBayesOptimal π aStar ↔ ∀ a : Action, dp.bayesCriterion π a ≤ dp.bayesCriterion π aStar :=
  Iff.rfl

/-- Positive affine transformations $u \mapsto c \cdot u + d$ ($0 < c$) preserve Bayes-optimal
actions under any probability distribution `π` when utilities are `π`-integrable. -/
theorem isBayesOptimal_posAffine_iff (dp : DecisionProblem Action State) [MeasurableSpace State]
    (π : Measure State) [IsProbabilityMeasure π] (hint : ∀ a : Action, Integrable (dp.utility a) π)
    {c : ℝ} (hc : 0 < c) (d : ℝ) (aStar : Action) :
    (⟨fun a θ ↦ c * dp.utility a θ + d⟩ : DecisionProblem Action State).IsBayesOptimal π aStar ↔
      dp.IsBayesOptimal π aStar := by
  simp only [isBayesOptimal_iff]
  have haff : ∀ a : Action,
      (⟨fun a' θ ↦ c * dp.utility a' θ + d⟩ : DecisionProblem Action State).bayesCriterion π a =
        c * dp.bayesCriterion π a + d := fun a ↦ by
    rw [← bayesCriterion_smul_utility dp π c a,
      ← bayesCriterion_add_const_utility ⟨fun a' θ ↦ c * dp.utility a' θ⟩ π
        ((hint a).const_mul c) d]
  simp_rw [haff]
  constructor
  · intro h a
    have ha := h a
    nlinarith
  · intro h a
    have ha := h a
    nlinarith

/-- Every decision problem with a nonempty finite action space admits a Bayes-optimal action. -/
theorem exists_isBayesOptimal (dp : DecisionProblem Action State) [MeasurableSpace State]
    [Finite Action] [Nonempty Action] (π : Measure State) :
    ∃ aStar : Action, dp.IsBayesOptimal π aStar := by
  have := Fintype.ofFinite Action
  obtain ⟨aStar, _, haStar⟩ :=
    Finset.exists_max_image Finset.univ (dp.bayesCriterion π) Finset.univ_nonempty
  exact ⟨aStar, fun a ↦ haStar a (Finset.mem_univ a)⟩

end DecisionProblem

end DecisionTheory

/-! ### Unlabeled Data Action Space and Dataset Augmentation -/

section UnlabeledData

variable {𝒳 𝒴 : Type*}

/-- Representation of an unlabeled feature point $x \in \mathcal{X}$ as an observation
$(x, \mathcal{Y}) \in \mathcal{X} \times 2^{\mathcal{Y}}$ carrying the full target set. -/
@[expose]
def unlabeledDatum (x : 𝒳) : 𝒳 × Set 𝒴 :=
  (x, Set.univ)

/-- Unfolding formula for `unlabeledDatum`. -/
theorem unlabeledDatum_def (x : 𝒳) : unlabeledDatum (𝒴 := 𝒴) x = (x, Set.univ) := rfl

/-- First coordinate of `unlabeledDatum`. -/
@[simp]
theorem fst_unlabeledDatum (x : 𝒳) : (unlabeledDatum (𝒴 := 𝒴) x).1 = x := rfl

/-- Second coordinate of `unlabeledDatum`. -/
@[simp]
theorem snd_unlabeledDatum (x : 𝒳) : (unlabeledDatum (𝒴 := 𝒴) x).2 = Set.univ := rfl

/-- The unlabeled dataset $\mathcal{U} = \{(x_i, \mathcal{Y})\}_{i=1}^k \in
(\mathcal{X} \times 2^{\mathcal{Y}})^k$ induced by unlabeled feature vector `U : Fin k → 𝒳`. -/
@[expose]
def unlabeledPool {k : ℕ} (U : Fin k → 𝒳) : Fin k → 𝒳 × Set 𝒴 :=
  fun i ↦ unlabeledDatum (U i)

/-- Unfolding formula for `unlabeledPool`. -/
theorem unlabeledPool_def {k : ℕ} (U : Fin k → 𝒳) :
    unlabeledPool (𝒴 := 𝒴) U = fun i ↦ unlabeledDatum (U i) := rfl

/-- Pointwise evaluation of `unlabeledPool`. -/
@[simp]
theorem unlabeledPool_apply {k : ℕ} (U : Fin k → 𝒳) (i : Fin k) :
    unlabeledPool (𝒴 := 𝒴) U i = (U i, Set.univ) := rfl

/-- The action space $\mathbb{A}_{\mathcal{U}} = \{(z, \mathcal{Y}) \mid \exists i,\,
(z, \mathcal{Y}) = (x_i, \mathcal{Y}) \in \mathcal{U}\}$ of candidate unlabeled instances. -/
abbrev UnlabeledAction (𝒴 : Type*) {k : ℕ} (U : Fin k → 𝒳) :=
  {a : 𝒳 × Set 𝒴 // a ∈ Set.range (unlabeledPool (𝒴 := 𝒴) U)}

namespace UnlabeledAction

variable {k : ℕ} {U : Fin k → 𝒳}

/-- Embed the $i$-th unlabeled instance $(x_i, \mathcal{Y})$ into $\mathbb{A}_{\mathcal{U}}$. -/
@[expose]
def ofIndex (U : Fin k → 𝒳) (i : Fin k) : UnlabeledAction 𝒴 U :=
  ⟨unlabeledPool (𝒴 := 𝒴) U i, ⟨i, rfl⟩⟩

/-- Feature point $z \in \mathcal{X}$ underlying an unlabeled selection action
$(z, \mathcal{Y})$. -/
@[expose]
def feature (a : UnlabeledAction 𝒴 U) : 𝒳 :=
  a.1.1

/-- Observed target set $\mathcal{Y}$ underlying an unlabeled selection action. -/
@[expose]
def labels (a : UnlabeledAction 𝒴 U) : Set 𝒴 :=
  a.1.2

/-- Underlying feature of `UnlabeledAction.ofIndex U i`. -/
@[simp]
theorem feature_ofIndex (U : Fin k → 𝒳) (i : Fin k) :
    (ofIndex (𝒴 := 𝒴) U i).feature = U i := rfl

/-- Every action in $\mathbb{A}_{\mathcal{U}}$ carries the full target set `Set.univ`. -/
@[simp]
theorem labels_eq_univ (a : UnlabeledAction 𝒴 U) : a.labels = Set.univ := by
  rcases a with ⟨p, i, rfl⟩
  rfl

/-- Every action in $\mathbb{A}_{\mathcal{U}}$ arises from some index $i \in \mathrm{Fin}\,k$. -/
theorem surjective_ofIndex (U : Fin k → 𝒳) :
    Function.Surjective (ofIndex (𝒴 := 𝒴) U) := by
  rintro ⟨p, i, rfl⟩
  exact ⟨i, rfl⟩

/-- Distinct indices yield distinct actions in $\mathbb{A}_{\mathcal{U}}$ whenever `U` has
distinct feature points. -/
theorem injective_ofIndex {U : Fin k → 𝒳} (hU : Function.Injective U) :
    Function.Injective (ofIndex (𝒴 := 𝒴) U) := by
  intro i j hij
  exact hU (congrArg (fun a : UnlabeledAction 𝒴 U ↦ a.feature) hij)

end UnlabeledAction

/-- Augmenting labeled dataset $\mathcal{D} \in (\mathcal{X} \times \mathcal{Y})^n$ with a
pseudo-labeled observation $(z, \hat{y}(z))$ yields an $(n + 1)$-sample tuple
$\mathcal{D} \cup (z, \hat{y}(z)) \in (\mathcal{X} \times \mathcal{Y})^{n+1}$. -/
@[expose]
def augmentLabeled {n : ℕ} (D : Fin n → 𝒳 × 𝒴) (yHat : 𝒳 → 𝒴) (z : 𝒳) :
    Fin (n + 1) → 𝒳 × 𝒴 :=
  Fin.snoc D (z, yHat z)

/-- Unfolding formula for `augmentLabeled`. -/
theorem augmentLabeled_def {n : ℕ} (D : Fin n → 𝒳 × 𝒴) (yHat : 𝒳 → 𝒴) (z : 𝒳) :
    augmentLabeled D yHat z = Fin.snoc D (z, yHat z) := rfl

/-- The first $n$ entries of `augmentLabeled D yHat z` agree with `D`. -/
@[simp]
theorem augmentLabeled_castSucc {n : ℕ} (D : Fin n → 𝒳 × 𝒴) (yHat : 𝒳 → 𝒴) (z : 𝒳)
    (i : Fin n) :
    augmentLabeled D yHat z i.castSucc = D i := by
  simp [augmentLabeled]

/-- The newly added $(n + 1)$-st entry of `augmentLabeled D yHat z` is `(z, yHat z)`. -/
@[simp]
theorem augmentLabeled_last {n : ℕ} (D : Fin n → 𝒳 × 𝒴) (yHat : 𝒳 → 𝒴) (z : 𝒳) :
    augmentLabeled D yHat z (Fin.last n) = (z, yHat z) := by
  simp [augmentLabeled]

end UnlabeledData

/-! ### Iterative Self-Training (Pseudo-Labeling) Algorithm -/

section SelfTraining

variable {𝒳 𝒴 : Type*}

/-- Auxiliary recursive index search maximizing `score : α → ℝ` over a nonempty list. -/
private noncomputable def selectArgmaxAux {α : Type*} (score : α → ℝ) :
    (xs : List α) → xs ≠ [] → Fin xs.length
  | [], h => absurd rfl h
  | [_], _ => ⟨0, Nat.zero_lt_one⟩
  | x :: y :: rest, _ =>
    let tailBest := selectArgmaxAux score (y :: rest) (List.cons_ne_nil y rest)
    if score ((y :: rest)[tailBest]) ≤ score x then
      ⟨0, Nat.zero_lt_succ _⟩
    else
      ⟨tailBest.1 + 1, Nat.succ_lt_succ tailBest.2⟩

private theorem le_selectArgmaxAux {α : Type*} (score : α → ℝ) :
    ∀ (xs : List α) (hxs : xs ≠ []) (i : Fin xs.length),
      score xs[i] ≤ score xs[selectArgmaxAux score xs hxs]
  | [], h, _ => absurd rfl h
  | [x], _, i => by
    have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp i.2)
    subst hi
    exact le_rfl
  | x :: y :: rest, h, i => by
    simp only [selectArgmaxAux]
    set tailBest := selectArgmaxAux score (y :: rest) (List.cons_ne_nil y rest)
    split_ifs with hcmp
    · cases i using Fin.cases with
      | zero => exact le_rfl
      | succ j =>
        exact (le_selectArgmaxAux score (y :: rest) (List.cons_ne_nil y rest) j).trans hcmp
    · have hlt : score x < score (y :: rest)[tailBest] := not_le.mp hcmp
      cases i using Fin.cases with
      | zero => exact hlt.le
      | succ j => exact le_selectArgmaxAux score (y :: rest) (List.cons_ne_nil y rest) j

/-- Select an index $i^* \in \argmax_i \mathrm{score}(xs[i])$ in a nonempty list `xs`. -/
noncomputable def selectArgmaxIdx {α : Type*} (score : α → ℝ) (xs : List α) (hxs : xs ≠ []) :
    Fin xs.length :=
  selectArgmaxAux score xs hxs

/-- Every element of a nonempty list has score at most the score at `selectArgmaxIdx`. -/
theorem le_selectArgmaxIdx {α : Type*} (score : α → ℝ) (xs : List α) (hxs : xs ≠ [])
    (i : Fin xs.length) :
    score xs[i] ≤ score xs[selectArgmaxIdx score xs hxs] :=
  le_selectArgmaxAux score xs hxs i

/-- State of iterative self-training consisting of labeled samples $\mathcal{D}$ and unlabeled
samples $\mathcal{U} \subseteq \mathcal{X} \times 2^{\mathcal{Y}}$. -/
@[ext]
structure SelfTrainingState (𝒳 𝒴 : Type*) where
  /-- Current labeled dataset $\mathcal{D}$. -/
  labeled : List (𝒳 × 𝒴)
  /-- Current pool of unlabeled observations $(x_i, \mathcal{Y}) \in \mathcal{U}$. -/
  unlabeled : List (𝒳 × Set 𝒴)

/-- One iteration of self-training: fit $\hat{y}$ on $\mathcal{D}$, evaluate $c(x_i, \hat{y}(x_i))$
over $\mathcal{U}$, select $i^* \in \argmax_i c(x_i, \hat{y}(x_i))$, append
$(x_{i^*}, \hat{y}(x_{i^*}))$ to $\mathcal{D}$, and remove $(x_{i^*}, \mathcal{Y})$ from
$\mathcal{U}$. -/
noncomputable def selfTrainingStep (fit : List (𝒳 × 𝒴) → 𝒳 → 𝒴)
    (criterion : List (𝒳 × 𝒴) → 𝒳 → 𝒴 → ℝ)
    (st : SelfTrainingState 𝒳 𝒴) : SelfTrainingState 𝒳 𝒴 :=
  if h : st.unlabeled = [] then
    st
  else
    let yHat := fit st.labeled
    let iStar := selectArgmaxIdx (fun p ↦ criterion st.labeled p.1 (yHat p.1)) st.unlabeled h
    let z := st.unlabeled[iStar].1
    { labeled := st.labeled ++ [(z, yHat z)]
      unlabeled := st.unlabeled.eraseIdx iStar.1 }

/-- Run `steps` iterations of `selfTrainingStep`. -/
noncomputable def selfTrainingRun (fit : List (𝒳 × 𝒴) → 𝒳 → 𝒴)
    (criterion : List (𝒳 × 𝒴) → 𝒳 → 𝒴 → ℝ) :
    ℕ → SelfTrainingState 𝒳 𝒴 → SelfTrainingState 𝒳 𝒴
  | 0, st => st
  | steps + 1, st => selfTrainingRun fit criterion steps (selfTrainingStep fit criterion st)

/-- Final fitted prediction functional $\hat{y}^*(x)$ returned after `steps` self-training
iterations. -/
noncomputable def selfTrainingFittedModel (fit : List (𝒳 × 𝒴) → 𝒳 → 𝒴)
    (criterion : List (𝒳 × 𝒴) → 𝒳 → 𝒴 → ℝ)
    (steps : ℕ) (st : SelfTrainingState 𝒳 𝒴) : 𝒳 → 𝒴 :=
  fit (selfTrainingRun fit criterion steps st).labeled

/-- When `st.unlabeled` is empty, `selfTrainingStep` leaves the state unchanged. -/
@[simp]
theorem selfTrainingStep_of_unlabeled_eq_nil (fit : List (𝒳 × 𝒴) → 𝒳 → 𝒴)
    (criterion : List (𝒳 × 𝒴) → 𝒳 → 𝒴 → ℝ)
    {st : SelfTrainingState 𝒳 𝒴} (h : st.unlabeled = []) :
    selfTrainingStep fit criterion st = st := by
  simp [selfTrainingStep, h]

/-- When `st.unlabeled` is nonempty, the candidate selected by `selfTrainingStep` maximizes
`criterion st.labeled p.1 (fit st.labeled p.1)` over all `p ∈ st.unlabeled`. -/
theorem selfTrainingStep_selected_maximizes (fit : List (𝒳 × 𝒴) → 𝒳 → 𝒴)
    (criterion : List (𝒳 × 𝒴) → 𝒳 → 𝒴 → ℝ)
    {st : SelfTrainingState 𝒳 𝒴} (h : st.unlabeled ≠ []) :
    let iStar :=
      selectArgmaxIdx (fun p ↦ criterion st.labeled p.1 (fit st.labeled p.1)) st.unlabeled h
    ∀ p ∈ st.unlabeled,
      criterion st.labeled p.1 (fit st.labeled p.1) ≤
        criterion st.labeled st.unlabeled[iStar].1 (fit st.labeled st.unlabeled[iStar].1) := by
  intro iStar p hp
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
  exact le_selectArgmaxIdx (fun q ↦ criterion st.labeled q.1 (fit st.labeled q.1))
    st.unlabeled h ⟨i, hi⟩

/-- In a non-terminal self-training step, the labeled pool grows by $1$ and the unlabeled pool
shrinks by $1$. -/
theorem selfTrainingStep_lengths (fit : List (𝒳 × 𝒴) → 𝒳 → 𝒴)
    (criterion : List (𝒳 × 𝒴) → 𝒳 → 𝒴 → ℝ)
    {st : SelfTrainingState 𝒳 𝒴} (h : st.unlabeled ≠ []) :
    (selfTrainingStep fit criterion st).labeled.length = st.labeled.length + 1 ∧
      (selfTrainingStep fit criterion st).unlabeled.length + 1 = st.unlabeled.length := by
  simp only [selfTrainingStep]
  split_ifs with hemp
  · exact absurd hemp h
  · set iStar :=
      selectArgmaxIdx (fun p ↦ criterion st.labeled p.1 (fit st.labeled p.1)) st.unlabeled h
    have hpos : 0 < st.unlabeled.length := List.length_pos_of_ne_nil h
    rw [List.length_append, List.length_singleton, List.length_eraseIdx_of_lt iStar.2]
    omega

/-- Total sample count $|\mathcal{D}| + |\mathcal{U}|$ is invariant under `selfTrainingStep`. -/
theorem selfTrainingStep_total_length (fit : List (𝒳 × 𝒴) → 𝒳 → 𝒴)
    (criterion : List (𝒳 × 𝒴) → 𝒳 → 𝒴 → ℝ)
    (st : SelfTrainingState 𝒳 𝒴) :
    (selfTrainingStep fit criterion st).labeled.length +
      (selfTrainingStep fit criterion st).unlabeled.length =
      st.labeled.length + st.unlabeled.length := by
  by_cases h : st.unlabeled = []
  · simp [selfTrainingStep_of_unlabeled_eq_nil fit criterion h]
  · obtain ⟨h1, h2⟩ := selfTrainingStep_lengths fit criterion h
    omega

/-- Total sample count $|\mathcal{D}| + |\mathcal{U}|$ is invariant across any number of
self-training iterations. -/
theorem selfTrainingRun_total_length (fit : List (𝒳 × 𝒴) → 𝒳 → 𝒴)
    (criterion : List (𝒳 × 𝒴) → 𝒳 → 𝒴 → ℝ)
    (steps : ℕ) (st : SelfTrainingState 𝒳 𝒴) :
    (selfTrainingRun fit criterion steps st).labeled.length +
      (selfTrainingRun fit criterion steps st).unlabeled.length =
      st.labeled.length + st.unlabeled.length := by
  induction steps generalizing st with
  | zero => rfl
  | succ s ih =>
    simp only [selfTrainingRun]
    rw [ih, selfTrainingStep_total_length]

end SelfTraining

end Papers.arxiv_2406_12560
