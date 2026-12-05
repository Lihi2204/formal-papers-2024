module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyriakos Lotidis, Angeliki Giannou,
   Panayotis Mertikopoulos, Nicholas Bambos, "Accelerated regularized learning in finite
   N-person games", arXiv:2412.20365 (v1), https://arxiv.org/abs/2412.20365. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Softmax.Basic
public import PaperLib.Optimization.GameTheory.NashEquilibrium
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Convex.StdSimplex

/-!
# Shared Definitions for Accelerated Regularized Learning in Finite Games

This module defines the shared finite-game, decomposable regularizer, logit/mirror map,
continuous-time ODE, discrete-time FTXL recursion, and stochastic feedback-law primitives for
Kyriakos Lotidis, Angeliki Giannou, Panayotis Mertikopoulos, and Nicholas Bambos,
*Accelerated regularized learning in finite N-person games* (`arXiv:2412.20365v1`).

## Main definitions

- `Papers.«arxiv-2412.20365».payoffVector`, `payoffField`, `purePayoffVector`: mixed and pure
  unilateral payoff vectors $v_i(x)$ and $v_i(a)$ on `Convexity.StdSimplex ℝ (A i)`.
- `Papers.«arxiv-2412.20365».IsStrictMixedNashEquilibrium`, `eqGap`, `eqDrift`: strict Nash
  equilibria, pure characterization, and the equilibrium payoff gap $c = \frac{1}{2}\Delta$.
- `Papers.«arxiv-2412.20365».profileWeights`, `profileDist`: ambient $\ell_\infty$ metric on
  strategy profiles $\prod_i \Delta(A_i)$.
- `Papers.«arxiv-2412.20365».DecomposableKernel`, `negEntropyKernel`, `mirrorSimplex`,
  `mirrorProfile`, `logitSimplex`, `logitProfile`: steep decomposable regularizers, regularized
  best-response maps $Q(y)$, and the logit map $\Lambda(y)$.
- `Papers.«arxiv-2412.20365».IsContinuousFtxlOrbit`, `IsContinuousFtxlConstFrictionOrbit`:
  continuous-time `(FTXL-D)` with vanishing ($r/t$) and non-vanishing ($r$) friction and
  zero initial velocity $\dot{y}(0) = 0$.
- `Papers.«arxiv-2412.20365».IsDiscreteFtxlRec`, `IsDiscreteFtxlFrictionRec`,
  `IsDiscreteFtxlConstFrictionRec`, `banditMixWeight`, `banditIweSignal`: 1-based discrete
  `(FTXL)` recursions ($n \ge 1$, $p_1 = 0$) and feedback signals.
- `Papers.«arxiv-2412.20365».IsRealizationFtxl`, `IsBanditFtxl`: trajectory-space stochastic
  assumptions linking realized action profiles $a_n$ to conditional product laws given
  $\mathcal{F}_n$.
-/

namespace Papers.arxiv_2412_20365

open Filter Topology MeasureTheory
open scoped BigOperators

public section

/-! ## Finite Games, Payoff Vectors, and Strict Nash Equilibria -/

section Games

/-- Mixed payoff vector $v_{i,\alpha}(x) = u_i(\alpha; x_{-i})$ for player `i` and action `α`. -/
noncomputable def payoffVector {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)]
    (u : ι → (∀ j, A j) → ℝ) (i : ι)
    (x : ∀ j, Convexity.StdSimplex ℝ (A j)) (α : A i) : ℝ :=
  GameTheory.mixedPayoff u i (Function.update x i (.single α))

/-- Definitional formula for `payoffVector`. -/
theorem payoffVector_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)]
    (u : ι → (∀ j, A j) → ℝ) (i : ι)
    (x : ∀ j, Convexity.StdSimplex ℝ (A j)) :
    payoffVector u i x = fun α ↦ GameTheory.mixedPayoff u i (Function.update x i (.single α)) :=
  by rfl

/-- Pointwise evaluation formula for `payoffVector`. -/
@[simp, grind =]
theorem payoffVector_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)]
    (u : ι → (∀ j, A j) → ℝ) (i : ι)
    (x : ∀ j, Convexity.StdSimplex ℝ (A j)) (α : A i) :
    payoffVector u i x α = GameTheory.mixedPayoff u i (Function.update x i (.single α)) :=
  by rfl

/-- Concatenated payoff field $v(x) = (v_i(x))_{i \in \mathcal{N}}$. -/
noncomputable def payoffField {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)]
    (u : ι → (∀ j, A j) → ℝ)
    (x : ∀ j, Convexity.StdSimplex ℝ (A j)) (i : ι) (α : A i) : ℝ :=
  payoffVector u i x α

/-- Definitional formula for `payoffField`. -/
theorem payoffField_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)]
    (u : ι → (∀ j, A j) → ℝ)
    (x : ∀ j, Convexity.StdSimplex ℝ (A j)) :
    payoffField u x = fun i α ↦ payoffVector u i x α :=
  by rfl

/-- Pointwise evaluation formula for `payoffField`. -/
@[simp, grind =]
theorem payoffField_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)]
    (u : ι → (∀ j, A j) → ℝ)
    (x : ∀ j, Convexity.StdSimplex ℝ (A j)) (i : ι) (α : A i) :
    payoffField u x i α = payoffVector u i x α :=
  by rfl

/-- Pure unilateral payoff vector $v_{i,\alpha}(a) = u_i(\alpha; a_{-i})$ for a pure action
profile `a`. -/
def purePayoffVector {ι : Type*} [DecidableEq ι] {A : ι → Type*}
    (u : ι → (∀ j, A j) → ℝ) (i : ι) (a : ∀ j, A j) (α : A i) : ℝ :=
  u i (Function.update a i α)

/-- Definitional formula for `purePayoffVector`. -/
theorem purePayoffVector_def {ι : Type*} [DecidableEq ι] {A : ι → Type*}
    (u : ι → (∀ j, A j) → ℝ) (i : ι) (a : ∀ j, A j) :
    purePayoffVector u i a = fun α ↦ u i (Function.update a i α) :=
  by rfl

/-- Pointwise evaluation formula for `purePayoffVector`. -/
@[simp, grind =]
theorem purePayoffVector_apply {ι : Type*} [DecidableEq ι] {A : ι → Type*}
    (u : ι → (∀ j, A j) → ℝ) (i : ι) (a : ∀ j, A j) (α : A i) :
    purePayoffVector u i a α = u i (Function.update a i α) :=
  by rfl

/-- Continuity of the payoff field `payoffField u` on the product of simplices. -/
@[fun_prop]
theorem continuous_payoffField {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)]
    (u : ι → (∀ j, A j) → ℝ) :
    Continuous (payoffField u) := by
  refine continuous_pi fun i ↦ continuous_pi fun α ↦ ?_
  simp only [payoffField_apply, payoffVector_apply]
  have hupd : Continuous (fun x : ∀ j, Convexity.StdSimplex ℝ (A j) ↦
      Function.update x i (.single α)) := by
    refine continuous_pi fun j ↦ ?_
    by_cases hji : j = i
    · subst hji; simpa using continuous_const
    · simpa [Function.update_of_ne hji] using continuous_apply j
  exact (GameTheory.continuous_mixedPayoff u i).comp hupd

/-- Evaluating `payoffVector` at a pure strategy profile recovers `purePayoffVector`. -/
theorem payoffVector_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)]
    (u : ι → (∀ j, A j) → ℝ) (i : ι) (a : ∀ j, A j) (α : A i) :
    payoffVector u i (fun j ↦ Convexity.StdSimplex.single (a j)) α =
      purePayoffVector u i a α := by
  have hfn :
      Function.update (fun j ↦ Convexity.StdSimplex.single (R := ℝ) (a j)) i (.single α) =
        fun j ↦ Convexity.StdSimplex.single (Function.update a i α j) := by
    ext j
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  rw [payoffVector_apply, hfn, GameTheory.mixedPayoff_single, purePayoffVector_apply]

/-- Strict mixed Nash equilibrium: every unilateral deviation $\tau \ne x^*_i$ yields strictly
lower expected payoff than $x^*_i$. -/
def IsStrictMixedNashEquilibrium {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)]
    (u : ι → (∀ j, A j) → ℝ)
    (xStar : ∀ j, Convexity.StdSimplex ℝ (A j)) : Prop :=
  ∀ i (τ : Convexity.StdSimplex ℝ (A i)), τ ≠ xStar i →
    GameTheory.mixedPayoff u i (Function.update xStar i τ) <
      GameTheory.mixedPayoff u i xStar

/-- Equivalence unfolding `IsStrictMixedNashEquilibrium`. -/
theorem isStrictMixedNashEquilibrium_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)]
    (u : ι → (∀ j, A j) → ℝ)
    (xStar : ∀ j, Convexity.StdSimplex ℝ (A j)) :
    IsStrictMixedNashEquilibrium u xStar ↔
      ∀ i (τ : Convexity.StdSimplex ℝ (A i)), τ ≠ xStar i →
        GameTheory.mixedPayoff u i (Function.update xStar i τ) <
          GameTheory.mixedPayoff u i xStar :=
  by rfl

/-- Every strict mixed Nash equilibrium is a mixed Nash equilibrium. -/
theorem IsStrictMixedNashEquilibrium.isMixedNashEquilibrium
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    {u : ι → (∀ j, A j) → ℝ} {xStar : ∀ j, Convexity.StdSimplex ℝ (A j)}
    (h : IsStrictMixedNashEquilibrium u xStar) :
    GameTheory.IsMixedNashEquilibrium u xStar := by
  rw [GameTheory.isMixedNashEquilibrium_iff]
  intro i τ
  by_cases hτ : τ = xStar i
  · subst hτ; simp
  · exact (h i τ hτ).le

/-- Every strict mixed Nash equilibrium is pure, concentrating each player's weights on a unique
pure action `aStar i` which strictly dominates all alternatives at equilibrium. -/
theorem IsStrictMixedNashEquilibrium.exists_pure
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    {u : ι → (∀ j, A j) → ℝ} {xStar : ∀ j, Convexity.StdSimplex ℝ (A j)}
    (h : IsStrictMixedNashEquilibrium u xStar) :
    ∃ aStar : ∀ i, A i, xStar = (fun i ↦ Convexity.StdSimplex.single (aStar i)) ∧
      ∀ i (β : A i), β ≠ aStar i → u i (Function.update aStar i β) < u i aStar := by
  have hne := h.isMixedNashEquilibrium
  have hsingle : ∀ i, ∃ a : A i, xStar i = Convexity.StdSimplex.single a := by
    intro i
    obtain ⟨a, ha⟩ := (xStar i).support_weights_nonempty
    have ha_pos : 0 < (xStar i).weights a :=
      (Finsupp.mem_support_iff.mp ha).lt_of_le' ((xStar i).weights_nonneg a)
    refine ⟨a, ?_⟩
    by_contra hne_single
    have heq := hne.mixedPayoff_update_single_eq_of_pos ha_pos
    exact (h i (.single a) (Ne.symm hne_single)).ne heq
  choose aStar haStar using hsingle
  have hx : xStar = fun i ↦ Convexity.StdSimplex.single (aStar i) := funext haStar
  refine ⟨aStar, hx, fun i β hβ ↦ ?_⟩
  have hdev := h i (.single β) (by
    rw [haStar i]
    exact Convexity.StdSimplex.single_injective.ne hβ)
  have hupd : Function.update xStar i (.single β) =
      fun j ↦ Convexity.StdSimplex.single (Function.update aStar i β j) := by
    ext j
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji, haStar j]
  rwa [hupd, GameTheory.mixedPayoff_single, hx, GameTheory.mixedPayoff_single] at hdev

/-- Finset of all pairs `(i, β)` with `β ≠ aStar i`. -/
def nonEqPairs {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (aStar : ∀ i, A i) : Finset (Σ i, A i) :=
  Finset.univ.filter fun p ↦ p.2 ≠ aStar p.1

/-- Membership characterization for `nonEqPairs`. -/
@[simp, grind =]
theorem mem_nonEqPairs_iff {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (aStar : ∀ i, A i) (p : Σ i, A i) :
    p ∈ nonEqPairs aStar ↔ p.2 ≠ aStar p.1 := by
  simp [nonEqPairs]

/-- Nonemptiness of `nonEqPairs aStar` when at least one player has two distinct actions. -/
theorem nonEqPairs_nonempty {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (aStar : ∀ i, A i) (hnt : ∃ i, Nontrivial (A i)) :
    (nonEqPairs aStar).Nonempty := by
  obtain ⟨i, hi⟩ := hnt
  obtain ⟨β, hβ⟩ := exists_ne (aStar i)
  exact ⟨⟨i, β⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hβ⟩⟩

/-- Minimum equilibrium payoff gap
$\Delta = \min_{i} \min_{\beta_i \ne \alpha^*_i}
[u_i(\alpha^*_i; \alpha^*_{-i}) - u_i(\beta_i; \alpha^*_{-i})]$. -/
noncomputable def eqGap {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (u : ι → (∀ j, A j) → ℝ) (aStar : ∀ i, A i) : ℝ :=
  if h : (nonEqPairs aStar).Nonempty then
    (nonEqPairs aStar).inf' h fun p ↦ u p.1 aStar - u p.1 (Function.update aStar p.1 p.2)
  else 0

/-- Half the minimum equilibrium payoff gap: $c = \Delta / 2$. -/
noncomputable def eqDrift {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (u : ι → (∀ j, A j) → ℝ) (aStar : ∀ i, A i) : ℝ :=
  eqGap u aStar / 2

/-- Definitional formula for `eqDrift`. -/
theorem eqDrift_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (u : ι → (∀ j, A j) → ℝ) (aStar : ∀ i, A i) :
    eqDrift u aStar = eqGap u aStar / 2 :=
  by rfl

/-- Positivity of `eqGap` at a strict equilibrium when some player has multiple actions. -/
theorem eqGap_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    {u : ι → (∀ j, A j) → ℝ} {aStar : ∀ i, A i}
    (hStrict : IsStrictMixedNashEquilibrium u (fun i ↦ Convexity.StdSimplex.single (aStar i)))
    (hnt : ∃ i, Nontrivial (A i)) :
    0 < eqGap u aStar := by
  have hne := nonEqPairs_nonempty aStar hnt
  rw [eqGap, dite_eq_left hne, Finset.lt_inf'_iff]
  intro p hp
  have hβ : p.2 ≠ aStar p.1 := (Finset.mem_filter.mp hp).2
  have hdev := hStrict p.1 (.single p.2) (Convexity.StdSimplex.single_injective.ne hβ)
  have hupd : Function.update (fun j ↦ Convexity.StdSimplex.single (R := ℝ) (aStar j))
      p.1 (.single p.2) =
      fun j ↦ Convexity.StdSimplex.single (Function.update aStar p.1 p.2 j) := by
    ext j
    by_cases hji : j = p.1
    · subst hji; simp
    · simp [hji]
  rw [hupd, GameTheory.mixedPayoff_single, GameTheory.mixedPayoff_single] at hdev
  linarith

/-- Positivity of `eqDrift` at a strict equilibrium when some player has multiple actions. -/
theorem eqDrift_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    {u : ι → (∀ j, A j) → ℝ} {aStar : ∀ i, A i}
    (hStrict : IsStrictMixedNashEquilibrium u (fun i ↦ Convexity.StdSimplex.single (aStar i)))
    (hnt : ∃ i, Nontrivial (A i)) :
    0 < eqDrift u aStar :=
  half_pos (eqGap_pos hStrict hnt)

/-- Lower bound `2 * eqDrift u aStar ≤ u i aStar - u i (Function.update aStar i β)` for
every non-equilibrium action `β ≠ aStar i`. -/
theorem two_mul_eqDrift_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (u : ι → (∀ j, A j) → ℝ) (aStar : ∀ i, A i)
    (i : ι) {β : A i} (hβ : β ≠ aStar i) :
    2 * eqDrift u aStar ≤ u i aStar - u i (Function.update aStar i β) := by
  have hp : (⟨i, β⟩ : Σ j, A j) ∈ nonEqPairs aStar :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hβ⟩
  have hne : (nonEqPairs aStar).Nonempty := ⟨⟨i, β⟩, hp⟩
  rw [eqDrift, mul_div_cancel₀ _ two_ne_zero, eqGap, dite_eq_left hne]
  exact Finset.inf'_le _ hp

/-- Ambient weight vector in $\prod_i \mathbb{R}^{A_i}$ associated to a strategy profile `x`. -/
def profileWeights {ι : Type*} {A : ι → Type*}
    (x : ∀ i, Convexity.StdSimplex ℝ (A i)) (i : ι) (α : A i) : ℝ :=
  (x i).weights α

/-- Pointwise evaluation formula for `profileWeights`. -/
@[simp, grind =]
theorem profileWeights_apply {ι : Type*} {A : ι → Type*}
    (x : ∀ i, Convexity.StdSimplex ℝ (A i)) (i : ι) (α : A i) :
    profileWeights x i α = (x i).weights α :=
  by rfl

/-- Ambient $\ell_\infty$ distance $\|x - y\|_\infty$ between strategy profiles `x` and `y`. -/
noncomputable def profileDist {ι : Type*} [Fintype ι]
    {A : ι → Type*} [∀ i, Fintype (A i)]
    (x y : ∀ i, Convexity.StdSimplex ℝ (A i)) : ℝ :=
  ‖profileWeights x - profileWeights y‖

/-- Definitional formula for `profileDist`. -/
theorem profileDist_def {ι : Type*} [Fintype ι]
    {A : ι → Type*} [∀ i, Fintype (A i)]
    (x y : ∀ i, Convexity.StdSimplex ℝ (A i)) :
    profileDist x y = ‖profileWeights x - profileWeights y‖ :=
  by rfl

/-- Nonnegativity of `profileDist`. -/
theorem profileDist_nonneg {ι : Type*} [Fintype ι]
    {A : ι → Type*} [∀ i, Fintype (A i)]
    (x y : ∀ i, Convexity.StdSimplex ℝ (A i)) :
    0 ≤ profileDist x y :=
  norm_nonneg _

/-- Entrywise absolute difference bound from `profileDist`. -/
theorem abs_weights_sub_le_profileDist {ι : Type*} [Fintype ι]
    {A : ι → Type*} [∀ i, Fintype (A i)]
    (x y : ∀ i, Convexity.StdSimplex ℝ (A i)) (i : ι) (α : A i) :
    |(x i).weights α - (y i).weights α| ≤ profileDist x y := by
  have h1 : ‖profileWeights x i α - profileWeights y i α‖ ≤
      ‖profileWeights x i - profileWeights y i‖ :=
    norm_le_pi_norm (profileWeights x i - profileWeights y i) α
  have h2 : ‖profileWeights x i - profileWeights y i‖ ≤
      ‖profileWeights x - profileWeights y‖ :=
    norm_le_pi_norm (profileWeights x - profileWeights y) i
  simpa [profileDist_def, Real.norm_eq_abs] using h1.trans h2

/-- Bound `profileDist x y ≤ r` from an entrywise bound. -/
theorem profileDist_le_of_forall {ι : Type*} [Fintype ι]
    {A : ι → Type*} [∀ i, Fintype (A i)]
    {x y : ∀ i, Convexity.StdSimplex ℝ (A i)} {r : ℝ}
    (hr : 0 ≤ r) (h : ∀ i (α : A i), |(x i).weights α - (y i).weights α| ≤ r) :
    profileDist x y ≤ r := by
  rw [profileDist_def, pi_norm_le_iff_of_nonneg hr]
  intro i
  rw [pi_norm_le_iff_of_nonneg hr]
  intro α
  simpa [Real.norm_eq_abs] using h i α

/-- Characterization of `profileDist x (single aStar) ≤ r` by
`∀ i, 1 - (x i).weights (aStar i) ≤ r`. -/
theorem profileDist_pure_le_iff {ι : Type*} [Fintype ι]
    {A : ι → Type*} [∀ i, Fintype (A i)]
    (x : ∀ i, Convexity.StdSimplex ℝ (A i)) (aStar : ∀ i, A i) {r : ℝ} (hr : 0 ≤ r) :
    profileDist x (fun i ↦ Convexity.StdSimplex.single (aStar i)) ≤ r ↔
      ∀ i, 1 - (x i).weights (aStar i) ≤ r := by
  classical
  constructor
  · intro h i
    have hle := abs_weights_sub_le_profileDist x
      (fun j ↦ Convexity.StdSimplex.single (aStar j)) i (aStar i)
    rw [Convexity.StdSimplex.weights_single, Finsupp.single_eq_same, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr ((x i).weights_apply_le_one (aStar i)))] at hle
    exact hle.trans h
  · intro h
    refine profileDist_le_of_forall hr fun i α ↦ ?_
    by_cases hα : α = aStar i
    · subst hα
      rw [Convexity.StdSimplex.weights_single, Finsupp.single_eq_same, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr ((x i).weights_apply_le_one _))]
      exact h i
    · rw [Convexity.StdSimplex.weights_single, Finsupp.single_apply, ite_eq_right
        (fun heq ↦ absurd heq.symm hα), sub_zero, abs_of_nonneg ((x i).weights_nonneg α)]
      have hsum : (x i).weights α + (x i).weights (aStar i) ≤ ∑ β : A i, (x i).weights β :=
        Finset.add_le_sum (fun _ _ ↦ (x i).weights_nonneg _)
          (Finset.mem_univ α) (Finset.mem_univ (aStar i)) hα
      rw [(x i).total_of_fintype] at hsum
      linarith [h i]

/-- Equality `1 - x.weights aStar = ∑ β ≠ aStar, x.weights β` for a simplex point `x`. -/
theorem one_sub_weights_eq_sum_ne {B : Type*} [Fintype B] [DecidableEq B]
    (x : Convexity.StdSimplex ℝ B) (aStar : B) :
    1 - x.weights aStar = ∑ β ∈ Finset.univ.filter (· ≠ aStar), x.weights β := by
  have htot : x.weights aStar + ∑ β ∈ Finset.univ.filter (· ≠ aStar), x.weights β = 1 := by
    rw [← x.total_of_fintype]
    have h := Finset.add_sum_erase Finset.univ x.weights (Finset.mem_univ aStar)
    have herase : Finset.univ.erase aStar = Finset.univ.filter (· ≠ aStar) := by
      ext β; simp [eq_comm]
    rw [herase] at h
    exact h
  linarith

end Games

/-! ## Decomposable Regularizers, Mirror Maps, and Logit Map -/

section Regularizers

/-- A steep decomposable regularizer kernel $\theta : [0, 1] \to \mathbb{R}$: continuous on
$[0, 1]$, twice differentiable on $(0, 1]$ with $\theta'' > 0$ on $(0, 1]$, and
$\theta'(0^+) = -\infty$. -/
structure DecomposableKernel where
  /-- Kernel potential function $\theta$ on $[0, 1]$. -/
  θ : ℝ → ℝ
  /-- First derivative $\theta'$ on $(0, 1]$. -/
  dθ : ℝ → ℝ
  /-- Second derivative $\theta''$ on $(0, 1]$. -/
  ddθ : ℝ → ℝ
  continuousOn_θ : ContinuousOn θ (Set.Icc 0 1)
  hasDerivWithinAt_θ : ∀ x ∈ Set.Ioc 0 1, HasDerivWithinAt θ (dθ x) (Set.Ioc 0 1) x
  hasDerivWithinAt_dθ : ∀ x ∈ Set.Ioc 0 1, HasDerivWithinAt dθ (ddθ x) (Set.Ioc 0 1) x
  ddθ_pos : ∀ x ∈ Set.Ioc 0 1, 0 < ddθ x
  tendsto_dθ_atBot : Tendsto dθ (𝓝[>] 0) atBot

/-- Negentropy kernel $\theta(x) = x \log x$ generating the Exponential Weights / logit map. -/
noncomputable def negEntropyKernel : DecomposableKernel where
  θ := fun x ↦ x * Real.log x
  dθ := fun x ↦ Real.log x + 1
  ddθ := fun x ↦ x⁻¹
  continuousOn_θ := Real.continuous_mul_log.continuousOn
  hasDerivWithinAt_θ := fun _ hx ↦ (Real.hasDerivAt_mul_log hx.1.ne').hasDerivWithinAt
  hasDerivWithinAt_dθ := fun _ hx ↦
    ((Real.hasDerivAt_log hx.1.ne').add_const 1).hasDerivWithinAt
  ddθ_pos := fun _ hx ↦ inv_pos.mpr hx.1
  tendsto_dθ_atBot :=
    Real.tendsto_log_nhdsGT_zero.atBot_add (tendsto_const_nhds (x := (1 : ℝ)))

/-- Potential formula for `negEntropyKernel`. -/
@[simp, grind =]
theorem negEntropyKernel_θ_apply (x : ℝ) : negEntropyKernel.θ x = x * Real.log x :=
  by rfl

/-- First-derivative formula for `negEntropyKernel`. -/
@[simp, grind =]
theorem negEntropyKernel_dθ_apply (x : ℝ) : negEntropyKernel.dθ x = Real.log x + 1 :=
  by rfl

/-- Second-derivative formula for `negEntropyKernel`. -/
@[simp, grind =]
theorem negEntropyKernel_ddθ_apply (x : ℝ) : negEntropyKernel.ddθ x = x⁻¹ :=
  by rfl

/-- Regularized linear objective $\langle y, x \rangle - \sum_{\alpha} \theta(x_\alpha)$ on the
standard simplex $\Delta(B)$. -/
noncomputable def mirrorObjective {B : Type*} [Fintype B] (K : DecomposableKernel)
    (y : B → ℝ) (x : Convexity.StdSimplex ℝ B) : ℝ :=
  ∑ α : B, (y α * x.weights α - K.θ (x.weights α))

/-- Definitional formula for `mirrorObjective`. -/
theorem mirrorObjective_def {B : Type*} [Fintype B] (K : DecomposableKernel)
    (y : B → ℝ) (x : Convexity.StdSimplex ℝ B) :
    mirrorObjective K y x = ∑ α : B, (y α * x.weights α - K.θ (x.weights α)) :=
  by rfl

/-- Continuity of `mirrorObjective K y` on `Convexity.StdSimplex ℝ B`. -/
theorem continuous_mirrorObjective {B : Type*} [Fintype B] (K : DecomposableKernel)
    (y : B → ℝ) : Continuous (mirrorObjective K y) := by
  classical
  have hdef : mirrorObjective K y =
      fun x : Convexity.StdSimplex ℝ B ↦ ∑ α : B, (y α * x.weights α - K.θ (x.weights α)) := by
    ext x; exact mirrorObjective_def K y x
  have hterm (α : B) : Continuous (fun x : Convexity.StdSimplex ℝ B ↦
      y α * x.weights α - K.θ (x.weights α)) := by
    have hw : Continuous (fun x : Convexity.StdSimplex ℝ B ↦ x.weights α) :=
      Convexity.StdSimplex.continuous_weights_apply ℝ α
    have hθ : Continuous (fun x : Convexity.StdSimplex ℝ B ↦ K.θ (x.weights α)) :=
      K.continuousOn_θ.comp_continuous hw fun x ↦ ⟨x.weights_nonneg α, x.weights_apply_le_one α⟩
    exact (continuous_const.mul hw).sub hθ
  have hsum : ∀ s : Finset B, Continuous (fun x : Convexity.StdSimplex ℝ B ↦
      ∑ α ∈ s, (y α * x.weights α - K.θ (x.weights α))) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hterm a).add ih
  rw [hdef]
  exact hsum Finset.univ

/-- Existence of a maximizer of `mirrorObjective K y` over `Convexity.StdSimplex ℝ B`. -/
theorem exists_isMaxOn_mirrorObjective {B : Type*} [Fintype B] [Nonempty B]
    (K : DecomposableKernel) (y : B → ℝ) :
    ∃ x : Convexity.StdSimplex ℝ B, IsMaxOn (mirrorObjective K y) Set.univ x :=
  (isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (continuous_mirrorObjective K y).continuousOn).imp fun _ hx ↦ hx.2

/-- Mirror map $Q_K(y) = \mathrm{argmax}_{x \in \Delta(B)} \{\langle y, x \rangle - h(x)\}$
for a single player with decomposable kernel `K`. -/
noncomputable def mirrorSimplex {B : Type*} [Fintype B] [Nonempty B]
    (K : DecomposableKernel) (y : B → ℝ) : Convexity.StdSimplex ℝ B :=
  Classical.choose (exists_isMaxOn_mirrorObjective K y)

/-- Defining maximality property of `mirrorSimplex`. -/
theorem isMaxOn_mirrorSimplex {B : Type*} [Fintype B] [Nonempty B]
    (K : DecomposableKernel) (y : B → ℝ) :
    IsMaxOn (mirrorObjective K y) Set.univ (mirrorSimplex K y) :=
  Classical.choose_spec (exists_isMaxOn_mirrorObjective K y)

/-- Ensemble mirror map $Q(y) = (Q_{K_i}(y_i))_{i \in \mathcal{N}}$. -/
noncomputable def mirrorProfile {ι : Type*} {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (K : ι → DecomposableKernel) (y : ∀ i, A i → ℝ) (i : ι) :
    Convexity.StdSimplex ℝ (A i) :=
  mirrorSimplex (K i) (y i)

/-- Pointwise evaluation formula for `mirrorProfile`. -/
@[simp, grind =]
theorem mirrorProfile_apply {ι : Type*} {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (K : ι → DecomposableKernel) (y : ∀ i, A i → ℝ) (i : ι) :
    mirrorProfile K y i = mirrorSimplex (K i) (y i) :=
  by rfl

/-- Logit best response $\Lambda(y) \in \Delta(B)$ via `PaperLib.InformationTheory.softmax`. -/
noncomputable def logitSimplex {B : Type*} [Fintype B] [Nonempty B]
    (y : B → ℝ) : Convexity.StdSimplex ℝ B where
  weights := Finsupp.equivFunOnFinite.symm (PaperLib.InformationTheory.softmax y)
  nonneg := fun α ↦ by
    simpa using PaperLib.InformationTheory.softmax_nonneg y α
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simpa [Finsupp.equivFunOnFinite_symm_apply_apply] using
      PaperLib.InformationTheory.sum_softmax y

/-- Weight formula for `logitSimplex`. -/
@[simp, grind =]
theorem weights_logitSimplex {B : Type*} [Fintype B] [Nonempty B]
    (y : B → ℝ) (α : B) :
    (logitSimplex y).weights α = PaperLib.InformationTheory.softmax y α := by
  simp [logitSimplex]

/-- Continuity of `logitSimplex` on `B → ℝ`. -/
@[fun_prop]
theorem continuous_logitSimplex {B : Type*} [Fintype B] [Nonempty B] :
    Continuous (logitSimplex (B := B)) := by
  rw [(Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ B).continuous_iff]
  refine continuous_pi fun α ↦ ?_
  simp only [Function.comp_def, weights_logitSimplex, PaperLib.InformationTheory.softmax_def]
  have hden : Continuous (fun y : B → ℝ ↦ ∑ β : B, Real.exp (y β)) := by fun_prop
  exact (Real.continuous_exp.comp (continuous_apply α)).div hden
    fun y ↦ (Finset.sum_pos (fun β _ ↦ Real.exp_pos (y β)) Finset.univ_nonempty).ne'

/-- Ensemble logit map $\Lambda(y) = (\Lambda_i(y_i))_{i \in \mathcal{N}}$. -/
noncomputable def logitProfile {ι : Type*} {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (y : ∀ i, A i → ℝ) (i : ι) :
    Convexity.StdSimplex ℝ (A i) :=
  logitSimplex (y i)

/-- Pointwise evaluation formula for `logitProfile`. -/
theorem logitProfile_apply {ι : Type*} {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (y : ∀ i, A i → ℝ) (i : ι) :
    logitProfile y i = logitSimplex (y i) :=
  by rfl

/-- Weight formula for `logitProfile`. -/
@[simp, grind =]
theorem weights_logitProfile {ι : Type*} {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (y : ∀ i, A i → ℝ) (i : ι) (α : A i) :
    (logitProfile y i).weights α = PaperLib.InformationTheory.softmax (y i) α :=
  weights_logitSimplex (y i) α

end Regularizers

/-! ## Continuous-Time and Discrete-Time FTXL Systems -/

section Dynamics

/-- Continuous-time `(FTXL-D)` ODE system with vanishing friction $r/t$ ($r \ge 0$) and zero
initial velocity $\dot{y}(0) = 0$: $\dot{y}(t) = p(t)$ on $[0, \infty)$ and
$\dot{p}(t) = v(Q(y(t))) - \frac{r}{t} p(t)$ for $t > 0$ with $p(0) = 0$. -/
def IsContinuousFtxlOrbit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (u : ι → (∀ j, A j) → ℝ) (K : ι → DecomposableKernel) (r : ℝ)
    (y p : ℝ → ∀ i, A i → ℝ) : Prop :=
  ContinuousOn y (Set.Ici 0) ∧
  ContinuousOn p (Set.Ici 0) ∧
  p 0 = 0 ∧
  (∀ t ≥ 0, HasDerivWithinAt y (p t) (Set.Ici 0) t) ∧
  (∀ t > 0, HasDerivAt p (payoffField u (mirrorProfile K (y t)) - (r / t) • p t) t)

/-- Equivalence unfolding `IsContinuousFtxlOrbit`. -/
theorem isContinuousFtxlOrbit_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (u : ι → (∀ j, A j) → ℝ) (K : ι → DecomposableKernel) (r : ℝ)
    (y p : ℝ → ∀ i, A i → ℝ) :
    IsContinuousFtxlOrbit u K r y p ↔
      ContinuousOn y (Set.Ici 0) ∧ ContinuousOn p (Set.Ici 0) ∧ p 0 = 0 ∧
        (∀ t ≥ 0, HasDerivWithinAt y (p t) (Set.Ici 0) t) ∧
        (∀ t > 0, HasDerivAt p (payoffField u (mirrorProfile K (y t)) - (r / t) • p t) t) :=
  by rfl

/-- Continuous-time `(FTXL-D)` ODE system with non-vanishing friction $r > 0$ and zero initial
velocity $\dot{y}(0) = 0$. -/
def IsContinuousFtxlConstFrictionOrbit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (u : ι → (∀ j, A j) → ℝ) (K : ι → DecomposableKernel) (r : ℝ)
    (y p : ℝ → ∀ i, A i → ℝ) : Prop :=
  ContinuousOn y (Set.Ici 0) ∧
  ContinuousOn p (Set.Ici 0) ∧
  p 0 = 0 ∧
  (∀ t ≥ 0, HasDerivWithinAt y (p t) (Set.Ici 0) t) ∧
  (∀ t > 0, HasDerivAt p (payoffField u (mirrorProfile K (y t)) - r • p t) t)

/-- Equivalence unfolding `IsContinuousFtxlConstFrictionOrbit`. -/
theorem isContinuousFtxlConstFrictionOrbit_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (u : ι → (∀ j, A j) → ℝ) (K : ι → DecomposableKernel) (r : ℝ)
    (y p : ℝ → ∀ i, A i → ℝ) :
    IsContinuousFtxlConstFrictionOrbit u K r y p ↔
      ContinuousOn y (Set.Ici 0) ∧ ContinuousOn p (Set.Ici 0) ∧ p 0 = 0 ∧
        (∀ t ≥ 0, HasDerivWithinAt y (p t) (Set.Ici 0) t) ∧
        (∀ t > 0, HasDerivAt p (payoffField u (mirrorProfile K (y t)) - r • p t) t) :=
  by rfl

/-- 1-based discrete-time undamped `(FTXL)` recursion ($n \ge 1$, $p_1 = 0$):
$p_{n+1} = p_n + \gamma \hat{v}_n$, $y_{n+1} = y_n + \gamma p_{n+1}$, $x_n = Q(y_n)$. -/
def IsDiscreteFtxlRec {ι : Type*} {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (K : ι → DecomposableKernel) (γ : ℝ)
    (signal : ℕ → ∀ i, A i → ℝ) (y p : ℕ → ∀ i, A i → ℝ)
    (x : ℕ → ∀ i, Convexity.StdSimplex ℝ (A i)) : Prop :=
  p 1 = 0 ∧
  (∀ n ≥ 1, p (n + 1) = p n + γ • signal n) ∧
  (∀ n ≥ 1, y (n + 1) = y n + γ • p (n + 1)) ∧
  (∀ n ≥ 1, x n = mirrorProfile K (y n))

/-- Equivalence unfolding `IsDiscreteFtxlRec`. -/
theorem isDiscreteFtxlRec_iff {ι : Type*} {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (K : ι → DecomposableKernel) (γ : ℝ)
    (signal : ℕ → ∀ i, A i → ℝ) (y p : ℕ → ∀ i, A i → ℝ)
    (x : ℕ → ∀ i, Convexity.StdSimplex ℝ (A i)) :
    IsDiscreteFtxlRec K γ signal y p x ↔
      p 1 = 0 ∧
      (∀ n ≥ 1, p (n + 1) = p n + γ • signal n) ∧
      (∀ n ≥ 1, y (n + 1) = y n + γ • p (n + 1)) ∧
      (∀ n ≥ 1, x n = mirrorProfile K (y n)) :=
  by rfl

/-- 1-based discrete-time `(FTXL)` with vanishing friction $r/n$ ($n \ge 1$, $p_1 = 0$). -/
def IsDiscreteFtxlFrictionRec {ι : Type*} {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (K : ι → DecomposableKernel) (γ r : ℝ)
    (signal : ℕ → ∀ i, A i → ℝ) (y p : ℕ → ∀ i, A i → ℝ)
    (x : ℕ → ∀ i, Convexity.StdSimplex ℝ (A i)) : Prop :=
  p 1 = 0 ∧
  (∀ n ≥ 1, p (n + 1) = (1 - γ * r / (n : ℝ)) • p n + γ • signal n) ∧
  (∀ n ≥ 1, y (n + 1) = y n + γ • p (n + 1)) ∧
  (∀ n ≥ 1, x n = mirrorProfile K (y n))

/-- Equivalence unfolding `IsDiscreteFtxlFrictionRec`. -/
theorem isDiscreteFtxlFrictionRec_iff {ι : Type*} {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (K : ι → DecomposableKernel) (γ r : ℝ)
    (signal : ℕ → ∀ i, A i → ℝ) (y p : ℕ → ∀ i, A i → ℝ)
    (x : ℕ → ∀ i, Convexity.StdSimplex ℝ (A i)) :
    IsDiscreteFtxlFrictionRec K γ r signal y p x ↔
      p 1 = 0 ∧
      (∀ n ≥ 1, p (n + 1) = (1 - γ * r / (n : ℝ)) • p n + γ • signal n) ∧
      (∀ n ≥ 1, y (n + 1) = y n + γ • p (n + 1)) ∧
      (∀ n ≥ 1, x n = mirrorProfile K (y n)) :=
  by rfl

/-- 1-based discrete-time `(FTXL)` with non-vanishing friction $r$ ($n \ge 1$, $p_1 = 0$). -/
def IsDiscreteFtxlConstFrictionRec {ι : Type*} {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (K : ι → DecomposableKernel) (γ r : ℝ)
    (signal : ℕ → ∀ i, A i → ℝ) (y p : ℕ → ∀ i, A i → ℝ)
    (x : ℕ → ∀ i, Convexity.StdSimplex ℝ (A i)) : Prop :=
  p 1 = 0 ∧
  (∀ n ≥ 1, p (n + 1) = (1 - γ * r) • p n + γ • signal n) ∧
  (∀ n ≥ 1, y (n + 1) = y n + γ • p (n + 1)) ∧
  (∀ n ≥ 1, x n = mirrorProfile K (y n))

/-- Equivalence unfolding `IsDiscreteFtxlConstFrictionRec`. -/
theorem isDiscreteFtxlConstFrictionRec_iff {ι : Type*} {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (K : ι → DecomposableKernel) (γ r : ℝ)
    (signal : ℕ → ∀ i, A i → ℝ) (y p : ℕ → ∀ i, A i → ℝ)
    (x : ℕ → ∀ i, Convexity.StdSimplex ℝ (A i)) :
    IsDiscreteFtxlConstFrictionRec K γ r signal y p x ↔
      p 1 = 0 ∧
      (∀ n ≥ 1, p (n + 1) = (1 - γ * r) • p n + γ • signal n) ∧
      (∀ n ≥ 1, y (n + 1) = y n + γ • p (n + 1)) ∧
      (∀ n ≥ 1, x n = mirrorProfile K (y n)) :=
  by rfl

/-- Explicit exploration mixed weight $\hat{x}_{\alpha} = (1 - \varepsilon) x_{\alpha} +
\varepsilon / |A_i|$ for player `i`. -/
noncomputable def banditMixWeight {B : Type*} [Fintype B]
    (ε : ℝ) (x : Convexity.StdSimplex ℝ B) (α : B) : ℝ :=
  (1 - ε) * x.weights α + ε / (Fintype.card B : ℝ)

/-- Pointwise evaluation formula for `banditMixWeight`. -/
@[simp, grind =]
theorem banditMixWeight_apply {B : Type*} [Fintype B]
    (ε : ℝ) (x : Convexity.StdSimplex ℝ B) (α : B) :
    banditMixWeight ε x α = (1 - ε) * x.weights α + ε / (Fintype.card B : ℝ) :=
  by rfl

/-- Positivity of `banditMixWeight` when `0 < ε` and `ε ≤ 1`. -/
theorem banditMixWeight_pos {B : Type*} [Fintype B] [Nonempty B] {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (x : Convexity.StdSimplex ℝ B) (α : B) :
    0 < banditMixWeight ε x α := by
  have h1 : 0 ≤ (1 - ε) * x.weights α :=
    mul_nonneg (sub_nonneg.mpr hε1) (x.weights_nonneg α)
  have h2 : 0 < ε / (Fintype.card B : ℝ) :=
    div_pos hε0 (Nat.cast_pos.mpr Fintype.card_pos)
  linarith [banditMixWeight_apply ε x α]

/-- Sum of `banditMixWeight` over `B` is `1`. -/
theorem sum_banditMixWeight {B : Type*} [Fintype B] [Nonempty B]
    (ε : ℝ) (x : Convexity.StdSimplex ℝ B) :
    ∑ α : B, banditMixWeight ε x α = 1 := by
  simp only [banditMixWeight_apply, Finset.sum_add_distrib, ← Finset.mul_sum,
    x.total_of_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [hcard]
  ring

/-- Importance-weighted estimator `(IWE)` signal
$\hat{v}_{i,\alpha} = \mathbf{1}_{\{a_i = \alpha\}} \frac{u_i(a)}{\hat{x}_{i,\alpha}}$. -/
noncomputable def banditIweSignal {ι : Type*} {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (u : ι → (∀ j, A j) → ℝ) (ε : ℝ)
    (x : ∀ j, Convexity.StdSimplex ℝ (A j)) (a : ∀ j, A j) (i : ι) (α : A i) : ℝ :=
  if a i = α then u i a / banditMixWeight ε (x i) α else 0

/-- Pointwise evaluation formula for `banditIweSignal`. -/
@[simp, grind =]
theorem banditIweSignal_apply {ι : Type*} {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (u : ι → (∀ j, A j) → ℝ) (ε : ℝ)
    (x : ∀ j, Convexity.StdSimplex ℝ (A j)) (a : ∀ j, A j) (i : ι) (α : A i) :
    banditIweSignal u ε x a i α =
      if a i = α then u i a / banditMixWeight ε (x i) α else 0 :=
  by rfl

/-- Realization-based stochastic `(FTXL)` trajectory law: deterministic initial score `y₀`,
adapted scores, step-`(n+1)` measurable actions with conditional law $\prod_i x_{n,i}$ given
$\mathcal{F}_n$, and `(FTXL)` recursion with pure payoff signals $v(a_n)$. -/
def IsRealizationFtxl {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (u : ι → (∀ j, A j) → ℝ) (K : ι → DecomposableKernel) (γ : ℝ)
    (y₀ : ∀ i, A i → ℝ) (μ : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (y p : ℕ → Ω → ∀ i, A i → ℝ) (x : ℕ → Ω → ∀ i, Convexity.StdSimplex ℝ (A i))
    (a : ℕ → Ω → ∀ i, A i) : Prop :=
  (∀ ω, y 1 ω = y₀) ∧
  (∀ n ≥ 1, StronglyMeasurable[ℱ n] (y n)) ∧
  (∀ n ≥ 1, ∀ b : ∀ i, A i, MeasurableSet[ℱ (n + 1)] {ω | a n ω = b}) ∧
  (∀ n ≥ 1, ∀ b : ∀ i, A i,
    μ[{ω | a n ω = b}.indicator (fun _ ↦ (1 : ℝ)) | ℱ n] =ᵐ[μ]
      fun ω ↦ ∏ i, (x n ω i).weights (b i)) ∧
  (∀ ω, IsDiscreteFtxlRec K γ (fun n i ↦ purePayoffVector u i (a n ω))
    (fun n ↦ y n ω) (fun n ↦ p n ω) (fun n ↦ x n ω))

/-- Equivalence unfolding `IsRealizationFtxl`. -/
theorem isRealizationFtxl_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (u : ι → (∀ j, A j) → ℝ) (K : ι → DecomposableKernel) (γ : ℝ)
    (y₀ : ∀ i, A i → ℝ) (μ : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (y p : ℕ → Ω → ∀ i, A i → ℝ) (x : ℕ → Ω → ∀ i, Convexity.StdSimplex ℝ (A i))
    (a : ℕ → Ω → ∀ i, A i) :
    IsRealizationFtxl u K γ y₀ μ ℱ y p x a ↔
      (∀ ω, y 1 ω = y₀) ∧
      (∀ n ≥ 1, StronglyMeasurable[ℱ n] (y n)) ∧
      (∀ n ≥ 1, ∀ b : ∀ i, A i, MeasurableSet[ℱ (n + 1)] {ω | a n ω = b}) ∧
      (∀ n ≥ 1, ∀ b : ∀ i, A i,
        μ[{ω | a n ω = b}.indicator (fun _ ↦ (1 : ℝ)) | ℱ n] =ᵐ[μ]
          fun ω ↦ ∏ i, (x n ω i).weights (b i)) ∧
      (∀ ω, IsDiscreteFtxlRec K γ (fun n i ↦ purePayoffVector u i (a n ω))
        (fun n ↦ y n ω) (fun n ↦ p n ω) (fun n ↦ x n ω)) :=
  by rfl

/-- Bandit-feedback stochastic `(FTXL)` trajectory law with exploration schedule `ε`:
adapted scores, step-`(n+1)` measurable actions with conditional product law
$\prod_i ((1 - \varepsilon_n) x_{n,i} + \varepsilon_n \mathrm{unif}_{A_i})$ given
$\mathcal{F}_n$, and `(FTXL)` recursion with `(IWE)` signals. -/
def IsBanditFtxl {ι : Type*} [Fintype ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ i, DecidableEq (A i)]
    (u : ι → (∀ j, A j) → ℝ) (K : ι → DecomposableKernel) (γ : ℝ)
    (ε : ℕ → ℝ) (y₀ : ∀ i, A i → ℝ)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (y p : ℕ → Ω → ∀ i, A i → ℝ) (x : ℕ → Ω → ∀ i, Convexity.StdSimplex ℝ (A i))
    (a : ℕ → Ω → ∀ i, A i) : Prop :=
  (∀ ω, y 1 ω = y₀) ∧
  (∀ n ≥ 1, StronglyMeasurable[ℱ n] (y n)) ∧
  (∀ n ≥ 1, ∀ b : ∀ i, A i, MeasurableSet[ℱ (n + 1)] {ω | a n ω = b}) ∧
  (∀ n ≥ 1, ∀ b : ∀ i, A i,
    μ[{ω | a n ω = b}.indicator (fun _ ↦ (1 : ℝ)) | ℱ n] =ᵐ[μ]
      fun ω ↦ ∏ i, banditMixWeight (ε n) (x n ω i) (b i)) ∧
  (∀ ω, IsDiscreteFtxlRec K γ (fun n ↦ banditIweSignal u (ε n) (x n ω) (a n ω))
    (fun n ↦ y n ω) (fun n ↦ p n ω) (fun n ↦ x n ω))

/-- Equivalence unfolding `IsBanditFtxl`. -/
theorem isBanditFtxl_iff {ι : Type*} [Fintype ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ i, DecidableEq (A i)]
    (u : ι → (∀ j, A j) → ℝ) (K : ι → DecomposableKernel) (γ : ℝ)
    (ε : ℕ → ℝ) (y₀ : ∀ i, A i → ℝ)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (y p : ℕ → Ω → ∀ i, A i → ℝ) (x : ℕ → Ω → ∀ i, Convexity.StdSimplex ℝ (A i))
    (a : ℕ → Ω → ∀ i, A i) :
    IsBanditFtxl u K γ ε y₀ μ ℱ y p x a ↔
      (∀ ω, y 1 ω = y₀) ∧
      (∀ n ≥ 1, StronglyMeasurable[ℱ n] (y n)) ∧
      (∀ n ≥ 1, ∀ b : ∀ i, A i, MeasurableSet[ℱ (n + 1)] {ω | a n ω = b}) ∧
      (∀ n ≥ 1, ∀ b : ∀ i, A i,
        μ[{ω | a n ω = b}.indicator (fun _ ↦ (1 : ℝ)) | ℱ n] =ᵐ[μ]
          fun ω ↦ ∏ i, banditMixWeight (ε n) (x n ω i) (b i)) ∧
      (∀ ω, IsDiscreteFtxlRec K γ (fun n ↦ banditIweSignal u (ε n) (x n ω) (a n ω))
        (fun n ↦ y n ω) (fun n ↦ p n ω) (fun n ↦ x n ω)) :=
  by rfl

end Dynamics

end

end Papers.arxiv_2412_20365
