module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fathima Zarin Faizal, Asuman Ozdaglar,
   Martin J. Wainwright, "Finite-Sample Guarantees for Learning Dynamics in Zero-Sum Polymatrix
   Games", arXiv:2407.20128, https://arxiv.org/abs/2407.20128. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.Entropy.Tsallis
public import PaperLib.Optimization.GameTheory.RegularizedMatrixGame
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Zero-Sum Polymatrix Games and Smoothed Best-Response Dynamics

Formalizes the foundational objects from Faizal, Ozdaglar, and Wainwright (`arXiv:2407.20128`,
Sections 2–4 and Appendices):

- Zero-sum polymatrix games via block payoff matrices `R : Matrix (Σ i, A i) (Σ i, A i) ℝ`
  with zero diagonal blocks and entrywise magnitude bounded by `1` (`IsPolymatrixPayoff`,
  `IsZeroSumPolymatrixGame`), expected payoff vectors `expectedPayoff`, and pure-action utility
  `polymatrixUtility`.
- Nash equilibrium (`IsNashEquilibrium`), $\varepsilon$-Nash equilibrium (`IsEpsNashEquilibrium`),
  and Nash gap (`nashGap`).
- Shannon entropy (`InformationTheory.finiteShannonEntropy`), $\tau$-regularized best response
  (`regBestResp`, backed by `InformationTheory.temperedSoftmax`), and $\tau$-regularized Nash
  equilibrium (`IsTauRegNashEquilibrium`).
- Lyapunov functions `stratLyap` ($\mathcal{V}$), `harrisLyap` ($\mathcal{V}_H$),
  `altLyap` ($\mathcal{V}_{\mathrm{alt}}$), `klLyap` ($\mathcal{V}_{\mathrm{KL}}$),
  `qLyap` ($\mathcal{W}$), and `totLyap` ($\mathcal{T}$).
- Full-information dynamics (`algFullStep`, `algFullIter`) and minimal-information two-timescale
  dynamics (`algPartialStrategyStep`, `tdStep`, `tdStepNeg`, `IsAlgPartialProcess`,
  `IsDeltaGood`), plus step-size and timescale parameters (`tauChoice`, `timescaleSep`,
  `betaChoice`) and two-player block specialization (`twoPlayerBlockMatrix`).

## Source correspondence

Corresponds to `PolymatrixArxiv.tex`:
- Section `\label{SecZS}`.
- Section `\label{SecSmoothedBR}`.
- Algorithms `\label{AlgFull}` and `\label{AlgPartial}`.
- Section `\label{SecLyap}`
  and Section `\label{sec:lyapunov_remarks}`.
- Section `\label{SecLemTotDrift}`.

## Formalization Notes

In `PolymatrixArxiv.tex` (lines 821, 843, 856, 900), `AlgPartial` prints a minus sign in the TD
update `q_{k+1} = q_k - α_k (E(a_k)/π_k(a_k)) (R e(a_k) - q_k)`, whereas
`\label{SecLemCoupledDrift}` (line 2532) uses the plus sign `q_k + α_k ...`. Both `tdStep`
(repaired plus-sign update) and `tdStepNeg` (literal minus-sign update, refuted in `Errata.lean`)
are defined here.
-/

noncomputable section

open scoped BigOperators Matrix MeasureTheory Matrix.Norms.L2Operator ProbabilityTheory
open Finset GameTheory InformationTheory MeasureTheory ProbabilityTheory Set

public section

namespace InformationTheory

/-- Partition function $Z(\beta, u) = \sum_{x} \exp(\beta u(x))$ at inverse temperature $\beta$. -/
@[expose] def partitionFun {X : Type*} [Fintype X] (β : ℝ) (u : X → ℝ) : ℝ :=
  ∑ x : X, Real.exp (β * u x)

/-- Definitional unfolding of `InformationTheory.partitionFun`. -/
lemma partitionFun_def {X : Type*} [Fintype X] (β : ℝ) (u : X → ℝ) :
    partitionFun β u = ∑ x : X, Real.exp (β * u x) := by rfl

/-- Log-partition function $\log Z(\beta, u)$ at inverse temperature $\beta$. -/
@[expose] def logPartition {X : Type*} [Fintype X] (β : ℝ) (u : X → ℝ) : ℝ :=
  Real.log (partitionFun β u)

/-- Definitional unfolding of `InformationTheory.logPartition`. -/
lemma logPartition_def {X : Type*} [Fintype X] (β : ℝ) (u : X → ℝ) :
    logPartition β u = Real.log (partitionFun β u) := by rfl

/-- Tempered softmax (Boltzmann) distribution at inverse temperature $\beta$. -/
@[expose] def temperedSoftmax {X : Type*} [Fintype X] (β : ℝ) (u : X → ℝ) (x : X) : ℝ :=
  Real.exp (β * u x) / ∑ x' : X, Real.exp (β * u x')

/-- Every coordinate of `temperedSoftmax` is strictly positive on a nonempty finite type. -/
theorem temperedSoftmax_pos {X : Type*} [Fintype X] [Nonempty X] (β : ℝ) (u : X → ℝ) (x : X) :
    0 < temperedSoftmax β u x :=
  div_pos (Real.exp_pos _) (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty)

/-- `temperedSoftmax β u` is a probability distribution on any nonempty finite type. -/
theorem isProbDist_temperedSoftmax {X : Type*} [Fintype X] [Nonempty X] (β : ℝ) (u : X → ℝ) :
    IsProbDist (temperedSoftmax β u) := by
  refine ⟨fun x ↦ (temperedSoftmax_pos β u x).le, ?_⟩
  have hpos : 0 < ∑ x' : X, Real.exp (β * u x') :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  simp only [temperedSoftmax, ← Finset.sum_div, div_self hpos.ne']

end InformationTheory

end

namespace Papers.arxiv_2407_20128

public section

/-! ### 1. Polymatrix Payoff Structure, Profiles, and Expected Payoffs -/

section PolymatrixGame

variable {ι : Type*} {A : ι → Type*}

/-- Extract the pairwise payoff matrix $R^{(i,j)} \in \mathbb{R}^{|\mathcal{A}^i| \times
|\mathcal{A}^j|}$ from the joint block matrix `R`. -/
def edgePayoff (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (i j : ι) : Matrix (A i) (A j) ℝ :=
  Matrix.of fun a b ↦ R ⟨i, a⟩ ⟨j, b⟩

/-- Unfolding formula for `edgePayoff`. -/
lemma edgePayoff_def (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (i j : ι) :
    edgePayoff R i j = Matrix.of fun a b ↦ R ⟨i, a⟩ ⟨j, b⟩ := by rfl

/-- Entrywise evaluation of `edgePayoff`. -/
@[simp, grind =] lemma edgePayoff_apply (R : Matrix (Σ i, A i) (Σ i, A i) ℝ)
    (i j : ι) (a : A i) (b : A j) : edgePayoff R i j a b = R ⟨i, a⟩ ⟨j, b⟩ := by rfl

/-- Concatenate a family of player vectors `x : ∀ i, A i → ℝ` into a joint vector on `Σ i, A i`. -/
def jointVec (x : ∀ i, A i → ℝ) : (Σ i, A i) → ℝ := fun p ↦ x p.1 p.2

/-- Unfolding formula for `jointVec`. -/
lemma jointVec_def (x : ∀ i, A i → ℝ) : jointVec x = fun p ↦ x p.1 p.2 := by rfl

/-- Coordinate evaluation of `jointVec`. -/
@[simp, grind =] lemma jointVec_apply (x : ∀ i, A i → ℝ) (i : ι) (a : A i) :
    jointVec x ⟨i, a⟩ = x i a := by rfl

/-- Split a joint vector on `Σ i, A i` back into per-player vectors. -/
def splitVec (v : (Σ i, A i) → ℝ) (i : ι) (a : A i) : ℝ := v ⟨i, a⟩

/-- Unfolding formula for `splitVec`. -/
lemma splitVec_def (v : (Σ i, A i) → ℝ) : splitVec v = fun i a ↦ v ⟨i, a⟩ := by rfl

/-- Coordinate evaluation of `splitVec`. -/
@[simp, grind =] lemma splitVec_apply (v : (Σ i, A i) → ℝ) (i : ι) (a : A i) :
    splitVec v i a = v ⟨i, a⟩ := by rfl

@[simp] lemma splitVec_jointVec (x : ∀ i, A i → ℝ) : splitVec (jointVec x) = x := by rfl

@[simp] lemma jointVec_splitVec (v : (Σ i, A i) → ℝ) : jointVec (splitVec v) = v := by rfl

/-- `jointVec` preserves pointwise addition. -/
@[simp] lemma jointVec_add (x y : ∀ i, A i → ℝ) :
    jointVec (x + y) = jointVec x + jointVec y := by rfl

/-- `jointVec` preserves pointwise subtraction. -/
@[simp] lemma jointVec_sub (x y : ∀ i, A i → ℝ) :
    jointVec (x - y) = jointVec x - jointVec y := by rfl

/-- `jointVec` preserves scalar multiplication. -/
@[simp] lemma jointVec_smul (c : ℝ) (x : ∀ i, A i → ℝ) :
    jointVec (c • x) = c • jointVec x := by rfl

/-- Maximum action-set cardinality $A_{\max} = \max_{i \in \iota} |\mathcal{A}^i|$. -/
def maxActions [Fintype ι] [Nonempty ι] (A : ι → Type*) [∀ i, Fintype (A i)] : ℕ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ Fintype.card (A i)

/-- Unfolding formula for `maxActions`. -/
lemma maxActions_def [Fintype ι] [Nonempty ι] (A : ι → Type*) [∀ i, Fintype (A i)] :
    maxActions A = Finset.univ.sup' Finset.univ_nonempty fun i ↦ Fintype.card (A i) := by rfl

/-- Every player's action cardinality is bounded above by `maxActions A`. -/
theorem card_le_maxActions [Fintype ι] [Nonempty ι] [∀ i, Fintype (A i)] (i : ι) :
    Fintype.card (A i) ≤ maxActions A := by
  rw [maxActions_def]
  exact Finset.le_sup' (fun j ↦ Fintype.card (A j)) (Finset.mem_univ i)

/-- If every player has a nonempty action set, `0 < maxActions A`. -/
theorem maxActions_pos [Fintype ι] [Nonempty ι] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] :
    0 < maxActions A :=
  Nat.lt_of_lt_of_le Fintype.card_pos (card_le_maxActions (Classical.arbitrary ι))

/-- Uniform strategy profile $\pi_{\mathrm{unif}}^i(a^i) = |\mathcal{A}^i|^{-1}$. -/
def uniformProfile [∀ i, Fintype (A i)] : ∀ i, A i → ℝ :=
  fun i _ ↦ (Fintype.card (A i) : ℝ)⁻¹

/-- Unfolding formula for `uniformProfile`. -/
lemma uniformProfile_def [∀ i, Fintype (A i)] :
    uniformProfile (A := A) = fun i _ ↦ (Fintype.card (A i) : ℝ)⁻¹ := by rfl

/-- Coordinate evaluation of `uniformProfile`. -/
@[simp, grind =] lemma uniformProfile_apply [∀ i, Fintype (A i)] (i : ι) (a : A i) :
    uniformProfile (A := A) i a = (Fintype.card (A i) : ℝ)⁻¹ := by rfl

/-- `uniformProfile` is a valid probability distribution on every nonempty action space. -/
theorem isProbDist_uniformProfile [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (i : ι) :
    IsProbDist (uniformProfile (A := A) i) := by
  rw [uniformProfile_def]
  exact GameTheory.isProbDist_uniform

/-- Pure-strategy polymatrix utility for player `i` under action profile `a`. -/
def polymatrixUtility [Fintype ι] (R : Matrix (Σ i, A i) (Σ i, A i) ℝ)
    (i : ι) (a : ∀ j, A j) : ℝ :=
  ∑ j : ι, R ⟨i, a i⟩ ⟨j, a j⟩

/-- Unfolding formula for `polymatrixUtility`. -/
lemma polymatrixUtility_def [Fintype ι] (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) :
    polymatrixUtility R = fun i a ↦ ∑ j : ι, R ⟨i, a i⟩ ⟨j, a j⟩ := by rfl

/-- Pointwise evaluation of `polymatrixUtility`. -/
@[simp, grind =] lemma polymatrixUtility_apply [Fintype ι]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (i : ι) (a : ∀ j, A j) :
    polymatrixUtility R i a = ∑ j : ι, R ⟨i, a i⟩ ⟨j, a j⟩ := by rfl

/-- Expected payoff vector $q^i(\pi^{-i}) = \sum_{j} R^{(i,j)} \pi^j$ for player `i`. -/
def expectedPayoff [Fintype ι] [∀ i, Fintype (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (π : ∀ i, A i → ℝ) (i : ι) (a : A i) : ℝ :=
  ∑ j : ι, ∑ b : A j, R ⟨i, a⟩ ⟨j, b⟩ * π j b

/-- Unfolding formula for `expectedPayoff`. -/
lemma expectedPayoff_def [Fintype ι] [∀ i, Fintype (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (π : ∀ i, A i → ℝ) :
    expectedPayoff R π = fun i a ↦ ∑ j : ι, ∑ b : A j, R ⟨i, a⟩ ⟨j, b⟩ * π j b := by rfl

/-- Pointwise evaluation of `expectedPayoff`. -/
@[simp, grind =] lemma expectedPayoff_apply [Fintype ι] [∀ i, Fintype (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (π : ∀ i, A i → ℝ) (i : ι) (a : A i) :
    expectedPayoff R π i a = ∑ j : ι, ∑ b : A j, R ⟨i, a⟩ ⟨j, b⟩ * π j b := by rfl

/-- Joint concatenation of expected payoffs matches matrix-vector multiplication
`R *ᵥ jointVec π`. -/
theorem jointVec_expectedPayoff [Fintype ι] [∀ i, Fintype (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (π : ∀ i, A i → ℝ) :
    jointVec (expectedPayoff R π) = R *ᵥ jointVec π := by
  ext ⟨i, a⟩
  rw [jointVec_apply, expectedPayoff_apply, Matrix.mulVec_apply, dotProduct, Fintype.sum_sigma]
  simp [Matrix.row_apply]

/-- Standing normalization on a polymatrix payoff matrix `R`: zero self-interaction diagonal
blocks ($R^{(i,i)} = 0$) and entrywise normalization $|R^{(i,j)}(a, b)| \le 1$. -/
def IsPolymatrixPayoff (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) : Prop :=
  (∀ i (a b : A i), R ⟨i, a⟩ ⟨i, b⟩ = 0) ∧ ∀ i a j b, |R ⟨i, a⟩ ⟨j, b⟩| ≤ 1

/-- Unfolding formula for `IsPolymatrixPayoff`. -/
lemma isPolymatrixPayoff_def (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) :
    IsPolymatrixPayoff R =
      ((∀ i (a b : A i), R ⟨i, a⟩ ⟨i, b⟩ = 0) ∧ ∀ i a j b, |R ⟨i, a⟩ ⟨j, b⟩| ≤ 1) := by rfl

/-- Logical characterization of `IsPolymatrixPayoff`. -/
@[simp, grind =] lemma isPolymatrixPayoff_iff (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) :
    IsPolymatrixPayoff R ↔
      (∀ i (a b : A i), R ⟨i, a⟩ ⟨i, b⟩ = 0) ∧ ∀ i a j b, |R ⟨i, a⟩ ⟨j, b⟩| ≤ 1 := by rfl

/-- Diagonal self-payoff blocks vanish for a polymatrix payoff matrix. -/
lemma IsPolymatrixPayoff.diag_zero {R : Matrix (Σ i, A i) (Σ i, A i) ℝ}
    (hR : IsPolymatrixPayoff R) (i : ι) (a b : A i) : R ⟨i, a⟩ ⟨i, b⟩ = 0 :=
  (isPolymatrixPayoff_iff R).mp hR |>.1 i a b

/-- Every entry of a normalized polymatrix payoff matrix has absolute value at most `1`. -/
lemma IsPolymatrixPayoff.abs_le_one {R : Matrix (Σ i, A i) (Σ i, A i) ℝ}
    (hR : IsPolymatrixPayoff R) (i : ι) (a : A i) (j : ι) (b : A j) :
    |R ⟨i, a⟩ ⟨j, b⟩| ≤ 1 :=
  (isPolymatrixPayoff_iff R).mp hR |>.2 i a j b

/-- Updating player `i`'s own strategy does not alter `expectedPayoff R π i` when diagonal
blocks vanish. -/
theorem expectedPayoff_update_self [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
    {R : Matrix (Σ i, A i) (Σ i, A i) ℝ} (hR : IsPolymatrixPayoff R)
    (π : ∀ j, A j → ℝ) (i : ι) (p : A i → ℝ) :
    expectedPayoff R (Function.update π i p) i = expectedPayoff R π i := by
  ext a
  simp only [expectedPayoff_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j = i
  · subst hj; simp [hR.diag_zero]
  · simp [Function.update_of_ne hj]

/-- Zero-sum polymatrix game predicate: normalized polymatrix payoff
whose expected payoffs sum to `0` across all players for every joint mixed strategy profile. -/
def IsZeroSumPolymatrixGame [Fintype ι] [∀ i, Fintype (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) : Prop :=
  IsPolymatrixPayoff R ∧
    ∀ π : ∀ i, A i → ℝ, (∀ i, IsProbDist (π i)) →
      ∑ i : ι, ∑ a : A i, π i a * expectedPayoff R π i a = 0

/-- Unfolding formula for `IsZeroSumPolymatrixGame`. -/
lemma isZeroSumPolymatrixGame_def [Fintype ι] [∀ i, Fintype (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) :
    IsZeroSumPolymatrixGame R = (IsPolymatrixPayoff R ∧
      ∀ π : ∀ i, A i → ℝ, (∀ i, IsProbDist (π i)) →
        ∑ i : ι, ∑ a : A i, π i a * expectedPayoff R π i a = 0) := by rfl

/-- Logical characterization of `IsZeroSumPolymatrixGame`. -/
@[simp, grind =] lemma isZeroSumPolymatrixGame_iff [Fintype ι] [∀ i, Fintype (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) :
    IsZeroSumPolymatrixGame R ↔ IsPolymatrixPayoff R ∧
      ∀ π : ∀ i, A i → ℝ, (∀ i, IsProbDist (π i)) →
        ∑ i : ι, ∑ a : A i, π i a * expectedPayoff R π i a = 0 := by rfl

/-- Extract the underlying `IsPolymatrixPayoff` condition. -/
lemma IsZeroSumPolymatrixGame.isPolymatrixPayoff [Fintype ι] [∀ i, Fintype (A i)]
    {R : Matrix (Σ i, A i) (Σ i, A i) ℝ} (hR : IsZeroSumPolymatrixGame R) :
    IsPolymatrixPayoff R :=
  (isZeroSumPolymatrixGame_iff R).mp hR |>.1

/-- Total payoff across all players vanishes at every mixed strategy profile. -/
lemma IsZeroSumPolymatrixGame.sum_payoff_eq_zero [Fintype ι] [∀ i, Fintype (A i)]
    {R : Matrix (Σ i, A i) (Σ i, A i) ℝ} (hR : IsZeroSumPolymatrixGame R)
    {π : ∀ i, A i → ℝ} (hπ : ∀ i, IsProbDist (π i)) :
    ∑ i : ι, ∑ a : A i, π i a * expectedPayoff R π i a = 0 :=
  (isZeroSumPolymatrixGame_iff R).mp hR |>.2 π hπ

/-- Quadratic form `dotProduct (jointVec π) (R *ᵥ jointVec π) = 0` on the joint simplex. -/
theorem IsZeroSumPolymatrixGame.dotProduct_mulVec_eq_zero [Fintype ι] [∀ i, Fintype (A i)]
    {R : Matrix (Σ i, A i) (Σ i, A i) ℝ} (hR : IsZeroSumPolymatrixGame R)
    {π : ∀ i, A i → ℝ} (hπ : ∀ i, IsProbDist (π i)) :
    dotProduct (jointVec π) (R *ᵥ jointVec π) = 0 := by
  rw [← jointVec_expectedPayoff, dotProduct, Fintype.sum_sigma]
  exact hR.sum_payoff_eq_zero hπ

end PolymatrixGame

/-! ### 2. Nash Equilibrium, Nash Gap, Entropy, and Regularized Best Response -/

section EquilibriaAndLyapunov

variable {ι : Type*} {A : ι → Type*}

/-- Mixed Nash equilibrium of a polymatrix game. -/
def IsNashEquilibrium [Fintype ι] [∀ i, Fintype (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (π : ∀ i, A i → ℝ) : Prop :=
  (∀ i, IsProbDist (π i)) ∧
    ∀ i, ∀ p : A i → ℝ, IsProbDist p →
      ∑ a : A i, p a * expectedPayoff R π i a ≤ ∑ a : A i, π i a * expectedPayoff R π i a

/-- Unfolding formula for `IsNashEquilibrium`. -/
lemma isNashEquilibrium_def [Fintype ι] [∀ i, Fintype (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (π : ∀ i, A i → ℝ) :
    IsNashEquilibrium R π = ((∀ i, IsProbDist (π i)) ∧
      ∀ i, ∀ p : A i → ℝ, IsProbDist p →
        ∑ a : A i, p a * expectedPayoff R π i a ≤ ∑ a : A i, π i a * expectedPayoff R π i a) := by
  rfl

/-- Logical characterization of `IsNashEquilibrium`. -/
@[simp, grind =] lemma isNashEquilibrium_iff [Fintype ι] [∀ i, Fintype (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (π : ∀ i, A i → ℝ) :
    IsNashEquilibrium R π ↔ (∀ i, IsProbDist (π i)) ∧
      ∀ i, ∀ p : A i → ℝ, IsProbDist p →
        ∑ a : A i, p a * expectedPayoff R π i a ≤ ∑ a : A i, π i a * expectedPayoff R π i a := by
  rfl

/-- Approximate $\varepsilon$-Nash equilibrium (`\label{EqnNashPoly}` relaxation). -/
def IsEpsNashEquilibrium [Fintype ι] [∀ i, Fintype (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (ε : ℝ) (π : ∀ i, A i → ℝ) : Prop :=
  (∀ i, IsProbDist (π i)) ∧
    ∀ i, ∀ p : A i → ℝ, IsProbDist p →
      ∑ a : A i, p a * expectedPayoff R π i a ≤
        (∑ a : A i, π i a * expectedPayoff R π i a) + ε

/-- Unfolding formula for `IsEpsNashEquilibrium`. -/
lemma isEpsNashEquilibrium_def [Fintype ι] [∀ i, Fintype (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (ε : ℝ) (π : ∀ i, A i → ℝ) :
    IsEpsNashEquilibrium R ε π = ((∀ i, IsProbDist (π i)) ∧
      ∀ i, ∀ p : A i → ℝ, IsProbDist p →
        ∑ a : A i, p a * expectedPayoff R π i a ≤
          (∑ a : A i, π i a * expectedPayoff R π i a) + ε) := by rfl

/-- Logical characterization of `IsEpsNashEquilibrium`. -/
@[simp, grind =] lemma isEpsNashEquilibrium_iff [Fintype ι] [∀ i, Fintype (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (ε : ℝ) (π : ∀ i, A i → ℝ) :
    IsEpsNashEquilibrium R ε π ↔ (∀ i, IsProbDist (π i)) ∧
      ∀ i, ∀ p : A i → ℝ, IsProbDist p →
        ∑ a : A i, p a * expectedPayoff R π i a ≤
          (∑ a : A i, π i a * expectedPayoff R π i a) + ε := by rfl

/-- Nash gap $\mathrm{NG}(\boldsymbol{\pi})$. -/
def nashGap [Fintype ι] [∀ i, Fintype (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (π : ∀ i, A i → ℝ) : ℝ :=
  ∑ i : ι, sSup ((fun p : A i → ℝ ↦
    ∑ a : A i, (p a - π i a) * expectedPayoff R π i a) '' {p | IsProbDist p})

/-- Unfolding formula for `nashGap`. -/
lemma nashGap_def [Fintype ι] [∀ i, Fintype (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (π : ∀ i, A i → ℝ) :
    nashGap R π = ∑ i : ι, sSup ((fun p : A i → ℝ ↦
      ∑ a : A i, (p a - π i a) * expectedPayoff R π i a) '' {p | IsProbDist p}) := by rfl

/-- The $\tau$-regularized best response $\sigma_\tau(u)$,
expressed via `InformationTheory.temperedSoftmax` at inverse temperature $\tau^{-1}$. -/
def regBestResp {X : Type*} [Fintype X] (τ : ℝ) (u : X → ℝ) : X → ℝ :=
  InformationTheory.temperedSoftmax τ⁻¹ u

/-- Unfolding formula for `regBestResp`. -/
lemma regBestResp_def {X : Type*} [Fintype X] (τ : ℝ) (u : X → ℝ) :
    regBestResp τ u = InformationTheory.temperedSoftmax τ⁻¹ u := by rfl

/-- Coordinate evaluation formula for `regBestResp`. -/
@[simp, grind =] lemma regBestResp_apply {X : Type*} [Fintype X] (τ : ℝ) (u : X → ℝ) (x : X) :
    regBestResp τ u x = Real.exp (τ⁻¹ * u x) / ∑ x' : X, Real.exp (τ⁻¹ * u x') := by rfl

/-- `regBestResp τ u` is a probability distribution on any nonempty finite type. -/
theorem isProbDist_regBestResp {X : Type*} [Fintype X] [Nonempty X] (τ : ℝ) (u : X → ℝ) :
    IsProbDist (regBestResp τ u) := by
  rw [regBestResp_def]
  exact InformationTheory.isProbDist_temperedSoftmax τ⁻¹ u

/-- Every coordinate of `regBestResp τ u` is strictly positive on a nonempty finite type. -/
theorem regBestResp_pos {X : Type*} [Fintype X] [Nonempty X] (τ : ℝ) (u : X → ℝ) (x : X) :
    0 < regBestResp τ u x := by
  rw [regBestResp_def]
  exact InformationTheory.temperedSoftmax_pos τ⁻¹ u x

/-- A mixed strategy profile $\boldsymbol{\pi}$ is a $\tau$-regularized Nash equilibrium if
$\pi^i = \sigma_\tau(q^i(\pi^{-i}))$ for every player `i`. -/
def IsTauRegNashEquilibrium [Fintype ι] [∀ i, Fintype (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (τ : ℝ) (π : ∀ i, A i → ℝ) : Prop :=
  (∀ i, IsProbDist (π i)) ∧ ∀ i, π i = regBestResp τ (expectedPayoff R π i)

/-- Unfolding formula for `IsTauRegNashEquilibrium`. -/
lemma isTauRegNashEquilibrium_def [Fintype ι] [∀ i, Fintype (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (τ : ℝ) (π : ∀ i, A i → ℝ) :
    IsTauRegNashEquilibrium R τ π =
      ((∀ i, IsProbDist (π i)) ∧ ∀ i, π i = regBestResp τ (expectedPayoff R π i)) := by rfl

/-- Logical characterization of `IsTauRegNashEquilibrium`. -/
@[simp, grind =] lemma isTauRegNashEquilibrium_iff [Fintype ι] [∀ i, Fintype (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (τ : ℝ) (π : ∀ i, A i → ℝ) :
    IsTauRegNashEquilibrium R τ π ↔
      (∀ i, IsProbDist (π i)) ∧ ∀ i, π i = regBestResp τ (expectedPayoff R π i) := by rfl

/-- Strategy Lyapunov function $\mathcal{V}(\boldsymbol{\pi})$. -/
def stratLyap [Fintype ι] [∀ i, Fintype (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (τ : ℝ) (π : ∀ i, A i → ℝ) : ℝ :=
  ∑ i : ι, sSup ((fun p : A i → ℝ ↦
    (∑ a : A i, p a * expectedPayoff R π i a) +
      τ * InformationTheory.finiteShannonEntropy p) '' {p | IsProbDist p})

/-- Unfolding formula for `stratLyap`. -/
lemma stratLyap_def [Fintype ι] [∀ i, Fintype (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (τ : ℝ) (π : ∀ i, A i → ℝ) :
    stratLyap R τ π = ∑ i : ι, sSup ((fun p : A i → ℝ ↦
      (∑ a : A i, p a * expectedPayoff R π i a) +
        τ * InformationTheory.finiteShannonEntropy p) '' {p | IsProbDist p}) := by rfl

/-- Unregularized Harris Lyapunov function $\mathcal{V}_H(\boldsymbol{\pi})$. -/
def harrisLyap [Fintype ι] [∀ i, Fintype (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (π : ∀ i, A i → ℝ) : ℝ :=
  ∑ i : ι, sSup ((fun p : A i → ℝ ↦
    ∑ a : A i, p a * expectedPayoff R π i a) '' {p | IsProbDist p})

/-- Unfolding formula for `harrisLyap`. -/
lemma harrisLyap_def [Fintype ι] [∀ i, Fintype (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (π : ∀ i, A i → ℝ) :
    harrisLyap R π = ∑ i : ι, sSup ((fun p : A i → ℝ ↦
      ∑ a : A i, p a * expectedPayoff R π i a) '' {p | IsProbDist p}) := by rfl

/-- Alternative Lyapunov function $\mathcal{V}_{\mathrm{alt}}(\boldsymbol{\pi})$. -/
def altLyap [Fintype ι] [∀ i, Fintype (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (τ : ℝ) (π : ∀ i, A i → ℝ) : ℝ :=
  ∑ i : ι, (sSup ((fun p : A i → ℝ ↦
    (∑ a : A i, p a * expectedPayoff R π i a) +
      τ * InformationTheory.finiteShannonEntropy p) '' {p | IsProbDist p}) -
    τ * InformationTheory.finiteShannonEntropy (π i))

/-- Unfolding formula for `altLyap`. -/
lemma altLyap_def [Fintype ι] [∀ i, Fintype (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (τ : ℝ) (π : ∀ i, A i → ℝ) :
    altLyap R τ π = ∑ i : ι, (sSup ((fun p : A i → ℝ ↦
      (∑ a : A i, p a * expectedPayoff R π i a) +
        τ * InformationTheory.finiteShannonEntropy p) '' {p | IsProbDist p}) -
      τ * InformationTheory.finiteShannonEntropy (π i)) := by rfl

/-- Relationship `altLyap R τ π = stratLyap R τ π - τ * ∑ i, finiteShannonEntropy (π i)`. -/
theorem altLyap_eq_stratLyap_sub [Fintype ι] [∀ i, Fintype (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (τ : ℝ) (π : ∀ i, A i → ℝ) :
    altLyap R τ π = stratLyap R τ π -
      τ * ∑ i : ι, InformationTheory.finiteShannonEntropy (π i) := by
  rw [altLyap_def, stratLyap_def, Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- KL-divergence Lyapunov function $\mathcal{V}_{\mathrm{KL}}(\boldsymbol{\pi})$. -/
def klLyap [Fintype ι] [∀ i, Fintype (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (τ : ℝ) (π : ∀ i, A i → ℝ) : ℝ :=
  ∑ i : ι, InformationTheory.discreteKLDiv (π i) (regBestResp τ (expectedPayoff R π i))

/-- Unfolding formula for `klLyap`. -/
lemma klLyap_def [Fintype ι] [∀ i, Fintype (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (τ : ℝ) (π : ∀ i, A i → ℝ) :
    klLyap R τ π = ∑ i : ι,
      InformationTheory.discreteKLDiv (π i) (regBestResp τ (expectedPayoff R π i)) := by rfl

/-- $q$-value tracking Lyapunov function $\mathcal{W}(\boldsymbol{\pi}, \boldsymbol{q})$. -/
def qLyap [Fintype ι] [∀ i, Fintype (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (π q : ∀ i, A i → ℝ) : ℝ :=
  ∑ i : ι, ∑ a : A i, (q i a - expectedPayoff R π i a) ^ 2

/-- Unfolding formula for `qLyap`. -/
lemma qLyap_def [Fintype ι] [∀ i, Fintype (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (π q : ∀ i, A i → ℝ) :
    qLyap R π q = ∑ i : ι, ∑ a : A i, (q i a - expectedPayoff R π i a) ^ 2 := by rfl

/-- Nonnegativity of `qLyap`. -/
theorem qLyap_nonneg [Fintype ι] [∀ i, Fintype (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (π q : ∀ i, A i → ℝ) : 0 ≤ qLyap R π q := by
  rw [qLyap_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Total Lyapunov function $\mathcal{T}(\boldsymbol{\pi}, \boldsymbol{q}) =
\mathcal{V}(\boldsymbol{\pi}) + \mathcal{W}(\boldsymbol{\pi}, \boldsymbol{q})$. -/
def totLyap [Fintype ι] [∀ i, Fintype (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (τ : ℝ) (π q : ∀ i, A i → ℝ) : ℝ :=
  stratLyap R τ π + qLyap R π q

/-- Unfolding formula for `totLyap`. -/
lemma totLyap_def [Fintype ι] [∀ i, Fintype (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (τ : ℝ) (π q : ∀ i, A i → ℝ) :
    totLyap R τ π q = stratLyap R τ π + qLyap R π q := by rfl

end EquilibriaAndLyapunov

/-! ### 3. Full-Information and Minimal-Information Learning Dynamics -/

section Dynamics

universe u
variable {ι : Type*} {A : ι → Type*}

/-- One step of the full-information $\tau$-smoothed best-response update. -/
def algFullStep [Fintype ι] [∀ i, Fintype (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (τ β : ℝ) (π : ∀ i, A i → ℝ) : ∀ i, A i → ℝ :=
  fun i a ↦ π i a + β * (regBestResp τ (expectedPayoff R π i) a - π i a)

/-- Unfolding formula for `algFullStep`. -/
lemma algFullStep_def [Fintype ι] [∀ i, Fintype (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (τ β : ℝ) (π : ∀ i, A i → ℝ) :
    algFullStep R τ β π =
      fun i a ↦ π i a + β * (regBestResp τ (expectedPayoff R π i) a - π i a) := by rfl

/-- Coordinate evaluation of `algFullStep`. -/
@[simp, grind =] lemma algFullStep_apply [Fintype ι] [∀ i, Fintype (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (τ β : ℝ) (π : ∀ i, A i → ℝ) (i : ι) (a : A i) :
    algFullStep R τ β π i a =
      π i a + β * (regBestResp τ (expectedPayoff R π i) a - π i a) := by rfl

/-- Full-information trajectory `algFullIter R τ β π₁ k` representing $\boldsymbol{\pi}_{k+1}$
(`algFullIter ... 0 = π₁`, and step `k + 1` applies `β (k + 1)`). -/
def algFullIter [Fintype ι] [∀ i, Fintype (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (τ : ℝ) (β : ℕ → ℝ) (π₁ : ∀ i, A i → ℝ) :
    ℕ → (∀ i, A i → ℝ)
  | 0 => π₁
  | k + 1 => algFullStep R τ (β (k + 1)) (algFullIter R τ β π₁ k)

/-- Evaluation of `algFullIter` at `0` ($\boldsymbol{\pi}_1$). -/
@[simp] lemma algFullIter_zero [Fintype ι] [∀ i, Fintype (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (τ : ℝ) (β : ℕ → ℝ) (π₁ : ∀ i, A i → ℝ) :
    algFullIter R τ β π₁ 0 = π₁ := by rfl

/-- Recursive step of `algFullIter` at `k + 1`. -/
@[simp] lemma algFullIter_succ [Fintype ι] [∀ i, Fintype (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (τ : ℝ) (β : ℕ → ℝ) (π₁ : ∀ i, A i → ℝ) (k : ℕ) :
    algFullIter R τ β π₁ (k + 1) =
      algFullStep R τ (β (k + 1)) (algFullIter R τ β π₁ k) := by rfl

/-- `algFullStep` preserves `IsProbDist` whenever `β ∈ [0, 1]`. -/
theorem isProbDist_algFullStep [Fintype ι] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) {τ β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    {π : ∀ i, A i → ℝ} (hπ : ∀ i, IsProbDist (π i)) (i : ι) :
    IsProbDist (algFullStep R τ β π i) := by
  refine isProbDist_iff.mpr ⟨fun a ↦ ?_, ?_⟩
  · have hbr := isProbDist_regBestResp τ (expectedPayoff R π i)
    rw [algFullStep_apply]
    nlinarith [(hπ i).nonneg a, hbr.nonneg a]
  · have hbr := isProbDist_regBestResp τ (expectedPayoff R π i)
    simp only [algFullStep_apply, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_sub_distrib, (hπ i).sum_eq_one, hbr.sum_eq_one, sub_self, mul_zero, add_zero]

/-- `algFullIter` remains in the joint probability simplex whenever `β (k + 1) ∈ [0, 1]` for all
steps `k`. -/
theorem isProbDist_algFullIter [Fintype ι] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (τ : ℝ) {β : ℕ → ℝ}
    (hβ : ∀ k : ℕ, β (k + 1) ∈ Set.Icc 0 1) {π₁ : ∀ i, A i → ℝ} (hπ₁ : ∀ i, IsProbDist (π₁ i))
    (k : ℕ) (i : ι) :
    IsProbDist (algFullIter R τ β π₁ k i) := by
  induction k generalizing i with
  | zero => exact hπ₁ i
  | succ k ih => exact isProbDist_algFullStep R (hβ k).1 (hβ k).2 ih i

/-- Strategy update step in the minimal-information dynamics:
$\pi_{k+1}^i = \pi_k^i + \beta_k (\sigma_\tau(q_k^i) - \pi_k^i)$. -/
def algPartialStrategyStep [∀ i, Fintype (A i)] (τ β : ℝ) (π q : ∀ i, A i → ℝ) :
    ∀ i, A i → ℝ :=
  fun i a ↦ π i a + β * (regBestResp τ (q i) a - π i a)

/-- Unfolding formula for `algPartialStrategyStep`. -/
lemma algPartialStrategyStep_def [∀ i, Fintype (A i)] (τ β : ℝ) (π q : ∀ i, A i → ℝ) :
    algPartialStrategyStep τ β π q =
      fun i a ↦ π i a + β * (regBestResp τ (q i) a - π i a) := by rfl

/-- Coordinate evaluation of `algPartialStrategyStep`. -/
@[simp, grind =] lemma algPartialStrategyStep_apply [∀ i, Fintype (A i)]
    (τ β : ℝ) (π q : ∀ i, A i → ℝ) (i : ι) (a : A i) :
    algPartialStrategyStep τ β π q i a = π i a + β * (regBestResp τ (q i) a - π i a) := by rfl

/-- `algPartialStrategyStep` preserves `IsProbDist` whenever `β ∈ [0, 1]`. -/
theorem isProbDist_algPartialStrategyStep [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {τ β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) {π : ∀ i, A i → ℝ} (hπ : ∀ i, IsProbDist (π i))
    (q : ∀ i, A i → ℝ) (i : ι) :
    IsProbDist (algPartialStrategyStep τ β π q i) := by
  refine isProbDist_iff.mpr ⟨fun a ↦ ?_, ?_⟩
  · have hbr := isProbDist_regBestResp τ (q i)
    rw [algPartialStrategyStep_apply]
    nlinarith [(hπ i).nonneg a, hbr.nonneg a]
  · have hbr := isProbDist_regBestResp τ (q i)
    simp only [algPartialStrategyStep_apply, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_sub_distrib, (hπ i).sum_eq_one, hbr.sum_eq_one, sub_self, mul_zero, add_zero]

/-- Repaired TD $q$-value update with plus sign (`\label{SecLemCoupledDrift}`, line 2532):
updates component `act i` using importance weight `(π i (act i))⁻¹`. -/
def tdStep [Fintype ι] [∀ i, DecidableEq (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (α : ℝ) (π q : ∀ i, A i → ℝ) (act : ∀ i, A i) :
    ∀ i, A i → ℝ :=
  fun i a ↦ if a = act i then
    q i a + α * (π i a)⁻¹ * ((∑ j : ι, R ⟨i, a⟩ ⟨j, act j⟩) - q i a)
  else q i a

/-- Unfolding formula for `tdStep`. -/
lemma tdStep_def [Fintype ι] [∀ i, DecidableEq (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (α : ℝ) (π q : ∀ i, A i → ℝ) (act : ∀ i, A i) :
    tdStep R α π q act = fun i a ↦ if a = act i then
      q i a + α * (π i a)⁻¹ * ((∑ j : ι, R ⟨i, a⟩ ⟨j, act j⟩) - q i a)
    else q i a := by rfl

/-- Coordinate evaluation of `tdStep`. -/
@[simp, grind =] lemma tdStep_apply [Fintype ι] [∀ i, DecidableEq (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (α : ℝ) (π q : ∀ i, A i → ℝ) (act : ∀ i, A i)
    (i : ι) (a : A i) :
    tdStep R α π q act i a = if a = act i then
      q i a + α * (π i a)⁻¹ * ((∑ j : ι, R ⟨i, a⟩ ⟨j, act j⟩) - q i a)
    else q i a := by rfl

/-- Literal minus-sign TD update printed in `\label{AlgPartial}` (lines 821, 843, 856, 900),
retained strictly for documenting and refuting the sign discrepancy in `Errata.lean`. -/
def tdStepNeg [Fintype ι] [∀ i, DecidableEq (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (α : ℝ) (π q : ∀ i, A i → ℝ) (act : ∀ i, A i) :
    ∀ i, A i → ℝ :=
  fun i a ↦ if a = act i then
    q i a - α * (π i a)⁻¹ * ((∑ j : ι, R ⟨i, a⟩ ⟨j, act j⟩) - q i a)
  else q i a

/-- Unfolding formula for `tdStepNeg`. -/
lemma tdStepNeg_def [Fintype ι] [∀ i, DecidableEq (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (α : ℝ) (π q : ∀ i, A i → ℝ) (act : ∀ i, A i) :
    tdStepNeg R α π q act = fun i a ↦ if a = act i then
      q i a - α * (π i a)⁻¹ * ((∑ j : ι, R ⟨i, a⟩ ⟨j, act j⟩) - q i a)
    else q i a := by rfl

/-- Coordinate evaluation of `tdStepNeg`. -/
@[simp, grind =] lemma tdStepNeg_apply [Fintype ι] [∀ i, DecidableEq (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (α : ℝ) (π q : ∀ i, A i → ℝ) (act : ∀ i, A i)
    (i : ι) (a : A i) :
    tdStepNeg R α π q act i a = if a = act i then
      q i a - α * (π i a)⁻¹ * ((∑ j : ι, R ⟨i, a⟩ ⟨j, act j⟩) - q i a)
    else q i a := by rfl

/-- Stochastic process realizing the two-timescale minimal-information dynamics: at step index `k`
(representing iteration `k + 1`), `π k` and `q k` are
`ℱ k`-measurable, action profile events `{ω | act k ω = x}` are `ℱ (k + 1)`-measurable, players
sample `act k` independently from `π k` conditionally on `ℱ k`, and update `(π (k + 1), q (k + 1))`
using stepsizes `β (k + 1)` and `α (k + 1)`. -/
def IsAlgPartialProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype ι] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (μ : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (τ : ℝ) (α β : ℕ → ℝ)
    (π q : ℕ → Ω → (∀ i, A i → ℝ)) (act : ℕ → Ω → (∀ i, A i)) : Prop :=
  (∀ k, StronglyMeasurable[ℱ k] (π k)) ∧
  (∀ k, StronglyMeasurable[ℱ k] (q k)) ∧
  (∀ k (x : ∀ i, A i), MeasurableSet[ℱ (k + 1)] {ω | act k ω = x}) ∧
  (∀ k ω i, IsProbDist (π k ω i)) ∧
  (∀ k ω, π (k + 1) ω = algPartialStrategyStep τ (β (k + 1)) (π k ω) (q k ω)) ∧
  (∀ k ω, q (k + 1) ω = tdStep R (α (k + 1)) (π k ω) (q k ω) (act k ω)) ∧
  (∀ k (x : ∀ i, A i),
    μ[Set.indicator {ω | act k ω = x} (fun _ ↦ (1 : ℝ)) | ℱ k] =ᵐ[μ]
      fun ω ↦ ∏ i : ι, π k ω i (x i))

/-- Logical characterization of `IsAlgPartialProcess`. -/
@[simp] lemma isAlgPartialProcess_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype ι] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (μ : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (τ : ℝ) (α β : ℕ → ℝ)
    (π q : ℕ → Ω → (∀ i, A i → ℝ)) (act : ℕ → Ω → (∀ i, A i)) :
    IsAlgPartialProcess μ ℱ R τ α β π q act ↔
      (∀ k, StronglyMeasurable[ℱ k] (π k)) ∧
      (∀ k, StronglyMeasurable[ℱ k] (q k)) ∧
      (∀ k (x : ∀ i, A i), MeasurableSet[ℱ (k + 1)] {ω | act k ω = x}) ∧
      (∀ k ω i, IsProbDist (π k ω i)) ∧
      (∀ k ω, π (k + 1) ω = algPartialStrategyStep τ (β (k + 1)) (π k ω) (q k ω)) ∧
      (∀ k ω, q (k + 1) ω = tdStep R (α (k + 1)) (π k ω) (q k ω) (act k ω)) ∧
      (∀ k (x : ∀ i, A i),
        μ[Set.indicator {ω | act k ω = x} (fun _ ↦ (1 : ℝ)) | ℱ k] =ᵐ[μ]
          fun ω ↦ ∏ i : ι, π k ω i (x i)) := by rfl

/-- Iterates are $\delta$-good up to time `K` when every action probability
is at least $\delta$ for all `k < K` (corresponding to iterations `1, ..., K`). -/
def IsDeltaGood {Ω : Type*} (δ : ℝ) (K : ℕ) (π : ℕ → Ω → (∀ i, A i → ℝ)) : Prop :=
  ∀ k < K, ∀ ω i (a : A i), δ ≤ π k ω i a

/-- Logical characterization of `IsDeltaGood`. -/
@[simp, grind =] lemma isDeltaGood_iff {Ω : Type*} (δ : ℝ) (K : ℕ)
    (π : ℕ → Ω → (∀ i, A i → ℝ)) :
    IsDeltaGood δ K π ↔ ∀ k < K, ∀ ω i (a : A i), δ ≤ π k ω i a := by rfl

/-- Temperature parameter $\tau(r) = \frac{(1 - 2r)\varepsilon}{6 N \log A_{\max}}$. -/
def tauChoice (N Amax : ℕ) (r ε : ℝ) : ℝ :=
  (1 - 2 * r) * ε / (6 * (N : ℝ) * Real.log (Amax : ℝ))

/-- Unfolding formula for `tauChoice`. -/
lemma tauChoice_def (N Amax : ℕ) (r ε : ℝ) :
    tauChoice N Amax r ε = (1 - 2 * r) * ε / (6 * (N : ℝ) * Real.log (Amax : ℝ)) := by rfl

/-- Timescale separation constant $c_{\alpha,\beta}(r, \tau) =
\frac{r(1-r)\tau^3}{4 \Vert\boldsymbol{R}\Vert_2^2}$. -/
def timescaleSep [Fintype ι] [∀ i, Fintype (A i)] [DecidableEq ι] [∀ i, DecidableEq (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (r τ : ℝ) : ℝ :=
  r * (1 - r) * τ ^ 3 / (4 * ‖R‖ ^ 2)

/-- Unfolding formula for `timescaleSep`. -/
lemma timescaleSep_def [Fintype ι] [∀ i, Fintype (A i)] [DecidableEq ι] [∀ i, DecidableEq (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (r τ : ℝ) :
    timescaleSep R r τ = r * (1 - r) * τ ^ 3 / (4 * ‖R‖ ^ 2) := by rfl

/-- Stepsize parameter
$\beta(\varepsilon, r, \delta) = \frac{(1 - 2r) c_{\alpha,\beta}^2 \delta \varepsilon}
{15 A_{\max}^2 N^2 \Vert\boldsymbol{R}\Vert_2^2}$. -/
def betaChoice [Fintype ι] [∀ i, Fintype (A i)] [DecidableEq ι] [∀ i, DecidableEq (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (N Amax : ℕ) (ε r δ : ℝ) : ℝ :=
  (1 - 2 * r) * (timescaleSep R r (tauChoice N Amax r ε)) ^ 2 * δ * ε /
    (15 * (Amax : ℝ) ^ 2 * (N : ℝ) ^ 2 * ‖R‖ ^ 2)

/-- Unfolding formula for `betaChoice`. -/
lemma betaChoice_def [Fintype ι] [∀ i, Fintype (A i)] [DecidableEq ι] [∀ i, DecidableEq (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (N Amax : ℕ) (ε r δ : ℝ) :
    betaChoice R N Amax ε r δ =
      (1 - 2 * r) * (timescaleSep R r (tauChoice N Amax r ε)) ^ 2 * δ * ε /
        (15 * (Amax : ℝ) ^ 2 * (N : ℝ) ^ 2 * ‖R‖ ^ 2) := by rfl

/-- Two-player action-type family indexed by `Fin 2`. -/
@[expose] def TwoPlayerAction (B₁ B₂ : Type u) : Fin 2 → Type u
  | ⟨0, _⟩ => B₁
  | ⟨1, _⟩ => B₂

/-- `Fintype` instance for `TwoPlayerAction`. -/
instance instFintypeTwoPlayerAction {B₁ B₂ : Type u} [Fintype B₁] [Fintype B₂] :
    ∀ i : Fin 2, Fintype (TwoPlayerAction B₁ B₂ i)
  | ⟨0, _⟩ => inferInstanceAs (Fintype B₁)
  | ⟨1, _⟩ => inferInstanceAs (Fintype B₂)

/-- `Nonempty` instance for `TwoPlayerAction`. -/
instance instNonemptyTwoPlayerAction {B₁ B₂ : Type u} [Nonempty B₁] [Nonempty B₂] :
    ∀ i : Fin 2, Nonempty (TwoPlayerAction B₁ B₂ i)
  | ⟨0, _⟩ => inferInstanceAs (Nonempty B₁)
  | ⟨1, _⟩ => inferInstanceAs (Nonempty B₂)

/-- `DecidableEq` instance for `TwoPlayerAction`. -/
instance instDecidableEqTwoPlayerAction {B₁ B₂ : Type u} [DecidableEq B₁] [DecidableEq B₂] :
    ∀ i : Fin 2, DecidableEq (TwoPlayerAction B₁ B₂ i)
  | ⟨0, _⟩ => inferInstanceAs (DecidableEq B₁)
  | ⟨1, _⟩ => inferInstanceAs (DecidableEq B₂)

/-- Pair two single-player vectors `(p, q)` into a `Fin 2`-indexed profile on
`TwoPlayerAction B₁ B₂`. -/
def twoPlayerProfile {B₁ B₂ : Type u} (p : B₁ → ℝ) (q : B₂ → ℝ) :
    ∀ i : Fin 2, TwoPlayerAction B₁ B₂ i → ℝ
  | ⟨0, _⟩ => p
  | ⟨1, _⟩ => q

/-- Coordinate evaluation of `twoPlayerProfile` at player `0`. -/
@[simp] lemma twoPlayerProfile_zero {B₁ B₂ : Type u} (p : B₁ → ℝ) (q : B₂ → ℝ) :
    twoPlayerProfile p q 0 = p := by rfl

/-- Coordinate evaluation of `twoPlayerProfile` at player `1`. -/
@[simp] lemma twoPlayerProfile_one {B₁ B₂ : Type u} (p : B₁ → ℝ) (q : B₂ → ℝ) :
    twoPlayerProfile p q 1 = q := by rfl

/-- Two-player zero-sum block matrix
$\begin{bmatrix} 0 & \bar{R} \\ -\bar{R}^\top & 0 \end{bmatrix}$
from `\label{sec:results_zs_matrix}`. -/
def twoPlayerBlockMatrix {B₁ B₂ : Type u} (Rbar : Matrix B₁ B₂ ℝ) :
    Matrix (Σ i : Fin 2, TwoPlayerAction B₁ B₂ i)
      (Σ i : Fin 2, TwoPlayerAction B₁ B₂ i) ℝ :=
  Matrix.of fun
    | ⟨0, a⟩, ⟨1, b⟩ => Rbar a b
    | ⟨1, b⟩, ⟨0, a⟩ => -Rbar a b
    | ⟨0, _⟩, ⟨0, _⟩ => 0
    | ⟨1, _⟩, ⟨1, _⟩ => 0

/-- Unfolding formula for `twoPlayerBlockMatrix`. -/
lemma twoPlayerBlockMatrix_def {B₁ B₂ : Type u} (Rbar : Matrix B₁ B₂ ℝ) :
    twoPlayerBlockMatrix Rbar = Matrix.of fun
      | ⟨0, a⟩, ⟨1, b⟩ => Rbar a b
      | ⟨1, b⟩, ⟨0, a⟩ => -Rbar a b
      | ⟨0, _⟩, ⟨0, _⟩ => 0
      | ⟨1, _⟩, ⟨1, _⟩ => 0 := by rfl

/-- Evaluation of `twoPlayerBlockMatrix` on off-diagonal block `(0, 1)`. -/
@[simp] lemma twoPlayerBlockMatrix_zero_one {B₁ B₂ : Type u} (Rbar : Matrix B₁ B₂ ℝ)
    (a : TwoPlayerAction B₁ B₂ 0) (b : TwoPlayerAction B₁ B₂ 1) :
    twoPlayerBlockMatrix Rbar ⟨0, a⟩ ⟨1, b⟩ = Rbar a b := by rfl

/-- Evaluation of `twoPlayerBlockMatrix` on off-diagonal block `(1, 0)`. -/
@[simp] lemma twoPlayerBlockMatrix_one_zero {B₁ B₂ : Type u} (Rbar : Matrix B₁ B₂ ℝ)
    (b : TwoPlayerAction B₁ B₂ 1) (a : TwoPlayerAction B₁ B₂ 0) :
    twoPlayerBlockMatrix Rbar ⟨1, b⟩ ⟨0, a⟩ = -Rbar a b := by rfl

/-- Evaluation of `twoPlayerBlockMatrix` on diagonal block `(0, 0)`. -/
@[simp] lemma twoPlayerBlockMatrix_zero_zero {B₁ B₂ : Type u} (Rbar : Matrix B₁ B₂ ℝ)
    (a₁ a₂ : TwoPlayerAction B₁ B₂ 0) :
    twoPlayerBlockMatrix Rbar ⟨0, a₁⟩ ⟨0, a₂⟩ = 0 := by rfl

/-- Evaluation of `twoPlayerBlockMatrix` on diagonal block `(1, 1)`. -/
@[simp] lemma twoPlayerBlockMatrix_one_one {B₁ B₂ : Type u} (Rbar : Matrix B₁ B₂ ℝ)
    (b₁ b₂ : TwoPlayerAction B₁ B₂ 1) :
    twoPlayerBlockMatrix Rbar ⟨1, b₁⟩ ⟨1, b₂⟩ = 0 := by rfl

/-- Every normalized payoff matrix $\bar{R}$ (`∀ a b, |Rbar a b| ≤ 1`) induces a valid zero-sum
two-player polymatrix game via `twoPlayerBlockMatrix Rbar`. -/
theorem isZeroSumPolymatrixGame_twoPlayerBlockMatrix {B₁ B₂ : Type u} [Fintype B₁] [Fintype B₂]
    (Rbar : Matrix B₁ B₂ ℝ) (hRbar : ∀ a b, |Rbar a b| ≤ 1) :
    IsZeroSumPolymatrixGame (twoPlayerBlockMatrix Rbar) := by
  refine (isZeroSumPolymatrixGame_iff _).mpr ⟨(isPolymatrixPayoff_iff _).mpr ⟨?_, ?_⟩, ?_⟩
  · rw [Fin.forall_fin_two]
    exact ⟨fun a b ↦ by simp, fun a b ↦ by simp⟩
  · rw [Fin.forall_fin_two]
    refine ⟨fun a ↦ ?_, fun a ↦ ?_⟩ <;> rw [Fin.forall_fin_two]
    · exact ⟨fun b ↦ by simp, fun b ↦ by simpa using hRbar a b⟩
    · exact ⟨fun b ↦ by simpa using hRbar b a, fun b ↦ by simp⟩
  · intro π _
    simp only [Fin.sum_univ_two, expectedPayoff_apply, twoPlayerBlockMatrix_zero_zero,
      twoPlayerBlockMatrix_zero_one, twoPlayerBlockMatrix_one_zero,
      twoPlayerBlockMatrix_one_one, zero_mul, Finset.sum_const_zero, zero_add, add_zero,
      Finset.mul_sum]
    calc
      (∑ x : TwoPlayerAction B₁ B₂ 0, ∑ y : TwoPlayerAction B₁ B₂ 1,
          π 0 x * (Rbar x y * π 1 y)) +
        ∑ x : TwoPlayerAction B₁ B₂ 1, ∑ y : TwoPlayerAction B₁ B₂ 0,
          π 1 x * (-Rbar y x * π 0 y)
        = (∑ y : TwoPlayerAction B₁ B₂ 1, ∑ x : TwoPlayerAction B₁ B₂ 0,
            π 0 x * (Rbar x y * π 1 y)) +
          ∑ y : TwoPlayerAction B₁ B₂ 1, ∑ x : TwoPlayerAction B₁ B₂ 0,
            π 1 y * (-Rbar x y * π 0 x) := by
          rw [Finset.sum_comm]
      _ = ∑ y : TwoPlayerAction B₁ B₂ 1, ∑ x : TwoPlayerAction B₁ B₂ 0,
            (π 0 x * (Rbar x y * π 1 y) + π 1 y * (-Rbar x y * π 0 x)) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_add_distrib).symm
      _ = 0 := Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by ring

end Dynamics

end

end Papers.arxiv_2407_20128

end
