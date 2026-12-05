module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Sridharan, Seung Won Wilson Yoo,
   "Online Learning with Unknown Constraints", arXiv:2403.04033 (v1),
   https://arxiv.org/abs/2403.04033. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.OnlineRegret.EluderDimension
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shared Definitions for Online Learning with Unknown Constraints

This module defines the shared mathematical objects, oracle predicates, optimistic and pessimistic
action sets, step-wise loss-width tradeoffs, and eluder complexity quantities for the formalization
of Karthik Sridharan and Seung Won Wilson Yoo, *"Online Learning with Unknown Constraints"*
(`arXiv:2403.04033v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2403_04033.IsSafeAction`, `Papers.arxiv_2403_04033.safeSet`,
  `Papers.arxiv_2403_04033.hindsightSafeSet`: pointwise and horizon-wide constraint satisfaction.
- `Papers.arxiv_2403_04033.cumLoss`, `Papers.arxiv_2403_04033.fixedActionLoss`,
  `Papers.arxiv_2403_04033.bestSafeLoss`, `Papers.arxiv_2403_04033.constrainedRegret`:
  cumulative loss and regret against the best safe fixed action in hindsight.
- `Papers.arxiv_2403_04033.matrixNorm`, `Papers.arxiv_2403_04033.IsBigOOn`,
  `Papers.arxiv_2403_04033.IsLittleOAtTop`: quadratic-form semi-norm and order predicates.
- `Papers.arxiv_2403_04033.initialSafeClass`, `Papers.arxiv_2403_04033.versionSpace`,
  `Papers.arxiv_2403_04033.pessimisticSet`, `Papers.arxiv_2403_04033.optimisticSet`:
  initial safe function class, squared-error version spaces, and pessimistic/optimistic action
  sets.
- `Papers.arxiv_2403_04033.IsSupportedProbMeasure`,
  `Papers.arxiv_2403_04033.SatisfiesOnlineRegressionOracle`,
  `Papers.arxiv_2403_04033.SatisfiesOnlineLearningOracle`: probability measures supported on
  action subsets and high-probability online regression and online learning oracle guarantees.
- `Papers.arxiv_2403_04033.stepTradeoff`, `Papers.arxiv_2403_04033.optimalKappaOn`,
  `Papers.arxiv_2403_04033.optimalKappa`,
  `Papers.arxiv_2403_04033.literalPessimisticKappa`: per-round loss-to-width tradeoff functional
  and supremum tradeoff ratios over optimistic and pessimistic domains.
- `Papers.arxiv_2403_04033.eluderComplexityTerm`,
  `Papers.arxiv_2403_04033.eluderComplexityBound`,
  `Papers.arxiv_2403_04033.eluderComplexityTermBounded`,
  `Papers.arxiv_2403_04033.eluderComplexityBoundBounded`: infimized eluder-dimension width
  bounds in the threshold and unconditional bounded regimes.

## Source correspondence

- `sec_setup.tex` (`\label{sec:setup}`, Section 3, Additional Notation, Assumptions 3.1
  `\label{as:su:oraclesq}` and 3.2 `\label{as:su:oracleol}`): `IsSafeAction`, `safeSet`,
  `hindsightSafeSet`, `cumLoss`, `fixedActionLoss`, `bestSafeLoss`, `constrainedRegret`,
  `matrixNorm`, `IsBigOOn`, `IsLittleOAtTop`, `IsSupportedProbMeasure`,
  `SatisfiesOnlineRegressionOracle`, `SatisfiesOnlineLearningOracle`.
- `sec_main_results.tex` (`\label{sec:main_results}`, Section 4, Algorithm 1 `\label{alg:su:gen}`,
  Propositions 4.1 `\label{prop:mr:optimism}` and 4.2 `\label{prop:mr:pessimism}`, Theorem 4.3
  `\label{thm:main:maintheorem}`, Lemma 4.4 `\label{lem:mr:longterm}`): `initialSafeClass`,
  `versionSpace`, `pessimisticSet`, `optimisticSet`, `stepTradeoff`, `optimalKappaOn`,
  `optimalKappa`, `literalPessimisticKappa`, `eluderComplexityTerm`, `eluderComplexityBound`,
  `eluderComplexityTermBounded`, `eluderComplexityBoundBounded`.
-/

public section

namespace Papers.arxiv_2403_04033

open scoped Matrix

/-! ### Safety, Cumulative Loss, and Hindsight Constrained Regret -/

/-- An action `a` is safe under context `x` with respect to constraint `fStar` when
`fStar (a, x) ≤ 0`. -/
def IsSafeAction {A X : Type*} (fStar : A × X → ℝ) (a : A) (x : X) : Prop :=
  fStar (a, x) ≤ 0

/-- Definitional expansion of `IsSafeAction`. -/
theorem isSafeAction_def {A X : Type*} (fStar : A × X → ℝ) (a : A) (x : X) :
    IsSafeAction fStar a x = (fStar (a, x) ≤ 0) := by rfl

/-- Characterization of `IsSafeAction`. -/
@[simp]
theorem isSafeAction_iff {A X : Type*} {fStar : A × X → ℝ} {a : A} {x : X} :
    IsSafeAction fStar a x ↔ fStar (a, x) ≤ 0 := by rfl

/-- The set of safe actions in `A_set` at context `x` with respect to `fStar`. -/
def safeSet {A X : Type*} (A_set : Set A) (fStar : A × X → ℝ) (x : X) : Set A :=
  {a ∈ A_set | fStar (a, x) ≤ 0}

/-- Definitional expansion of `safeSet`. -/
theorem safeSet_def {A X : Type*} (A_set : Set A) (fStar : A × X → ℝ) (x : X) :
    safeSet A_set fStar x = {a ∈ A_set | fStar (a, x) ≤ 0} := by rfl

/-- Membership characterization for `safeSet`. -/
@[simp]
theorem mem_safeSet_iff {A X : Type*} {A_set : Set A} {fStar : A × X → ℝ} {x : X} {a : A} :
    a ∈ safeSet A_set fStar x ↔ a ∈ A_set ∧ fStar (a, x) ≤ 0 := by rfl

/-- Every safe action set is a subset of `A_set`. -/
theorem safeSet_subset {A X : Type*} (A_set : Set A) (fStar : A × X → ℝ) (x : X) :
    safeSet A_set fStar x ⊆ A_set := by
  intro _ ha; exact (mem_safeSet_iff.mp ha).1

/-- The set of actions in `A_set` satisfying `fStar (a, x t) ≤ 0` on every round `t < T`. -/
def hindsightSafeSet {A X : Type*} (A_set : Set A) (fStar : A × X → ℝ) (T : ℕ) (x : ℕ → X) :
    Set A :=
  {a ∈ A_set | ∀ t < T, fStar (a, x t) ≤ 0}

/-- Definitional expansion of `hindsightSafeSet`. -/
theorem hindsightSafeSet_def {A X : Type*} (A_set : Set A) (fStar : A × X → ℝ) (T : ℕ)
    (x : ℕ → X) :
    hindsightSafeSet A_set fStar T x = {a ∈ A_set | ∀ t < T, fStar (a, x t) ≤ 0} := by rfl

/-- Membership characterization for `hindsightSafeSet`. -/
@[simp]
theorem mem_hindsightSafeSet_iff {A X : Type*} {A_set : Set A} {fStar : A × X → ℝ} {T : ℕ}
    {x : ℕ → X} {a : A} :
    a ∈ hindsightSafeSet A_set fStar T x ↔ a ∈ A_set ∧ ∀ t < T, fStar (a, x t) ≤ 0 := by rfl

/-- At horizon zero, `hindsightSafeSet` equals `A_set`. -/
@[simp]
theorem hindsightSafeSet_zero {A X : Type*} (A_set : Set A) (fStar : A × X → ℝ) (x : ℕ → X) :
    hindsightSafeSet A_set fStar 0 x = A_set := by
  ext a; simp

/-- `hindsightSafeSet` is always contained in `A_set`. -/
theorem hindsightSafeSet_subset {A X : Type*} (A_set : Set A) (fStar : A × X → ℝ) (T : ℕ)
    (x : ℕ → X) :
    hindsightSafeSet A_set fStar T x ⊆ A_set := by
  intro _ ha; exact (mem_hindsightSafeSet_iff.mp ha).1

/-- Any initial subset `A₀ ⊆ A_set` safe across all contexts lies in `hindsightSafeSet`. -/
theorem initialSafe_subset_hindsightSafeSet {A X : Type*} {A₀ A_set : Set A}
    {fStar : A × X → ℝ} (hsub : A₀ ⊆ A_set) (hsafe : ∀ a ∈ A₀, ∀ x' : X, fStar (a, x') ≤ 0)
    (T : ℕ) (x : ℕ → X) :
    A₀ ⊆ hindsightSafeSet A_set fStar T x := by
  intro a ha
  exact mem_hindsightSafeSet_iff.mpr ⟨hsub ha, fun t _ ↦ hsafe a ha (x t)⟩

/-- If `safeSet A_set fStar (x t) ⊆ A_seq t` for every `t < T`, then `hindsightSafeSet` lies in
`⋂ t ∈ Finset.range T, A_seq t`. -/
theorem hindsightSafeSet_subset_biInter {A X : Type*} {A_set : Set A} {fStar : A × X → ℝ}
    {T : ℕ} {x : ℕ → X} {A_seq : ℕ → Set A}
    (h : ∀ t < T, safeSet A_set fStar (x t) ⊆ A_seq t) :
    hindsightSafeSet A_set fStar T x ⊆ ⋂ t ∈ Finset.range T, A_seq t := by
  intro a ha
  rw [mem_hindsightSafeSet_iff] at ha
  simp only [Set.mem_iInter, Finset.mem_range]
  exact fun t ht ↦ h t ht (mem_safeSet_iff.mpr ⟨ha.1, ha.2 t ht⟩)

/-- Cumulative realized loss over `T` rounds along trajectories `(a, x, y)`. -/
def cumLoss {A X Y : Type*} (ℓ : A → X → Y → ℝ) (T : ℕ) (a : ℕ → A) (x : ℕ → X) (y : ℕ → Y) :
    ℝ :=
  ∑ t ∈ Finset.range T, ℓ (a t) (x t) (y t)

/-- Definitional expansion of `cumLoss`. -/
theorem cumLoss_def {A X Y : Type*} (ℓ : A → X → Y → ℝ) (T : ℕ) (a : ℕ → A) (x : ℕ → X)
    (y : ℕ → Y) :
    cumLoss ℓ T a x y = ∑ t ∈ Finset.range T, ℓ (a t) (x t) (y t) := by rfl

/-- Cumulative loss over zero rounds is `0`. -/
@[simp]
theorem cumLoss_zero {A X Y : Type*} (ℓ : A → X → Y → ℝ) (a : ℕ → A) (x : ℕ → X) (y : ℕ → Y) :
    cumLoss ℓ 0 a x y = 0 := by simp [cumLoss_def]

/-- One-step recursion for `cumLoss`. -/
theorem cumLoss_succ {A X Y : Type*} (ℓ : A → X → Y → ℝ) (T : ℕ) (a : ℕ → A) (x : ℕ → X)
    (y : ℕ → Y) :
    cumLoss ℓ (T + 1) a x y = cumLoss ℓ T a x y + ℓ (a T) (x T) (y T) := by
  rw [cumLoss_def, cumLoss_def, Finset.sum_range_succ]

/-- Cumulative loss of a fixed comparator action `a` over `T` rounds. -/
def fixedActionLoss {A X Y : Type*} (ℓ : A → X → Y → ℝ) (T : ℕ) (a : A) (x : ℕ → X)
    (y : ℕ → Y) : ℝ :=
  ∑ t ∈ Finset.range T, ℓ a (x t) (y t)

/-- Definitional expansion of `fixedActionLoss`. -/
theorem fixedActionLoss_def {A X Y : Type*} (ℓ : A → X → Y → ℝ) (T : ℕ) (a : A) (x : ℕ → X)
    (y : ℕ → Y) :
    fixedActionLoss ℓ T a x y = ∑ t ∈ Finset.range T, ℓ a (x t) (y t) := by rfl

/-- Fixed-action cumulative loss over zero rounds is `0`. -/
@[simp]
theorem fixedActionLoss_zero {A X Y : Type*} (ℓ : A → X → Y → ℝ) (a : A) (x : ℕ → X)
    (y : ℕ → Y) :
    fixedActionLoss ℓ 0 a x y = 0 := by simp [fixedActionLoss_def]

/-- One-step recursion for `fixedActionLoss`. -/
theorem fixedActionLoss_succ {A X Y : Type*} (ℓ : A → X → Y → ℝ) (T : ℕ) (a : A) (x : ℕ → X)
    (y : ℕ → Y) :
    fixedActionLoss ℓ (T + 1) a x y = fixedActionLoss ℓ T a x y + ℓ a (x T) (y T) := by
  rw [fixedActionLoss_def, fixedActionLoss_def, Finset.sum_range_succ]

/-- Infimum cumulative loss over all hindsight-safe actions in `A_set`. -/
noncomputable def bestSafeLoss {A X Y : Type*} (A_set : Set A) (ℓ : A → X → Y → ℝ)
    (fStar : A × X → ℝ) (T : ℕ) (x : ℕ → X) (y : ℕ → Y) : ℝ :=
  sInf ((fun a ↦ fixedActionLoss ℓ T a x y) '' hindsightSafeSet A_set fStar T x)

/-- Definitional expansion of `bestSafeLoss`. -/
theorem bestSafeLoss_def {A X Y : Type*} (A_set : Set A) (ℓ : A → X → Y → ℝ)
    (fStar : A × X → ℝ) (T : ℕ) (x : ℕ → X) (y : ℕ → Y) :
    bestSafeLoss A_set ℓ fStar T x y =
      sInf ((fun a ↦ fixedActionLoss ℓ T a x y) '' hindsightSafeSet A_set fStar T x) := by rfl

/-- When per-round losses on `A_set` are bounded below by `L`, `bestSafeLoss` is at most the
cumulative loss of any hindsight-safe action `a`. -/
theorem bestSafeLoss_le_of_mem {A X Y : Type*} {A_set : Set A} {ℓ : A → X → Y → ℝ}
    {fStar : A × X → ℝ} {T : ℕ} {x : ℕ → X} {y : ℕ → Y} {L : ℝ} {a : A}
    (hL : ∀ a' ∈ A_set, ∀ t < T, L ≤ ℓ a' (x t) (y t))
    (ha : a ∈ hindsightSafeSet A_set fStar T x) :
    bestSafeLoss A_set ℓ fStar T x y ≤ fixedActionLoss ℓ T a x y := by
  rw [bestSafeLoss_def]
  refine csInf_le ⟨(T : ℝ) * L, ?_⟩ ⟨a, ha, rfl⟩
  rintro _ ⟨a', ha', rfl⟩
  dsimp only
  rw [fixedActionLoss_def]
  calc
    (T : ℝ) * L = ∑ _ ∈ Finset.range T, L := by simp
    _ ≤ ∑ t ∈ Finset.range T, ℓ a' (x t) (y t) :=
      Finset.sum_le_sum fun t ht ↦
        hL a' (mem_hindsightSafeSet_iff.mp ha').1 t (Finset.mem_range.mp ht)

/-- Constrained regret over `T` rounds against the best hindsight-safe fixed action in `A_set`. -/
noncomputable def constrainedRegret {A X Y : Type*} (A_set : Set A) (ℓ : A → X → Y → ℝ)
    (fStar : A × X → ℝ) (T : ℕ) (a : ℕ → A) (x : ℕ → X) (y : ℕ → Y) : ℝ :=
  cumLoss ℓ T a x y - bestSafeLoss A_set ℓ fStar T x y

/-- Definitional expansion of `constrainedRegret`. -/
theorem constrainedRegret_def {A X Y : Type*} (A_set : Set A) (ℓ : A → X → Y → ℝ)
    (fStar : A × X → ℝ) (T : ℕ) (a : ℕ → A) (x : ℕ → X) (y : ℕ → Y) :
    constrainedRegret A_set ℓ fStar T a x y =
      cumLoss ℓ T a x y - bestSafeLoss A_set ℓ fStar T x y := by rfl

/-- Any hindsight-safe comparator `aStar` yields a lower bound on `constrainedRegret` when
per-round losses on `A_set` are bounded below. -/
theorem le_constrainedRegret_of_mem_hindsightSafeSet {A X Y : Type*} {A_set : Set A}
    {ℓ : A → X → Y → ℝ} {fStar : A × X → ℝ} {T : ℕ} {a : ℕ → A} {x : ℕ → X} {y : ℕ → Y}
    {L : ℝ} {aStar : A}
    (hL : ∀ a' ∈ A_set, ∀ t < T, L ≤ ℓ a' (x t) (y t))
    (ha : aStar ∈ hindsightSafeSet A_set fStar T x) :
    cumLoss ℓ T a x y - fixedActionLoss ℓ T aStar x y ≤
      constrainedRegret A_set ℓ fStar T a x y := by
  rw [constrainedRegret_def]; linarith [bestSafeLoss_le_of_mem hL ha]

/-- When a nonempty hindsight-safe set lies in `⋂ t ∈ Finset.range T, A_seq t` with
`A_seq t ⊆ A_set` and bounded-below losses, `constrainedRegret` is bounded above by the regret
against `⋂ t ∈ Finset.range T, A_seq t`. -/
theorem constrainedRegret_le_of_inter_subset {A X Y : Type*} {A_set : Set A}
    {ℓ : A → X → Y → ℝ} {fStar : A × X → ℝ} {T : ℕ} {a : ℕ → A} {x : ℕ → X} {y : ℕ → Y}
    {A_seq : ℕ → Set A} {L : ℝ}
    (hne : (hindsightSafeSet A_set fStar T x).Nonempty)
    (hsub : hindsightSafeSet A_set fStar T x ⊆ ⋂ t ∈ Finset.range T, A_seq t)
    (hA : ∀ t < T, A_seq t ⊆ A_set)
    (hL : ∀ a' ∈ A_set, ∀ t < T, L ≤ ℓ a' (x t) (y t)) :
    constrainedRegret A_set ℓ fStar T a x y ≤
      cumLoss ℓ T a x y -
        sInf ((fun a' ↦ ∑ t ∈ Finset.range T, ℓ a' (x t) (y t)) ''
          (⋂ t ∈ Finset.range T, A_seq t)) := by
  rw [constrainedRegret_def, bestSafeLoss_def]
  have hbdd : BddBelow ((fun a' ↦ ∑ t ∈ Finset.range T, ℓ a' (x t) (y t)) ''
      (⋂ t ∈ Finset.range T, A_seq t)) := by
    refine ⟨(T : ℝ) * L, ?_⟩
    rintro _ ⟨a', ha', rfl⟩
    dsimp only
    rcases Nat.eq_zero_or_pos T with rfl | hT
    · simp
    · have ha'A : a' ∈ A_set :=
        hA 0 hT (Set.mem_iInter₂.mp ha' 0 (Finset.mem_range.mpr hT))
      calc
        (T : ℝ) * L = ∑ _ ∈ Finset.range T, L := by simp
        _ ≤ ∑ t ∈ Finset.range T, ℓ a' (x t) (y t) :=
          Finset.sum_le_sum fun t ht ↦ hL a' ha'A t (Finset.mem_range.mp ht)
  have hle :
      sInf ((fun a' ↦ ∑ t ∈ Finset.range T, ℓ a' (x t) (y t)) ''
        (⋂ t ∈ Finset.range T, A_seq t)) ≤
      sInf ((fun a' ↦ fixedActionLoss ℓ T a' x y) '' hindsightSafeSet A_set fStar T x) :=
    csInf_le_csInf hbdd (hne.image _) (Set.image_mono hsub)
  linarith

/-! ### Quadratic-Form Matrix Norm and Order Predicates -/

/-- The quadratic-form semi-norm `√(v ⬝ᵥ (M *ᵥ v))` induced by a matrix `M`. -/
noncomputable def matrixNorm {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (v : ι → ℝ) : ℝ :=
  Real.sqrt (v ⬝ᵥ (M *ᵥ v))

/-- Definitional expansion of `matrixNorm`. -/
theorem matrixNorm_def {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (v : ι → ℝ) :
    matrixNorm M v = Real.sqrt (v ⬝ᵥ (M *ᵥ v)) := by rfl

/-- `matrixNorm M v` is always nonnegative. -/
theorem matrixNorm_nonneg {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (v : ι → ℝ) :
    0 ≤ matrixNorm M v := by
  rw [matrixNorm_def]; exact Real.sqrt_nonneg _

/-- Squaring `matrixNorm M v` recovers `v ⬝ᵥ (M *ᵥ v)` when the quadratic form is nonnegative. -/
theorem sq_matrixNorm {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} {v : ι → ℝ}
    (h : 0 ≤ v ⬝ᵥ (M *ᵥ v)) :
    matrixNorm M v ^ 2 = v ⬝ᵥ (M *ᵥ v) := by
  rw [matrixNorm_def]; exact Real.sq_sqrt h

/-- Non-asymptotic big-O dominance `f ≤ C * g` uniformly on a domain `S` with `C > 0`. -/
def IsBigOOn {α : Type*} (f g : α → ℝ) (S : Set α) : Prop :=
  ∃ C > 0, ∀ z ∈ S, f z ≤ C * g z

/-- Definitional expansion of `IsBigOOn`. -/
theorem isBigOOn_def {α : Type*} (f g : α → ℝ) (S : Set α) :
    IsBigOOn f g S = (∃ C > 0, ∀ z ∈ S, f z ≤ C * g z) := by rfl

/-- Characterization of `IsBigOOn`. -/
@[simp]
theorem isBigOOn_iff {α : Type*} {f g : α → ℝ} {S : Set α} :
    IsBigOOn f g S ↔ ∃ C > 0, ∀ z ∈ S, f z ≤ C * g z := by rfl

/-- One-sided asymptotic little-o dominance: for every `c > 0`, eventually `f n ≤ c * g n`. -/
def IsLittleOAtTop (f g : ℕ → ℝ) : Prop :=
  ∀ c > 0, ∃ N : ℕ, ∀ n ≥ N, f n ≤ c * g n

/-- Definitional expansion of `IsLittleOAtTop`. -/
theorem isLittleOAtTop_def (f g : ℕ → ℝ) :
    IsLittleOAtTop f g = (∀ c > 0, ∃ N : ℕ, ∀ n ≥ N, f n ≤ c * g n) := by rfl

/-- Characterization of `IsLittleOAtTop`. -/
@[simp]
theorem isLittleOAtTop_iff {f g : ℕ → ℝ} :
    IsLittleOAtTop f g ↔ ∀ c > 0, ∃ N : ℕ, ∀ n ≥ N, f n ≤ c * g n := by rfl

/-! ### Initial Safe Class, Version Spaces, and Optimistic/Pessimistic Action Sets -/

/-- The pruned initial function class of all `f ∈ F` under which every `a ∈ A₀` satisfies
`f (a, x) ≤ 0` across all contexts `x`. -/
def initialSafeClass {A X : Type*} (F : Set (A × X → ℝ)) (A₀ : Set A) : Set (A × X → ℝ) :=
  {f ∈ F | ∀ a ∈ A₀, ∀ x : X, f (a, x) ≤ 0}

/-- Definitional expansion of `initialSafeClass`. -/
theorem initialSafeClass_def {A X : Type*} (F : Set (A × X → ℝ)) (A₀ : Set A) :
    initialSafeClass F A₀ = {f ∈ F | ∀ a ∈ A₀, ∀ x : X, f (a, x) ≤ 0} := by rfl

/-- Membership characterization for `initialSafeClass`. -/
@[simp]
theorem mem_initialSafeClass_iff {A X : Type*} {F : Set (A × X → ℝ)} {A₀ : Set A}
    {f : A × X → ℝ} :
    f ∈ initialSafeClass F A₀ ↔ f ∈ F ∧ ∀ a ∈ A₀, ∀ x : X, f (a, x) ≤ 0 := by rfl

/-- `initialSafeClass F A₀` is contained in `F`. -/
theorem initialSafeClass_subset {A X : Type*} (F : Set (A × X → ℝ)) (A₀ : Set A) :
    initialSafeClass F A₀ ⊆ F := by
  intro _ hf; exact (mem_initialSafeClass_iff.mp hf).1

/-- The squared-error version space at round `t`, comprising all `f ∈ F₀` whose cumulative squared
error against `zHat` over rounds `s < t` is at most `β`. -/
def versionSpace {A X : Type*} (F₀ : Set (A × X → ℝ)) (a : ℕ → A) (x : ℕ → X) (zHat : ℕ → ℝ)
    (β : ℝ) (t : ℕ) : Set (A × X → ℝ) :=
  ProbabilityTheory.sqConfidenceSet F₀ (fun s ↦ (a s, x s)) zHat β t

/-- Definitional expansion of `versionSpace`. -/
theorem versionSpace_def {A X : Type*} (F₀ : Set (A × X → ℝ)) (a : ℕ → A) (x : ℕ → X)
    (zHat : ℕ → ℝ) (β : ℝ) (t : ℕ) :
    versionSpace F₀ a x zHat β t =
      ProbabilityTheory.sqConfidenceSet F₀ (fun s ↦ (a s, x s)) zHat β t := by rfl

/-- Membership characterization for `versionSpace`. -/
@[simp]
theorem mem_versionSpace_iff {A X : Type*} {F₀ : Set (A × X → ℝ)} {a : ℕ → A} {x : ℕ → X}
    {zHat : ℕ → ℝ} {β : ℝ} {t : ℕ} {f : A × X → ℝ} :
    f ∈ versionSpace F₀ a x zHat β t ↔
      f ∈ F₀ ∧ ∑ s ∈ Finset.range t, (f (a s, x s) - zHat s) ^ 2 ≤ β := by
  rw [versionSpace_def, ProbabilityTheory.mem_sqConfidenceSet_iff]

/-- At round `0` with `0 ≤ β`, `versionSpace` equals `F₀`. -/
@[simp]
theorem versionSpace_zero {A X : Type*} (F₀ : Set (A × X → ℝ)) (a : ℕ → A) (x : ℕ → X)
    (zHat : ℕ → ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    versionSpace F₀ a x zHat β 0 = F₀ := by
  ext f; simp [hβ]

/-- Every version space is contained in `F₀`. -/
theorem versionSpace_subset {A X : Type*} (F₀ : Set (A × X → ℝ)) (a : ℕ → A) (x : ℕ → X)
    (zHat : ℕ → ℝ) (β : ℝ) (t : ℕ) :
    versionSpace F₀ a x zHat β t ⊆ F₀ := by
  rw [versionSpace_def]; exact ProbabilityTheory.sqConfidenceSet_subset F₀ _ zHat β t

/-- Version spaces shrink monotonically with `t`. -/
theorem versionSpace_antitone {A X : Type*} (F₀ : Set (A × X → ℝ)) (a : ℕ → A) (x : ℕ → X)
    (zHat : ℕ → ℝ) (β : ℝ) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    versionSpace F₀ a x zHat β t₂ ⊆ versionSpace F₀ a x zHat β t₁ := by
  rw [versionSpace_def, versionSpace_def]
  exact ProbabilityTheory.sqConfidenceSet_antitone F₀ _ zHat β h

/-- The pessimistic action set in `A_set` at context `x` with respect to class `G`, comprising
actions satisfying `f (a, x) ≤ 0` for every `f ∈ G`. -/
def pessimisticSet {A X : Type*} (A_set : Set A) (G : Set (A × X → ℝ)) (x : X) : Set A :=
  {a ∈ A_set | ∀ f ∈ G, f (a, x) ≤ 0}

/-- Definitional expansion of `pessimisticSet`. -/
theorem pessimisticSet_def {A X : Type*} (A_set : Set A) (G : Set (A × X → ℝ)) (x : X) :
    pessimisticSet A_set G x = {a ∈ A_set | ∀ f ∈ G, f (a, x) ≤ 0} := by rfl

/-- Membership characterization for `pessimisticSet`. -/
@[simp]
theorem mem_pessimisticSet_iff {A X : Type*} {A_set : Set A} {G : Set (A × X → ℝ)} {x : X}
    {a : A} :
    a ∈ pessimisticSet A_set G x ↔ a ∈ A_set ∧ ∀ f ∈ G, f (a, x) ≤ 0 := by rfl

/-- Every pessimistic action set is contained in `A_set`. -/
theorem pessimisticSet_subset {A X : Type*} (A_set : Set A) (G : Set (A × X → ℝ)) (x : X) :
    pessimisticSet A_set G x ⊆ A_set := by
  intro _ ha; exact (mem_pessimisticSet_iff.mp ha).1

/-- Whenever `fStar ∈ G`, every action in `pessimisticSet A_set G x` lies in
`safeSet A_set fStar x`. -/
theorem pessimisticSet_subset_safeSet {A X : Type*} {A_set : Set A} {G : Set (A × X → ℝ)}
    {fStar : A × X → ℝ} (hfStar : fStar ∈ G) (x : X) :
    pessimisticSet A_set G x ⊆ safeSet A_set fStar x := by
  intro a ha
  rw [mem_pessimisticSet_iff] at ha
  exact mem_safeSet_iff.mpr ⟨ha.1, ha.2 fStar hfStar⟩

/-- Any initial safe subset `A₀ ⊆ A_set` lies in `pessimisticSet A_set G x` whenever
`G ⊆ initialSafeClass F A₀`. -/
theorem initialSafe_subset_pessimisticSet {A X : Type*} {A₀ A_set : Set A}
    {F G : Set (A × X → ℝ)} (hA : A₀ ⊆ A_set) (hG : G ⊆ initialSafeClass F A₀) (x : X) :
    A₀ ⊆ pessimisticSet A_set G x := by
  intro a ha
  exact mem_pessimisticSet_iff.mpr
    ⟨hA ha, fun f hf ↦ (mem_initialSafeClass_iff.mp (hG hf)).2 a ha x⟩

/-- Shrinking the candidate class `G` enlarges `pessimisticSet`. -/
theorem pessimisticSet_antitone_class {A X : Type*} (A_set : Set A)
    {G₁ G₂ : Set (A × X → ℝ)} (h : G₁ ⊆ G₂) (x : X) :
    pessimisticSet A_set G₂ x ⊆ pessimisticSet A_set G₁ x := by
  intro a ha
  rw [mem_pessimisticSet_iff] at ha ⊢
  exact ⟨ha.1, fun f hf₁ ↦ ha.2 f (h hf₁)⟩

/-- The optimistic action set in `A_set` at context `x` with respect to class `G`, defined via
`sInf ((fun f ↦ f (a, x)) '' G) ≤ 0` when `G` is nonempty. -/
noncomputable def optimisticSet {A X : Type*} (A_set : Set A) (G : Set (A × X → ℝ)) (x : X) :
    Set A :=
  {a ∈ A_set | G.Nonempty → sInf ((fun f : A × X → ℝ ↦ f (a, x)) '' G) ≤ 0}

/-- Definitional expansion of `optimisticSet`. -/
theorem optimisticSet_def {A X : Type*} (A_set : Set A) (G : Set (A × X → ℝ)) (x : X) :
    optimisticSet A_set G x =
      {a ∈ A_set | G.Nonempty → sInf ((fun f : A × X → ℝ ↦ f (a, x)) '' G) ≤ 0} := by rfl

/-- Membership characterization for `optimisticSet`. -/
@[simp]
theorem mem_optimisticSet_iff {A X : Type*} {A_set : Set A} {G : Set (A × X → ℝ)} {x : X}
    {a : A} :
    a ∈ optimisticSet A_set G x ↔
      a ∈ A_set ∧ (G.Nonempty → sInf ((fun f : A × X → ℝ ↦ f (a, x)) '' G) ≤ 0) := by rfl

/-- Every optimistic action set is contained in `A_set`. -/
theorem optimisticSet_subset {A X : Type*} (A_set : Set A) (G : Set (A × X → ℝ)) (x : X) :
    optimisticSet A_set G x ⊆ A_set := by
  intro _ ha; exact (mem_optimisticSet_iff.mp ha).1

/-- If `G` is bounded below at `(a, x)` and some `f ∈ G` satisfies `f (a, x) ≤ 0`, then `a` lies
in `optimisticSet A_set G x`. -/
theorem mem_optimisticSet_of_exists_le_zero {A X : Type*} {A_set : Set A}
    {G : Set (A × X → ℝ)} {x : X} {a : A} {L : ℝ}
    (ha : a ∈ A_set) (hL : ∀ g ∈ G, L ≤ g (a, x)) (hex : ∃ f ∈ G, f (a, x) ≤ 0) :
    a ∈ optimisticSet A_set G x := by
  obtain ⟨f, hf, hle⟩ := hex
  rw [mem_optimisticSet_iff]
  have hbdd : BddBelow ((fun g : A × X → ℝ ↦ g (a, x)) '' G) := by
    refine ⟨L, ?_⟩; rintro _ ⟨g, hg, rfl⟩; exact hL g hg
  exact ⟨ha, fun _ ↦ (csInf_le hbdd ⟨f, hf, rfl⟩).trans hle⟩

/-- Under a pointwise lower bound on `G`, `pessimisticSet` is contained in `optimisticSet`. -/
theorem pessimisticSet_subset_optimisticSet {A X : Type*} {A_set : Set A}
    {G : Set (A × X → ℝ)} {x : X} {L : ℝ}
    (hL : ∀ a ∈ A_set, ∀ g ∈ G, L ≤ g (a, x)) :
    pessimisticSet A_set G x ⊆ optimisticSet A_set G x := by
  intro a ha
  rw [mem_pessimisticSet_iff] at ha
  refine mem_optimisticSet_iff.mpr ⟨ha.1, fun hne ↦ ?_⟩
  obtain ⟨f, hf⟩ := hne
  exact (mem_optimisticSet_iff.mp
    (mem_optimisticSet_of_exists_le_zero ha.1 (hL a ha.1) ⟨f, hf, ha.2 f hf⟩)).2 ⟨f, hf⟩

/-- Whenever `fStar ∈ G` and `G` is bounded below on `A_set`, `safeSet A_set fStar x` is contained
in `optimisticSet A_set G x`. -/
theorem safeSet_subset_optimisticSet {A X : Type*} {A_set : Set A} {G : Set (A × X → ℝ)}
    {fStar : A × X → ℝ} {x : X} {L : ℝ}
    (hfStar : fStar ∈ G) (hL : ∀ a ∈ A_set, ∀ g ∈ G, L ≤ g (a, x)) :
    safeSet A_set fStar x ⊆ optimisticSet A_set G x := by
  intro a ha
  rw [mem_safeSet_iff] at ha
  exact mem_optimisticSet_of_exists_le_zero ha.1 (hL a ha.1) ⟨fStar, hfStar, ha.2⟩

/-- For finite nonempty `G`, membership in `optimisticSet` is equivalent to `∃ f ∈ G, f (a, x) ≤ 0`.
-/
theorem mem_optimisticSet_finite_iff {A X : Type*} {A_set : Set A} {G : Set (A × X → ℝ)}
    {x : X} {a : A} (hfin : G.Finite) (hne : G.Nonempty) :
    a ∈ optimisticSet A_set G x ↔ a ∈ A_set ∧ ∃ f ∈ G, f (a, x) ≤ 0 := by
  rw [mem_optimisticSet_iff]
  let eval : (A × X → ℝ) → ℝ := fun f ↦ f (a, x)
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun ⟨f, hf, hle⟩ _ ↦ ?_⟩
  · obtain ⟨f, hf, hfeq⟩ := Set.Nonempty.csInf_mem (hne.image eval) (hfin.image eval)
    exact ⟨f, hf, hfeq.trans_le (h hne)⟩
  · exact (csInf_le (hfin.image eval).bddBelow ⟨f, hf, rfl⟩).trans hle

/-- Key optimism-width inequality: if `a ∈ optimisticSet A_set G x`, `f ∈ G`, and `G` is uniformly
bounded by `B` at `(a, x)`, then `f (a, x) ≤ ProbabilityTheory.classWidth G (a, x)`. -/
theorem eval_le_classWidth_of_mem_optimisticSet {A X : Type*} {A_set : Set A}
    {G : Set (A × X → ℝ)} {x : X} {a : A} {f : A × X → ℝ} {B : ℝ}
    (ha : a ∈ optimisticSet A_set G x) (hf : f ∈ G) (hB : ∀ g ∈ G, |g (a, x)| ≤ B) :
    f (a, x) ≤ ProbabilityTheory.classWidth G (a, x) := by
  have hinf : sInf ((fun g : A × X → ℝ ↦ g (a, x)) '' G) ≤ 0 :=
    (mem_optimisticSet_iff.mp ha).2 ⟨f, hf⟩
  have hbdd := ProbabilityTheory.bddAbove_diff_of_abs_le hB
  have hlb : f (a, x) - ProbabilityTheory.classWidth G (a, x) ≤
      sInf ((fun g : A × X → ℝ ↦ g (a, x)) '' G) := by
    refine le_csInf ⟨f (a, x), f, hf, rfl⟩ ?_
    rintro _ ⟨g, hg, rfl⟩
    linarith [ProbabilityTheory.sub_le_classWidth hbdd hf hg]
  linarith

/-! ### Supported Probability Measures and Online Oracle Predicates -/

/-- A measure `μ` on `A` is a probability measure supported on `S ⊆ A` when `μ` is a probability
measure with `μ Sᶜ = 0`. -/
def IsSupportedProbMeasure {A : Type*} [MeasurableSpace A] (μ : MeasureTheory.Measure A)
    (S : Set A) : Prop :=
  MeasureTheory.IsProbabilityMeasure μ ∧ μ Sᶜ = 0

/-- Definitional expansion of `IsSupportedProbMeasure`. -/
theorem isSupportedProbMeasure_def {A : Type*} [MeasurableSpace A]
    (μ : MeasureTheory.Measure A) (S : Set A) :
    IsSupportedProbMeasure μ S = (MeasureTheory.IsProbabilityMeasure μ ∧ μ Sᶜ = 0) := by rfl

/-- Characterization of `IsSupportedProbMeasure`. -/
@[simp]
theorem isSupportedProbMeasure_iff {A : Type*} [MeasurableSpace A]
    {μ : MeasureTheory.Measure A} {S : Set A} :
    IsSupportedProbMeasure μ S ↔ MeasureTheory.IsProbabilityMeasure μ ∧ μ Sᶜ = 0 := by rfl

/-- Monotonicity of `IsSupportedProbMeasure` in the support set `S`. -/
theorem IsSupportedProbMeasure.mono {A : Type*} [MeasurableSpace A]
    {μ : MeasureTheory.Measure A} {S₁ S₂ : Set A}
    (h : IsSupportedProbMeasure μ S₁) (hsub : S₁ ⊆ S₂) :
    IsSupportedProbMeasure μ S₂ := by
  rw [isSupportedProbMeasure_def] at h ⊢
  exact ⟨h.1, MeasureTheory.measure_mono_null (Set.compl_subset_compl.mpr hsub) h.2⟩

/-- Under `IsSupportedProbMeasure μ S`, almost every point under `μ` lies in `S`. -/
theorem ae_mem_of_isSupportedProbMeasure {A : Type*} [MeasurableSpace A]
    {μ : MeasureTheory.Measure A} {S : Set A} (h : IsSupportedProbMeasure μ S) :
    ∀ᵐ a ∂μ, a ∈ S := by
  exact MeasureTheory.ae_iff.mpr (isSupportedProbMeasure_iff.mp h).2

/-- Any set carrying a supported probability measure is nonempty. -/
theorem nonempty_of_isSupportedProbMeasure {A : Type*} [MeasurableSpace A]
    {μ : MeasureTheory.Measure A} {S : Set A} (h : IsSupportedProbMeasure μ S) :
    S.Nonempty := by
  rw [isSupportedProbMeasure_def] at h
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hprob := h.1
  have h0 : μ Set.univ = 0 := by simpa [hemp] using h.2
  exact zero_ne_one (h0.symm.trans MeasureTheory.measure_univ)

/-- On a space with measurable singletons, `Measure.dirac a` for `a ∈ S` is supported on `S`. -/
theorem isSupportedProbMeasure_dirac {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    {a : A} {S : Set A} (ha : a ∈ S) :
    IsSupportedProbMeasure (MeasureTheory.Measure.dirac a) S := by
  rw [isSupportedProbMeasure_def]
  refine ⟨inferInstance, MeasureTheory.measure_mono_null (t := ({a} : Set A)ᶜ) ?_ ?_⟩
  · intro b hb hbsing
    exact hb (Set.mem_singleton_iff.mp hbsing ▸ ha)
  · rw [MeasureTheory.Measure.dirac_apply' a (measurableSet_singleton a).compl]
    simp

/-- For measurable `S`, `Measure.dirac a` for `a ∈ S` is supported on `S`. -/
theorem isSupportedProbMeasure_dirac_of_measurableSet {A : Type*} [MeasurableSpace A]
    {a : A} {S : Set A} (ha : a ∈ S) (hS : MeasurableSet S) :
    IsSupportedProbMeasure (MeasureTheory.Measure.dirac a) S := by
  rw [isSupportedProbMeasure_def]
  refine ⟨inferInstance, ?_⟩
  rw [MeasureTheory.Measure.dirac_apply' a hS.compl]
  simp [ha]

/-- Pushing forward a supported probability measure along a measurable map into measurable `T`
yields a probability measure supported on `T`. -/
theorem isSupportedProbMeasure_map {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : MeasureTheory.Measure A} {S : Set A} {T : Set B} {f : A → B}
    (hμ : IsSupportedProbMeasure μ S) (hf : Measurable f) (hT : MeasurableSet T)
    (hmaps : ∀ a ∈ S, f a ∈ T) :
    IsSupportedProbMeasure (μ.map f) T := by
  rw [isSupportedProbMeasure_def] at hμ ⊢
  refine ⟨(MeasureTheory.Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr hμ.1, ?_⟩
  rw [MeasureTheory.Measure.map_apply hf hT.compl]
  refine MeasureTheory.measure_mono_null ?_ hμ.2
  intro a ha haS
  exact ha (hmaps a haS)

/-- On a space with measurable singletons, `p.toMeasure` for `p : PMF A` is supported on `S`
whenever `p.support ⊆ S`. -/
theorem isSupportedProbMeasure_toMeasure {A : Type*} [MeasurableSpace A]
    [MeasurableSingletonClass A] (p : PMF A) {S : Set A} (hsupp : p.support ⊆ S) :
    IsSupportedProbMeasure p.toMeasure S := by
  rw [isSupportedProbMeasure_def]
  refine ⟨inferInstance, MeasureTheory.measure_mono_null (Set.compl_subset_compl.mpr hsupp) ?_⟩
  exact (p.toMeasure_apply_eq_zero_iff p.support_countable.measurableSet.compl).mpr
    disjoint_compl_right

/-- High-probability online squared-loss regression oracle guarantee. -/
def SatisfiesOnlineRegressionOracle {Ω A X : Type*} {mΩ : MeasurableSpace Ω}
    (P : MeasureTheory.Measure Ω) (fStar : A × X → ℝ) (T : ℕ) (δ : ℝ)
    (a : ℕ → Ω → A) (x : ℕ → Ω → X) (zHat : ℕ → Ω → ℝ) (regOR : ℝ) : Prop :=
  1 - δ ≤ P.real {ω | ∑ t ∈ Finset.range T, (zHat t ω - fStar (a t ω, x t ω)) ^ 2 ≤ regOR}

/-- Definitional expansion of `SatisfiesOnlineRegressionOracle`. -/
theorem satisfiesOnlineRegressionOracle_def {Ω A X : Type*} {mΩ : MeasurableSpace Ω}
    (P : MeasureTheory.Measure Ω) (fStar : A × X → ℝ) (T : ℕ) (δ : ℝ)
    (a : ℕ → Ω → A) (x : ℕ → Ω → X) (zHat : ℕ → Ω → ℝ) (regOR : ℝ) :
    SatisfiesOnlineRegressionOracle P fStar T δ a x zHat regOR =
      (1 - δ ≤ P.real
        {ω | ∑ t ∈ Finset.range T, (zHat t ω - fStar (a t ω, x t ω)) ^ 2 ≤ regOR}) := by rfl

/-- Characterization of `SatisfiesOnlineRegressionOracle`. -/
@[simp]
theorem satisfiesOnlineRegressionOracle_iff {Ω A X : Type*} {mΩ : MeasurableSpace Ω}
    {P : MeasureTheory.Measure Ω} {fStar : A × X → ℝ} {T : ℕ} {δ : ℝ}
    {a : ℕ → Ω → A} {x : ℕ → Ω → X} {zHat : ℕ → Ω → ℝ} {regOR : ℝ} :
    SatisfiesOnlineRegressionOracle P fStar T δ a x zHat regOR ↔
      1 - δ ≤ P.real
        {ω | ∑ t ∈ Finset.range T, (zHat t ω - fStar (a t ω, x t ω)) ^ 2 ≤ regOR} := by rfl

/-- High-probability constrained-set online learning oracle guarantee. -/
def SatisfiesOnlineLearningOracle {Ω A X Y : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace A] (P : MeasureTheory.Measure Ω) (ℓ : A → X → Y → ℝ) (T : ℕ) (δ : ℝ)
    (A_seq : ℕ → Ω → Set A) (x : ℕ → Ω → X) (y : ℕ → Ω → Y)
    (p : ℕ → Ω → MeasureTheory.Measure A) (regOL : ℝ) : Prop :=
  (∀ t < T, ∀ ω, IsSupportedProbMeasure (p t ω) (A_seq t ω)) ∧
    1 - δ ≤ P.real {ω |
      (∑ t ∈ Finset.range T, ∫ a, ℓ a (x t ω) (y t ω) ∂(p t ω)) -
        sInf ((fun a ↦ ∑ t ∈ Finset.range T, ℓ a (x t ω) (y t ω)) ''
          (⋂ t ∈ Finset.range T, A_seq t ω)) ≤ regOL}

/-- Definitional expansion of `SatisfiesOnlineLearningOracle`. -/
theorem satisfiesOnlineLearningOracle_def {Ω A X Y : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace A] (P : MeasureTheory.Measure Ω) (ℓ : A → X → Y → ℝ) (T : ℕ) (δ : ℝ)
    (A_seq : ℕ → Ω → Set A) (x : ℕ → Ω → X) (y : ℕ → Ω → Y)
    (p : ℕ → Ω → MeasureTheory.Measure A) (regOL : ℝ) :
    SatisfiesOnlineLearningOracle P ℓ T δ A_seq x y p regOL =
      ((∀ t < T, ∀ ω, IsSupportedProbMeasure (p t ω) (A_seq t ω)) ∧
        1 - δ ≤ P.real {ω |
          (∑ t ∈ Finset.range T, ∫ a, ℓ a (x t ω) (y t ω) ∂(p t ω)) -
            sInf ((fun a ↦ ∑ t ∈ Finset.range T, ℓ a (x t ω) (y t ω)) ''
              (⋂ t ∈ Finset.range T, A_seq t ω)) ≤ regOL}) := by rfl

/-- Characterization of `SatisfiesOnlineLearningOracle`. -/
@[simp]
theorem satisfiesOnlineLearningOracle_iff {Ω A X Y : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace A] {P : MeasureTheory.Measure Ω} {ℓ : A → X → Y → ℝ} {T : ℕ} {δ : ℝ}
    {A_seq : ℕ → Ω → Set A} {x : ℕ → Ω → X} {y : ℕ → Ω → Y}
    {p : ℕ → Ω → MeasureTheory.Measure A} {regOL : ℝ} :
    SatisfiesOnlineLearningOracle P ℓ T δ A_seq x y p regOL ↔
      (∀ t < T, ∀ ω, IsSupportedProbMeasure (p t ω) (A_seq t ω)) ∧
        1 - δ ≤ P.real {ω |
          (∑ t ∈ Finset.range T, ∫ a, ℓ a (x t ω) (y t ω) ∂(p t ω)) -
            sInf ((fun a ↦ ∑ t ∈ Finset.range T, ℓ a (x t ω) (y t ω)) ''
              (⋂ t ∈ Finset.range T, A_seq t ω)) ≤ regOL} := by rfl

/-! ### Step-Wise Loss-Width Tradeoff and Optimal Kappa Ratios -/

/-- The worst-case per-round tradeoff functional `V_κ`, comparing expected loss under `p` against
`pTilde` minus `κ` times the expected function-class width under `p`. -/
noncomputable def stepTradeoff {A X Y : Type*} [MeasurableSpace A] (ℓ : A → X → Y → ℝ)
    (κ : ℝ) (pTilde p : MeasureTheory.Measure A) (G : Set (A × X → ℝ)) (x : X) : ℝ :=
  sSup (Set.range fun y : Y ↦ (∫ a, ℓ a x y ∂p) - (∫ a, ℓ a x y ∂pTilde)) -
    κ * (∫ a, ProbabilityTheory.classWidth G (a, x) ∂p)

/-- Definitional expansion of `stepTradeoff`. -/
theorem stepTradeoff_def {A X Y : Type*} [MeasurableSpace A] (ℓ : A → X → Y → ℝ)
    (κ : ℝ) (pTilde p : MeasureTheory.Measure A) (G : Set (A × X → ℝ)) (x : X) :
    stepTradeoff ℓ κ pTilde p G x =
      sSup (Set.range fun y : Y ↦ (∫ a, ℓ a x y ∂p) - (∫ a, ℓ a x y ∂pTilde)) -
        κ * (∫ a, ProbabilityTheory.classWidth G (a, x) ∂p) := by rfl

/-- Uniform boundedness of `ℓ` implies `BddAbove` for the expected-loss difference range under
finite measures. -/
theorem bddAbove_range_integral_sub_of_abs_le {A X Y : Type*} [MeasurableSpace A]
    {ℓ : A → X → Y → ℝ} {pTilde p : MeasureTheory.Measure A} [MeasureTheory.IsFiniteMeasure pTilde]
    [MeasureTheory.IsFiniteMeasure p] {x : X} {B : ℝ}
    (hB : ∀ a : A, ∀ y : Y, |ℓ a x y| ≤ B) :
    BddAbove (Set.range fun y : Y ↦ (∫ a, ℓ a x y ∂p) - (∫ a, ℓ a x y ∂pTilde)) := by
  refine ⟨B * p.real Set.univ + B * pTilde.real Set.univ, ?_⟩
  rintro _ ⟨y, rfl⟩
  dsimp only
  have h1 : ‖∫ a, ℓ a x y ∂p‖ ≤ B * p.real Set.univ :=
    MeasureTheory.norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun a ↦ hB a y)
  have h2 : ‖∫ a, ℓ a x y ∂pTilde‖ ≤ B * pTilde.real Set.univ :=
    MeasureTheory.norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun a ↦ hB a y)
  rw [Real.norm_eq_abs] at h1 h2
  linarith [(abs_le.mp h1).2, (abs_le.mp h2).1]

/-- Decomposition of per-round expected loss difference via `stepTradeoff` and expected width. -/
theorem loss_diff_le_stepTradeoff_add_mul_width {A X Y : Type*} [MeasurableSpace A]
    {ℓ : A → X → Y → ℝ} {κ : ℝ} {pTilde p : MeasureTheory.Measure A} {G : Set (A × X → ℝ)}
    {x : X} (y : Y)
    (hbdd : BddAbove (Set.range fun y' : Y ↦ (∫ a, ℓ a x y' ∂p) - (∫ a, ℓ a x y' ∂pTilde))) :
    (∫ a, ℓ a x y ∂p) - (∫ a, ℓ a x y ∂pTilde) ≤
      stepTradeoff ℓ κ pTilde p G x + κ * (∫ a, ProbabilityTheory.classWidth G (a, x) ∂p) := by
  rw [stepTradeoff_def]
  have hle : (∫ a, ℓ a x y ∂p) - (∫ a, ℓ a x y ∂pTilde) ≤
      sSup (Set.range fun y' : Y ↦ (∫ a, ℓ a x y' ∂p) - (∫ a, ℓ a x y' ∂pTilde)) :=
    le_csSup hbdd (Set.mem_range_self y)
  linarith

/-- Decomposition of per-round expected loss difference for uniformly bounded losses under finite
measures. -/
theorem loss_diff_le_stepTradeoff_add_mul_width_of_abs_le {A X Y : Type*} [MeasurableSpace A]
    {ℓ : A → X → Y → ℝ} {κ : ℝ} {pTilde p : MeasureTheory.Measure A}
    [MeasureTheory.IsFiniteMeasure pTilde] [MeasureTheory.IsFiniteMeasure p]
    {G : Set (A × X → ℝ)} {x : X} {B : ℝ} (y : Y)
    (hB : ∀ a : A, ∀ y' : Y, |ℓ a x y'| ≤ B) :
    (∫ a, ℓ a x y ∂p) - (∫ a, ℓ a x y ∂pTilde) ≤
      stepTradeoff ℓ κ pTilde p G x + κ * (∫ a, ProbabilityTheory.classWidth G (a, x) ∂p) :=
  loss_diff_le_stepTradeoff_add_mul_width y (bddAbove_range_integral_sub_of_abs_le hB)

/-- Supremum loss-to-width ratio over rounds `t < T`, contexts `x`, distributions `pTilde`
supported on `S_dom t x`, and outcomes `y`, floored at `0`. -/
noncomputable def optimalKappaOn {A X Y : Type*} [MeasurableSpace A] (ℓ : A → X → Y → ℝ)
    (T : ℕ) (S_dom P_seq : ℕ → X → Set A) (F_seq : ℕ → Set (A × X → ℝ))
    (M : ℕ → MeasureTheory.Measure A → Set A → Set (A × X → ℝ) → X → MeasureTheory.Measure A) :
    ℝ :=
  sSup {r : ℝ | r = 0 ∨ ∃ t < T, ∃ x : X, ∃ pTilde : MeasureTheory.Measure A,
    IsSupportedProbMeasure pTilde (S_dom t x) ∧
    ∃ y : Y, r =
      ((∫ a, ℓ a x y ∂(M t pTilde (P_seq t x) (F_seq t) x)) - (∫ a, ℓ a x y ∂pTilde)) /
        (∫ a, ProbabilityTheory.classWidth (F_seq t) (a, x)
          ∂(M t pTilde (P_seq t x) (F_seq t) x))}

/-- Definitional expansion of `optimalKappaOn`. -/
theorem optimalKappaOn_def {A X Y : Type*} [MeasurableSpace A] (ℓ : A → X → Y → ℝ)
    (T : ℕ) (S_dom P_seq : ℕ → X → Set A) (F_seq : ℕ → Set (A × X → ℝ))
    (M : ℕ → MeasureTheory.Measure A → Set A → Set (A × X → ℝ) → X → MeasureTheory.Measure A) :
    optimalKappaOn ℓ T S_dom P_seq F_seq M =
      sSup {r : ℝ | r = 0 ∨ ∃ t < T, ∃ x : X, ∃ pTilde : MeasureTheory.Measure A,
        IsSupportedProbMeasure pTilde (S_dom t x) ∧
        ∃ y : Y, r =
          ((∫ a, ℓ a x y ∂(M t pTilde (P_seq t x) (F_seq t) x)) - (∫ a, ℓ a x y ∂pTilde)) /
            (∫ a, ProbabilityTheory.classWidth (F_seq t) (a, x)
              ∂(M t pTilde (P_seq t x) (F_seq t) x))} := by rfl

/-- `optimalKappaOn` is always nonnegative. -/
theorem optimalKappaOn_nonneg {A X Y : Type*} [MeasurableSpace A] (ℓ : A → X → Y → ℝ)
    (T : ℕ) (S_dom P_seq : ℕ → X → Set A) (F_seq : ℕ → Set (A × X → ℝ))
    (M : ℕ → MeasureTheory.Measure A → Set A → Set (A × X → ℝ) → X → MeasureTheory.Measure A) :
    0 ≤ optimalKappaOn ℓ T S_dom P_seq F_seq M := by
  rw [optimalKappaOn_def]
  set S : Set ℝ := {r : ℝ | r = 0 ∨ ∃ t < T, ∃ x : X, ∃ pTilde : MeasureTheory.Measure A,
    IsSupportedProbMeasure pTilde (S_dom t x) ∧
    ∃ y : Y, r =
      ((∫ a, ℓ a x y ∂(M t pTilde (P_seq t x) (F_seq t) x)) - (∫ a, ℓ a x y ∂pTilde)) /
        (∫ a, ProbabilityTheory.classWidth (F_seq t) (a, x)
          ∂(M t pTilde (P_seq t x) (F_seq t) x))}
  by_cases hbdd : BddAbove S
  · exact le_csSup hbdd (Or.inl rfl)
  · rw [Real.sSup_of_not_bddAbove hbdd]

/-- Upper-bound criterion for `optimalKappaOn`. -/
theorem optimalKappaOn_le {A X Y : Type*} [MeasurableSpace A] {ℓ : A → X → Y → ℝ}
    {T : ℕ} {S_dom P_seq : ℕ → X → Set A} {F_seq : ℕ → Set (A × X → ℝ)}
    {M : ℕ → MeasureTheory.Measure A → Set A → Set (A × X → ℝ) → X → MeasureTheory.Measure A}
    {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ t < T, ∀ (x : X) (pTilde : MeasureTheory.Measure A),
      IsSupportedProbMeasure pTilde (S_dom t x) → ∀ y : Y,
        ((∫ a, ℓ a x y ∂(M t pTilde (P_seq t x) (F_seq t) x)) - (∫ a, ℓ a x y ∂pTilde)) /
          (∫ a, ProbabilityTheory.classWidth (F_seq t) (a, x)
            ∂(M t pTilde (P_seq t x) (F_seq t) x)) ≤ K) :
    optimalKappaOn ℓ T S_dom P_seq F_seq M ≤ K := by
  rw [optimalKappaOn_def]
  refine Real.sSup_le ?_ hK
  rintro r (rfl | ⟨t, ht, x, pTilde, hp, y, rfl⟩)
  · exact hK
  · exact h t ht x pTilde hp y

/-- When all realized loss-to-width ratios are bounded above and zero-width maps do not increase
expected loss, `stepTradeoff` at `κ = optimalKappaOn ...` is nonpositive. -/
theorem stepTradeoff_optimalKappaOn_le_zero {A X Y : Type*} [MeasurableSpace A]
    {ℓ : A → X → Y → ℝ} {T : ℕ} {S_dom P_seq : ℕ → X → Set A} {F_seq : ℕ → Set (A × X → ℝ)}
    {M : ℕ → MeasureTheory.Measure A → Set A → Set (A × X → ℝ) → X → MeasureTheory.Measure A}
    {K : ℝ}
    (hK : ∀ s < T, ∀ (x' : X) (q : MeasureTheory.Measure A),
      IsSupportedProbMeasure q (S_dom s x') → ∀ y : Y,
        ((∫ a, ℓ a x' y ∂(M s q (P_seq s x') (F_seq s) x')) - (∫ a, ℓ a x' y ∂q)) /
          (∫ a, ProbabilityTheory.classWidth (F_seq s) (a, x')
            ∂(M s q (P_seq s x') (F_seq s) x')) ≤ K)
    {t : ℕ} (ht : t < T) {x : X} {pTilde : MeasureTheory.Measure A}
    (hp : IsSupportedProbMeasure pTilde (S_dom t x))
    (hzero : ∫ a, ProbabilityTheory.classWidth (F_seq t) (a, x)
        ∂(M t pTilde (P_seq t x) (F_seq t) x) = 0 →
      ∀ y : Y, (∫ a, ℓ a x y ∂(M t pTilde (P_seq t x) (F_seq t) x)) - (∫ a, ℓ a x y ∂pTilde) ≤ 0) :
    stepTradeoff ℓ (optimalKappaOn ℓ T S_dom P_seq F_seq M) pTilde
      (M t pTilde (P_seq t x) (F_seq t) x) (F_seq t) x ≤ 0 := by
  rw [stepTradeoff_def]
  set κStar := optimalKappaOn ℓ T S_dom P_seq F_seq M
  set p := M t pTilde (P_seq t x) (F_seq t) x
  set den := ∫ a, ProbabilityTheory.classWidth (F_seq t) (a, x) ∂p
  have hκ0 : 0 ≤ κStar := optimalKappaOn_nonneg ℓ T S_dom P_seq F_seq M
  have hden0 : 0 ≤ den :=
    MeasureTheory.integral_nonneg fun a ↦ ProbabilityTheory.classWidth_nonneg (F_seq t) (a, x)
  have hbdd : BddAbove {r : ℝ | r = 0 ∨ ∃ s < T, ∃ x' : X, ∃ q : MeasureTheory.Measure A,
      IsSupportedProbMeasure q (S_dom s x') ∧
      ∃ y : Y, r =
        ((∫ a, ℓ a x' y ∂(M s q (P_seq s x') (F_seq s) x')) - (∫ a, ℓ a x' y ∂q)) /
          (∫ a, ProbabilityTheory.classWidth (F_seq s) (a, x')
            ∂(M s q (P_seq s x') (F_seq s) x'))} := by
    refine ⟨max 0 K, ?_⟩
    rintro r (rfl | ⟨s, hs, x', q, hq, y, rfl⟩)
    · exact le_max_left 0 K
    · exact (hK s hs x' q hq y).trans (le_max_right 0 K)
  have hsup : sSup (Set.range fun y : Y ↦ (∫ a, ℓ a x y ∂p) - (∫ a, ℓ a x y ∂pTilde)) ≤
      κStar * den := by
    refine Real.sSup_le ?_ (mul_nonneg hκ0 hden0)
    rintro _ ⟨y, rfl⟩
    rcases eq_or_lt_of_le hden0 with hden_eq | hden_pos
    · rw [← hden_eq, mul_zero]
      exact hzero hden_eq.symm y
    · have hmem : ((∫ a, ℓ a x y ∂p) - (∫ a, ℓ a x y ∂pTilde)) / den ≤ κStar := by
        rw [show κStar = optimalKappaOn ℓ T S_dom P_seq F_seq M from rfl, optimalKappaOn_def]
        exact le_csSup hbdd (Or.inr ⟨t, ht, x, pTilde, hp, y, rfl⟩)
      exact (div_le_iff₀ hden_pos).mp hmem
  linarith

/-- Optimal tradeoff ratio `κ*` evaluated over optimistic action distributions
`pTilde ∈ Δ(O_t(x))`. -/
noncomputable def optimalKappa {A X Y : Type*} [MeasurableSpace A] (A_set : Set A)
    (ℓ : A → X → Y → ℝ) (T : ℕ) (F_seq : ℕ → Set (A × X → ℝ))
    (M : ℕ → MeasureTheory.Measure A → Set A → Set (A × X → ℝ) → X → MeasureTheory.Measure A) :
    ℝ :=
  optimalKappaOn ℓ T (fun t x ↦ optimisticSet A_set (F_seq t) x)
    (fun t x ↦ pessimisticSet A_set (F_seq t) x) F_seq M

/-- Definitional expansion of `optimalKappa`. -/
theorem optimalKappa_def {A X Y : Type*} [MeasurableSpace A] (A_set : Set A)
    (ℓ : A → X → Y → ℝ) (T : ℕ) (F_seq : ℕ → Set (A × X → ℝ))
    (M : ℕ → MeasureTheory.Measure A → Set A → Set (A × X → ℝ) → X → MeasureTheory.Measure A) :
    optimalKappa A_set ℓ T F_seq M =
      optimalKappaOn ℓ T (fun t x ↦ optimisticSet A_set (F_seq t) x)
        (fun t x ↦ pessimisticSet A_set (F_seq t) x) F_seq M := by rfl

/-- `optimalKappa` is always nonnegative. -/
theorem optimalKappa_nonneg {A X Y : Type*} [MeasurableSpace A] (A_set : Set A)
    (ℓ : A → X → Y → ℝ) (T : ℕ) (F_seq : ℕ → Set (A × X → ℝ))
    (M : ℕ → MeasureTheory.Measure A → Set A → Set (A × X → ℝ) → X → MeasureTheory.Measure A) :
    0 ≤ optimalKappa A_set ℓ T F_seq M := by
  rw [optimalKappa_def]; exact optimalKappaOn_nonneg _ _ _ _ _ _

/-- Literal pessimistic-domain ratio taking `pTilde ∈ Δ(P_t(x))`. -/
noncomputable def literalPessimisticKappa {A X Y : Type*} [MeasurableSpace A] (A_set : Set A)
    (ℓ : A → X → Y → ℝ) (T : ℕ) (F_seq : ℕ → Set (A × X → ℝ))
    (M : ℕ → MeasureTheory.Measure A → Set A → Set (A × X → ℝ) → X → MeasureTheory.Measure A) :
    ℝ :=
  optimalKappaOn ℓ T (fun t x ↦ pessimisticSet A_set (F_seq t) x)
    (fun t x ↦ pessimisticSet A_set (F_seq t) x) F_seq M

/-- Definitional expansion of `literalPessimisticKappa`. -/
theorem literalPessimisticKappa_def {A X Y : Type*} [MeasurableSpace A] (A_set : Set A)
    (ℓ : A → X → Y → ℝ) (T : ℕ) (F_seq : ℕ → Set (A × X → ℝ))
    (M : ℕ → MeasureTheory.Measure A → Set A → Set (A × X → ℝ) → X → MeasureTheory.Measure A) :
    literalPessimisticKappa A_set ℓ T F_seq M =
      optimalKappaOn ℓ T (fun t x ↦ pessimisticSet A_set (F_seq t) x)
        (fun t x ↦ pessimisticSet A_set (F_seq t) x) F_seq M := by rfl

/-- `literalPessimisticKappa` is always nonnegative. -/
theorem literalPessimisticKappa_nonneg {A X Y : Type*} [MeasurableSpace A] (A_set : Set A)
    (ℓ : A → X → Y → ℝ) (T : ℕ) (F_seq : ℕ → Set (A × X → ℝ))
    (M : ℕ → MeasureTheory.Measure A → Set A → Set (A × X → ℝ) → X → MeasureTheory.Measure A) :
    0 ≤ literalPessimisticKappa A_set ℓ T F_seq M := by
  rw [literalPessimisticKappa_def]; exact optimalKappaOn_nonneg _ _ _ _ _ _

/-! ### Eluder Complexity Terms and Infimum Bounds -/

/-- The scale-`α` eluder complexity expression `α * T + 20 * regOR * E(F₀, α) / α`. -/
noncomputable def eluderComplexityTerm {U : Type*} (F₀ : Set (U → ℝ)) (regOR : ℝ) (T : ℕ)
    (α : ℝ) : ℝ :=
  α * (T : ℝ) + 20 * regOR * ((ProbabilityTheory.eluderDim F₀ α).toNat : ℝ) / α

/-- Definitional expansion of `eluderComplexityTerm`. -/
theorem eluderComplexityTerm_def {U : Type*} (F₀ : Set (U → ℝ)) (regOR : ℝ) (T : ℕ) (α : ℝ) :
    eluderComplexityTerm F₀ regOR T α =
      α * (T : ℝ) + 20 * regOR * ((ProbabilityTheory.eluderDim F₀ α).toNat : ℝ) / α := by rfl

/-- Infimum over all finite-eluder scales `α > 0` of `eluderComplexityTerm F₀ regOR T α`. -/
noncomputable def eluderComplexityBound {U : Type*} (F₀ : Set (U → ℝ)) (regOR : ℝ) (T : ℕ) :
    ℝ :=
  sInf {v : ℝ | ∃ α > 0, ProbabilityTheory.eluderDim F₀ α ≠ ⊤ ∧
    v = eluderComplexityTerm F₀ regOR T α}

/-- Definitional expansion of `eluderComplexityBound`. -/
theorem eluderComplexityBound_def {U : Type*} (F₀ : Set (U → ℝ)) (regOR : ℝ) (T : ℕ) :
    eluderComplexityBound F₀ regOR T =
      sInf {v : ℝ | ∃ α > 0, ProbabilityTheory.eluderDim F₀ α ≠ ⊤ ∧
        v = eluderComplexityTerm F₀ regOR T α} := by rfl

/-- `eluderComplexityBound` is nonnegative whenever `0 ≤ regOR`. -/
theorem eluderComplexityBound_nonneg {U : Type*} (F₀ : Set (U → ℝ)) {regOR : ℝ}
    (hreg : 0 ≤ regOR) (T : ℕ) :
    0 ≤ eluderComplexityBound F₀ regOR T := by
  rw [eluderComplexityBound_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨α, hα, _, rfl⟩
  rw [eluderComplexityTerm_def]
  positivity

/-- For `0 ≤ regOR`, `eluderComplexityBound` is at most `eluderComplexityTerm` at any finite-eluder
scale `α > 0`. -/
theorem eluderComplexityBound_le_term {U : Type*} {F₀ : Set (U → ℝ)} {regOR : ℝ} {T : ℕ}
    {α : ℝ} (hreg : 0 ≤ regOR) (hα : 0 < α) (hfin : ProbabilityTheory.eluderDim F₀ α ≠ ⊤) :
    eluderComplexityBound F₀ regOR T ≤ eluderComplexityTerm F₀ regOR T α := by
  rw [eluderComplexityBound_def]
  refine csInf_le ⟨0, ?_⟩ ⟨α, hα, hfin, rfl⟩
  rintro _ ⟨α', hα', _, rfl⟩
  rw [eluderComplexityTerm_def]
  positivity

/-- The unconditional scale-`α` eluder complexity expression
`α * T + (20 * regOR / α + 4 * B) * E(F₀, α)` for uniformly `B`-bounded classes. -/
noncomputable def eluderComplexityTermBounded {U : Type*} (F₀ : Set (U → ℝ)) (B regOR : ℝ)
    (T : ℕ) (α : ℝ) : ℝ :=
  α * (T : ℝ) + (20 * regOR / α + 4 * B) * ((ProbabilityTheory.eluderDim F₀ α).toNat : ℝ)

/-- Definitional expansion of `eluderComplexityTermBounded`. -/
theorem eluderComplexityTermBounded_def {U : Type*} (F₀ : Set (U → ℝ)) (B regOR : ℝ) (T : ℕ)
    (α : ℝ) :
    eluderComplexityTermBounded F₀ B regOR T α =
      α * (T : ℝ) + (20 * regOR / α + 4 * B) *
        ((ProbabilityTheory.eluderDim F₀ α).toNat : ℝ) := by rfl

/-- Infimum over all finite-eluder scales `α > 0` of
`eluderComplexityTermBounded F₀ B regOR T α`. -/
noncomputable def eluderComplexityBoundBounded {U : Type*} (F₀ : Set (U → ℝ)) (B regOR : ℝ)
    (T : ℕ) : ℝ :=
  sInf {v : ℝ | ∃ α > 0, ProbabilityTheory.eluderDim F₀ α ≠ ⊤ ∧
    v = eluderComplexityTermBounded F₀ B regOR T α}

/-- Definitional expansion of `eluderComplexityBoundBounded`. -/
theorem eluderComplexityBoundBounded_def {U : Type*} (F₀ : Set (U → ℝ)) (B regOR : ℝ) (T : ℕ) :
    eluderComplexityBoundBounded F₀ B regOR T =
      sInf {v : ℝ | ∃ α > 0, ProbabilityTheory.eluderDim F₀ α ≠ ⊤ ∧
        v = eluderComplexityTermBounded F₀ B regOR T α} := by rfl

/-- `eluderComplexityBoundBounded` is nonnegative whenever `0 ≤ B` and `0 ≤ regOR`. -/
theorem eluderComplexityBoundBounded_nonneg {U : Type*} (F₀ : Set (U → ℝ)) {B regOR : ℝ}
    (hB : 0 ≤ B) (hreg : 0 ≤ regOR) (T : ℕ) :
    0 ≤ eluderComplexityBoundBounded F₀ B regOR T := by
  rw [eluderComplexityBoundBounded_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨α, hα, _, rfl⟩
  rw [eluderComplexityTermBounded_def]
  positivity

/-- For `0 ≤ B` and `0 ≤ regOR`, `eluderComplexityBoundBounded` is at most
`eluderComplexityTermBounded` at any finite-eluder scale `α > 0`. -/
theorem eluderComplexityBoundBounded_le_term {U : Type*} {F₀ : Set (U → ℝ)} {B regOR : ℝ}
    {T : ℕ} {α : ℝ} (hB : 0 ≤ B) (hreg : 0 ≤ regOR) (hα : 0 < α)
    (hfin : ProbabilityTheory.eluderDim F₀ α ≠ ⊤) :
    eluderComplexityBoundBounded F₀ B regOR T ≤ eluderComplexityTermBounded F₀ B regOR T α := by
  rw [eluderComplexityBoundBounded_def]
  refine csInf_le ⟨0, ?_⟩ ⟨α, hα, hfin, rfl⟩
  rintro _ ⟨α', hα', _, rfl⟩
  rw [eluderComplexityTermBounded_def]
  positivity

private lemma eluderDim_eq_zero_of_abs_le {U : Type*} {F₀ : Set (U → ℝ)} {B : ℝ}
    (hbound : ∀ f ∈ F₀, ∀ u : U, |f u| ≤ B) :
    ProbabilityTheory.eluderDim F₀ (2 * B + 1) = 0 := by
  refine le_antisymm (ProbabilityTheory.eluderDim_le_iff.mpr fun m ε' hε' seq hseq ↦ ?_) zero_le
  by_contra hm
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ hm (by simp [h0])
  rw [ProbabilityTheory.isEpsIndependentSeq_def] at hseq
  obtain ⟨f, hf, f', hf', _, hlt⟩ :=
    (ProbabilityTheory.isEpsIndependent_iff_exists _ _ _ _).mp (hseq ⟨0, hm_pos⟩)
  have h1 := (abs_le.mp (hbound f hf (seq ⟨0, hm_pos⟩))).2
  have h2 := (abs_le.mp (hbound f' hf' (seq ⟨0, hm_pos⟩))).1
  linarith

/-- Cumulative confidence-set width over `T` rounds is bounded by
`eluderComplexityBoundBounded F₀ B β T` for any uniformly `B`-bounded class `F₀` and `0 ≤ β`. -/
theorem sum_classWidth_le_eluderComplexityBoundBounded {U : Type*} {F₀ : Set (U → ℝ)}
    {u : ℕ → U} {z : ℕ → ℝ} {B β : ℝ} (hB : 0 < B) (hbound : ∀ f ∈ F₀, ∀ x : U, |f x| ≤ B)
    (hβ : 0 ≤ β) (T : ℕ) :
    ∑ t ∈ Finset.range T,
        ProbabilityTheory.classWidth (ProbabilityTheory.sqConfidenceSet F₀ u z β t) (u t) ≤
      eluderComplexityBoundBounded F₀ B β T := by
  rw [eluderComplexityBoundBounded_def]
  have hfin0 : ProbabilityTheory.eluderDim F₀ (2 * B + 1) ≠ ⊤ := by
    rw [eluderDim_eq_zero_of_abs_le hbound]
    exact ENat.zero_ne_top
  refine le_csInf ⟨eluderComplexityTermBounded F₀ B β T (2 * B + 1),
    2 * B + 1, by positivity, hfin0, rfl⟩ ?_
  rintro _ ⟨α, hα, hfin, rfl⟩
  rw [eluderComplexityTermBounded_def]
  exact ProbabilityTheory.sum_classWidth_le_of_bounded (u := u) (z := z) hB hbound hβ hα hfin T

/-- When `B ^ 2 / 2 ≤ β`, cumulative confidence-set width over `T` rounds is bounded by
`eluderComplexityBound F₀ β T` for any uniformly `B`-bounded class `F₀`. -/
theorem sum_classWidth_le_eluderComplexityBound {U : Type*} {F₀ : Set (U → ℝ)}
    {u : ℕ → U} {z : ℕ → ℝ} {B β : ℝ} (hB : 0 < B) (hbound : ∀ f ∈ F₀, ∀ x : U, |f x| ≤ B)
    (hβ : B ^ 2 / 2 ≤ β) (T : ℕ) :
    ∑ t ∈ Finset.range T,
        ProbabilityTheory.classWidth (ProbabilityTheory.sqConfidenceSet F₀ u z β t) (u t) ≤
      eluderComplexityBound F₀ β T := by
  rw [eluderComplexityBound_def]
  have hfin0 : ProbabilityTheory.eluderDim F₀ (2 * B + 1) ≠ ⊤ := by
    rw [eluderDim_eq_zero_of_abs_le hbound]
    exact ENat.zero_ne_top
  refine le_csInf ⟨eluderComplexityTerm F₀ β T (2 * B + 1),
    2 * B + 1, by positivity, hfin0, rfl⟩ ?_
  rintro _ ⟨α, hα, hfin, rfl⟩
  rw [eluderComplexityTerm_def]
  have h :=
    ProbabilityTheory.sum_classWidth_le_of_half_sq_le (u := u) (z := z) hB hbound hβ hα hfin T
  linarith [show 20 * β / α * ((ProbabilityTheory.eluderDim F₀ α).toNat : ℝ) =
    20 * β * ((ProbabilityTheory.eluderDim F₀ α).toNat : ℝ) / α by ring]

end Papers.arxiv_2403_04033
