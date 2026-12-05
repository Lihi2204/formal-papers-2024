module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Abernethy, Robert E. Schapire, Umar
   Syed, "Lexicographic Optimization: Algorithms and Stability", arXiv:2405.01387,
   https://arxiv.org/abs/2405.01387. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.LexicographicMax
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.EReal.Operations
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.Order.Real

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Foundations for Lexicographic Optimization and Exponential Loss

Foundational definitions and basic properties from Abernethy, Schapire, and Syed,
*Lexicographic Optimization: Algorithms and Stability* (`arXiv:2405.01387`), building on
`PaperLib.Optimization.Multiobjective.LexicographicMax` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2405_01387.expLoss`, `expLoss_eq_sum_sortedCoord`, `continuous_expLoss`,
  `convexOn_expLoss`: exponential loss `L_c(x) = ∑ i, exp (-c * x i)`.
- `Papers.arxiv_2405_01387.setLInfNorm`, `norm_le_setLInfNorm`,
  `abs_sortedCoord_le_setLInfNorm`: supremum `ℓ∞` norm `‖X‖_∞` and coordinate bounds.
- `Papers.arxiv_2405_01387.IsNearExpLossMin`, `isNearExpLossMin_zero_iff_isMinOn`,
  `exists_isNearExpLossMin_zero_of_isCompact`: near-minimizers `x_{c,γ}` of `L_c` on `X`.
- `Papers.arxiv_2405_01387.lexmaxSet_nonempty`, `lexmaxSet_unique`,
  `iterativeLexMaxSet_zero_eq`, `sortedCoord_lipschitz`: existence, uniqueness, equivalence with
  exact progressive filling, and Lipschitz continuity of sorted coordinates.
- `Papers.arxiv_2405_01387.prefixMaxValue`,
  `mem_iterativeLexMaxSet_iff_forall_prefixMaxValue`: `H_k` (`EReal`) and simplified output test.
- `Papers.arxiv_2405_01387.nonCoordMin`, `fiberMaxValue`, `fiberMaxValue_le_prefixMaxValue`,
  `exists_fiberMaxValue_gt_prefixMaxValue`, `fiberMaxValue_concave`: `f_I`, `G_I`, `G_I ≤ H_k` on
  `X` (with counterexample off `X`), and concavity of `G_I`.

## Source correspondence

Corresponds to `arXiv:2405.01387v1`:
- Equation (1): `expLoss` and its regularity API.
- Section 2 (`‖X‖_∞` and `x_{c,γ}`): `setLInfNorm`, `IsNearExpLossMin` and their API.
- Theorems 1, 2, 3, and 11: `lexmaxSet_nonempty`, `lexmaxSet_unique`,
  `iterativeLexMaxSet_zero_eq`, `sortedCoord_lipschitz`, `sortedCoord_continuous`.
- Equation (9) and Proposition 1: `prefixMaxValue`,
  `mem_iterativeLexMaxSet_iff_forall_prefixMaxValue`.
- `f_I`, Equation (12), Proposition 2, and Lemma 2 (concavity):
  `nonCoordMin`, `fiberMaxValue`, `fiberMaxValue_le_prefixMaxValue`,
  `exists_fiberMaxValue_gt_prefixMaxValue`, `fiberMaxValue_concave`.

## Mathematical remarks

- The inequality `H_k(x) ≥ G_I(x)` (Proposition 2) requires `x ∈ X` (or more generally
  `X_{k-1}(x) ≠ ∅`). Outside `X`, `X_{k-1}(x)` can be empty even when `X` is nonempty, compact,
  and convex: for `X = {(1, 0)}`, `I = {0}`, `k = 1`, and `x = (1, 100)`, one has
  `G_I(x) = 0 > -∞ = H_k(x)`. This module establishes `exists_fiberMaxValue_gt_prefixMaxValue`
  together with `fiberMaxValue_le_prefixMaxValue` (under `x ∈ X`) and
  `fiberMaxValue_le_prefixMaxValue_of_nonempty` (under `X_{k-1}(x) ≠ ∅`).
-/

public section

namespace Papers.arxiv_2405_01387

section ExpLoss

variable {n : ℕ}

/-- The exponential loss `L_c(x) = ∑ i : Fin n, Real.exp (-c * x i)`. -/
noncomputable def expLoss (c : ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, Real.exp (-c * x i)

theorem expLoss_def (c : ℝ) :
    (expLoss c : (Fin n → ℝ) → ℝ) = fun x ↦ ∑ i : Fin n, Real.exp (-c * x i) := by rfl

@[simp]
theorem expLoss_apply (c : ℝ) (x : Fin n → ℝ) :
    expLoss c x = ∑ i : Fin n, Real.exp (-c * x i) := by rfl

/-- The exponential loss is always nonnegative. -/
theorem expLoss_nonneg (c : ℝ) (x : Fin n → ℝ) : 0 ≤ expLoss c x := by
  rw [expLoss_apply]
  exact Finset.sum_nonneg fun i _ ↦ (Real.exp_pos (-c * x i)).le

/-- In positive dimension `n ≠ 0`, the exponential loss is strictly positive. -/
theorem expLoss_pos [NeZero n] (c : ℝ) (x : Fin n → ℝ) : 0 < expLoss c x := by
  rw [expLoss_apply]
  exact Finset.sum_pos (fun i _ ↦ Real.exp_pos (-c * x i)) Finset.univ_nonempty

/-- Each summand `Real.exp (-c * x i)` is at most `expLoss c x`. -/
theorem exp_neg_mul_le_expLoss (c : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    Real.exp (-c * x i) ≤ expLoss c x := by
  rw [expLoss_apply]
  exact Finset.single_le_sum (fun j _ ↦ (Real.exp_pos (-c * x j)).le) (Finset.mem_univ i)

/-- The exponential loss depends only on the sorted coordinates of `x`. -/
theorem expLoss_eq_sum_sortedCoord (c : ℝ) (x : Fin n → ℝ) :
    expLoss c x = ∑ i : Fin n, Real.exp (-c * Multiobjective.sortedCoord x i) := by
  rw [expLoss_apply]
  symm
  simpa only [Multiobjective.sortedCoord_apply] using
    Equiv.sum_comp (Tuple.sort x) (fun i ↦ Real.exp (-c * x i))

/-- For fixed `c : ℝ`, the exponential loss `expLoss c` is continuous on `Fin n → ℝ`. -/
theorem continuous_expLoss (c : ℝ) : Continuous (expLoss c : (Fin n → ℝ) → ℝ) := by
  rw [expLoss_def]
  have hsum : ∀ s : Finset (Fin n),
      Continuous (fun x : Fin n → ℝ ↦ ∑ i ∈ s, Real.exp (-c * x i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (Real.continuous_exp.comp (continuous_const.mul (continuous_apply a))).add ih
  exact hsum Finset.univ

/-- For every `c : ℝ`, the exponential loss `expLoss c` is convex on `Set.univ`. -/
theorem convexOn_expLoss (c : ℝ) :
    ConvexOn ℝ Set.univ (expLoss c : (Fin n → ℝ) → ℝ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [expLoss_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hexp := convexOn_exp.2 (Set.mem_univ (-c * x i)) (Set.mem_univ (-c * y i)) ha hb hab
  have harg : -c * (a • x + b • y) i = a • (-c * x i) + b • (-c * y i) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  simpa only [harg, smul_eq_mul] using hexp

end ExpLoss

section SetLInfNorm

variable {n : ℕ}

/-- The supremum `ℓ∞` norm `‖X‖_∞ = sSup (norm '' X)` of a subset `X ⊆ Fin n → ℝ`. -/
noncomputable def setLInfNorm (X : Set (Fin n → ℝ)) : ℝ := sSup (norm '' X)

theorem setLInfNorm_def (X : Set (Fin n → ℝ)) : setLInfNorm X = sSup (norm '' X) := by rfl

/-- `setLInfNorm X` is always nonnegative (including empty or unbounded `X`). -/
theorem setLInfNorm_nonneg (X : Set (Fin n → ℝ)) : 0 ≤ setLInfNorm X := by
  rw [setLInfNorm_def]
  exact Real.sSup_nonneg fun r ⟨x, _, hr⟩ ↦ hr ▸ norm_nonneg x

private lemma bddAbove_norm_image {X : Set (Fin n → ℝ)} (hbdd : Bornology.IsBounded X) :
    BddAbove (norm '' X) := by
  obtain ⟨R, hR⟩ := hbdd.exists_norm_le
  exact ⟨R, fun r ⟨x, hx, hr⟩ ↦ hr ▸ hR x hx⟩

/-- Every element `x ∈ X` of a bounded set satisfies `‖x‖ ≤ setLInfNorm X`. -/
theorem norm_le_setLInfNorm {X : Set (Fin n → ℝ)} (hbdd : Bornology.IsBounded X)
    {x : Fin n → ℝ} (hx : x ∈ X) : ‖x‖ ≤ setLInfNorm X := by
  rw [setLInfNorm_def]
  exact le_csSup (bddAbove_norm_image hbdd) (Set.mem_image_of_mem norm hx)

/-- If `X` is nonempty and every `x ∈ X` has `‖x‖ ≤ r`, then `setLInfNorm X ≤ r`. -/
theorem setLInfNorm_le {X : Set (Fin n → ℝ)} (hne : X.Nonempty) {r : ℝ}
    (hr : ∀ x ∈ X, ‖x‖ ≤ r) : setLInfNorm X ≤ r := by
  rw [setLInfNorm_def]
  exact csSup_le (hne.image norm) fun _ ⟨x, hx, h⟩ ↦ h ▸ hr x hx

/-- Every coordinate `x i` of `x ∈ X` on a bounded set satisfies `|x i| ≤ setLInfNorm X`. -/
theorem abs_apply_le_setLInfNorm {X : Set (Fin n → ℝ)} (hbdd : Bornology.IsBounded X)
    {x : Fin n → ℝ} (hx : x ∈ X) (i : Fin n) : |x i| ≤ setLInfNorm X :=
  le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x i) (norm_le_setLInfNorm hbdd hx)

/-- Every sorted coordinate `sortedCoord x k` on a bounded set is at most `setLInfNorm X`. -/
theorem sortedCoord_le_setLInfNorm {X : Set (Fin n → ℝ)} (hbdd : Bornology.IsBounded X)
    {x : Fin n → ℝ} (hx : x ∈ X) (k : Fin n) :
    Multiobjective.sortedCoord x k ≤ setLInfNorm X := by
  rw [Multiobjective.sortedCoord_apply]
  exact le_trans (le_abs_self _) (abs_apply_le_setLInfNorm hbdd hx (Tuple.sort x k))

/-- Every sorted coordinate `sortedCoord x k` on a bounded set satisfies
`|sortedCoord x k| ≤ setLInfNorm X`. -/
theorem abs_sortedCoord_le_setLInfNorm {X : Set (Fin n → ℝ)} (hbdd : Bornology.IsBounded X)
    {x : Fin n → ℝ} (hx : x ∈ X) (k : Fin n) :
    |Multiobjective.sortedCoord x k| ≤ setLInfNorm X := by
  rw [Multiobjective.sortedCoord_apply]
  exact abs_apply_le_setLInfNorm hbdd hx (Tuple.sort x k)

/-- The damping factor `exp (-c * ‖X‖_∞)` used in near-minimization of exponential loss:
equals `Real.exp (-c * setLInfNorm X)` when `X` is bounded, and `0` when `X` is unbounded
(matching `exp (-c * (+∞)) = 0` for `c > 0`). -/
noncomputable def expNegSetLInfNorm (c : ℝ) (X : Set (Fin n → ℝ)) : ℝ := by
  classical
  exact if Bornology.IsBounded X then Real.exp (-c * setLInfNorm X) else 0

theorem expNegSetLInfNorm_def (c : ℝ) (X : Set (Fin n → ℝ)) :
    expNegSetLInfNorm c X = by
      classical
      exact if Bornology.IsBounded X then Real.exp (-c * setLInfNorm X) else 0 := by rfl

theorem expNegSetLInfNorm_of_isBounded (c : ℝ) {X : Set (Fin n → ℝ)}
    (hbdd : Bornology.IsBounded X) :
    expNegSetLInfNorm c X = Real.exp (-c * setLInfNorm X) := by
  classical
  rw [expNegSetLInfNorm_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hbdd h

theorem expNegSetLInfNorm_of_not_isBounded (c : ℝ) {X : Set (Fin n → ℝ)}
    (hnbdd : ¬ Bornology.IsBounded X) :
    expNegSetLInfNorm c X = 0 := by
  classical
  rw [expNegSetLInfNorm_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hnbdd

/-- `expNegSetLInfNorm c X` is always nonnegative. -/
theorem expNegSetLInfNorm_nonneg (c : ℝ) (X : Set (Fin n → ℝ)) :
    0 ≤ expNegSetLInfNorm c X := by
  classical
  rw [expNegSetLInfNorm_def]
  split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

/-- For `0 ≤ c` and any `x ∈ X`, `expNegSetLInfNorm c X ≤ Real.exp (-c * sortedCoord x k)`. -/
theorem expNegSetLInfNorm_le_exp_neg_mul_sortedCoord {c : ℝ} (hc : 0 ≤ c)
    {X : Set (Fin n → ℝ)} {x : Fin n → ℝ} (hx : x ∈ X) (k : Fin n) :
    expNegSetLInfNorm c X ≤ Real.exp (-c * Multiobjective.sortedCoord x k) := by
  classical
  rw [expNegSetLInfNorm_def]
  split_ifs with hbdd
  · exact Real.exp_le_exp.mpr (by nlinarith [sortedCoord_le_setLInfNorm hbdd hx k])
  · exact (Real.exp_pos _).le

end SetLInfNorm

section NearExpLossMin

variable {n : ℕ}

/-- A vector `x ∈ X` is a `(c, γ)`-near minimizer of `expLoss c` on `X` if
`expLoss c x ≤ sInf (expLoss c '' X) + γ * expNegSetLInfNorm c X` (where `expNegSetLInfNorm c X`
is `Real.exp (-c * setLInfNorm X)` when `X` is bounded and `0` otherwise). -/
def IsNearExpLossMin (X : Set (Fin n → ℝ)) (c γ : ℝ) (x : Fin n → ℝ) : Prop :=
  x ∈ X ∧ expLoss c x ≤ sInf (expLoss c '' X) + γ * expNegSetLInfNorm c X

theorem isNearExpLossMin_def (X : Set (Fin n → ℝ)) (c γ : ℝ) (x : Fin n → ℝ) :
    IsNearExpLossMin X c γ x =
      (x ∈ X ∧ expLoss c x ≤ sInf (expLoss c '' X) + γ * expNegSetLInfNorm c X) := by
  rfl

@[simp]
theorem isNearExpLossMin_iff {X : Set (Fin n → ℝ)} {c γ : ℝ} {x : Fin n → ℝ} :
    IsNearExpLossMin X c γ x ↔
      x ∈ X ∧ expLoss c x ≤ sInf (expLoss c '' X) + γ * expNegSetLInfNorm c X := by
  rw [isNearExpLossMin_def]

theorem isNearExpLossMin_iff_of_isBounded {X : Set (Fin n → ℝ)} (hbdd : Bornology.IsBounded X)
    {c γ : ℝ} {x : Fin n → ℝ} :
    IsNearExpLossMin X c γ x ↔
      x ∈ X ∧ expLoss c x ≤ sInf (expLoss c '' X) + γ * Real.exp (-c * setLInfNorm X) := by
  rw [isNearExpLossMin_iff, expNegSetLInfNorm_of_isBounded c hbdd]

theorem IsNearExpLossMin.mem {X : Set (Fin n → ℝ)} {c γ : ℝ} {x : Fin n → ℝ}
    (h : IsNearExpLossMin X c γ x) : x ∈ X := h.1

private lemma bddBelow_expLoss_image (c : ℝ) (X : Set (Fin n → ℝ)) :
    BddBelow (expLoss c '' X) := ⟨0, fun _ ⟨y, _, h⟩ ↦ h ▸ expLoss_nonneg c y⟩

/-- Any `(c, γ)`-near minimizer `x` satisfies
`expLoss c x ≤ expLoss c y + γ * expNegSetLInfNorm c X` for every `y ∈ X`. -/
theorem IsNearExpLossMin.le_add {X : Set (Fin n → ℝ)} {c γ : ℝ} {x : Fin n → ℝ}
    (h : IsNearExpLossMin X c γ x) {y : Fin n → ℝ} (hy : y ∈ X) :
    expLoss c x ≤ expLoss c y + γ * expNegSetLInfNorm c X := by
  have hinf := csInf_le (bddBelow_expLoss_image c X) (Set.mem_image_of_mem _ hy)
  linarith [h.2]

/-- Monotonicity of `IsNearExpLossMin` in the tolerance parameter `γ`. -/
theorem IsNearExpLossMin.mono_gamma {X : Set (Fin n → ℝ)} {c γ₁ γ₂ : ℝ} {x : Fin n → ℝ}
    (h : IsNearExpLossMin X c γ₁ x) (hγ : γ₁ ≤ γ₂) : IsNearExpLossMin X c γ₂ x := by
  refine ⟨h.1, ?_⟩
  have hmul := mul_le_mul_of_nonneg_right hγ (expNegSetLInfNorm_nonneg c X)
  linarith [h.2]

/-- Exact exponential-loss near-minimizers (`γ = 0`) coincide with global minimizers on `X`. -/
theorem isNearExpLossMin_zero_iff_isMinOn {X : Set (Fin n → ℝ)} {c : ℝ} {x : Fin n → ℝ} :
    IsNearExpLossMin X c 0 x ↔ x ∈ X ∧ IsMinOn (expLoss c) X x := by
  rw [isNearExpLossMin_iff]
  simp only [zero_mul, add_zero]
  refine and_congr_right fun hx ↦ ⟨fun h y hy ↦ ?_, fun h ↦ ?_⟩
  · exact le_trans h (csInf_le (bddBelow_expLoss_image c X) (Set.mem_image_of_mem _ hy))
  · exact le_csInf ⟨expLoss c x, Set.mem_image_of_mem _ hx⟩ fun _ ⟨y, hy, h_eq⟩ ↦ h_eq ▸ h hy

/-- Every nonempty compact set `X ⊆ Fin n → ℝ` admits an exact minimizer of `expLoss c`. -/
theorem exists_isNearExpLossMin_zero_of_isCompact {X : Set (Fin n → ℝ)} (hne : X.Nonempty)
    (hcomp : IsCompact X) (c : ℝ) : ∃ x, IsNearExpLossMin X c 0 x := by
  obtain ⟨x, hx, hmin⟩ := hcomp.exists_isMinOn hne (continuous_expLoss c).continuousOn
  exact ⟨x, isNearExpLossMin_zero_iff_isMinOn.mpr ⟨hx, hmin⟩⟩

end NearExpLossMin

section PaperCoreProperties

variable {n : ℕ}

/-- Every nonempty compact subset `X ⊆ Fin n → ℝ` has at least one lexicographic maximum. -/
theorem lexmaxSet_nonempty {X : Set (Fin n → ℝ)} (hne : X.Nonempty) (hcomp : IsCompact X) :
    (Multiobjective.lexmaxSet X).Nonempty :=
  Multiobjective.lexmaxSet_nonempty_of_isCompact hne hcomp

/-- Every nonempty compact convex subset `X ⊆ Fin n → ℝ` has a unique lexicographic maximum. -/
theorem lexmaxSet_unique {X : Set (Fin n → ℝ)} (hne : X.Nonempty) (hcomp : IsCompact X)
    (hconv : Convex ℝ X) : ∃! x, x ∈ Multiobjective.lexmaxSet X := by
  obtain ⟨x, hx⟩ := lexmaxSet_nonempty hne hcomp
  exact ⟨x, hx, fun y hy ↦ Multiobjective.lexmaxSet_subsingleton_of_convex hconv hy hx⟩

/-- Progressive filling with zero tolerance (`ε = 0`) coincides with `lexmaxSet X`. -/
theorem iterativeLexMaxSet_zero_eq (X : Set (Fin n → ℝ)) :
    Multiobjective.iterativeLexMaxSet X 0 = Multiobjective.lexmaxSet X :=
  Multiobjective.iterativeLexMaxSet_zero_eq_lexmaxSet X

/-- Each sorting coordinate `x ↦ sortedCoord x k` is `3`-Lipschitz in `ℓ∞`. -/
theorem sortedCoord_lipschitz (x y : Fin n → ℝ) (k : Fin n) :
    |Multiobjective.sortedCoord x k - Multiobjective.sortedCoord y k| ≤ 3 * ‖x - y‖ :=
  Multiobjective.abs_sortedCoord_sub_le x y k

/-- Each sorting coordinate `x ↦ sortedCoord x k` is continuous on `Fin n → ℝ`. -/
theorem sortedCoord_continuous (k : Fin n) :
    Continuous (fun x : Fin n → ℝ ↦ Multiobjective.sortedCoord x k) :=
  Multiobjective.continuous_sortedCoord k

end PaperCoreProperties

section PrefixMaxValue

variable {n : ℕ}

/-- The `EReal`-valued supremum `H_k(x)` of `sortedCoord z k` over the prefix constraint set
`lexPrefixConstraintSet X k.val x`. -/
noncomputable def prefixMaxValue (X : Set (Fin n → ℝ)) (k : Fin n) (x : Fin n → ℝ) : EReal :=
  sSup ((fun z : Fin n → ℝ ↦ ((Multiobjective.sortedCoord z k : ℝ) : EReal)) ''
    Multiobjective.lexPrefixConstraintSet X k.val x)

theorem prefixMaxValue_def (X : Set (Fin n → ℝ)) (k : Fin n) (x : Fin n → ℝ) :
    prefixMaxValue X k x =
      sSup ((fun z : Fin n → ℝ ↦ ((Multiobjective.sortedCoord z k : ℝ) : EReal)) ''
        Multiobjective.lexPrefixConstraintSet X k.val x) := by rfl

/-- Every feasible vector `z` in the prefix constraint set bounds `prefixMaxValue X k x`. -/
theorem le_prefixMaxValue {X : Set (Fin n → ℝ)} {k : Fin n} {x z : Fin n → ℝ}
    (hz : z ∈ Multiobjective.lexPrefixConstraintSet X k.val x) :
    ((Multiobjective.sortedCoord z k : ℝ) : EReal) ≤ prefixMaxValue X k x := by
  rw [prefixMaxValue_def]; exact le_sSup (Set.mem_image_of_mem _ hz)

/-- For `x ∈ X`, `(sortedCoord x k : EReal) ≤ prefixMaxValue X k x`. -/
theorem sortedCoord_le_prefixMaxValue {X : Set (Fin n → ℝ)} {k : Fin n} {x : Fin n → ℝ}
    (hx : x ∈ X) : ((Multiobjective.sortedCoord x k : ℝ) : EReal) ≤ prefixMaxValue X k x :=
  le_prefixMaxValue (Multiobjective.mem_lexPrefixConstraintSet_iff.mpr ⟨hx, fun _ _ ↦ le_rfl⟩)

/-- Upper-bound characterization of `prefixMaxValue X k x ≤ a`. -/
theorem prefixMaxValue_le_iff {X : Set (Fin n → ℝ)} {k : Fin n} {x : Fin n → ℝ} {a : EReal} :
    prefixMaxValue X k x ≤ a ↔
      ∀ z ∈ Multiobjective.lexPrefixConstraintSet X k.val x,
        ((Multiobjective.sortedCoord z k : ℝ) : EReal) ≤ a := by
  rw [prefixMaxValue_def, sSup_le_iff, Set.forall_mem_image]

/-- A vector `x ∈ X` is a possible output of progressive filling with tolerance `ε` iff
`prefixMaxValue X k x - ε ≤ sortedCoord x k` for every `k : Fin n`. -/
theorem mem_iterativeLexMaxSet_iff_forall_prefixMaxValue {X : Set (Fin n → ℝ)} {x : Fin n → ℝ}
    (hx : x ∈ X) (ε : ℝ) :
    x ∈ Multiobjective.iterativeLexMaxSet X ε ↔
      ∀ k : Fin n, prefixMaxValue X k x - (ε : EReal) ≤
        ((Multiobjective.sortedCoord x k : ℝ) : EReal) := by
  rw [Multiobjective.mem_iterativeLexMaxSet_iff_forall_le hx]
  refine forall_congr' fun k ↦ ?_
  rw [EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot ε)) (Or.inl (EReal.coe_ne_top ε)),
    ← EReal.coe_add, prefixMaxValue_le_iff]
  exact forall₂_congr fun z _ ↦ EReal.coe_le_coe_iff.symm

end PrefixMaxValue

section NonCoordMin

variable {n : ℕ}

/-- The minimum coordinate of `x` outside `I` (`f_I(x)`), defaulting to `0` when `I = univ`. -/
def nonCoordMin (I : Finset (Fin n)) (x : Fin n → ℝ) : ℝ :=
  if h : (Finset.univ \ I).Nonempty then (Finset.univ \ I).inf' h x else 0

theorem nonCoordMin_def (I : Finset (Fin n)) (x : Fin n → ℝ) :
    nonCoordMin I x =
      if h : (Finset.univ \ I).Nonempty then (Finset.univ \ I).inf' h x else 0 := by rfl

private lemma sdiff_nonempty_of_card_lt {I : Finset (Fin n)} (hI : I.card < n) :
    (Finset.univ \ I).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
  have hle := Finset.card_le_card h
  simp only [Finset.card_univ, Fintype.card_fin] at hle; omega

/-- For every `j ∉ I`, `nonCoordMin I x ≤ x j`. -/
theorem nonCoordMin_le {I : Finset (Fin n)} {x : Fin n → ℝ} {j : Fin n} (hj : j ∉ I) :
    nonCoordMin I x ≤ x j := by
  have hjmem : j ∈ Finset.univ \ I := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩
  rw [nonCoordMin_def, dite_eq_left ⟨j, hjmem⟩]
  exact Finset.inf'_le x hjmem

/-- When `I.card < n`, `a ≤ nonCoordMin I x` holds iff `a ≤ x j` for all `j ∉ I`. -/
theorem le_nonCoordMin_iff {I : Finset (Fin n)} (hI : I.card < n) {x : Fin n → ℝ} {a : ℝ} :
    a ≤ nonCoordMin I x ↔ ∀ j ∉ I, a ≤ x j := by
  rw [nonCoordMin_def, dite_eq_left (sdiff_nonempty_of_card_lt hI), Finset.le_inf'_iff]
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]

/-- When `I.card < n`, `nonCoordMin I x` is achieved at some coordinate `j ∉ I`. -/
theorem exists_apply_eq_nonCoordMin {I : Finset (Fin n)} (hI : I.card < n) (x : Fin n → ℝ) :
    ∃ j ∉ I, x j = nonCoordMin I x := by
  have hne := sdiff_nonempty_of_card_lt hI
  rw [nonCoordMin_def, dite_eq_left hne]
  obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_inf' hne x
  exact ⟨j, (Finset.mem_sdiff.mp hj).2, hjeq.symm⟩

private lemma nonCoordMin_sub_le_norm (I : Finset (Fin n)) (x y : Fin n → ℝ) :
    nonCoordMin I x - nonCoordMin I y ≤ ‖x - y‖ := by
  by_cases hne : (Finset.univ \ I).Nonempty
  · obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_inf' hne y
    have hy_eq : nonCoordMin I y = y j := by rw [nonCoordMin_def, dite_eq_left hne, hjeq]
    have hx_le := nonCoordMin_le (x := x) (Finset.mem_sdiff.mp hj).2
    have h1 : |x j - y j| ≤ ‖x - y‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (x - y) j
    linarith [le_abs_self (x j - y j)]
  · simp only [nonCoordMin_def, dite_eq_right hne, sub_self]; exact norm_nonneg _

/-- `nonCoordMin I` is `1`-Lipschitz in the `ℓ∞` norm. -/
theorem abs_nonCoordMin_sub_le (I : Finset (Fin n)) (x y : Fin n → ℝ) :
    |nonCoordMin I x - nonCoordMin I y| ≤ ‖x - y‖ := by
  rw [abs_sub_le_iff]
  exact ⟨nonCoordMin_sub_le_norm I x y,
    by simpa only [norm_sub_rev] using nonCoordMin_sub_le_norm I y x⟩

/-- `nonCoordMin I` satisfies `LipschitzWith 1`. -/
theorem lipschitzWith_nonCoordMin (I : Finset (Fin n)) :
    LipschitzWith 1 (nonCoordMin I : (Fin n → ℝ) → ℝ) := by
  rw [lipschitzWith_iff_dist_le_mul]
  exact fun x y ↦ by simpa [dist_eq_norm, Real.norm_eq_abs] using abs_nonCoordMin_sub_le I x y

/-- For every `I : Finset (Fin n)`, `nonCoordMin I` is continuous on `Fin n → ℝ`. -/
theorem continuous_nonCoordMin (I : Finset (Fin n)) :
    Continuous (nonCoordMin I : (Fin n → ℝ) → ℝ) :=
  (lipschitzWith_nonCoordMin I).continuous

/-- Superadditivity and homogeneity of `nonCoordMin I` on nonnegative linear combinations
when `I.card < n`. -/
theorem concave_nonCoordMin_comb {I : Finset (Fin n)} (hI : I.card < n) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (x y : Fin n → ℝ) :
    a * nonCoordMin I x + b * nonCoordMin I y ≤ nonCoordMin I (a • x + b • y) := by
  rw [le_nonCoordMin_iff hI]
  intro j hj
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left (nonCoordMin_le (x := x) hj) ha,
    mul_le_mul_of_nonneg_left (nonCoordMin_le (x := y) hj) hb]

/-- When `I.card < n`, `nonCoordMin I` is concave on `Set.univ`. -/
theorem concaveOn_nonCoordMin {I : Finset (Fin n)} (hI : I.card < n) :
    ConcaveOn ℝ Set.univ (nonCoordMin I : (Fin n → ℝ) → ℝ) :=
  ⟨convex_univ, fun _ _ _ _ _ _ ha hb _ ↦ concave_nonCoordMin_comb hI ha hb _ _⟩

/-- On a bounded set `X`, `|nonCoordMin I x| ≤ setLInfNorm X` for all `x ∈ X`. -/
theorem abs_nonCoordMin_le_setLInfNorm {X : Set (Fin n → ℝ)} (hbdd : Bornology.IsBounded X)
    {x : Fin n → ℝ} (hx : x ∈ X) (I : Finset (Fin n)) : |nonCoordMin I x| ≤ setLInfNorm X := by
  by_cases hI : I.card < n
  · obtain ⟨j, _, hj⟩ := exists_apply_eq_nonCoordMin hI x
    exact hj ▸ abs_apply_le_setLInfNorm hbdd hx j
  · have hne : ¬ (Finset.univ \ I).Nonempty := fun ⟨j, hj⟩ ↦ by
      have hcard : I.card < (Finset.univ : Finset (Fin n)).card :=
        Finset.card_lt_card ⟨Finset.subset_univ I, fun hsub ↦
          (Finset.mem_sdiff.mp hj).2 (hsub (Finset.mem_univ j))⟩
      simp only [Finset.card_univ, Fintype.card_fin] at hcard; omega
    rw [nonCoordMin_def, dite_eq_right hne, abs_zero]
    exact setLInfNorm_nonneg X

end NonCoordMin

section FiberMaxValue

variable {n : ℕ}

/-- The `EReal`-valued fiber supremum `G_I(x)` of `nonCoordMin I z` over points `z ∈ X`
agreeing with `x` on `I`. -/
noncomputable def fiberMaxValue (X : Set (Fin n → ℝ)) (I : Finset (Fin n)) (x : Fin n → ℝ) :
    EReal :=
  sSup ((fun z : Fin n → ℝ ↦ (nonCoordMin I z : EReal)) '' {z ∈ X | ∀ i ∈ I, z i = x i})

theorem fiberMaxValue_def (X : Set (Fin n → ℝ)) (I : Finset (Fin n)) (x : Fin n → ℝ) :
    fiberMaxValue X I x =
      sSup ((fun z : Fin n → ℝ ↦ (nonCoordMin I z : EReal)) ''
        {z ∈ X | ∀ i ∈ I, z i = x i}) := by rfl

/-- Every `z ∈ X` agreeing with `x` on `I` bounds `fiberMaxValue X I x` from below. -/
theorem le_fiberMaxValue {X : Set (Fin n → ℝ)} {I : Finset (Fin n)} {x z : Fin n → ℝ}
    (hzX : z ∈ X) (hzI : ∀ i ∈ I, z i = x i) :
    (nonCoordMin I z : EReal) ≤ fiberMaxValue X I x := by
  rw [fiberMaxValue_def]; exact le_sSup (Set.mem_image_of_mem _ ⟨hzX, hzI⟩)

/-- Upper-bound characterization of `fiberMaxValue X I x ≤ a`. -/
theorem fiberMaxValue_le_iff {X : Set (Fin n → ℝ)} {I : Finset (Fin n)} {x : Fin n → ℝ}
    {a : EReal} :
    fiberMaxValue X I x ≤ a ↔
      ∀ z ∈ X, (∀ i ∈ I, z i = x i) → (nonCoordMin I z : EReal) ≤ a := by
  rw [fiberMaxValue_def, sSup_le_iff, Set.forall_mem_image]
  exact ⟨fun h z hzX hzI ↦ h ⟨hzX, hzI⟩, fun h _ ⟨hzX, hzI⟩ ↦ h _ hzX hzI⟩

/-- For `x ∈ X`, `(nonCoordMin I x : EReal) ≤ fiberMaxValue X I x`. -/
theorem nonCoordMin_le_fiberMaxValue {X : Set (Fin n → ℝ)} {I : Finset (Fin n)} {x : Fin n → ℝ}
    (hx : x ∈ X) : (nonCoordMin I x : EReal) ≤ fiberMaxValue X I x :=
  le_fiberMaxValue hx fun _ _ ↦ rfl

/-- When `I.card = k.val` and `lexPrefixConstraintSet X k.val x` is nonempty,
`fiberMaxValue X I x ≤ prefixMaxValue X k x`. -/
theorem fiberMaxValue_le_prefixMaxValue_of_nonempty {X : Set (Fin n → ℝ)} {I : Finset (Fin n)}
    {k : Fin n} {x : Fin n → ℝ} (hcard : I.card = k.val)
    (hne : (Multiobjective.lexPrefixConstraintSet X k.val x).Nonempty) :
    fiberMaxValue X I x ≤ prefixMaxValue X k x := by
  rw [fiberMaxValue_le_iff]
  intro z hzX hzI
  by_cases hpre : ∀ i : Fin n, i.val < k.val →
      Multiobjective.sortedCoord x i ≤ Multiobjective.sortedCoord z i
  · have hle_k :=
      le_prefixMaxValue (Multiobjective.mem_lexPrefixConstraintSet_iff.mpr ⟨hzX, hpre⟩)
    let J : Finset (Fin n) := (Finset.Iic k).image (Tuple.sort z)
    have hJcard : J.card = k.val + 1 := by
      rw [Finset.card_image_of_injective _ (Tuple.sort z).injective, Fin.card_Iic]
    have hnot_sub : ¬ J ⊆ I := fun hsub ↦ by have := Finset.card_le_card hsub; omega
    obtain ⟨j, hjJ, hjI⟩ := Finset.not_subset.mp hnot_sub
    rcases Finset.mem_image.mp hjJ with ⟨m, hm, rfl⟩
    have h2 : z (Tuple.sort z m) ≤ Multiobjective.sortedCoord z k := by
      rw [← Multiobjective.sortedCoord_apply z m]
      exact Multiobjective.monotone_sortedCoord z (Finset.mem_Iic.mp hm)
    exact le_trans (EReal.coe_le_coe (le_trans (nonCoordMin_le hjI) h2)) hle_k
  · push Not at hpre
    obtain ⟨i, hik, hilt⟩ := hpre
    let J : Finset (Fin n) := (Finset.Iic i).image (Tuple.sort z)
    have hJcard : J.card = i.val + 1 := by
      rw [Finset.card_image_of_injective _ (Tuple.sort z).injective, Fin.card_Iic]
    have hnot_sub : ¬ J ⊆ I := fun hsub ↦ by
      have hle_i : Multiobjective.sortedCoord x i ≤ Multiobjective.sortedCoord z i := by
        refine Multiobjective.sortedCoord_le_of_card_gt (J := J) (by omega) fun j hj ↦ ?_
        rw [← hzI j (hsub hj)]
        rcases Finset.mem_image.mp hj with ⟨m, hm, rfl⟩
        rw [← Multiobjective.sortedCoord_apply z m]
        exact Multiobjective.monotone_sortedCoord z (Finset.mem_Iic.mp hm)
      linarith
    obtain ⟨j, hjJ, hjI⟩ := Finset.not_subset.mp hnot_sub
    rcases Finset.mem_image.mp hjJ with ⟨m, hm, rfl⟩
    have h1 : nonCoordMin I z ≤ Multiobjective.sortedCoord z i :=
      le_trans (nonCoordMin_le hjI) <| (Multiobjective.sortedCoord_apply z m).symm ▸
        Multiobjective.monotone_sortedCoord z (Finset.mem_Iic.mp hm)
    obtain ⟨w, hw⟩ := hne
    have h2 := (Multiobjective.mem_lexPrefixConstraintSet_iff.mp hw).2 i hik
    have h3 := Multiobjective.monotone_sortedCoord w
      (Fin.le_iff_val_le_val.mpr (Nat.le_of_lt hik))
    exact le_trans (EReal.coe_le_coe (by linarith)) (le_prefixMaxValue hw)

/-- When `x ∈ X` and `I.card = k.val`, `fiberMaxValue X I x ≤ prefixMaxValue X k x`. -/
theorem fiberMaxValue_le_prefixMaxValue {X : Set (Fin n → ℝ)} {I : Finset (Fin n)} {k : Fin n}
    {x : Fin n → ℝ} (hx : x ∈ X) (hcard : I.card = k.val) :
    fiberMaxValue X I x ≤ prefixMaxValue X k x :=
  fiberMaxValue_le_prefixMaxValue_of_nonempty hcard
    ⟨x, Multiobjective.mem_lexPrefixConstraintSet_iff.mpr ⟨hx, fun _ _ ↦ le_rfl⟩⟩

/-- Counterexample showing `fiberMaxValue X I x ≤ prefixMaxValue X k x` can fail outside `X`,
even when `X` is nonempty, compact, and convex. -/
theorem exists_fiberMaxValue_gt_prefixMaxValue :
    ∃ (n : ℕ) (X : Set (Fin n → ℝ)) (I : Finset (Fin n)) (k : Fin n) (x : Fin n → ℝ),
      X.Nonempty ∧ IsCompact X ∧ Convex ℝ X ∧ I.card = k.val ∧
        ¬ fiberMaxValue X I x ≤ prefixMaxValue X k x := by
  let z₀ : Fin 2 → ℝ := ![1, 0]
  let X : Set (Fin 2 → ℝ) := {z₀}
  let I : Finset (Fin 2) := {0}
  let k : Fin 2 := 1
  let x : Fin 2 → ℝ := ![1, 100]
  refine ⟨2, X, I, k, x, Set.singleton_nonempty z₀, isCompact_singleton, convex_singleton z₀,
    rfl, ?_⟩
  have hG : (0 : EReal) ≤ fiberMaxValue X I x := by
    have hzI : ∀ i ∈ I, z₀ i = x i := fun i hi ↦ by
      simp only [I, Finset.mem_singleton] at hi; subst hi; rfl
    have hf0 : (0 : ℝ) ≤ nonCoordMin I z₀ := by
      rw [le_nonCoordMin_iff (by simp [I])]
      intro j hj
      fin_cases j
      · exact absurd (Finset.mem_singleton_self 0) hj
      · norm_num [z₀]
    exact le_trans (EReal.coe_le_coe hf0) (le_fiberMaxValue (Set.mem_singleton z₀) hzI)
  have hH : prefixMaxValue X k x ≤ ⊥ := by
    rw [prefixMaxValue_le_iff]
    intro z hz
    have hz_mem := Multiobjective.mem_lexPrefixConstraintSet_iff.mp hz
    obtain rfl : z = z₀ := Set.mem_singleton_iff.mp hz_mem.1
    have hx_ge : (1 : ℝ) ≤ Multiobjective.sortedCoord x 0 := by
      obtain ⟨j, hj⟩ := Multiobjective.exists_apply_eq_sortedCoord x 0
      rw [← hj]; fin_cases j <;> norm_num [x]
    have hz_le : Multiobjective.sortedCoord z₀ 0 ≤ 0 := by
      refine Multiobjective.sortedCoord_le_of_card_gt (J := {1}) (by simp) fun j hj ↦ ?_
      simp only [Finset.mem_singleton] at hj; subst hj; norm_num [z₀]
    have h01 := hz_mem.2 0 (by simp [k]); linarith
  exact fun hle ↦ absurd (le_trans (le_trans hG hle) hH) (by simp)

private lemma exists_fiber_of_lt_coe_mul {X : Set (Fin n → ℝ)} {I : Finset (Fin n)}
    {x : Fin n → ℝ} {a u₀ : ℝ} (ha : 0 < a)
    (hu : (u₀ : EReal) < (a : EReal) * fiberMaxValue X I x) :
    ∃ z ∈ X, (∀ i ∈ I, z i = x i) ∧ u₀ < a * nonCoordMin I z := by
  have hlt : ((u₀ / a : ℝ) : EReal) < fiberMaxValue X I x := by
    cases hG : fiberMaxValue X I x with
    | bot => rw [hG, EReal.coe_mul_bot_of_pos ha] at hu; exact absurd hu not_lt_bot
    | coe r =>
      rw [hG, ← EReal.coe_mul, EReal.coe_lt_coe_iff] at hu
      exact EReal.coe_lt_coe ((div_lt_iff₀' ha).mpr hu)
    | top => exact EReal.coe_lt_top _
  rw [fiberMaxValue_def, lt_sSup_iff] at hlt
  rcases hlt with ⟨_, ⟨z, ⟨hzX, hzI⟩, rfl⟩, hsz⟩
  exact ⟨z, hzX, hzI, (div_lt_iff₀' ha).mp (EReal.coe_lt_coe_iff.mp hsz)⟩

/-- Concavity of `fiberMaxValue X I` on convex sets when `I.card < n`. -/
theorem fiberMaxValue_concave {X : Set (Fin n → ℝ)} {I : Finset (Fin n)} (hI : I.card < n)
    (hconv : Convex ℝ X) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (x y : Fin n → ℝ) :
    (a : EReal) * fiberMaxValue X I x + (b : EReal) * fiberMaxValue X I y ≤
      fiberMaxValue X I (a • x + b • y) := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · obtain rfl : b = 1 := by linarith
    simp
  rcases hb.eq_or_lt with rfl | hb_pos
  · obtain rfl : a = 1 := by linarith
    simp
  refine EReal.add_le_of_forall_lt fun u hu v hv ↦ ?_
  cases u with
  | bot => simp
  | top => exact absurd hu not_top_lt
  | coe u₀ =>
    cases v with
    | bot => simp
    | top => exact absurd hv not_top_lt
    | coe v₀ =>
      obtain ⟨z, hzX, hzI, hzu⟩ := exists_fiber_of_lt_coe_mul ha_pos hu
      obtain ⟨w, hwX, hwI, hwv⟩ := exists_fiber_of_lt_coe_mul hb_pos hv
      have hzw_I : ∀ i ∈ I, (a • z + b • w) i = (a • x + b • y) i := fun i hi ↦ by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hzI i hi, hwI i hi]
      have hcomb := concave_nonCoordMin_comb hI ha hb z w
      have hsum : ((u₀ : EReal) + (v₀ : EReal)) ≤ (nonCoordMin I (a • z + b • w) : EReal) := by
        rw [← EReal.coe_add, EReal.coe_le_coe_iff]; linarith
      exact le_trans hsum (le_fiberMaxValue (hconv hzX hwX ha hb hab) hzw_I)

end FiberMaxValue

end Papers.arxiv_2405_01387
