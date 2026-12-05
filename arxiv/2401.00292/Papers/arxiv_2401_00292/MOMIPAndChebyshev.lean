module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grzegorz Filcek, Janusz Miroforidis, "A
   general framework for providing interval representations of Pareto optimal outcomes for
   large-scale bi- and tri-criteria MIP problems", arXiv:2401.00292v1,
   https://arxiv.org/abs/2401.00292v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.Basic
public import PaperLib.Optimization.Multiobjective.LocalCriticality
public import PaperLib.Optimization.Multiobjective.ProperEfficiency

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Multi-Objective Mixed-Integer Programming and Chebyshev Scalarization

This module formalizes Section 2 of Filcek and Miroforidis (`arXiv:2401.00292v1`): the general
Multi-Objective Mixed-Integer Programming (MOMIP) problem (Equation (1)), Pareto dominance
`x ≻ x̄`, Pareto optimal sets and fronts, the augmented weighted Chebyshev scalarization
(Equation (2)), its bidirectional characterization of Geoffrion proper efficiency, and its
equivalence with the linearized MIP formulation (Equation (3)).

## Main declarations

- `MOMIPProblem`: data specification `(n₁, n₂, m, k, g, b, f)` of an MOMIP instance over
  `ℝ^{n₁} × ℤ^{n₂}` with `m` inequality constraints and `k` objective functions.
- `MOMIPProblem.domain`, `MOMIPProblem.feasibleSet`: the mixed-integer domain `X` (via
  `mixedIntPoints`) and feasible set `X₀`.
- `MOMIPProblem.Dominates`, `MOMIPProblem.IsParetoOptimal`, `MOMIPProblem.paretoSet`,
  `MOMIPProblem.paretoFront`: Pareto dominance `x ≻ x̄`, Pareto optimality, and the Pareto front,
  bridged to `Multiobjective.IsEfficient` and `Multiobjective.paretoFront`.
- `MOMIPProblem.augChebObj`: augmented Chebyshev scalarization objective (Equation (2)).
- `MOMIPProblem.isGeoffrionProperlyEfficient_of_isMinOn_augChebObj`,
  `MOMIPProblem.exists_pos_weights_sum_one_isMinOn_augChebObj_of_isGeoffrionProperlyEfficient`,
  `MOMIPProblem.isGeoffrionProperlyEfficient_iff_exists_isMinOn_augChebObj`: bidirectional
  characterization of Geoffrion proper efficiency via augmented Chebyshev scalarization.
- `MOMIPProblem.linearizedFeasible`, `MOMIPProblem.isMinOn_augChebObj_iff_isMinOn_linearized`:
  equivalence between Equation (2) and its linearized form Equation (3).

## Source correspondence

- Section 2, Equation (1): `MOMIPProblem`, `MOMIPProblem.domain`,
  `MOMIPProblem.feasibleSet`, `MOMIPProblem.Dominates`, `MOMIPProblem.IsParetoOptimal`,
  `MOMIPProblem.paretoSet`, `MOMIPProblem.paretoFront`.
- Equation (2): `MOMIPProblem.augChebObj`,
  `MOMIPProblem.isGeoffrionProperlyEfficient_of_isMinOn_augChebObj`,
  `MOMIPProblem.exists_pos_weights_sum_one_isMinOn_augChebObj_of_isGeoffrionProperlyEfficient`,
  `MOMIPProblem.isGeoffrionProperlyEfficient_iff_exists_isMinOn_augChebObj`.
- Equation (3): `MOMIPProblem.linearizedFeasible`,
  `MOMIPProblem.isMinOn_augChebObj_iff_isMinOn_linearized`.
-/

@[expose] public section

namespace Papers.arxiv_2401_00292

open Multiobjective

/-! ### MOMIP problem, feasible set, and Pareto dominance -/

/-- A Multi-Objective Mixed-Integer Programming (MOMIP) problem over `ℝ^{n₁} × ℤ^{n₂}` with `m`
inequality constraints `g p x ≤ b p` and `k` objective functions `f l x` to be maximized. -/
@[ext]
structure MOMIPProblem where
  /-- Number of continuous decision variables. -/
  n₁ : ℕ
  /-- Number of integer decision variables. -/
  n₂ : ℕ
  /-- Number of inequality constraints. -/
  m : ℕ
  /-- Number of objective functions. -/
  k : ℕ
  /-- Constraint functions `g_p : ℝ^n → ℝ`. -/
  g : Fin m → (Fin (n₁ + n₂) → ℝ) → ℝ
  /-- Right-hand side bounds `b_p : ℝ`. -/
  b : Fin m → ℝ
  /-- Objective functions `f_l : ℝ^n → ℝ` to be maximized. -/
  f : Fin k → (Fin (n₁ + n₂) → ℝ) → ℝ

namespace MOMIPProblem

/-- Well-formedness standing assumptions from Section 2: `n₂ > 0`, `m ≥ 1`, and `k ≥ 2`. -/
def IsWellFormed (P : MOMIPProblem) : Prop :=
  0 < P.n₂ ∧ 1 ≤ P.m ∧ 2 ≤ P.k

/-- Definitional equality for `MOMIPProblem.IsWellFormed`. -/
theorem isWellFormed_def (P : MOMIPProblem) :
    P.IsWellFormed = (0 < P.n₂ ∧ 1 ≤ P.m ∧ 2 ≤ P.k) := rfl

/-- Logical characterization of `MOMIPProblem.IsWellFormed`. -/
@[simp, grind =]
theorem isWellFormed_iff {P : MOMIPProblem} :
    P.IsWellFormed ↔ 0 < P.n₂ ∧ 1 ≤ P.m ∧ 2 ≤ P.k := Iff.rfl

/-- The index set `{i | P.n₁ ≤ i.val}` of integer-constrained decision variables. -/
def intIndices (P : MOMIPProblem) : Set (Fin (P.n₁ + P.n₂)) :=
  {i | P.n₁ ≤ i.val}

/-- Definitional equality for `MOMIPProblem.intIndices`. -/
theorem intIndices_def (P : MOMIPProblem) :
    P.intIndices = {i : Fin (P.n₁ + P.n₂) | P.n₁ ≤ i.val} := rfl

/-- Membership characterization for `MOMIPProblem.intIndices`. -/
@[simp, grind =]
theorem mem_intIndices_iff {P : MOMIPProblem} {i : Fin (P.n₁ + P.n₂)} :
    i ∈ P.intIndices ↔ P.n₁ ≤ i.val := Iff.rfl

/-- The mixed-integer decision domain `X := ℝ^{n₁} × ℤ^{n₂}` embedded in `Fin (n₁ + n₂) → ℝ`. -/
def domain (P : MOMIPProblem) : Set (Fin (P.n₁ + P.n₂) → ℝ) :=
  mixedIntPoints P.intIndices

/-- Definitional equality for `MOMIPProblem.domain`. -/
theorem domain_def (P : MOMIPProblem) :
    P.domain = mixedIntPoints P.intIndices := rfl

/-- Membership characterization for `MOMIPProblem.domain`. -/
@[simp, grind =]
theorem mem_domain_iff {P : MOMIPProblem} {x : Fin (P.n₁ + P.n₂) → ℝ} :
    x ∈ P.domain ↔ ∀ i : Fin (P.n₁ + P.n₂), P.n₁ ≤ i.val → ∃ z : ℤ, (z : ℝ) = x i :=
  mem_mixedIntPoints_iff

/-- The feasible set `X₀ := {x ∈ X | ∀ p, g_p(x) ≤ b_p}` of an MOMIP problem. -/
def feasibleSet (P : MOMIPProblem) : Set (Fin (P.n₁ + P.n₂) → ℝ) :=
  {x ∈ P.domain | ∀ p : Fin P.m, P.g p x ≤ P.b p}

/-- Definitional equality for `MOMIPProblem.feasibleSet`. -/
theorem feasibleSet_def (P : MOMIPProblem) :
    P.feasibleSet = {x ∈ P.domain | ∀ p : Fin P.m, P.g p x ≤ P.b p} := rfl

/-- Membership characterization for `MOMIPProblem.feasibleSet`. -/
@[simp, grind =]
theorem mem_feasibleSet_iff {P : MOMIPProblem} {x : Fin (P.n₁ + P.n₂) → ℝ} :
    x ∈ P.feasibleSet ↔ x ∈ P.domain ∧ ∀ p : Fin P.m, P.g p x ≤ P.b p := Iff.rfl

/-- Every feasible point belongs to the mixed-integer domain `X`. -/
theorem feasibleSet_subset_domain (P : MOMIPProblem) : P.feasibleSet ⊆ P.domain :=
  fun _ hx ↦ hx.1

/-- The outcome vector `f(x) = (f₁(x), …, f_k(x))` in objective space `Fin k → ℝ`. -/
def outcome (P : MOMIPProblem) (x : Fin (P.n₁ + P.n₂) → ℝ) : Fin P.k → ℝ :=
  fun l ↦ P.f l x

/-- Definitional equality for `MOMIPProblem.outcome`. -/
theorem outcome_def (P : MOMIPProblem) (x : Fin (P.n₁ + P.n₂) → ℝ) :
    P.outcome x = fun l ↦ P.f l x := rfl

/-- Evaluation of `MOMIPProblem.outcome` at criterion `l`. -/
@[simp, grind =]
theorem outcome_apply (P : MOMIPProblem) (x : Fin (P.n₁ + P.n₂) → ℝ) (l : Fin P.k) :
    P.outcome x l = P.f l x := rfl

/-- Negated outcome `-f(x)` used to interface maximization of `f` with minimization-based
`Multiobjective` predicates. -/
def negOutcome (P : MOMIPProblem) (x : Fin (P.n₁ + P.n₂) → ℝ) : Fin P.k → ℝ :=
  fun l ↦ -P.f l x

/-- Definitional equality for `MOMIPProblem.negOutcome`. -/
theorem negOutcome_def (P : MOMIPProblem) (x : Fin (P.n₁ + P.n₂) → ℝ) :
    P.negOutcome x = fun l ↦ -P.f l x := rfl

/-- Evaluation of `MOMIPProblem.negOutcome` at criterion `l`. -/
@[simp, grind =]
theorem negOutcome_apply (P : MOMIPProblem) (x : Fin (P.n₁ + P.n₂) → ℝ) (l : Fin P.k) :
    P.negOutcome x l = -P.f l x := rfl

/-- Pareto dominance `x ≻ x̄`: `f_l(x) ≥ f_l(x̄)` for all `l` and `f(x) ≠ f(x̄)`. -/
def Dominates (P : MOMIPProblem) (x xBar : Fin (P.n₁ + P.n₂) → ℝ) : Prop :=
  (∀ l : Fin P.k, P.f l xBar ≤ P.f l x) ∧ P.outcome x ≠ P.outcome xBar

/-- Definitional equality for `MOMIPProblem.Dominates`. -/
theorem dominates_def (P : MOMIPProblem) (x xBar : Fin (P.n₁ + P.n₂) → ℝ) :
    P.Dominates x xBar =
      ((∀ l : Fin P.k, P.f l xBar ≤ P.f l x) ∧ P.outcome x ≠ P.outcome xBar) := rfl

/-- Logical characterization of `MOMIPProblem.Dominates`. -/
@[simp, grind =]
theorem dominates_iff {P : MOMIPProblem} {x xBar : Fin (P.n₁ + P.n₂) → ℝ} :
    P.Dominates x xBar ↔
      (∀ l : Fin P.k, P.f l xBar ≤ P.f l x) ∧ P.outcome x ≠ P.outcome xBar := Iff.rfl

/-- `x` dominates `x̄` if and only if `-f(x) < -f(x̄)` in the product order on `Fin P.k → ℝ`. -/
theorem dominates_iff_negOutcome_lt {P : MOMIPProblem} {x xBar : Fin (P.n₁ + P.n₂) → ℝ} :
    P.Dominates x xBar ↔ P.negOutcome x < P.negOutcome xBar := by
  rw [dominates_iff, lt_iff_le_and_ne]
  constructor
  · rintro ⟨hle, hne⟩
    refine ⟨fun l ↦ neg_le_neg (hle l), fun heq ↦ hne (funext fun l ↦ ?_)⟩
    have := congrFun heq l
    simp only [negOutcome_apply, neg_inj] at this
    exact this
  · rintro ⟨hle, hne⟩
    refine ⟨fun l ↦ neg_le_neg_iff.mp (hle l), fun heq ↦ hne (funext fun l ↦ ?_)⟩
    have := congrFun heq l
    simp only [outcome_apply] at this
    simp only [negOutcome_apply, this]

/-- Equivalent strict-coordinate form of `P.Dominates x xBar`: `f_l(x̄) ≤ f_l(x)` for all `l` and
`f_{l₀}(x̄) < f_{l₀}(x)` for some `l₀`. -/
theorem dominates_iff_exists_lt {P : MOMIPProblem} {x xBar : Fin (P.n₁ + P.n₂) → ℝ} :
    P.Dominates x xBar ↔
      (∀ l : Fin P.k, P.f l xBar ≤ P.f l x) ∧ ∃ l₀ : Fin P.k, P.f l₀ xBar < P.f l₀ x := by
  rw [dominates_iff_negOutcome_lt, Pi.lt_def]
  simp only [Pi.le_def, negOutcome_apply, neg_le_neg_iff, neg_lt_neg_iff]

/-- Pareto dominance is irreflexive. -/
theorem dominates_irrefl (P : MOMIPProblem) (x : Fin (P.n₁ + P.n₂) → ℝ) :
    ¬ P.Dominates x x := fun h ↦ h.2 rfl

/-- Pareto dominance is transitive. -/
theorem Dominates.trans {P : MOMIPProblem} {x y z : Fin (P.n₁ + P.n₂) → ℝ}
    (hxy : P.Dominates x y) (hyz : P.Dominates y z) : P.Dominates x z :=
  dominates_iff_negOutcome_lt.mpr
    ((dominates_iff_negOutcome_lt.mp hxy).trans (dominates_iff_negOutcome_lt.mp hyz))

/-- Pareto dominance is asymmetric. -/
theorem Dominates.asymm {P : MOMIPProblem} {x y : Fin (P.n₁ + P.n₂) → ℝ}
    (hxy : P.Dominates x y) : ¬ P.Dominates y x := fun hyx ↦
  P.dominates_irrefl x (hxy.trans hyx)

/-- `x̄` is Pareto optimal for `P` if `x̄ ∈ X₀` and for every `x ∈ X₀`, `f_l(x) ≥ f_l(x̄)` for all
`l` implies `f(x) = f(x̄)`. -/
def IsParetoOptimal (P : MOMIPProblem) (xBar : Fin (P.n₁ + P.n₂) → ℝ) : Prop :=
  xBar ∈ P.feasibleSet ∧
    ∀ x ∈ P.feasibleSet, (∀ l : Fin P.k, P.f l xBar ≤ P.f l x) → P.outcome x = P.outcome xBar

/-- Definitional equality for `MOMIPProblem.IsParetoOptimal`. -/
theorem isParetoOptimal_def (P : MOMIPProblem) (xBar : Fin (P.n₁ + P.n₂) → ℝ) :
    P.IsParetoOptimal xBar =
      (xBar ∈ P.feasibleSet ∧
        ∀ x ∈ P.feasibleSet, (∀ l : Fin P.k, P.f l xBar ≤ P.f l x) →
          P.outcome x = P.outcome xBar) := rfl

/-- Logical characterization of `MOMIPProblem.IsParetoOptimal`. -/
@[simp, grind =]
theorem isParetoOptimal_iff {P : MOMIPProblem} {xBar : Fin (P.n₁ + P.n₂) → ℝ} :
    P.IsParetoOptimal xBar ↔
      xBar ∈ P.feasibleSet ∧
        ∀ x ∈ P.feasibleSet, (∀ l : Fin P.k, P.f l xBar ≤ P.f l x) →
          P.outcome x = P.outcome xBar := Iff.rfl

/-- `x̄` is Pareto optimal for `P` if and only if it is feasible and no feasible point dominates
`x̄`. -/
theorem isParetoOptimal_iff_no_dominates {P : MOMIPProblem} {xBar : Fin (P.n₁ + P.n₂) → ℝ} :
    P.IsParetoOptimal xBar ↔ xBar ∈ P.feasibleSet ∧ ∀ x ∈ P.feasibleSet, ¬ P.Dominates x xBar := by
  simp only [isParetoOptimal_iff, dominates_iff, not_and, not_ne_iff]

/-- Equivalence between `MOMIPProblem.IsParetoOptimal` and `Multiobjective.IsEfficient` on the
negated outcome map `P.negOutcome`. -/
theorem isParetoOptimal_iff_isEfficient {P : MOMIPProblem} {xBar : Fin (P.n₁ + P.n₂) → ℝ} :
    P.IsParetoOptimal xBar ↔ IsEfficient P.feasibleSet P.negOutcome xBar := by
  rw [isParetoOptimal_iff_no_dominates, isEfficient_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ ?_
  rw [dominates_iff_negOutcome_lt]

/-- Feasibility projection for `IsParetoOptimal`. -/
theorem IsParetoOptimal.mem {P : MOMIPProblem} {xBar : Fin (P.n₁ + P.n₂) → ℝ}
    (h : P.IsParetoOptimal xBar) : xBar ∈ P.feasibleSet := h.1

/-- Non-dominance projection for `IsParetoOptimal`. -/
theorem IsParetoOptimal.not_dominates {P : MOMIPProblem} {xBar x : Fin (P.n₁ + P.n₂) → ℝ}
    (h : P.IsParetoOptimal xBar) (hx : x ∈ P.feasibleSet) : ¬ P.Dominates x xBar :=
  (isParetoOptimal_iff_no_dominates.mp h).2 x hx

/-- The Pareto set `N` of all Pareto optimal solutions of `P`. -/
def paretoSet (P : MOMIPProblem) : Set (Fin (P.n₁ + P.n₂) → ℝ) :=
  Multiobjective.paretoSet P.feasibleSet P.negOutcome

/-- Definitional equality for `MOMIPProblem.paretoSet`. -/
theorem paretoSet_def (P : MOMIPProblem) :
    P.paretoSet = Multiobjective.paretoSet P.feasibleSet P.negOutcome := rfl

/-- Membership in `P.paretoSet` characterizes `P.IsParetoOptimal`. -/
@[simp, grind =]
theorem mem_paretoSet_iff {P : MOMIPProblem} {x : Fin (P.n₁ + P.n₂) → ℝ} :
    x ∈ P.paretoSet ↔ P.IsParetoOptimal x := by
  rw [paretoSet_def, Multiobjective.mem_paretoSet_iff, isParetoOptimal_iff_isEfficient]

/-- Every element of the Pareto set `N` is feasible. -/
theorem paretoSet_subset_feasibleSet (P : MOMIPProblem) : P.paretoSet ⊆ P.feasibleSet :=
  fun _ hx ↦ (mem_paretoSet_iff.mp hx).mem

/-- The Pareto front `f(N)` of all Pareto optimal outcomes in `Fin P.k → ℝ`. -/
def paretoFront (P : MOMIPProblem) : Set (Fin P.k → ℝ) :=
  P.outcome '' P.paretoSet

/-- Definitional equality for `MOMIPProblem.paretoFront`. -/
theorem paretoFront_def (P : MOMIPProblem) :
    P.paretoFront = P.outcome '' P.paretoSet := rfl

/-- Membership characterization for `MOMIPProblem.paretoFront`. -/
@[simp, grind =]
theorem mem_paretoFront_iff {P : MOMIPProblem} {y : Fin P.k → ℝ} :
    y ∈ P.paretoFront ↔ ∃ x, P.IsParetoOptimal x ∧ P.outcome x = y := by
  simp only [paretoFront_def, Set.mem_image, mem_paretoSet_iff]

/-- Compatibility of `P.paretoFront` with `Multiobjective.paretoFront` on negated outcomes. -/
theorem neg_mem_multiobjective_paretoFront_iff {P : MOMIPProblem} {y : Fin P.k → ℝ} :
    (-y) ∈ Multiobjective.paretoFront P.feasibleSet P.negOutcome ↔ y ∈ P.paretoFront := by
  rw [Multiobjective.mem_paretoFront_iff, mem_paretoFront_iff]
  refine exists_congr fun x ↦ and_congr isParetoOptimal_iff_isEfficient.symm ?_
  constructor <;> intro h <;> ext l <;> have hl := congrFun h l
  · simp only [negOutcome_apply, Pi.neg_apply, neg_inj] at hl
    exact hl
  · simp only [outcome_apply] at hl
    simp only [negOutcome_apply, Pi.neg_apply, hl]

/-! ### Augmented Chebyshev scalarization and Geoffrion proper efficiency -/

/-- The augmented Chebyshev scalarizing objective (Equation (2)):
`max_l λ_l (y*_l - f_l(x)) + ρ ∑_l (y*_l - f_l(x))`. -/
noncomputable def augChebObj (P : MOMIPProblem) (lam yStar : Fin P.k → ℝ) (ρ : ℝ)
    (x : Fin (P.n₁ + P.n₂) → ℝ) : ℝ :=
  if h : 0 < P.k then
    Finset.univ.sup' (@Finset.univ_nonempty (Fin P.k) _ ⟨⟨0, h⟩⟩)
        (fun l ↦ lam l * (yStar l - P.f l x)) +
      ρ * ∑ l : Fin P.k, (yStar l - P.f l x)
  else 0

/-- Definitional equality for `MOMIPProblem.augChebObj`. -/
theorem augChebObj_def (P : MOMIPProblem) (lam yStar : Fin P.k → ℝ) (ρ : ℝ)
    (x : Fin (P.n₁ + P.n₂) → ℝ) :
    P.augChebObj lam yStar ρ x =
      if h : 0 < P.k then
        Finset.univ.sup' (@Finset.univ_nonempty (Fin P.k) _ ⟨⟨0, h⟩⟩)
            (fun l ↦ lam l * (yStar l - P.f l x)) +
          ρ * ∑ l : Fin P.k, (yStar l - P.f l x)
      else 0 := rfl

/-- Evaluation of `augChebObj` when `0 < P.k`. -/
@[simp, grind =]
theorem augChebObj_apply {P : MOMIPProblem} (hk : 0 < P.k) (lam yStar : Fin P.k → ℝ)
    (ρ : ℝ) (x : Fin (P.n₁ + P.n₂) → ℝ) :
    P.augChebObj lam yStar ρ x =
      Finset.univ.sup' (@Finset.univ_nonempty (Fin P.k) _ ⟨⟨0, hk⟩⟩)
          (fun l ↦ lam l * (yStar l - P.f l x)) +
        ρ * ∑ l : Fin P.k, (yStar l - P.f l x) := by
  simp [augChebObj, hk]

/-- Each weighted deviation plus the augmentation term is bounded above by `augChebObj`. -/
theorem term_add_aug_le_augChebObj {P : MOMIPProblem} (hk : 0 < P.k) (lam yStar : Fin P.k → ℝ)
    (ρ : ℝ) (x : Fin (P.n₁ + P.n₂) → ℝ) (l : Fin P.k) :
    lam l * (yStar l - P.f l x) + ρ * ∑ j : Fin P.k, (yStar j - P.f j x) ≤
      P.augChebObj lam yStar ρ x := by
  let _ : Nonempty (Fin P.k) := ⟨⟨0, hk⟩⟩
  rw [augChebObj_apply hk]
  exact add_le_add
    (Finset.le_sup' (fun j : Fin P.k ↦ lam j * (yStar j - P.f j x)) (Finset.mem_univ l)) le_rfl

/-- Characterization of `augChebObj ≤ s` as universal coordinatewise bounds. -/
theorem augChebObj_le_iff {P : MOMIPProblem} (hk : 0 < P.k) {lam yStar : Fin P.k → ℝ} {ρ : ℝ}
    {x : Fin (P.n₁ + P.n₂) → ℝ} {s : ℝ} :
    P.augChebObj lam yStar ρ x ≤ s ↔
      ∀ l : Fin P.k, lam l * (yStar l - P.f l x) + ρ * ∑ j : Fin P.k, (yStar j - P.f j x) ≤ s := by
  let _ : Nonempty (Fin P.k) := ⟨⟨0, hk⟩⟩
  rw [augChebObj_apply hk]
  have hsup :
      Finset.univ.sup' Finset.univ_nonempty (fun l ↦ lam l * (yStar l - P.f l x)) ≤
        s - ρ * ∑ j : Fin P.k, (yStar j - P.f j x) ↔
      ∀ l : Fin P.k, lam l * (yStar l - P.f l x) ≤ s - ρ * ∑ j : Fin P.k, (yStar j - P.f j x) := by
    simp only [Finset.sup'_le_iff, Finset.mem_univ, forall_const]
  constructor <;> intro h
  · intro l
    have := hsup.mp (le_sub_iff_add_le.mpr h) l
    linarith
  · exact le_sub_iff_add_le.mp (hsup.mpr fun l ↦ le_sub_iff_add_le.mpr (h l))

/-- Bridge relating `augChebObj` to `Multiobjective.chebyshevObj` when `f_l(x) ≤ y*_l` for all
`l`. -/
theorem augChebObj_eq_chebyshevObj_add {P : MOMIPProblem} (hk : 0 < P.k)
    {lam yStar : Fin P.k → ℝ} {ρ : ℝ} {x : Fin (P.n₁ + P.n₂) → ℝ}
    (hy : ∀ l : Fin P.k, P.f l x ≤ yStar l) :
    let _ : Nonempty (Fin P.k) := ⟨⟨0, hk⟩⟩
    P.augChebObj lam yStar ρ x =
      chebyshevObj lam (-yStar) P.negOutcome x + ρ * ∑ l : Fin P.k, (yStar l - P.f l x) := by
  intro _
  rw [augChebObj_apply hk, chebyshevObj_eq_sup'_sub (fun l ↦ by
    simp only [Pi.neg_apply, negOutcome_apply, neg_le_neg_iff]
    exact hy l)]
  refine congrArg (· + ρ * ∑ l : Fin P.k, (yStar l - P.f l x)) ?_
  refine Finset.sup'_congr Finset.univ_nonempty rfl fun l _ ↦ ?_
  simp only [negOutcome_apply, Pi.neg_apply, sub_neg_eq_add, neg_add_eq_sub]

/-- Positive scalar rescaling of `(lam, ρ)` scales `augChebObj` by `c`. -/
theorem augChebObj_smul {P : MOMIPProblem} (hk : 0 < P.k) {c : ℝ} (hc : 0 ≤ c)
    (lam yStar : Fin P.k → ℝ) (ρ : ℝ) (x : Fin (P.n₁ + P.n₂) → ℝ) :
    P.augChebObj (c • lam) yStar (c * ρ) x = c * P.augChebObj lam yStar ρ x := by
  let _ : Nonempty (Fin P.k) := ⟨⟨0, hk⟩⟩
  rw [augChebObj_apply hk, augChebObj_apply hk, mul_add]
  congr 1
  · apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro l _
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (Finset.le_sup' (fun j : Fin P.k ↦ lam j * (yStar j - P.f j x)) (Finset.mem_univ l)) hc
    · obtain ⟨l₀, _, hl₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun l : Fin P.k ↦ lam l * (yStar l - P.f l x))
      rw [hl₀]
      have hle := Finset.le_sup' (fun l : Fin P.k ↦ (c • lam) l * (yStar l - P.f l x))
        (Finset.mem_univ l₀)
      simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc] using hle
  · ring

/-- Minimizing `augChebObj` is invariant under multiplying `(lam, ρ)` by a positive scalar `c > 0`.
-/
theorem isMinOn_augChebObj_smul_iff {P : MOMIPProblem} (hk : 0 < P.k)
    {S : Set (Fin (P.n₁ + P.n₂) → ℝ)} {c : ℝ} (hc : 0 < c) (lam yStar : Fin P.k → ℝ)
    (ρ : ℝ) {x : Fin (P.n₁ + P.n₂) → ℝ} :
    IsMinOn (P.augChebObj (c • lam) yStar (c * ρ)) S x ↔
      IsMinOn (P.augChebObj lam yStar ρ) S x := by
  simp only [isMinOn_iff, augChebObj_smul hk hc.le, mul_le_mul_iff_right₀ hc]

/-- **Strict monotonicity under Pareto dominance**: if `0 < ρ`, `lam ≥ 0`, and `x₁` dominates
`x₂`, then `P.augChebObj lam yStar ρ x₁ < P.augChebObj lam yStar ρ x₂`. -/
theorem augChebObj_lt_of_dominates {P : MOMIPProblem} (hk : 0 < P.k)
    {lam yStar : Fin P.k → ℝ} (hlam : ∀ l, 0 ≤ lam l) {ρ : ℝ} (hρ : 0 < ρ)
    {x₁ x₂ : Fin (P.n₁ + P.n₂) → ℝ} (hdom : P.Dominates x₁ x₂) :
    P.augChebObj lam yStar ρ x₁ < P.augChebObj lam yStar ρ x₂ := by
  let _ : Nonempty (Fin P.k) := ⟨⟨0, hk⟩⟩
  obtain ⟨hle, l₀, hlt⟩ := dominates_iff_exists_lt.mp hdom
  rw [augChebObj_apply hk, augChebObj_apply hk]
  have hmax :
      Finset.univ.sup' Finset.univ_nonempty (fun l ↦ lam l * (yStar l - P.f l x₁)) ≤
        Finset.univ.sup' Finset.univ_nonempty (fun l ↦ lam l * (yStar l - P.f l x₂)) := by
    rw [Finset.sup'_le_iff]
    intro l _
    have h1 : lam l * (yStar l - P.f l x₁) ≤ lam l * (yStar l - P.f l x₂) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_left (hle l) _) (hlam l)
    exact h1.trans (Finset.le_sup' (fun j ↦ lam j * (yStar j - P.f j x₂)) (Finset.mem_univ l))
  have hsum : ∑ l : Fin P.k, (yStar l - P.f l x₁) < ∑ l : Fin P.k, (yStar l - P.f l x₂) :=
    Finset.sum_lt_sum (fun l _ ↦ sub_le_sub_left (hle l) _)
      ⟨l₀, Finset.mem_univ l₀, sub_lt_sub_left hlt _⟩
  exact add_lt_add_of_le_of_lt hmax (mul_lt_mul_of_pos_left hsum hρ)

/-- Any feasible minimizer of `augChebObj` with `lam ≥ 0` and `0 < ρ` is Pareto optimal (no
convexity needed). -/
theorem isParetoOptimal_of_isMinOn_augChebObj {P : MOMIPProblem} (hk : 0 < P.k)
    {lam yStar : Fin P.k → ℝ} (hlam : ∀ l, 0 ≤ lam l) {ρ : ℝ} (hρ : 0 < ρ)
    {xStar : Fin (P.n₁ + P.n₂) → ℝ} (hxStar : xStar ∈ P.feasibleSet)
    (hmin : IsMinOn (P.augChebObj lam yStar ρ) P.feasibleSet xStar) :
    P.IsParetoOptimal xStar :=
  isParetoOptimal_iff_no_dominates.mpr ⟨hxStar, fun _ hx hdom ↦
    not_lt_of_ge (hmin hx) (augChebObj_lt_of_dominates hk hlam hρ hdom)⟩

/-- **Geoffrion proper efficiency sufficiency (Equation (2) “if” direction)**: any feasible
minimizer `x*` of `P.augChebObj lam yStar ρ` with `lam ≥ 0` and `0 < ρ` is Geoffrion properly
efficient on `P.feasibleSet` for `P.negOutcome` (with no convexity hypothesis). -/
theorem isGeoffrionProperlyEfficient_of_isMinOn_augChebObj {P : MOMIPProblem} (hk : 0 < P.k)
    {lam yStar : Fin P.k → ℝ} (hlam : ∀ l, 0 ≤ lam l) {ρ : ℝ} (hρ : 0 < ρ)
    {xStar : Fin (P.n₁ + P.n₂) → ℝ} (hxStar : xStar ∈ P.feasibleSet)
    (hmin : IsMinOn (P.augChebObj lam yStar ρ) P.feasibleSet xStar) :
    IsGeoffrionProperlyEfficient P.feasibleSet P.negOutcome xStar := by
  let _ : Nonempty (Fin P.k) := ⟨⟨0, hk⟩⟩
  have hpo : P.IsParetoOptimal xStar :=
    isParetoOptimal_of_isMinOn_augChebObj hk hlam hρ hxStar hmin
  refine ⟨isParetoOptimal_iff_isEfficient.mp hpo, ?_⟩
  let lamMax : ℝ :=
    Finset.univ.sup' Finset.univ_nonempty lam
  let M : ℝ := (lamMax + ρ * (P.k : ℝ)) / ρ
  have hlamMax_nn : 0 ≤ lamMax :=
    (hlam ⟨0, hk⟩).trans (Finset.le_sup' lam (Finset.mem_univ ⟨0, hk⟩))
  have hk_pos : (0 : ℝ) < P.k := Nat.cast_pos.mpr hk
  have hM_pos : 0 < M := div_pos (by positivity) hρ
  refine ⟨M, hM_pos, fun x hx i hi ↦ ?_⟩
  simp only [negOutcome_apply, neg_lt_neg_iff] at hi
  have hnot : ¬ (∀ l, P.f l xStar ≤ P.f l x) := by
    intro hall
    have heq := hpo.2 x hx hall
    have hieq := congrFun heq i
    simp only [outcome_apply] at hieq
    linarith
  have hex_dec : ∃ l : Fin P.k, P.f l x < P.f l xStar := by
    by_contra hall
    push Not at hall
    exact hnot hall
  let D : Finset (Fin P.k) := Finset.univ.filter fun l ↦ P.f l x < P.f l xStar
  have hD_ne : D.Nonempty := by
    obtain ⟨l, hl⟩ := hex_dec
    exact ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl⟩⟩
  obtain ⟨j, hjD, hjmax⟩ := Finset.exists_max_image D (fun l ↦ P.f l xStar - P.f l x) hD_ne
  have hj_lt : P.f j x < P.f j xStar := (Finset.mem_filter.mp hjD).2
  let Δ : ℝ := P.f j xStar - P.f j x
  have hΔ_pos : 0 < Δ := sub_pos.mpr hj_lt
  refine ⟨j, by simpa only [negOutcome_apply, neg_lt_neg_iff] using hj_lt, ?_⟩
  have hobj_le : P.augChebObj lam yStar ρ xStar ≤ P.augChebObj lam yStar ρ x := hmin hx
  rw [augChebObj_apply hk, augChebObj_apply hk] at hobj_le
  let M₀ : ℝ :=
    Finset.univ.sup' Finset.univ_nonempty (fun l ↦ lam l * (yStar l - P.f l xStar))
  let M₁ : ℝ :=
    Finset.univ.sup' Finset.univ_nonempty (fun l ↦ lam l * (yStar l - P.f l x))
  have hM_diff : M₁ - M₀ ≤ lamMax * Δ := by
    rw [sub_le_iff_le_add]
    dsimp [M₁]
    rw [Finset.sup'_le_iff]
    intro l _
    have hlM₀ : lam l * (yStar l - P.f l xStar) ≤ M₀ :=
      Finset.le_sup' (fun r ↦ lam r * (yStar r - P.f r xStar)) (Finset.mem_univ l)
    have hl_diff : lam l * (P.f l xStar - P.f l x) ≤ lamMax * Δ := by
      by_cases hlD : l ∈ D
      · exact mul_le_mul (Finset.le_sup' lam (Finset.mem_univ l)) (hjmax l hlD)
          (sub_nonneg.mpr (Finset.mem_filter.mp hlD).2.le) hlamMax_nn
      · have hle_l : P.f l xStar ≤ P.f l x := by
          simpa [D] using hlD
        have hnonpos : lam l * (P.f l xStar - P.f l x) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (hlam l) (sub_nonpos.mpr hle_l)
        exact hnonpos.trans (mul_nonneg hlamMax_nn hΔ_pos.le)
    linarith
  have hi_notD : i ∉ D := by
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    exact hi.le
  have hsum_split :
      ∑ l : Fin P.k, (P.f l xStar - P.f l x) =
        ∑ l ∈ D, (P.f l xStar - P.f l x) + ∑ l ∈ Dᶜ, (P.f l xStar - P.f l x) :=
    (Finset.sum_add_sum_compl D _).symm
  have hD_sum : ∑ l ∈ D, (P.f l xStar - P.f l x) ≤ (P.k : ℝ) * Δ := by
    calc ∑ l ∈ D, (P.f l xStar - P.f l x)
        ≤ ∑ _l ∈ D, Δ := Finset.sum_le_sum fun l hl ↦ hjmax l hl
      _ = (D.card : ℝ) * Δ := by simp [nsmul_eq_mul]
      _ ≤ (P.k : ℝ) * Δ := by
          gcongr
          exact_mod_cast (Finset.card_le_univ D).trans_eq (Fintype.card_fin P.k)
  have hDc_sum : ∑ l ∈ Dᶜ, (P.f l xStar - P.f l x) ≤ P.f i xStar - P.f i x := by
    have hneg : -(P.f i xStar - P.f i x) ≤ ∑ l ∈ Dᶜ, -(P.f l xStar - P.f l x) := by
      refine Finset.single_le_sum (f := fun l ↦ -(P.f l xStar - P.f l x)) (fun l hl ↦ ?_)
        (Finset.mem_compl.mpr hi_notD)
      have hl_le : P.f l xStar ≤ P.f l x := by
        simpa [D] using Finset.mem_compl.mp hl
      linarith
    rw [Finset.sum_neg_distrib] at hneg
    linarith
  have hsum_diff :
      ∑ l : Fin P.k, (yStar l - P.f l x) - ∑ l : Fin P.k, (yStar l - P.f l xStar) =
        ∑ l : Fin P.k, (P.f l xStar - P.f l x) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  have hobj_sub : 0 ≤ (M₁ - M₀) + ρ * (∑ l : Fin P.k, (yStar l - P.f l x) -
      ∑ l : Fin P.k, (yStar l - P.f l xStar)) := by
    have h0 : (M₀ + ρ * ∑ l : Fin P.k, (yStar l - P.f l xStar)) ≤
        (M₁ + ρ * ∑ l : Fin P.k, (yStar l - P.f l x)) := hobj_le
    linarith
  have hineq :
      0 ≤ (M₁ - M₀) + ρ * ∑ l : Fin P.k, (P.f l xStar - P.f l x) := by
    rw [← hsum_diff]
    exact hobj_sub
  have hbound :
      ρ * (P.f i x - P.f i xStar) ≤ (lamMax + ρ * (P.k : ℝ)) * Δ := by
    have h1 : ∑ l : Fin P.k, (P.f l xStar - P.f l x) ≤ (P.k : ℝ) * Δ - (P.f i x - P.f i xStar) := by
      linarith [hsum_split, hD_sum, hDc_sum]
    have h2 : ρ * ∑ l : Fin P.k, (P.f l xStar - P.f l x) ≤
        ρ * ((P.k : ℝ) * Δ - (P.f i x - P.f i xStar)) :=
      mul_le_mul_of_nonneg_left h1 hρ.le
    linarith
  simp only [negOutcome_apply, sub_neg_eq_add, neg_add_eq_sub]
  change P.f i x - P.f i xStar ≤ M * Δ
  rw [show M * Δ = ((lamMax + ρ * (P.k : ℝ)) * Δ) / ρ by dsimp [M]; ring, le_div_iff₀ hρ]
  linarith

/-- **Geoffrion proper efficiency necessity (Equation (2) “only if” direction)**: if `x*` is
Geoffrion properly efficient for `P.negOutcome` on `P.feasibleSet` and `y*` strictly dominates
every feasible outcome (`∀ x ∈ X₀, ∀ l, f_l(x) < y*_l`), then there exist strictly positive
simplex weights `lam` (`∀ l, 0 < lam l` and `∑ l, lam l = 1`) and a threshold `ρ₀ > 0` such that
for all `0 < ρ ≤ ρ₀`, `x*` minimizes `P.augChebObj lam yStar ρ` on `P.feasibleSet`. -/
theorem exists_pos_weights_sum_one_isMinOn_augChebObj_of_isGeoffrionProperlyEfficient
    {P : MOMIPProblem} (hk : 0 < P.k) {yStar : Fin P.k → ℝ} {xStar : Fin (P.n₁ + P.n₂) → ℝ}
    (hG : IsGeoffrionProperlyEfficient P.feasibleSet P.negOutcome xStar)
    (hy : ∀ x ∈ P.feasibleSet, ∀ l : Fin P.k, P.f l x < yStar l) :
    ∃ lam : Fin P.k → ℝ, (∀ l, 0 < lam l) ∧ ∑ l, lam l = 1 ∧
      ∃ ρ₀ > 0, ∀ ρ, 0 < ρ → ρ ≤ ρ₀ →
        IsMinOn (P.augChebObj lam yStar ρ) P.feasibleSet xStar := by
  let _ : Nonempty (Fin P.k) := ⟨⟨0, hk⟩⟩
  obtain ⟨hEff, M, hM, htrade⟩ := hG
  have hxStar : xStar ∈ P.feasibleSet := hEff.mem
  let w : Fin P.k → ℝ := fun l ↦ (yStar l - P.f l xStar)⁻¹
  have hw_pos : ∀ l, 0 < w l := fun l ↦ inv_pos.mpr (sub_pos.mpr (hy xStar hxStar l))
  let W : ℝ := ∑ l, w l
  have hW_pos : 0 < W := Finset.sum_pos (fun l _ ↦ hw_pos l) Finset.univ_nonempty
  let lam : Fin P.k → ℝ := fun l ↦ w l / W
  have hlam_pos : ∀ l, 0 < lam l := fun l ↦ div_pos (hw_pos l) hW_pos
  have hlam_sum : ∑ l, lam l = 1 := by
    dsimp [lam]
    rw [← Finset.sum_div, div_self hW_pos.ne']
  let lamMin : ℝ := Finset.univ.inf' Finset.univ_nonempty lam
  have hlamMin_pos : 0 < lamMin :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun l _ ↦ hlam_pos l
  let ρ₀ : ℝ := lamMin / (M * (P.k : ℝ))
  have hk_pos : (0 : ℝ) < P.k := Nat.cast_pos.mpr hk
  have hρ₀_pos : 0 < ρ₀ := div_pos hlamMin_pos (mul_pos hM hk_pos)
  refine ⟨lam, hlam_pos, hlam_sum, ρ₀, hρ₀_pos, fun ρ hρ hρ_le x hx ↦ ?_⟩
  change P.augChebObj lam yStar ρ xStar ≤ P.augChebObj lam yStar ρ x
  rw [augChebObj_apply hk, augChebObj_apply hk]
  have hM₀ :
      Finset.univ.sup' Finset.univ_nonempty (fun l ↦ lam l * (yStar l - P.f l xStar)) =
        W⁻¹ := by
    have heq : ∀ l : Fin P.k, lam l * (yStar l - P.f l xStar) = W⁻¹ := fun l ↦ by
      have hpos : yStar l - P.f l xStar ≠ 0 := (sub_pos.mpr (hy xStar hxStar l)).ne'
      dsimp [lam, w]
      field_simp [hpos, hW_pos.ne']
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro l _
      rw [heq l]
    · rw [← heq ⟨0, hk⟩]
      exact Finset.le_sup' (fun l ↦ lam l * (yStar l - P.f l xStar)) (Finset.mem_univ ⟨0, hk⟩)
  by_cases himp : ∃ i : Fin P.k, P.f i xStar < P.f i x
  · let I : Finset (Fin P.k) := Finset.univ.filter fun l ↦ P.f l xStar < P.f l x
    have hI_ne : I.Nonempty := by
      obtain ⟨i, hi⟩ := himp
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    obtain ⟨i₀, hi₀I, hi₀max⟩ := Finset.exists_max_image I (fun l ↦ P.f l x - P.f l xStar) hI_ne
    have hi₀_lt : P.f i₀ xStar < P.f i₀ x := (Finset.mem_filter.mp hi₀I).2
    let δ : ℝ := P.f i₀ x - P.f i₀ xStar
    have hδ_pos : 0 < δ := sub_pos.mpr hi₀_lt
    have hi₀_neg : P.negOutcome x i₀ < P.negOutcome xStar i₀ := by
      simpa only [negOutcome_apply, neg_lt_neg_iff] using hi₀_lt
    obtain ⟨j, hj_neg, hratio⟩ := htrade x hx i₀ hi₀_neg
    simp only [negOutcome_apply, neg_lt_neg_iff, sub_neg_eq_add, neg_add_eq_sub] at hj_neg hratio
    have hj_pos_diff : δ / M ≤ P.f j xStar - P.f j x := (div_le_iff₀' hM).mpr hratio
    have hj_cheb :
        lamMin * (δ / M) ≤ lam j * (yStar j - P.f j x) - W⁻¹ := by
      have hj_eq : lam j * (yStar j - P.f j xStar) = W⁻¹ := by
        have hpos : yStar j - P.f j xStar ≠ 0 := (sub_pos.mpr (hy xStar hxStar j)).ne'
        dsimp [lam, w]
        field_simp [hpos, hW_pos.ne']
      have hlam_j : lamMin ≤ lam j := Finset.inf'_le lam (Finset.mem_univ j)
      have h1 : lamMin * (δ / M) ≤ lam j * (P.f j xStar - P.f j x) :=
        mul_le_mul hlam_j hj_pos_diff (div_nonneg hδ_pos.le hM.le) (hlam_pos j).le
      linarith
    have hM_ge :
        lamMin * (δ / M) ≤
          Finset.univ.sup' Finset.univ_nonempty (fun l ↦ lam l * (yStar l - P.f l x)) - W⁻¹ := by
      have hle := Finset.le_sup' (fun l : Fin P.k ↦ lam l * (yStar l - P.f l x)) (Finset.mem_univ j)
      linarith
    have hsum_lower :
        -(P.k : ℝ) * δ ≤ ∑ l : Fin P.k, (P.f l xStar - P.f l x) := by
      have hterm : ∀ l : Fin P.k, -δ ≤ P.f l xStar - P.f l x := fun l ↦ by
        by_cases hl : l ∈ I
        · have hle := hi₀max l hl
          linarith
        · have hle : P.f l x ≤ P.f l xStar := by
            simpa [I] using hl
          linarith
      calc -(P.k : ℝ) * δ = ∑ _l : Fin P.k, (-δ) := by simp [nsmul_eq_mul]
        _ ≤ ∑ l : Fin P.k, (P.f l xStar - P.f l x) := Finset.sum_le_sum fun l _ ↦ hterm l
    have hsum_diff :
        ∑ l : Fin P.k, (yStar l - P.f l x) - ∑ l : Fin P.k, (yStar l - P.f l xStar) =
          ∑ l : Fin P.k, (P.f l xStar - P.f l x) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    have hρ_bound : ρ * ((P.k : ℝ) * δ) ≤ lamMin * (δ / M) := by
      have h1 : ρ * (M * (P.k : ℝ)) ≤ lamMin := (le_div_iff₀ (mul_pos hM hk_pos)).mp hρ_le
      calc ρ * ((P.k : ℝ) * δ) = (ρ * (M * (P.k : ℝ))) * (δ / M) := by
            field_simp [hM.ne']
        _ ≤ lamMin * (δ / M) := mul_le_mul_of_nonneg_right h1 (div_nonneg hδ_pos.le hM.le)
    rw [hM₀]
    nlinarith [hM_ge, hsum_lower, hsum_diff, hρ_bound, hρ.le]
  · push Not at himp
    have hM_ge :
        Finset.univ.sup' Finset.univ_nonempty (fun l ↦ lam l * (yStar l - P.f l xStar)) ≤
          Finset.univ.sup' Finset.univ_nonempty (fun l ↦ lam l * (yStar l - P.f l x)) := by
      rw [Finset.sup'_le_iff]
      intro l _
      have h1 : lam l * (yStar l - P.f l xStar) ≤ lam l * (yStar l - P.f l x) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_left (himp l) _) (hlam_pos l).le
      exact h1.trans (Finset.le_sup' (fun r ↦ lam r * (yStar r - P.f r x)) (Finset.mem_univ l))
    have hsum_ge :
        ∑ l : Fin P.k, (yStar l - P.f l xStar) ≤ ∑ l : Fin P.k, (yStar l - P.f l x) :=
      Finset.sum_le_sum fun l _ ↦ sub_le_sub_left (himp l) _
    exact add_le_add hM_ge (mul_le_mul_of_nonneg_left hsum_ge hρ.le)

/-- **Equivalence characterization of Geoffrion proper efficiency (Equation (2))**: when
`y*` strictly dominates all feasible outcomes, `x* ∈ X₀` is Geoffrion properly efficient if and
only if there exist strictly positive simplex weights `lam` and `ρ > 0` such that `x*` minimizes
`P.augChebObj lam yStar ρ` on `X₀`. -/
theorem isGeoffrionProperlyEfficient_iff_exists_isMinOn_augChebObj {P : MOMIPProblem}
    (hk : 0 < P.k) {yStar : Fin P.k → ℝ} {xStar : Fin (P.n₁ + P.n₂) → ℝ}
    (hy : ∀ x ∈ P.feasibleSet, ∀ l : Fin P.k, P.f l x < yStar l) :
    IsGeoffrionProperlyEfficient P.feasibleSet P.negOutcome xStar ↔
      xStar ∈ P.feasibleSet ∧
        ∃ (lam : Fin P.k → ℝ) (ρ : ℝ), (∀ l, 0 < lam l) ∧ ∑ l, lam l = 1 ∧ 0 < ρ ∧
          IsMinOn (P.augChebObj lam yStar ρ) P.feasibleSet xStar := by
  constructor
  · intro hG
    obtain ⟨lam, hlam_pos, hlam_sum, ρ₀, hρ₀_pos, hmin⟩ :=
      exists_pos_weights_sum_one_isMinOn_augChebObj_of_isGeoffrionProperlyEfficient hk hG hy
    exact ⟨hG.mem, lam, ρ₀, hlam_pos, hlam_sum, hρ₀_pos, hmin ρ₀ hρ₀_pos le_rfl⟩
  · rintro ⟨hxStar, lam, ρ, hlam_pos, -, hρ_pos, hmin⟩
    exact isGeoffrionProperlyEfficient_of_isMinOn_augChebObj hk
      (fun l ↦ (hlam_pos l).le) hρ_pos hxStar hmin

/-! ### Linearized Chebyshev formulation (Equation (3)) -/

/-- Feasible set of the linearized Chebyshev scalarization (Equation (3)): pairs `(x, s)` with
`x ∈ X₀` and `λ_l (y*_l - f_l(x)) + ρ ∑_j (y*_j - f_j(x)) ≤ s` for all `l`. -/
def linearizedFeasible (P : MOMIPProblem) (lam yStar : Fin P.k → ℝ) (ρ : ℝ) :
    Set ((Fin (P.n₁ + P.n₂) → ℝ) × ℝ) :=
  {p | p.1 ∈ P.feasibleSet ∧
    ∀ l : Fin P.k,
      lam l * (yStar l - P.f l p.1) + ρ * ∑ j : Fin P.k, (yStar j - P.f j p.1) ≤ p.2}

/-- Definitional equality for `MOMIPProblem.linearizedFeasible`. -/
theorem linearizedFeasible_def (P : MOMIPProblem) (lam yStar : Fin P.k → ℝ) (ρ : ℝ) :
    P.linearizedFeasible lam yStar ρ =
      {p | p.1 ∈ P.feasibleSet ∧
        ∀ l : Fin P.k,
          lam l * (yStar l - P.f l p.1) + ρ * ∑ j : Fin P.k, (yStar j - P.f j p.1) ≤ p.2} := rfl

/-- Characterization of `MOMIPProblem.linearizedFeasible` via `augChebObj` when `0 < P.k`. -/
@[simp, grind =]
theorem mem_linearizedFeasible_iff {P : MOMIPProblem} (hk : 0 < P.k) {lam yStar : Fin P.k → ℝ}
    {ρ : ℝ} {p : (Fin (P.n₁ + P.n₂) → ℝ) × ℝ} :
    p ∈ P.linearizedFeasible lam yStar ρ ↔
      p.1 ∈ P.feasibleSet ∧ P.augChebObj lam yStar ρ p.1 ≤ p.2 := by
  simp only [linearizedFeasible_def, Set.mem_ofPred_eq, augChebObj_le_iff hk]

/-- **Equivalence between Equation (2) and Equation (3)**: `x*` minimizes `augChebObj`
on `X₀` if and only if `(x*, augChebObj ... x*)` minimizes `s` on `linearizedFeasible`, and
conversely any minimizer `(x*, s*)` of `linearizedFeasible` satisfies `s* = augChebObj ... x*` and
`x*` minimizes `augChebObj` on `X₀`. -/
theorem isMinOn_augChebObj_iff_isMinOn_linearized {P : MOMIPProblem} (hk : 0 < P.k)
    {lam yStar : Fin P.k → ℝ} {ρ : ℝ} {xStar : Fin (P.n₁ + P.n₂) → ℝ} :
    IsMinOn (P.augChebObj lam yStar ρ) P.feasibleSet xStar ↔
      IsMinOn Prod.snd (P.linearizedFeasible lam yStar ρ)
        (xStar, P.augChebObj lam yStar ρ xStar) := by
  constructor
  · intro hmin p hp
    obtain ⟨hx, hle⟩ := (mem_linearizedFeasible_iff hk).mp hp
    exact (hmin hx).trans hle
  · intro hmin x hx
    have hp : (x, P.augChebObj lam yStar ρ x) ∈ P.linearizedFeasible lam yStar ρ :=
      (mem_linearizedFeasible_iff hk).mpr ⟨hx, le_rfl⟩
    exact hmin hp

/-- Any minimizer `(x*, s*)` of the linearized problem (Equation (3)) achieves
`s* = P.augChebObj lam yStar ρ x*` and solves Equation (2). -/
theorem isMinOn_augChebObj_of_isMinOn_linearized {P : MOMIPProblem} (hk : 0 < P.k)
    {lam yStar : Fin P.k → ℝ} {ρ : ℝ} {xStar : Fin (P.n₁ + P.n₂) → ℝ} {sStar : ℝ}
    (hp : (xStar, sStar) ∈ P.linearizedFeasible lam yStar ρ)
    (hmin : IsMinOn Prod.snd (P.linearizedFeasible lam yStar ρ) (xStar, sStar)) :
    sStar = P.augChebObj lam yStar ρ xStar ∧
      IsMinOn (P.augChebObj lam yStar ρ) P.feasibleSet xStar := by
  obtain ⟨hxStar, hle⟩ := (mem_linearizedFeasible_iff hk).mp hp
  have hp0 : (xStar, P.augChebObj lam yStar ρ xStar) ∈ P.linearizedFeasible lam yStar ρ :=
    (mem_linearizedFeasible_iff hk).mpr ⟨hxStar, le_rfl⟩
  have hge : sStar ≤ P.augChebObj lam yStar ρ xStar := hmin hp0
  have heq : sStar = P.augChebObj lam yStar ρ xStar := le_antisymm hge hle
  refine ⟨heq, (isMinOn_augChebObj_iff_isMinOn_linearized hk).mpr ?_⟩
  simpa only [heq] using hmin

end MOMIPProblem

end Papers.arxiv_2401_00292
