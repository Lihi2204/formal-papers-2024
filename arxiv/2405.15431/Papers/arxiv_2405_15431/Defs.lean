module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jannis Kurtz, Ş. İlker Birbil, Dick den
   Hertog, "Counterfactual Explanations for Linear Optimization", arXiv:2405.15431 (v1),
   https://arxiv.org/abs/2405.15431. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.LinearProgramming.StrongDuality
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Order.Compact

/-!
# Counterfactual Explanations for Linear Optimization: Core Definitions and Relations

Core definitions, feasible-set formulations, structural inclusions, and Section 2 propositions for
weak, strong, and relative counterfactual explanations (CEs) of inequality-form linear programs
$\min \{c^\top x : A x \ge b,\; x \ge 0\}$ (`arXiv:2405.15431v1`).

## Main declarations

- `Papers.arxiv_2405_15431.IsWeakCE`, `Papers.arxiv_2405_15431.IsStrongCE`,
  `Papers.arxiv_2405_15431.IsNonemptyStrongCE`, `Papers.arxiv_2405_15431.IsRelativeCE`:
  weak, literal strong, nonempty-optimal-set strong, and relative counterfactual explanations.
- `Papers.arxiv_2405_15431.wcepFeasible`, `Papers.arxiv_2405_15431.wcepDualFeasible`,
  `Papers.arxiv_2405_15431.scepDualFeasible`, `Papers.arxiv_2405_15431.rcepFeasible`,
  `Papers.arxiv_2405_15431.rcepTransformedFeasible`: feasible regions of `WCEP`, `WCEP'`,
  `SCEP'`, `RCEP`, and the columnwise linearized `RCEP` reformulation.
- `Papers.arxiv_2405_15431.ColumnwiseParamSpace`,
  `Papers.arxiv_2405_15431.IsSeparableDist`: structural assumptions on mutable parameter
  spaces and separable parameter distances.
- `Papers.arxiv_2405_15431.weakCE_primalOptimal_restricted`,
  `Papers.arxiv_2405_15431.weakCE_sInf_eq_sInf_inter`,
  `Papers.arxiv_2405_15431.isWeakCE_of_restricted_optimal_eq`,
  `Papers.arxiv_2405_15431.IsNonemptyStrongCE.to_isWeakCE`,
  `Papers.arxiv_2405_15431.isStrongCE_of_isWeakCE_subsingleton`,
  `Papers.arxiv_2405_15431.isWeakCE_of_isRelativeCE_one`,
  `Papers.arxiv_2405_15431.exists_isRelativeCE_of_isWeakCE_of_pos`,
  `Papers.arxiv_2405_15431.isNonemptyStrongCE_univ_iff_isWeakCE`,
  `Papers.arxiv_2405_15431.isWeakCE_zero_univ_iff_exists_feasible`:
  structural propositions linking weak, strong, and relative CEs and feasibility analysis.
- `Papers.arxiv_2405_15431.exists_isStrongCE_not_isWeakCE`,
  `Papers.arxiv_2405_15431.exists_isWeakCE_not_exists_isRelativeCE_of_zero_optVal`:
  compiling counterexamples documenting the nonempty-optimal-set and strictly-positive present
  objective hypotheses.

## Source correspondence

Compiled source `paper_main.tex` (`arXiv:2405.15431v1`, Section 2):
- `\eqref{eq:LP}`, `\eqref{eq:presentProblem}`: inequality-form LP represented via
  `LinearProgramming.IsIneqPrimalFeasible` and `LinearProgramming.IsIneqPrimalOptimal`.
- Weak CE definition and `\label{prop:weak_CEs}` (lines 254–277): `IsWeakCE`,
  `weakCE_primalOptimal_restricted`, `weakCE_sInf_eq_sInf_inter`.
- Strong CE definition and Proposition (lines 313–327): `IsStrongCE`, `IsNonemptyStrongCE`,
  `IsNonemptyStrongCE.to_isWeakCE`, `isStrongCE_of_isWeakCE_subsingleton`,
  `exists_isStrongCE_not_isWeakCE`.
- Relative CE definition and Proposition (lines 338–353): `IsRelativeCE`,
  `isWeakCE_of_isRelativeCE_one`, `exists_isRelativeCE_of_isWeakCE_of_pos`,
  `exists_isWeakCE_not_exists_isRelativeCE_of_zero_optVal`.
- Section 2.4 Feasibility analysis (lines 363–365): `isNonemptyStrongCE_univ_iff_isWeakCE`,
  `isWeakCE_zero_univ_iff_exists_feasible`.
- `\eqref{eq:WCEP}`, `\eqref{eq:weak_reformulation_objective}`–
  `\eqref{eq:weak_greater_zero_variables}`, `SCEP'` (`\label{thm:SCEP}`),
  `\eqref{eq:bilinear_relative_CE_formulation}`, `\label{ass:H_columnwise}`,
  `\label{ass:delta_separable}`, `\eqref{eq:linearization_relative_CE}`:
  `wcepFeasible`, `wcepDualFeasible`, `scepDualFeasible`, `rcepFeasible`, `ColumnwiseParamSpace`,
  `IsSeparableDist`, `rcepTransformedFeasible`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2405_15431

/-! ### Core counterfactual explanation predicates -/

section CoreDefs

variable {m n : Type*} [Fintype n]

/-- A point `(c, A, b)` in the mutable parameter space `H` is a *weak counterfactual explanation*
for the favored solution space `D` if the inequality-form linear program
`min {c ⬝ᵥ x | A *ᵥ x ≥ b, x ≥ 0}` admits at least one optimal solution `x ∈ D`. -/
def IsWeakCE (H : Set ((n → ℝ) × Matrix m n ℝ × (m → ℝ))) (D : Set (n → ℝ))
    (c : n → ℝ) (A : Matrix m n ℝ) (b : m → ℝ) : Prop :=
  (c, A, b) ∈ H ∧ ∃ x : n → ℝ, LinearProgramming.IsIneqPrimalOptimal A b c x ∧ x ∈ D

/-- Definitional unfolding of `IsWeakCE`. -/
theorem isWeakCE_def (H : Set ((n → ℝ) × Matrix m n ℝ × (m → ℝ))) (D : Set (n → ℝ))
    (c : n → ℝ) (A : Matrix m n ℝ) (b : m → ℝ) :
    IsWeakCE H D c A b =
      ((c, A, b) ∈ H ∧
        ∃ x : n → ℝ, LinearProgramming.IsIneqPrimalOptimal A b c x ∧ x ∈ D) :=
  (rfl)

@[simp, grind =]
theorem isWeakCE_iff {H : Set ((n → ℝ) × Matrix m n ℝ × (m → ℝ))} {D : Set (n → ℝ)}
    {c : n → ℝ} {A : Matrix m n ℝ} {b : m → ℝ} :
    IsWeakCE H D c A b ↔
      (c, A, b) ∈ H ∧ ∃ x : n → ℝ, LinearProgramming.IsIneqPrimalOptimal A b c x ∧ x ∈ D :=
  (Iff.rfl)

/-- Literal strong counterfactual explanation condition `(c, A, b) ∈ H` with all optimal solutions
of `min {c ⬝ᵥ x | A *ᵥ x ≥ b, x ≥ 0}` contained in `D` (`X* ⊆ D`). -/
def IsStrongCE (H : Set ((n → ℝ) × Matrix m n ℝ × (m → ℝ))) (D : Set (n → ℝ))
    (c : n → ℝ) (A : Matrix m n ℝ) (b : m → ℝ) : Prop :=
  (c, A, b) ∈ H ∧ ∀ x : n → ℝ, LinearProgramming.IsIneqPrimalOptimal A b c x → x ∈ D

/-- Definitional unfolding of `IsStrongCE`. -/
theorem isStrongCE_def (H : Set ((n → ℝ) × Matrix m n ℝ × (m → ℝ))) (D : Set (n → ℝ))
    (c : n → ℝ) (A : Matrix m n ℝ) (b : m → ℝ) :
    IsStrongCE H D c A b =
      ((c, A, b) ∈ H ∧ ∀ x : n → ℝ, LinearProgramming.IsIneqPrimalOptimal A b c x → x ∈ D) :=
  (rfl)

@[simp, grind =]
theorem isStrongCE_iff {H : Set ((n → ℝ) × Matrix m n ℝ × (m → ℝ))} {D : Set (n → ℝ)}
    {c : n → ℝ} {A : Matrix m n ℝ} {b : m → ℝ} :
    IsStrongCE H D c A b ↔
      (c, A, b) ∈ H ∧ ∀ x : n → ℝ, LinearProgramming.IsIneqPrimalOptimal A b c x → x ∈ D :=
  (Iff.rfl)

/-- Nonempty-optimal-set strong counterfactual explanation: `(c, A, b) ∈ H`, the optimal solution
set of `min {c ⬝ᵥ x | A *ᵥ x ≥ b, x ≥ 0}` is nonempty, and every optimal solution lies in `D`. -/
def IsNonemptyStrongCE (H : Set ((n → ℝ) × Matrix m n ℝ × (m → ℝ))) (D : Set (n → ℝ))
    (c : n → ℝ) (A : Matrix m n ℝ) (b : m → ℝ) : Prop :=
  (c, A, b) ∈ H ∧
    (∃ x : n → ℝ, LinearProgramming.IsIneqPrimalOptimal A b c x) ∧
    ∀ x : n → ℝ, LinearProgramming.IsIneqPrimalOptimal A b c x → x ∈ D

/-- Definitional unfolding of `IsNonemptyStrongCE`. -/
theorem isNonemptyStrongCE_def (H : Set ((n → ℝ) × Matrix m n ℝ × (m → ℝ))) (D : Set (n → ℝ))
    (c : n → ℝ) (A : Matrix m n ℝ) (b : m → ℝ) :
    IsNonemptyStrongCE H D c A b =
      ((c, A, b) ∈ H ∧
        (∃ x : n → ℝ, LinearProgramming.IsIneqPrimalOptimal A b c x) ∧
        ∀ x : n → ℝ, LinearProgramming.IsIneqPrimalOptimal A b c x → x ∈ D) :=
  (rfl)

@[simp, grind =]
theorem isNonemptyStrongCE_iff {H : Set ((n → ℝ) × Matrix m n ℝ × (m → ℝ))} {D : Set (n → ℝ)}
    {c : n → ℝ} {A : Matrix m n ℝ} {b : m → ℝ} :
    IsNonemptyStrongCE H D c A b ↔
      (c, A, b) ∈ H ∧
        (∃ x : n → ℝ, LinearProgramming.IsIneqPrimalOptimal A b c x) ∧
        ∀ x : n → ℝ, LinearProgramming.IsIneqPrimalOptimal A b c x → x ∈ D :=
  (Iff.rfl)

/-- A point `(c, A, b) ∈ H` is a *relative counterfactual explanation* with factor `α` relative
to the present objective value `cHat ⬝ᵥ xHat` if there exists `x ∈ D` with `A *ᵥ x ≥ b`,
`x ≥ 0`, and `c ⬝ᵥ x ≤ α * (cHat ⬝ᵥ xHat)`. -/
def IsRelativeCE (H : Set ((n → ℝ) × Matrix m n ℝ × (m → ℝ))) (D : Set (n → ℝ))
    (cHat xHat : n → ℝ) (α : ℝ) (c : n → ℝ) (A : Matrix m n ℝ) (b : m → ℝ) : Prop :=
  (c, A, b) ∈ H ∧
    ∃ x : n → ℝ, LinearProgramming.IsIneqPrimalFeasible A b x ∧
      c ⬝ᵥ x ≤ α * (cHat ⬝ᵥ xHat) ∧ x ∈ D

/-- Definitional unfolding of `IsRelativeCE`. -/
theorem isRelativeCE_def (H : Set ((n → ℝ) × Matrix m n ℝ × (m → ℝ))) (D : Set (n → ℝ))
    (cHat xHat : n → ℝ) (α : ℝ) (c : n → ℝ) (A : Matrix m n ℝ) (b : m → ℝ) :
    IsRelativeCE H D cHat xHat α c A b =
      ((c, A, b) ∈ H ∧
        ∃ x : n → ℝ, LinearProgramming.IsIneqPrimalFeasible A b x ∧
          c ⬝ᵥ x ≤ α * (cHat ⬝ᵥ xHat) ∧ x ∈ D) :=
  (rfl)

@[simp, grind =]
theorem isRelativeCE_iff {H : Set ((n → ℝ) × Matrix m n ℝ × (m → ℝ))} {D : Set (n → ℝ)}
    {cHat xHat : n → ℝ} {α : ℝ} {c : n → ℝ} {A : Matrix m n ℝ} {b : m → ℝ} :
    IsRelativeCE H D cHat xHat α c A b ↔
      (c, A, b) ∈ H ∧
        ∃ x : n → ℝ, LinearProgramming.IsIneqPrimalFeasible A b x ∧
          c ⬝ᵥ x ≤ α * (cHat ⬝ᵥ xHat) ∧ x ∈ D :=
  (Iff.rfl)

end CoreDefs

/-! ### Feasible regions of optimization formulations -/

section Formulations

/-- Columnwise decomposition of a mutable parameter space `H` into independent column sets
`H_col j` for `(c_j, A_j)` and right-hand side set `H_rhs` for `b`. -/
def ColumnwiseParamSpace {m n : Type*} (H : Set ((n → ℝ) × Matrix m n ℝ × (m → ℝ)))
    (H_col : n → Set (ℝ × (m → ℝ))) (H_rhs : Set (m → ℝ)) : Prop :=
  ∀ c A b, (c, A, b) ∈ H ↔ (∀ j, (c j, fun i ↦ A i j) ∈ H_col j) ∧ b ∈ H_rhs

/-- Definitional unfolding of `ColumnwiseParamSpace`. -/
theorem columnwiseParamSpace_def {m n : Type*}
    (H : Set ((n → ℝ) × Matrix m n ℝ × (m → ℝ)))
    (H_col : n → Set (ℝ × (m → ℝ))) (H_rhs : Set (m → ℝ)) :
    ColumnwiseParamSpace H H_col H_rhs =
      (∀ c A b, (c, A, b) ∈ H ↔ (∀ j, (c j, fun i ↦ A i j) ∈ H_col j) ∧ b ∈ H_rhs) :=
  (rfl)

@[simp, grind =]
theorem columnwiseParamSpace_iff {m n : Type*}
    {H : Set ((n → ℝ) × Matrix m n ℝ × (m → ℝ))}
    {H_col : n → Set (ℝ × (m → ℝ))} {H_rhs : Set (m → ℝ)} :
    ColumnwiseParamSpace H H_col H_rhs ↔
      ∀ c A b, (c, A, b) ∈ H ↔ (∀ j, (c j, fun i ↦ A i j) ∈ H_col j) ∧ b ∈ H_rhs :=
  (Iff.rfl)

variable {m n : Type*} [Fintype n]

/-- Feasible tuples `(c, A, b, x)` of the bilevel weak counterfactual explanation problem `WCEP`.
-/
def wcepFeasible (H : Set ((n → ℝ) × Matrix m n ℝ × (m → ℝ))) (D : Set (n → ℝ))
    (c : n → ℝ) (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) : Prop :=
  (c, A, b) ∈ H ∧ LinearProgramming.IsIneqPrimalOptimal A b c x ∧ x ∈ D

/-- Definitional unfolding of `wcepFeasible`. -/
theorem wcepFeasible_def (H : Set ((n → ℝ) × Matrix m n ℝ × (m → ℝ))) (D : Set (n → ℝ))
    (c : n → ℝ) (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) :
    wcepFeasible H D c A b x =
      ((c, A, b) ∈ H ∧ LinearProgramming.IsIneqPrimalOptimal A b c x ∧ x ∈ D) :=
  (rfl)

@[simp, grind =]
theorem wcepFeasible_iff {H : Set ((n → ℝ) × Matrix m n ℝ × (m → ℝ))} {D : Set (n → ℝ)}
    {c : n → ℝ} {A : Matrix m n ℝ} {b : m → ℝ} {x : n → ℝ} :
    wcepFeasible H D c A b x ↔
      (c, A, b) ∈ H ∧ LinearProgramming.IsIneqPrimalOptimal A b c x ∧ x ∈ D :=
  (Iff.rfl)

/-- Feasible tuples `(c, A, b, x, y)` of the single-level bilinear reformulation `WCEP'`. -/
def wcepDualFeasible [Fintype m] (H : Set ((n → ℝ) × Matrix m n ℝ × (m → ℝ))) (D : Set (n → ℝ))
    (c : n → ℝ) (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) (y : m → ℝ) : Prop :=
  (c, A, b) ∈ H ∧ x ∈ D ∧ LinearProgramming.IsIneqPrimalFeasible A b x ∧
    LinearProgramming.IsIneqDualFeasible A c y ∧ c ⬝ᵥ x ≤ b ⬝ᵥ y

/-- Definitional unfolding of `wcepDualFeasible`. -/
theorem wcepDualFeasible_def [Fintype m] (H : Set ((n → ℝ) × Matrix m n ℝ × (m → ℝ)))
    (D : Set (n → ℝ)) (c : n → ℝ) (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) (y : m → ℝ) :
    wcepDualFeasible H D c A b x y =
      ((c, A, b) ∈ H ∧ x ∈ D ∧ LinearProgramming.IsIneqPrimalFeasible A b x ∧
        LinearProgramming.IsIneqDualFeasible A c y ∧ c ⬝ᵥ x ≤ b ⬝ᵥ y) :=
  (rfl)

@[simp, grind =]
theorem wcepDualFeasible_iff [Fintype m] {H : Set ((n → ℝ) × Matrix m n ℝ × (m → ℝ))}
    {D : Set (n → ℝ)} {c : n → ℝ} {A : Matrix m n ℝ} {b : m → ℝ} {x : n → ℝ} {y : m → ℝ} :
    wcepDualFeasible H D c A b x y ↔
      (c, A, b) ∈ H ∧ x ∈ D ∧ LinearProgramming.IsIneqPrimalFeasible A b x ∧
        LinearProgramming.IsIneqDualFeasible A c y ∧ c ⬝ᵥ x ≤ b ⬝ᵥ y :=
  (Iff.rfl)

/-- Feasible tuples `(c, A, b, Λ, Γ, τ)` of the dualized strong counterfactual formulation
`SCEP'` for polyhedral `D = {x ≥ 0 | W *ᵥ x ≤ h}`. -/
def scepDualFeasible [Fintype m] {q : Type*}
    (H : Set ((n → ℝ) × Matrix m n ℝ × (m → ℝ))) (W : Matrix q n ℝ) (h : q → ℝ)
    (c : n → ℝ) (A : Matrix m n ℝ) (b : m → ℝ)
    (Λ : Matrix q m ℝ) (Γ : Matrix q n ℝ) (τ : q → ℝ) : Prop :=
  (c, A, b) ∈ H ∧ (∀ i k, 0 ≤ Λ i k) ∧ (∀ i j, 0 ≤ Γ i j) ∧ (∀ i, 0 ≤ τ i) ∧
    (-(Λ *ᵥ b) + Γ *ᵥ c ≤ h) ∧
    (∀ j i, Wᵀ j i ≤ (Matrix.vecMulVec c τ - Aᵀ * Λᵀ) j i) ∧
    (∀ k i, 0 ≤ (-(Matrix.vecMulVec b τ) + A * Γᵀ) k i)

/-- Definitional unfolding of `scepDualFeasible`. -/
theorem scepDualFeasible_def [Fintype m] {q : Type*}
    (H : Set ((n → ℝ) × Matrix m n ℝ × (m → ℝ))) (W : Matrix q n ℝ) (h : q → ℝ)
    (c : n → ℝ) (A : Matrix m n ℝ) (b : m → ℝ)
    (Λ : Matrix q m ℝ) (Γ : Matrix q n ℝ) (τ : q → ℝ) :
    scepDualFeasible H W h c A b Λ Γ τ =
      ((c, A, b) ∈ H ∧ (∀ i k, 0 ≤ Λ i k) ∧ (∀ i j, 0 ≤ Γ i j) ∧ (∀ i, 0 ≤ τ i) ∧
        (-(Λ *ᵥ b) + Γ *ᵥ c ≤ h) ∧
        (∀ j i, Wᵀ j i ≤ (Matrix.vecMulVec c τ - Aᵀ * Λᵀ) j i) ∧
        (∀ k i, 0 ≤ (-(Matrix.vecMulVec b τ) + A * Γᵀ) k i)) :=
  (rfl)

@[simp, grind =]
theorem scepDualFeasible_iff [Fintype m] {q : Type*}
    {H : Set ((n → ℝ) × Matrix m n ℝ × (m → ℝ))} {W : Matrix q n ℝ} {h : q → ℝ}
    {c : n → ℝ} {A : Matrix m n ℝ} {b : m → ℝ}
    {Λ : Matrix q m ℝ} {Γ : Matrix q n ℝ} {τ : q → ℝ} :
    scepDualFeasible H W h c A b Λ Γ τ ↔
      (c, A, b) ∈ H ∧ (∀ i k, 0 ≤ Λ i k) ∧ (∀ i j, 0 ≤ Γ i j) ∧ (∀ i, 0 ≤ τ i) ∧
        (-(Λ *ᵥ b) + Γ *ᵥ c ≤ h) ∧
        (∀ j i, Wᵀ j i ≤ (Matrix.vecMulVec c τ - Aᵀ * Λᵀ) j i) ∧
        (∀ k i, 0 ≤ (-(Matrix.vecMulVec b τ) + A * Γᵀ) k i) :=
  (Iff.rfl)

/-- Feasible tuples `(c, A, b, x)` of the relative counterfactual explanation problem `RCEP`. -/
def rcepFeasible (H : Set ((n → ℝ) × Matrix m n ℝ × (m → ℝ))) (D : Set (n → ℝ))
    (cHat xHat : n → ℝ) (α : ℝ)
    (c : n → ℝ) (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) : Prop :=
  (c, A, b) ∈ H ∧ x ∈ D ∧ LinearProgramming.IsIneqPrimalFeasible A b x ∧
    c ⬝ᵥ x ≤ α * (cHat ⬝ᵥ xHat)

/-- Definitional unfolding of `rcepFeasible`. -/
theorem rcepFeasible_def (H : Set ((n → ℝ) × Matrix m n ℝ × (m → ℝ))) (D : Set (n → ℝ))
    (cHat xHat : n → ℝ) (α : ℝ)
    (c : n → ℝ) (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) :
    rcepFeasible H D cHat xHat α c A b x =
      ((c, A, b) ∈ H ∧ x ∈ D ∧ LinearProgramming.IsIneqPrimalFeasible A b x ∧
        c ⬝ᵥ x ≤ α * (cHat ⬝ᵥ xHat)) :=
  (rfl)

@[simp, grind =]
theorem rcepFeasible_iff {H : Set ((n → ℝ) × Matrix m n ℝ × (m → ℝ))} {D : Set (n → ℝ)}
    {cHat xHat : n → ℝ} {α : ℝ}
    {c : n → ℝ} {A : Matrix m n ℝ} {b : m → ℝ} {x : n → ℝ} :
    rcepFeasible H D cHat xHat α c A b x ↔
      (c, A, b) ∈ H ∧ x ∈ D ∧ LinearProgramming.IsIneqPrimalFeasible A b x ∧
        c ⬝ᵥ x ≤ α * (cHat ⬝ᵥ xHat) :=
  (Iff.rfl)

/-- Columnwise separability of a distance function `δ` around `(cHat, AHat, bHat)`. -/
def IsSeparableDist
    (δ : ((n → ℝ) × Matrix m n ℝ × (m → ℝ)) → ((n → ℝ) × Matrix m n ℝ × (m → ℝ)) → ℝ)
    (δ_col : n → (ℝ × (m → ℝ)) → (ℝ × (m → ℝ)) → ℝ)
    (δ_rhs : (m → ℝ) → (m → ℝ) → ℝ)
    (pHat : (n → ℝ) × Matrix m n ℝ × (m → ℝ)) : Prop :=
  ∀ p, δ p pHat =
    (∑ j : n, δ_col j (p.1 j, fun i ↦ p.2.1 i j) (pHat.1 j, fun i ↦ pHat.2.1 i j)) +
      δ_rhs p.2.2 pHat.2.2

/-- Definitional unfolding of `IsSeparableDist`. -/
theorem isSeparableDist_def
    (δ : ((n → ℝ) × Matrix m n ℝ × (m → ℝ)) → ((n → ℝ) × Matrix m n ℝ × (m → ℝ)) → ℝ)
    (δ_col : n → (ℝ × (m → ℝ)) → (ℝ × (m → ℝ)) → ℝ)
    (δ_rhs : (m → ℝ) → (m → ℝ) → ℝ)
    (pHat : (n → ℝ) × Matrix m n ℝ × (m → ℝ)) :
    IsSeparableDist δ δ_col δ_rhs pHat =
      (∀ p, δ p pHat =
        (∑ j : n, δ_col j (p.1 j, fun i ↦ p.2.1 i j) (pHat.1 j, fun i ↦ pHat.2.1 i j)) +
          δ_rhs p.2.2 pHat.2.2) :=
  (rfl)

@[simp, grind =]
theorem isSeparableDist_iff
    {δ : ((n → ℝ) × Matrix m n ℝ × (m → ℝ)) → ((n → ℝ) × Matrix m n ℝ × (m → ℝ)) → ℝ}
    {δ_col : n → (ℝ × (m → ℝ)) → (ℝ × (m → ℝ)) → ℝ}
    {δ_rhs : (m → ℝ) → (m → ℝ) → ℝ}
    {pHat : (n → ℝ) × Matrix m n ℝ × (m → ℝ)} :
    IsSeparableDist δ δ_col δ_rhs pHat ↔
      ∀ p, δ p pHat =
        (∑ j : n, δ_col j (p.1 j, fun i ↦ p.2.1 i j) (pHat.1 j, fun i ↦ pHat.2.1 i j)) +
          δ_rhs p.2.2 pHat.2.2 :=
  (Iff.rfl)

/-- Feasible region `P` of `RCEP` after the homogenization `w_j = c_j x_j`, `U_{ij} = a_{ij} x_j`.
-/
def rcepTransformedFeasible (H_col : n → Set (ℝ × (m → ℝ))) (H_rhs : Set (m → ℝ))
    (D : Set (n → ℝ)) (cHat xHat : n → ℝ) (α : ℝ)
    (x w : n → ℝ) (U : Matrix m n ℝ) (b : m → ℝ) : Prop :=
  (∑ j : n, w j ≤ α * (cHat ⬝ᵥ xHat)) ∧ (∀ i : m, b i ≤ ∑ j : n, U i j) ∧ x ∈ D ∧
    (∀ j : n, ∃ h ∈ H_col j, (w j, fun i ↦ U i j) = x j • h) ∧ b ∈ H_rhs ∧
    (∀ j : n, 0 ≤ x j)

/-- Definitional unfolding of `rcepTransformedFeasible`. -/
theorem rcepTransformedFeasible_def (H_col : n → Set (ℝ × (m → ℝ))) (H_rhs : Set (m → ℝ))
    (D : Set (n → ℝ)) (cHat xHat : n → ℝ) (α : ℝ)
    (x w : n → ℝ) (U : Matrix m n ℝ) (b : m → ℝ) :
    rcepTransformedFeasible H_col H_rhs D cHat xHat α x w U b =
      ((∑ j : n, w j ≤ α * (cHat ⬝ᵥ xHat)) ∧ (∀ i : m, b i ≤ ∑ j : n, U i j) ∧ x ∈ D ∧
        (∀ j : n, ∃ h ∈ H_col j, (w j, fun i ↦ U i j) = x j • h) ∧ b ∈ H_rhs ∧
        (∀ j : n, 0 ≤ x j)) :=
  (rfl)

@[simp, grind =]
theorem rcepTransformedFeasible_iff {H_col : n → Set (ℝ × (m → ℝ))} {H_rhs : Set (m → ℝ)}
    {D : Set (n → ℝ)} {cHat xHat : n → ℝ} {α : ℝ}
    {x w : n → ℝ} {U : Matrix m n ℝ} {b : m → ℝ} :
    rcepTransformedFeasible H_col H_rhs D cHat xHat α x w U b ↔
      (∑ j : n, w j ≤ α * (cHat ⬝ᵥ xHat)) ∧ (∀ i : m, b i ≤ ∑ j : n, U i j) ∧ x ∈ D ∧
        (∀ j : n, ∃ h ∈ H_col j, (w j, fun i ↦ U i j) = x j • h) ∧ b ∈ H_rhs ∧
        (∀ j : n, 0 ≤ x j) :=
  (Iff.rfl)

end Formulations

/-! ### Section 2 structural propositions -/

section Section2Props

variable {m n : Type*} [Fintype n]

/-- If `(c, A, b)` is a weak CE, any witness `x ∈ D` optimal for `(c, A, b)` minimizes `c ⬝ᵥ ·`
both on the full LP feasible set and on its intersection with `D`. -/
theorem weakCE_primalOptimal_restricted
    {H : Set ((n → ℝ) × Matrix m n ℝ × (m → ℝ))} {D : Set (n → ℝ)}
    {c : n → ℝ} {A : Matrix m n ℝ} {b : m → ℝ} (h : IsWeakCE H D c A b) :
    ∃ x : n → ℝ,
      IsLeast ((c ⬝ᵥ ·) '' {z : n → ℝ | LinearProgramming.IsIneqPrimalFeasible A b z})
        (c ⬝ᵥ x) ∧
      IsLeast ((c ⬝ᵥ ·) '' {z : n → ℝ | LinearProgramming.IsIneqPrimalFeasible A b z ∧ z ∈ D})
        (c ⬝ᵥ x) := by
  obtain ⟨_, x, hxOpt, hxD⟩ := h
  refine ⟨x, ⟨⟨x, hxOpt.isIneqPrimalFeasible, rfl⟩, ?_⟩,
    ⟨⟨x, ⟨hxOpt.isIneqPrimalFeasible, hxD⟩, rfl⟩, ?_⟩⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact hxOpt.le_dotProduct hz
  · rintro _ ⟨z, ⟨hz, _⟩, rfl⟩
    exact hxOpt.le_dotProduct hz

/-- If `(c, A, b)` is a weak CE, restricting the feasible region by `x ∈ D` does not change the
optimal objective value. -/
theorem weakCE_sInf_eq_sInf_inter
    {H : Set ((n → ℝ) × Matrix m n ℝ × (m → ℝ))} {D : Set (n → ℝ)}
    {c : n → ℝ} {A : Matrix m n ℝ} {b : m → ℝ} (h : IsWeakCE H D c A b) :
    sInf ((c ⬝ᵥ ·) '' {x : n → ℝ | LinearProgramming.IsIneqPrimalFeasible A b x}) =
      sInf ((c ⬝ᵥ ·) '' {x : n → ℝ | LinearProgramming.IsIneqPrimalFeasible A b x ∧ x ∈ D}) := by
  obtain ⟨x, hx1, hx2⟩ := weakCE_primalOptimal_restricted h
  rw [hx1.csInf_eq, hx2.csInf_eq]

/-- Feasibility test for weak CEs: if `(c, A, b) ∈ H` and the `D`-restricted LP admits an optimal
solution `x* ∈ D` whose objective value matches an optimal solution `x₀` of the unrestricted LP,
then `(c, A, b)` is a weak CE. -/
theorem isWeakCE_of_restricted_optimal_eq
    {H : Set ((n → ℝ) × Matrix m n ℝ × (m → ℝ))} {D : Set (n → ℝ)}
    {c : n → ℝ} {A : Matrix m n ℝ} {b : m → ℝ}
    (hp : (c, A, b) ∈ H) {xStar x₀ : n → ℝ}
    (hxStarFeas : LinearProgramming.IsIneqPrimalFeasible A b xStar) (hxStarD : xStar ∈ D)
    (hx₀Opt : LinearProgramming.IsIneqPrimalOptimal A b c x₀)
    (hval : c ⬝ᵥ xStar = c ⬝ᵥ x₀) :
    IsWeakCE H D c A b :=
  ⟨hp, xStar, ⟨hxStarFeas, fun _ hz ↦ hval.trans_le (hx₀Opt.le_dotProduct hz)⟩, hxStarD⟩

/-- Every nonempty-optimal-set strong CE is a weak CE. -/
theorem IsNonemptyStrongCE.to_isWeakCE
    {H : Set ((n → ℝ) × Matrix m n ℝ × (m → ℝ))} {D : Set (n → ℝ)}
    {c : n → ℝ} {A : Matrix m n ℝ} {b : m → ℝ} (h : IsNonemptyStrongCE H D c A b) :
    IsWeakCE H D c A b := by
  obtain ⟨hp, ⟨x, hxOpt⟩, hsub⟩ := h
  exact ⟨hp, x, hxOpt, hsub x hxOpt⟩

/-- Literal strong CE together with existence of an optimal solution implies weak CE. -/
theorem IsStrongCE.to_isWeakCE_of_exists_optimal
    {H : Set ((n → ℝ) × Matrix m n ℝ × (m → ℝ))} {D : Set (n → ℝ)}
    {c : n → ℝ} {A : Matrix m n ℝ} {b : m → ℝ}
    (h : IsStrongCE H D c A b)
    (hex : ∃ x : n → ℝ, LinearProgramming.IsIneqPrimalOptimal A b c x) :
    IsWeakCE H D c A b :=
  IsNonemptyStrongCE.to_isWeakCE ⟨h.1, hex, h.2⟩

/-- If `(c, A, b)` is a weak CE whose optimal solution set is a singleton (subsingleton), then
`(c, A, b)` is also a strong CE (and nonempty-optimal-set strong CE). -/
theorem isStrongCE_of_isWeakCE_subsingleton
    {H : Set ((n → ℝ) × Matrix m n ℝ × (m → ℝ))} {D : Set (n → ℝ)}
    {c : n → ℝ} {A : Matrix m n ℝ} {b : m → ℝ}
    (hweak : IsWeakCE H D c A b)
    (huniq : {x : n → ℝ | LinearProgramming.IsIneqPrimalOptimal A b c x}.Subsingleton) :
    IsNonemptyStrongCE H D c A b := by
  obtain ⟨hp, x, hxOpt, hxD⟩ := hweak
  refine ⟨hp, ⟨x, hxOpt⟩, fun y hyOpt ↦ ?_⟩
  rw [huniq hyOpt hxOpt]
  exact hxD

/-- If `α = 1` and the present parameters `(cHat, AHat, bHat)` form a relative CE relative to an
optimal present solution `xHat`, then `(cHat, AHat, bHat)` is a weak CE. -/
theorem isWeakCE_of_isRelativeCE_one
    {H : Set ((n → ℝ) × Matrix m n ℝ × (m → ℝ))} {D : Set (n → ℝ)}
    {cHat xHat : n → ℝ} {AHat : Matrix m n ℝ} {bHat : m → ℝ}
    (hxHatOpt : LinearProgramming.IsIneqPrimalOptimal AHat bHat cHat xHat)
    (hrel : IsRelativeCE H D cHat xHat 1 cHat AHat bHat) :
    IsWeakCE H D cHat AHat bHat := by
  obtain ⟨hp, x, hxFeas, hle, hxD⟩ := hrel
  rw [one_mul] at hle
  refine ⟨hp, x, ⟨hxFeas, fun z hz ↦ hle.trans (hxHatOpt.le_dotProduct hz)⟩, hxD⟩

/-- If `0 < cHat ⬝ᵥ xHat`, then every weak CE is a relative CE for some factor `α ≥ 0`. -/
theorem exists_isRelativeCE_of_isWeakCE_of_pos
    {H : Set ((n → ℝ) × Matrix m n ℝ × (m → ℝ))} {D : Set (n → ℝ)}
    {cHat xHat : n → ℝ} (hpos : 0 < cHat ⬝ᵥ xHat)
    {c : n → ℝ} {A : Matrix m n ℝ} {b : m → ℝ} (hweak : IsWeakCE H D c A b) :
    ∃ α : ℝ, 0 ≤ α ∧ IsRelativeCE H D cHat xHat α c A b := by
  obtain ⟨hp, x, hxOpt, hxD⟩ := hweak
  let α : ℝ := max 0 ((c ⬝ᵥ x) / (cHat ⬝ᵥ xHat))
  refine ⟨α, le_max_left _ _, hp, x, hxOpt.isIneqPrimalFeasible, ?_, hxD⟩
  have hle : (c ⬝ᵥ x) / (cHat ⬝ᵥ xHat) ≤ α := le_max_right _ _
  exact (div_le_iff₀ hpos).mp hle

/-- If `0 ≤ cHat ⬝ᵥ xHat` and a weak CE `(c, A, b)` attains a favored optimal solution with
`cHat ⬝ᵥ xHat = 0 → c ⬝ᵥ x ≤ 0`, then `(c, A, b)` is a relative CE for some factor `α ≥ 0`. -/
theorem exists_isRelativeCE_of_isWeakCE_of_zero_imp
    {H : Set ((n → ℝ) × Matrix m n ℝ × (m → ℝ))} {D : Set (n → ℝ)}
    {cHat xHat : n → ℝ} (hnonneg : 0 ≤ cHat ⬝ᵥ xHat)
    {c : n → ℝ} {A : Matrix m n ℝ} {b : m → ℝ} (hp : (c, A, b) ∈ H)
    {x : n → ℝ} (hxOpt : LinearProgramming.IsIneqPrimalOptimal A b c x) (hxD : x ∈ D)
    (hzero : cHat ⬝ᵥ xHat = 0 → c ⬝ᵥ x ≤ 0) :
    ∃ α : ℝ, 0 ≤ α ∧ IsRelativeCE H D cHat xHat α c A b := by
  rcases hnonneg.eq_or_lt with h0 | hpos
  · exact ⟨0, le_rfl, hp, x, hxOpt.isIneqPrimalFeasible,
      by simpa [← h0] using hzero h0.symm, hxD⟩
  · exact exists_isRelativeCE_of_isWeakCE_of_pos hpos ⟨hp, x, hxOpt, hxD⟩

/-- For feasibility analysis (`D = Set.univ`), nonempty-optimal-set strong CEs and weak CEs
coincide identically. -/
theorem isNonemptyStrongCE_univ_iff_isWeakCE
    {H : Set ((n → ℝ) × Matrix m n ℝ × (m → ℝ))}
    {c : n → ℝ} {A : Matrix m n ℝ} {b : m → ℝ} :
    IsNonemptyStrongCE H Set.univ c A b ↔ IsWeakCE H Set.univ c A b := by
  simp [isNonemptyStrongCE_iff, isWeakCE_iff]

/-- Under zero objective `c = 0` and `D = Set.univ`, weak (and hence nonempty strong) CEs
characterize parameter choices `(0, A, b) ∈ H` for which the linear constraint system
`A *ᵥ x ≥ b, x ≥ 0` is feasible. -/
theorem isWeakCE_zero_univ_iff_exists_feasible
    {H : Set ((n → ℝ) × Matrix m n ℝ × (m → ℝ))}
    {A : Matrix m n ℝ} {b : m → ℝ} :
    IsWeakCE H Set.univ (0 : n → ℝ) A b ↔
      ((0 : n → ℝ), A, b) ∈ H ∧ ∃ x : n → ℝ, LinearProgramming.IsIneqPrimalFeasible A b x := by
  rw [isWeakCE_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨x, hxOpt, _⟩ ↦ ⟨x, hxOpt.isIneqPrimalFeasible⟩,
    fun ⟨x, hxFeas⟩ ↦ ⟨x, ⟨hxFeas, fun _ _ ↦ by simp⟩, Set.mem_univ x⟩⟩

end Section2Props

/-! ### Non-vacuity witness and Section 2 counterexamples -/

section WitnessesAndErrata

/-- Joint non-vacuity witness on `Fin 2 × Fin 2`: a coupled linear program with present optimal
solution `xHat = (1, 0) ∉ D` and a counterfactual parameter choice `(c, A, b) ∈ H` that is
simultaneously a weak, nonempty strong, and relative CE. -/
theorem exists_joint_ce_witness_fin2 :
    ∃ (H : Set ((Fin 2 → ℝ) × Matrix (Fin 2) (Fin 2) ℝ × (Fin 2 → ℝ))) (D : Set (Fin 2 → ℝ))
      (cHat xHat c : Fin 2 → ℝ) (AHat A : Matrix (Fin 2) (Fin 2) ℝ) (bHat b : Fin 2 → ℝ),
      (cHat, AHat, bHat) ∈ H ∧ LinearProgramming.IsIneqPrimalOptimal AHat bHat cHat xHat ∧
        xHat ∉ D ∧ 0 < cHat ⬝ᵥ xHat ∧ IsWeakCE H D c A b ∧
        IsNonemptyStrongCE H D c A b ∧ IsRelativeCE H D cHat xHat 2 c A b := by
  let AHat : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 then 1 else if j = 0 then 1 else 2
  let bHat : Fin 2 → ℝ := ![1, 0]
  let cHat : Fin 2 → ℝ := ![1, 2]
  let xHat : Fin 2 → ℝ := ![1, 0]
  let c : Fin 2 → ℝ := ![2, 1]
  let A : Matrix (Fin 2) (Fin 2) ℝ := AHat
  let b : Fin 2 → ℝ := bHat
  let H : Set ((Fin 2 → ℝ) × Matrix (Fin 2) (Fin 2) ℝ × (Fin 2 → ℝ)) :=
    {(cHat, AHat, bHat), (c, A, b)}
  let D : Set (Fin 2 → ℝ) := {x : Fin 2 → ℝ | 1 ≤ x 1}
  have hxHatOpt : LinearProgramming.IsIneqPrimalOptimal AHat bHat cHat xHat := by
    refine ⟨⟨fun i ↦ ?_, fun j ↦ ?_⟩, fun x hx ↦ ?_⟩
    · fin_cases i <;> simp [AHat, bHat, xHat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · fin_cases j <;> norm_num [xHat]
    · have h0 := hx.le_mulVec 0
      simp only [AHat, bHat, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_two,
        Fin.isValue, ↓reduceIte, one_mul, Matrix.cons_val_zero] at h0
      have hx1 := hx.nonneg 1
      simp only [cHat, xHat, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, one_mul, mul_zero, add_zero]
      linarith
  let xStar : Fin 2 → ℝ := ![0, 1]
  have hxStarOpt : LinearProgramming.IsIneqPrimalOptimal A b c xStar := by
    refine ⟨⟨fun i ↦ ?_, fun j ↦ ?_⟩, fun x hx ↦ ?_⟩
    · fin_cases i <;> simp [A, AHat, b, bHat, xStar, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · fin_cases j <;> norm_num [xStar]
    · have h0 := hx.le_mulVec 0
      simp only [A, AHat, b, bHat, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_two,
        Fin.isValue, ↓reduceIte, one_mul, Matrix.cons_val_zero] at h0
      have hx0 := hx.nonneg 0
      simp only [c, xStar, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_zero, one_mul, zero_add]
      linarith
  have huniq : ∀ x : Fin 2 → ℝ, LinearProgramming.IsIneqPrimalOptimal A b c x → x = xStar := by
    intro x hx
    have h0 := hx.isIneqPrimalFeasible.le_mulVec 0
    simp only [A, AHat, b, bHat, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_two,
      Fin.isValue, ↓reduceIte, one_mul, Matrix.cons_val_zero] at h0
    have hle : c ⬝ᵥ x ≤ c ⬝ᵥ xStar := hx.le_dotProduct hxStarOpt.isIneqPrimalFeasible
    simp only [c, xStar, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_zero, one_mul, zero_add] at hle
    have hx0 : 0 ≤ x 0 := hx.isIneqPrimalFeasible.nonneg 0
    have hx0_zero : x 0 = 0 := by linarith
    have hx1_one : x 1 = 1 := by linarith
    ext j; fin_cases j <;> simp [xStar, hx0_zero, hx1_one]
  refine ⟨H, D, cHat, xHat, c, AHat, A, bHat, b, Or.inl rfl, hxHatOpt, ?_, ?_, ?_, ?_, ?_⟩
  · simp [D, xHat]
  · simp [cHat, xHat, dotProduct, Fin.sum_univ_two]
  · exact ⟨Or.inr rfl, xStar, hxStarOpt, by simp [D, xStar]⟩
  · exact ⟨Or.inr rfl, ⟨xStar, hxStarOpt⟩, fun x hx ↦ by rw [huniq x hx]; simp [D, xStar]⟩
  · refine ⟨Or.inr rfl, xStar, hxStarOpt.isIneqPrimalFeasible, ?_, by simp [D, xStar]⟩
    simp [c, xStar, cHat, xHat, dotProduct, Fin.sum_univ_two]

/-- Counterexample showing that the literal strong CE condition `X* ⊆ D` without nonemptiness of
`X*` does not imply weak CE, even on a compact convex interval mutable space `H` containing a
feasible optimal present problem `(cHat, AHat, bHat)` with `xHat ∉ D` and `0 < cHat ⬝ᵥ xHat`:
at `A = 0 ∈ H`, the LP is infeasible (`X* = ∅ ⊆ D`) so `IsStrongCE` holds vacuously while
`IsWeakCE` fails. -/
theorem exists_isStrongCE_not_isWeakCE :
    ∃ (H : Set ((Fin 1 → ℝ) × Matrix (Fin 1) (Fin 1) ℝ × (Fin 1 → ℝ))) (D : Set (Fin 1 → ℝ))
      (cHat xHat : Fin 1 → ℝ) (AHat : Matrix (Fin 1) (Fin 1) ℝ) (bHat : Fin 1 → ℝ)
      (c : Fin 1 → ℝ) (A : Matrix (Fin 1) (Fin 1) ℝ) (b : Fin 1 → ℝ),
      Convex ℝ H ∧ IsCompact H ∧ (cHat, AHat, bHat) ∈ H ∧
        LinearProgramming.IsIneqPrimalOptimal AHat bHat cHat xHat ∧ xHat ∉ D ∧
        0 < cHat ⬝ᵥ xHat ∧ IsStrongCE H D c A b ∧ ¬ IsWeakCE H D c A b := by
  let cHat : Fin 1 → ℝ := fun _ ↦ 1
  let AHat : Matrix (Fin 1) (Fin 1) ℝ := 1
  let bHat : Fin 1 → ℝ := fun _ ↦ 1
  let xHat : Fin 1 → ℝ := fun _ ↦ 1
  let c : Fin 1 → ℝ := fun _ ↦ 1
  let A : Matrix (Fin 1) (Fin 1) ℝ := 0
  let b : Fin 1 → ℝ := fun _ ↦ 1
  let mkP : ℝ → (Fin 1 → ℝ) × Matrix (Fin 1) (Fin 1) ℝ × (Fin 1 → ℝ) :=
    fun a ↦ (cHat, Matrix.of fun _ _ ↦ a, bHat)
  let H : Set ((Fin 1 → ℝ) × Matrix (Fin 1) (Fin 1) ℝ × (Fin 1 → ℝ)) :=
    mkP '' Set.Icc (0 : ℝ) 1
  let D : Set (Fin 1 → ℝ) := {x | 2 ≤ x 0}
  have hH_conv : Convex ℝ H := by
    rintro _ ⟨a₁, ha₁, rfl⟩ _ ⟨a₂, ha₂, rfl⟩ t₁ t₂ ht₁ ht₂ hsum
    refine ⟨t₁ * a₁ + t₂ * a₂, convex_Icc (0 : ℝ) 1 ha₁ ha₂ ht₁ ht₂ hsum, ?_⟩
    ext i j
    · simp only [mkP, cHat, Prod.smul_fst, Prod.fst_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        mul_one]; linarith
    · simp [mkP]
    · simp only [mkP, bHat, Prod.smul_snd, Prod.snd_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        mul_one]; linarith
  have hH_comp : IsCompact H := by
    have hcont : Continuous mkP :=
      continuous_const.prodMk
        ((continuous_pi fun _ ↦ continuous_pi fun _ ↦ continuous_id).prodMk continuous_const)
    exact isCompact_Icc.image hcont
  have hpHat_mem : (cHat, AHat, bHat) ∈ H :=
    ⟨1, ⟨zero_le_one, le_rfl⟩, by
      ext i j
      · simp [mkP]
      · fin_cases i; fin_cases j; simp [mkP, AHat]
      · simp [mkP]⟩
  have hp_mem : (c, A, b) ∈ H :=
    ⟨0, ⟨le_rfl, zero_le_one⟩, by ext i j <;> simp [mkP, c, cHat, A, b, bHat]⟩
  have hxHatOpt : LinearProgramming.IsIneqPrimalOptimal AHat bHat cHat xHat :=
    ⟨⟨fun _ ↦ by simp [AHat, bHat, xHat], fun _ ↦ zero_le_one⟩, fun x hx ↦ by
      have h0 := hx.le_mulVec 0
      simp only [AHat, bHat, Matrix.one_mulVec] at h0
      simpa [cHat, xHat, dotProduct, Fin.sum_univ_one] using h0⟩
  have hno : ∀ x : Fin 1 → ℝ, ¬ LinearProgramming.IsIneqPrimalOptimal A b c x := by
    intro x hx
    have h0 := hx.isIneqPrimalFeasible.le_mulVec 0
    simp only [A, b, Matrix.zero_mulVec, Pi.zero_apply] at h0
    linarith
  refine ⟨H, D, cHat, xHat, AHat, bHat, c, A, b, hH_conv, hH_comp, hpHat_mem, hxHatOpt,
    by norm_num [D, xHat], by simp [cHat, xHat, dotProduct],
    ⟨hp_mem, fun x hx ↦ absurd hx (hno x)⟩, fun ⟨_, x, hx, _⟩ ↦ hno x hx⟩

/-- Counterexample showing that under `cHat ⬝ᵥ xHat = 0`, a weak CE need not be a relative CE for
any `α ≥ 0`. -/
theorem exists_isWeakCE_not_exists_isRelativeCE_of_zero_optVal :
    ∃ (H : Set ((Fin 1 → ℝ) × Matrix (Fin 1) (Fin 1) ℝ × (Fin 1 → ℝ))) (D : Set (Fin 1 → ℝ))
      (cHat xHat : Fin 1 → ℝ) (AHat : Matrix (Fin 1) (Fin 1) ℝ) (bHat : Fin 1 → ℝ)
      (c : Fin 1 → ℝ) (A : Matrix (Fin 1) (Fin 1) ℝ) (b : Fin 1 → ℝ),
      (cHat, AHat, bHat) ∈ H ∧ LinearProgramming.IsIneqPrimalOptimal AHat bHat cHat xHat ∧
        xHat ∉ D ∧ 0 ≤ cHat ⬝ᵥ xHat ∧ IsWeakCE H D c A b ∧
        ∀ α : ℝ, 0 ≤ α → ¬ IsRelativeCE H D cHat xHat α c A b := by
  let cHat : Fin 1 → ℝ := fun _ ↦ 1
  let AHat : Matrix (Fin 1) (Fin 1) ℝ := 1
  let bHat : Fin 1 → ℝ := 0
  let xHat : Fin 1 → ℝ := 0
  let c : Fin 1 → ℝ := fun _ ↦ 1
  let A : Matrix (Fin 1) (Fin 1) ℝ := 1
  let b : Fin 1 → ℝ := fun _ ↦ 1
  let H : Set ((Fin 1 → ℝ) × Matrix (Fin 1) (Fin 1) ℝ × (Fin 1 → ℝ)) :=
    {(cHat, AHat, bHat), (c, A, b)}
  let D : Set (Fin 1 → ℝ) := {x | 1 ≤ x 0}
  have hxHatOpt : LinearProgramming.IsIneqPrimalOptimal AHat bHat cHat xHat :=
    ⟨⟨fun _ ↦ by simp [AHat, bHat, xHat], fun _ ↦ le_rfl⟩,
      fun x hx ↦ by
        simp only [cHat, xHat, dotProduct, Fin.sum_univ_one, one_mul, Pi.zero_apply, mul_zero]
        exact hx.nonneg 0⟩
  let xStar : Fin 1 → ℝ := fun _ ↦ 1
  have hxStarOpt : LinearProgramming.IsIneqPrimalOptimal A b c xStar :=
    ⟨⟨fun _ ↦ by simp [A, b, xStar], fun _ ↦ zero_le_one⟩,
      fun x hx ↦ by
        have h0 := hx.le_mulVec 0
        simp only [A, b, Matrix.one_mulVec] at h0
        simpa [c, xStar, dotProduct, Fin.sum_univ_one] using h0⟩
  refine ⟨H, D, cHat, xHat, AHat, bHat, c, A, b, Or.inl rfl, hxHatOpt, ?_, ?_, ?_, ?_⟩
  · simp [D, xHat]
  · simp [cHat, xHat]
  · exact ⟨Or.inr rfl, xStar, hxStarOpt, by simp [D, xStar]⟩
  · intro α _ ⟨_, x, hxFeas, hle, _⟩
    have h0 := hxFeas.le_mulVec 0
    simp only [A, b, Matrix.one_mulVec] at h0
    simp only [c, cHat, xHat, dotProduct, Fin.sum_univ_one, one_mul, Pi.zero_apply,
      mul_zero] at hle
    linarith

end WitnessesAndErrata

end Papers.arxiv_2405_15431
