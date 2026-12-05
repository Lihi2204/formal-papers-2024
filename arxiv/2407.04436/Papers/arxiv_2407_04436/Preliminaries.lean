module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bikram Adhikary and Md Abu Talhamainuddin Ansary, "A Tunneling Method for Nonlinear Multi-objective
Optimization Problems", arXiv:2407.04436 (2025-10-03 revision; formatted for Annals of Mathematical
Sciences and Applications, 2026), https://arxiv.org/abs/2407.04436. Original paper copyright (c)
2025 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Optimization.Multiobjective.Basic
public import PaperLib.Optimization.Multiobjective.LocalCriticality
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Optimization.Multiobjective.ProperEfficiency
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Box-Constrained Multi-Objective Optimization: Preliminaries and First-Order Optimality

This module formalizes Section 2 of Bikram Adhikary and Md Abu Talhamainuddin Ansary,
*A Tunneling Method for Nonlinear Multi-objective Optimization Problems* (`arXiv:2407.04436`,
`2025-10-03` revision `tunnel_amsa_final.tex`, formatted for *Annals of Mathematical Sciences and
Applications*, 2026):

- **Box-constrained feasible set and ideal solutions**: `Papers.arxiv_2407_04436.boxSet`,
  `Papers.arxiv_2407_04436.IsIdealSolution`, connecting directly to `Multiobjective.IsEfficient`,
  `Multiobjective.IsWeaklyEfficient`, `Multiobjective.IsLocallyWeaklyEfficient`, and
  `Multiobjective.paretoFront`.
- **Fritz–John and KKT criticality for box constraints**:
  `Papers.arxiv_2407_04436.IsFritzJohnMultipliers` (with upper-bound multipliers `μUpper` and
  lower-bound multipliers `μLower`), `Papers.arxiv_2407_04436.IsFritzJohnMultipliersVec` (the
  concatenated `Fin (2 * n) → ℝ` multiplier vector pairing indices `0, ..., n - 1` with upper
  bounds and `n, ..., 2n - 1` with lower bounds), `Papers.arxiv_2407_04436.IsFritzJohnPoint`, and
  `Papers.arxiv_2407_04436.IsCriticalPoint`.
- **First-order necessary condition for weak efficiency**: every locally weakly efficient (and hence
  globally weakly efficient) solution of a differentiable box-constrained multi-objective
  optimization problem satisfies the Fritz–John / KKT necessary conditions with nonnegative
  multipliers `(lam, μUpper, μLower)` and nonzero objective multiplier `lam ≠ 0` (and in particular
  `(lam, μ) ≠ 0` in the concatenated `Fin (2 * n) → ℝ` formulation).
- **Convex and strictly convex sufficiency**: on a convex feasible box, every critical point of
  convex differentiable objectives is globally weakly efficient, and every critical point of
  strictly convex differentiable objectives is globally Pareto efficient.
- **Concrete intended-domain witness**: an explicit non-degenerate bi-objective box-constrained
  problem on `[0, 2]²` verifying joint satisfiability of the definitions and theorems.

## Main declarations

- `Papers.arxiv_2407_04436.boxSet`, `Papers.arxiv_2407_04436.mem_boxSet_iff`,
  `Papers.arxiv_2407_04436.convex_boxSet`, `Papers.arxiv_2407_04436.isClosed_boxSet`,
  `Papers.arxiv_2407_04436.IsIdealSolution`, `Papers.arxiv_2407_04436.IsIdealSolution.isEfficient`,
  `Papers.arxiv_2407_04436.IsIdealSolution.isWeaklyEfficient`.
- `Papers.arxiv_2407_04436.IsFritzJohnMultipliers`,
  `Papers.arxiv_2407_04436.IsFritzJohnMultipliersVec`, `Papers.arxiv_2407_04436.IsFritzJohnPoint`,
  `Papers.arxiv_2407_04436.IsCriticalPoint`,
  `Papers.arxiv_2407_04436.isFritzJohnMultipliers_iff_vec`,
  `Papers.arxiv_2407_04436.isFritzJohnPoint_iff_vec`,
  `Papers.arxiv_2407_04436.isCriticalPoint_iff_vec`,
  `Papers.arxiv_2407_04436.IsCriticalPoint.isFritzJohnPoint`.
- `Papers.arxiv_2407_04436.exists_criticalMultipliers_of_isLocallyWeaklyEfficient`,
  `Papers.arxiv_2407_04436.isCriticalPoint_of_isLocallyWeaklyEfficient`,
  `Papers.arxiv_2407_04436.isCriticalPoint_of_isWeaklyEfficient`,
  `Papers.arxiv_2407_04436.isFritzJohnPoint_of_isLocallyWeaklyEfficient`,
  `Papers.arxiv_2407_04436.isFritzJohnPoint_of_isWeaklyEfficient`,
  `Papers.arxiv_2407_04436.exists_fritzJohnMultipliersVec_of_isWeaklyEfficient`.
- `Papers.arxiv_2407_04436.isWeaklyEfficient_of_isCriticalPoint_convex`,
  `Papers.arxiv_2407_04436.isEfficient_of_isCriticalPoint_strictConvex`.
- `Papers.arxiv_2407_04436.exists_nontrivial_boxMOP_critical_witness`.

## Source correspondence

Anchored to `tunnel_amsa_final.tex` (Section 2):

- Section 2 definitions (lines 169–176): `Papers.arxiv_2407_04436.boxSet`,
  `Papers.arxiv_2407_04436.IsIdealSolution`, together with `Multiobjective.IsEfficient`,
  `Multiobjective.IsWeaklyEfficient`, and `Multiobjective.paretoFront`.
- Theorem 2.1 (Equations (2.1)–(2.3)): `Papers.arxiv_2407_04436.IsFritzJohnMultipliers`,
  `Papers.arxiv_2407_04436.IsFritzJohnMultipliersVec`, `Papers.arxiv_2407_04436.IsFritzJohnPoint`,
  `Papers.arxiv_2407_04436.isFritzJohnPoint_of_isLocallyWeaklyEfficient`,
  `Papers.arxiv_2407_04436.isFritzJohnPoint_of_isWeaklyEfficient`,
  `Papers.arxiv_2407_04436.exists_fritzJohnMultipliersVec_of_isWeaklyEfficient`,
  `Papers.arxiv_2407_04436.isCriticalPoint_of_isLocallyWeaklyEfficient`,
  `Papers.arxiv_2407_04436.isCriticalPoint_of_isWeaklyEfficient`.
- Definition 1 (`Critical point`, lines 187–189): `Papers.arxiv_2407_04436.IsCriticalPoint`,
  `Papers.arxiv_2407_04436.isCriticalPoint_iff_vec`.
- Note 1 (lines 190–192): `Papers.arxiv_2407_04436.isWeaklyEfficient_of_isCriticalPoint_convex`,
  `Papers.arxiv_2407_04436.isEfficient_of_isCriticalPoint_strictConvex`.
-/

@[expose] public section

open Filter Set Topology
open scoped BigOperators Gradient InnerProductSpace

namespace Papers.arxiv_2407_04436

section FeasibleSet

variable {n m : ℕ}

/-- The box-constrained feasible set `𝒵 = {z ∈ ℝⁿ | lb ≤ z ≤ ub}` in `EuclideanSpace ℝ (Fin n)`. -/
def boxSet (lb ub : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {z | ∀ i : Fin n, lb i ≤ z i ∧ z i ≤ ub i}

/-- Definitional unfolding of `Papers.arxiv_2407_04436.boxSet`. -/
theorem boxSet_def (lb ub : EuclideanSpace ℝ (Fin n)) :
    boxSet lb ub = {z | ∀ i : Fin n, lb i ≤ z i ∧ z i ≤ ub i} := rfl

/-- Membership characterization for `Papers.arxiv_2407_04436.boxSet`. -/
@[simp, grind =]
theorem mem_boxSet_iff {lb ub z : EuclideanSpace ℝ (Fin n)} :
    z ∈ boxSet lb ub ↔ ∀ i : Fin n, lb i ≤ z i ∧ z i ≤ ub i := Iff.rfl

/-- `Papers.arxiv_2407_04436.boxSet lb ub` is convex. -/
theorem convex_boxSet (lb ub : EuclideanSpace ℝ (Fin n)) : Convex ℝ (boxSet lb ub) := by
  intro x hx y hy a b ha hb hab i
  have hxi := hx i
  have hyi := hy i
  constructor
  · calc lb i = a * lb i + b * lb i := by rw [← add_mul, hab, one_mul]
      _ ≤ a * x i + b * y i :=
        add_le_add (mul_le_mul_of_nonneg_left hxi.1 ha) (mul_le_mul_of_nonneg_left hyi.1 hb)
  · calc a * x i + b * y i ≤ a * ub i + b * ub i :=
        add_le_add (mul_le_mul_of_nonneg_left hxi.2 ha) (mul_le_mul_of_nonneg_left hyi.2 hb)
      _ = ub i := by rw [← add_mul, hab, one_mul]

/-- `Papers.arxiv_2407_04436.boxSet lb ub` is closed. -/
theorem isClosed_boxSet (lb ub : EuclideanSpace ℝ (Fin n)) : IsClosed (boxSet lb ub) := by
  have heq : boxSet lb ub =
      ⋂ i : Fin n, {z : EuclideanSpace ℝ (Fin n) | lb i ≤ z i} ∩
        {z : EuclideanSpace ℝ (Fin n) | z i ≤ ub i} := by
    ext z; simp [mem_boxSet_iff]
  rw [heq]
  exact isClosed_iInter fun i ↦
    (isClosed_le continuous_const (EuclideanSpace.proj i).continuous).inter
      (isClosed_le (EuclideanSpace.proj i).continuous continuous_const)

/-- `zStar` is an ideal solution of `(MOP_BC)` if it is feasible and simultaneously minimizes
every objective `ψ · k` over `boxSet lb ub`. -/
def IsIdealSolution (lb ub : EuclideanSpace ℝ (Fin n))
    (ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (zStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  zStar ∈ boxSet lb ub ∧ ∀ k : Fin m, IsMinOn (fun z ↦ ψ z k) (boxSet lb ub) zStar

/-- Definitional unfolding of `Papers.arxiv_2407_04436.IsIdealSolution`. -/
theorem isIdealSolution_def (lb ub : EuclideanSpace ℝ (Fin n))
    (ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (zStar : EuclideanSpace ℝ (Fin n)) :
    IsIdealSolution lb ub ψ zStar =
      (zStar ∈ boxSet lb ub ∧ ∀ k : Fin m, IsMinOn (fun z ↦ ψ z k) (boxSet lb ub) zStar) := rfl

/-- Characterization of `Papers.arxiv_2407_04436.IsIdealSolution`. -/
@[simp, grind =]
theorem isIdealSolution_iff {lb ub zStar : EuclideanSpace ℝ (Fin n)}
    {ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} :
    IsIdealSolution lb ub ψ zStar ↔
      zStar ∈ boxSet lb ub ∧ ∀ k : Fin m, IsMinOn (fun z ↦ ψ z k) (boxSet lb ub) zStar := Iff.rfl

/-- Every ideal solution of `(MOP_BC)` is Pareto efficient. -/
theorem IsIdealSolution.isEfficient {lb ub zStar : EuclideanSpace ℝ (Fin n)}
    {ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} (h : IsIdealSolution lb ub ψ zStar) :
    Multiobjective.IsEfficient (boxSet lb ub) ψ zStar :=
  Multiobjective.isEfficient_of_forall_isMinOn h.1 h.2

/-- Every ideal solution of `(MOP_BC)` is weakly Pareto efficient when `m ≥ 1`. -/
theorem IsIdealSolution.isWeaklyEfficient [NeZero m] {lb ub zStar : EuclideanSpace ℝ (Fin n)}
    {ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} (h : IsIdealSolution lb ub ψ zStar) :
    Multiobjective.IsWeaklyEfficient (boxSet lb ub) ψ zStar :=
  h.isEfficient.isWeaklyEfficient

end FeasibleSet

/-! ### Fritz–John multipliers and box-constrained criticality -/

section OptimalityConditions

variable {n m : ℕ}

/-- First-order multiplier system at a feasible point `zStar` of `(MOP_BC)`: nonnegative objective
weights `lam`, nonnegative upper-bound multipliers `μUpper`, nonnegative lower-bound multipliers
`μLower`, gradient stationarity
`∑ k, lam k • ∇ (ψ · k) zStar + ∑ i, μUpper i • e_i - ∑ i, μLower i • e_i = 0`,
and complementary slackness `μUpper i * (zStar i - ub i) = 0` and
`μLower i * (lb i - zStar i) = 0`. -/
def IsFritzJohnMultipliers (lb ub : EuclideanSpace ℝ (Fin n))
    (ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (zStar : EuclideanSpace ℝ (Fin n))
    (lam : Fin m → ℝ) (μUpper μLower : Fin n → ℝ) : Prop :=
  zStar ∈ boxSet lb ub ∧
    (∀ k, 0 ≤ lam k) ∧ (∀ i, 0 ≤ μUpper i) ∧ (∀ i, 0 ≤ μLower i) ∧
    (∑ k : Fin m, lam k • ∇ (fun z ↦ ψ z k) zStar) +
      (∑ i : Fin n, μUpper i • EuclideanSpace.single i (1 : ℝ)) -
      (∑ i : Fin n, μLower i • EuclideanSpace.single i (1 : ℝ)) = 0 ∧
    (∀ i : Fin n, μUpper i * (zStar i - ub i) = 0) ∧
    (∀ i : Fin n, μLower i * (lb i - zStar i) = 0)

/-- Definitional unfolding of `Papers.arxiv_2407_04436.IsFritzJohnMultipliers`. -/
theorem isFritzJohnMultipliers_def (lb ub : EuclideanSpace ℝ (Fin n))
    (ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (zStar : EuclideanSpace ℝ (Fin n))
    (lam : Fin m → ℝ) (μUpper μLower : Fin n → ℝ) :
    IsFritzJohnMultipliers lb ub ψ zStar lam μUpper μLower =
      (zStar ∈ boxSet lb ub ∧
        (∀ k, 0 ≤ lam k) ∧ (∀ i, 0 ≤ μUpper i) ∧ (∀ i, 0 ≤ μLower i) ∧
        (∑ k : Fin m, lam k • ∇ (fun z ↦ ψ z k) zStar) +
          (∑ i : Fin n, μUpper i • EuclideanSpace.single i (1 : ℝ)) -
          (∑ i : Fin n, μLower i • EuclideanSpace.single i (1 : ℝ)) = 0 ∧
        (∀ i : Fin n, μUpper i * (zStar i - ub i) = 0) ∧
        (∀ i : Fin n, μLower i * (lb i - zStar i) = 0)) := rfl

/-- Characterization of `Papers.arxiv_2407_04436.IsFritzJohnMultipliers`. -/
@[simp, grind =]
theorem isFritzJohnMultipliers_iff {lb ub zStar : EuclideanSpace ℝ (Fin n)}
    {ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {lam : Fin m → ℝ} {μUpper μLower : Fin n → ℝ} :
    IsFritzJohnMultipliers lb ub ψ zStar lam μUpper μLower ↔
      zStar ∈ boxSet lb ub ∧
        (∀ k, 0 ≤ lam k) ∧ (∀ i, 0 ≤ μUpper i) ∧ (∀ i, 0 ≤ μLower i) ∧
        (∑ k : Fin m, lam k • ∇ (fun z ↦ ψ z k) zStar) +
          (∑ i : Fin n, μUpper i • EuclideanSpace.single i (1 : ℝ)) -
          (∑ i : Fin n, μLower i • EuclideanSpace.single i (1 : ℝ)) = 0 ∧
        (∀ i : Fin n, μUpper i * (zStar i - ub i) = 0) ∧
        (∀ i : Fin n, μLower i * (lb i - zStar i) = 0) := Iff.rfl

/-- Feasibility projection for `IsFritzJohnMultipliers`. -/
theorem IsFritzJohnMultipliers.mem {lb ub zStar : EuclideanSpace ℝ (Fin n)}
    {ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {lam : Fin m → ℝ} {μUpper μLower : Fin n → ℝ}
    (h : IsFritzJohnMultipliers lb ub ψ zStar lam μUpper μLower) : zStar ∈ boxSet lb ub := h.1

/-- Nonnegativity of the objective multipliers. -/
theorem IsFritzJohnMultipliers.lam_nonneg {lb ub zStar : EuclideanSpace ℝ (Fin n)}
    {ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {lam : Fin m → ℝ} {μUpper μLower : Fin n → ℝ}
    (h : IsFritzJohnMultipliers lb ub ψ zStar lam μUpper μLower) (k : Fin m) : 0 ≤ lam k :=
  h.2.1 k

/-- Nonnegativity of the upper-bound multipliers. -/
theorem IsFritzJohnMultipliers.μUpper_nonneg {lb ub zStar : EuclideanSpace ℝ (Fin n)}
    {ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {lam : Fin m → ℝ} {μUpper μLower : Fin n → ℝ}
    (h : IsFritzJohnMultipliers lb ub ψ zStar lam μUpper μLower) (i : Fin n) : 0 ≤ μUpper i :=
  h.2.2.1 i

/-- Nonnegativity of the lower-bound multipliers. -/
theorem IsFritzJohnMultipliers.μLower_nonneg {lb ub zStar : EuclideanSpace ℝ (Fin n)}
    {ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {lam : Fin m → ℝ} {μUpper μLower : Fin n → ℝ}
    (h : IsFritzJohnMultipliers lb ub ψ zStar lam μUpper μLower) (i : Fin n) : 0 ≤ μLower i :=
  h.2.2.2.1 i

/-- Gradient stationarity identity for `IsFritzJohnMultipliers`. -/
theorem IsFritzJohnMultipliers.stationarity {lb ub zStar : EuclideanSpace ℝ (Fin n)}
    {ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {lam : Fin m → ℝ} {μUpper μLower : Fin n → ℝ}
    (h : IsFritzJohnMultipliers lb ub ψ zStar lam μUpper μLower) :
    (∑ k : Fin m, lam k • ∇ (fun z ↦ ψ z k) zStar) +
      (∑ i : Fin n, μUpper i • EuclideanSpace.single i (1 : ℝ)) -
      (∑ i : Fin n, μLower i • EuclideanSpace.single i (1 : ℝ)) = 0 := h.2.2.2.2.1

/-- Upper-bound complementary slackness for `IsFritzJohnMultipliers`. -/
theorem IsFritzJohnMultipliers.compl_upper {lb ub zStar : EuclideanSpace ℝ (Fin n)}
    {ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {lam : Fin m → ℝ} {μUpper μLower : Fin n → ℝ}
    (h : IsFritzJohnMultipliers lb ub ψ zStar lam μUpper μLower) (i : Fin n) :
    μUpper i * (zStar i - ub i) = 0 := h.2.2.2.2.2.1 i

/-- Lower-bound complementary slackness for `IsFritzJohnMultipliers`. -/
theorem IsFritzJohnMultipliers.compl_lower {lb ub zStar : EuclideanSpace ℝ (Fin n)}
    {ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {lam : Fin m → ℝ} {μUpper μLower : Fin n → ℝ}
    (h : IsFritzJohnMultipliers lb ub ψ zStar lam μUpper μLower) (i : Fin n) :
    μLower i * (lb i - zStar i) = 0 := h.2.2.2.2.2.2 i

/-- A point `zStar` is a Fritz–John point of `(MOP_BC)` if there exist multipliers
`(lam, μUpper, μLower) ≠ 0` satisfying `IsFritzJohnMultipliers lb ub ψ zStar lam μUpper μLower`. -/
def IsFritzJohnPoint (lb ub : EuclideanSpace ℝ (Fin n))
    (ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (zStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ (lam : Fin m → ℝ) (μUpper μLower : Fin n → ℝ),
    (lam ≠ 0 ∨ μUpper ≠ 0 ∨ μLower ≠ 0) ∧
    IsFritzJohnMultipliers lb ub ψ zStar lam μUpper μLower

/-- Definitional unfolding of `Papers.arxiv_2407_04436.IsFritzJohnPoint`. -/
theorem isFritzJohnPoint_def (lb ub : EuclideanSpace ℝ (Fin n))
    (ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (zStar : EuclideanSpace ℝ (Fin n)) :
    IsFritzJohnPoint lb ub ψ zStar =
      (∃ (lam : Fin m → ℝ) (μUpper μLower : Fin n → ℝ),
        (lam ≠ 0 ∨ μUpper ≠ 0 ∨ μLower ≠ 0) ∧
        IsFritzJohnMultipliers lb ub ψ zStar lam μUpper μLower) := rfl

/-- Characterization of `Papers.arxiv_2407_04436.IsFritzJohnPoint`. -/
@[simp, grind =]
theorem isFritzJohnPoint_iff {lb ub zStar : EuclideanSpace ℝ (Fin n)}
    {ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} :
    IsFritzJohnPoint lb ub ψ zStar ↔
      ∃ (lam : Fin m → ℝ) (μUpper μLower : Fin n → ℝ),
        (lam ≠ 0 ∨ μUpper ≠ 0 ∨ μLower ≠ 0) ∧
        IsFritzJohnMultipliers lb ub ψ zStar lam μUpper μLower := Iff.rfl

/-- A feasible point `zStar ∈ boxSet lb ub` is a critical point of `(MOP_BC)` if there exist
multipliers `(lam, μUpper, μLower)` with `lam ≠ 0` satisfying
`IsFritzJohnMultipliers lb ub ψ zStar lam μUpper μLower`. -/
def IsCriticalPoint (lb ub : EuclideanSpace ℝ (Fin n))
    (ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (zStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ (lam : Fin m → ℝ) (μUpper μLower : Fin n → ℝ),
    lam ≠ 0 ∧ IsFritzJohnMultipliers lb ub ψ zStar lam μUpper μLower

/-- Definitional unfolding of `Papers.arxiv_2407_04436.IsCriticalPoint`. -/
theorem isCriticalPoint_def (lb ub : EuclideanSpace ℝ (Fin n))
    (ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (zStar : EuclideanSpace ℝ (Fin n)) :
    IsCriticalPoint lb ub ψ zStar =
      (∃ (lam : Fin m → ℝ) (μUpper μLower : Fin n → ℝ),
        lam ≠ 0 ∧ IsFritzJohnMultipliers lb ub ψ zStar lam μUpper μLower) := rfl

/-- Characterization of `Papers.arxiv_2407_04436.IsCriticalPoint`. -/
@[simp, grind =]
theorem isCriticalPoint_iff {lb ub zStar : EuclideanSpace ℝ (Fin n)}
    {ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} :
    IsCriticalPoint lb ub ψ zStar ↔
      ∃ (lam : Fin m → ℝ) (μUpper μLower : Fin n → ℝ),
        lam ≠ 0 ∧ IsFritzJohnMultipliers lb ub ψ zStar lam μUpper μLower := Iff.rfl

/-- Every critical point is a Fritz–John point. -/
theorem IsCriticalPoint.isFritzJohnPoint {lb ub zStar : EuclideanSpace ℝ (Fin n)}
    {ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} (h : IsCriticalPoint lb ub ψ zStar) :
    IsFritzJohnPoint lb ub ψ zStar := by
  obtain ⟨lam, μU, μL, hlam, hFJ⟩ := h
  exact ⟨lam, μU, μL, Or.inl hlam, hFJ⟩

/-- Every critical point is feasible in `boxSet lb ub`. -/
theorem IsCriticalPoint.mem {lb ub zStar : EuclideanSpace ℝ (Fin n)}
    {ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} (h : IsCriticalPoint lb ub ψ zStar) :
    zStar ∈ boxSet lb ub := by
  obtain ⟨_, _, _, _, hFJ⟩ := h
  exact hFJ.mem

/-- Variational inequality consequence of the Fritz–John / KKT stationarity system on the box:
for every `z ∈ boxSet lb ub`, `∑ k, lam k * ⟪∇ (ψ · k) zStar, z - zStar⟫ ≥ 0`. -/
theorem IsFritzJohnMultipliers.sum_inner_nonneg {lb ub zStar z : EuclideanSpace ℝ (Fin n)}
    {ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {lam : Fin m → ℝ} {μUpper μLower : Fin n → ℝ}
    (hFJ : IsFritzJohnMultipliers lb ub ψ zStar lam μUpper μLower) (hz : z ∈ boxSet lb ub) :
    0 ≤ ∑ k : Fin m, lam k * inner ℝ (∇ (fun y ↦ ψ y k) zStar) (z - zStar) := by
  have h0 : inner ℝ ((∑ k : Fin m, lam k • ∇ (fun y ↦ ψ y k) zStar) +
      (∑ i : Fin n, μUpper i • EuclideanSpace.single i (1 : ℝ)) -
      (∑ i : Fin n, μLower i • EuclideanSpace.single i (1 : ℝ))) (z - zStar) = 0 := by
    rw [hFJ.stationarity, inner_zero_left]
  rw [inner_sub_left, inner_add_left, sum_inner, sum_inner, sum_inner] at h0
  simp only [inner_smul_left, RCLike.conj_to_real, EuclideanSpace.inner_single_left, one_mul,
    PiLp.sub_apply] at h0
  have hU : ∑ i : Fin n, μUpper i * (z i - zStar i) ≤ 0 := by
    refine Finset.sum_nonpos fun i _ ↦ ?_
    have hcomp := hFJ.compl_upper i
    have hsplit : μUpper i * (z i - zStar i) =
        μUpper i * (z i - ub i) - μUpper i * (zStar i - ub i) := by ring
    rw [hsplit, hcomp, sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (hFJ.μUpper_nonneg i) (sub_nonpos.mpr (hz i).2)
  have hL : 0 ≤ ∑ i : Fin n, μLower i * (z i - zStar i) := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have hcomp := hFJ.compl_lower i
    have hsplit : μLower i * (z i - zStar i) =
        μLower i * (z i - lb i) + μLower i * (lb i - zStar i) := by ring
    rw [hsplit, hcomp, add_zero]
    exact mul_nonneg (hFJ.μLower_nonneg i) (sub_nonneg.mpr (hz i).1)
  linarith

/-- Rescaling invariance of `IsFritzJohnMultipliers` by a positive scalar `c > 0`. -/
theorem IsFritzJohnMultipliers.smul_pos {lb ub zStar : EuclideanSpace ℝ (Fin n)}
    {ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {lam : Fin m → ℝ} {μUpper μLower : Fin n → ℝ}
    (hFJ : IsFritzJohnMultipliers lb ub ψ zStar lam μUpper μLower) {c : ℝ} (hc : 0 < c) :
    IsFritzJohnMultipliers lb ub ψ zStar
      (fun k ↦ c * lam k) (fun i ↦ c * μUpper i) (fun i ↦ c * μLower i) := by
  refine ⟨hFJ.mem, fun k ↦ mul_nonneg hc.le (hFJ.lam_nonneg k),
    fun i ↦ mul_nonneg hc.le (hFJ.μUpper_nonneg i),
    fun i ↦ mul_nonneg hc.le (hFJ.μLower_nonneg i), ?_,
    fun i ↦ by rw [mul_assoc, hFJ.compl_upper i, mul_zero],
    fun i ↦ by rw [mul_assoc, hFJ.compl_lower i, mul_zero]⟩
  have hstat := congr_arg (c • ·) hFJ.stationarity
  simpa only [smul_sub, smul_add, Finset.smul_sum, smul_smul, smul_zero] using hstat

/-- Coordinate-level characterization of the box-constrained variational inequality
`∀ z ∈ boxSet lb ub, 0 ≤ ⟪g, z - zStar⟫` via nonnegative bound multipliers `(μUpper, μLower)`. -/
theorem exists_boxMultipliers_iff_forall_inner_nonneg {lb ub zStar g : EuclideanSpace ℝ (Fin n)}
    (hz : zStar ∈ boxSet lb ub) :
    (∃ μUpper μLower : Fin n → ℝ,
        (∀ i, 0 ≤ μUpper i) ∧ (∀ i, 0 ≤ μLower i) ∧
        g + (∑ i : Fin n, μUpper i • EuclideanSpace.single i (1 : ℝ)) -
          (∑ i : Fin n, μLower i • EuclideanSpace.single i (1 : ℝ)) = 0 ∧
        (∀ i, μUpper i * (zStar i - ub i) = 0) ∧
        (∀ i, μLower i * (lb i - zStar i) = 0)) ↔
      ∀ z ∈ boxSet lb ub, 0 ≤ inner ℝ g (z - zStar) := by
  classical
  constructor
  · rintro ⟨μU, μL, hU_nn, hL_nn, hstat, hU_cs, hL_cs⟩ z hzm
    have h0 : inner ℝ (g + (∑ i : Fin n, μU i • EuclideanSpace.single i (1 : ℝ)) -
        (∑ i : Fin n, μL i • EuclideanSpace.single i (1 : ℝ))) (z - zStar) = 0 := by
      rw [hstat, inner_zero_left]
    rw [inner_sub_left, inner_add_left, sum_inner, sum_inner] at h0
    simp only [inner_smul_left, RCLike.conj_to_real, EuclideanSpace.inner_single_left, one_mul,
      PiLp.sub_apply] at h0
    have hU : ∑ i : Fin n, μU i * (z i - zStar i) ≤ 0 := by
      refine Finset.sum_nonpos fun i _ ↦ ?_
      have hsplit : μU i * (z i - zStar i) = μU i * (z i - ub i) - μU i * (zStar i - ub i) := by
        ring
      rw [hsplit, hU_cs i, sub_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (hU_nn i) (sub_nonpos.mpr (hzm i).2)
    have hL : 0 ≤ ∑ i : Fin n, μL i * (z i - zStar i) := by
      refine Finset.sum_nonneg fun i _ ↦ ?_
      have hsplit : μL i * (z i - zStar i) = μL i * (z i - lb i) + μL i * (lb i - zStar i) := by
        ring
      rw [hsplit, hL_cs i, add_zero]
      exact mul_nonneg (hL_nn i) (sub_nonneg.mpr (hzm i).1)
    linarith
  · intro hvi
    let μU : Fin n → ℝ := fun i ↦ max (-g i) 0
    let μL : Fin n → ℝ := fun i ↦ max (g i) 0
    refine ⟨μU, μL, fun i ↦ le_max_right _ _, fun i ↦ le_max_right _ _, ?_, ?_, ?_⟩
    · ext i
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.zero_apply]
      have hsumU : (∑ j : Fin n, μU j • EuclideanSpace.single j (1 : ℝ)) i = μU i := by
        have h := EuclideanSpace.inner_single_right (v := ∑ j : Fin n,
          μU j • EuclideanSpace.single j (1 : ℝ)) i (1 : ℝ)
        simp only [one_mul, RCLike.conj_to_real] at h
        rw [← h, sum_inner]
        simp [inner_smul_left, EuclideanSpace.inner_single_left, PiLp.single_apply]
      have hsumL : (∑ j : Fin n, μL j • EuclideanSpace.single j (1 : ℝ)) i = μL i := by
        have h := EuclideanSpace.inner_single_right (v := ∑ j : Fin n,
          μL j • EuclideanSpace.single j (1 : ℝ)) i (1 : ℝ)
        simp only [one_mul, RCLike.conj_to_real] at h
        rw [← h, sum_inner]
        simp [inner_smul_left, EuclideanSpace.inner_single_left, PiLp.single_apply]
      rw [hsumU, hsumL]
      dsimp [μU, μL]
      rcases le_total (g i) 0 with hgi | hgi
      · rw [max_eq_left (neg_nonneg.mpr hgi), max_eq_right hgi]; ring
      · rw [max_eq_right (neg_nonpos.mpr hgi), max_eq_left hgi]; ring
    · intro i
      by_cases hact : zStar i = ub i
      · rw [hact, sub_self, mul_zero]
      · have hlt : zStar i < ub i := lt_of_le_of_ne (hz i).2 hact
        let z : EuclideanSpace ℝ (Fin n) := zStar + (ub i - zStar i) • EuclideanSpace.single i 1
        have hzm : z ∈ boxSet lb ub := fun j ↦ by
          by_cases hji : j = i
          · subst hji
            have hzj : z j = ub j := by
              simp [z, PiLp.add_apply, PiLp.smul_apply]
            rw [hzj]
            exact ⟨(hz j).1.trans (hz j).2, le_rfl⟩
          · have hzj : z j = zStar j := by
              simp [z, PiLp.add_apply, PiLp.smul_apply, hji]
            rw [hzj]
            exact hz j
        have hinner := hvi z hzm
        have hdiff : z - zStar = (ub i - zStar i) • EuclideanSpace.single i 1 := by
          simp [z]
        rw [hdiff, inner_smul_right, EuclideanSpace.inner_single_right, one_mul,
          RCLike.conj_to_real] at hinner
        have hgi_nn : 0 ≤ g i := by
          have hpos : 0 < ub i - zStar i := sub_pos.mpr hlt
          nlinarith
        have hμU0 : μU i = 0 := max_eq_right (neg_nonpos.mpr hgi_nn)
        rw [hμU0, zero_mul]
    · intro i
      by_cases hact : zStar i = lb i
      · rw [hact, sub_self, mul_zero]
      · have hlt : lb i < zStar i := lt_of_le_of_ne (hz i).1 (Ne.symm hact)
        let z : EuclideanSpace ℝ (Fin n) := zStar + (lb i - zStar i) • EuclideanSpace.single i 1
        have hzm : z ∈ boxSet lb ub := fun j ↦ by
          by_cases hji : j = i
          · subst hji
            have hzj : z j = lb j := by
              simp [z, PiLp.add_apply, PiLp.smul_apply]
            rw [hzj]
            exact ⟨le_rfl, (hz j).1.trans (hz j).2⟩
          · have hzj : z j = zStar j := by
              simp [z, PiLp.add_apply, PiLp.smul_apply, hji]
            rw [hzj]
            exact hz j
        have hinner := hvi z hzm
        have hdiff : z - zStar = (lb i - zStar i) • EuclideanSpace.single i 1 := by
          simp [z]
        rw [hdiff, inner_smul_right, EuclideanSpace.inner_single_right, one_mul,
          RCLike.conj_to_real] at hinner
        have hgi_np : g i ≤ 0 := by
          have hneg : lb i - zStar i < 0 := sub_neg.mpr hlt
          nlinarith
        have hμL0 : μL i = 0 := max_eq_right hgi_np
        rw [hμL0, zero_mul]

/-- Equivalence between criticality of `zStar` for `(MOP_BC)` and the absence of a feasible
first-order descent direction `d = z - zStar` (`z ∈ boxSet lb ub`) for all objectives `ψ · k`. -/
theorem isCriticalPoint_iff_not_exists_feasible_descent [NeZero m]
    {lb ub zStar : EuclideanSpace ℝ (Fin n)} {ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    (hz : zStar ∈ boxSet lb ub) :
    IsCriticalPoint lb ub ψ zStar ↔
      ¬ ∃ z ∈ boxSet lb ub, ∀ k : Fin m, inner ℝ (∇ (fun y ↦ ψ y k) zStar) (z - zStar) < 0 := by
  have hconv_box : Convex ℝ (boxSet lb ub) := convex_boxSet lb ub
  have hconv_h : ∀ k : Fin m, ConvexOn ℝ (boxSet lb ub)
      (fun z ↦ inner ℝ (∇ (fun y ↦ ψ y k) zStar) (z - zStar)) := fun k ↦
    ⟨hconv_box, fun u _ v _ a b _ _ hab ↦ by
      dsimp only
      have hlin : a • u + b • v - zStar = a • (u - zStar) + b • (v - zStar) := by
        rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, hab, one_smul]
      rw [hlin, inner_add_right, inner_smul_right, inner_smul_right, smul_eq_mul, smul_eq_mul]⟩
  rw [Multiobjective.not_exists_lt_iff_exists_nonneg_sum_one_nonneg hconv_box hconv_h]
  constructor
  · rintro ⟨lam, μU, μL, hlam_ne, hFJ⟩
    have hsum_pos : 0 < ∑ k : Fin m, lam k := by
      have hnn : 0 ≤ ∑ k : Fin m, lam k := Finset.sum_nonneg fun k _ ↦ hFJ.lam_nonneg k
      refine lt_of_le_of_ne hnn fun h0 ↦ hlam_ne ?_
      ext k
      exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hFJ.lam_nonneg j).mp h0.symm k
        (Finset.mem_univ k)
    refine ⟨fun k ↦ lam k / ∑ j, lam j, fun k ↦ div_nonneg (hFJ.lam_nonneg k) hsum_pos.le,
      by rw [← Finset.sum_div, div_self hsum_pos.ne'], fun z hzm ↦ ?_⟩
    simp only [div_mul_eq_mul_div, ← Finset.sum_div]
    exact div_nonneg (hFJ.sum_inner_nonneg hzm) hsum_pos.le
  · rintro ⟨lam, hlam_nn, hlam_sum, hvi⟩
    have hlam_ne : lam ≠ 0 := by
      intro h0
      simp [h0] at hlam_sum
    have hvi_grad : ∀ z ∈ boxSet lb ub,
        0 ≤ inner ℝ (∑ k : Fin m, lam k • ∇ (fun y ↦ ψ y k) zStar) (z - zStar) := fun z hzm ↦ by
      rw [sum_inner]
      simpa only [inner_smul_left, RCLike.conj_to_real] using hvi z hzm
    obtain ⟨μU, μL, hU_nn, hL_nn, hstat, hU_cs, hL_cs⟩ :=
      (exists_boxMultipliers_iff_forall_inner_nonneg hz).mpr hvi_grad
    exact ⟨lam, μU, μL, hlam_ne, hz, hlam_nn, hU_nn, hL_nn, hstat, hU_cs, hL_cs⟩

/-! ### First-order necessary condition for weak efficiency -/

/-- First-order KKT necessary condition for local weak efficiency on a box: if `zStar` is locally
weakly efficient for `(MOP_BC)` with `m ≥ 1` objectives that are Fréchet differentiable at `zStar`,
then there exist multipliers `(lam, μUpper, μLower)` with normalized objective weights
`∑ k, lam k = 1` satisfying `IsFritzJohnMultipliers lb ub ψ zStar lam μUpper μLower`. -/
theorem exists_criticalMultipliers_of_isLocallyWeaklyEfficient [NeZero m]
    {lb ub zStar : EuclideanSpace ℝ (Fin n)} {ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    (hloc : Multiobjective.IsLocallyWeaklyEfficient (boxSet lb ub) ψ zStar)
    (hdiff : ∀ k : Fin m, DifferentiableAt ℝ (fun y ↦ ψ y k) zStar) :
    ∃ (lam : Fin m → ℝ) (μUpper μLower : Fin n → ℝ),
      ∑ k : Fin m, lam k = 1 ∧ IsFritzJohnMultipliers lb ub ψ zStar lam μUpper μLower := by
  have hz : zStar ∈ boxSet lb ub := hloc.mem
  obtain ⟨_, N, hN, hWN⟩ := hloc
  have hno_desc : ¬ ∃ z ∈ boxSet lb ub,
      ∀ k : Fin m, inner ℝ (∇ (fun y ↦ ψ y k) zStar) (z - zStar) < 0 := by
    rintro ⟨z, hzm, hlt⟩
    let d : EuclideanSpace ℝ (Fin n) := z - zStar
    have hγ_deriv : HasDerivAt (fun t : ℝ ↦ zStar + t • d) d 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add zStar
    have hev_k : ∀ k : Fin m, ∀ᶠ t : ℝ in 𝓝[>] 0, ψ (zStar + t • d) k < ψ zStar k := fun k ↦ by
      have hhasF : HasFDerivAt (fun y ↦ ψ y k)
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (∇ (fun y ↦ ψ y k) zStar))
          zStar := (hdiff k).hasGradientAt.hasFDerivAt
      have hcomp : HasDerivAt (fun t : ℝ ↦ ψ (zStar + t • d) k)
          (inner ℝ (∇ (fun y ↦ ψ y k) zStar) d) 0 := by
        exact hhasF.comp_hasDerivAt_of_eq 0 hγ_deriv (by simp)
      have hslope := hcomp.tendsto_slope_zero_right
      have hneg : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ * (ψ (zStar + t • d) k - ψ zStar k) < 0 := by
        simpa [smul_eq_mul] using hslope.eventually (Iio_mem_nhds (hlt k))
      filter_upwards [hneg, self_mem_nhdsWithin] with t ht_neg ht_pos
      have hsub_neg : ψ (zStar + t • d) k - ψ zStar k < 0 := by
        nlinarith [inv_pos.mpr ht_pos, mul_inv_cancel₀ ht_pos.ne']
      linarith
    have hev_all : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ k : Fin m, ψ (zStar + t • d) k < ψ zStar k :=
      Filter.eventually_all.mpr hev_k
    have hcont : Continuous (fun t : ℝ ↦ zStar + t • d) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have htend0 : Tendsto (fun t : ℝ ↦ zStar + t • d) (𝓝 0) (𝓝 zStar) := by
      simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto
    have hev_N : ∀ᶠ t : ℝ in 𝓝[>] 0, zStar + t • d ∈ N :=
      (htend0.mono_left nhdsWithin_le_nhds).eventually hN
    have hev_Ioo : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Set.Ioo (0 : ℝ) 1 :=
      Ioo_mem_nhdsGT zero_lt_one
    obtain ⟨t, ⟨htN, htIoo⟩, htlt⟩ := ((hev_N.and hev_Ioo).and hev_all).exists
    have ht_feas : zStar + t • d ∈ boxSet lb ub := by
      have heq : zStar + t • d = (1 - t) • zStar + t • z := by
        dsimp [d]; rw [smul_sub, sub_smul, one_smul]; abel
      rw [heq]
      exact convex_boxSet lb ub hz hzm (by linarith [htIoo.2]) htIoo.1.le (by ring)
    exact hWN.not_stronglyDominates ⟨ht_feas, htN⟩ htlt
  have hcrit : IsCriticalPoint lb ub ψ zStar :=
    (isCriticalPoint_iff_not_exists_feasible_descent hz).mpr hno_desc
  obtain ⟨lam, μU, μL, hlam_ne, hFJ⟩ := hcrit
  have hsum_pos : 0 < ∑ k : Fin m, lam k := by
    have hnn : 0 ≤ ∑ k : Fin m, lam k := Finset.sum_nonneg fun k _ ↦ hFJ.lam_nonneg k
    refine lt_of_le_of_ne hnn fun h0 ↦ hlam_ne ?_
    ext k
    exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hFJ.lam_nonneg j).mp h0.symm k
      (Finset.mem_univ k)
  refine ⟨fun k ↦ (∑ j, lam j)⁻¹ * lam k, fun i ↦ (∑ j, lam j)⁻¹ * μU i,
    fun i ↦ (∑ j, lam j)⁻¹ * μL i, ?_, hFJ.smul_pos (inv_pos.mpr hsum_pos)⟩
  rw [← Finset.mul_sum, inv_mul_cancel₀ hsum_pos.ne']

/-- First-order multiplier system with concatenated box multipliers `μ : Fin (2 * n) → ℝ`
(`μ ⟨i, _⟩` for upper bounds and `μ ⟨n + i, _⟩` for lower bounds). -/
def IsFritzJohnMultipliersVec (lb ub : EuclideanSpace ℝ (Fin n))
    (ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (zStar : EuclideanSpace ℝ (Fin n))
    (lam : Fin m → ℝ) (μ : Fin (2 * n) → ℝ) : Prop :=
  zStar ∈ boxSet lb ub ∧
    (∀ k, 0 ≤ lam k) ∧ (∀ j : Fin (2 * n), 0 ≤ μ j) ∧
    (∑ k : Fin m, lam k • ∇ (fun z ↦ ψ z k) zStar) +
      (∑ i : Fin n, μ ⟨i.1, by omega⟩ • EuclideanSpace.single i (1 : ℝ)) -
      (∑ i : Fin n, μ ⟨n + i.1, by omega⟩ • EuclideanSpace.single i (1 : ℝ)) = 0 ∧
    (∀ i : Fin n, μ ⟨i.1, by omega⟩ * (zStar i - ub i) = 0) ∧
    (∀ i : Fin n, μ ⟨n + i.1, by omega⟩ * (lb i - zStar i) = 0)

/-- Definitional unfolding of `Papers.arxiv_2407_04436.IsFritzJohnMultipliersVec`. -/
theorem isFritzJohnMultipliersVec_def (lb ub : EuclideanSpace ℝ (Fin n))
    (ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (zStar : EuclideanSpace ℝ (Fin n))
    (lam : Fin m → ℝ) (μ : Fin (2 * n) → ℝ) :
    IsFritzJohnMultipliersVec lb ub ψ zStar lam μ =
      (zStar ∈ boxSet lb ub ∧
        (∀ k, 0 ≤ lam k) ∧ (∀ j : Fin (2 * n), 0 ≤ μ j) ∧
        (∑ k : Fin m, lam k • ∇ (fun z ↦ ψ z k) zStar) +
          (∑ i : Fin n, μ ⟨i.1, by omega⟩ • EuclideanSpace.single i (1 : ℝ)) -
          (∑ i : Fin n, μ ⟨n + i.1, by omega⟩ • EuclideanSpace.single i (1 : ℝ)) = 0 ∧
        (∀ i : Fin n, μ ⟨i.1, by omega⟩ * (zStar i - ub i) = 0) ∧
        (∀ i : Fin n, μ ⟨n + i.1, by omega⟩ * (lb i - zStar i) = 0)) := rfl

/-- Equivalence between `IsFritzJohnMultipliersVec` (`μ : Fin (2 * n) → ℝ`) and split
upper and lower multipliers `IsFritzJohnMultipliers`. -/
theorem isFritzJohnMultipliersVec_iff {lb ub zStar : EuclideanSpace ℝ (Fin n)}
    {ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {lam : Fin m → ℝ} {μ : Fin (2 * n) → ℝ} :
    IsFritzJohnMultipliersVec lb ub ψ zStar lam μ ↔
      IsFritzJohnMultipliers lb ub ψ zStar lam
        (fun i ↦ μ ⟨i.1, by omega⟩) (fun i ↦ μ ⟨n + i.1, by omega⟩) := by
  constructor
  · rintro ⟨hbox, hlam, hμ, hstat, hU, hL⟩
    exact ⟨hbox, hlam, fun i ↦ hμ _, fun i ↦ hμ _, hstat, hU, hL⟩
  · rintro ⟨hbox, hlam, hU_nn, hL_nn, hstat, hU, hL⟩
    refine ⟨hbox, hlam, fun j ↦ ?_, hstat, hU, hL⟩
    by_cases hj : j.1 < n
    · exact hU_nn ⟨j.1, hj⟩
    · have hj' : n + (j.1 - n) = j.1 := by omega
      have hidx : (⟨n + (j.1 - n), by omega⟩ : Fin (2 * n)) = j := Fin.ext hj'
      rw [← hidx]
      exact hL_nn ⟨j.1 - n, by omega⟩

/-- Equivalence between the split-multiplier and `Fin (2 * n) → ℝ` formulations of
`IsFritzJohnMultipliers`. -/
theorem isFritzJohnMultipliers_iff_vec {lb ub zStar : EuclideanSpace ℝ (Fin n)}
    {ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {lam : Fin m → ℝ}
    {μUpper μLower : Fin n → ℝ} :
    IsFritzJohnMultipliers lb ub ψ zStar lam μUpper μLower ↔
      ∃ μ : Fin (2 * n) → ℝ,
        (∀ i : Fin n, μ ⟨i.1, by omega⟩ = μUpper i) ∧
        (∀ i : Fin n, μ ⟨n + i.1, by omega⟩ = μLower i) ∧
        IsFritzJohnMultipliersVec lb ub ψ zStar lam μ := by
  constructor
  · intro h
    let μ : Fin (2 * n) → ℝ := fun j ↦
      if hj : j.1 < n then μUpper ⟨j.1, hj⟩ else μLower ⟨j.1 - n, by omega⟩
    have hU : ∀ i : Fin n, μ ⟨i.1, by omega⟩ = μUpper i := fun i ↦ by
      simp [μ, i.2]
    have hL : ∀ i : Fin n, μ ⟨n + i.1, by omega⟩ = μLower i := fun i ↦ by
      have hnot : ¬ n + i.1 < n := by omega
      simp [μ, hnot]
    refine ⟨μ, hU, hL, ?_⟩
    rw [isFritzJohnMultipliersVec_iff]
    simpa [hU, hL] using h
  · rintro ⟨μ, hU, hL, hvec⟩
    rw [isFritzJohnMultipliersVec_iff] at hvec
    simpa [hU, hL] using hvec

/-- Equivalence between `IsFritzJohnPoint` and existence of nonzero multipliers
`(lam, μ) ∈ ℝ₊ᵐ × ℝ₊^{2n}` satisfying `IsFritzJohnMultipliersVec lb ub ψ zStar lam μ`. -/
theorem isFritzJohnPoint_iff_vec {lb ub zStar : EuclideanSpace ℝ (Fin n)}
    {ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} :
    IsFritzJohnPoint lb ub ψ zStar ↔
      ∃ (lam : Fin m → ℝ) (μ : Fin (2 * n) → ℝ),
        (lam ≠ 0 ∨ μ ≠ 0) ∧ IsFritzJohnMultipliersVec lb ub ψ zStar lam μ := by
  constructor
  · rintro ⟨lam, μU, μL, hne, hFJ⟩
    obtain ⟨μ, hU, hL, hvec⟩ := isFritzJohnMultipliers_iff_vec.mp hFJ
    refine ⟨lam, μ, ?_, hvec⟩
    rcases hne with hlam | hμU | hμL
    · exact Or.inl hlam
    · refine Or.inr fun h0 ↦ hμU ?_
      ext i; simpa [h0] using (hU i).symm
    · refine Or.inr fun h0 ↦ hμL ?_
      ext i; simpa [h0] using (hL i).symm
  · rintro ⟨lam, μ, hne, hvec⟩
    refine ⟨lam, fun i ↦ μ ⟨i.1, by omega⟩, fun i ↦ μ ⟨n + i.1, by omega⟩, ?_,
      isFritzJohnMultipliersVec_iff.mp hvec⟩
    rcases hne with hlam | hμ
    · exact Or.inl hlam
    · right
      by_cases hU : (fun i : Fin n ↦ μ ⟨i.1, by omega⟩) ≠ 0
      · exact Or.inl hU
      · push Not at hU
        refine Or.inr fun hL ↦ hμ ?_
        ext j
        by_cases hj : j.1 < n
        · exact congr_fun hU ⟨j.1, hj⟩
        · have hj' : n + (j.1 - n) = j.1 := by omega
          have hidx : (⟨n + (j.1 - n), by omega⟩ : Fin (2 * n)) = j := Fin.ext hj'
          rw [← hidx]
          exact congr_fun hL ⟨j.1 - n, by omega⟩

/-- Equivalence between `Papers.arxiv_2407_04436.IsCriticalPoint` and existence of multipliers
`(lam, μ) ∈ ℝ₊ᵐ × ℝ₊^{2n}` with `lam ≠ 0` satisfying
`IsFritzJohnMultipliersVec lb ub ψ zStar lam μ`. -/
theorem isCriticalPoint_iff_vec {lb ub zStar : EuclideanSpace ℝ (Fin n)}
    {ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} :
    IsCriticalPoint lb ub ψ zStar ↔
      ∃ (lam : Fin m → ℝ) (μ : Fin (2 * n) → ℝ),
        lam ≠ 0 ∧ IsFritzJohnMultipliersVec lb ub ψ zStar lam μ := by
  constructor
  · rintro ⟨lam, μU, μL, hlam, hFJ⟩
    obtain ⟨μ, _, _, hvec⟩ := isFritzJohnMultipliers_iff_vec.mp hFJ
    exact ⟨lam, μ, hlam, hvec⟩
  · rintro ⟨lam, μ, hlam, hvec⟩
    exact ⟨lam, fun i ↦ μ ⟨i.1, by omega⟩, fun i ↦ μ ⟨n + i.1, by omega⟩, hlam,
      isFritzJohnMultipliersVec_iff.mp hvec⟩

/-- Every locally weakly efficient solution of `(MOP_BC)` with `m ≥ 1` differentiable objectives
at `zStar` is a critical point. -/
theorem isCriticalPoint_of_isLocallyWeaklyEfficient [NeZero m]
    {lb ub zStar : EuclideanSpace ℝ (Fin n)} {ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    (hloc : Multiobjective.IsLocallyWeaklyEfficient (boxSet lb ub) ψ zStar)
    (hdiff : ∀ k : Fin m, DifferentiableAt ℝ (fun y ↦ ψ y k) zStar) :
    IsCriticalPoint lb ub ψ zStar := by
  obtain ⟨lam, μU, μL, hsum, hFJ⟩ :=
    exists_criticalMultipliers_of_isLocallyWeaklyEfficient hloc hdiff
  refine ⟨lam, μU, μL, ?_, hFJ⟩
  intro h0
  simp [h0] at hsum

/-- Every weakly efficient solution of `(MOP_BC)` with `m ≥ 1` differentiable objectives at
`zStar` is a critical point. -/
theorem isCriticalPoint_of_isWeaklyEfficient [NeZero m]
    {lb ub zStar : EuclideanSpace ℝ (Fin n)} {ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    (hW : Multiobjective.IsWeaklyEfficient (boxSet lb ub) ψ zStar)
    (hdiff : ∀ k : Fin m, DifferentiableAt ℝ (fun y ↦ ψ y k) zStar) :
    IsCriticalPoint lb ub ψ zStar :=
  isCriticalPoint_of_isLocallyWeaklyEfficient hW.isLocallyWeaklyEfficient hdiff

/-- Every locally weakly efficient solution of `(MOP_BC)` with `m ≥ 1` differentiable objectives
at `zStar` is a Fritz–John point. -/
theorem isFritzJohnPoint_of_isLocallyWeaklyEfficient [NeZero m]
    {lb ub zStar : EuclideanSpace ℝ (Fin n)} {ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    (hloc : Multiobjective.IsLocallyWeaklyEfficient (boxSet lb ub) ψ zStar)
    (hdiff : ∀ k : Fin m, DifferentiableAt ℝ (fun y ↦ ψ y k) zStar) :
    IsFritzJohnPoint lb ub ψ zStar :=
  (isCriticalPoint_of_isLocallyWeaklyEfficient hloc hdiff).isFritzJohnPoint

/-- First-order Fritz–John necessary condition for weak efficiency: every weakly efficient
solution of `(MOP_BC)` with `m ≥ 1` differentiable objectives at `zStar` satisfies the Fritz–John
conditions with nonzero multipliers. -/
theorem isFritzJohnPoint_of_isWeaklyEfficient [NeZero m]
    {lb ub zStar : EuclideanSpace ℝ (Fin n)} {ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    (hW : Multiobjective.IsWeaklyEfficient (boxSet lb ub) ψ zStar)
    (hdiff : ∀ k : Fin m, DifferentiableAt ℝ (fun y ↦ ψ y k) zStar) :
    IsFritzJohnPoint lb ub ψ zStar :=
  (isCriticalPoint_of_isWeaklyEfficient hW hdiff).isFritzJohnPoint

/-- First-order Fritz–John necessary condition in concatenated `Fin (2 * n) → ℝ` form: every
weakly efficient solution of `(MOP_BC)` with `m ≥ 1` differentiable objectives at `zStar` admits
multipliers `(lam, μ)` with `(lam, μ) ≠ 0` satisfying `IsFritzJohnMultipliersVec`. -/
theorem exists_fritzJohnMultipliersVec_of_isWeaklyEfficient [NeZero m]
    {lb ub zStar : EuclideanSpace ℝ (Fin n)} {ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    (hW : Multiobjective.IsWeaklyEfficient (boxSet lb ub) ψ zStar)
    (hdiff : ∀ k : Fin m, DifferentiableAt ℝ (fun y ↦ ψ y k) zStar) :
    ∃ (lam : Fin m → ℝ) (μ : Fin (2 * n) → ℝ),
      (lam ≠ 0 ∨ μ ≠ 0) ∧ IsFritzJohnMultipliersVec lb ub ψ zStar lam μ :=
  isFritzJohnPoint_iff_vec.mp (isFritzJohnPoint_of_isWeaklyEfficient hW hdiff)

/-! ### Convex and strictly convex sufficiency of criticality -/

/-- First-order gradient subgradient inequality for a convex function differentiable at `zStar` on
a convex set `S`: for every `z ∈ S`, `inner ℝ (∇ f zStar) (z - zStar) ≤ f z - f zStar`. -/
private lemma inner_gradient_le_sub_of_convexOn {S : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {zStar z : EuclideanSpace ℝ (Fin n)}
    (hconv : ConvexOn ℝ S f) (hzStar : zStar ∈ S) (hz : z ∈ S)
    (hdiff : DifferentiableAt ℝ f zStar) :
    inner ℝ (∇ f zStar) (z - zStar) ≤ f z - f zStar := by
  let g : ℝ → ℝ := fun t ↦ f (zStar + t • (z - zStar))
  have hγ : HasDerivAt (fun t : ℝ ↦ zStar + t • (z - zStar)) (z - zStar) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (z - zStar)).const_add zStar
  have hg_deriv : HasDerivAt g (inner ℝ (∇ f zStar) (z - zStar)) 0 :=
    hdiff.hasGradientAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ (by simp)
  have hslope := hg_deriv.tendsto_slope_zero_right
  have hbound : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ • (g (0 + t) - g 0) ≤ f z - f zStar := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    rw [zero_add, smul_eq_mul, inv_mul_le_iff₀ ht.1]
    have hpt : zStar + t • (z - zStar) = (1 - t) • zStar + t • z := by
      rw [smul_sub, sub_smul, one_smul]; abel
    have hle : g t ≤ (1 - t) * f zStar + t * f z := by
      dsimp [g]
      rw [hpt]
      exact hconv.2 hzStar hz (by linarith [ht.2]) ht.1.le (by ring)
    have hg0 : g 0 = f zStar := by simp [g]
    rw [hg0]
    linarith
  exact le_of_tendsto hslope hbound

/-- First-order strict gradient subgradient inequality for a strictly convex function
differentiable at `zStar` on a convex set `S`: for every `z ∈ S` with `z ≠ zStar`,
`inner ℝ (∇ f zStar) (z - zStar) < f z - f zStar`. -/
private lemma inner_gradient_lt_sub_of_strictConvexOn {S : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {zStar z : EuclideanSpace ℝ (Fin n)}
    (hconv : StrictConvexOn ℝ S f) (hzStar : zStar ∈ S) (hz : z ∈ S) (hne : z ≠ zStar)
    (hdiff : DifferentiableAt ℝ f zStar) :
    inner ℝ (∇ f zStar) (z - zStar) < f z - f zStar := by
  let mid : EuclideanSpace ℝ (Fin n) := (1 / 2 : ℝ) • zStar + (1 / 2 : ℝ) • z
  have hmid_mem : mid ∈ S :=
    hconv.1 hzStar hz (by norm_num) (by norm_num) (by norm_num)
  have hmid_lt : f mid < (1 / 2 : ℝ) * f zStar + (1 / 2 : ℝ) * f z :=
    hconv.2 hzStar hz hne.symm (by norm_num) (by norm_num) (by norm_num)
  have hle_mid := inner_gradient_le_sub_of_convexOn hconv.convexOn hzStar hmid_mem hdiff
  have hmid_sub : mid - zStar = (1 / 2 : ℝ) • (z - zStar) := by
    dsimp [mid]
    rw [smul_sub]
    module
  rw [hmid_sub, inner_smul_right] at hle_mid
  linarith

/-- Convex sufficiency of criticality: if every objective `ψ · k` is convex on `boxSet lb ub` and
differentiable at a critical point `zStar`, then `zStar` is globally weakly efficient for
`(MOP_BC)`. -/
theorem isWeaklyEfficient_of_isCriticalPoint_convex
    {lb ub zStar : EuclideanSpace ℝ (Fin n)} {ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    (hcrit : IsCriticalPoint lb ub ψ zStar)
    (hconv : ∀ k : Fin m, ConvexOn ℝ (boxSet lb ub) (fun z ↦ ψ z k))
    (hdiff : ∀ k : Fin m, DifferentiableAt ℝ (fun z ↦ ψ z k) zStar) :
    Multiobjective.IsWeaklyEfficient (boxSet lb ub) ψ zStar := by
  obtain ⟨lam, μU, μL, hlam_ne, hFJ⟩ := hcrit
  have hpos : ∃ k₀ : Fin m, 0 < lam k₀ := by
    by_contra hall
    push Not at hall
    apply hlam_ne
    ext k
    exact le_antisymm (hall k) (hFJ.lam_nonneg k)
  refine Multiobjective.isWeaklyEfficient_of_isMinOn_weightedObj hFJ.mem hFJ.lam_nonneg hpos ?_
  intro z hz
  change Multiobjective.weightedObj lam ψ zStar ≤ Multiobjective.weightedObj lam ψ z
  simp only [Multiobjective.weightedObj_apply]
  have hvi := hFJ.sum_inner_nonneg hz
  have hsum_le : ∑ k : Fin m, lam k * inner ℝ (∇ (fun y ↦ ψ y k) zStar) (z - zStar) ≤
      ∑ k : Fin m, lam k * (ψ z k - ψ zStar k) :=
    Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
      (inner_gradient_le_sub_of_convexOn (hconv k) hFJ.mem hz (hdiff k)) (hFJ.lam_nonneg k)
  have hsub : ∑ k : Fin m, lam k * (ψ z k - ψ zStar k) =
      (∑ k : Fin m, lam k * ψ z k) - ∑ k : Fin m, lam k * ψ zStar k := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  linarith

/-- Strict convexity sufficiency of criticality: if every objective `ψ · k` is strictly convex on
`boxSet lb ub` and differentiable at a critical point `zStar`, then `zStar` is globally Pareto
efficient for `(MOP_BC)`. -/
theorem isEfficient_of_isCriticalPoint_strictConvex
    {lb ub zStar : EuclideanSpace ℝ (Fin n)} {ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    (hcrit : IsCriticalPoint lb ub ψ zStar)
    (hconv : ∀ k : Fin m, StrictConvexOn ℝ (boxSet lb ub) (fun z ↦ ψ z k))
    (hdiff : ∀ k : Fin m, DifferentiableAt ℝ (fun z ↦ ψ z k) zStar) :
    Multiobjective.IsEfficient (boxSet lb ub) ψ zStar := by
  obtain ⟨lam, μU, μL, hlam_ne, hFJ⟩ := hcrit
  have hpos : ∃ k₀ : Fin m, 0 < lam k₀ := by
    by_contra hall
    push Not at hall
    apply hlam_ne
    ext k
    exact le_antisymm (hall k) (hFJ.lam_nonneg k)
  obtain ⟨k₀, hk₀⟩ := hpos
  refine Multiobjective.isEfficient_of_strictMinOn_weightedObj hFJ.mem hFJ.lam_nonneg ?_
  intro z hz hne
  simp only [Multiobjective.weightedObj_apply]
  have hvi := hFJ.sum_inner_nonneg hz
  have hterm_le : ∀ k ∈ (Finset.univ : Finset (Fin m)),
      lam k * inner ℝ (∇ (fun y ↦ ψ y k) zStar) (z - zStar) ≤
      lam k * (ψ z k - ψ zStar k) := fun k _ ↦
    mul_le_mul_of_nonneg_left
      (inner_gradient_le_sub_of_convexOn (hconv k).convexOn hFJ.mem hz (hdiff k))
      (hFJ.lam_nonneg k)
  have hterm_lt :
      lam k₀ * inner ℝ (∇ (fun y ↦ ψ y k₀) zStar) (z - zStar) <
      lam k₀ * (ψ z k₀ - ψ zStar k₀) :=
    mul_lt_mul_of_pos_left
      (inner_gradient_lt_sub_of_strictConvexOn (hconv k₀) hFJ.mem hz hne (hdiff k₀)) hk₀
  have hsum_lt :
      ∑ k : Fin m, lam k * inner ℝ (∇ (fun y ↦ ψ y k) zStar) (z - zStar) <
      ∑ k : Fin m, lam k * (ψ z k - ψ zStar k) :=
    Finset.sum_lt_sum hterm_le ⟨k₀, Finset.mem_univ k₀, hterm_lt⟩
  have hsub : ∑ k : Fin m, lam k * (ψ z k - ψ zStar k) =
      (∑ k : Fin m, lam k * ψ z k) - ∑ k : Fin m, lam k * ψ zStar k := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  linarith

end OptimalityConditions

/-! ### Intended-domain non-vacuity witness -/

section Witness

/-- Strict convexity of `z ↦ ‖z‖ ^ 2` on a real inner product space. -/
private lemma strictConvexOn_norm_sq_euclid {n : ℕ} :
    StrictConvexOn ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin n))) (fun z ↦ ‖z‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  dsimp only
  rw [smul_eq_mul, smul_eq_mul, norm_add_sq_real, norm_smul, norm_smul,
    Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real]
  have hdiff_pos : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))
  have hdiff_eq : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * inner ℝ x y + ‖y‖ ^ 2 := norm_sub_sq_real x y
  have hid : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 -
      ((a * ‖x‖) ^ 2 + 2 * (a * (b * inner ℝ x y)) + (b * ‖y‖) ^ 2) =
      a * b * (‖x‖ ^ 2 - 2 * inner ℝ x y + ‖y‖ ^ 2) := by
    have ha' : a - a ^ 2 = a * b := by nlinarith
    have hb' : b - b ^ 2 = a * b := by nlinarith
    nlinarith
  rw [← hdiff_eq] at hid
  have hprod_pos : 0 < a * b * ‖x - y‖ ^ 2 := mul_pos (mul_pos ha hb) hdiff_pos
  linarith

/-- Concrete bi-objective quadratic problem on `[0, 2]² ⊂ ℝ²`:
`ψ₁(z) = ‖z‖²`, `ψ₂(z) = ‖z - (1, 1)‖²`. The midpoint `zStar = (1/2, 1/2)` is an interior
critical point and strictly Pareto efficient. -/
theorem exists_nontrivial_boxMOP_critical_witness :
    ∃ (lb ub zStar : EuclideanSpace ℝ (Fin 2))
      (ψ : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ),
      (∀ i, lb i < ub i) ∧
      zStar ∈ boxSet lb ub ∧
      (∀ k, Differentiable ℝ (fun z ↦ ψ z k)) ∧
      (∀ k, StrictConvexOn ℝ (boxSet lb ub) (fun z ↦ ψ z k)) ∧
      IsCriticalPoint lb ub ψ zStar ∧
      Multiobjective.IsEfficient (boxSet lb ub) ψ zStar := by
  let lb : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 0]
  let ub : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![2, 2]
  let e1 : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 1]
  let zStar : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1 / 2, 1 / 2]
  let ψ : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ := fun z k ↦
    if k = 0 then ‖z‖ ^ 2 else ‖z - e1‖ ^ 2
  have hbox : zStar ∈ boxSet lb ub := fun i ↦ by
    fin_cases i <;> simp [lb, ub, zStar] <;> norm_num
  have hdiff : ∀ k : Fin 2, Differentiable ℝ (fun z ↦ ψ z k) := fun k ↦ by
    fin_cases k
    · change Differentiable ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2)
      exact fun z ↦ (hasStrictFDerivAt_norm_sq z).hasFDerivAt.differentiableAt
    · change Differentiable ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z - e1‖ ^ 2)
      exact fun z ↦ ((hasStrictFDerivAt_norm_sq (z - e1)).hasFDerivAt.comp z
        ((hasFDerivAt_id z).sub (hasFDerivAt_const e1 z))).differentiableAt
  have hsc : ∀ k : Fin 2, StrictConvexOn ℝ (boxSet lb ub) (fun z ↦ ψ z k) := fun k ↦ by
    fin_cases k
    · change StrictConvexOn ℝ (boxSet lb ub) (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2)
      exact strictConvexOn_norm_sq_euclid.subset (Set.subset_univ _) (convex_boxSet lb ub)
    · change StrictConvexOn ℝ (boxSet lb ub) (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z - e1‖ ^ 2)
      refine ⟨convex_boxSet lb ub, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
      dsimp only
      have hne : x - e1 ≠ y - e1 := fun h ↦ hxy (sub_left_injective h)
      have hsub : a • x + b • y - e1 = a • (x - e1) + b • (y - e1) := by
        rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, hab, one_smul]
      rw [hsub]
      exact strictConvexOn_norm_sq_euclid.2 (Set.mem_univ _) (Set.mem_univ _) hne ha hb hab
  have hgrad0 : ∇ (fun z ↦ ψ z 0) zStar = (2 : ℝ) • zStar := by
    have hhas : HasGradientAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2) ((2 : ℝ) • zStar)
        zStar := by
      rw [hasGradientAt_iff_hasFDerivAt]
      convert (hasStrictFDerivAt_norm_sq zStar).hasFDerivAt using 1
      ext v
      simp [map_smul, InnerProductSpace.toDual_apply_apply]
    exact hhas.gradient
  have hgrad1 : ∇ (fun z ↦ ψ z 1) zStar = (2 : ℝ) • (zStar - e1) := by
    have hfun : (fun z ↦ ψ z 1) = fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z - e1‖ ^ 2 := rfl
    rw [hfun]
    have hhas : HasGradientAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z - e1‖ ^ 2)
        ((2 : ℝ) • (zStar - e1)) zStar := by
      rw [hasGradientAt_iff_hasFDerivAt]
      have h1 := (hasStrictFDerivAt_norm_sq (zStar - e1)).hasFDerivAt
      have h2 := (hasFDerivAt_id (𝕜 := ℝ) zStar).sub (hasFDerivAt_const e1 zStar)
      refine (h1.comp zStar h2).congr_fderiv ?_
      ext v
      simp [InnerProductSpace.toDual_apply_apply]
    exact hhas.gradient
  have hcrit : IsCriticalPoint lb ub ψ zStar := by
    refine ⟨![1 / 2, 1 / 2], 0, 0, ?_, hbox, fun k ↦ by fin_cases k <;> norm_num,
      fun _ ↦ le_rfl, fun _ ↦ le_rfl, ?_, fun _ ↦ by simp, fun _ ↦ by simp⟩
    · intro h0
      have := congr_fun h0 0
      norm_num at this
    · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero, sub_zero, hgrad0, hgrad1]
      ext i
      fin_cases i <;> simp [zStar, e1] <;> norm_num
  exact ⟨lb, ub, zStar, ψ, fun i ↦ by fin_cases i <;> simp [lb, ub],
    hbox, hdiff, hsc, hcrit,
    isEfficient_of_isCriticalPoint_strictConvex hcrit hsc (fun k ↦ hdiff k zStar)⟩

end Witness

end Papers.arxiv_2407_04436
