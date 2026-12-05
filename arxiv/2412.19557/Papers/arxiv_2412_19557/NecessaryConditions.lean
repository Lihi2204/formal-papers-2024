module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duong Thi Viet An, Nguyen Van Tuyen, "On
   second-order optimality conditions for $C^{1,1}$ optimization problems via Lagrangian
   functions", arXiv:2412.19557, https://arxiv.org/abs/2412.19557. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import PaperLib.Optimization.VariationalAnalysis.TangentConeCalculus
public import Papers.arxiv_2412_19557.SecondOrderCalculus

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Second-Order Necessary Optimality Conditions for $C^{1,1}$ Constrained Optimization

Formalization of Section 3 of `arXiv:2412.19557`: constrained $C^{1,1}$ optimization problems
`(P1)` with finite inequality and equality constraints, isolated local solutions of order 2,
metric subregularity constraint qualification (MSCQ) implying the Abadie constraint qualification
(ACQ), Lagrange multipliers, and second-order necessary optimality conditions via the limiting
second-order subdifferential of the Lagrangian.

## Main declarations

- `Papers.arxiv_2412_19557.ConstrainedProblem`,
  `Papers.arxiv_2412_19557.ConstrainedProblem.toNonlinearProgram`:
  nonlinear program `(P1)` with inequality constraints $g_i(x) \le 0$ and equality constraints
  $h_j(x) = 0$, and canonical bridge to `Optimization.NonlinearProgram`.
- `Papers.arxiv_2412_19557.ConstrainedProblem.IsIsolatedLocalSolOrder2`,
  `Papers.arxiv_2412_19557.ConstrainedProblem.isIsolatedLocalSolOrder2_iff_nonneg`:
  isolated local solution of order 2 and its non-strict quadratic-growth characterization.
- `Papers.arxiv_2412_19557.ConstrainedProblem.HasMSCQ`,
  `Papers.arxiv_2412_19557.ConstrainedProblem.posTangentConeAt_eq_linearizedCone_of_mscq`:
  metric subregularity constraint qualification and Proposition 3.3 (MSCQ implies ACQ under
  pointwise differentiability).
- `Papers.arxiv_2412_19557.ConstrainedProblem.lagrangian`,
  `Papers.arxiv_2412_19557.ConstrainedProblem.lagrangeMultipliers`,
  `Papers.arxiv_2412_19557.ConstrainedProblem.activeMultiplierSet`:
  Lagrangian function, multiplier set $\Lambda(\bar{x})$, and active-multiplier set $X^0$.
- `Papers.arxiv_2412_19557.ConstrainedProblem.secondOrder_necessary_part1`,
  `Papers.arxiv_2412_19557.ConstrainedProblem.secondOrder_necessary_part2`,
  `Papers.arxiv_2412_19557.ConstrainedProblem.secondOrder_necessary_part3`,
  `Papers.arxiv_2412_19557.ConstrainedProblem.secondOrder_necessary`:
  Theorem 3.5 (first-order multiplier existence and second-order necessary optimality conditions
  for local minimizers and isolated local solutions of order 2).

## Source correspondence

Anchored to `main.tex` (`arXiv:2412.19557`, Section 3):
- Problem `(P1)`, feasible set $X$,
  active index set $I^0(x)$, and critical cone $C(x)$: `ConstrainedProblem`, `feasibleSet`,
  `activeIndexSet`, `criticalCone`.
- Definition 3.1: `IsIsolatedLocalSolOrder2`,
  `isIsolatedLocalSolOrder2_iff_nonneg`.
- Definition 3.2: `HasMSCQ`.
- Proposition 3.3: `posTangentConeAt_eq_linearizedCone_of_mscq`.
- Definition 3.4: `lagrangian`, `lagrangeMultipliers`, `IsStationaryPoint`.
- Theorem 3.5: `secondOrder_necessary`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Topology BigOperators InnerProductSpace ContDiff NNReal

namespace Papers.arxiv_2412_19557

private lemma toDual_eq_innerSL {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (g : H) : InnerProductSpace.toDual ℝ H g = innerSL ℝ g := by
  ext v; rfl

/-! ### 1. Problem Formulation `(P1)` and Cones -/

/-- A finite-constraint nonlinear optimization problem `(P1)` on `H` minimizing `obj x` subject
to `ineqCon i x ≤ 0` (`i : Fin m`) and `eqCon j x = 0` (`j : Fin p`). -/
@[ext]
structure ConstrainedProblem (H : Type*) (m p : ℕ) where
  /-- Objective function $f : H \to \mathbb{R}$. -/
  obj : H → ℝ
  /-- Inequality constraint functions $g_i : H \to \mathbb{R}$ ($g_i(x) \le 0$). -/
  ineqCon : Fin m → H → ℝ
  /-- Equality constraint functions $h_j : H \to \mathbb{R}$ ($h_j(x) = 0$). -/
  eqCon : Fin p → H → ℝ

namespace ConstrainedProblem

section Basic

variable {H : Type*} {m p : ℕ}

/-- Canonical bridge to `Optimization.NonlinearProgram`, negating `ineqCon` to match
`0 ≤ P.ineqCon i x`. -/
def toNonlinearProgram (P : ConstrainedProblem H m p) :
    Optimization.NonlinearProgram H (Fin p) (Fin m) where
  obj := P.obj
  eqCon := P.eqCon
  ineqCon := fun i x ↦ -P.ineqCon i x

/-- Feasibility predicate: $g_i(x) \le 0$ for all $i$ and $h_j(x) = 0$ for all $j$. -/
def IsFeasible (P : ConstrainedProblem H m p) (x : H) : Prop :=
  (∀ i : Fin m, P.ineqCon i x ≤ 0) ∧ (∀ j : Fin p, P.eqCon j x = 0)

/-- Definitional unfolding of `ConstrainedProblem.IsFeasible`. -/
theorem isFeasible_def (P : ConstrainedProblem H m p) (x : H) :
    P.IsFeasible x = ((∀ i : Fin m, P.ineqCon i x ≤ 0) ∧ (∀ j : Fin p, P.eqCon j x = 0)) := rfl

/-- Logical characterization of `ConstrainedProblem.IsFeasible`. -/
@[simp, grind =]
theorem isFeasible_iff (P : ConstrainedProblem H m p) (x : H) :
    P.IsFeasible x ↔ (∀ i : Fin m, P.ineqCon i x ≤ 0) ∧ (∀ j : Fin p, P.eqCon j x = 0) :=
  Iff.rfl

/-- Feasibility agrees with `Optimization.NonlinearProgram.IsFeasible`. -/
theorem toNonlinearProgram_isFeasible_iff (P : ConstrainedProblem H m p) (x : H) :
    P.toNonlinearProgram.IsFeasible x ↔ P.IsFeasible x := by
  simp [Optimization.NonlinearProgram.isFeasible_iff, toNonlinearProgram, isFeasible_iff, and_comm]

/-- The feasible set $X := \{x \in H \mid g_i(x) \le 0, h_j(x) = 0\}$. -/
def feasibleSet (P : ConstrainedProblem H m p) : Set H := {x | P.IsFeasible x}

/-- Definitional unfolding of `ConstrainedProblem.feasibleSet`. -/
theorem feasibleSet_def (P : ConstrainedProblem H m p) :
    P.feasibleSet = {x | P.IsFeasible x} := rfl

/-- Membership characterization for `ConstrainedProblem.feasibleSet`. -/
@[simp, grind =]
theorem mem_feasibleSet_iff (P : ConstrainedProblem H m p) {x : H} :
    x ∈ P.feasibleSet ↔ P.IsFeasible x := Iff.rfl

/-- The active inequality index set $I^0(x) := \{i \in \{1, \dots, m\} \mid g_i(x) = 0\}$. -/
noncomputable def activeIndexSet (P : ConstrainedProblem H m p) (x : H) : Finset (Fin m) :=
  Finset.univ.filter fun i ↦ P.ineqCon i x = 0

/-- Definitional unfolding of `ConstrainedProblem.activeIndexSet`. -/
theorem activeIndexSet_def (P : ConstrainedProblem H m p) (x : H) :
    P.activeIndexSet x = Finset.univ.filter fun i ↦ P.ineqCon i x = 0 := rfl

/-- Membership characterization for `ConstrainedProblem.activeIndexSet`. -/
@[simp, grind =]
theorem mem_activeIndexSet_iff (P : ConstrainedProblem H m p) {x : H} {i : Fin m} :
    i ∈ P.activeIndexSet x ↔ P.ineqCon i x = 0 := by
  simp [activeIndexSet]

/-- Inactive inequality constraints at a feasible point are strictly negative. -/
theorem IsFeasible.ineqCon_lt_zero {P : ConstrainedProblem H m p} {x : H} (hx : P.IsFeasible x)
    {i : Fin m} (hi : i ∉ P.activeIndexSet x) : P.ineqCon i x < 0 := by
  rw [mem_activeIndexSet_iff] at hi
  exact lt_of_le_of_ne (hx.1 i) hi

/-- Every constraint function of a $C^{1,1}$ problem is $C^{1,1}$. -/
def IsC11Problem [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : ConstrainedProblem H m p) : Prop :=
  IsC11 P.obj ∧ (∀ i : Fin m, IsC11 (P.ineqCon i)) ∧ (∀ j : Fin p, IsC11 (P.eqCon j))

/-- The Lagrangian function
$\mathcal{L}(x, \lambda, \mu) = f(x) + \sum_{i \in I} \lambda_i g_i(x) +
  \sum_{j \in J} \mu_j h_j(x)$. -/
def lagrangian (P : ConstrainedProblem H m p) (x : H) (lam : Fin m → ℝ) (mu : Fin p → ℝ) : ℝ :=
  P.obj x + (∑ i : Fin m, lam i * P.ineqCon i x) + (∑ j : Fin p, mu j * P.eqCon j x)

/-- Definitional unfolding of `ConstrainedProblem.lagrangian`. -/
theorem lagrangian_def (P : ConstrainedProblem H m p) (x : H) (lam : Fin m → ℝ) (mu : Fin p → ℝ) :
    P.lagrangian x lam mu =
      P.obj x + (∑ i : Fin m, lam i * P.ineqCon i x) + (∑ j : Fin p, mu j * P.eqCon j x) := rfl

/-- Evaluation lemma for `ConstrainedProblem.lagrangian`. -/
@[simp, grind =]
theorem lagrangian_apply (P : ConstrainedProblem H m p) (x : H) (lam : Fin m → ℝ) (mu : Fin p → ℝ) :
    P.lagrangian x lam mu =
      P.obj x + (∑ i : Fin m, lam i * P.ineqCon i x) + (∑ j : Fin p, mu j * P.eqCon j x) := rfl

/-- Bridge between `ConstrainedProblem.lagrangian` and
`Optimization.NonlinearProgram.lagrangian`. -/
theorem toNonlinearProgram_lagrangian_eq (P : ConstrainedProblem H m p) (x : H)
    (lam : Fin m → ℝ) (mu : Fin p → ℝ) :
    P.toNonlinearProgram.lagrangian x (-mu) lam = P.lagrangian x lam mu := by
  simp only [Optimization.NonlinearProgram.lagrangian_apply, toNonlinearProgram, lagrangian_apply,
    Pi.neg_apply, neg_mul, mul_neg, Finset.sum_neg_distrib, sub_neg_eq_add]
  abel

/-- Active-multiplier restricted feasible set $X^0$ appearing in Theorem 3.5(ii)–(iii):
points $x \in H$ satisfying $h_j(x) = 0$ for all $j \in J$, $g_i(x) = 0$ whenever
$i \in I^0(\bar{x})$ and $\bar{\lambda}_i > 0$, and $g_i(x) \le 0$ otherwise. -/
noncomputable def activeMultiplierSet (P : ConstrainedProblem H m p) (xBar : H) (lam : Fin m → ℝ) :
    Set H :=
  {x | (∀ j : Fin p, P.eqCon j x = 0) ∧
    (∀ i : Fin m, if i ∈ P.activeIndexSet xBar ∧ 0 < lam i then P.ineqCon i x = 0
      else P.ineqCon i x ≤ 0)}

/-- Definitional unfolding of `ConstrainedProblem.activeMultiplierSet`. -/
theorem activeMultiplierSet_def (P : ConstrainedProblem H m p) (xBar : H) (lam : Fin m → ℝ) :
    P.activeMultiplierSet xBar lam =
      {x | (∀ j : Fin p, P.eqCon j x = 0) ∧
        (∀ i : Fin m, if i ∈ P.activeIndexSet xBar ∧ 0 < lam i then P.ineqCon i x = 0
          else P.ineqCon i x ≤ 0)} := rfl

/-- Membership characterization for `ConstrainedProblem.activeMultiplierSet`. -/
@[simp, grind =]
theorem mem_activeMultiplierSet_iff (P : ConstrainedProblem H m p) {xBar : H}
    {lam : Fin m → ℝ} {x : H} :
    x ∈ P.activeMultiplierSet xBar lam ↔
      (∀ j : Fin p, P.eqCon j x = 0) ∧
      (∀ i : Fin m, if i ∈ P.activeIndexSet xBar ∧ 0 < lam i then P.ineqCon i x = 0
        else P.ineqCon i x ≤ 0) := Iff.rfl

/-- $X^0 \subseteq X$: every point in the active-multiplier restricted set is feasible. -/
theorem activeMultiplierSet_subset_feasibleSet (P : ConstrainedProblem H m p) (xBar : H)
    (lam : Fin m → ℝ) :
    P.activeMultiplierSet xBar lam ⊆ P.feasibleSet := by
  intro x hx
  refine ⟨fun i ↦ ?_, hx.1⟩
  have hi := hx.2 i
  split_ifs at hi with hcond
  · exact hi.le
  · exact hi

end Basic

section ConesAndOptimality

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {m p : ℕ}

/-- The linearized feasible cone $L(\bar{x}, X)$ at $\bar{x}$: directions $v \in H$ with
$\langle \nabla g_i(\bar{x}), v \rangle \le 0$ for $i \in I^0(\bar{x})$ and
$\langle \nabla h_j(\bar{x}), v \rangle = 0$ for $j \in J$. -/
def linearizedCone (P : ConstrainedProblem H m p) (x : H) : Set H :=
  {v | (∀ i ∈ P.activeIndexSet x, ⟪gradient (P.ineqCon i) x, v⟫_ℝ ≤ 0) ∧
    (∀ j : Fin p, ⟪gradient (P.eqCon j) x, v⟫_ℝ = 0)}

/-- Definitional unfolding of `ConstrainedProblem.linearizedCone`. -/
theorem linearizedCone_def (P : ConstrainedProblem H m p) (x : H) :
    P.linearizedCone x =
      {v | (∀ i ∈ P.activeIndexSet x, ⟪gradient (P.ineqCon i) x, v⟫_ℝ ≤ 0) ∧
        (∀ j : Fin p, ⟪gradient (P.eqCon j) x, v⟫_ℝ = 0)} := rfl

/-- Membership characterization for `ConstrainedProblem.linearizedCone`. -/
@[simp, grind =]
theorem mem_linearizedCone_iff (P : ConstrainedProblem H m p) {x v : H} :
    v ∈ P.linearizedCone x ↔
      (∀ i ∈ P.activeIndexSet x, ⟪gradient (P.ineqCon i) x, v⟫_ℝ ≤ 0) ∧
      (∀ j : Fin p, ⟪gradient (P.eqCon j) x, v⟫_ℝ = 0) := Iff.rfl

/-- The cone of critical directions $C(x)$ at $x$: directions $v \in L(x, X)$ additionally
satisfying $\langle \nabla f(x), v \rangle = 0$. -/
def criticalCone (P : ConstrainedProblem H m p) (x : H) : Set H :=
  {v | ⟪gradient P.obj x, v⟫_ℝ = 0 ∧ v ∈ P.linearizedCone x}

/-- Definitional unfolding of `ConstrainedProblem.criticalCone`. -/
theorem criticalCone_def (P : ConstrainedProblem H m p) (x : H) :
    P.criticalCone x = {v | ⟪gradient P.obj x, v⟫_ℝ = 0 ∧ v ∈ P.linearizedCone x} := rfl

/-- Membership characterization for `ConstrainedProblem.criticalCone`. -/
@[simp, grind =]
theorem mem_criticalCone_iff (P : ConstrainedProblem H m p) {x v : H} :
    v ∈ P.criticalCone x ↔
      ⟪gradient P.obj x, v⟫_ℝ = 0 ∧
      (∀ i ∈ P.activeIndexSet x, ⟪gradient (P.ineqCon i) x, v⟫_ℝ ≤ 0) ∧
      (∀ j : Fin p, ⟪gradient (P.eqCon j) x, v⟫_ℝ = 0) := Iff.rfl

end ConesAndOptimality

section MetricSubregularity

variable {H : Type*} [NormedAddCommGroup H] {m p : ℕ}

/-- **Definition 3.1**: $\bar{x} \in X$ is an *isolated local solution of order $2$* of `(P1)` if
there exist $\rho > 0$ and a neighborhood $U \in \mathcal{N}(\bar{x})$ such that
$f(x) > f(\bar{x}) + \frac{1}{2}\rho \|x - \bar{x}\|^2$ for all $x \in X \cap U$ with
$x \neq \bar{x}$. -/
def IsIsolatedLocalSolOrder2 (P : ConstrainedProblem H m p) (xBar : H) : Prop :=
  xBar ∈ P.feasibleSet ∧ ∃ ρ > (0 : ℝ), ∃ U ∈ 𝓝 xBar,
    ∀ x ∈ P.feasibleSet ∩ U, x ≠ xBar →
      P.obj xBar + (1 / 2 : ℝ) * ρ * ‖x - xBar‖ ^ 2 < P.obj x

/-- Definitional unfolding of `ConstrainedProblem.IsIsolatedLocalSolOrder2`. -/
theorem isIsolatedLocalSolOrder2_def (P : ConstrainedProblem H m p) (xBar : H) :
    P.IsIsolatedLocalSolOrder2 xBar =
      (xBar ∈ P.feasibleSet ∧ ∃ ρ > (0 : ℝ), ∃ U ∈ 𝓝 xBar,
        ∀ x ∈ P.feasibleSet ∩ U, x ≠ xBar →
          P.obj xBar + (1 / 2 : ℝ) * ρ * ‖x - xBar‖ ^ 2 < P.obj x) := rfl

/-- Non-strict quadratic-growth characterization of isolated local solutions of order 2
(equation `(ils_order 2a)` in Section 3). -/
theorem isIsolatedLocalSolOrder2_iff_nonneg (P : ConstrainedProblem H m p) (xBar : H) :
    P.IsIsolatedLocalSolOrder2 xBar ↔
      xBar ∈ P.feasibleSet ∧ ∃ ρBar > (0 : ℝ), ∃ V ∈ 𝓝 xBar,
        ∀ x ∈ P.feasibleSet ∩ V,
          P.obj xBar + (1 / 2 : ℝ) * ρBar * ‖x - xBar‖ ^ 2 ≤ P.obj x := by
  constructor
  · rintro ⟨hxBar, ρ, hρ, U, hU, hgt⟩
    refine ⟨hxBar, ρ, hρ, U, hU, fun x hx ↦ ?_⟩
    by_cases hxeq : x = xBar
    · subst hxeq; simp
    · exact (hgt x hx hxeq).le
  · rintro ⟨hxBar, ρBar, hρBar, V, hV, hge⟩
    refine ⟨hxBar, ρBar / 2, half_pos hρBar, V, hV, fun x hx hne ↦ ?_⟩
    have hnorm : 0 < ‖x - xBar‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    have hlt : (1 / 2 : ℝ) * (ρBar / 2) * ‖x - xBar‖ ^ 2 <
        (1 / 2 : ℝ) * ρBar * ‖x - xBar‖ ^ 2 := by nlinarith
    linarith [hge x hx]

/-- Every isolated local solution of order 2 is a local minimizer on the feasible set. -/
theorem IsIsolatedLocalSolOrder2.isLocalMinOn {P : ConstrainedProblem H m p} {xBar : H}
    (h : P.IsIsolatedLocalSolOrder2 xBar) : IsLocalMinOn P.obj P.feasibleSet xBar := by
  rcases (P.isIsolatedLocalSolOrder2_iff_nonneg xBar).mp h with ⟨_, ρBar, hρBar, V, hV, hge⟩
  rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
  filter_upwards [hV] with x hxV hxX
  have hnonneg : 0 ≤ (1 / 2 : ℝ) * ρBar * ‖x - xBar‖ ^ 2 := by positivity
  linarith [hge x ⟨hxX, hxV⟩]

/-! ### 2. Metric Subregularity (MSCQ) and Abadie Constraint Qualification (Proposition 3.3) -/

/-- **Definition 3.2**: The *metric subregularity constraint qualification* (MSCQ) holds at
$\bar{x} \in X$ if there exist $U \in \mathcal{N}(\bar{x})$ and $\kappa > 0$ such that
$\mathrm{dist}(x, X) \le \kappa (\sum_{i \in I} \max\{g_i(x), 0\} + \sum_{j \in J} |h_j(x)|)$
for all $x \in U$. -/
def HasMSCQ (P : ConstrainedProblem H m p) (xBar : H) : Prop :=
  xBar ∈ P.feasibleSet ∧ ∃ U ∈ 𝓝 xBar, ∃ κ > (0 : ℝ),
    ∀ x ∈ U, Metric.infDist x P.feasibleSet ≤
      κ * ((∑ i : Fin m, max (P.ineqCon i x) 0) + (∑ j : Fin p, |P.eqCon j x|))

/-- Definitional unfolding of `ConstrainedProblem.HasMSCQ`. -/
theorem hasMSCQ_def (P : ConstrainedProblem H m p) (xBar : H) :
    P.HasMSCQ xBar =
      (xBar ∈ P.feasibleSet ∧ ∃ U ∈ 𝓝 xBar, ∃ κ > (0 : ℝ),
        ∀ x ∈ U, Metric.infDist x P.feasibleSet ≤
          κ * ((∑ i : Fin m, max (P.ineqCon i x) 0) + (∑ j : Fin p, |P.eqCon j x|))) := rfl

end MetricSubregularity

section FirstAndSecondOrderNecessary

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {m p : ℕ}

private lemma tendsto_slope_of_hasGradientAt {φ : H → ℝ} {xBar v : H}
    (hφ : DifferentiableAt ℝ φ xBar) {t : ℕ → ℝ} {vSeq : ℕ → H}
    (ht_pos : ∀ k, 0 < t k) (ht0 : Tendsto t atTop (𝓝 0)) (hv : Tendsto vSeq atTop (𝓝 v)) :
    Tendsto (fun k ↦ (φ (xBar + t k • vSeq k) - φ xBar) / t k) atTop
      (𝓝 ⟪gradient φ xBar, v⟫_ℝ) := by
  have hgrad := hφ.hasGradientAt
  rw [hasGradientAt_iff_hasFDerivAt, toDual_eq_innerSL, hasFDerivAt_iff_tendsto] at hgrad
  have hstep_tendsto : Tendsto (fun k ↦ xBar + t k • vSeq k) atTop (𝓝 xBar) := by
    simpa using tendsto_const_nhds.add (ht0.smul hv)
  have hcomp := hgrad.comp hstep_tendsto
  rw [tendsto_zero_iff_norm_tendsto_zero] at hcomp
  have hquot_zero : Tendsto (fun k ↦
      (φ (xBar + t k • vSeq k) - φ xBar - ⟪gradient φ xBar, t k • vSeq k⟫_ℝ) / t k)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero
      (g := fun k ↦ ‖xBar + t k • vSeq k - xBar‖⁻¹ *
        ‖φ (xBar + t k • vSeq k) - φ xBar -
          (innerSL ℝ (gradient φ xBar)) (xBar + t k • vSeq k - xBar)‖ *
        ‖vSeq k‖)
      (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) ?_
    · rw [Real.norm_eq_abs, abs_div, abs_of_pos (ht_pos k)]
      have hdiff : xBar + t k • vSeq k - xBar = t k • vSeq k := add_sub_cancel_left xBar _
      have h1 : ‖xBar + t k • vSeq k - xBar‖⁻¹ *
          ‖φ (xBar + t k • vSeq k) - φ xBar -
            (innerSL ℝ (gradient φ xBar)) (xBar + t k • vSeq k - xBar)‖ *
          ‖vSeq k‖ =
          |φ (xBar + t k • vSeq k) - φ xBar - ⟪gradient φ xBar, t k • vSeq k⟫_ℝ| / t k := by
        rw [hdiff, norm_smul, Real.norm_of_nonneg (ht_pos k).le, innerSL_apply_apply,
          Real.norm_eq_abs]
        by_cases hvk : ‖vSeq k‖ = 0
        · have hvk0 : vSeq k = 0 := norm_eq_zero.mp hvk
          simp [hvk0]
        · rw [mul_inv, mul_comm (t k)⁻¹ (‖vSeq k‖)⁻¹]
          field_simp [hvk, (ht_pos k).ne']
      rw [← h1]
    · simpa using hcomp.mul hv.norm
  have hlin : Tendsto (fun k ↦ ⟪gradient φ xBar, vSeq k⟫_ℝ) atTop (𝓝 ⟪gradient φ xBar, v⟫_ℝ) :=
    tendsto_const_nhds.inner hv
  have hsum := hquot_zero.add hlin
  rw [zero_add] at hsum
  refine hsum.congr fun k ↦ ?_
  rw [inner_smul_right]
  field_simp [(ht_pos k).ne']
  ring

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∑ i ∈ s, f i k) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simpa [Finset.sum_insert ha] using
      (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- The contingent cone $T(\bar{x}, X)$ is always contained in the linearized cone $L(\bar{x}, X)$
when the constraints are differentiable at $\bar{x} \in X$. -/
theorem posTangentConeAt_subset_linearizedCone (P : ConstrainedProblem H m p) {xBar : H}
    (hxBar : xBar ∈ P.feasibleSet)
    (hg : ∀ i : Fin m, DifferentiableAt ℝ (P.ineqCon i) xBar)
    (hh : ∀ j : Fin p, DifferentiableAt ℝ (P.eqCon j) xBar) :
    posTangentConeAt P.feasibleSet xBar ⊆ P.linearizedCone xBar := by
  intro v hv
  rw [VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos] at hv
  rcases hv with ⟨t, vSeq, ht_pos, ht0, hv_lim, hmemX⟩
  refine ⟨fun i hi ↦ ?_, fun j ↦ ?_⟩
  · have hslope := tendsto_slope_of_hasGradientAt (hg i) ht_pos ht0 hv_lim
    simp only [mem_activeIndexSet_iff] at hi
    rw [hi] at hslope
    refine le_of_tendsto' hslope fun k ↦ ?_
    exact div_nonpos_of_nonpos_of_nonneg (by simpa using (hmemX k).1 i) (ht_pos k).le
  · have hslope := tendsto_slope_of_hasGradientAt (hh j) ht_pos ht0 hv_lim
    rw [hxBar.2 j] at hslope
    have hzero : (fun k ↦ (P.eqCon j (xBar + t k • vSeq k) - 0) / t k) = fun _ ↦ 0 := by
      ext k
      simp [(hmemX k).2 j]
    rw [hzero] at hslope
    exact tendsto_nhds_unique hslope tendsto_const_nhds

/-- **Proposition 3.3**: Assume that the constraint functions $g_i$ ($i \in I$)
and $h_j$ ($j \in J$) are differentiable at $\bar{x} \in X$. If MSCQ holds at $\bar{x}$, then the
Abadie constraint qualification (ACQ) holds at $\bar{x}$, i.e., $T(\bar{x}, X) = L(\bar{x}, X)$. -/
theorem posTangentConeAt_eq_linearizedCone_of_mscq (P : ConstrainedProblem H m p) {xBar : H}
    (hg : ∀ i : Fin m, DifferentiableAt ℝ (P.ineqCon i) xBar)
    (hh : ∀ j : Fin p, DifferentiableAt ℝ (P.eqCon j) xBar)
    (hmscq : P.HasMSCQ xBar) :
    posTangentConeAt P.feasibleSet xBar = P.linearizedCone xBar := by
  rcases hmscq with ⟨hxBar, U, hU, κ, hκ, hbound⟩
  refine Subset.antisymm (P.posTangentConeAt_subset_linearizedCone hxBar hg hh) fun v hv ↦ ?_
  rw [VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos]
  let t : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have ht_pos : ∀ k, 0 < t k := fun k ↦ by dsimp [t]; positivity
  have ht0 : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let xSeq : ℕ → H := fun k ↦ xBar + t k • v
  have hx_lim : Tendsto xSeq atTop (𝓝 xBar) := by
    simpa [xSeq] using tendsto_const_nhds.add (ht0.smul (tendsto_const_nhds (x := v)))
  have hineq_tendsto : ∀ i : Fin m,
      Tendsto (fun k ↦ max (P.ineqCon i (xSeq k)) 0 / t k) atTop (𝓝 0) := by
    intro i
    by_cases hi : i ∈ P.activeIndexSet xBar
    · have hslope := tendsto_slope_of_hasGradientAt (hg i) ht_pos ht0
        (tendsto_const_nhds (x := v))
      simp only [mem_activeIndexSet_iff] at hi
      rw [hi] at hslope
      simp only [sub_zero] at hslope
      have hmax_lim : Tendsto (fun k ↦ max (P.ineqCon i (xSeq k)) 0 / t k) atTop
          (𝓝 (max ⟪gradient (P.ineqCon i) xBar, v⟫_ℝ 0)) := by
        have hcongr : (fun k ↦ max (P.ineqCon i (xSeq k)) 0 / t k) =
            fun k ↦ max (P.ineqCon i (xSeq k) / t k) 0 := by
          ext k
          rcases le_total (P.ineqCon i (xSeq k)) 0 with ha | ha
          · simp [max_eq_right ha, div_nonpos_of_nonpos_of_nonneg ha (ht_pos k).le]
          · simp [max_eq_left ha, div_nonneg ha (ht_pos k).le]
        rw [hcongr]
        exact hslope.max tendsto_const_nhds
      have hi' : i ∈ P.activeIndexSet xBar := by simp [mem_activeIndexSet_iff, hi]
      rwa [max_eq_right (hv.1 i hi')] at hmax_lim
    · have hlt : P.ineqCon i xBar < 0 := hxBar.ineqCon_lt_zero hi
      have hev_neg : ∀ᶠ k in atTop, P.ineqCon i (xSeq k) < 0 :=
        ((hg i).continuousAt.tendsto.comp hx_lim).eventually (Iio_mem_nhds hlt)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev_neg] with k hk
      simp [max_eq_right hk.le]
  have heq_tendsto : ∀ j : Fin p,
      Tendsto (fun k ↦ |P.eqCon j (xSeq k)| / t k) atTop (𝓝 0) := by
    intro j
    have hslope := tendsto_slope_of_hasGradientAt (hh j) ht_pos ht0
      (tendsto_const_nhds (x := v))
    rw [hxBar.2 j] at hslope
    simp only [sub_zero] at hslope
    have habs : Tendsto (fun k ↦ |P.eqCon j (xSeq k) / t k|) atTop (𝓝 |0|) := by
      simpa [hv.2 j] using hslope.abs
    rw [abs_zero] at habs
    refine habs.congr fun k ↦ ?_
    rw [abs_div, abs_of_pos (ht_pos k)]
  have hdist_div : Tendsto (fun k ↦ Metric.infDist (xSeq k) P.feasibleSet / t k) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hrhs : Tendsto (fun k ↦
        κ * ((∑ i : Fin m, max (P.ineqCon i (xSeq k)) 0 / t k) +
          (∑ j : Fin p, |P.eqCon j (xSeq k)| / t k))) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul
        ((tendsto_finset_sum_zero Finset.univ _ fun i _ ↦ hineq_tendsto i).add
          (tendsto_finset_sum_zero Finset.univ _ fun j _ ↦ heq_tendsto j))
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hx_lim.eventually hU)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hrhs
    filter_upwards [eventually_ge_atTop N] with k hk
    rw [Real.norm_of_nonneg (div_nonneg Metric.infDist_nonneg (ht_pos k).le),
      div_le_iff₀ (ht_pos k)]
    calc Metric.infDist (xSeq k) P.feasibleSet
        ≤ κ * ((∑ i : Fin m, max (P.ineqCon i (xSeq k)) 0) +
            (∑ j : Fin p, |P.eqCon j (xSeq k)|)) := hbound (xSeq k) (hN k hk)
      _ = κ * ((∑ i : Fin m, max (P.ineqCon i (xSeq k)) 0 / t k) +
            (∑ j : Fin p, |P.eqCon j (xSeq k)| / t k)) * t k := by
          simp only [← Finset.sum_div]
          field_simp [(ht_pos k).ne']
  have hex_z : ∀ k : ℕ, ∃ z ∈ P.feasibleSet,
      dist z (xSeq k) < Metric.infDist (xSeq k) P.feasibleSet + (t k) ^ 2 := by
    intro k
    obtain ⟨z, hz, hlt⟩ := (Metric.infDist_lt_iff ⟨xBar, hxBar⟩).mp
      (lt_add_of_pos_right _ (sq_pos_of_pos (ht_pos k)))
    exact ⟨z, hz, by rwa [dist_comm]⟩
  choose zSeq hz_mem hz_dist using hex_z
  let wSeq : ℕ → H := fun k ↦ v + (t k)⁻¹ • (zSeq k - xSeq k)
  refine ⟨t, wSeq, ht_pos, ht0, ?_, fun k ↦ ?_⟩
  · have herr : Tendsto (fun k ↦ (t k)⁻¹ • (zSeq k - xSeq k)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        (by simpa using hdist_div.add ht0)
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (ht_pos k).le), inv_mul_eq_div,
        ← dist_eq_norm]
      have h1 := (hz_dist k).le
      rw [div_le_iff₀ (ht_pos k), add_mul, div_mul_cancel₀ _ (ht_pos k).ne', ← sq]
      exact h1
    simpa [wSeq] using tendsto_const_nhds.add herr
  · have hw_eq : xBar + t k • wSeq k = zSeq k := by
      dsimp only [wSeq, xSeq]
      rw [smul_add, smul_smul, mul_inv_cancel₀ (ht_pos k).ne', one_smul]
      abel
    rw [hw_eq]
    exact hz_mem k

/-! ### 3. Lagrangian, Multipliers $\Lambda(\bar{x})$, and Theorem 3.5 -/

/-- Global $C^{1,1}$ regularity of `fun x ↦ P.lagrangian x lam mu` for a $C^{1,1}$ problem. -/
theorem IsC11Problem.lagrangian {P : ConstrainedProblem H m p} (hP : P.IsC11Problem)
    (lam : Fin m → ℝ) (mu : Fin p → ℝ) :
    IsC11 (fun x ↦ P.lagrangian x lam mu) := by
  simp only [lagrangian_apply]
  exact (hP.1.add (IsC11.sum Finset.univ fun i _ ↦ (hP.2.1 i).const_smul (lam i))).add
    (IsC11.sum Finset.univ fun j _ ↦ (hP.2.2 j).const_smul (mu j))

/-- Gradient formula for `fun x ↦ P.lagrangian x lam mu`. -/
theorem gradient_lagrangian (P : ConstrainedProblem H m p) {x : H} (lam : Fin m → ℝ)
    (mu : Fin p → ℝ) (hf : DifferentiableAt ℝ P.obj x)
    (hg : ∀ i : Fin m, DifferentiableAt ℝ (P.ineqCon i) x)
    (hh : ∀ j : Fin p, DifferentiableAt ℝ (P.eqCon j) x) :
    gradient (fun y ↦ P.lagrangian y lam mu) x =
      gradient P.obj x + (∑ i : Fin m, lam i • gradient (P.ineqCon i) x) +
        (∑ j : Fin p, mu j • gradient (P.eqCon j) x) := by
  have h1 : HasFDerivAt (fun y ↦ P.obj y + ∑ i : Fin m, lam i * P.ineqCon i y)
      (innerSL ℝ (gradient P.obj x + ∑ i : Fin m, lam i • gradient (P.ineqCon i) x)) x := by
    have hobj := hf.hasGradientAt
    rw [hasGradientAt_iff_hasFDerivAt, toDual_eq_innerSL] at hobj
    have hsum : HasFDerivAt (fun y ↦ ∑ i : Fin m, lam i * P.ineqCon i y)
        (innerSL ℝ (∑ i : Fin m, lam i • gradient (P.ineqCon i) x)) x := by
      have hterm : ∀ i ∈ (Finset.univ : Finset (Fin m)),
          HasFDerivAt (fun y ↦ lam i * P.ineqCon i y)
            (innerSL ℝ (lam i • gradient (P.ineqCon i) x)) x := by
        intro i _
        have hi := (hg i).hasGradientAt
        rw [hasGradientAt_iff_hasFDerivAt, toDual_eq_innerSL] at hi
        simpa only [map_smul] using hi.const_mul (lam i)
      simpa only [map_sum] using HasFDerivAt.fun_sum hterm
    simpa only [map_add] using hobj.fun_add hsum
  have h2 : HasFDerivAt (fun y ↦ ∑ j : Fin p, mu j * P.eqCon j y)
      (innerSL ℝ (∑ j : Fin p, mu j • gradient (P.eqCon j) x)) x := by
    have hterm : ∀ j ∈ (Finset.univ : Finset (Fin p)),
        HasFDerivAt (fun y ↦ mu j * P.eqCon j y)
          (innerSL ℝ (mu j • gradient (P.eqCon j) x)) x := by
      intro j _
      have hj := (hh j).hasGradientAt
      rw [hasGradientAt_iff_hasFDerivAt, toDual_eq_innerSL] at hj
      simpa only [map_smul] using hj.const_mul (mu j)
    simpa only [map_sum] using HasFDerivAt.fun_sum hterm
  have htot : HasGradientAt (fun y ↦ P.lagrangian y lam mu)
      (gradient P.obj x + (∑ i : Fin m, lam i • gradient (P.ineqCon i) x) +
        (∑ j : Fin p, mu j • gradient (P.eqCon j) x)) x := by
    rw [hasGradientAt_iff_hasFDerivAt, toDual_eq_innerSL]
    simpa only [lagrangian_apply, map_add] using h1.fun_add h2
  exact htot.gradient

/-- **Definition 3.4**: The set of Lagrange multipliers $\Lambda(\bar{x})$ of `(P1)` at
$\bar{x} \in X$: pairs $(\bar{\lambda}, \bar{\mu}) \in \mathbb{R}^m_+ \times \mathbb{R}^p$
satisfying $\nabla_x \mathcal{L}(\bar{x}, \bar{\lambda}, \bar{\mu}) = 0$ and
$\bar{\lambda}_i g_i(\bar{x}) = 0$ for all $i \in I$. -/
def lagrangeMultipliers (P : ConstrainedProblem H m p) (xBar : H) :
    Set ((Fin m → ℝ) × (Fin p → ℝ)) :=
  {p | (∀ i : Fin m, 0 ≤ p.1 i) ∧
    gradient (fun x ↦ P.lagrangian x p.1 p.2) xBar = 0 ∧
    (∀ i : Fin m, p.1 i * P.ineqCon i xBar = 0)}

/-- Definitional unfolding of `ConstrainedProblem.lagrangeMultipliers`. -/
theorem lagrangeMultipliers_def (P : ConstrainedProblem H m p) (xBar : H) :
    P.lagrangeMultipliers xBar =
      {p | (∀ i : Fin m, 0 ≤ p.1 i) ∧
        gradient (fun x ↦ P.lagrangian x p.1 p.2) xBar = 0 ∧
        (∀ i : Fin m, p.1 i * P.ineqCon i xBar = 0)} := rfl

/-- Membership characterization for `ConstrainedProblem.lagrangeMultipliers`. -/
@[simp, grind =]
theorem mem_lagrangeMultipliers_iff (P : ConstrainedProblem H m p) {xBar : H}
    {lam : Fin m → ℝ} {mu : Fin p → ℝ} :
    (lam, mu) ∈ P.lagrangeMultipliers xBar ↔
      (∀ i : Fin m, 0 ≤ lam i) ∧
      gradient (fun x ↦ P.lagrangian x lam mu) xBar = 0 ∧
      (∀ i : Fin m, lam i * P.ineqCon i xBar = 0) := Iff.rfl

/-- A feasible point $\bar{x} \in X$ is *stationary* for `(P1)` if
$\Lambda(\bar{x}) \neq \emptyset$. -/
def IsStationaryPoint (P : ConstrainedProblem H m p) (xBar : H) : Prop :=
  xBar ∈ P.feasibleSet ∧ (P.lagrangeMultipliers xBar).Nonempty

/-- Definitional unfolding of `ConstrainedProblem.IsStationaryPoint`. -/
theorem isStationaryPoint_def (P : ConstrainedProblem H m p) (xBar : H) :
    P.IsStationaryPoint xBar = (xBar ∈ P.feasibleSet ∧ (P.lagrangeMultipliers xBar).Nonempty) :=
  rfl

/-- For any `(lam, mu) ∈ Λ(xBar)` and `x ∈ X^0`, the Lagrangian difference equals the objective
difference $\mathcal{L}(x, \bar{\lambda}, \bar{\mu}) -
\mathcal{L}(\bar{x}, \bar{\lambda}, \bar{\mu}) = f(x) - f(\bar{x})$. -/
theorem lagrangian_sub_eq_obj_sub_of_mem_activeMultiplierSet (P : ConstrainedProblem H m p)
    {xBar x : H} (hxBar : xBar ∈ P.feasibleSet) {lam : Fin m → ℝ} {mu : Fin p → ℝ}
    (hmult : (lam, mu) ∈ P.lagrangeMultipliers xBar)
    (hx : x ∈ P.activeMultiplierSet xBar lam) :
    P.lagrangian x lam mu - P.lagrangian xBar lam mu = P.obj x - P.obj xBar := by
  have hsum_lam_x : ∑ i : Fin m, lam i * P.ineqCon i x = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hact : i ∈ P.activeIndexSet xBar
    · rcases eq_or_lt_of_le (hmult.1 i) with h0 | hpos
      · have hlam0 : 0 = lam i := h0
        rw [← hlam0, zero_mul]
      · have hgi := hx.2 i
        split_ifs at hgi with hcond
        · simp [hgi]
        · exact False.elim (hcond ⟨hact, hpos⟩)
    · have hne : P.ineqCon i xBar ≠ 0 := by simpa [mem_activeIndexSet_iff] using hact
      have hlam0 : lam i = 0 := (mul_eq_zero.mp (hmult.2.2 i)).resolve_right hne
      simp [hlam0]
  have hsum_lam_xBar : ∑ i : Fin m, lam i * P.ineqCon i xBar = 0 :=
    Finset.sum_eq_zero fun i _ ↦ hmult.2.2 i
  have hsum_mu_x : ∑ j : Fin p, mu j * P.eqCon j x = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by simp [hx.1 j]
  have hsum_mu_xBar : ∑ j : Fin p, mu j * P.eqCon j xBar = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by simp [hxBar.2 j]
  simp [lagrangian_apply, hsum_lam_x, hsum_lam_xBar, hsum_mu_x, hsum_mu_xBar]

/-- **Theorem 3.5 (i)**: If $\bar{x} \in X$ is a local minimizer of
`(P1)` and MSCQ holds at $\bar{x}$, then $\langle \nabla f(\bar{x}), v \rangle \ge 0$ for every
$v \in T(\bar{x}, X)$, and consequently $\Lambda(\bar{x})$ is nonempty. -/
theorem secondOrder_necessary_part1 (P : ConstrainedProblem H m p) {xBar : H}
    (hf : DifferentiableAt ℝ P.obj xBar)
    (hg : ∀ i : Fin m, DifferentiableAt ℝ (P.ineqCon i) xBar)
    (hh : ∀ j : Fin p, DifferentiableAt ℝ (P.eqCon j) xBar)
    (hmin : IsLocalMinOn P.obj P.feasibleSet xBar)
    (hmscq : P.HasMSCQ xBar) :
    (∀ v ∈ posTangentConeAt P.feasibleSet xBar, 0 ≤ ⟪gradient P.obj xBar, v⟫_ℝ) ∧
      (P.lagrangeMultipliers xBar).Nonempty := by
  have hxBar : xBar ∈ P.feasibleSet := hmscq.1
  have htan : ∀ v ∈ posTangentConeAt P.feasibleSet xBar, 0 ≤ ⟪gradient P.obj xBar, v⟫_ℝ := by
    intro v hv
    rw [VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos] at hv
    rcases hv with ⟨t, vSeq, ht_pos, ht0, hv_lim, hmemX⟩
    have hx_tendsto : Tendsto (fun k ↦ xBar + t k • vSeq k) atTop (𝓝 xBar) := by
      simpa using tendsto_const_nhds.add (ht0.smul hv_lim)
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hmin
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hx_tendsto.eventually hmin)
    have hslope := tendsto_slope_of_hasGradientAt hf ht_pos ht0 hv_lim
    refine ge_of_tendsto (hslope.comp (tendsto_add_atTop_nat N)) (Eventually.of_forall fun k ↦ ?_)
    exact div_nonneg
      (sub_nonneg.mpr (hN (k + N) (Nat.le_add_left N k) (hmemX (k + N))))
      (ht_pos (k + N)).le
  refine ⟨htan, ?_⟩
  have hacq := P.posTangentConeAt_eq_linearizedCone_of_mscq hg hh hmscq
  let κ := {i : Fin m // i ∈ P.activeIndexSet xBar} ⊕ (Fin p ⊕ Fin p)
  let fDual : κ → StrongDual ℝ H := fun s ↦ match s with
    | Sum.inl i => innerSL ℝ (-gradient (P.ineqCon i.1) xBar)
    | Sum.inr (Sum.inl j) => innerSL ℝ (gradient (P.eqCon j) xBar)
    | Sum.inr (Sum.inr j) => innerSL ℝ (-gradient (P.eqCon j) xBar)
  have hfarkas_hyp : ∀ v : H, (∀ s : κ, 0 ≤ fDual s v) →
      0 ≤ (innerSL ℝ (gradient P.obj xBar)) v := by
    intro v hv
    have hv_lin : v ∈ P.linearizedCone xBar := by
      refine ⟨fun i hi ↦ ?_, fun j ↦ ?_⟩
      · have h1 := hv (Sum.inl ⟨i, hi⟩)
        simp only [fDual, innerSL_apply_apply, inner_neg_left] at h1
        linarith
      · have h1 := hv (Sum.inr (Sum.inl j))
        have h2 := hv (Sum.inr (Sum.inr j))
        simp only [fDual, innerSL_apply_apply, inner_neg_left] at h1 h2
        linarith
    rw [← hacq] at hv_lin
    simpa [innerSL_apply_apply] using htan v hv_lin
  obtain ⟨c, hc_nonneg, hc_sum⟩ :=
    Optimization.exists_nonneg_sum_smul_eq_of_forall_nonneg fDual
      (innerSL ℝ (gradient P.obj xBar)) hfarkas_hyp
  classical
  let lam : Fin m → ℝ := fun i ↦ if hi : i ∈ P.activeIndexSet xBar then c (Sum.inl ⟨i, hi⟩) else 0
  let mu : Fin p → ℝ := fun j ↦
    c (Sum.inr (Sum.inr j)) - c (Sum.inr (Sum.inl j))
  refine ⟨(lam, mu), fun i ↦ ?_, ?_, fun i ↦ ?_⟩
  · dsimp only [lam]
    split_ifs with hi
    · exact hc_nonneg (Sum.inl ⟨i, hi⟩)
    · exact le_rfl
  · rw [P.gradient_lagrangian lam mu hf hg hh]
    apply (InnerProductSpace.toDual ℝ H).injective
    rw [map_zero, map_add, map_add, map_sum, map_sum]
    simp only [toDual_eq_innerSL, map_smul]
    have hsum_ineq : (∑ i : Fin m, lam i • innerSL ℝ (gradient (P.ineqCon i) xBar)) =
        -(∑ i : {i : Fin m // i ∈ P.activeIndexSet xBar},
          c (Sum.inl i) • fDual (Sum.inl i)) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun i : Fin m ↦ i ∈ P.activeIndexSet xBar)]
      have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i ∉ P.activeIndexSet xBar),
          lam i • innerSL ℝ (gradient (P.ineqCon i) xBar) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          dsimp only [lam]
          split_ifs
          exact zero_smul _ _
      have hfilter : Finset.univ.filter (fun i : Fin m ↦ i ∈ P.activeIndexSet xBar) =
          P.activeIndexSet xBar := by ext i; simp
      rw [h0, add_zero, hfilter, ← Finset.sum_coe_sort (P.activeIndexSet xBar),
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hlam_i : lam i.1 = c (Sum.inl i) := by
        dsimp only [lam]
        split_ifs with h
        · rfl
        · exact False.elim (h i.2)
      rw [hlam_i]
      dsimp only [fDual]
      rw [map_neg, smul_neg, neg_neg]
    have hsum_eq : (∑ j : Fin p, mu j • innerSL ℝ (gradient (P.eqCon j) xBar)) =
        -(∑ j : Fin p, c (Sum.inr (Sum.inl j)) • fDual (Sum.inr (Sum.inl j))) -
          (∑ j : Fin p, c (Sum.inr (Sum.inr j)) • fDual (Sum.inr (Sum.inr j))) := by
      rw [sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [mu, fDual, map_neg, smul_neg, sub_smul]
      abel
    rw [hsum_ineq, hsum_eq, ← hc_sum, Fintype.sum_sum_type, Fintype.sum_sum_type]
    abel
  · dsimp only [lam]
    split_ifs with hi
    · simp only [mem_activeIndexSet_iff] at hi
      rw [hi, mul_zero]
    · rw [zero_mul]

/-- **Theorem 3.5 (ii)**: For a $C^{1,1}$ problem `(P1)`, if
$\bar{x} \in X$ is a local minimizer and $(\bar{\lambda}, \bar{\mu}) \in \Lambda(\bar{x})$,
then for every $v \in T(\bar{x}, X^0)$, there exists
$z \in \partial^2 \mathcal{L}(\bar{x}, \bar{\lambda}, \bar{\mu})(v)$ with
$\langle z, v \rangle \ge 0$. -/
theorem secondOrder_necessary_part2 [FiniteDimensional ℝ H]
    (P : ConstrainedProblem H m p) (hP : P.IsC11Problem) {xBar : H}
    (hxBar : xBar ∈ P.feasibleSet)
    (hmin : IsLocalMinOn P.obj P.feasibleSet xBar)
    {lam : Fin m → ℝ} {mu : Fin p → ℝ}
    (hmult : (lam, mu) ∈ P.lagrangeMultipliers xBar)
    {v : H} (hv : v ∈ posTangentConeAt (P.activeMultiplierSet xBar lam) xBar) :
    ∃ z ∈ secondOrderSubdiff (fun x ↦ P.lagrangian x lam mu) xBar v, 0 ≤ ⟪z, v⟫_ℝ := by
  let L : H → ℝ := fun x ↦ P.lagrangian x lam mu
  have hL_c11 : IsC11 L := hP.lagrangian lam mu
  rw [VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos] at hv
  rcases hv with ⟨t, vSeq, ht_pos, ht0, hv_lim, hmemX0⟩
  let xSeq : ℕ → H := fun k ↦ xBar + t k • vSeq k
  have hx_lim : Tendsto xSeq atTop (𝓝 xBar) := by
    simpa [xSeq] using tendsto_const_nhds.add (ht0.smul hv_lim)
  rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hmin
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hx_lim.eventually hmin)
  have hA_claim : ∀ k : ℕ, ∃ w ∈ secondOrderSubdiff L
      (Classical.choose (secondOrder_taylor_c11 isOpen_univ (hL_c11.isC11On Set.univ)
        (Set.subset_univ (segment ℝ xBar (xBar + t (k + N) • v)))).1) v,
      L (xBar + t (k + N) • v) - L xBar ≤ (1 / 2 : ℝ) * (t (k + N)) ^ 2 * ⟪w, v⟫_ℝ := by
    intro k
    have h1 := (secondOrder_taylor_c11 isOpen_univ (hL_c11.isC11On Set.univ)
      (Set.subset_univ (segment ℝ xBar (xBar + t (k + N) • v)))).1
    set ξk := Classical.choose h1
    obtain ⟨_, z, hz, hineq⟩ := Classical.choose_spec h1
    have hdiff : xBar + t (k + N) • v - xBar = t (k + N) • v := add_sub_cancel_left xBar _
    rw [hmult.2.1, inner_zero_left, sub_zero] at hineq
    have hz' : z ∈ secondOrderSubdiff L ξk (t (k + N) • v) := by
      convert hz using 2
      exact hdiff.symm
    have hineq' : L (xBar + t (k + N) • v) - L xBar ≤
        (1 / 2 : ℝ) * ⟪z, t (k + N) • v⟫_ℝ := by
      convert hineq using 3
      exact hdiff.symm
    have hz_smul : z ∈ (fun w ↦ t (k + N) • w) '' secondOrderSubdiff L ξk v := by
      rwa [← secondOrderSubdiff_smul_nonneg isOpen_univ (hL_c11.isC11On Set.univ)
        (Set.mem_univ ξk) (ht_pos (k + N)).le v]
    rcases hz_smul with ⟨w, hw, rfl⟩
    refine ⟨w, hw, ?_⟩
    rw [inner_smul_left, inner_smul_right] at hineq'
    simp only [RCLike.conj_to_real] at hineq'
    nlinarith
  choose wSeq hw_mem hA_bound using hA_claim
  set ξSeq : ℕ → H := fun k ↦ Classical.choose (secondOrder_taylor_c11 isOpen_univ
    (hL_c11.isC11On Set.univ) (Set.subset_univ (segment ℝ xBar (xBar + t (k + N) • v)))).1
  obtain ⟨U, hU, K, hK⟩ := secondOrderSubdiff_locally_bounded isOpen_univ (hL_c11.isC11On Set.univ)
    (Set.mem_univ xBar)
  obtain ⟨K_lip, V_lip, hV_lip, hLip_L⟩ := hL_c11.2 xBar
  have hB_tendsto :
      Tendsto (fun k ↦ (L (xSeq (k + N)) - L (xBar + t (k + N) • v)) / (t (k + N)) ^ 2)
        atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hseg_lim : ∀ᶠ k in atTop, segment ℝ (xBar + t (k + N) • v) (xSeq (k + N)) ⊆ V_lip := by
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hV_lip
      have hy1 : Tendsto (fun k ↦ xBar + t (k + N) • v) atTop (𝓝 xBar) := by
        simpa using tendsto_const_nhds.add
          ((ht0.comp (tendsto_add_atTop_nat N)).smul (tendsto_const_nhds (x := v)))
      have hy2 : Tendsto (fun k ↦ xSeq (k + N)) atTop (𝓝 xBar) :=
        hx_lim.comp (tendsto_add_atTop_nat N)
      filter_upwards [hy1.eventually (Metric.ball_mem_nhds xBar hr),
        hy2.eventually (Metric.ball_mem_nhds xBar hr)] with k hk1 hk2
      exact (convex_ball xBar r).segment_subset hk1 hk2 |>.trans hball
    have hrhs : Tendsto (fun k ↦ (K_lip : ℝ) *
        (‖vSeq (k + N) - v‖ + ‖v‖) * ‖vSeq (k + N) - v‖) atTop (𝓝 0) := by
      have hv_sub : Tendsto (fun k ↦ ‖vSeq (k + N) - v‖) atTop (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp (hv_lim.comp (tendsto_add_atTop_nat N))
      simpa using (tendsto_const_nhds.mul (hv_sub.add tendsto_const_nhds)).mul hv_sub
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hrhs
    filter_upwards [hseg_lim] with k hseg_k
    set a := xBar + t (k + N) • v
    set b := xSeq (k + N)
    set d := b - a
    have hd_eq : d = t (k + N) • (vSeq (k + N) - v) := by
      dsimp only [d, b, a, xSeq]
      rw [add_sub_add_left_eq_sub, ← smul_sub]
    let φ : ℝ → ℝ := fun s ↦ L (a + s • d)
    have hφ_deriv : ∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivAt φ (⟪gradient L (a + s • d), d⟫_ℝ) s := fun s _ ↦ by
      have hgrad := (hL_c11.1.differentiable one_ne_zero (a + s • d)).hasGradientAt
      rw [hasGradientAt_iff_hasFDerivAt, toDual_eq_innerSL] at hgrad
      have hline : HasDerivAt (fun r : ℝ ↦ a + r • d) d s := by
        simpa using ((hasDerivAt_id s).smul_const d).const_add a
      have hcomp := hgrad.comp_hasDerivAt s hline
      simp only [Function.comp_def, innerSL_apply_apply] at hcomp
      exact hcomp
    obtain ⟨s₀, hs₀, hs₀_eq⟩ := exists_hasDerivAt_eq_slope φ (fun s ↦ ⟪gradient L (a + s • d), d⟫_ℝ)
      zero_lt_one (fun s hs ↦ (hφ_deriv s hs).continuousAt.continuousWithinAt)
      fun s hs ↦ hφ_deriv s (Ioo_subset_Icc_self hs)
    have hφ0 : φ 0 = L a := by simp [φ]
    have hφ1 : φ 1 = L b := by simp [φ, d]
    rw [hφ1, hφ0, sub_zero, div_one] at hs₀_eq
    set ζ := a + s₀ • d
    have hζ_mem : ζ ∈ segment ℝ a b := by
      rw [segment_eq_image']
      exact ⟨s₀, Ioo_subset_Icc_self hs₀, rfl⟩
    have hxBar_mem : xBar ∈ V_lip := mem_of_mem_nhds hV_lip
    have hgrad_lip : ‖gradient L ζ - gradient L xBar‖ ≤ (K_lip : ℝ) * ‖ζ - xBar‖ := by
      simpa [dist_eq_norm] using hLip_L.norm_sub_le (hseg_k hζ_mem) hxBar_mem
    have hζ_xBar : ‖ζ - xBar‖ ≤ t (k + N) * (‖vSeq (k + N) - v‖ + ‖v‖) := by
      have hdecomp : ζ - xBar = s₀ • d + (a - xBar) := by dsimp [ζ]; abel
      rw [hdecomp]
      calc ‖s₀ • d + (a - xBar)‖
          ≤ ‖s₀ • d‖ + ‖a - xBar‖ := norm_add_le _ _
        _ = s₀ * ‖d‖ + ‖t (k + N) • v‖ := by
            rw [norm_smul, Real.norm_of_nonneg hs₀.1.le]
            simp [a]
        _ ≤ 1 * (t (k + N) * ‖vSeq (k + N) - v‖) + t (k + N) * ‖v‖ := by
            rw [hd_eq, norm_smul, norm_smul, Real.norm_of_nonneg (ht_pos (k + N)).le, one_mul]
            linarith [mul_le_mul_of_nonneg_right hs₀.2.le
              (mul_nonneg (ht_pos (k + N)).le (norm_nonneg (vSeq (k + N) - v)))]
        _ = t (k + N) * (‖vSeq (k + N) - v‖ + ‖v‖) := by ring
    have hB_abs : |L b - L a| ≤ (K_lip : ℝ) * t (k + N) ^ 2 *
        (‖vSeq (k + N) - v‖ + ‖v‖) * ‖vSeq (k + N) - v‖ := by
      rw [← hs₀_eq]
      have hgrad0 : gradient L xBar = 0 := hmult.2.1
      have hinner_eq : ⟪gradient L ζ, d⟫_ℝ = ⟪gradient L ζ - gradient L xBar, d⟫_ℝ := by
        rw [hgrad0, sub_zero]
      rw [hinner_eq]
      have hpos_prod1 : 0 ≤ t (k + N) * ‖vSeq (k + N) - v‖ :=
        mul_nonneg (ht_pos (k + N)).le (norm_nonneg _)
      have hpos_prod2 : 0 ≤ (K_lip : ℝ) * (t (k + N) * (‖vSeq (k + N) - v‖ + ‖v‖)) :=
        mul_nonneg K_lip.coe_nonneg
          (mul_nonneg (ht_pos (k + N)).le (add_nonneg (norm_nonneg _) (norm_nonneg _)))
      calc |⟪gradient L ζ - gradient L xBar, d⟫_ℝ|
          ≤ ‖gradient L ζ - gradient L xBar‖ * ‖d‖ := abs_real_inner_le_norm _ _
        _ ≤ ((K_lip : ℝ) * (t (k + N) * (‖vSeq (k + N) - v‖ + ‖v‖))) *
              (t (k + N) * ‖vSeq (k + N) - v‖) := by
            rw [hd_eq, norm_smul, Real.norm_of_nonneg (ht_pos (k + N)).le]
            exact mul_le_mul (hgrad_lip.trans (mul_le_mul_of_nonneg_left hζ_xBar K_lip.coe_nonneg))
              le_rfl hpos_prod1 hpos_prod2
        _ = (K_lip : ℝ) * t (k + N) ^ 2 *
              (‖vSeq (k + N) - v‖ + ‖v‖) * ‖vSeq (k + N) - v‖ := by ring
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos (ht_pos (k + N))),
      div_le_iff₀ (sq_pos_of_pos (ht_pos (k + N)))]
    calc |L b - L a|
        ≤ (K_lip : ℝ) * t (k + N) ^ 2 *
            (‖vSeq (k + N) - v‖ + ‖v‖) * ‖vSeq (k + N) - v‖ := hB_abs
      _ = (K_lip : ℝ) * (‖vSeq (k + N) - v‖ + ‖v‖) * ‖vSeq (k + N) - v‖ *
            t (k + N) ^ 2 := by ring
  have hξ_tendsto : Tendsto ξSeq atTop (𝓝 xBar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (by simpa using (ht0.comp (tendsto_add_atTop_nat N)).mul_const ‖v‖)
    have hξ_seg := (Classical.choose_spec (secondOrder_taylor_c11 isOpen_univ
      (hL_c11.isC11On Set.univ) (Set.subset_univ (segment ℝ xBar (xBar + t (k + N) • v)))).1).1
    rcases (segment_eq_image' ℝ xBar (xBar + t (k + N) • v)).subset hξ_seg with ⟨s, hs, hs_eq⟩
    have hsub : ξSeq k - xBar = (s * t (k + N)) • v := by
      dsimp only [ξSeq]
      rw [← hs_eq, add_sub_cancel_left, add_sub_cancel_left, smul_smul]
    rw [hsub, norm_smul, Real.norm_of_nonneg (mul_nonneg hs.1 (ht_pos (k + N)).le)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (ht_pos (k + N)).le hs.2) (norm_nonneg v)
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hξ_tendsto.eventually hU)
  have hbdd : Bornology.IsBounded (Set.range (fun k ↦ wSeq (k + M))) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨(K : ℝ) * ‖v‖, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact hK (ξSeq (k + M)) (hM (k + M) (Nat.le_add_left M k)) v
      (wSeq (k + M)) (hw_mem (k + M))
  obtain ⟨zStar, _, φsub, hφ_mono, hφ_lim⟩ :=
    tendsto_subseq_of_bounded hbdd fun k ↦ Set.mem_range_self k
  refine ⟨zStar, secondOrderSubdiff_graph_closed isOpen_univ (hL_c11.isC11On Set.univ)
    (Set.mem_univ xBar)
    ((hξ_tendsto.comp (tendsto_add_atTop_nat M)).comp hφ_mono.tendsto_atTop)
    tendsto_const_nhds hφ_lim fun k ↦ hw_mem (φsub k + M), ?_⟩
  have hlim_rhs : Tendsto (fun k ↦ (1 / 2 : ℝ) * ⟪wSeq (φsub k + M), v⟫_ℝ +
      (L (xSeq (φsub k + M + N)) - L (xBar + t (φsub k + M + N) • v)) /
        (t (φsub k + M + N)) ^ 2) atTop (𝓝 ((1 / 2 : ℝ) * ⟪zStar, v⟫_ℝ)) := by
    simpa using (tendsto_const_nhds.mul (hφ_lim.inner tendsto_const_nhds)).add
      ((hB_tendsto.comp (tendsto_add_atTop_nat M)).comp hφ_mono.tendsto_atTop)
  have hnonneg_seq : ∀ k : ℕ, 0 ≤ (1 / 2 : ℝ) * ⟪wSeq (φsub k + M), v⟫_ℝ +
      (L (xSeq (φsub k + M + N)) - L (xBar + t (φsub k + M + N) • v)) /
        (t (φsub k + M + N)) ^ 2 := by
    intro k
    set idx := φsub k + M
    have hL_ge : 0 ≤ L (xSeq (idx + N)) - L xBar := by
      rw [P.lagrangian_sub_eq_obj_sub_of_mem_activeMultiplierSet hxBar hmult (hmemX0 (idx + N))]
      exact sub_nonneg.mpr (hN (idx + N) (Nat.le_add_left N idx)
        (P.activeMultiplierSet_subset_feasibleSet xBar lam (hmemX0 (idx + N))))
    have hdecomp : L (xSeq (idx + N)) - L xBar =
        (L (xBar + t (idx + N) • v) - L xBar) +
          (L (xSeq (idx + N)) - L (xBar + t (idx + N) • v)) := by ring
    have htsq : 0 < (t (idx + N)) ^ 2 := sq_pos_of_pos (ht_pos (idx + N))
    have hcomb : 0 ≤ ((1 / 2 : ℝ) * ⟪wSeq idx, v⟫_ℝ) * (t (idx + N)) ^ 2 +
        (L (xSeq (idx + N)) - L (xBar + t (idx + N) • v)) := by
      linarith [hA_bound idx]
    rw [← div_le_div_iff_of_pos_right htsq, zero_div, add_div,
      mul_div_cancel_right₀ _ htsq.ne'] at hcomb
    exact hcomb
  have hhalf := ge_of_tendsto hlim_rhs (Eventually.of_forall hnonneg_seq)
  linarith

/-- **Theorem 3.5 (iii)**: If $\bar{x} \in X$ is an isolated local
solution of order $2$ of `(P1)` and $(\bar{\lambda}, \bar{\mu}) \in \Lambda(\bar{x})$, then for
every $v \in T(\bar{x}, X^0) \setminus \{0\}$, there exists
$z \in \partial^2 \mathcal{L}(\bar{x}, \bar{\lambda}, \bar{\mu})(v)$ with
$\langle z, v \rangle > 0$. -/
theorem secondOrder_necessary_part3 [FiniteDimensional ℝ H]
    (P : ConstrainedProblem H m p) (hP : P.IsC11Problem) {xBar : H}
    (hiso : P.IsIsolatedLocalSolOrder2 xBar)
    {lam : Fin m → ℝ} {mu : Fin p → ℝ}
    (hmult : (lam, mu) ∈ P.lagrangeMultipliers xBar)
    {v : H} (hv : v ∈ posTangentConeAt (P.activeMultiplierSet xBar lam) xBar) (hv_ne : v ≠ 0) :
    ∃ z ∈ secondOrderSubdiff (fun x ↦ P.lagrangian x lam mu) xBar v, 0 < ⟪z, v⟫_ℝ := by
  rcases (P.isIsolatedLocalSolOrder2_iff_nonneg xBar).mp hiso with ⟨hxBar, ρBar, hρBar, V, hV, hge⟩
  let L : H → ℝ := fun x ↦ P.lagrangian x lam mu
  have hL_c11 : IsC11 L := hP.lagrangian lam mu
  rw [VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos] at hv
  rcases hv with ⟨t, vSeq, ht_pos, ht0, hv_lim, hmemX0⟩
  let xSeq : ℕ → H := fun k ↦ xBar + t k • vSeq k
  have hx_lim : Tendsto xSeq atTop (𝓝 xBar) := by
    simpa [xSeq] using tendsto_const_nhds.add (ht0.smul hv_lim)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hx_lim.eventually hV)
  have hA_claim : ∀ k : ℕ, ∃ w ∈ secondOrderSubdiff L
      (Classical.choose (secondOrder_taylor_c11 isOpen_univ (hL_c11.isC11On Set.univ)
        (Set.subset_univ (segment ℝ xBar (xBar + t (k + N) • v)))).1) v,
      L (xBar + t (k + N) • v) - L xBar ≤ (1 / 2 : ℝ) * (t (k + N)) ^ 2 * ⟪w, v⟫_ℝ := by
    intro k
    have h1 := (secondOrder_taylor_c11 isOpen_univ (hL_c11.isC11On Set.univ)
      (Set.subset_univ (segment ℝ xBar (xBar + t (k + N) • v)))).1
    set ξk := Classical.choose h1
    obtain ⟨_, z, hz, hineq⟩ := Classical.choose_spec h1
    have hdiff : xBar + t (k + N) • v - xBar = t (k + N) • v := add_sub_cancel_left xBar _
    rw [hmult.2.1, inner_zero_left, sub_zero] at hineq
    have hz' : z ∈ secondOrderSubdiff L ξk (t (k + N) • v) := by
      convert hz using 2
      exact hdiff.symm
    have hineq' : L (xBar + t (k + N) • v) - L xBar ≤
        (1 / 2 : ℝ) * ⟪z, t (k + N) • v⟫_ℝ := by
      convert hineq using 3
      exact hdiff.symm
    have hz_smul : z ∈ (fun w ↦ t (k + N) • w) '' secondOrderSubdiff L ξk v := by
      rwa [← secondOrderSubdiff_smul_nonneg isOpen_univ (hL_c11.isC11On Set.univ)
        (Set.mem_univ ξk) (ht_pos (k + N)).le v]
    rcases hz_smul with ⟨w, hw, rfl⟩
    refine ⟨w, hw, ?_⟩
    rw [inner_smul_left, inner_smul_right] at hineq'
    simp only [RCLike.conj_to_real] at hineq'
    nlinarith
  choose wSeq hw_mem hA_bound using hA_claim
  set ξSeq : ℕ → H := fun k ↦ Classical.choose (secondOrder_taylor_c11 isOpen_univ
    (hL_c11.isC11On Set.univ) (Set.subset_univ (segment ℝ xBar (xBar + t (k + N) • v)))).1
  obtain ⟨U, hU, K, hK⟩ := secondOrderSubdiff_locally_bounded isOpen_univ (hL_c11.isC11On Set.univ)
    (Set.mem_univ xBar)
  obtain ⟨K_lip, V_lip, hV_lip, hLip_L⟩ := hL_c11.2 xBar
  have hB_tendsto :
      Tendsto (fun k ↦ (L (xSeq (k + N)) - L (xBar + t (k + N) • v)) / (t (k + N)) ^ 2)
        atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hseg_lim : ∀ᶠ k in atTop, segment ℝ (xBar + t (k + N) • v) (xSeq (k + N)) ⊆ V_lip := by
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hV_lip
      have hy1 : Tendsto (fun k ↦ xBar + t (k + N) • v) atTop (𝓝 xBar) := by
        simpa using tendsto_const_nhds.add
          ((ht0.comp (tendsto_add_atTop_nat N)).smul (tendsto_const_nhds (x := v)))
      have hy2 : Tendsto (fun k ↦ xSeq (k + N)) atTop (𝓝 xBar) :=
        hx_lim.comp (tendsto_add_atTop_nat N)
      filter_upwards [hy1.eventually (Metric.ball_mem_nhds xBar hr),
        hy2.eventually (Metric.ball_mem_nhds xBar hr)] with k hk1 hk2
      exact (convex_ball xBar r).segment_subset hk1 hk2 |>.trans hball
    have hrhs : Tendsto (fun k ↦ (K_lip : ℝ) *
        (‖vSeq (k + N) - v‖ + ‖v‖) * ‖vSeq (k + N) - v‖) atTop (𝓝 0) := by
      have hv_sub : Tendsto (fun k ↦ ‖vSeq (k + N) - v‖) atTop (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp (hv_lim.comp (tendsto_add_atTop_nat N))
      simpa using (tendsto_const_nhds.mul (hv_sub.add tendsto_const_nhds)).mul hv_sub
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hrhs
    filter_upwards [hseg_lim] with k hseg_k
    set a := xBar + t (k + N) • v
    set b := xSeq (k + N)
    set d := b - a
    have hd_eq : d = t (k + N) • (vSeq (k + N) - v) := by
      dsimp only [d, b, a, xSeq]
      rw [add_sub_add_left_eq_sub, ← smul_sub]
    let φ : ℝ → ℝ := fun s ↦ L (a + s • d)
    have hφ_deriv : ∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivAt φ (⟪gradient L (a + s • d), d⟫_ℝ) s := fun s _ ↦ by
      have hgrad := (hL_c11.1.differentiable one_ne_zero (a + s • d)).hasGradientAt
      rw [hasGradientAt_iff_hasFDerivAt, toDual_eq_innerSL] at hgrad
      have hline : HasDerivAt (fun r : ℝ ↦ a + r • d) d s := by
        simpa using ((hasDerivAt_id s).smul_const d).const_add a
      have hcomp := hgrad.comp_hasDerivAt s hline
      simp only [Function.comp_def, innerSL_apply_apply] at hcomp
      exact hcomp
    obtain ⟨s₀, hs₀, hs₀_eq⟩ := exists_hasDerivAt_eq_slope φ (fun s ↦ ⟪gradient L (a + s • d), d⟫_ℝ)
      zero_lt_one (fun s hs ↦ (hφ_deriv s hs).continuousAt.continuousWithinAt)
      fun s hs ↦ hφ_deriv s (Ioo_subset_Icc_self hs)
    have hφ0 : φ 0 = L a := by simp [φ]
    have hφ1 : φ 1 = L b := by simp [φ, d]
    rw [hφ1, hφ0, sub_zero, div_one] at hs₀_eq
    set ζ := a + s₀ • d
    have hζ_mem : ζ ∈ segment ℝ a b := by
      rw [segment_eq_image']
      exact ⟨s₀, Ioo_subset_Icc_self hs₀, rfl⟩
    have hxBar_mem : xBar ∈ V_lip := mem_of_mem_nhds hV_lip
    have hgrad_lip : ‖gradient L ζ - gradient L xBar‖ ≤ (K_lip : ℝ) * ‖ζ - xBar‖ := by
      simpa [dist_eq_norm] using hLip_L.norm_sub_le (hseg_k hζ_mem) hxBar_mem
    have hζ_xBar : ‖ζ - xBar‖ ≤ t (k + N) * (‖vSeq (k + N) - v‖ + ‖v‖) := by
      have hdecomp : ζ - xBar = s₀ • d + (a - xBar) := by dsimp [ζ]; abel
      rw [hdecomp]
      calc ‖s₀ • d + (a - xBar)‖
          ≤ ‖s₀ • d‖ + ‖a - xBar‖ := norm_add_le _ _
        _ = s₀ * ‖d‖ + ‖t (k + N) • v‖ := by
            rw [norm_smul, Real.norm_of_nonneg hs₀.1.le]
            simp [a]
        _ ≤ 1 * (t (k + N) * ‖vSeq (k + N) - v‖) + t (k + N) * ‖v‖ := by
            rw [hd_eq, norm_smul, norm_smul, Real.norm_of_nonneg (ht_pos (k + N)).le, one_mul]
            linarith [mul_le_mul_of_nonneg_right hs₀.2.le
              (mul_nonneg (ht_pos (k + N)).le (norm_nonneg (vSeq (k + N) - v)))]
        _ = t (k + N) * (‖vSeq (k + N) - v‖ + ‖v‖) := by ring
    have hB_abs : |L b - L a| ≤ (K_lip : ℝ) * t (k + N) ^ 2 *
        (‖vSeq (k + N) - v‖ + ‖v‖) * ‖vSeq (k + N) - v‖ := by
      rw [← hs₀_eq]
      have hgrad0 : gradient L xBar = 0 := hmult.2.1
      have hinner_eq : ⟪gradient L ζ, d⟫_ℝ = ⟪gradient L ζ - gradient L xBar, d⟫_ℝ := by
        rw [hgrad0, sub_zero]
      rw [hinner_eq]
      have hpos_prod1 : 0 ≤ t (k + N) * ‖vSeq (k + N) - v‖ :=
        mul_nonneg (ht_pos (k + N)).le (norm_nonneg _)
      have hpos_prod2 : 0 ≤ (K_lip : ℝ) * (t (k + N) * (‖vSeq (k + N) - v‖ + ‖v‖)) :=
        mul_nonneg K_lip.coe_nonneg
          (mul_nonneg (ht_pos (k + N)).le (add_nonneg (norm_nonneg _) (norm_nonneg _)))
      calc |⟪gradient L ζ - gradient L xBar, d⟫_ℝ|
          ≤ ‖gradient L ζ - gradient L xBar‖ * ‖d‖ := abs_real_inner_le_norm _ _
        _ ≤ ((K_lip : ℝ) * (t (k + N) * (‖vSeq (k + N) - v‖ + ‖v‖))) *
              (t (k + N) * ‖vSeq (k + N) - v‖) := by
            rw [hd_eq, norm_smul, Real.norm_of_nonneg (ht_pos (k + N)).le]
            exact mul_le_mul (hgrad_lip.trans (mul_le_mul_of_nonneg_left hζ_xBar K_lip.coe_nonneg))
              le_rfl hpos_prod1 hpos_prod2
        _ = (K_lip : ℝ) * t (k + N) ^ 2 *
              (‖vSeq (k + N) - v‖ + ‖v‖) * ‖vSeq (k + N) - v‖ := by ring
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos (ht_pos (k + N))),
      div_le_iff₀ (sq_pos_of_pos (ht_pos (k + N)))]
    calc |L b - L a|
        ≤ (K_lip : ℝ) * t (k + N) ^ 2 *
            (‖vSeq (k + N) - v‖ + ‖v‖) * ‖vSeq (k + N) - v‖ := hB_abs
      _ = (K_lip : ℝ) * (‖vSeq (k + N) - v‖ + ‖v‖) * ‖vSeq (k + N) - v‖ *
            t (k + N) ^ 2 := by ring
  have hξ_tendsto : Tendsto ξSeq atTop (𝓝 xBar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (by simpa using (ht0.comp (tendsto_add_atTop_nat N)).mul_const ‖v‖)
    have hξ_seg := (Classical.choose_spec (secondOrder_taylor_c11 isOpen_univ
      (hL_c11.isC11On Set.univ) (Set.subset_univ (segment ℝ xBar (xBar + t (k + N) • v)))).1).1
    rcases (segment_eq_image' ℝ xBar (xBar + t (k + N) • v)).subset hξ_seg with ⟨s, hs, hs_eq⟩
    have hsub : ξSeq k - xBar = (s * t (k + N)) • v := by
      dsimp only [ξSeq]
      rw [← hs_eq, add_sub_cancel_left, add_sub_cancel_left, smul_smul]
    rw [hsub, norm_smul, Real.norm_of_nonneg (mul_nonneg hs.1 (ht_pos (k + N)).le)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (ht_pos (k + N)).le hs.2) (norm_nonneg v)
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hξ_tendsto.eventually hU)
  have hbdd : Bornology.IsBounded (Set.range (fun k ↦ wSeq (k + M))) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨(K : ℝ) * ‖v‖, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact hK (ξSeq (k + M)) (hM (k + M) (Nat.le_add_left M k)) v
      (wSeq (k + M)) (hw_mem (k + M))
  obtain ⟨zStar, _, φsub, hφ_mono, hφ_lim⟩ :=
    tendsto_subseq_of_bounded hbdd fun k ↦ Set.mem_range_self k
  refine ⟨zStar, secondOrderSubdiff_graph_closed isOpen_univ (hL_c11.isC11On Set.univ)
    (Set.mem_univ xBar)
    ((hξ_tendsto.comp (tendsto_add_atTop_nat M)).comp hφ_mono.tendsto_atTop)
    tendsto_const_nhds hφ_lim fun k ↦ hw_mem (φsub k + M), ?_⟩
  have hlim_rhs : Tendsto (fun k ↦ (1 / 2 : ℝ) * ⟪wSeq (φsub k + M), v⟫_ℝ +
      (L (xSeq (φsub k + M + N)) - L (xBar + t (φsub k + M + N) • v)) /
        (t (φsub k + M + N)) ^ 2) atTop (𝓝 ((1 / 2 : ℝ) * ⟪zStar, v⟫_ℝ)) := by
    simpa using (tendsto_const_nhds.mul (hφ_lim.inner tendsto_const_nhds)).add
      ((hB_tendsto.comp (tendsto_add_atTop_nat M)).comp hφ_mono.tendsto_atTop)
  have hlim_lhs : Tendsto (fun k ↦ (1 / 2 : ℝ) * ρBar * ‖vSeq (φsub k + M + N)‖ ^ 2)
      atTop (𝓝 ((1 / 2 : ℝ) * ρBar * ‖v‖ ^ 2)) := by
    exact tendsto_const_nhds.mul
      ((((hv_lim.comp (tendsto_add_atTop_nat (M + N))).comp hφ_mono.tendsto_atTop).norm.pow 2).congr
        fun k ↦ by simp [Nat.add_assoc])
  have hle_seq : ∀ k : ℕ, (1 / 2 : ℝ) * ρBar * ‖vSeq (φsub k + M + N)‖ ^ 2 ≤
      (1 / 2 : ℝ) * ⟪wSeq (φsub k + M), v⟫_ℝ +
        (L (xSeq (φsub k + M + N)) - L (xBar + t (φsub k + M + N) • v)) /
          (t (φsub k + M + N)) ^ 2 := by
    intro k
    set idx := φsub k + M
    have hL_ge : (1 / 2 : ℝ) * ρBar * (t (idx + N)) ^ 2 * ‖vSeq (idx + N)‖ ^ 2 ≤
        L (xSeq (idx + N)) - L xBar := by
      rw [P.lagrangian_sub_eq_obj_sub_of_mem_activeMultiplierSet hxBar hmult (hmemX0 (idx + N))]
      have hgrow := hge (xSeq (idx + N))
        ⟨P.activeMultiplierSet_subset_feasibleSet xBar lam (hmemX0 (idx + N)),
         hN (idx + N) (Nat.le_add_left N idx)⟩
      have hnorm_sq : ‖xSeq (idx + N) - xBar‖ ^ 2 = (t (idx + N)) ^ 2 * ‖vSeq (idx + N)‖ ^ 2 := by
        simp [xSeq, norm_smul, Real.norm_of_nonneg (ht_pos (idx + N)).le, mul_pow]
      rw [hnorm_sq] at hgrow
      linarith
    have hdecomp : L (xSeq (idx + N)) - L xBar =
        (L (xBar + t (idx + N) • v) - L xBar) +
          (L (xSeq (idx + N)) - L (xBar + t (idx + N) • v)) := by ring
    have htsq : 0 < (t (idx + N)) ^ 2 := sq_pos_of_pos (ht_pos (idx + N))
    have hcomb : ((1 / 2 : ℝ) * ρBar * ‖vSeq (idx + N)‖ ^ 2) * (t (idx + N)) ^ 2 ≤
        ((1 / 2 : ℝ) * ⟪wSeq idx, v⟫_ℝ) * (t (idx + N)) ^ 2 +
          (L (xSeq (idx + N)) - L (xBar + t (idx + N) • v)) := by
      linarith [hA_bound idx]
    rw [← div_le_div_iff_of_pos_right htsq, mul_div_cancel_right₀ _ htsq.ne', add_div,
      mul_div_cancel_right₀ _ htsq.ne'] at hcomb
    exact hcomb
  have hhalf := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Eventually.of_forall hle_seq)
  have hv_sq_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
  nlinarith

/-- **Theorem 3.5 (`\label{main_theorem}`, full statement)**: Second-order necessary optimality
conditions for `(P1)` under $C^{1,1}$ data and MSCQ. -/
theorem secondOrder_necessary [FiniteDimensional ℝ H]
    (P : ConstrainedProblem H m p) (hP : P.IsC11Problem) {xBar : H}
    (hmin : IsLocalMinOn P.obj P.feasibleSet xBar)
    (hmscq : P.HasMSCQ xBar) :
    ((∀ v ∈ posTangentConeAt P.feasibleSet xBar, 0 ≤ ⟪gradient P.obj xBar, v⟫_ℝ) ∧
      (P.lagrangeMultipliers xBar).Nonempty) ∧
    (∀ lam mu, (lam, mu) ∈ P.lagrangeMultipliers xBar →
      ∀ v ∈ posTangentConeAt (P.activeMultiplierSet xBar lam) xBar,
        ∃ z ∈ secondOrderSubdiff (fun x ↦ P.lagrangian x lam mu) xBar v, 0 ≤ ⟪z, v⟫_ℝ) ∧
    (P.IsIsolatedLocalSolOrder2 xBar →
      ∀ lam mu, (lam, mu) ∈ P.lagrangeMultipliers xBar →
        ∀ v ∈ posTangentConeAt (P.activeMultiplierSet xBar lam) xBar, v ≠ 0 →
          ∃ z ∈ secondOrderSubdiff (fun x ↦ P.lagrangian x lam mu) xBar v, 0 < ⟪z, v⟫_ℝ) :=
  ⟨P.secondOrder_necessary_part1
      (hP.1.1.differentiable one_ne_zero xBar)
      (fun i ↦ (hP.2.1 i).1.differentiable one_ne_zero xBar)
      (fun j ↦ (hP.2.2 j).1.differentiable one_ne_zero xBar)
      hmin hmscq,
   fun _ _ hmult _ hv ↦ P.secondOrder_necessary_part2 hP hmscq.1 hmin hmult hv,
   fun hiso _ _ hmult _ hv hv_ne ↦ P.secondOrder_necessary_part3 hP hiso hmult hv hv_ne⟩

end FirstAndSecondOrderNecessary

end ConstrainedProblem

end Papers.arxiv_2412_19557
