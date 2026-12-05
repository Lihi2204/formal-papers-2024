module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Grigorescu, Young-San Lin, Maoyuan
   Song, "A Simple Learning-Augmented Algorithm for Online Packing with Concave Objectives",
   arXiv:2406.03574 (v1), https://arxiv.org/abs/2406.03574. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Optimization.LinearProgramming.StrongDuality
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Sym.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions and Canonical Problem Structures

This module defines all shared problem structures, performance metrics, causality predicates,
canonical graph-routing carriers, and application instance types for the formalization of
Grigorescu, Lin, and Song (`arXiv:2406.03574v1`) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2406.03574».PackingProblem`: general online concave packing problem
  $\max \{f(x) : x \in \mathbb{R}_{\ge 0}^n, A x \le b\}$.
* `Papers.«arxiv-2406.03574».PackingProblem.IsCompetitiveFeasible` and
  `Papers.«arxiv-2406.03574».PackingProblem.IsConsistentRobustFeasible`: guarded online and
  learning-augmented performance criteria (Definition 1).
* `Papers.«arxiv-2406.03574».linearPackingObj`, `Papers.«arxiv-2406.03574».packingLPProblem`:
  online packing LP specialization (Equation (2)).
* `Papers.«arxiv-2406.03574».IsHorizonCausalOnlineAlg`,
  `Papers.«arxiv-2406.03574».IsHorizonCausalLearningAlg`: horizon-agnostic prefix causality.
* `Papers.«arxiv-2406.03574».RoutingGraph`: unified undirected (`SimpleGraph`) or directed
  (`Digraph` + `TauCeti.ArrowWalk`) finite network carrier.
* `Papers.«arxiv-2406.03574».KnapsackInstance`,
  `Papers.«arxiv-2406.03574».ResourceManagementInstance`,
  `Papers.«arxiv-2406.03574».ThroughputMaxInstance`,
  `Papers.«arxiv-2406.03574».ONUMInstance`, `Papers.«arxiv-2406.03574».OOICInstance`,
  `Papers.«arxiv-2406.03574».CoveringLP`: application problem structures.
-/

public section

namespace Papers.arxiv_2406_03574

open Matrix Finset

variable {m n : ℕ}

/-! ### Section 1: Online Concave Packing Problem -/

/-- An instance of the online concave packing problem
$\max \{f(x) : x \in \mathbb{R}_{\ge 0}^n, A x \le b\}$, where
$A \in \mathbb{R}_{\ge 0}^{m \times n}$ is a non-negative constraint matrix,
$b \in \mathbb{R}_{> 0}^m$ is a strictly positive capacity vector, and
$f : \mathbb{R}^n \to \mathbb{R}$ is concave and monotone on $\mathbb{R}_{\ge 0}^n$ with
$f(0) = 0$. -/
structure PackingProblem (m n : ℕ) where
  /-- Non-negative constraint matrix $A \in \mathbb{R}_{\ge 0}^{m \times n}$. -/
  A : Matrix (Fin m) (Fin n) ℝ
  /-- Strictly positive capacity vector $b \in \mathbb{R}_{> 0}^m$. -/
  b : Fin m → ℝ
  /-- Concave monotone objective function $f : \mathbb{R}^n \to \mathbb{R}$. -/
  f : (Fin n → ℝ) → ℝ
  /-- Every entry of the constraint matrix $A$ is non-negative. -/
  A_nonneg : ∀ i j, 0 ≤ A i j
  /-- Every capacity bound $b_i$ is strictly positive. -/
  b_pos : ∀ i, 0 < b i
  /-- The objective $f$ is concave on the non-negative orthant $\mathbb{R}_{\ge 0}^n$. -/
  f_concave : ConcaveOn ℝ (Set.Ici (0 : Fin n → ℝ)) f
  /-- The objective $f$ is monotone on $\mathbb{R}_{\ge 0}^n$. -/
  f_mono : MonotoneOn f (Set.Ici (0 : Fin n → ℝ))
  /-- The objective vanishes at the origin: $f(0) = 0$. -/
  f_zero : f 0 = 0

namespace PackingProblem

/-- Every capacity entry $b_i$ is non-negative. -/
theorem b_nonneg (P : PackingProblem m n) (i : Fin m) : 0 ≤ P.b i :=
  le_of_lt (P.b_pos i)

/-- The capacity vector $b$ is coordinatewise non-negative. -/
theorem b_nonneg_vec (P : PackingProblem m n) : 0 ≤ P.b :=
  fun i => P.b_nonneg i

/-- The objective $f$ takes non-negative values on $\mathbb{R}_{\ge 0}^n$. -/
theorem f_nonneg (P : PackingProblem m n) {x : Fin n → ℝ} (hx : 0 ≤ x) : 0 ≤ P.f x := by
  have h0 : (0 : Fin n → ℝ) ∈ Set.Ici (0 : Fin n → ℝ) := Set.mem_Ici.mpr (le_refl 0)
  have hx' : x ∈ Set.Ici (0 : Fin n → ℝ) := Set.mem_Ici.mpr hx
  have hle := P.f_mono h0 hx' hx
  rwa [P.f_zero] at hle

/-- Concavity scaling inequality: for $x \ge 0$ and $\delta \in [0, 1]$,
$f(\delta x) \ge \delta f(x)$. -/
theorem f_smul_ge (P : PackingProblem m n) {x : Fin n → ℝ} (hx : 0 ≤ x)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) : δ * P.f x ≤ P.f (δ • x) := by
  have hx' : x ∈ Set.Ici (0 : Fin n → ℝ) := Set.mem_Ici.mpr hx
  have h0 : (0 : Fin n → ℝ) ∈ Set.Ici (0 : Fin n → ℝ) := Set.mem_Ici.mpr (le_refl 0)
  have hsub : 0 ≤ 1 - δ := sub_nonneg.mpr hδ1
  have hsum : δ + (1 - δ) = 1 := add_sub_cancel δ 1
  have hconc := P.f_concave.2 hx' h0 hδ0 hsub hsum
  simp only [smul_zero, add_zero, P.f_zero, smul_eq_mul, mul_zero] at hconc
  exact hconc

/-- Halving a non-negative vector preserves at least half the objective value:
$f(x / 2) \ge f(x) / 2$. -/
theorem f_half_ge (P : PackingProblem m n) {x : Fin n → ℝ} (hx : 0 ≤ x) :
    P.f x / 2 ≤ P.f ((1 / 2 : ℝ) • x) := by
  have h := P.f_smul_ge hx (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  linarith

/-- Scaling a non-negative vector by $V^{-1}$ for $V \ge 1$ preserves at least $1 / V$ of the
objective value: $f(V^{-1} x) \ge f(x) / V$. -/
theorem f_inv_smul_ge (P : PackingProblem m n) {V : ℝ} (hV : 1 ≤ V)
    {x : Fin n → ℝ} (hx : 0 ≤ x) : P.f x / V ≤ P.f (V⁻¹ • x) := by
  have hV0 : 0 ≤ V⁻¹ := inv_nonneg.mpr (by linarith)
  have hV1 : V⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hV
  have h := P.f_smul_ge hx hV0 hV1
  rwa [div_eq_inv_mul]

/-- Because $A$ has non-negative entries, $A x \ge 0$ whenever $x \ge 0$. -/
theorem mulVec_nonneg (P : PackingProblem m n) {x : Fin n → ℝ} (hx : 0 ≤ x) :
    0 ≤ P.A *ᵥ x := by
  intro i
  change 0 ≤ ∑ j : Fin n, P.A i j * x j
  exact sum_nonneg fun j _ => mul_nonneg (P.A_nonneg i j) (hx j)

/-- Because $A$ has non-negative entries, $x \mapsto A x$ is coordinatewise monotone. -/
theorem mulVec_mono (P : PackingProblem m n) {x y : Fin n → ℝ} (hxy : x ≤ y) :
    P.A *ᵥ x ≤ P.A *ᵥ y := by
  intro i
  change (∑ j : Fin n, P.A i j * x j) ≤ ∑ j : Fin n, P.A i j * y j
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hxy j) (P.A_nonneg i j)

/-! ### $V$-Feasibility and Offline Optimum -/

/-- A vector $x \in \mathbb{R}^n$ is $V$-feasible for $P$ if $x \ge 0$ and $A x \le V b$. -/
def IsVFeasible (P : PackingProblem m n) (V : ℝ) (x : Fin n → ℝ) : Prop :=
  0 ≤ x ∧ P.A *ᵥ x ≤ V • P.b

theorem isVFeasible_def (P : PackingProblem m n) (V : ℝ) (x : Fin n → ℝ) :
    P.IsVFeasible V x ↔ 0 ≤ x ∧ P.A *ᵥ x ≤ V • P.b := Iff.rfl

@[simp, grind =]
theorem isVFeasible_iff (P : PackingProblem m n) (V : ℝ) (x : Fin n → ℝ) :
    P.IsVFeasible V x ↔ 0 ≤ x ∧ ∀ i, (P.A *ᵥ x) i ≤ V * P.b i := Iff.rfl

theorem IsVFeasible.nonneg {P : PackingProblem m n} {V : ℝ} {x : Fin n → ℝ}
    (hx : P.IsVFeasible V x) : 0 ≤ x :=
  hx.1

theorem IsVFeasible.mulVec_le {P : PackingProblem m n} {V : ℝ} {x : Fin n → ℝ}
    (hx : P.IsVFeasible V x) : P.A *ᵥ x ≤ V • P.b :=
  hx.2

theorem IsVFeasible.mulVec_apply_le {P : PackingProblem m n} {V : ℝ} {x : Fin n → ℝ}
    (hx : P.IsVFeasible V x) (i : Fin m) : (P.A *ᵥ x) i ≤ V * P.b i :=
  hx.2 i

theorem IsVFeasible.mk' {P : PackingProblem m n} {V : ℝ} {x : Fin n → ℝ}
    (hx0 : 0 ≤ x) (hAx : ∀ i, (P.A *ᵥ x) i ≤ V * P.b i) : P.IsVFeasible V x :=
  ⟨hx0, hAx⟩

/-- A vector $x \in \mathbb{R}^n$ is feasible ($1$-feasible) if $x \ge 0$ and $A x \le b$. -/
def IsFeasible (P : PackingProblem m n) (x : Fin n → ℝ) : Prop :=
  P.IsVFeasible 1 x

theorem isFeasible_def (P : PackingProblem m n) (x : Fin n → ℝ) :
    P.IsFeasible x ↔ P.IsVFeasible 1 x := Iff.rfl

@[simp, grind =]
theorem isFeasible_iff (P : PackingProblem m n) (x : Fin n → ℝ) :
    P.IsFeasible x ↔ 0 ≤ x ∧ P.A *ᵥ x ≤ P.b := by
  simp [IsFeasible, IsVFeasible]

theorem IsFeasible.nonneg {P : PackingProblem m n} {x : Fin n → ℝ}
    (hx : P.IsFeasible x) : 0 ≤ x :=
  hx.1

theorem IsFeasible.mulVec_le {P : PackingProblem m n} {x : Fin n → ℝ}
    (hx : P.IsFeasible x) : P.A *ᵥ x ≤ P.b := by
  simpa only [one_smul] using hx.2

theorem IsFeasible.mulVec_apply_le {P : PackingProblem m n} {x : Fin n → ℝ}
    (hx : P.IsFeasible x) (i : Fin m) : (P.A *ᵥ x) i ≤ P.b i := by
  simpa only [Pi.smul_apply, smul_eq_mul, one_mul] using hx.2 i

theorem IsFeasible.to_isVFeasible {P : PackingProblem m n} {x : Fin n → ℝ}
    (hx : P.IsFeasible x) : P.IsVFeasible 1 x :=
  hx

theorem IsFeasible.mk' {P : PackingProblem m n} {x : Fin n → ℝ}
    (hx0 : 0 ≤ x) (hAx : ∀ i, (P.A *ᵥ x) i ≤ P.b i) : P.IsFeasible x :=
  ⟨hx0, fun i => by simpa only [Pi.smul_apply, smul_eq_mul, one_mul] using hAx i⟩

/-- The zero vector is $V$-feasible for every $V \ge 0$. -/
theorem zero_isVFeasible (P : PackingProblem m n) {V : ℝ} (hV : 0 ≤ V) :
    P.IsVFeasible V 0 := by
  refine ⟨le_refl 0, fun i => ?_⟩
  rw [mulVec_zero]
  exact mul_nonneg hV (P.b_nonneg i)

/-- The zero vector is feasible. -/
theorem zero_isFeasible (P : PackingProblem m n) : P.IsFeasible 0 :=
  P.zero_isVFeasible zero_le_one

/-- Monotonicity of $V$-feasibility in the relaxation factor $V$. -/
theorem isVFeasible_mono (P : PackingProblem m n) {V₁ V₂ : ℝ} (hV : V₁ ≤ V₂)
    {x : Fin n → ℝ} (hx : P.IsVFeasible V₁ x) : P.IsVFeasible V₂ x :=
  ⟨hx.1, fun i => (hx.2 i).trans (mul_le_mul_of_nonneg_right hV (P.b_nonneg i))⟩

/-- Scaling a $V$-feasible solution by $1 / V$ (for $V > 0$) yields a feasible solution. -/
theorem isFeasible_inv_smul_of_isVFeasible (P : PackingProblem m n) {V : ℝ} (hV : 0 < V)
    {x : Fin n → ℝ} (hx : P.IsVFeasible V x) : P.IsFeasible (V⁻¹ • x) := by
  rw [isFeasible_iff]
  refine ⟨fun j => mul_nonneg (inv_nonneg.mpr (le_of_lt hV)) (hx.1 j), fun i => ?_⟩
  rw [mulVec_smul, Pi.smul_apply, smul_eq_mul]
  have hi : (P.A *ᵥ x) i ≤ V * P.b i := hx.2 i
  calc
    V⁻¹ * (P.A *ᵥ x) i ≤ V⁻¹ * (V * P.b i) :=
      mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr (le_of_lt hV))
    _ = P.b i := inv_mul_cancel_left₀ (ne_of_gt hV) (P.b i)

/-- The set of feasible solutions $\{x \in \mathbb{R}_{\ge 0}^n : A x \le b\}$. -/
def feasibleSet (P : PackingProblem m n) : Set (Fin n → ℝ) :=
  {x | P.IsFeasible x}

@[simp, grind =]
theorem mem_feasibleSet_iff (P : PackingProblem m n) (x : Fin n → ℝ) :
    x ∈ P.feasibleSet ↔ P.IsFeasible x := Iff.rfl

/-- The zero vector belongs to the feasible set. -/
theorem zero_mem_feasibleSet (P : PackingProblem m n) : (0 : Fin n → ℝ) ∈ P.feasibleSet :=
  P.zero_isFeasible

/-- The feasible set of any packing problem is nonempty. -/
theorem feasibleSet_nonempty (P : PackingProblem m n) : P.feasibleSet.Nonempty :=
  ⟨0, P.zero_mem_feasibleSet⟩

/-- The offline optimal objective value
$\mathrm{OPT} = \sup \{f(x) : x \in \mathrm{feasibleSet}\}$. -/
noncomputable def opt (P : PackingProblem m n) : ℝ :=
  sSup (P.f '' P.feasibleSet)

theorem opt_def (P : PackingProblem m n) : P.opt = sSup (P.f '' P.feasibleSet) := by
  unfold opt
  rfl

end PackingProblem

/-- Every column $j$ of $A$ contains at least one strictly positive entry $A_{ij} > 0$. -/
def HasPositiveColEntry (A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ j, ∃ i, 0 < A i j

@[simp, grind =]
theorem hasPositiveColEntry_def (A : Matrix (Fin m) (Fin n) ℝ) :
    HasPositiveColEntry A ↔ ∀ j, ∃ i, 0 < A i j := Iff.rfl

namespace PackingProblem

/-- When every column of $A$ has a strictly positive entry, $f(\mathrm{feasibleSet})$ is
bounded above. -/
theorem bddAbove_image_feasibleSet_of_hasPositiveColEntry (P : PackingProblem m n)
    (hA : HasPositiveColEntry P.A) : BddAbove (P.f '' P.feasibleSet) := by
  classical
  choose idx hidx using hA
  let u : Fin n → ℝ := fun j => P.b (idx j) / P.A (idx j) j
  have hu0 : u ∈ Set.Ici (0 : Fin n → ℝ) :=
    Set.mem_Ici.mpr fun j => div_nonneg (P.b_nonneg (idx j)) (le_of_lt (hidx j))
  refine ⟨P.f u, ?_⟩
  rintro y ⟨x, hx, rfl⟩
  rw [mem_feasibleSet_iff, isFeasible_iff] at hx
  have hxu : x ≤ u := by
    intro j
    have hsum : P.A (idx j) j * x j ≤ (P.A *ᵥ x) (idx j) := by
      change P.A (idx j) j * x j ≤ ∑ k : Fin n, P.A (idx j) k * x k
      exact single_le_sum (fun k _ => mul_nonneg (P.A_nonneg (idx j) k) (hx.1 k)) (mem_univ j)
    have hle : P.A (idx j) j * x j ≤ P.b (idx j) := hsum.trans (hx.2 (idx j))
    exact (le_div_iff₀ (hidx j)).mpr (by linarith)
  exact P.f_mono (Set.mem_Ici.mpr hx.1) hu0 hxu

/-- The offline optimal objective value $\mathrm{OPT}$ is always non-negative. -/
theorem opt_nonneg (P : PackingProblem m n) : 0 ≤ P.opt := by
  by_cases hbdd : BddAbove (P.f '' P.feasibleSet)
  · exact le_csSup hbdd ⟨0, P.zero_mem_feasibleSet, P.f_zero⟩
  · rw [opt, csSup_of_not_bddAbove hbdd, Real.sSup_empty]

/-- For every feasible vector $x$, when $f(\mathrm{feasibleSet})$ is bounded above,
$f(x) \le \mathrm{OPT}$. -/
theorem le_opt_of_isFeasible (P : PackingProblem m n)
    (hbdd : BddAbove (P.f '' P.feasibleSet)) {x : Fin n → ℝ} (hx : P.IsFeasible x) :
    P.f x ≤ P.opt :=
  le_csSup hbdd ⟨x, hx, rfl⟩

/-- If every feasible vector has objective value at most `u`, then `P.opt ≤ u`. -/
theorem opt_le (P : PackingProblem m n) {u : ℝ} (h : ∀ x, P.IsFeasible x → P.f x ≤ u) :
    P.opt ≤ u := by
  refine csSup_le ⟨0, 0, P.zero_mem_feasibleSet, P.f_zero⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  exact h x hx

/-! ### Section 2: Guarded Performance Criteria -/

/-- A solution $x^{\mathcal{O}}$ is $\alpha$-competitive and $\beta$-feasible ($\alpha > 0$,
$\beta \ge 0$) if $x^{\mathcal{O}}$ is $\beta$-feasible,
$f(x^{\mathcal{O}}) \ge \mathrm{OPT} / \alpha$, and
$f(x^{\mathcal{O}}) \ge f(x) / \alpha$ for every feasible $x$. -/
def IsCompetitiveFeasible (P : PackingProblem m n) (α β : ℝ) (xO : Fin n → ℝ) : Prop :=
  0 < α ∧ 0 ≤ β ∧ P.IsVFeasible β xO ∧
    P.opt / α ≤ P.f xO ∧ ∀ x ∈ P.feasibleSet, P.f x / α ≤ P.f xO

theorem isCompetitiveFeasible_def (P : PackingProblem m n) (α β : ℝ) (xO : Fin n → ℝ) :
    P.IsCompetitiveFeasible α β xO ↔
      0 < α ∧ 0 ≤ β ∧ P.IsVFeasible β xO ∧
        P.opt / α ≤ P.f xO ∧ ∀ x ∈ P.feasibleSet, P.f x / α ≤ P.f xO :=
  Iff.rfl

theorem IsCompetitiveFeasible.alpha_pos {P : PackingProblem m n} {α β : ℝ} {xO : Fin n → ℝ}
    (h : P.IsCompetitiveFeasible α β xO) : 0 < α :=
  h.1

theorem IsCompetitiveFeasible.beta_nonneg {P : PackingProblem m n} {α β : ℝ} {xO : Fin n → ℝ}
    (h : P.IsCompetitiveFeasible α β xO) : 0 ≤ β :=
  h.2.1

theorem IsCompetitiveFeasible.isVFeasible {P : PackingProblem m n} {α β : ℝ} {xO : Fin n → ℝ}
    (h : P.IsCompetitiveFeasible α β xO) : P.IsVFeasible β xO :=
  h.2.2.1

theorem IsCompetitiveFeasible.opt_div_le {P : PackingProblem m n} {α β : ℝ} {xO : Fin n → ℝ}
    (h : P.IsCompetitiveFeasible α β xO) : P.opt / α ≤ P.f xO :=
  h.2.2.2.1

theorem IsCompetitiveFeasible.f_div_le {P : PackingProblem m n} {α β : ℝ} {xO : Fin n → ℝ}
    (h : P.IsCompetitiveFeasible α β xO) {x : Fin n → ℝ} (hx : P.IsFeasible x) :
    P.f x / α ≤ P.f xO :=
  h.2.2.2.2 x hx

theorem IsCompetitiveFeasible.mk' {P : PackingProblem m n} {α β : ℝ} {xO : Fin n → ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hfeas : P.IsVFeasible β xO) (hopt : P.opt / α ≤ P.f xO)
    (hpt : ∀ x, P.IsFeasible x → P.f x / α ≤ P.f xO) : P.IsCompetitiveFeasible α β xO :=
  ⟨hα, hβ, hfeas, hopt, fun x hx => hpt x hx⟩

/-- An $\alpha$-competitive solution automatically certifies that $f(\mathrm{feasibleSet})$ is
bounded above by $\alpha \cdot f(x^{\mathcal{O}})$. -/
theorem bddAbove_of_isCompetitiveFeasible (P : PackingProblem m n) {α β : ℝ}
    {xO : Fin n → ℝ} (hxO : P.IsCompetitiveFeasible α β xO) :
    BddAbove (P.f '' P.feasibleSet) := by
  refine ⟨α * P.f xO, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hdiv : P.f x / α ≤ P.f xO := hxO.2.2.2.2 x hx
  exact ((div_le_iff₀ hxO.1).mp hdiv).trans_eq (mul_comm _ _)

/-- When $f(\mathrm{feasibleSet})$ is bounded above, $\alpha > 0$, and $\beta \ge 0$,
$\mathrm{OPT} / \alpha \le f(x^{\mathcal{O}})$ implies the pointwise competitive bound for all
feasible $x$. -/
theorem isCompetitiveFeasible_iff_of_bddAbove (P : PackingProblem m n)
    (hbdd : BddAbove (P.f '' P.feasibleSet)) {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    {xO : Fin n → ℝ} :
    P.IsCompetitiveFeasible α β xO ↔ P.IsVFeasible β xO ∧ P.opt / α ≤ P.f xO := by
  refine ⟨fun h => ⟨h.2.2.1, h.2.2.2.1⟩, fun ⟨hV, hopt⟩ => ⟨hα, hβ, hV, hopt, fun x hx => ?_⟩⟩
  have hle : P.f x ≤ P.opt := P.le_opt_of_isFeasible hbdd hx
  exact (div_le_div_of_nonneg_right hle (le_of_lt hα)).trans hopt

/-- A learning-augmented solution $x$ taking advice $x'$ is $(C, V_C)$-consistent, $R$-robust, and
$V$-feasible ($C > 0$, $V_C \ge 0$, $R > 0$, $V \ge 0$) if:
1. whenever $x'$ is $V_C$-feasible, $f(x) \ge \max(f(x') / C, \mathrm{OPT} / R)$;
2. whenever $x'$ is not $V_C$-feasible, $f(x) \ge \mathrm{OPT} / R$; and
3. $x$ is $V$-feasible. -/
def IsConsistentRobustFeasible (P : PackingProblem m n) (C V_C R V : ℝ)
    (x' x : Fin n → ℝ) : Prop :=
  0 < C ∧ 0 ≤ V_C ∧ 0 < R ∧ 0 ≤ V ∧
    (P.IsVFeasible V_C x' → max (P.f x' / C) (P.opt / R) ≤ P.f x) ∧
    (¬ P.IsVFeasible V_C x' → P.opt / R ≤ P.f x) ∧
    P.IsVFeasible V x

theorem isConsistentRobustFeasible_def (P : PackingProblem m n) (C V_C R V : ℝ)
    (x' x : Fin n → ℝ) :
    P.IsConsistentRobustFeasible C V_C R V x' x ↔
      0 < C ∧ 0 ≤ V_C ∧ 0 < R ∧ 0 ≤ V ∧
        (P.IsVFeasible V_C x' → max (P.f x' / C) (P.opt / R) ≤ P.f x) ∧
        (¬ P.IsVFeasible V_C x' → P.opt / R ≤ P.f x) ∧
        P.IsVFeasible V x :=
  Iff.rfl

/-- Equivalent characterization of $(C, V_C)$-consistency, $R$-robustness, and $V$-feasibility. -/
@[simp, grind =]
theorem isConsistentRobustFeasible_iff (P : PackingProblem m n) (C V_C R V : ℝ)
    (x' x : Fin n → ℝ) :
    P.IsConsistentRobustFeasible C V_C R V x' x ↔
      0 < C ∧ 0 ≤ V_C ∧ 0 < R ∧ 0 ≤ V ∧
        P.IsVFeasible V x ∧ P.opt / R ≤ P.f x ∧ (P.IsVFeasible V_C x' → P.f x' / C ≤ P.f x) := by
  constructor
  · rintro ⟨hC, hVC, hR, hV, h1, h2, h3⟩
    refine ⟨hC, hVC, hR, hV, h3, ?_, fun hx' => (le_max_left _ _).trans (h1 hx')⟩
    by_cases hx' : P.IsVFeasible V_C x'
    · exact (le_max_right _ _).trans (h1 hx')
    · exact h2 hx'
  · rintro ⟨hC, hVC, hR, hV, hfeas, hrob, hcons⟩
    exact ⟨hC, hVC, hR, hV, fun hx' => max_le (hcons hx') hrob, fun _ => hrob, hfeas⟩

end PackingProblem

/-! ### Linear Packing Objective and Equation (2) -/

/-- The linear packing objective $f(x) = \sum_{j=1}^n x_j = \mathbf{1}^\top x$. -/
def linearPackingObj (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  ∑ j : Fin n, x j

theorem linearPackingObj_apply (n : ℕ) (x : Fin n → ℝ) :
    linearPackingObj n x = ∑ j : Fin n, x j := by
  unfold linearPackingObj
  rfl

@[simp, grind =]
theorem linearPackingObj_zero (n : ℕ) : linearPackingObj n 0 = 0 := by
  simp [linearPackingObj]

@[simp, grind =]
theorem linearPackingObj_add (n : ℕ) (x y : Fin n → ℝ) :
    linearPackingObj n (x + y) = linearPackingObj n x + linearPackingObj n y := by
  simp [linearPackingObj, sum_add_distrib]

@[simp, grind =]
theorem linearPackingObj_smul (n : ℕ) (c : ℝ) (x : Fin n → ℝ) :
    linearPackingObj n (c • x) = c * linearPackingObj n x := by
  simp [linearPackingObj, mul_sum]

private theorem convex_Ici_zero (n : ℕ) : Convex ℝ (Set.Ici (0 : Fin n → ℝ)) := by
  intro x hx y hy a b ha hb _ j
  exact add_nonneg (mul_nonneg ha (Set.mem_Ici.mp hx j)) (mul_nonneg hb (Set.mem_Ici.mp hy j))

/-- The linear packing objective $\mathbf{1}^\top x$ is concave on $\mathbb{R}_{\ge 0}^n$. -/
theorem concaveOn_linearPackingObj (n : ℕ) :
    ConcaveOn ℝ (Set.Ici (0 : Fin n → ℝ)) (linearPackingObj n) := by
  refine ⟨convex_Ici_zero n, ?_⟩
  intro x _ y _ a b _ _ _
  simp only [linearPackingObj_add, linearPackingObj_smul, smul_eq_mul, le_refl]

/-- The linear packing objective $\mathbf{1}^\top x$ is monotone on $\mathbb{R}_{\ge 0}^n$. -/
theorem monotoneOn_linearPackingObj (n : ℕ) :
    MonotoneOn (linearPackingObj n) (Set.Ici (0 : Fin n → ℝ)) := by
  intro x _ y _ hxy
  exact sum_le_sum fun j _ => hxy j

/-- The online packing linear program $\max \{\mathbf{1}^\top x : x \ge 0, A x \le b\}$. -/
def packingLPProblem (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (hb : ∀ i, 0 < b i) : PackingProblem m n where
  A := A
  b := b
  f := linearPackingObj n
  A_nonneg := by exact hA
  b_pos := by exact hb
  f_concave := by exact concaveOn_linearPackingObj n
  f_mono := by exact monotoneOn_linearPackingObj n
  f_zero := by exact linearPackingObj_zero n

@[simp, grind =]
theorem packingLPProblem_A (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (hb : ∀ i, 0 < b i) :
    (packingLPProblem A b hA hb).A = A := by
  unfold packingLPProblem
  rfl

@[simp, grind =]
theorem packingLPProblem_A_apply (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (hb : ∀ i, 0 < b i) (i : Fin m) (j : Fin n) :
    (packingLPProblem A b hA hb).A i j = A i j := by
  unfold packingLPProblem
  rfl

@[simp, grind =]
theorem packingLPProblem_b (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (hb : ∀ i, 0 < b i) :
    (packingLPProblem A b hA hb).b = b := by
  unfold packingLPProblem
  rfl

@[simp, grind =]
theorem packingLPProblem_b_apply (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (hb : ∀ i, 0 < b i) (i : Fin m) :
    (packingLPProblem A b hA hb).b i = b i := by
  unfold packingLPProblem
  rfl

@[simp, grind =]
theorem packingLPProblem_f (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (hb : ∀ i, 0 < b i) :
    (packingLPProblem A b hA hb).f = linearPackingObj n := by
  unfold packingLPProblem
  rfl

@[simp, grind =]
theorem packingLPProblem_f_apply (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (hb : ∀ i, 0 < b i) (x : Fin n → ℝ) :
    (packingLPProblem A b hA hb).f x = linearPackingObj n x := by
  unfold packingLPProblem
  rfl

/-! ### Prefix Agreement and Horizon-Agnostic Online Causality -/

/-- Two vectors of possibly different horizons `n₁, n₂` agree on rounds `0, ..., k`. -/
def VectorPrefixEq {n₁ n₂ : ℕ} (x₁ : Fin n₁ → ℝ) (x₂ : Fin n₂ → ℝ) (k : ℕ) : Prop :=
  ∀ t : ℕ, (ht₁ : t < n₁) → (ht₂ : t < n₂) → t ≤ k → x₁ ⟨t, ht₁⟩ = x₂ ⟨t, ht₂⟩

theorem vectorPrefixEq_iff {n₁ n₂ : ℕ} (x₁ : Fin n₁ → ℝ) (x₂ : Fin n₂ → ℝ) (k : ℕ) :
    VectorPrefixEq x₁ x₂ k ↔
      ∀ t : ℕ, (ht₁ : t < n₁) → (ht₂ : t < n₂) → t ≤ k → x₁ ⟨t, ht₁⟩ = x₂ ⟨t, ht₂⟩ :=
  Iff.rfl

theorem VectorPrefixEq.apply {n₁ n₂ : ℕ} {x₁ : Fin n₁ → ℝ} {x₂ : Fin n₂ → ℝ} {k : ℕ}
    (h : VectorPrefixEq x₁ x₂ k) (t : ℕ) (ht₁ : t < n₁) (ht₂ : t < n₂) (htk : t ≤ k) :
    x₁ ⟨t, ht₁⟩ = x₂ ⟨t, ht₂⟩ :=
  h t ht₁ ht₂ htk

/-- Two constraint matrices of possibly different horizons `n₁, n₂` agree on columns `0, ..., k`. -/
def MatrixPrefixEq {m n₁ n₂ : ℕ} (A₁ : Matrix (Fin m) (Fin n₁) ℝ)
    (A₂ : Matrix (Fin m) (Fin n₂) ℝ) (k : ℕ) : Prop :=
  ∀ i : Fin m, ∀ t : ℕ, (ht₁ : t < n₁) → (ht₂ : t < n₂) → t ≤ k →
    A₁ i ⟨t, ht₁⟩ = A₂ i ⟨t, ht₂⟩

theorem matrixPrefixEq_iff {m n₁ n₂ : ℕ} (A₁ : Matrix (Fin m) (Fin n₁) ℝ)
    (A₂ : Matrix (Fin m) (Fin n₂) ℝ) (k : ℕ) :
    MatrixPrefixEq A₁ A₂ k ↔
      ∀ i : Fin m, ∀ t : ℕ, (ht₁ : t < n₁) → (ht₂ : t < n₂) → t ≤ k →
        A₁ i ⟨t, ht₁⟩ = A₂ i ⟨t, ht₂⟩ :=
  Iff.rfl

theorem MatrixPrefixEq.apply {m n₁ n₂ : ℕ} {A₁ : Matrix (Fin m) (Fin n₁) ℝ}
    {A₂ : Matrix (Fin m) (Fin n₂) ℝ} {k : ℕ} (h : MatrixPrefixEq A₁ A₂ k)
    (i : Fin m) (t : ℕ) (ht₁ : t < n₁) (ht₂ : t < n₂) (htk : t ≤ k) :
    A₁ i ⟨t, ht₁⟩ = A₂ i ⟨t, ht₂⟩ :=
  h i t ht₁ ht₂ htk

/-- A fixed-horizon online algorithm is causal if round `j` depends only on `b` and columns
`≤ j` of `A`. -/
def IsCausalOnlineAlg
    (alg : Matrix (Fin m) (Fin n) ℝ → (Fin m → ℝ) → (Fin n → ℝ)) : Prop :=
  ∀ A₁ A₂ b j, (∀ i, ∀ k ≤ j, A₁ i k = A₂ i k) → alg A₁ b j = alg A₂ b j

theorem isCausalOnlineAlg_iff
    (alg : Matrix (Fin m) (Fin n) ℝ → (Fin m → ℝ) → (Fin n → ℝ)) :
    IsCausalOnlineAlg alg ↔
      ∀ A₁ A₂ b j, (∀ i, ∀ k ≤ j, A₁ i k = A₂ i k) → alg A₁ b j = alg A₂ b j :=
  Iff.rfl

/-- A horizon-polymorphic online algorithm is causal if its decision at round `k` depends only on
`b` and the revealed columns `0, ..., k` of `A`, independently of the unknown total horizon `n` and
future columns `> k`. -/
def IsHorizonCausalOnlineAlg (m : ℕ)
    (alg : ∀ {n : ℕ}, Matrix (Fin m) (Fin n) ℝ → (Fin m → ℝ) → (Fin n → ℝ)) : Prop :=
  ∀ {n₁ n₂ : ℕ} (A₁ : Matrix (Fin m) (Fin n₁) ℝ) (A₂ : Matrix (Fin m) (Fin n₂) ℝ)
    (b : Fin m → ℝ) (k : ℕ) (hk₁ : k < n₁) (hk₂ : k < n₂),
    MatrixPrefixEq A₁ A₂ k → alg A₁ b ⟨k, hk₁⟩ = alg A₂ b ⟨k, hk₂⟩

theorem isHorizonCausalOnlineAlg_iff (m : ℕ)
    (alg : ∀ {n : ℕ}, Matrix (Fin m) (Fin n) ℝ → (Fin m → ℝ) → (Fin n → ℝ)) :
    IsHorizonCausalOnlineAlg m alg ↔
      ∀ {n₁ n₂ : ℕ} (A₁ : Matrix (Fin m) (Fin n₁) ℝ) (A₂ : Matrix (Fin m) (Fin n₂) ℝ)
        (b : Fin m → ℝ) (k : ℕ) (hk₁ : k < n₁) (hk₂ : k < n₂),
        MatrixPrefixEq A₁ A₂ k → alg A₁ b ⟨k, hk₁⟩ = alg A₂ b ⟨k, hk₂⟩ :=
  Iff.rfl

/-- A fixed-horizon learning-augmented online algorithm is causal if round `j` depends only on `b`,
`xO j`, columns `≤ j` of `A`, and advice entries `≤ j`. -/
def IsCausalLearningAlg
    (alg : Matrix (Fin m) (Fin n) ℝ → (Fin m → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) :
    Prop :=
  ∀ A₁ A₂ b xO₁ xO₂ x'₁ x'₂ j,
    xO₁ j = xO₂ j →
    (∀ i, ∀ k ≤ j, A₁ i k = A₂ i k) →
    (∀ k ≤ j, x'₁ k = x'₂ k) →
    alg A₁ b xO₁ x'₁ j = alg A₂ b xO₂ x'₂ j

theorem isCausalLearningAlg_iff
    (alg : Matrix (Fin m) (Fin n) ℝ → (Fin m → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) :
    IsCausalLearningAlg alg ↔
      ∀ A₁ A₂ b xO₁ xO₂ x'₁ x'₂ j,
        xO₁ j = xO₂ j →
        (∀ i, ∀ k ≤ j, A₁ i k = A₂ i k) →
        (∀ k ≤ j, x'₁ k = x'₂ k) →
        alg A₁ b xO₁ x'₁ j = alg A₂ b xO₂ x'₂ j :=
  Iff.rfl

/-- A horizon-polymorphic learning-augmented algorithm is causal if round `k` depends only on
`b`, `xO k`, columns `0, ..., k` of `A`, and advice entries `0, ..., k`, independently of the
horizon `n`. -/
def IsHorizonCausalLearningAlg (m : ℕ)
    (alg : ∀ {n : ℕ}, Matrix (Fin m) (Fin n) ℝ → (Fin m → ℝ) →
      (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
  ∀ {n₁ n₂ : ℕ} (A₁ : Matrix (Fin m) (Fin n₁) ℝ) (A₂ : Matrix (Fin m) (Fin n₂) ℝ)
    (b : Fin m → ℝ) (xO₁ : Fin n₁ → ℝ) (xO₂ : Fin n₂ → ℝ)
    (x'₁ : Fin n₁ → ℝ) (x'₂ : Fin n₂ → ℝ) (k : ℕ) (hk₁ : k < n₁) (hk₂ : k < n₂),
    xO₁ ⟨k, hk₁⟩ = xO₂ ⟨k, hk₂⟩ →
    MatrixPrefixEq A₁ A₂ k →
    VectorPrefixEq x'₁ x'₂ k →
    alg A₁ b xO₁ x'₁ ⟨k, hk₁⟩ = alg A₂ b xO₂ x'₂ ⟨k, hk₂⟩

theorem isHorizonCausalLearningAlg_iff (m : ℕ)
    (alg : ∀ {n : ℕ}, Matrix (Fin m) (Fin n) ℝ → (Fin m → ℝ) →
      (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) :
    IsHorizonCausalLearningAlg m alg ↔
      ∀ {n₁ n₂ : ℕ} (A₁ : Matrix (Fin m) (Fin n₁) ℝ) (A₂ : Matrix (Fin m) (Fin n₂) ℝ)
        (b : Fin m → ℝ) (xO₁ : Fin n₁ → ℝ) (xO₂ : Fin n₂ → ℝ)
        (x'₁ : Fin n₁ → ℝ) (x'₂ : Fin n₂ → ℝ) (k : ℕ) (hk₁ : k < n₁) (hk₂ : k < n₂),
        xO₁ ⟨k, hk₁⟩ = xO₂ ⟨k, hk₂⟩ →
        MatrixPrefixEq A₁ A₂ k →
        VectorPrefixEq x'₁ x'₂ k →
        alg A₁ b xO₁ x'₁ ⟨k, hk₁⟩ = alg A₂ b xO₂ x'₂ ⟨k, hk₂⟩ :=
  Iff.rfl

/-- Horizon-polymorphic causality specializes to fixed-horizon causality. -/
theorem IsHorizonCausalOnlineAlg.to_isCausalOnlineAlg {m n : ℕ}
    {alg : ∀ {n : ℕ}, Matrix (Fin m) (Fin n) ℝ → (Fin m → ℝ) → (Fin n → ℝ)}
    (h : IsHorizonCausalOnlineAlg m alg) : IsCausalOnlineAlg (alg (n := n)) := by
  intro A₁ A₂ b j hA
  refine h A₁ A₂ b j.val j.isLt j.isLt fun i t ht₁ ht₂ hle => ?_
  have hkt : (⟨t, ht₁⟩ : Fin n) ≤ j := hle
  simpa using hA i ⟨t, ht₁⟩ hkt

/-! ### Section 3: Canonical Graph Carrier (`RoutingGraph`) -/

/-- A network routing graph $G = (V, E)$, which may be either an undirected graph (`SimpleGraph V`)
or a directed graph (`Digraph V`). -/
inductive RoutingGraph (V : Type*) where
  /-- An undirected network graph `SimpleGraph V`. -/
  | undirected (G : SimpleGraph V)
  /-- A directed network graph `Digraph V`. -/
  | directed (D : Digraph V)

namespace RoutingGraph

variable {V : Type*}

/-- Canonical edge type of a `RoutingGraph V`: elements of `G.edgeSet` (subsets of `Sym2 V`) in
the undirected case, and elements of `D.arcSet` (pairs `V × V`) in the directed case. -/
@[expose] def Edge : RoutingGraph V → Type _
  | undirected G => ↥G.edgeSet
  | directed D => ↥D.arcSet

/-- Canonical simple $s$-$t$ path type in a `RoutingGraph V`: `G.Path s t` for undirected graphs,
and simple `TauCeti.ArrowWalk D.AdjHom s t` (`ArrowWalk.IsPath`) for directed graphs. -/
@[expose] def Path : RoutingGraph V → V → V → Type _
  | undirected G, s, t => G.Path s t
  | directed D, s, t => { p : TauCeti.ArrowWalk D.AdjHom s t // p.IsPath }

/-- Incidence relation asserting that edge `e` lies on path `p`. -/
@[expose] def memEdge : ∀ {G : RoutingGraph V} {s t : V}, G.Edge → G.Path s t → Prop
  | undirected _, _, _, e, p => e.1 ∈ p.1.edges
  | directed _, _, _, e, p => ∃ a ∈ p.1.arrows, (a.1, a.2.1) = e.1

@[simp] theorem memEdge_undirected {G : SimpleGraph V} {s t : V}
    (e : (undirected G).Edge) (p : (undirected G).Path s t) :
    memEdge e p ↔ e.1 ∈ p.1.edges := Iff.rfl

@[simp] theorem memEdge_directed {D : Digraph V} {s t : V}
    (e : (directed D).Edge) (p : (directed D).Path s t) :
    memEdge e p ↔ ∃ a ∈ p.1.arrows, (a.1, a.2.1) = e.1 := Iff.rfl

/-- Canonical `Finite` instance on `G.Edge` for any finite vertex type. -/
instance instFiniteEdge [Finite V] (G : RoutingGraph V) : Finite G.Edge := by
  cases G with
  | undirected _ => exact Subtype.finite
  | directed _ => exact Subtype.finite

/-- In any graph on `V` (`[Fintype V]`), the number of edges is at most `|V|^2`. -/
theorem card_edge_le_sq [Fintype V] (G : RoutingGraph V) :
    Nat.card G.Edge ≤ Fintype.card V ^ 2 := by
  classical
  cases G with
  | undirected G =>
    cases nonempty_fintype G.edgeSet
    have h1 : Nat.card ↥G.edgeSet = Fintype.card G.edgeSet := Nat.card_eq_fintype_card
    have h2 : Fintype.card G.edgeSet ≤ Fintype.card (Sym2 V) :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    have h3 : Fintype.card (Sym2 V) = Nat.choose (Fintype.card V + 1) 2 := Sym2.card
    have h4 : Nat.choose (Fintype.card V + 1) 2 ≤ Fintype.card V ^ 2 := by
      have hch : Nat.choose (Fintype.card V + 1) 2 =
          Fintype.card V * (Fintype.card V + 1) / 2 := by
        rw [Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm]
      rw [hch]
      rcases Nat.eq_zero_or_pos (Fintype.card V) with hz | hpos
      · simp [hz]
      · have hmul : Fintype.card V * (Fintype.card V + 1) ≤ Fintype.card V ^ 2 * 2 := by
          nlinarith
        exact (Nat.div_le_iff_le_mul_add_pred two_pos).mpr (by nlinarith)
    exact h1.trans_le (h2.trans (h3 ▸ h4))
  | directed D =>
    cases nonempty_fintype D.arcSet
    have h1 : Nat.card ↥D.arcSet = Fintype.card D.arcSet := Nat.card_eq_fintype_card
    have h2 : Fintype.card D.arcSet ≤ Fintype.card (V × V) :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    rw [Fintype.card_prod, ← sq] at h2
    exact h1.trans_le h2

private theorem nodup_list_finite [Finite V] : Finite { l : List V // l.Nodup } := by
  cases nonempty_fintype V
  let emb : { l : List V // l.Nodup } →
      Fin (Fintype.card V + 1) × (Fin (Fintype.card V + 1) → Option V) :=
    fun l => (⟨l.1.length, Nat.lt_succ_of_le l.2.length_le_card⟩, fun i => l.1[i.val]?)
  refine Finite.of_injective emb fun l₁ l₂ heq => ?_
  have hlen : l₁.1.length = l₂.1.length := Fin.ext_iff.mp (congrArg Prod.fst heq)
  have hfun := congrArg Prod.snd heq
  refine Subtype.ext (List.ext_getElem hlen fun i hi₁ hi₂ => ?_)
  let idx : Fin (Fintype.card V + 1) :=
    ⟨i, Nat.lt_succ_of_le (hi₁.le.trans l₁.2.length_le_card)⟩
  have hopt : l₁.1[idx.val]? = l₂.1[idx.val]? := congrFun hfun idx
  have hidx₁ : idx.val < l₁.1.length := hi₁
  have hidx₂ : idx.val < l₂.1.length := hi₂
  rw [List.getElem?_eq_getElem hidx₁, List.getElem?_eq_getElem hidx₂] at hopt
  exact Option.some.inj hopt

/-- Every finite vertex graph has finitely many simple $s$-$t$ paths. -/
instance instFinitePath [Finite V] (G : RoutingGraph V) (s t : V) : Finite (G.Path s t) := by
  cases G with
  | undirected G =>
    have : Finite { l : List V // l.Nodup } := nodup_list_finite
    let f : G.Path s t → { l : List V // l.Nodup } := fun p => ⟨p.1.support, p.2.support_nodup⟩
    refine Finite.of_injective f fun p q hp => ?_
    have hsup : p.1.support = q.1.support := congrArg Subtype.val hp
    exact Subtype.ext (SimpleGraph.Walk.ext_support hsup)
  | directed D =>
    have : Finite { l : List V // l.Nodup } := nodup_list_finite
    let f : { p : TauCeti.ArrowWalk D.AdjHom s t // p.IsPath } → { l : List V // l.Nodup } :=
      fun p => ⟨p.1.vertices, (TauCeti.ArrowWalk.isPath_def p.1).mp p.2⟩
    refine Finite.of_injective f fun p q hp => ?_
    have hvert : p.1.vertices = q.1.vertices := congrArg Subtype.val hp
    exact Subtype.ext (TauCeti.ArrowWalk.vertices_injective hvert)

end RoutingGraph

/-! ### Section 4: Application Instance Structures -/

/-- Online fractional knapsack instance (Equation (3)): $n$ items with values $v_j > 0$, weights
$w_j \ge 0$, and capacity $C > 0$. -/
structure KnapsackInstance (n : ℕ) where
  /-- Item values $v \in \mathbb{R}_{> 0}^n$. -/
  v : Fin n → ℝ
  /-- Item weights $w \in \mathbb{R}_{\ge 0}^n$. -/
  w : Fin n → ℝ
  /-- Knapsack capacity $C > 0$. -/
  C : ℝ
  /-- Strict positivity of item values. -/
  v_pos : ∀ j, 0 < v j
  /-- Non-negativity of item weights. -/
  w_nonneg : ∀ j, 0 ≤ w j
  /-- Strict positivity of capacity. -/
  C_pos : 0 < C

/-- Online resource management benefit instance (Equation (4)): $m$ resources of capacities
$c_i > 0$, $n$ jobs with benefits $w_j > 0$ and $r_j$ scheduling alternatives per job, and
non-negative resource requirements $a^k_{ij} \ge 0$. -/
structure ResourceManagementInstance (m n : ℕ) where
  /-- Number of scheduling alternatives $r_j$ per arriving job $j$. -/
  r : Fin n → ℕ
  /-- Resource capacities $c \in \mathbb{R}_{> 0}^m$. -/
  c : Fin m → ℝ
  /-- Job benefits $w \in \mathbb{R}_{> 0}^n$. -/
  w : Fin n → ℝ
  /-- Resource requirement $a^k_{ij} \ge 0$ of resource $i$ for job $j$ under alternative $k$. -/
  a : Fin m → (j : Fin n) → Fin (r j) → ℝ
  /-- Strict positivity of resource capacities. -/
  c_pos : ∀ i, 0 < c i
  /-- Strict positivity of job benefits. -/
  w_pos : ∀ j, 0 < w j
  /-- Non-negativity of resource requirements. -/
  a_nonneg : ∀ i j k, 0 ≤ a i j k

/-- Online throughput maximization instance (Equation (5)) on an undirected or directed graph
$G = (V, E)$ with non-negative edge capacities $c : E \to \mathbb{R}_{\ge 0}$ and online source-sink
requests $(s_j, t_j) \in V \times V$. -/
structure ThroughputMaxInstance (V : Type*) (n : ℕ) where
  /-- Underlying undirected or directed routing graph $G$. -/
  G : RoutingGraph V
  /-- Edge capacities $c : E \to \mathbb{R}_{\ge 0}$. -/
  c : G.Edge → ℝ
  /-- Non-negativity of edge capacities. -/
  c_nonneg : ∀ e, 0 ≤ c e
  /-- Arriving source-sink request pairs $(s_j, t_j) \in V \times V$. -/
  requests : Fin n → V × V

/-- Online network utility maximization (ONUM) instance (Equation (6)) on an undirected or directed
graph $G = (V, E)$ with unit edge capacities, requests $(s_j, t_j) \in V \times V$ with specified
$s_j$-$t_j$ paths $P_j$, rate budgets $b_j > 0$, and concave monotone utilities $g_j$ with
$g_j(0) = 0$. -/
structure ONUMInstance (V : Type*) (n : ℕ) where
  /-- Underlying undirected or directed routing graph $G$. -/
  G : RoutingGraph V
  /-- Arriving source-sink pairs $(s_j, t_j) \in V \times V$. -/
  requests : Fin n → V × V
  /-- Chosen $s_j$-$t_j$ path $P_j$ in $G$ for each request $j$. -/
  path : ∀ j : Fin n, G.Path (requests j).1 (requests j).2
  /-- Per-request rate budget $b_j > 0$. -/
  budget : Fin n → ℝ
  /-- Strict positivity of budgets. -/
  budget_pos : ∀ j, 0 < budget j
  /-- Per-request utility function $g_j : \mathbb{R} \to \mathbb{R}$. -/
  g : Fin n → ℝ → ℝ
  /-- Each $g_j$ is concave on $[0, \infty)$. -/
  g_concave : ∀ j, ConcaveOn ℝ (Set.Ici (0 : ℝ)) (g j)
  /-- Each $g_j$ is monotone on $[0, \infty)$. -/
  g_mono : ∀ j, MonotoneOn (g j) (Set.Ici (0 : ℝ))
  /-- Each $g_j$ vanishes at zero. -/
  g_zero : ∀ j, g j 0 = 0

/-- Online optimization under inventory constraints (OOIC) instance (Equation (7)) over $T$ slots
with inventory capacity $\Delta > 0$, slope bounds $0 < m \le M$, and per-slot revenue functions
$g_t$ that are concave, monotone, and differentiable on $[0, \Delta]$ with $g_t(0) = 0$ and
$g_t'(0) \in [m, M]$ (right-derivative within $[0, \Delta]$). -/
structure OOICInstance (T : ℕ) where
  /-- Total inventory capacity $\Delta > 0$. -/
  Δ : ℝ
  /-- Strict positivity of $\Delta$. -/
  Δ_pos : 0 < Δ
  /-- Lower bound $m > 0$ on marginal revenue at zero. -/
  mSlope : ℝ
  /-- Upper bound $M \ge m$ on marginal revenue at zero. -/
  MSlope : ℝ
  /-- Strict positivity of $m$. -/
  mSlope_pos : 0 < mSlope
  /-- Slope interval consistency $m \le M$. -/
  mSlope_le_MSlope : mSlope ≤ MSlope
  /-- Per-slot revenue function $g_t : \mathbb{R} \to \mathbb{R}$. -/
  g : Fin T → ℝ → ℝ
  /-- Each $g_t$ is concave on $[0, \Delta]$. -/
  g_concave : ∀ t, ConcaveOn ℝ (Set.Icc (0 : ℝ) Δ) (g t)
  /-- Each $g_t$ is monotone on $[0, \Delta]$. -/
  g_mono : ∀ t, MonotoneOn (g t) (Set.Icc (0 : ℝ) Δ)
  /-- Zero allocation yields zero revenue: $g_t(0) = 0$. -/
  g_zero : ∀ t, g t 0 = 0
  /-- Each $g_t$ is differentiable on $[0, \Delta]$. -/
  g_diff : ∀ t, DifferentiableOn ℝ (g t) (Set.Icc (0 : ℝ) Δ)
  /-- Each right derivative $g_t'(0)$ within $[0, \Delta]$ lies in $[m, M]$. -/
  g_deriv_mem : ∀ t,
    derivWithin (g t) (Set.Icc (0 : ℝ) Δ) 0 ∈ Set.Icc mSlope MSlope

/-- Online covering linear program
$\min \{c^\top x : x \in \mathbb{R}_{\ge 0}^n, A x \ge \mathbf{1}\}$ (Equation (8)) with
$A \in \mathbb{R}_{\ge 0}^{m \times n}$ and $c \in \mathbb{R}_{> 0}^n$. -/
structure CoveringLP (m n : ℕ) where
  /-- Non-negative covering constraint matrix $A \in \mathbb{R}_{\ge 0}^{m \times n}$. -/
  A : Matrix (Fin m) (Fin n) ℝ
  /-- Strictly positive linear cost vector $c \in \mathbb{R}_{> 0}^n$. -/
  c : Fin n → ℝ
  /-- Non-negativity of matrix entries. -/
  A_nonneg : ∀ i j, 0 ≤ A i j
  /-- Strict positivity of cost coefficients. -/
  c_pos : ∀ j, 0 < c j

namespace CoveringLP

theorem c_nonneg (C : CoveringLP m n) (j : Fin n) : 0 ≤ C.c j :=
  le_of_lt (C.c_pos j)

/-- Linear covering objective $c^\top x = \sum_{j=1}^n c_j x_j$. -/
def cost (C : CoveringLP m n) (x : Fin n → ℝ) : ℝ :=
  ∑ j : Fin n, C.c j * x j

theorem cost_def (C : CoveringLP m n) (x : Fin n → ℝ) :
    C.cost x = ∑ j : Fin n, C.c j * x j := by
  unfold cost
  rfl

@[simp, grind =]
theorem cost_zero (C : CoveringLP m n) : C.cost 0 = 0 := by
  simp [cost]

@[simp, grind =]
theorem cost_add (C : CoveringLP m n) (x y : Fin n → ℝ) :
    C.cost (x + y) = C.cost x + C.cost y := by
  simp [cost, mul_add, sum_add_distrib]

theorem cost_eq_dotProduct (C : CoveringLP m n) (x : Fin n → ℝ) :
    C.cost x = C.c ⬝ᵥ x := by
  unfold cost
  rfl

/-- Feasibility for a covering LP via `LinearProgramming.IsIneqPrimalFeasible`:
$x \ge 0$ and $(A x)_i \ge 1$ for every row $i \in \mathrm{Fin}\,m$. -/
def IsFeasible (C : CoveringLP m n) (x : Fin n → ℝ) : Prop :=
  LinearProgramming.IsIneqPrimalFeasible C.A (fun _ => 1) x

theorem isFeasible_def (C : CoveringLP m n) (x : Fin n → ℝ) :
    C.IsFeasible x ↔ LinearProgramming.IsIneqPrimalFeasible C.A (fun _ => 1) x := Iff.rfl

@[simp, grind =]
theorem isFeasible_iff (C : CoveringLP m n) (x : Fin n → ℝ) :
    C.IsFeasible x ↔ 0 ≤ x ∧ ∀ i : Fin m, 1 ≤ (C.A *ᵥ x) i := by
  rw [IsFeasible, LinearProgramming.isIneqPrimalFeasible_iff]
  exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

theorem IsFeasible.nonneg {C : CoveringLP m n} {x : Fin n → ℝ} (hx : C.IsFeasible x) : 0 ≤ x :=
  (C.isFeasible_iff x).mp hx |>.1

theorem IsFeasible.one_le_mulVec {C : CoveringLP m n} {x : Fin n → ℝ} (hx : C.IsFeasible x)
    (i : Fin m) : 1 ≤ (C.A *ᵥ x) i :=
  (C.isFeasible_iff x).mp hx |>.2 i

theorem IsFeasible.to_isIneqPrimalFeasible {C : CoveringLP m n} {x : Fin n → ℝ}
    (hx : C.IsFeasible x) : LinearProgramming.IsIneqPrimalFeasible C.A (fun _ => 1) x :=
  hx

theorem IsFeasible.mk' {C : CoveringLP m n} {x : Fin n → ℝ}
    (hx0 : 0 ≤ x) (hAx : ∀ i : Fin m, 1 ≤ (C.A *ᵥ x) i) : C.IsFeasible x :=
  (C.isFeasible_iff x).mpr ⟨hx0, hAx⟩

end CoveringLP

end Papers.arxiv_2406_03574
