module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Connor W. Magoon, Fengyu Yang, Noam
   Aigerman, Shahar Z. Kovalsky, "Differentiation Through Black-Box Quadratic Programming
   Solvers", arXiv:2410.06324 (v1), https://arxiv.org/abs/2410.06324. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Core Definitions for Differentiable Mixed Quadratic Programming

Core definitions and API lemmas for mixed equality-and-inequality constrained quadratic
programs and their active-set KKT reductions, building on `Optimization.qpObj`,
`Optimization.IsQPFeasible`, and `Optimization.NonlinearProgram`.

## Main declarations

- Mixed QP setup: `IsMixedQPFeasible`, `mixedQPFeasibleSet`, `IsMixedQPPrimalOpt`,
  `IsMixedQPKKT`, `mixedQPActiveSet`, `mixedQPActiveFinset`.
- Constraint qualification and nondegeneracy: `HasMixedQPSubsetLICQ`, `HasMixedQPActiveLICQ`,
  `HasMixedQPStrictComplementarity`, `IsNondegenerateMixedQPKKT`.
- Reduced equality-constrained QP and KKT block systems: `activeSubmatrix`, `activeRhs`,
  `IsReducedEqQPFeasible`, `IsReducedEqQPPrimalOpt`, `IsReducedEqQPKKT`,
  `reducedConstraintMatrix`, `reducedConstraintRhs`, `reducedKKTMatrix`, `reducedKKTRhs`,
  `fullKKTMatrix`, `fullKKTRhs`, `extendActiveDual`, `restrictActiveDual`.
- Canonical bridges: `stackedMatrix`, `stackedRhs`, `toMixedNonlinearProgram`.

## Source correspondence

Formalizes the core definitions from `arXiv:2410.06324v1`:
- `sections/preliminaries.tex`: standard QP `\label{eqn:QP}`, KKT system `\label{eqn:KKT}`,
  active set $J(\theta)$, and full KKT derivative system `\label{eqn:full_derivative}`.
- `sections/method.tex`: reduced equality-constrained QP `\label{eqn:rQP}` and reduced KKT
  matrix $K_J$ / right-hand side $v_J$ in `\label{thm:explicit_diff}` and `\label{alg:qp_diff}`.

## Formalization Notes

None in definitions; see `README.md#formalization-notes` for statement-level notes on
`sections/preliminaries.tex:41` and `sections/appendix.tex:204`.
-/

public section

open Matrix Set
open scoped BigOperators

namespace Papers.arxiv_2410_06324

/-! ### 1. Mixed Equality-and-Inequality Quadratic Program Definitions -/

section MixedQPDefs

variable {ι ιEq ιIneq : Type*}

section FeasibleDefs
variable [Fintype ι]

/-- Primal feasibility predicate for mixed linear equality and inequality constraints
`A *ᵥ z = b` and `C *ᵥ z ≤ d` (reusing `Optimization.IsQPFeasible`). -/
def IsMixedQPFeasible (A : Matrix ιEq ι ℝ) (b : ιEq → ℝ) (C : Matrix ιIneq ι ℝ)
    (d : ιIneq → ℝ) (z : ι → ℝ) : Prop :=
  A *ᵥ z = b ∧ Optimization.IsQPFeasible C d z

lemma isMixedQPFeasible_def (A : Matrix ιEq ι ℝ) (b : ιEq → ℝ) (C : Matrix ιIneq ι ℝ)
    (d : ιIneq → ℝ) (z : ι → ℝ) :
    IsMixedQPFeasible A b C d z = (A *ᵥ z = b ∧ Optimization.IsQPFeasible C d z) := by rfl

@[simp, grind =]
lemma isMixedQPFeasible_iff {A : Matrix ιEq ι ℝ} {b : ιEq → ℝ} {C : Matrix ιIneq ι ℝ}
    {d : ιIneq → ℝ} {z : ι → ℝ} :
    IsMixedQPFeasible A b C d z ↔ A *ᵥ z = b ∧ Optimization.IsQPFeasible C d z := by rfl

/-- Projection of equality feasibility `A *ᵥ z = b`. -/
theorem IsMixedQPFeasible.eq_feasible {A : Matrix ιEq ι ℝ} {b : ιEq → ℝ}
    {C : Matrix ιIneq ι ℝ} {d : ιIneq → ℝ} {z : ι → ℝ}
    (h : IsMixedQPFeasible A b C d z) : A *ᵥ z = b := h.1

/-- Projection of inequality feasibility `Optimization.IsQPFeasible C d z`. -/
theorem IsMixedQPFeasible.ineq_feasible {A : Matrix ιEq ι ℝ} {b : ιEq → ℝ}
    {C : Matrix ιIneq ι ℝ} {d : ιIneq → ℝ} {z : ι → ℝ}
    (h : IsMixedQPFeasible A b C d z) : Optimization.IsQPFeasible C d z := h.2

/-- Feasible polyhedron `{z | IsMixedQPFeasible A b C d z}` of the mixed QP. -/
def mixedQPFeasibleSet (A : Matrix ιEq ι ℝ) (b : ιEq → ℝ) (C : Matrix ιIneq ι ℝ)
    (d : ιIneq → ℝ) : Set (ι → ℝ) :=
  {z | IsMixedQPFeasible A b C d z}

lemma mixedQPFeasibleSet_def (A : Matrix ιEq ι ℝ) (b : ιEq → ℝ) (C : Matrix ιIneq ι ℝ)
    (d : ιIneq → ℝ) :
    mixedQPFeasibleSet A b C d = {z | IsMixedQPFeasible A b C d z} := by rfl

@[simp, grind =]
lemma mem_mixedQPFeasibleSet_iff {A : Matrix ιEq ι ℝ} {b : ιEq → ℝ} {C : Matrix ιIneq ι ℝ}
    {d : ιIneq → ℝ} {z : ι → ℝ} :
    z ∈ mixedQPFeasibleSet A b C d ↔ IsMixedQPFeasible A b C d z := by rfl

/-- Global primal optimality predicate for the mixed QP minimizing `Optimization.qpObj P q`
subject to `A *ᵥ z = b` and `C *ᵥ z ≤ d`. -/
def IsMixedQPPrimalOpt (P : Matrix ι ι ℝ) (q : ι → ℝ) (A : Matrix ιEq ι ℝ)
    (b : ιEq → ℝ) (C : Matrix ιIneq ι ℝ) (d : ιIneq → ℝ) (z : ι → ℝ) : Prop :=
  IsMixedQPFeasible A b C d z ∧
    ∀ w : ι → ℝ, IsMixedQPFeasible A b C d w →
      Optimization.qpObj P q z ≤ Optimization.qpObj P q w

lemma isMixedQPPrimalOpt_def (P : Matrix ι ι ℝ) (q : ι → ℝ)
    (A : Matrix ιEq ι ℝ) (b : ιEq → ℝ) (C : Matrix ιIneq ι ℝ) (d : ιIneq → ℝ) (z : ι → ℝ) :
    IsMixedQPPrimalOpt P q A b C d z =
      (IsMixedQPFeasible A b C d z ∧
        ∀ w : ι → ℝ, IsMixedQPFeasible A b C d w →
          Optimization.qpObj P q z ≤ Optimization.qpObj P q w) := by rfl

@[simp, grind =]
lemma isMixedQPPrimalOpt_iff {P : Matrix ι ι ℝ} {q : ι → ℝ}
    {A : Matrix ιEq ι ℝ} {b : ιEq → ℝ} {C : Matrix ιIneq ι ℝ} {d : ιIneq → ℝ} {z : ι → ℝ} :
    IsMixedQPPrimalOpt P q A b C d z ↔
      IsMixedQPFeasible A b C d z ∧
        ∀ w : ι → ℝ, IsMixedQPFeasible A b C d w →
          Optimization.qpObj P q z ≤ Optimization.qpObj P q w := by rfl

/-- Primal feasibility projection from `IsMixedQPPrimalOpt`. -/
theorem IsMixedQPPrimalOpt.feasible {P : Matrix ι ι ℝ} {q : ι → ℝ}
    {A : Matrix ιEq ι ℝ} {b : ιEq → ℝ} {C : Matrix ιIneq ι ℝ} {d : ιIneq → ℝ} {z : ι → ℝ}
    (h : IsMixedQPPrimalOpt P q A b C d z) : IsMixedQPFeasible A b C d z := h.1

/-- Objective minimality projection from `IsMixedQPPrimalOpt`. -/
theorem IsMixedQPPrimalOpt.le_of_feasible {P : Matrix ι ι ℝ} {q : ι → ℝ}
    {A : Matrix ιEq ι ℝ} {b : ιEq → ℝ} {C : Matrix ιIneq ι ℝ} {d : ιIneq → ℝ}
    {z w : ι → ℝ} (h : IsMixedQPPrimalOpt P q A b C d z)
    (hw : IsMixedQPFeasible A b C d w) :
    Optimization.qpObj P q z ≤ Optimization.qpObj P q w := h.2 w hw

/-- Characterization of `IsMixedQPPrimalOpt` via `IsMinOn`. -/
theorem isMixedQPPrimalOpt_iff_isMinOn {P : Matrix ι ι ℝ} {q : ι → ℝ}
    {A : Matrix ιEq ι ℝ} {b : ιEq → ℝ} {C : Matrix ιIneq ι ℝ} {d : ιIneq → ℝ} {z : ι → ℝ} :
    IsMixedQPPrimalOpt P q A b C d z ↔
      z ∈ mixedQPFeasibleSet A b C d ∧
        IsMinOn (Optimization.qpObj P q) (mixedQPFeasibleSet A b C d) z :=
  ⟨fun h ↦ ⟨h.1, fun _ hw ↦ h.2 _ hw⟩, fun h ↦ ⟨h.1, fun _ hw ↦ h.2 hw⟩⟩

/-- First-order Karush-Kuhn-Tucker conditions for the mixed QP (`eqn:KKT`):
`P *ᵥ z + q + Aᵀ *ᵥ lam + Cᵀ *ᵥ mu = 0`, `A *ᵥ z = b`, `C *ᵥ z ≤ d`, `0 ≤ mu`, and
complementary slackness `mu j * ((C *ᵥ z) j - d j) = 0`. -/
def IsMixedQPKKT [Fintype ιEq] [Fintype ιIneq] (P : Matrix ι ι ℝ) (q : ι → ℝ)
    (A : Matrix ιEq ι ℝ) (b : ιEq → ℝ) (C : Matrix ιIneq ι ℝ) (d : ιIneq → ℝ)
    (z : ι → ℝ) (lam : ιEq → ℝ) (mu : ιIneq → ℝ) : Prop :=
  IsMixedQPFeasible A b C d z ∧ (∀ j, 0 ≤ mu j) ∧
    (∀ j, mu j * ((C *ᵥ z) j - d j) = 0) ∧ P *ᵥ z + q + Aᵀ *ᵥ lam + Cᵀ *ᵥ mu = 0

lemma isMixedQPKKT_def [Fintype ιEq] [Fintype ιIneq] (P : Matrix ι ι ℝ)
    (q : ι → ℝ) (A : Matrix ιEq ι ℝ) (b : ιEq → ℝ) (C : Matrix ιIneq ι ℝ) (d : ιIneq → ℝ)
    (z : ι → ℝ) (lam : ιEq → ℝ) (mu : ιIneq → ℝ) :
    IsMixedQPKKT P q A b C d z lam mu =
      (IsMixedQPFeasible A b C d z ∧ (∀ j, 0 ≤ mu j) ∧
        (∀ j, mu j * ((C *ᵥ z) j - d j) = 0) ∧
        P *ᵥ z + q + Aᵀ *ᵥ lam + Cᵀ *ᵥ mu = 0) := by rfl

@[simp, grind =]
lemma isMixedQPKKT_iff [Fintype ιEq] [Fintype ιIneq] {P : Matrix ι ι ℝ}
    {q : ι → ℝ} {A : Matrix ιEq ι ℝ} {b : ιEq → ℝ} {C : Matrix ιIneq ι ℝ} {d : ιIneq → ℝ}
    {z : ι → ℝ} {lam : ιEq → ℝ} {mu : ιIneq → ℝ} :
    IsMixedQPKKT P q A b C d z lam mu ↔
      IsMixedQPFeasible A b C d z ∧ (∀ j, 0 ≤ mu j) ∧
        (∀ j, mu j * ((C *ᵥ z) j - d j) = 0) ∧
        P *ᵥ z + q + Aᵀ *ᵥ lam + Cᵀ *ᵥ mu = 0 := by rfl

section MixedKKTProjections

variable [Fintype ιEq] [Fintype ιIneq] {P : Matrix ι ι ℝ} {q : ι → ℝ}
  {A : Matrix ιEq ι ℝ} {b : ιEq → ℝ} {C : Matrix ιIneq ι ℝ} {d : ιIneq → ℝ}
  {z : ι → ℝ} {lam : ιEq → ℝ} {mu : ιIneq → ℝ}

/-- Primal feasibility projection from `IsMixedQPKKT`. -/
theorem IsMixedQPKKT.feasible (h : IsMixedQPKKT P q A b C d z lam mu) :
    IsMixedQPFeasible A b C d z := h.1

/-- Nonnegativity of inequality dual multipliers from `IsMixedQPKKT`. -/
theorem IsMixedQPKKT.mu_nonneg (h : IsMixedQPKKT P q A b C d z lam mu) (j : ιIneq) :
    0 ≤ mu j := h.2.1 j

/-- Complementary slackness projection from `IsMixedQPKKT`. -/
theorem IsMixedQPKKT.comp_slack (h : IsMixedQPKKT P q A b C d z lam mu) (j : ιIneq) :
    mu j * ((C *ᵥ z) j - d j) = 0 := h.2.2.1 j

/-- Stationarity equation projection from `IsMixedQPKKT`. -/
theorem IsMixedQPKKT.stationarity (h : IsMixedQPKKT P q A b C d z lam mu) :
    P *ᵥ z + q + Aᵀ *ᵥ lam + Cᵀ *ᵥ mu = 0 := h.2.2.2

end MixedKKTProjections

/-- Active inequality constraint set `J = {j | (C *ᵥ z) j = d j}` at primal point `z`. -/
def mixedQPActiveSet (C : Matrix ιIneq ι ℝ) (d : ιIneq → ℝ) (z : ι → ℝ) : Set ιIneq :=
  {j | (C *ᵥ z) j = d j}

lemma mixedQPActiveSet_def (C : Matrix ιIneq ι ℝ) (d : ιIneq → ℝ) (z : ι → ℝ) :
    mixedQPActiveSet C d z = {j | (C *ᵥ z) j = d j} := by rfl

@[simp, grind =]
lemma mem_mixedQPActiveSet_iff {C : Matrix ιIneq ι ℝ} {d : ιIneq → ℝ}
    {z : ι → ℝ} {j : ιIneq} :
    j ∈ mixedQPActiveSet C d z ↔ (C *ᵥ z) j = d j := by rfl

/-- Finset version of the active inequality constraint set for finite `ιIneq`. -/
noncomputable def mixedQPActiveFinset [Fintype ιIneq] (C : Matrix ιIneq ι ℝ)
    (d : ιIneq → ℝ) (z : ι → ℝ) : Finset ιIneq :=
  @Finset.filter ιIneq (fun j ↦ (C *ᵥ z) j = d j) (Classical.decPred _) Finset.univ

lemma mixedQPActiveFinset_def [Fintype ιIneq] (C : Matrix ιIneq ι ℝ)
    (d : ιIneq → ℝ) (z : ι → ℝ) :
    mixedQPActiveFinset C d z =
      @Finset.filter ιIneq (fun j ↦ (C *ᵥ z) j = d j) (Classical.decPred _) Finset.univ := by
  rfl

@[simp, grind =]
lemma mem_mixedQPActiveFinset_iff [Fintype ιIneq] {C : Matrix ιIneq ι ℝ}
    {d : ιIneq → ℝ} {z : ι → ℝ} {j : ιIneq} :
    j ∈ mixedQPActiveFinset C d z ↔ (C *ᵥ z) j = d j := by
  classical
  simp [mixedQPActiveFinset_def]

@[simp, grind =]
lemma coe_mixedQPActiveFinset [Fintype ιIneq] (C : Matrix ιIneq ι ℝ)
    (d : ιIneq → ℝ) (z : ι → ℝ) :
    (mixedQPActiveFinset C d z : Set ιIneq) = mixedQPActiveSet C d z := by
  ext j; simp

/-- At a feasible point, every inactive constraint satisfies strict inequality
`(C *ᵥ z) j < d j`. -/
theorem lt_of_isMixedQPFeasible_of_notMem_active {A : Matrix ιEq ι ℝ}
    {b : ιEq → ℝ} {C : Matrix ιIneq ι ℝ} {d : ιIneq → ℝ} {z : ι → ℝ}
    (hz : IsMixedQPFeasible A b C d z) {j : ιIneq} (hj : j ∉ mixedQPActiveSet C d z) :
    (C *ᵥ z) j < d j :=
  lt_of_le_of_ne (hz.2 j) hj

/-- At any mixed QP KKT point, multipliers of inactive constraints vanish. -/
theorem IsMixedQPKKT.mu_eq_zero_of_notMem_active [Fintype ιEq] [Fintype ιIneq]
    {P : Matrix ι ι ℝ} {q : ι → ℝ} {A : Matrix ιEq ι ℝ} {b : ιEq → ℝ}
    {C : Matrix ιIneq ι ℝ} {d : ιIneq → ℝ} {z : ι → ℝ} {lam : ιEq → ℝ} {mu : ιIneq → ℝ}
    (hkkt : IsMixedQPKKT P q A b C d z lam mu) {j : ιIneq}
    (hj : j ∉ mixedQPActiveSet C d z) : mu j = 0 :=
  (mul_eq_zero.mp (hkkt.comp_slack j)).resolve_right (sub_ne_zero.mpr hj)

end FeasibleDefs

end MixedQPDefs

/-! ### 2. Constraint Qualification, Strict Complementarity, and Nondegeneracy -/

section NondegeneracyDefs

variable {ι ιEq ιIneq : Type*}

/-- Linear independence of the equality rows `A` together with rows of `C` indexed by `J`. -/
def HasMixedQPSubsetLICQ (A : Matrix ιEq ι ℝ) (C : Matrix ιIneq ι ℝ) (J : Set ιIneq) : Prop :=
  LinearIndependent ℝ (Sum.elim (fun i : ιEq ↦ A i) (fun j : J ↦ C j.1))

lemma hasMixedQPSubsetLICQ_def (A : Matrix ιEq ι ℝ) (C : Matrix ιIneq ι ℝ) (J : Set ιIneq) :
    HasMixedQPSubsetLICQ A C J =
      LinearIndependent ℝ (Sum.elim (fun i : ιEq ↦ A i) (fun j : J ↦ C j.1)) := by rfl

@[simp, grind =]
lemma hasMixedQPSubsetLICQ_iff {A : Matrix ιEq ι ℝ} {C : Matrix ιIneq ι ℝ} {J : Set ιIneq} :
    HasMixedQPSubsetLICQ A C J ↔
      LinearIndependent ℝ (Sum.elim (fun i : ιEq ↦ A i) (fun j : J ↦ C j.1)) := by rfl

/-- Active-set linear independence constraint qualification (LICQ) at `z`: rows of `A` and
active rows `C_J` are linearly independent. -/
def HasMixedQPActiveLICQ [Fintype ι] (A : Matrix ιEq ι ℝ) (C : Matrix ιIneq ι ℝ)
    (d : ιIneq → ℝ) (z : ι → ℝ) : Prop :=
  HasMixedQPSubsetLICQ A C (mixedQPActiveSet C d z)

lemma hasMixedQPActiveLICQ_def [Fintype ι] (A : Matrix ιEq ι ℝ) (C : Matrix ιIneq ι ℝ)
    (d : ιIneq → ℝ) (z : ι → ℝ) :
    HasMixedQPActiveLICQ A C d z = HasMixedQPSubsetLICQ A C (mixedQPActiveSet C d z) := by rfl

@[simp, grind =]
lemma hasMixedQPActiveLICQ_iff [Fintype ι] {A : Matrix ιEq ι ℝ} {C : Matrix ιIneq ι ℝ}
    {d : ιIneq → ℝ} {z : ι → ℝ} :
    HasMixedQPActiveLICQ A C d z ↔ HasMixedQPSubsetLICQ A C (mixedQPActiveSet C d z) := by rfl

/-- Strict complementary slackness at `(z, mu)`: every active inequality `j` has `0 < mu j`. -/
def HasMixedQPStrictComplementarity [Fintype ι] (C : Matrix ιIneq ι ℝ) (d : ιIneq → ℝ)
    (z : ι → ℝ) (mu : ιIneq → ℝ) : Prop :=
  ∀ j ∈ mixedQPActiveSet C d z, 0 < mu j

lemma hasMixedQPStrictComplementarity_def [Fintype ι] (C : Matrix ιIneq ι ℝ) (d : ιIneq → ℝ)
    (z : ι → ℝ) (mu : ιIneq → ℝ) :
    HasMixedQPStrictComplementarity C d z mu =
      (∀ j ∈ mixedQPActiveSet C d z, 0 < mu j) := by rfl

@[simp, grind =]
lemma hasMixedQPStrictComplementarity_iff [Fintype ι] {C : Matrix ιIneq ι ℝ} {d : ιIneq → ℝ}
    {z : ι → ℝ} {mu : ιIneq → ℝ} :
    HasMixedQPStrictComplementarity C d z mu ↔ ∀ j ∈ mixedQPActiveSet C d z, 0 < mu j := by rfl

/-- Nondegenerate KKT solution of a strictly convex mixed QP: `P.PosDef`, first-order KKT
optimality, active LICQ, and strict complementary slackness. -/
def IsNondegenerateMixedQPKKT [Fintype ι] [Fintype ιEq] [Fintype ιIneq]
    (P : Matrix ι ι ℝ) (q : ι → ℝ) (A : Matrix ιEq ι ℝ) (b : ιEq → ℝ)
    (C : Matrix ιIneq ι ℝ) (d : ιIneq → ℝ) (z : ι → ℝ) (lam : ιEq → ℝ)
    (mu : ιIneq → ℝ) : Prop :=
  P.PosDef ∧ IsMixedQPKKT P q A b C d z lam mu ∧
    HasMixedQPActiveLICQ A C d z ∧ HasMixedQPStrictComplementarity C d z mu

lemma isNondegenerateMixedQPKKT_def [Fintype ι] [Fintype ιEq] [Fintype ιIneq]
    (P : Matrix ι ι ℝ) (q : ι → ℝ) (A : Matrix ιEq ι ℝ) (b : ιEq → ℝ)
    (C : Matrix ιIneq ι ℝ) (d : ιIneq → ℝ) (z : ι → ℝ) (lam : ιEq → ℝ)
    (mu : ιIneq → ℝ) :
    IsNondegenerateMixedQPKKT P q A b C d z lam mu =
      (P.PosDef ∧ IsMixedQPKKT P q A b C d z lam mu ∧
        HasMixedQPActiveLICQ A C d z ∧ HasMixedQPStrictComplementarity C d z mu) := by rfl

@[simp, grind =]
lemma isNondegenerateMixedQPKKT_iff [Fintype ι] [Fintype ιEq] [Fintype ιIneq]
    {P : Matrix ι ι ℝ} {q : ι → ℝ} {A : Matrix ιEq ι ℝ} {b : ιEq → ℝ}
    {C : Matrix ιIneq ι ℝ} {d : ιIneq → ℝ} {z : ι → ℝ} {lam : ιEq → ℝ}
    {mu : ιIneq → ℝ} :
    IsNondegenerateMixedQPKKT P q A b C d z lam mu ↔
      P.PosDef ∧ IsMixedQPKKT P q A b C d z lam mu ∧
        HasMixedQPActiveLICQ A C d z ∧ HasMixedQPStrictComplementarity C d z mu := by rfl

section NondegenerateMixedProjections

variable [Fintype ι] [Fintype ιEq] [Fintype ιIneq] {P : Matrix ι ι ℝ} {q : ι → ℝ}
  {A : Matrix ιEq ι ℝ} {b : ιEq → ℝ} {C : Matrix ιIneq ι ℝ} {d : ιIneq → ℝ}
  {z : ι → ℝ} {lam : ιEq → ℝ} {mu : ιIneq → ℝ}

/-- Positive definiteness projection from `IsNondegenerateMixedQPKKT`. -/
theorem IsNondegenerateMixedQPKKT.posDef (h : IsNondegenerateMixedQPKKT P q A b C d z lam mu) :
    P.PosDef := h.1

/-- KKT projection from `IsNondegenerateMixedQPKKT`. -/
theorem IsNondegenerateMixedQPKKT.isMixedQPKKT
    (h : IsNondegenerateMixedQPKKT P q A b C d z lam mu) :
    IsMixedQPKKT P q A b C d z lam mu := h.2.1

/-- Active-set LICQ projection from `IsNondegenerateMixedQPKKT`. -/
theorem IsNondegenerateMixedQPKKT.hasLICQ
    (h : IsNondegenerateMixedQPKKT P q A b C d z lam mu) :
    HasMixedQPActiveLICQ A C d z := h.2.2.1

/-- Strict complementarity projection from `IsNondegenerateMixedQPKKT`. -/
theorem IsNondegenerateMixedQPKKT.hasStrictComplementarity
    (h : IsNondegenerateMixedQPKKT P q A b C d z lam mu) :
    HasMixedQPStrictComplementarity C d z mu := h.2.2.2

end NondegenerateMixedProjections

end NondegeneracyDefs

/-! ### 3. Reduced Equality-Constrained QP and KKT Block Systems -/

section ReducedEqQPDefs

variable {ι ιEq ιIneq : Type*}

/-- Submatrix `C_J` obtained by restricting `C` to rows indexed by `J : Finset ιIneq`. -/
def activeSubmatrix (C : Matrix ιIneq ι ℝ) (J : Finset ιIneq) : Matrix ↥J ι ℝ :=
  C.submatrix Subtype.val id

lemma activeSubmatrix_def (C : Matrix ιIneq ι ℝ) (J : Finset ιIneq) :
    activeSubmatrix C J = C.submatrix Subtype.val id := by rfl

@[simp, grind =]
lemma activeSubmatrix_apply (C : Matrix ιIneq ι ℝ) (J : Finset ιIneq) (j : ↥J) (i : ι) :
    activeSubmatrix C J j i = C j.1 i := by rfl

/-- Restricted right-hand side `d_J` on `J : Finset ιIneq`. -/
def activeRhs (d : ιIneq → ℝ) (J : Finset ιIneq) : ↥J → ℝ :=
  fun j ↦ d j.1

lemma activeRhs_def (d : ιIneq → ℝ) (J : Finset ιIneq) :
    activeRhs d J = fun j ↦ d j.1 := by rfl

@[simp, grind =]
lemma activeRhs_apply (d : ιIneq → ℝ) (J : Finset ιIneq) (j : ↥J) :
    activeRhs d J j = d j.1 := by rfl

/-- Primal feasibility for the reduced equality-constrained QP (`eqn:rQP`):
`A *ᵥ z = b` and `C_J *ᵥ z = d_J`. -/
def IsReducedEqQPFeasible [Fintype ι] (A : Matrix ιEq ι ℝ) (b : ιEq → ℝ)
    (C : Matrix ιIneq ι ℝ) (d : ιIneq → ℝ) (J : Finset ιIneq) (z : ι → ℝ) : Prop :=
  A *ᵥ z = b ∧ activeSubmatrix C J *ᵥ z = activeRhs d J

lemma isReducedEqQPFeasible_def [Fintype ι] (A : Matrix ιEq ι ℝ) (b : ιEq → ℝ)
    (C : Matrix ιIneq ι ℝ) (d : ιIneq → ℝ) (J : Finset ιIneq) (z : ι → ℝ) :
    IsReducedEqQPFeasible A b C d J z =
      (A *ᵥ z = b ∧ activeSubmatrix C J *ᵥ z = activeRhs d J) := by rfl

@[simp, grind =]
lemma isReducedEqQPFeasible_iff [Fintype ι] {A : Matrix ιEq ι ℝ} {b : ιEq → ℝ}
    {C : Matrix ιIneq ι ℝ} {d : ιIneq → ℝ} {J : Finset ιIneq} {z : ι → ℝ} :
    IsReducedEqQPFeasible A b C d J z ↔
      A *ᵥ z = b ∧ ∀ j : ↥J, (C *ᵥ z) j.1 = d j.1 := by
  rw [isReducedEqQPFeasible_def]
  refine and_congr_right fun _ ↦ ⟨fun h j ↦ congr_fun h j, fun h ↦ funext fun j ↦ h j⟩

/-- Global primal optimality for the reduced equality-constrained QP (`eqn:rQP`). -/
def IsReducedEqQPPrimalOpt [Fintype ι] (P : Matrix ι ι ℝ) (q : ι → ℝ)
    (A : Matrix ιEq ι ℝ) (b : ιEq → ℝ) (C : Matrix ιIneq ι ℝ) (d : ιIneq → ℝ)
    (J : Finset ιIneq) (z : ι → ℝ) : Prop :=
  IsReducedEqQPFeasible A b C d J z ∧
    ∀ w : ι → ℝ, IsReducedEqQPFeasible A b C d J w →
      Optimization.qpObj P q z ≤ Optimization.qpObj P q w

lemma isReducedEqQPPrimalOpt_def [Fintype ι] (P : Matrix ι ι ℝ) (q : ι → ℝ)
    (A : Matrix ιEq ι ℝ) (b : ιEq → ℝ) (C : Matrix ιIneq ι ℝ) (d : ιIneq → ℝ)
    (J : Finset ιIneq) (z : ι → ℝ) :
    IsReducedEqQPPrimalOpt P q A b C d J z =
      (IsReducedEqQPFeasible A b C d J z ∧
        ∀ w : ι → ℝ, IsReducedEqQPFeasible A b C d J w →
          Optimization.qpObj P q z ≤ Optimization.qpObj P q w) := by rfl

@[simp, grind =]
lemma isReducedEqQPPrimalOpt_iff [Fintype ι] {P : Matrix ι ι ℝ} {q : ι → ℝ}
    {A : Matrix ιEq ι ℝ} {b : ιEq → ℝ} {C : Matrix ιIneq ι ℝ} {d : ιIneq → ℝ}
    {J : Finset ιIneq} {z : ι → ℝ} :
    IsReducedEqQPPrimalOpt P q A b C d J z ↔
      IsReducedEqQPFeasible A b C d J z ∧
        ∀ w : ι → ℝ, IsReducedEqQPFeasible A b C d J w →
          Optimization.qpObj P q z ≤ Optimization.qpObj P q w := by rfl

/-- KKT conditions for the reduced equality-constrained QP (`eqn:apdx_rKKT`). -/
def IsReducedEqQPKKT [Fintype ι] [Fintype ιEq] (P : Matrix ι ι ℝ) (q : ι → ℝ)
    (A : Matrix ιEq ι ℝ) (b : ιEq → ℝ) (C : Matrix ιIneq ι ℝ) (d : ιIneq → ℝ)
    (J : Finset ιIneq) (z : ι → ℝ) (lam : ιEq → ℝ) (muJ : ↥J → ℝ) : Prop :=
  IsReducedEqQPFeasible A b C d J z ∧
    P *ᵥ z + q + Aᵀ *ᵥ lam + (activeSubmatrix C J)ᵀ *ᵥ muJ = 0

lemma isReducedEqQPKKT_def [Fintype ι] [Fintype ιEq] (P : Matrix ι ι ℝ) (q : ι → ℝ)
    (A : Matrix ιEq ι ℝ) (b : ιEq → ℝ) (C : Matrix ιIneq ι ℝ) (d : ιIneq → ℝ)
    (J : Finset ιIneq) (z : ι → ℝ) (lam : ιEq → ℝ) (muJ : ↥J → ℝ) :
    IsReducedEqQPKKT P q A b C d J z lam muJ =
      (IsReducedEqQPFeasible A b C d J z ∧
        P *ᵥ z + q + Aᵀ *ᵥ lam + (activeSubmatrix C J)ᵀ *ᵥ muJ = 0) := by rfl

@[simp, grind =]
lemma isReducedEqQPKKT_iff [Fintype ι] [Fintype ιEq] {P : Matrix ι ι ℝ} {q : ι → ℝ}
    {A : Matrix ιEq ι ℝ} {b : ιEq → ℝ} {C : Matrix ιIneq ι ℝ} {d : ιIneq → ℝ}
    {J : Finset ιIneq} {z : ι → ℝ} {lam : ιEq → ℝ} {muJ : ↥J → ℝ} :
    IsReducedEqQPKKT P q A b C d J z lam muJ ↔
      IsReducedEqQPFeasible A b C d J z ∧
        P *ᵥ z + q + Aᵀ *ᵥ lam + (activeSubmatrix C J)ᵀ *ᵥ muJ = 0 := by rfl

/-- Combined constraint matrix `[A; C_J]` of the reduced equality QP (`eqn:rQP`). -/
def reducedConstraintMatrix (A : Matrix ιEq ι ℝ) (C : Matrix ιIneq ι ℝ) (J : Finset ιIneq) :
    Matrix (ιEq ⊕ ↥J) ι ℝ :=
  Matrix.of (Sum.elim A (activeSubmatrix C J))

lemma reducedConstraintMatrix_def (A : Matrix ιEq ι ℝ) (C : Matrix ιIneq ι ℝ)
    (J : Finset ιIneq) :
    reducedConstraintMatrix A C J = Matrix.of (Sum.elim A (activeSubmatrix C J)) := by rfl

@[simp, grind =]
lemma reducedConstraintMatrix_inl (A : Matrix ιEq ι ℝ) (C : Matrix ιIneq ι ℝ)
    (J : Finset ιIneq) (i : ιEq) (k : ι) :
    reducedConstraintMatrix A C J (Sum.inl i) k = A i k := by rfl

@[simp, grind =]
lemma reducedConstraintMatrix_inr (A : Matrix ιEq ι ℝ) (C : Matrix ιIneq ι ℝ)
    (J : Finset ιIneq) (j : ↥J) (k : ι) :
    reducedConstraintMatrix A C J (Sum.inr j) k = C j.1 k := by rfl

/-- Combined constraint vector `[b; d_J]` of the reduced equality QP (`eqn:rQP`). -/
def reducedConstraintRhs (b : ιEq → ℝ) (d : ιIneq → ℝ) (J : Finset ιIneq) :
    ιEq ⊕ ↥J → ℝ :=
  Sum.elim b (activeRhs d J)

lemma reducedConstraintRhs_def (b : ιEq → ℝ) (d : ιIneq → ℝ) (J : Finset ιIneq) :
    reducedConstraintRhs b d J = Sum.elim b (activeRhs d J) := by rfl

@[simp, grind =]
lemma reducedConstraintRhs_inl (b : ιEq → ℝ) (d : ιIneq → ℝ) (J : Finset ιIneq) (i : ιEq) :
    reducedConstraintRhs b d J (Sum.inl i) = b i := by rfl

@[simp, grind =]
lemma reducedConstraintRhs_inr (b : ιEq → ℝ) (d : ιIneq → ℝ) (J : Finset ιIneq) (j : ↥J) :
    reducedConstraintRhs b d J (Sum.inr j) = d j.1 := by rfl

/-- Reduced KKT matrix `K_J = [[P, Aᵀ, C_Jᵀ], [A, 0, 0], [C_J, 0, 0]]` (`eqn:explicit_soln`). -/
def reducedKKTMatrix (P : Matrix ι ι ℝ) (A : Matrix ιEq ι ℝ) (C : Matrix ιIneq ι ℝ)
    (J : Finset ιIneq) : Matrix (ι ⊕ (ιEq ⊕ ↥J)) (ι ⊕ (ιEq ⊕ ↥J)) ℝ :=
  Matrix.fromBlocks P (reducedConstraintMatrix A C J)ᵀ (reducedConstraintMatrix A C J) 0

lemma reducedKKTMatrix_def (P : Matrix ι ι ℝ) (A : Matrix ιEq ι ℝ) (C : Matrix ιIneq ι ℝ)
    (J : Finset ιIneq) :
    reducedKKTMatrix P A C J =
      Matrix.fromBlocks P (reducedConstraintMatrix A C J)ᵀ (reducedConstraintMatrix A C J) 0 := by
  rfl

@[simp, grind =]
lemma reducedKKTMatrix_inl_inl (P : Matrix ι ι ℝ) (A : Matrix ιEq ι ℝ) (C : Matrix ιIneq ι ℝ)
    (J : Finset ιIneq) (i k : ι) :
    reducedKKTMatrix P A C J (Sum.inl i) (Sum.inl k) = P i k := by rfl

@[simp, grind =]
lemma reducedKKTMatrix_inl_inr (P : Matrix ι ι ℝ) (A : Matrix ιEq ι ℝ) (C : Matrix ιIneq ι ℝ)
    (J : Finset ιIneq) (i : ι) (s : ιEq ⊕ ↥J) :
    reducedKKTMatrix P A C J (Sum.inl i) (Sum.inr s) =
      reducedConstraintMatrix A C J s i := by rfl

@[simp, grind =]
lemma reducedKKTMatrix_inr_inl (P : Matrix ι ι ℝ) (A : Matrix ιEq ι ℝ) (C : Matrix ιIneq ι ℝ)
    (J : Finset ιIneq) (s : ιEq ⊕ ↥J) (i : ι) :
    reducedKKTMatrix P A C J (Sum.inr s) (Sum.inl i) =
      reducedConstraintMatrix A C J s i := by rfl

@[simp, grind =]
lemma reducedKKTMatrix_inr_inr (P : Matrix ι ι ℝ) (A : Matrix ιEq ι ℝ) (C : Matrix ιIneq ι ℝ)
    (J : Finset ιIneq) (s t : ιEq ⊕ ↥J) :
    reducedKKTMatrix P A C J (Sum.inr s) (Sum.inr t) = 0 := by rfl

/-- Reduced KKT right-hand side vector `v_J = [-q; b; d_J]` (`eqn:explicit_soln`). -/
def reducedKKTRhs (q : ι → ℝ) (b : ιEq → ℝ) (d : ιIneq → ℝ) (J : Finset ιIneq) :
    ι ⊕ (ιEq ⊕ ↥J) → ℝ :=
  Sum.elim (-q) (reducedConstraintRhs b d J)

lemma reducedKKTRhs_def (q : ι → ℝ) (b : ιEq → ℝ) (d : ιIneq → ℝ) (J : Finset ιIneq) :
    reducedKKTRhs q b d J = Sum.elim (-q) (reducedConstraintRhs b d J) := by rfl

@[simp, grind =]
lemma reducedKKTRhs_inl (q : ι → ℝ) (b : ιEq → ℝ) (d : ιIneq → ℝ) (J : Finset ιIneq) (i : ι) :
    reducedKKTRhs q b d J (Sum.inl i) = -q i := by rfl

@[simp, grind =]
lemma reducedKKTRhs_inr_inl (q : ι → ℝ) (b : ιEq → ℝ) (d : ιIneq → ℝ) (J : Finset ιIneq)
    (i : ιEq) : reducedKKTRhs q b d J (Sum.inr (Sum.inl i)) = b i := by rfl

@[simp, grind =]
lemma reducedKKTRhs_inr_inr (q : ι → ℝ) (b : ιEq → ℝ) (d : ιIneq → ℝ) (J : Finset ιIneq)
    (j : ↥J) : reducedKKTRhs q b d J (Sum.inr (Sum.inr j)) = d j.1 := by rfl

/-- Extend an active-set dual vector `muJ : ↥J → ℝ` by zero outside `J` to `ιIneq → ℝ`. -/
noncomputable def extendActiveDual (J : Finset ιIneq) (muJ : ↥J → ℝ) : ιIneq → ℝ :=
  @fun j ↦ @dite _ (j ∈ J) (Classical.propDecidable _) (fun hj ↦ muJ ⟨j, hj⟩) (fun _ ↦ 0)

lemma extendActiveDual_def (J : Finset ιIneq) (muJ : ↥J → ℝ) :
    extendActiveDual J muJ =
      @fun j ↦ @dite _ (j ∈ J) (Classical.propDecidable _) (fun hj ↦ muJ ⟨j, hj⟩) (fun _ ↦ 0) := by
  rfl

@[simp, grind =]
lemma extendActiveDual_of_mem {J : Finset ιIneq} (muJ : ↥J → ℝ) {j : ιIneq} (hj : j ∈ J) :
    extendActiveDual J muJ j = muJ ⟨j, hj⟩ := by
  simp [extendActiveDual_def, hj]

@[simp, grind =]
lemma extendActiveDual_of_notMem {J : Finset ιIneq} (muJ : ↥J → ℝ) {j : ιIneq} (hj : j ∉ J) :
    extendActiveDual J muJ j = 0 := by
  simp [extendActiveDual_def, hj]

/-- Restrict a full dual vector `mu : ιIneq → ℝ` to `↥J`. -/
def restrictActiveDual (J : Finset ιIneq) (mu : ιIneq → ℝ) : ↥J → ℝ :=
  fun j ↦ mu j.1

lemma restrictActiveDual_def (J : Finset ιIneq) (mu : ιIneq → ℝ) :
    restrictActiveDual J mu = fun j ↦ mu j.1 := by rfl

@[simp, grind =]
lemma restrictActiveDual_apply (J : Finset ιIneq) (mu : ιIneq → ℝ) (j : ↥J) :
    restrictActiveDual J mu j = mu j.1 := by rfl

end ReducedEqQPDefs

/-! ### 4. Full Implicit KKT Derivative Matrix and Right-Hand Side -/

section FullKKTSystemDefs

variable {ι ιEq ιIneq : Type*}

/-- Full KKT Jacobian matrix `[[P, Aᵀ, Cᵀ], [A, 0, 0], [D(mu) * C, 0, D(C*z - d)]]` from
`eqn:full_derivative`. -/
def fullKKTMatrix [Fintype ι] [DecidableEq ιIneq] (P : Matrix ι ι ℝ) (A : Matrix ιEq ι ℝ)
    (C : Matrix ιIneq ι ℝ) (d : ιIneq → ℝ) (z : ι → ℝ) (mu : ιIneq → ℝ) :
    Matrix (ι ⊕ (ιEq ⊕ ιIneq)) (ι ⊕ (ιEq ⊕ ιIneq)) ℝ :=
  Matrix.fromBlocks P (Matrix.of (Sum.elim A C))ᵀ
    (Matrix.of (Sum.elim A fun j i ↦ mu j * C j i))
    (Matrix.fromBlocks 0 0 0 (Matrix.diagonal (C *ᵥ z - d)))

lemma fullKKTMatrix_def [Fintype ι] [DecidableEq ιIneq] (P : Matrix ι ι ℝ)
    (A : Matrix ιEq ι ℝ) (C : Matrix ιIneq ι ℝ) (d : ιIneq → ℝ) (z : ι → ℝ)
    (mu : ιIneq → ℝ) :
    fullKKTMatrix P A C d z mu =
      Matrix.fromBlocks P (Matrix.of (Sum.elim A C))ᵀ
        (Matrix.of (Sum.elim A fun j i ↦ mu j * C j i))
        (Matrix.fromBlocks 0 0 0 (Matrix.diagonal (C *ᵥ z - d))) := by rfl

/-- Full KKT differentiation right-hand side vector from `eqn:full_derivative`. -/
def fullKKTRhs [Fintype ι] [Fintype ιEq] [Fintype ιIneq] (z : ι → ℝ) (lam : ιEq → ℝ)
    (mu : ιIneq → ℝ) (dP : Matrix ι ι ℝ) (dq : ι → ℝ) (dA : Matrix ιEq ι ℝ) (db : ιEq → ℝ)
    (dC : Matrix ιIneq ι ℝ) (dd : ιIneq → ℝ) : ι ⊕ (ιEq ⊕ ιIneq) → ℝ :=
  Sum.elim (-(dP *ᵥ z + dq + dAᵀ *ᵥ lam + dCᵀ *ᵥ mu))
    (Sum.elim (-(dA *ᵥ z - db)) (-(mu * (dC *ᵥ z - dd))))

lemma fullKKTRhs_def [Fintype ι] [Fintype ιEq] [Fintype ιIneq] (z : ι → ℝ) (lam : ιEq → ℝ)
    (mu : ιIneq → ℝ) (dP : Matrix ι ι ℝ) (dq : ι → ℝ) (dA : Matrix ιEq ι ℝ) (db : ιEq → ℝ)
    (dC : Matrix ιIneq ι ℝ) (dd : ιIneq → ℝ) :
    fullKKTRhs z lam mu dP dq dA db dC dd =
      Sum.elim (-(dP *ᵥ z + dq + dAᵀ *ᵥ lam + dCᵀ *ᵥ mu))
        (Sum.elim (-(dA *ᵥ z - db)) (-(mu * (dC *ᵥ z - dd)))) := by rfl

@[simp, grind =]
lemma fullKKTRhs_inl [Fintype ι] [Fintype ιEq] [Fintype ιIneq] (z : ι → ℝ) (lam : ιEq → ℝ)
    (mu : ιIneq → ℝ) (dP : Matrix ι ι ℝ) (dq : ι → ℝ) (dA : Matrix ιEq ι ℝ) (db : ιEq → ℝ)
    (dC : Matrix ιIneq ι ℝ) (dd : ιIneq → ℝ) (i : ι) :
    fullKKTRhs z lam mu dP dq dA db dC dd (Sum.inl i) =
      -((dP *ᵥ z) i + dq i + (dAᵀ *ᵥ lam) i + (dCᵀ *ᵥ mu) i) := by rfl

@[simp, grind =]
lemma fullKKTRhs_inr_inl [Fintype ι] [Fintype ιEq] [Fintype ιIneq] (z : ι → ℝ) (lam : ιEq → ℝ)
    (mu : ιIneq → ℝ) (dP : Matrix ι ι ℝ) (dq : ι → ℝ) (dA : Matrix ιEq ι ℝ) (db : ιEq → ℝ)
    (dC : Matrix ιIneq ι ℝ) (dd : ιIneq → ℝ) (i : ιEq) :
    fullKKTRhs z lam mu dP dq dA db dC dd (Sum.inr (Sum.inl i)) =
      -((dA *ᵥ z) i - db i) := by rfl

@[simp, grind =]
lemma fullKKTRhs_inr_inr [Fintype ι] [Fintype ιEq] [Fintype ιIneq] (z : ι → ℝ) (lam : ιEq → ℝ)
    (mu : ιIneq → ℝ) (dP : Matrix ι ι ℝ) (dq : ι → ℝ) (dA : Matrix ιEq ι ℝ) (db : ιEq → ℝ)
    (dC : Matrix ιIneq ι ℝ) (dd : ιIneq → ℝ) (j : ιIneq) :
    fullKKTRhs z lam mu dP dq dA db dC dd (Sum.inr (Sum.inr j)) =
      -(mu j * ((dC *ᵥ z) j - dd j)) := by rfl

end FullKKTSystemDefs

/-! ### 5. Bridges to Canonical `Optimization` Carriers -/

section CanonicalBridges

variable {ι ιEq ιIneq : Type*}

/-- Stacked inequality matrix `[A; -A; C]` representing `A*z = b, C*z ≤ d` in pure
inequality form for `Optimization.IsQPFeasible` and `Optimization.IsQPPrimalOpt`. -/
def stackedMatrix (A : Matrix ιEq ι ℝ) (C : Matrix ιIneq ι ℝ) :
    Matrix ((ιEq ⊕ ιEq) ⊕ ιIneq) ι ℝ :=
  Matrix.of (Sum.elim (Sum.elim A (-A)) C)

lemma stackedMatrix_def (A : Matrix ιEq ι ℝ) (C : Matrix ιIneq ι ℝ) :
    stackedMatrix A C = Matrix.of (Sum.elim (Sum.elim A (-A)) C) := by rfl

@[simp, grind =]
lemma stackedMatrix_inl_inl (A : Matrix ιEq ι ℝ) (C : Matrix ιIneq ι ℝ) (i : ιEq) (k : ι) :
    stackedMatrix A C (Sum.inl (Sum.inl i)) k = A i k := by rfl

@[simp, grind =]
lemma stackedMatrix_inl_inr (A : Matrix ιEq ι ℝ) (C : Matrix ιIneq ι ℝ) (i : ιEq) (k : ι) :
    stackedMatrix A C (Sum.inl (Sum.inr i)) k = -A i k := by rfl

@[simp, grind =]
lemma stackedMatrix_inr (A : Matrix ιEq ι ℝ) (C : Matrix ιIneq ι ℝ) (j : ιIneq) (k : ι) :
    stackedMatrix A C (Sum.inr j) k = C j k := by rfl

/-- Stacked right-hand side vector `[b; -b; d]` matching `stackedMatrix A C`. -/
def stackedRhs (b : ιEq → ℝ) (d : ιIneq → ℝ) : (ιEq ⊕ ιEq) ⊕ ιIneq → ℝ :=
  Sum.elim (Sum.elim b (-b)) d

lemma stackedRhs_def (b : ιEq → ℝ) (d : ιIneq → ℝ) :
    stackedRhs b d = Sum.elim (Sum.elim b (-b)) d := by rfl

@[simp, grind =]
lemma stackedRhs_inl_inl (b : ιEq → ℝ) (d : ιIneq → ℝ) (i : ιEq) :
    stackedRhs b d (Sum.inl (Sum.inl i)) = b i := by rfl

@[simp, grind =]
lemma stackedRhs_inl_inr (b : ιEq → ℝ) (d : ιIneq → ℝ) (i : ιEq) :
    stackedRhs b d (Sum.inl (Sum.inr i)) = -b i := by rfl

@[simp, grind =]
lemma stackedRhs_inr (b : ιEq → ℝ) (d : ιIneq → ℝ) (j : ιIneq) :
    stackedRhs b d (Sum.inr j) = d j := by rfl

/-- Equivalence between mixed QP feasibility and `Optimization.IsQPFeasible` of the stacked
inequality system `[A; -A; C] z ≤ [b; -b; d]`. -/
theorem isMixedQPFeasible_iff_stacked [Fintype ι] (A : Matrix ιEq ι ℝ) (b : ιEq → ℝ)
    (C : Matrix ιIneq ι ℝ) (d : ιIneq → ℝ) (z : ι → ℝ) :
    IsMixedQPFeasible A b C d z ↔
      Optimization.IsQPFeasible (stackedMatrix A C) (stackedRhs b d) z := by
  rw [isMixedQPFeasible_iff, Optimization.isQPFeasible_iff, Optimization.isQPFeasible_iff]
  constructor
  · rintro ⟨hEq, hIneq⟩ ((i | i) | j)
    · exact le_of_eq (by simpa [mulVec, dotProduct] using congr_fun hEq i)
    · have hi := congr_fun hEq i
      simp only [mulVec, dotProduct, stackedMatrix_inl_inr, stackedRhs_inl_inr,
        neg_mul, Finset.sum_neg_distrib] at hi ⊢
      linarith
    · exact hIneq j
  · intro h
    refine ⟨funext fun i ↦ le_antisymm ?_ ?_, fun j ↦ ?_⟩
    · simpa [mulVec, dotProduct] using h (Sum.inl (Sum.inl i))
    · have hneg := h (Sum.inl (Sum.inr i))
      simp only [mulVec, dotProduct, stackedMatrix_inl_inr, stackedRhs_inl_inr,
        neg_mul, Finset.sum_neg_distrib, neg_le_neg_iff] at hneg
      exact hneg
    · simpa [mulVec, dotProduct] using h (Sum.inr j)

/-- Equivalence between `IsMixedQPPrimalOpt` and `Optimization.IsQPPrimalOpt` on the stacked
inequality system. -/
theorem isMixedQPPrimalOpt_iff_stacked [Fintype ι] (P : Matrix ι ι ℝ) (q : ι → ℝ)
    (A : Matrix ιEq ι ℝ) (b : ιEq → ℝ) (C : Matrix ιIneq ι ℝ) (d : ιIneq → ℝ) (z : ι → ℝ) :
    IsMixedQPPrimalOpt P q A b C d z ↔
      Optimization.IsQPPrimalOpt P q (stackedMatrix A C) (stackedRhs b d) z := by
  simp only [isMixedQPPrimalOpt_iff, Optimization.isQPPrimalOpt_iff,
    isMixedQPFeasible_iff_stacked]

/-- Canonical presentation of the mixed QP as an `Optimization.NonlinearProgram` on
`EuclideanSpace ℝ ι` with `eqCon i x = b i - (A *ᵥ x.ofLp) i` and
`ineqCon j x = d j - (C *ᵥ x.ofLp) j`. -/
noncomputable def toMixedNonlinearProgram [Fintype ι] (P : Matrix ι ι ℝ) (q : ι → ℝ)
    (A : Matrix ιEq ι ℝ) (b : ιEq → ℝ) (C : Matrix ιIneq ι ℝ) (d : ιIneq → ℝ) :
    Optimization.NonlinearProgram (EuclideanSpace ℝ ι) ιEq ιIneq where
  obj x := Optimization.qpObj P q x.ofLp
  eqCon i x := b i - (A *ᵥ x.ofLp) i
  ineqCon j x := d j - (C *ᵥ x.ofLp) j

lemma toMixedNonlinearProgram_def [Fintype ι] (P : Matrix ι ι ℝ) (q : ι → ℝ)
    (A : Matrix ιEq ι ℝ) (b : ιEq → ℝ) (C : Matrix ιIneq ι ℝ) (d : ιIneq → ℝ) :
    toMixedNonlinearProgram P q A b C d =
      ⟨fun x ↦ Optimization.qpObj P q x.ofLp,
       fun i x ↦ b i - (A *ᵥ x.ofLp) i,
       fun j x ↦ d j - (C *ᵥ x.ofLp) j⟩ := by rfl

/-- Feasibility of `toMixedNonlinearProgram` coincides with `IsMixedQPFeasible`. -/
theorem toMixedNonlinearProgram_isFeasible_iff [Fintype ι] (P : Matrix ι ι ℝ) (q : ι → ℝ)
    (A : Matrix ιEq ι ℝ) (b : ιEq → ℝ) (C : Matrix ιIneq ι ℝ) (d : ιIneq → ℝ)
    (x : EuclideanSpace ℝ ι) :
    (toMixedNonlinearProgram P q A b C d).IsFeasible x ↔
      IsMixedQPFeasible A b C d x.ofLp := by
  rw [Optimization.NonlinearProgram.isFeasible_iff, isMixedQPFeasible_iff,
    Optimization.isQPFeasible_iff]
  simp only [toMixedNonlinearProgram_def, sub_eq_zero, sub_nonneg, funext_iff, eq_comm]

/-- Active set of `toMixedNonlinearProgram` coincides with `mixedQPActiveSet`. -/
theorem toMixedNonlinearProgram_activeSet [Fintype ι] (P : Matrix ι ι ℝ) (q : ι → ℝ)
    (A : Matrix ιEq ι ℝ) (b : ιEq → ℝ) (C : Matrix ιIneq ι ℝ) (d : ιIneq → ℝ)
    (x : EuclideanSpace ℝ ι) :
    (toMixedNonlinearProgram P q A b C d).activeSet x = mixedQPActiveSet C d x.ofLp := by
  ext j
  simp [Optimization.NonlinearProgram.activeSet_def, toMixedNonlinearProgram_def,
    mixedQPActiveSet_def, sub_eq_zero, eq_comm]

end CanonicalBridges

end Papers.arxiv_2410_06324
