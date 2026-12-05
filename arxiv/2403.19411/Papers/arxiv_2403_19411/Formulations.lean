module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katrin Halbig, Alexander Hoen, Ambros
   Gleixner, Jakob Witzig, Dieter Weninger, "A diving heuristic for mixed-integer problems with
   unbounded semi-continuous variables", arXiv:2403.19411 (2024),
   https://arxiv.org/abs/2403.19411. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.SemiContinuous.Formulations

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Semi-Continuous Mixed-Integer Linear Programs, Reformulations, and LP Relaxations

Formalizes Sections 1 and 2 of Halbig, Hoen, Gleixner, Witzig, and Weninger (`arXiv:2403.19411`):
semi-continuous mixed-integer linear programs (`SemiContMIP`), exact equivalence with the indicator
reformulation across bounded and unbounded semi-continuous variables, continuous indicator and
Big-$M$ LP relaxations (with strict gap witness `gapBenchmarkMIP`), and algebraic reduction from
0-1 integer programming (`ZeroOneIP`).

## Main declarations

- **Original problem**: `Papers.arxiv_2403_19411.SemiContMIP`,
  `Papers.arxiv_2403_19411.SemiContMIP.consMat`,
  `Papers.arxiv_2403_19411.SemiContMIP.consMat_mulVec_addCases`,
  `Papers.arxiv_2403_19411.SemiContMIP.WellFormedBounds`,
  `Papers.arxiv_2403_19411.SemiContMIP.origObj`,
  `Papers.arxiv_2403_19411.SemiContMIP.IsOrigFeasible`,
  `Papers.arxiv_2403_19411.SemiContMIP.HasFeasibleWithValueLe`,
  `Papers.arxiv_2403_19411.SemiContMIP.hasFeasibleWithValueLe_iff_of_isMinOn`.
- **Reformulations & LP relaxations**: `Papers.arxiv_2403_19411.canonicalIndVec`,
  `Papers.arxiv_2403_19411.SemiContMIP.indObj`,
  `Papers.arxiv_2403_19411.SemiContMIP.IsIndFeasible`,
  `Papers.arxiv_2403_19411.SemiContMIP.IsIndFeasible.isOrigFeasible`,
  `Papers.arxiv_2403_19411.SemiContMIP.IsIndFeasible.indObj_eq_origObj`,
  `Papers.arxiv_2403_19411.SemiContMIP.IsOrigFeasible.isIndFeasible_canonical`,
  `Papers.arxiv_2403_19411.SemiContMIP.exists_isIndFeasible_iff`,
  `Papers.arxiv_2403_19411.SemiContMIP.hasFeasibleWithValueLe_iff_ind`,
  `Papers.arxiv_2403_19411.SemiContMIP.isIndFeasible_and_isMinOn_iff`,
  `Papers.arxiv_2403_19411.SemiContMIP.IsIndLPRelaxFeasible`,
  `Papers.arxiv_2403_19411.SemiContMIP.IsIndFeasible.isIndLPRelaxFeasible`,
  `Papers.arxiv_2403_19411.SemiContMIP.indLPRelax_lower_bound`,
  `Papers.arxiv_2403_19411.SemiContMIP.isIndLPRelaxFeasible_zero_z`,
  `Papers.arxiv_2403_19411.SemiContMIP.IsBigMFeasible`,
  `Papers.arxiv_2403_19411.SemiContMIP.IsBigMLPRelaxFeasible`,
  `Papers.arxiv_2403_19411.SemiContMIP.IsBigMLPRelaxFeasible.isIndLPRelaxFeasible`,
  `Papers.arxiv_2403_19411.gapBenchmarkMIP`,
  `Papers.arxiv_2403_19411.gapBenchmarkMIP_strict_three_way_gap`.
- **0-1 IP algebraic reduction**: `Papers.arxiv_2403_19411.ZeroOneIP`,
  `Papers.arxiv_2403_19411.ZeroOneIP.toSemiContMIPWithIntY`,
  `Papers.arxiv_2403_19411.ZeroOneIP.toSemiContMIP`,
  `Papers.arxiv_2403_19411.ZeroOneIP.toSemiContMIP_hasFeasibleWithValueLe_iff`.

## Source correspondence

- `section_introduction.tex`: `\label{sect:introduction}`, `\eqref{eq:semicontMIP}`,
  `\eqref{eq:semicontMIP:obj}`--`\eqref{eq:semicontMIP:integer_y}`,
  `\eqref{eq:semicontMIP:decisionproblem}`, and the 0-1 IP reduction (lines 60--74).
- `section_lprelax.tex`: `\label{sect:lprelax}`, `\eqref{eq:bigM}`, `\eqref{eq:indicator}`,
  `\eqref{eq:semicontMIP:ind}`, and the LP relaxation analysis (lines 111--122).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix
open Optimization PaperLib.Optimization

namespace Papers.arxiv_2403_19411
/-! ### 1. Semi-Continuous Mixed-Integer Linear Program -/

section SemiContMIP

/-- Mixed-integer linear optimization problem with `m` linear inequality constraints, `η` general
variables `x : Fin η → ℝ`, and `ν` semi-continuous variables `y : Fin ν → ℝ` with minimal lot sizes
`s : Fin ν → ℝ`, extended upper bounds `u : Fin ν → WithTop ℝ`, unit costs `d`, and setup costs
`e`. -/
@[ext] structure SemiContMIP (m η ν : ℕ) where
  /-- Linear objective vector for the general variables `x`. -/
  c : Fin η → ℝ
  /-- Unit cost vector for the semi-continuous variables `y`. -/
  d : Fin ν → ℝ
  /-- Fixed setup cost vector for the semi-continuous variables `y`. -/
  e : Fin ν → ℝ
  /-- Constraint submatrix multiplying the general variables `x`. -/
  Ax : Matrix (Fin m) (Fin η) ℝ
  /-- Constraint submatrix multiplying the semi-continuous variables `y`. -/
  Ay : Matrix (Fin m) (Fin ν) ℝ
  /-- Right-hand side lower-bound vector for the linear constraints `Ax *ᵥ x + Ay *ᵥ y ≥ b`. -/
  b : Fin m → ℝ
  /-- Lower semi-continuous bounds (minimal lot sizes) for `y`. -/
  s : Fin ν → ℝ
  /-- Extended upper semi-continuous bounds in `ℝ ∪ {∞}` (`WithTop ℝ`) for `y`. -/
  u : Fin ν → WithTop ℝ
  /-- Subset of indices of `x` constrained to take integer values. -/
  intX : Set (Fin η)
  /-- Subset of indices of `y` constrained to take integer (semi-integer) values. -/
  intY : Set (Fin ν)

variable {m η ν : ℕ}

/-- Combined `m × (η + ν)` constraint matrix `[Ax | Ay]` acting on `Fin.addCases x y`. -/
def SemiContMIP.consMat (P : SemiContMIP m η ν) : Matrix (Fin m) (Fin (η + ν)) ℝ :=
  Matrix.of fun r k ↦ Fin.addCases (P.Ax r) (P.Ay r) k
lemma SemiContMIP.consMat_def (P : SemiContMIP m η ν) :
    P.consMat = Matrix.of fun r k ↦ Fin.addCases (P.Ax r) (P.Ay r) k := rfl
@[simp, grind =] lemma SemiContMIP.consMat_castAdd (P : SemiContMIP m η ν) (r : Fin m) (i : Fin η) :
    P.consMat r (Fin.castAdd ν i) = P.Ax r i := by simp [consMat_def]
@[simp, grind =] lemma SemiContMIP.consMat_natAdd (P : SemiContMIP m η ν) (r : Fin m) (j : Fin ν) :
    P.consMat r (Fin.natAdd η j) = P.Ay r j := by simp [consMat_def]

/-- Multiplying `P.consMat` by `Fin.addCases x y` yields `P.Ax *ᵥ x + P.Ay *ᵥ y`. -/
@[simp, grind =] theorem SemiContMIP.consMat_mulVec_addCases (P : SemiContMIP m η ν)
    (x : Fin η → ℝ) (y : Fin ν → ℝ) : P.consMat *ᵥ Fin.addCases x y = P.Ax *ᵥ x + P.Ay *ᵥ y := by
  ext r; simp [consMat_def, Matrix.mulVec, dotProduct, Fin.sum_univ_add]
/-- Equivalence between `P.b ≤ P.consMat *ᵥ Fin.addCases x y` and `P.b ≤ P.Ax *ᵥ x + P.Ay *ᵥ y`. -/
theorem SemiContMIP.le_consMat_mulVec_addCases_iff (P : SemiContMIP m η ν)
    (x : Fin η → ℝ) (y : Fin ν → ℝ) :
    P.b ≤ P.consMat *ᵥ Fin.addCases x y ↔ P.b ≤ P.Ax *ᵥ x + P.Ay *ᵥ y := by
  rw [consMat_mulVec_addCases]
/-- Well-formedness of semi-continuous bounds: `0 < s j` and `(s j : WithTop ℝ) ≤ u j`. -/
def SemiContMIP.WellFormedBounds (P : SemiContMIP m η ν) : Prop :=
  (∀ j, 0 < P.s j) ∧ (∀ j, (P.s j : WithTop ℝ) ≤ P.u j)
lemma SemiContMIP.wellFormedBounds_def (P : SemiContMIP m η ν) :
    P.WellFormedBounds = ((∀ j, 0 < P.s j) ∧ (∀ j, (P.s j : WithTop ℝ) ≤ P.u j)) := rfl
@[simp, grind =] lemma SemiContMIP.wellFormedBounds_iff {P : SemiContMIP m η ν} :
    P.WellFormedBounds ↔ (∀ j, 0 < P.s j) ∧ (∀ j, (P.s j : WithTop ℝ) ≤ P.u j) := Iff.rfl
/-- Discontinuous setup-cost objective `c ⬝ᵥ x + ∑ j, semiContCost (d j) (e j) (y j)`. -/
noncomputable def SemiContMIP.origObj (P : SemiContMIP m η ν)
    (x : Fin η → ℝ) (y : Fin ν → ℝ) : ℝ :=
  P.c ⬝ᵥ x + ∑ j : Fin ν, semiContCost (P.d j) (P.e j) (y j)
lemma SemiContMIP.origObj_def (P : SemiContMIP m η ν) (x : Fin η → ℝ) (y : Fin ν → ℝ) :
    P.origObj x y = P.c ⬝ᵥ x + ∑ j : Fin ν, semiContCost (P.d j) (P.e j) (y j) := rfl
@[simp, grind =] lemma SemiContMIP.origObj_zero_y (P : SemiContMIP m η ν) (x : Fin η → ℝ) :
    P.origObj x 0 = P.c ⬝ᵥ x := by simp [origObj_def]
/-- Feasibility predicate for the original semi-continuous MIP. -/
def SemiContMIP.IsOrigFeasible (P : SemiContMIP m η ν) (x : Fin η → ℝ) (y : Fin ν → ℝ) : Prop :=
  (P.b ≤ P.Ax *ᵥ x + P.Ay *ᵥ y) ∧ (∀ j, y j ∈ semiContDomain (P.s j) (P.u j)) ∧
    (∀ i ∈ P.intX, ∃ n : ℤ, (n : ℝ) = x i) ∧ (∀ j ∈ P.intY, ∃ n : ℤ, (n : ℝ) = y j)
lemma SemiContMIP.isOrigFeasible_def (P : SemiContMIP m η ν) (x : Fin η → ℝ) (y : Fin ν → ℝ) :
    P.IsOrigFeasible x y = ((P.b ≤ P.Ax *ᵥ x + P.Ay *ᵥ y) ∧
      (∀ j, y j ∈ semiContDomain (P.s j) (P.u j)) ∧
      (∀ i ∈ P.intX, ∃ n : ℤ, (n : ℝ) = x i) ∧ (∀ j ∈ P.intY, ∃ n : ℤ, (n : ℝ) = y j)) := rfl
@[simp, grind =]
lemma SemiContMIP.isOrigFeasible_iff {P : SemiContMIP m η ν} {x : Fin η → ℝ} {y : Fin ν → ℝ} :
    P.IsOrigFeasible x y ↔ (P.b ≤ P.Ax *ᵥ x + P.Ay *ᵥ y) ∧
      (∀ j, y j ∈ semiContDomain (P.s j) (P.u j)) ∧
      (∀ i ∈ P.intX, ∃ n : ℤ, (n : ℝ) = x i) ∧ (∀ j ∈ P.intY, ∃ n : ℤ, (n : ℝ) = y j) := Iff.rfl
/-- Feasible set `{(x, y) | P.IsOrigFeasible x y}` of the original semi-continuous MIP. -/
def SemiContMIP.origFeasibleSet (P : SemiContMIP m η ν) : Set ((Fin η → ℝ) × (Fin ν → ℝ)) :=
  {p | P.IsOrigFeasible p.1 p.2}
lemma SemiContMIP.origFeasibleSet_def (P : SemiContMIP m η ν) :
    P.origFeasibleSet = {p | P.IsOrigFeasible p.1 p.2} := rfl
@[simp, grind =] lemma SemiContMIP.mem_origFeasibleSet_iff {P : SemiContMIP m η ν}
    {p : (Fin η → ℝ) × (Fin ν → ℝ)} : p ∈ P.origFeasibleSet ↔ P.IsOrigFeasible p.1 p.2 := Iff.rfl
/-- Threshold decision predicate: existence of an original-feasible `(x, y)` with value `≤ k`. -/
def SemiContMIP.HasFeasibleWithValueLe (P : SemiContMIP m η ν) (k : ℤ) : Prop :=
  ∃ x y, P.IsOrigFeasible x y ∧ P.origObj x y ≤ (k : ℝ)
lemma SemiContMIP.hasFeasibleWithValueLe_def (P : SemiContMIP m η ν) (k : ℤ) :
    P.HasFeasibleWithValueLe k = (∃ x y, P.IsOrigFeasible x y ∧ P.origObj x y ≤ (k : ℝ)) := rfl
@[simp, grind =] lemma SemiContMIP.hasFeasibleWithValueLe_iff {P : SemiContMIP m η ν} {k : ℤ} :
    P.HasFeasibleWithValueLe k ↔ ∃ x y, P.IsOrigFeasible x y ∧ P.origObj x y ≤ (k : ℝ) := Iff.rfl
/-- Given a global minimizer `(xStar, yStar)` of `origObj` on `P.origFeasibleSet`, the threshold
decision problem at `k : ℤ` reduces to `P.origObj xStar yStar ≤ (k : ℝ)`. -/
theorem SemiContMIP.hasFeasibleWithValueLe_iff_of_isMinOn {P : SemiContMIP m η ν}
    {xStar : Fin η → ℝ} {yStar : Fin ν → ℝ} (hfeas : P.IsOrigFeasible xStar yStar)
    (hmin : IsMinOn (fun p ↦ P.origObj p.1 p.2) P.origFeasibleSet (xStar, yStar)) (k : ℤ) :
    P.HasFeasibleWithValueLe k ↔ P.origObj xStar yStar ≤ (k : ℝ) :=
  ⟨fun ⟨x, y, hxy, hval⟩ ↦ (isMinOn_iff.mp hmin (x, y) hxy).trans hval,
    fun hk ↦ ⟨xStar, yStar, hfeas, hk⟩⟩
end SemiContMIP

/-! ### 2. Indicator Reformulation, Big-$M$ Formulation, and LP Relaxations -/
section ReformulationsAndRelaxations
variable {m η ν : ℕ}
/-- Canonical binary activation vector taking `0` where `y j = 0` and `1` where `y j ≠ 0`. -/
noncomputable def canonicalIndVec (y : Fin ν → ℝ) : Fin ν → ℝ := fun j ↦ if y j = 0 then 0 else 1
lemma canonicalIndVec_def (y : Fin ν → ℝ) :
    canonicalIndVec y = fun j ↦ if y j = 0 then 0 else 1 := rfl
@[simp, grind =] lemma canonicalIndVec_apply (y : Fin ν → ℝ) (j : Fin ν) :
    canonicalIndVec y j = if y j = 0 then 0 else 1 := rfl
@[simp, grind =] lemma canonicalIndVec_zero : canonicalIndVec (0 : Fin ν → ℝ) = 0 := by ext j; simp
/-- Every canonical indicator vector `canonicalIndVec y` is binary. -/
theorem isBinaryVec_canonicalIndVec (y : Fin ν → ℝ) : IsBinaryVec (canonicalIndVec y) := fun j ↦ by
  rw [canonicalIndVec_apply]; split_ifs <;> [exact isBinary_zero; exact isBinary_one]
/-- Linearized objective `c ⬝ᵥ x + d ⬝ᵥ y + e ⬝ᵥ z` of the indicator and Big-$M$ reformulations. -/
def SemiContMIP.indObj (P : SemiContMIP m η ν) (x : Fin η → ℝ) (y z : Fin ν → ℝ) : ℝ :=
  P.c ⬝ᵥ x + P.d ⬝ᵥ y + P.e ⬝ᵥ z
lemma SemiContMIP.indObj_def (P : SemiContMIP m η ν) (x : Fin η → ℝ) (y z : Fin ν → ℝ) :
    P.indObj x y z = P.c ⬝ᵥ x + P.d ⬝ᵥ y + P.e ⬝ᵥ z := rfl
@[simp, grind =] lemma SemiContMIP.indObj_zero_z (P : SemiContMIP m η ν)
    (x : Fin η → ℝ) (y : Fin ν → ℝ) : P.indObj x y 0 = P.c ⬝ᵥ x + P.d ⬝ᵥ y := by simp [indObj_def]
/-- Evaluating `indObj` at `z = canonicalIndVec y` recovers `origObj x y` unconditionally. -/
@[simp] theorem SemiContMIP.indObj_canonicalIndVec (P : SemiContMIP m η ν)
    (x : Fin η → ℝ) (y : Fin ν → ℝ) : P.indObj x y (canonicalIndVec y) = P.origObj x y := by
  rw [indObj_def, origObj_def, add_assoc]; congr 1
  simp only [dotProduct, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [canonicalIndVec_apply]; by_cases hy : y j = 0 <;> simp [hy, semiContCost_of_ne_zero]
/-- Feasibility predicate for the indicator-constrained MIP reformulation. -/
def SemiContMIP.IsIndFeasible (P : SemiContMIP m η ν) (x : Fin η → ℝ) (y z : Fin ν → ℝ) : Prop :=
  (P.b ≤ P.Ax *ᵥ x + P.Ay *ᵥ y) ∧ (∀ j, SatisfiesSemiContInd (P.s j) (P.u j) (y j) (z j)) ∧
    (∀ i ∈ P.intX, ∃ n : ℤ, (n : ℝ) = x i) ∧ (∀ j ∈ P.intY, ∃ n : ℤ, (n : ℝ) = y j)
lemma SemiContMIP.isIndFeasible_def (P : SemiContMIP m η ν) (x : Fin η → ℝ) (y z : Fin ν → ℝ) :
    P.IsIndFeasible x y z = ((P.b ≤ P.Ax *ᵥ x + P.Ay *ᵥ y) ∧
      (∀ j, SatisfiesSemiContInd (P.s j) (P.u j) (y j) (z j)) ∧
      (∀ i ∈ P.intX, ∃ n : ℤ, (n : ℝ) = x i) ∧ (∀ j ∈ P.intY, ∃ n : ℤ, (n : ℝ) = y j)) := rfl
@[simp, grind =] lemma SemiContMIP.isIndFeasible_iff {P : SemiContMIP m η ν}
    {x : Fin η → ℝ} {y z : Fin ν → ℝ} :
    P.IsIndFeasible x y z ↔ (P.b ≤ P.Ax *ᵥ x + P.Ay *ᵥ y) ∧
      (∀ j, SatisfiesSemiContInd (P.s j) (P.u j) (y j) (z j)) ∧
      (∀ i ∈ P.intX, ∃ n : ℤ, (n : ℝ) = x i) ∧ (∀ j ∈ P.intY, ∃ n : ℤ, (n : ℝ) = y j) := Iff.rfl
/-- Feasible set `{(x, y, z) | P.IsIndFeasible x y z}` of the indicator MIP reformulation. -/
def SemiContMIP.indFeasibleSet (P : SemiContMIP m η ν) :
    Set ((Fin η → ℝ) × (Fin ν → ℝ) × (Fin ν → ℝ)) := {q | P.IsIndFeasible q.1 q.2.1 q.2.2}
lemma SemiContMIP.indFeasibleSet_def (P : SemiContMIP m η ν) :
    P.indFeasibleSet = {q | P.IsIndFeasible q.1 q.2.1 q.2.2} := rfl
@[simp, grind =] lemma SemiContMIP.mem_indFeasibleSet_iff {P : SemiContMIP m η ν}
    {q : (Fin η → ℝ) × (Fin ν → ℝ) × (Fin ν → ℝ)} :
    q ∈ P.indFeasibleSet ↔ P.IsIndFeasible q.1 q.2.1 q.2.2 := Iff.rfl
/-- Positive minimal lot sizes force `z = canonicalIndVec y` on any indicator-feasible triple. -/
theorem SemiContMIP.IsIndFeasible.eq_canonicalIndVec {P : SemiContMIP m η ν}
    {x : Fin η → ℝ} {y z : Fin ν → ℝ} (hs : ∀ j, 0 < P.s j) (h : P.IsIndFeasible x y z) :
    z = canonicalIndVec y := by
  ext j; rw [canonicalIndVec_apply]; exact (h.2.1 j).eq_indicator (hs j)
/-- Under `P.WellFormedBounds`, any indicator-feasible `(x, y, z)` projects to an original-feasible
`(x, y)` uniformly across finite and `⊤` upper bounds. -/
theorem SemiContMIP.IsIndFeasible.isOrigFeasible {P : SemiContMIP m η ν}
    {x : Fin η → ℝ} {y z : Fin ν → ℝ} (hP : P.WellFormedBounds) (h : P.IsIndFeasible x y z) :
    P.IsOrigFeasible x y :=
  ⟨h.1, fun j ↦ (exists_satisfiesSemiContInd_iff (hP.1 j) (hP.2 j)).mp ⟨z j, h.2.1 j⟩,
    h.2.2.1, h.2.2.2⟩
/-- Under `P.WellFormedBounds`, any indicator-feasible `(x, y, z)` satisfies `P.IsOrigFeasible x y`,
`z = canonicalIndVec y`, and `P.indObj x y z = P.origObj x y`. -/
theorem SemiContMIP.IsIndFeasible.indObj_eq_origObj {P : SemiContMIP m η ν}
    {x : Fin η → ℝ} {y z : Fin ν → ℝ} (hP : P.WellFormedBounds) (h : P.IsIndFeasible x y z) :
    P.IsOrigFeasible x y ∧ z = canonicalIndVec y ∧ P.indObj x y z = P.origObj x y := by
  have hz := h.eq_canonicalIndVec hP.1
  exact ⟨h.isOrigFeasible hP, hz, by rw [hz, P.indObj_canonicalIndVec]⟩
/-- Under `P.WellFormedBounds`, every original-feasible `(x, y)` lifts via `canonicalIndVec y` to
an indicator-feasible triple with identical objective value. -/
theorem SemiContMIP.IsOrigFeasible.isIndFeasible_canonical {P : SemiContMIP m η ν}
    {x : Fin η → ℝ} {y : Fin ν → ℝ} (hP : P.WellFormedBounds) (h : P.IsOrigFeasible x y) :
    P.IsIndFeasible x y (canonicalIndVec y) ∧
      P.indObj x y (canonicalIndVec y) = P.origObj x y := by
  refine ⟨⟨h.1, fun j ↦ ?_, h.2.2.1, h.2.2.2⟩, P.indObj_canonicalIndVec x y⟩
  obtain ⟨zj, hzj⟩ := (exists_satisfiesSemiContInd_iff (hP.1 j) (hP.2 j)).mpr (h.2.1 j)
  rwa [hzj.eq_indicator (hP.1 j), ← canonicalIndVec_apply] at hzj
/-- Exact characterization of `P.IsIndFeasible x y z` under `P.WellFormedBounds`. -/
theorem SemiContMIP.isIndFeasible_iff_isOrigFeasible_and_eq {P : SemiContMIP m η ν}
    {x : Fin η → ℝ} {y z : Fin ν → ℝ} (hP : P.WellFormedBounds) :
    P.IsIndFeasible x y z ↔ P.IsOrigFeasible x y ∧ z = canonicalIndVec y :=
  ⟨fun h ↦ ⟨h.isOrigFeasible hP, h.eq_canonicalIndVec hP.1⟩,
    fun ⟨horig, hz⟩ ↦ hz ▸ (horig.isIndFeasible_canonical hP).1⟩
/-- Projection equivalence: `(∃ z, P.IsIndFeasible x y z) ↔ P.IsOrigFeasible x y` under
`P.WellFormedBounds`. -/
theorem SemiContMIP.exists_isIndFeasible_iff {P : SemiContMIP m η ν}
    {x : Fin η → ℝ} {y : Fin ν → ℝ} (hP : P.WellFormedBounds) :
    (∃ z, P.IsIndFeasible x y z) ↔ P.IsOrigFeasible x y :=
  ⟨fun ⟨_, hz⟩ ↦ hz.isOrigFeasible hP,
    fun horig ↦ ⟨canonicalIndVec y, (horig.isIndFeasible_canonical hP).1⟩⟩
/-- Decision equivalence between the original semi-continuous MIP and its indicator reformulation
under `P.WellFormedBounds`. -/
theorem SemiContMIP.hasFeasibleWithValueLe_iff_ind {P : SemiContMIP m η ν}
    (hP : P.WellFormedBounds) (k : ℤ) :
    P.HasFeasibleWithValueLe k ↔ ∃ x y z, P.IsIndFeasible x y z ∧ P.indObj x y z ≤ (k : ℝ) :=
  ⟨fun ⟨x, y, hfeas, hval⟩ ↦
    let ⟨hind, hobj⟩ := hfeas.isIndFeasible_canonical hP
    ⟨x, y, canonicalIndVec y, hind, hobj.trans_le hval⟩,
   fun ⟨x, y, _, hind, hval⟩ ↦
    let ⟨horig, _, hobj⟩ := hind.indObj_eq_origObj hP
    ⟨x, y, horig, hobj.symm.trans_le hval⟩⟩
/-- Equivalence of `IsMinOn` at `canonicalIndVec y` under `P.WellFormedBounds`. -/
theorem SemiContMIP.isMinOn_indObj_canonical_iff {P : SemiContMIP m η ν}
    {x : Fin η → ℝ} {y : Fin ν → ℝ} (hP : P.WellFormedBounds) :
    IsMinOn (fun q ↦ P.indObj q.1 q.2.1 q.2.2) {q | P.IsIndFeasible q.1 q.2.1 q.2.2}
        (x, y, canonicalIndVec y) ↔
      IsMinOn (fun p ↦ P.origObj p.1 p.2) {p | P.IsOrigFeasible p.1 p.2} (x, y) := by
  simp only [isMinOn_iff, Set.mem_ofPred_eq, Prod.forall, P.indObj_canonicalIndVec]
  exact ⟨fun hmin x' y' hxy' ↦
      let ⟨hind', hobj'⟩ := hxy'.isIndFeasible_canonical hP
      (hmin x' y' (canonicalIndVec y') hind').trans_eq hobj',
    fun hmin x' y' z' hxyz' ↦
      let ⟨horig', _, hobj'⟩ := hxyz'.indObj_eq_origObj hP
      (hmin x' y' horig').trans_eq hobj'.symm⟩
/-- Exact equivalence of constrained global minimizers between the indicator reformulation and the
original semi-continuous MIP under `P.WellFormedBounds`. -/
theorem SemiContMIP.isIndFeasible_and_isMinOn_iff {P : SemiContMIP m η ν}
    {x : Fin η → ℝ} {y z : Fin ν → ℝ} (hP : P.WellFormedBounds) :
    (P.IsIndFeasible x y z ∧
        IsMinOn (fun q ↦ P.indObj q.1 q.2.1 q.2.2) {q | P.IsIndFeasible q.1 q.2.1 q.2.2}
          (x, y, z)) ↔
      (P.IsOrigFeasible x y ∧
        IsMinOn (fun p ↦ P.origObj p.1 p.2) {p | P.IsOrigFeasible p.1 p.2} (x, y) ∧
        z = canonicalIndVec y) := by
  rw [P.isIndFeasible_iff_isOrigFeasible_and_eq hP]
  exact ⟨fun ⟨⟨horig, hzeq⟩, hmin⟩ ↦
      ⟨horig, (P.isMinOn_indObj_canonical_iff hP).mp (hzeq ▸ hmin), hzeq⟩,
    fun ⟨horig, hmin, hzeq⟩ ↦
      ⟨⟨horig, hzeq⟩, hzeq.symm ▸ (P.isMinOn_indObj_canonical_iff hP).mpr hmin⟩⟩
/-- Continuous LP relaxation of the indicator MIP reformulation, omitting integrality and the
implications `z j = 0 → y j ≤ 0`. -/
def SemiContMIP.IsIndLPRelaxFeasible (P : SemiContMIP m η ν)
    (x : Fin η → ℝ) (y z : Fin ν → ℝ) : Prop :=
  (P.b ≤ P.Ax *ᵥ x + P.Ay *ᵥ y) ∧ (∀ j, SatisfiesSemiContIndLPRelax (P.s j) (P.u j) (y j) (z j))
lemma SemiContMIP.isIndLPRelaxFeasible_def (P : SemiContMIP m η ν)
    (x : Fin η → ℝ) (y z : Fin ν → ℝ) :
    P.IsIndLPRelaxFeasible x y z = ((P.b ≤ P.Ax *ᵥ x + P.Ay *ᵥ y) ∧
      (∀ j, SatisfiesSemiContIndLPRelax (P.s j) (P.u j) (y j) (z j))) := rfl
@[simp, grind =] lemma SemiContMIP.isIndLPRelaxFeasible_iff {P : SemiContMIP m η ν}
    {x : Fin η → ℝ} {y z : Fin ν → ℝ} :
    P.IsIndLPRelaxFeasible x y z ↔ (P.b ≤ P.Ax *ᵥ x + P.Ay *ᵥ y) ∧
      (∀ j, SatisfiesSemiContIndLPRelax (P.s j) (P.u j) (y j) (z j)) := Iff.rfl
/-- Feasible set `{(x, y, z) | P.IsIndLPRelaxFeasible x y z}` of the indicator LP relaxation. -/
def SemiContMIP.indLPRelaxFeasibleSet (P : SemiContMIP m η ν) :
    Set ((Fin η → ℝ) × (Fin ν → ℝ) × (Fin ν → ℝ)) := {q | P.IsIndLPRelaxFeasible q.1 q.2.1 q.2.2}
lemma SemiContMIP.indLPRelaxFeasibleSet_def (P : SemiContMIP m η ν) :
    P.indLPRelaxFeasibleSet = {q | P.IsIndLPRelaxFeasible q.1 q.2.1 q.2.2} := rfl
@[simp, grind =] lemma SemiContMIP.mem_indLPRelaxFeasibleSet_iff {P : SemiContMIP m η ν}
    {q : (Fin η → ℝ) × (Fin ν → ℝ) × (Fin ν → ℝ)} :
    q ∈ P.indLPRelaxFeasibleSet ↔ P.IsIndLPRelaxFeasible q.1 q.2.1 q.2.2 := Iff.rfl
/-- Every MIP-feasible `(x, y, z)` of the indicator reformulation is LP-relaxation feasible. -/
theorem SemiContMIP.IsIndFeasible.isIndLPRelaxFeasible {P : SemiContMIP m η ν}
    {x : Fin η → ℝ} {y z : Fin ν → ℝ} (h : P.IsIndFeasible x y z) :
    P.IsIndLPRelaxFeasible x y z := ⟨h.1, fun j ↦ (h.2.1 j).lpRelax⟩
/-- Any minimizer of `indObj` over the indicator LP relaxation lower-bounds every MIP solution. -/
theorem SemiContMIP.indLPRelax_lower_bound {P : SemiContMIP m η ν}
    {xLP xMIP : Fin η → ℝ} {yLP zLP yMIP zMIP : Fin ν → ℝ}
    (hminLP : IsMinOn (fun q ↦ P.indObj q.1 q.2.1 q.2.2) P.indLPRelaxFeasibleSet (xLP, yLP, zLP))
    (hMIP : P.IsIndFeasible xMIP yMIP zMIP) :
    P.indObj xLP yLP zLP ≤ P.indObj xMIP yMIP zMIP :=
  isMinOn_iff.mp hminLP (xMIP, yMIP, zMIP) hMIP.isIndLPRelaxFeasible
/-- Under `P.WellFormedBounds`, any indicator LP minimizer lower-bounds `P.origObj xMIP yMIP`. -/
theorem SemiContMIP.indLPRelax_lower_bound_origObj {P : SemiContMIP m η ν}
    {xLP xMIP : Fin η → ℝ} {yLP zLP yMIP : Fin ν → ℝ} (hP : P.WellFormedBounds)
    (hminLP : IsMinOn (fun q ↦ P.indObj q.1 q.2.1 q.2.2) P.indLPRelaxFeasibleSet (xLP, yLP, zLP))
    (hMIP : P.IsOrigFeasible xMIP yMIP) :
    P.indObj xLP yLP zLP ≤ P.origObj xMIP yMIP := by
  obtain ⟨hind, hobj⟩ := hMIP.isIndFeasible_canonical hP
  exact (P.indLPRelax_lower_bound hminLP hind).trans_eq hobj
/-- Decoupling of setup costs in the indicator LP relaxation: setting `z = 0` is feasible whenever
`b ≤ Ax *ᵥ x + Ay *ᵥ y` and `∀ j, 0 ≤ y j ∧ (y j : WithTop ℝ) ≤ u j`. -/
theorem SemiContMIP.isIndLPRelaxFeasible_zero_z {P : SemiContMIP m η ν}
    {x : Fin η → ℝ} {y : Fin ν → ℝ} (hlin : P.b ≤ P.Ax *ᵥ x + P.Ay *ᵥ y)
    (hy : ∀ j, 0 ≤ y j ∧ (y j : WithTop ℝ) ≤ P.u j) : P.IsIndLPRelaxFeasible x y 0 :=
  ⟨hlin, fun j ↦ satisfiesSemiContIndLPRelax_zero_iff.mpr (hy j)⟩
/-- Exact characterization of indicator-LP feasibility at `z = 0`. -/
theorem SemiContMIP.isIndLPRelaxFeasible_zero_z_iff {P : SemiContMIP m η ν}
    {x : Fin η → ℝ} {y : Fin ν → ℝ} :
    P.IsIndLPRelaxFeasible x y 0 ↔
      (P.b ≤ P.Ax *ᵥ x + P.Ay *ᵥ y) ∧ (∀ j, 0 ≤ y j ∧ (y j : WithTop ℝ) ≤ P.u j) := by
  simp only [isIndLPRelaxFeasible_iff, Pi.zero_apply, satisfiesSemiContIndLPRelax_zero_iff]
/-- Vector Big-$M$ mixed-integer formulation for finite upper bounds `U` and constants `M`. -/
def SemiContMIP.IsBigMFeasible (P : SemiContMIP m η ν) (U M : Fin ν → ℝ)
    (x : Fin η → ℝ) (y z : Fin ν → ℝ) : Prop :=
  (P.b ≤ P.Ax *ᵥ x + P.Ay *ᵥ y) ∧ (∀ j, SatisfiesSemiContBigM (P.s j) (U j) (M j) (y j) (z j)) ∧
    (∀ i ∈ P.intX, ∃ n : ℤ, (n : ℝ) = x i) ∧ (∀ j ∈ P.intY, ∃ n : ℤ, (n : ℝ) = y j)
lemma SemiContMIP.isBigMFeasible_def (P : SemiContMIP m η ν) (U M : Fin ν → ℝ)
    (x : Fin η → ℝ) (y z : Fin ν → ℝ) :
    P.IsBigMFeasible U M x y z = ((P.b ≤ P.Ax *ᵥ x + P.Ay *ᵥ y) ∧
      (∀ j, SatisfiesSemiContBigM (P.s j) (U j) (M j) (y j) (z j)) ∧
      (∀ i ∈ P.intX, ∃ n : ℤ, (n : ℝ) = x i) ∧ (∀ j ∈ P.intY, ∃ n : ℤ, (n : ℝ) = y j)) := rfl
@[simp, grind =] lemma SemiContMIP.isBigMFeasible_iff {P : SemiContMIP m η ν} {U M : Fin ν → ℝ}
    {x : Fin η → ℝ} {y z : Fin ν → ℝ} :
    P.IsBigMFeasible U M x y z ↔ (P.b ≤ P.Ax *ᵥ x + P.Ay *ᵥ y) ∧
      (∀ j, SatisfiesSemiContBigM (P.s j) (U j) (M j) (y j) (z j)) ∧
      (∀ i ∈ P.intX, ∃ n : ℤ, (n : ℝ) = x i) ∧ (∀ j ∈ P.intY, ∃ n : ℤ, (n : ℝ) = y j) := Iff.rfl
/-- Pointwise equivalence between vector Big-$M$ and indicator MIP formulations on bounded domains
when `U j ≤ M j`. -/
theorem SemiContMIP.isBigMFeasible_iff_isIndFeasible {P : SemiContMIP m η ν} {U M : Fin ν → ℝ}
    (hu : ∀ j, P.u j = (U j : WithTop ℝ)) (hUM : ∀ j, U j ≤ M j)
    (x : Fin η → ℝ) (y z : Fin ν → ℝ) : P.IsBigMFeasible U M x y z ↔ P.IsIndFeasible x y z := by
  simp only [isBigMFeasible_iff, isIndFeasible_iff]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ forall_congr' fun j ↦ ?_
  rw [hu j]; exact satisfiesSemiContBigM_iff_satisfiesSemiContInd (hUM j)
/-- Vector Big-$M$ cutoff: finite `M` cuts off any `(x, y)` with `0 < y j` and `M j < y j`. -/
theorem SemiContMIP.not_exists_isBigMFeasible_of_lt {P : SemiContMIP m η ν} {U M : Fin ν → ℝ}
    {x : Fin η → ℝ} {y : Fin ν → ℝ} {j : Fin ν} (hy0 : 0 < y j) (hMy : M j < y j) :
    ¬ ∃ z, P.IsBigMFeasible U M x y z :=
  fun ⟨z, hbig⟩ ↦ not_exists_satisfiesSemiContBigM_of_lt hy0 hMy ⟨z j, hbig.2.1 j⟩
/-- Continuous LP relaxation of the vector Big-$M$ formulation. -/
def SemiContMIP.IsBigMLPRelaxFeasible (P : SemiContMIP m η ν) (U M : Fin ν → ℝ)
    (x : Fin η → ℝ) (y z : Fin ν → ℝ) : Prop :=
  (P.b ≤ P.Ax *ᵥ x + P.Ay *ᵥ y) ∧
    (∀ j, SatisfiesSemiContBigMLPRelax (P.s j) (U j) (M j) (y j) (z j))
lemma SemiContMIP.isBigMLPRelaxFeasible_def (P : SemiContMIP m η ν) (U M : Fin ν → ℝ)
    (x : Fin η → ℝ) (y z : Fin ν → ℝ) :
    P.IsBigMLPRelaxFeasible U M x y z = ((P.b ≤ P.Ax *ᵥ x + P.Ay *ᵥ y) ∧
      (∀ j, SatisfiesSemiContBigMLPRelax (P.s j) (U j) (M j) (y j) (z j))) := rfl
@[simp, grind =] lemma SemiContMIP.isBigMLPRelaxFeasible_iff {P : SemiContMIP m η ν}
    {U M : Fin ν → ℝ} {x : Fin η → ℝ} {y z : Fin ν → ℝ} :
    P.IsBigMLPRelaxFeasible U M x y z ↔ (P.b ≤ P.Ax *ᵥ x + P.Ay *ᵥ y) ∧
      (∀ j, SatisfiesSemiContBigMLPRelax (P.s j) (U j) (M j) (y j) (z j)) := Iff.rfl
/-- Feasible set `{(x, y, z) | P.IsBigMLPRelaxFeasible U M x y z}` of the Big-$M$ LP relaxation. -/
def SemiContMIP.bigMLPRelaxFeasibleSet (P : SemiContMIP m η ν) (U M : Fin ν → ℝ) :
    Set ((Fin η → ℝ) × (Fin ν → ℝ) × (Fin ν → ℝ)) :=
  {q | P.IsBigMLPRelaxFeasible U M q.1 q.2.1 q.2.2}
lemma SemiContMIP.bigMLPRelaxFeasibleSet_def (P : SemiContMIP m η ν) (U M : Fin ν → ℝ) :
    P.bigMLPRelaxFeasibleSet U M = {q | P.IsBigMLPRelaxFeasible U M q.1 q.2.1 q.2.2} := rfl
@[simp, grind =] lemma SemiContMIP.mem_bigMLPRelaxFeasibleSet_iff {P : SemiContMIP m η ν}
    {U M : Fin ν → ℝ} {q : (Fin η → ℝ) × (Fin ν → ℝ) × (Fin ν → ℝ)} :
    q ∈ P.bigMLPRelaxFeasibleSet U M ↔ P.IsBigMLPRelaxFeasible U M q.1 q.2.1 q.2.2 := Iff.rfl
/-- Every Big-$M$ MIP-feasible triple is feasible for the Big-$M$ LP relaxation. -/
theorem SemiContMIP.IsBigMFeasible.isBigMLPRelaxFeasible {P : SemiContMIP m η ν}
    {U M : Fin ν → ℝ} {x : Fin η → ℝ} {y z : Fin ν → ℝ} (h : P.IsBigMFeasible U M x y z) :
    P.IsBigMLPRelaxFeasible U M x y z := ⟨h.1, fun j ↦ (h.2.1 j).lpRelax⟩
/-- Inclusion of LP relaxations: every Big-$M$ LP-feasible triple is indicator LP-feasible when
`P.u j = (U j : WithTop ℝ)`. -/
theorem SemiContMIP.IsBigMLPRelaxFeasible.isIndLPRelaxFeasible {P : SemiContMIP m η ν}
    {U M : Fin ν → ℝ} {x : Fin η → ℝ} {y z : Fin ν → ℝ}
    (hu : ∀ j, P.u j = (U j : WithTop ℝ)) (h : P.IsBigMLPRelaxFeasible U M x y z) :
    P.IsIndLPRelaxFeasible x y z := ⟨h.1, fun j ↦ by rw [hu j]; exact (h.2 j).toIndLPRelax⟩
/-- Optimal indicator LP value is at most any Big-$M$ LP objective value when
`P.u j = (U j : WithTop ℝ)`. -/
theorem SemiContMIP.indLPRelax_le_bigMLPRelax {P : SemiContMIP m η ν} {U M : Fin ν → ℝ}
    {xInd xBig : Fin η → ℝ} {yInd zInd yBig zBig : Fin ν → ℝ}
    (hu : ∀ j, P.u j = (U j : WithTop ℝ))
    (hminInd : IsMinOn (fun q ↦ P.indObj q.1 q.2.1 q.2.2) P.indLPRelaxFeasibleSet
      (xInd, yInd, zInd))
    (hBig : P.IsBigMLPRelaxFeasible U M xBig yBig zBig) :
    P.indObj xInd yInd zInd ≤ P.indObj xBig yBig zBig :=
  isMinOn_iff.mp hminInd (xBig, yBig, zBig) (hBig.isIndLPRelaxFeasible hu)
/-- Non-degenerate `SemiContMIP 2 1 1` instance (`x_0 ≥ 1`, `x_0 ∈ ℤ`, `y_0 ≥ 2`,
`y_0 ∈ {0} ∪ [4, 10]`, objective `x_0 + y_0 + 10 * z_0`) witnessing `3 < 5 < 15`. -/
def gapBenchmarkMIP : SemiContMIP 2 1 1 :=
  ⟨![1], ![1], ![10], Matrix.of fun r _ ↦ ![1, 0] r, Matrix.of fun r _ ↦ ![0, 1] r, ![1, 2],
    ![4], ![((10 : ℝ) : WithTop ℝ)], {0}, ∅⟩
lemma gapBenchmarkMIP_def :
    gapBenchmarkMIP =
      ⟨![1], ![1], ![10], Matrix.of fun r _ ↦ ![1, 0] r, Matrix.of fun r _ ↦ ![0, 1] r, ![1, 2],
        ![4], ![((10 : ℝ) : WithTop ℝ)], {0}, ∅⟩ := rfl
/-- `gapBenchmarkMIP` satisfies `WellFormedBounds` (`0 < 4 ≤ 10`). -/
theorem gapBenchmarkMIP_wellFormedBounds : gapBenchmarkMIP.WellFormedBounds := by
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩ <;> rw [Fin.eq_zero j]
  · simp only [gapBenchmarkMIP, Matrix.cons_val_zero]; norm_num
  · simp only [gapBenchmarkMIP, Matrix.cons_val_zero, WithTop.coe_le_coe]; norm_num
/-- Strict three-way LP/MIP gap on `gapBenchmarkMIP`: global minima are `3` (indicator LP), `5`
(Big-$M$ LP with `M = 10`), and `15` (exact MIP), so `3 < 5 < 15`. -/
theorem gapBenchmarkMIP_strict_three_way_gap :
    let P := gapBenchmarkMIP
    let qInd : (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) := (![1], ![2], ![0])
    let qBig : (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) := (![1], ![2], ![1 / 5])
    let qMIP : (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) := (![1], ![4], ![1])
    (qInd ∈ P.indLPRelaxFeasibleSet ∧
      IsMinOn (fun q ↦ P.indObj q.1 q.2.1 q.2.2) P.indLPRelaxFeasibleSet qInd ∧
      P.indObj qInd.1 qInd.2.1 qInd.2.2 = 3) ∧
    (qBig ∈ P.bigMLPRelaxFeasibleSet ![10] ![10] ∧
      IsMinOn (fun q ↦ P.indObj q.1 q.2.1 q.2.2) (P.bigMLPRelaxFeasibleSet ![10] ![10]) qBig ∧
      P.indObj qBig.1 qBig.2.1 qBig.2.2 = 5) ∧
    (qMIP ∈ P.indFeasibleSet ∧
      IsMinOn (fun q ↦ P.indObj q.1 q.2.1 q.2.2) P.indFeasibleSet qMIP ∧
      P.indObj qMIP.1 qMIP.2.1 qMIP.2.2 = 15) ∧
    P.indObj qInd.1 qInd.2.1 qInd.2.2 < P.indObj qBig.1 qBig.2.1 qBig.2.2 ∧
    P.indObj qBig.1 qBig.2.1 qBig.2.2 < P.indObj qMIP.1 qMIP.2.1 qMIP.2.2 := by
  have hobj (x y z : Fin 1 → ℝ) : gapBenchmarkMIP.indObj x y z = x 0 + y 0 + 10 * z 0 := by
    simp [SemiContMIP.indObj_def, gapBenchmarkMIP, dotProduct]
  have hlin (x y : Fin 1 → ℝ) :
      gapBenchmarkMIP.b ≤ gapBenchmarkMIP.Ax *ᵥ x + gapBenchmarkMIP.Ay *ᵥ y ↔
        1 ≤ x 0 ∧ 2 ≤ y 0 := by
    rw [Pi.le_def, Fin.forall_fin_two]; simp [gapBenchmarkMIP, Matrix.mulVec, dotProduct]
  refine ⟨⟨?_, ?_, by rw [hobj]; norm_num⟩, ⟨?_, ?_, by rw [hobj]; norm_num⟩,
    ⟨?_, ?_, by rw [hobj]; norm_num⟩, by rw [hobj, hobj]; norm_num, by rw [hobj, hobj]; norm_num⟩
  · refine ⟨(hlin _ _).mpr ⟨by norm_num, by norm_num⟩, fun j ↦ ?_⟩
    rw [Fin.eq_zero j, satisfiesSemiContIndLPRelax_iff]
    simp only [gapBenchmarkMIP, Matrix.cons_val_zero, WithTop.coe_le_coe]; norm_num
  · rw [isMinOn_iff]; rintro ⟨x, y, z⟩ hfeas
    obtain ⟨hx1, hy2⟩ := (hlin x y).mp hfeas.1
    have hz0 : 0 ≤ z 0 := (satisfiesSemiContIndLPRelax_iff.mp (hfeas.2 0)).1
    dsimp only; rw [hobj, hobj]; simp only [Matrix.cons_val_zero]; linarith
  · refine ⟨(hlin _ _).mpr ⟨by norm_num, by norm_num⟩, fun j ↦ ?_⟩
    rw [Fin.eq_zero j, satisfiesSemiContBigMLPRelax_iff]
    simp only [gapBenchmarkMIP, Matrix.cons_val_zero]; norm_num
  · rw [isMinOn_iff]; rintro ⟨x, y, z⟩ hfeas
    obtain ⟨hx1, hy2⟩ := (hlin x y).mp hfeas.1
    have hyM : y 0 ≤ 10 * z 0 := (satisfiesSemiContBigMLPRelax_iff.mp (hfeas.2 0)).2.2.1
    dsimp only; rw [hobj, hobj]; simp only [Matrix.cons_val_zero]; linarith
  · refine ⟨(hlin _ _).mpr ⟨by norm_num, by norm_num⟩, fun j ↦ ?_,
      fun i _ ↦ ⟨1, by rw [Fin.eq_zero i]; simp⟩, fun _ hj ↦ hj.elim⟩
    rw [Fin.eq_zero j, satisfiesSemiContInd_iff]
    simp only [gapBenchmarkMIP, Matrix.cons_val_zero, WithTop.coe_le_coe]
    exact ⟨isBinary_one, fun h ↦ absurd h one_ne_zero, by norm_num, by norm_num⟩
  · rw [isMinOn_iff]; rintro ⟨x, y, z⟩ hfeas
    obtain ⟨hx1, hy2⟩ := (hlin x y).mp hfeas.1
    obtain ⟨hzb, himp, hsz, _⟩ := satisfiesSemiContInd_iff.mp (hfeas.2.1 0)
    simp only [gapBenchmarkMIP, Matrix.cons_val_zero] at hsz
    rcases (isBinary_iff _).mp hzb with hz0 | hz1
    · linarith [himp hz0]
    · change z 0 = 1 at hz1
      dsimp only; rw [hobj, hobj, hz1]; simp only [Matrix.cons_val_zero]; linarith
end ReformulationsAndRelaxations

/-! ### 3. Algebraic Reduction from 0-1 Integer Programming -/

section ZeroOneIPReduction

/-- Real-coefficient 0-1 integer linear programming decision instance. -/
@[ext] structure ZeroOneIP (m ν : ℕ) where
  /-- Linear inequality constraint matrix `A ∈ ℝ^{m × ν}`. -/
  A : Matrix (Fin m) (Fin ν) ℝ
  /-- Right-hand side lower-bound vector `b ∈ ℝ^m`. -/
  b : Fin m → ℝ
  /-- Linear objective vector `d ∈ ℝ^ν`. -/
  d : Fin ν → ℝ
  /-- Integer objective threshold `k ∈ ℤ`. -/
  k : ℤ

variable {m ν : ℕ}

/-- Decision feasibility predicate for a 0-1 integer program `I : ZeroOneIP m ν`. -/
def ZeroOneIP.IsFeasible (I : ZeroOneIP m ν) : Prop :=
  ∃ y : Fin ν → ℝ, IsBinaryVec y ∧ I.b ≤ I.A *ᵥ y ∧ I.d ⬝ᵥ y ≤ (I.k : ℝ)
lemma ZeroOneIP.isFeasible_def (I : ZeroOneIP m ν) :
    I.IsFeasible = (∃ y : Fin ν → ℝ, IsBinaryVec y ∧ I.b ≤ I.A *ᵥ y ∧ I.d ⬝ᵥ y ≤ (I.k : ℝ)) := rfl
@[simp, grind =] lemma ZeroOneIP.isFeasible_iff {I : ZeroOneIP m ν} :
    I.IsFeasible ↔ ∃ y : Fin ν → ℝ, IsBinaryVec y ∧ I.b ≤ I.A *ᵥ y ∧ I.d ⬝ᵥ y ≤ (I.k : ℝ) :=
  Iff.rfl
/-- Reduction of `I : ZeroOneIP m ν` to `SemiContMIP m 0 ν` with `η = 0`, `s_j = u_j = 1`,
`e_j = 0`, and an arbitrary semi-integer index set `intY : Set (Fin ν)`. -/
def ZeroOneIP.toSemiContMIPWithIntY (I : ZeroOneIP m ν) (intY : Set (Fin ν)) :
    SemiContMIP m 0 ν :=
  ⟨Fin.elim0, I.d, 0, Matrix.of fun _ i ↦ Fin.elim0 i, I.A, I.b, fun _ ↦ 1,
    fun _ ↦ ((1 : ℝ) : WithTop ℝ), ∅, intY⟩
lemma ZeroOneIP.toSemiContMIPWithIntY_def (I : ZeroOneIP m ν) (intY : Set (Fin ν)) :
    I.toSemiContMIPWithIntY intY = ⟨Fin.elim0, I.d, 0, Matrix.of fun _ i ↦ Fin.elim0 i, I.A, I.b,
      fun _ ↦ 1, fun _ ↦ ((1 : ℝ) : WithTop ℝ), ∅, intY⟩ := rfl
/-- Canonical reduction of `I : ZeroOneIP m ν` to `SemiContMIP m 0 ν` (`intY = ∅`). -/
def ZeroOneIP.toSemiContMIP (I : ZeroOneIP m ν) : SemiContMIP m 0 ν := I.toSemiContMIPWithIntY ∅
lemma ZeroOneIP.toSemiContMIP_def (I : ZeroOneIP m ν) :
    I.toSemiContMIP = I.toSemiContMIPWithIntY ∅ := rfl
/-- Every reduced instance `I.toSemiContMIPWithIntY intY` satisfies `WellFormedBounds`. -/
theorem ZeroOneIP.toSemiContMIPWithIntY_wellFormedBounds (I : ZeroOneIP m ν)
    (intY : Set (Fin ν)) : (I.toSemiContMIPWithIntY intY).WellFormedBounds :=
  ⟨fun _ ↦ zero_lt_one, fun _ ↦ le_rfl⟩
/-- `I.toSemiContMIP` satisfies `WellFormedBounds`. -/
theorem ZeroOneIP.toSemiContMIP_wellFormedBounds (I : ZeroOneIP m ν) :
    I.toSemiContMIP.WellFormedBounds := I.toSemiContMIPWithIntY_wellFormedBounds ∅
/-- Exact decision equivalence for any semi-integer subset `intY : Set (Fin ν)` (including both
`∅` and `Set.univ`). -/
theorem ZeroOneIP.toSemiContMIPWithIntY_hasFeasibleWithValueLe_iff (I : ZeroOneIP m ν)
    (intY : Set (Fin ν)) :
    (I.toSemiContMIPWithIntY intY).HasFeasibleWithValueLe I.k ↔ I.IsFeasible := by
  constructor
  · rintro ⟨_, y, ⟨hlin, hdom, _, _⟩, hobj⟩
    exact ⟨y, fun j ↦ mem_semiContDomain_one_one_iff_isBinary.mp (hdom j),
      by simpa [toSemiContMIPWithIntY_def] using hlin,
      by simpa [SemiContMIP.origObj_def, toSemiContMIPWithIntY_def, dotProduct] using hobj⟩
  · rintro ⟨y, hbin, hlin, hobj⟩
    refine ⟨Fin.elim0, y, ⟨by simpa [toSemiContMIPWithIntY_def] using hlin,
      fun j ↦ mem_semiContDomain_one_one_iff_isBinary.mpr (hbin j),
      fun i ↦ Fin.elim0 i, fun j _ ↦ ?_⟩,
      by simpa [SemiContMIP.origObj_def, toSemiContMIPWithIntY_def, dotProduct] using hobj⟩
    rcases (isBinary_iff _).mp (hbin j) with h0 | h1
    · exact ⟨0, by simp [h0]⟩
    · exact ⟨1, by simp [h1]⟩
/-- Exact decision equivalence `I.toSemiContMIP.HasFeasibleWithValueLe I.k ↔ I.IsFeasible`. -/
theorem ZeroOneIP.toSemiContMIP_hasFeasibleWithValueLe_iff (I : ZeroOneIP m ν) :
    I.toSemiContMIP.HasFeasibleWithValueLe I.k ↔ I.IsFeasible :=
  I.toSemiContMIPWithIntY_hasFeasibleWithValueLe_iff ∅
end ZeroOneIPReduction

end Papers.arxiv_2403_19411
