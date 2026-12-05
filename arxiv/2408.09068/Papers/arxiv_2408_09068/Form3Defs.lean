module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angus Gaudry, Vicky Mak-Hau, "A Rapid
   Algorithm for Beam Illumination Patterns and Hopping Time Plan", arXiv:2408.09068,
   https://arxiv.org/abs/2408.09068. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.BigM.IntervalIndicator
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.BigOperators

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Flexible-Length Super-Frame Beam Hopping Definitions

Core mathematical definitions and structural feasibility API for the flexible-length super-frame
mixed-integer linear programming formulation (Formulation 3), its linear programming relaxation,
and monotone dwell-time symmetry elimination from Gaudry and Mak-Hau (`arXiv:2408.09068v1`,
`ijcai22.tex`), verified under standard Lean axioms.

## Main declarations

- **Objective and core constraints**: `Papers.arxiv_2408_09068.flexSFObj`,
  `Papers.arxiv_2408_09068.IsForm3Core`,
  `Papers.arxiv_2408_09068.IsForm3Core.eq_dwell_of_eq_one`,
  `Papers.arxiv_2408_09068.IsForm3Core.dwell_eq_of_eq_one`.
- **MILP and LP feasibility predicates**:
  `Papers.arxiv_2408_09068.IsForm3UnboundedCardFeasible`,
  `Papers.arxiv_2408_09068.IsForm3Feasible`, `Papers.arxiv_2408_09068.IsForm3LPFeasible`,
  `Papers.arxiv_2408_09068.form3LPValues`,
  `Papers.arxiv_2408_09068.IsForm3LPFeasible.demand_nonneg`,
  `Papers.arxiv_2408_09068.form3LPValues_nonneg`,
  `Papers.arxiv_2408_09068.bddBelow_form3LPValues`.
- **Symmetry elimination**: `Papers.arxiv_2408_09068.IsMonotoneDwell`,
  `Papers.arxiv_2408_09068.isMonotoneDwell_iff_monotone`.

## Source correspondence

Anchored to `ijcai22.tex` (Section 3.2, lines 418–506):

- `\label{Model3}`, `\label{M2:interference}` (lines 432–455): `flexSFObj`,
  `IsForm3Core`, `IsForm3UnboundedCardFeasible`, `IsForm3Feasible`, `IsForm3LPFeasible`,
  `form3LPValues`.
- `\label{M2:symmetryElimination}` (lines 501–505): `IsMonotoneDwell`.

## Formalization Notes

In `\label{Model3}` (`ijcai22.tex`, lines 432–455), the printed
quantifier subscripts omit `p \in \mathcal{P}` in `\label{M2:Logicw}` (line 440) and
`\label{M2:cardinalityUB}` (line 448, printed `\forall b \in \mathcal{N}` instead of
`\forall p \in \mathcal{P}`) and omit `b \in \mathcal{N}` in `\label{M2:interference}`
(line 450); `IsForm3Core` and `IsForm3Feasible` quantify over all patterns and beams as intended
by the surrounding prose.
-/

public section

namespace Papers.arxiv_2408_09068

/-- Objective function `∑ p, z p` counting active beam-illumination patterns in the
flexible-length super-frame MILP. -/
def flexSFObj {P : Type*} [Fintype P] (z : P → ℝ) : ℝ :=
  ∑ p : P, z p

/-- Definitional equality for `flexSFObj`. -/
lemma flexSFObj_def {P : Type*} [Fintype P] (z : P → ℝ) :
    flexSFObj z = ∑ p : P, z p := by rfl

/-- `flexSFObj` vanishes at the zero selector `0`. -/
@[simp, grind =]
lemma flexSFObj_zero {P : Type*} [Fintype P] :
    flexSFObj (0 : P → ℝ) = 0 := by
  simp [flexSFObj_def]

/-- `flexSFObj` is nonnegative whenever `z p ≥ 0` for all `p`. -/
theorem flexSFObj_nonneg {P : Type*} [Fintype P] {z : P → ℝ} (hz : ∀ p, 0 ≤ z p) :
    0 ≤ flexSFObj z := by
  rw [flexSFObj_def]
  exact Finset.sum_nonneg fun p _ ↦ hz p

/-- Core linear constraints of the flexible-length super-frame MILP for interference graph `G`,
beam demands `D`, and Big-M dwell-time bound `M`: pattern activation (`y p b ≤ z p`), demand
coupling (`x p b ≤ D b * y p b`), demand satisfaction (`∑ p, x p b = D b`), shared-dwell
linking (`x p b ≤ T p + M * (1 - y p b)` and `T p - M * (1 - y p b) ≤ x p b`), and
adjacent-beam interference (`y p b + y p b' ≤ 1`). -/
def IsForm3Core {P B : Type*} [Fintype P] (G : SimpleGraph B) (D : B → ℝ) (M : ℝ)
    (z : P → ℝ) (y : P → B → ℝ) (T : P → ℝ) (x : P → B → ℝ) : Prop :=
  (∀ p b, y p b ≤ z p) ∧
  (∀ p b, x p b ≤ D b * y p b) ∧
  (∀ b, ∑ p : P, x p b = D b) ∧
  (∀ p b, x p b ≤ T p + M * (1 - y p b)) ∧
  (∀ p b, T p - M * (1 - y p b) ≤ x p b) ∧
  (∀ p b b', G.Adj b b' → y p b + y p b' ≤ 1)

/-- Definitional equality for `IsForm3Core`. -/
lemma isForm3Core_def {P B : Type*} [Fintype P] (G : SimpleGraph B) (D : B → ℝ) (M : ℝ)
    (z : P → ℝ) (y : P → B → ℝ) (T : P → ℝ) (x : P → B → ℝ) :
    IsForm3Core G D M z y T x =
      ((∀ p b, y p b ≤ z p) ∧
        (∀ p b, x p b ≤ D b * y p b) ∧
        (∀ b, ∑ p : P, x p b = D b) ∧
        (∀ p b, x p b ≤ T p + M * (1 - y p b)) ∧
        (∀ p b, T p - M * (1 - y p b) ≤ x p b) ∧
        (∀ p b b', G.Adj b b' → y p b + y p b' ≤ 1)) := by rfl

/-- Simplification equivalence for `IsForm3Core`. -/
@[simp, grind =]
lemma isForm3Core_iff {P B : Type*} [Fintype P] (G : SimpleGraph B) (D : B → ℝ) (M : ℝ)
    (z : P → ℝ) (y : P → B → ℝ) (T : P → ℝ) (x : P → B → ℝ) :
    IsForm3Core G D M z y T x ↔
      (∀ p b, y p b ≤ z p) ∧
      (∀ p b, x p b ≤ D b * y p b) ∧
      (∀ b, ∑ p : P, x p b = D b) ∧
      (∀ p b, x p b ≤ T p + M * (1 - y p b)) ∧
      (∀ p b, T p - M * (1 - y p b) ≤ x p b) ∧
      (∀ p b b', G.Adj b b' → y p b + y p b' ≤ 1) := by rfl

/-- Whenever `y p b = 1` under `IsForm3Core`, beam `b`'s illumination duration `x p b` equals the
pattern dwell time `T p`. -/
theorem IsForm3Core.eq_dwell_of_eq_one {P B : Type*} [Fintype P]
    {G : SimpleGraph B} {D : B → ℝ} {M : ℝ} {z : P → ℝ} {y : P → B → ℝ}
    {T : P → ℝ} {x : P → B → ℝ} (h : IsForm3Core G D M z y T x)
    {p : P} {b : B} (hy : y p b = 1) :
    x p b = T p := by
  have h1 := h.2.2.2.1 p b
  have h2 := h.2.2.2.2.1 p b
  rw [hy, sub_self, mul_zero, add_zero] at h1
  rw [hy, sub_self, mul_zero, sub_zero] at h2
  exact le_antisymm h1 h2

/-- Under `IsForm3Core`, any two beams with `y p b = 1` and `y p b' = 1` in the same pattern
receive equal illumination duration `x p b = x p b'`. -/
theorem IsForm3Core.dwell_eq_of_eq_one {P B : Type*} [Fintype P]
    {G : SimpleGraph B} {D : B → ℝ} {M : ℝ} {z : P → ℝ} {y : P → B → ℝ}
    {T : P → ℝ} {x : P → B → ℝ} (h : IsForm3Core G D M z y T x)
    {p : P} {b b' : B} (hb : y p b = 1) (hb' : y p b' = 1) :
    x p b = x p b' :=
  (h.eq_dwell_of_eq_one hb).trans (h.eq_dwell_of_eq_one hb').symm

/-- Feasibility predicate for the flexible-length super-frame MILP without the simultaneous-beam
cardinality bound. -/
def IsForm3UnboundedCardFeasible {P B : Type*} [Fintype P] (G : SimpleGraph B) (D : B → ℝ)
    (M : ℝ) (z : P → ℝ) (y : P → B → ℝ) (T : P → ℝ) (x : P → B → ℝ) : Prop :=
  (∀ p, Optimization.IsBinary (z p)) ∧
  (∀ p b, Optimization.IsBinary (y p b)) ∧
  (∀ p, 0 ≤ T p) ∧
  (∀ p b, 0 ≤ x p b) ∧
  IsForm3Core G D M z y T x

/-- Definitional equality for `IsForm3UnboundedCardFeasible`. -/
lemma isForm3UnboundedCardFeasible_def {P B : Type*} [Fintype P] (G : SimpleGraph B)
    (D : B → ℝ) (M : ℝ) (z : P → ℝ) (y : P → B → ℝ) (T : P → ℝ) (x : P → B → ℝ) :
    IsForm3UnboundedCardFeasible G D M z y T x =
      ((∀ p, Optimization.IsBinary (z p)) ∧
        (∀ p b, Optimization.IsBinary (y p b)) ∧
        (∀ p, 0 ≤ T p) ∧
        (∀ p b, 0 ≤ x p b) ∧
        IsForm3Core G D M z y T x) := by rfl

/-- Simplification equivalence for `IsForm3UnboundedCardFeasible`. -/
@[simp, grind =]
lemma isForm3UnboundedCardFeasible_iff {P B : Type*} [Fintype P] (G : SimpleGraph B)
    (D : B → ℝ) (M : ℝ) (z : P → ℝ) (y : P → B → ℝ) (T : P → ℝ) (x : P → B → ℝ) :
    IsForm3UnboundedCardFeasible G D M z y T x ↔
      (∀ p, Optimization.IsBinary (z p)) ∧
      (∀ p b, Optimization.IsBinary (y p b)) ∧
      (∀ p, 0 ≤ T p) ∧
      (∀ p b, 0 ≤ x p b) ∧
      IsForm3Core G D M z y T x := by rfl

/-- Full feasibility predicate for the flexible-length super-frame MILP including the
simultaneous-beam cardinality bound `Nmax`. -/
def IsForm3Feasible {P B : Type*} [Fintype P] [Fintype B] (G : SimpleGraph B) (D : B → ℝ)
    (M : ℝ) (Nmax : ℕ) (z : P → ℝ) (y : P → B → ℝ) (T : P → ℝ) (x : P → B → ℝ) : Prop :=
  IsForm3UnboundedCardFeasible G D M z y T x ∧ ∀ p, ∑ b : B, y p b ≤ (Nmax : ℝ)

/-- Definitional equality for `IsForm3Feasible`. -/
lemma isForm3Feasible_def {P B : Type*} [Fintype P] [Fintype B] (G : SimpleGraph B)
    (D : B → ℝ) (M : ℝ) (Nmax : ℕ) (z : P → ℝ) (y : P → B → ℝ) (T : P → ℝ)
    (x : P → B → ℝ) :
    IsForm3Feasible G D M Nmax z y T x =
      (IsForm3UnboundedCardFeasible G D M z y T x ∧ ∀ p, ∑ b : B, y p b ≤ (Nmax : ℝ)) := by rfl

/-- Simplification equivalence for `IsForm3Feasible`. -/
@[simp, grind =]
lemma isForm3Feasible_iff {P B : Type*} [Fintype P] [Fintype B] (G : SimpleGraph B)
    (D : B → ℝ) (M : ℝ) (Nmax : ℕ) (z : P → ℝ) (y : P → B → ℝ) (T : P → ℝ)
    (x : P → B → ℝ) :
    IsForm3Feasible G D M Nmax z y T x ↔
      IsForm3UnboundedCardFeasible G D M z y T x ∧ ∀ p, ∑ b : B, y p b ≤ (Nmax : ℝ) := by rfl

/-- Linear programming relaxation feasibility predicate for the flexible-length super-frame MILP
(without cardinality bound), relaxing binary conditions to `[0, 1]`. -/
def IsForm3LPFeasible {P B : Type*} [Fintype P] (G : SimpleGraph B) (D : B → ℝ) (M : ℝ)
    (z : P → ℝ) (y : P → B → ℝ) (T : P → ℝ) (x : P → B → ℝ) : Prop :=
  (∀ p, z p ∈ Set.Icc (0 : ℝ) 1) ∧
  (∀ p b, y p b ∈ Set.Icc (0 : ℝ) 1) ∧
  (∀ p, 0 ≤ T p) ∧
  (∀ p b, 0 ≤ x p b) ∧
  IsForm3Core G D M z y T x

/-- Definitional equality for `IsForm3LPFeasible`. -/
lemma isForm3LPFeasible_def {P B : Type*} [Fintype P] (G : SimpleGraph B) (D : B → ℝ) (M : ℝ)
    (z : P → ℝ) (y : P → B → ℝ) (T : P → ℝ) (x : P → B → ℝ) :
    IsForm3LPFeasible G D M z y T x =
      ((∀ p, z p ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ p b, y p b ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ p, 0 ≤ T p) ∧
        (∀ p b, 0 ≤ x p b) ∧
        IsForm3Core G D M z y T x) := by rfl

/-- Simplification equivalence for `IsForm3LPFeasible`. -/
@[simp, grind =]
lemma isForm3LPFeasible_iff {P B : Type*} [Fintype P] (G : SimpleGraph B) (D : B → ℝ) (M : ℝ)
    (z : P → ℝ) (y : P → B → ℝ) (T : P → ℝ) (x : P → B → ℝ) :
    IsForm3LPFeasible G D M z y T x ↔
      (∀ p, z p ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ p b, y p b ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ p, 0 ≤ T p) ∧
      (∀ p b, 0 ≤ x p b) ∧
      IsForm3Core G D M z y T x := by rfl

/-- Dropping the cardinality bound from a flexible-length super-frame MILP feasible solution
yields an unbounded-cardinality feasible solution. -/
theorem IsForm3Feasible.isForm3UnboundedCardFeasible {P B : Type*} [Fintype P] [Fintype B]
    {G : SimpleGraph B} {D : B → ℝ} {M : ℝ} {Nmax : ℕ}
    {z : P → ℝ} {y : P → B → ℝ} {T : P → ℝ} {x : P → B → ℝ}
    (h : IsForm3Feasible G D M Nmax z y T x) :
    IsForm3UnboundedCardFeasible G D M z y T x := by exact h.1

/-- Every MILP-feasible solution to the unbounded-cardinality flexible-length super-frame
problem is feasible for its LP relaxation. -/
theorem IsForm3UnboundedCardFeasible.isForm3LPFeasible {P B : Type*} [Fintype P]
    {G : SimpleGraph B} {D : B → ℝ} {M : ℝ}
    {z : P → ℝ} {y : P → B → ℝ} {T : P → ℝ} {x : P → B → ℝ}
    (h : IsForm3UnboundedCardFeasible G D M z y T x) :
    IsForm3LPFeasible G D M z y T x := by
  exact ⟨fun p ↦ (h.1 p).mem_Icc, fun p b ↦ (h.2.1 p b).mem_Icc, h.2.2⟩

/-- Every full MILP-feasible solution to the flexible-length super-frame problem is feasible for
its LP relaxation. -/
theorem IsForm3Feasible.isForm3LPFeasible {P B : Type*} [Fintype P] [Fintype B]
    {G : SimpleGraph B} {D : B → ℝ} {M : ℝ} {Nmax : ℕ}
    {z : P → ℝ} {y : P → B → ℝ} {T : P → ℝ} {x : P → B → ℝ}
    (h : IsForm3Feasible G D M Nmax z y T x) :
    IsForm3LPFeasible G D M z y T x :=
  h.isForm3UnboundedCardFeasible.isForm3LPFeasible

/-- In any unbounded-cardinality flexible-length super-frame MILP feasible solution, `y p b = 1`
forces `x p b = T p`. -/
theorem IsForm3UnboundedCardFeasible.eq_dwell_of_eq_one {P B : Type*} [Fintype P]
    {G : SimpleGraph B} {D : B → ℝ} {M : ℝ}
    {z : P → ℝ} {y : P → B → ℝ} {T : P → ℝ} {x : P → B → ℝ}
    (h : IsForm3UnboundedCardFeasible G D M z y T x) {p : P} {b : B} (hy : y p b = 1) :
    x p b = T p := by exact h.2.2.2.2.eq_dwell_of_eq_one hy

/-- In any unbounded-cardinality flexible-length super-frame MILP feasible solution, `y p b = 0`
forces `x p b = 0`. -/
theorem IsForm3UnboundedCardFeasible.eq_zero_of_eq_zero {P B : Type*} [Fintype P]
    {G : SimpleGraph B} {D : B → ℝ} {M : ℝ}
    {z : P → ℝ} {y : P → B → ℝ} {T : P → ℝ} {x : P → B → ℝ}
    (h : IsForm3UnboundedCardFeasible G D M z y T x) {p : P} {b : B} (hy : y p b = 0) :
    x p b = 0 := by
  have hx0 : 0 ≤ x p b := h.2.2.2.1 p b
  have hxle : x p b ≤ D b * y p b := h.2.2.2.2.2.1 p b
  rw [hy, mul_zero] at hxle
  exact le_antisymm hxle hx0

/-- In any unbounded-cardinality flexible-length super-frame MILP feasible solution, an unused
pattern (`z p = 0`) illuminates no beams (`y p b = 0`). -/
theorem IsForm3UnboundedCardFeasible.eq_zero_of_z_eq_zero {P B : Type*} [Fintype P]
    {G : SimpleGraph B} {D : B → ℝ} {M : ℝ}
    {z : P → ℝ} {y : P → B → ℝ} {T : P → ℝ} {x : P → B → ℝ}
    (h : IsForm3UnboundedCardFeasible G D M z y T x) {p : P} (hz : z p = 0) (b : B) :
    y p b = 0 := by
  have hy0 : 0 ≤ y p b := (h.2.1 p b).nonneg
  have hle : y p b ≤ z p := h.2.2.2.2.1 p b
  linarith

/-- In any unbounded-cardinality flexible-length super-frame MILP feasible solution, any two beams
illuminated in the same pattern receive equal illumination duration (`x p b = x p b'`). -/
theorem IsForm3UnboundedCardFeasible.dwell_eq_of_eq_one {P B : Type*} [Fintype P]
    {G : SimpleGraph B} {D : B → ℝ} {M : ℝ}
    {z : P → ℝ} {y : P → B → ℝ} {T : P → ℝ} {x : P → B → ℝ}
    (h : IsForm3UnboundedCardFeasible G D M z y T x)
    {p : P} {b b' : B} (hb : y p b = 1) (hb' : y p b' = 1) :
    x p b = x p b' := by exact h.2.2.2.2.dwell_eq_of_eq_one hb hb'

/-- In any flexible-length super-frame LP-feasible solution, `flexSFObj z` is nonnegative. -/
theorem IsForm3LPFeasible.nonneg_flexSFObj {P B : Type*} [Fintype P]
    {G : SimpleGraph B} {D : B → ℝ} {M : ℝ}
    {z : P → ℝ} {y : P → B → ℝ} {T : P → ℝ} {x : P → B → ℝ}
    (h : IsForm3LPFeasible G D M z y T x) :
    0 ≤ flexSFObj z := by exact flexSFObj_nonneg fun p ↦ (h.1 p).1

/-- In any flexible-length super-frame LP-feasible solution, `y p b = 1` forces
`x p b = T p`. -/
theorem IsForm3LPFeasible.eq_dwell_of_eq_one {P B : Type*} [Fintype P]
    {G : SimpleGraph B} {D : B → ℝ} {M : ℝ}
    {z : P → ℝ} {y : P → B → ℝ} {T : P → ℝ} {x : P → B → ℝ}
    (h : IsForm3LPFeasible G D M z y T x) {p : P} {b : B} (hy : y p b = 1) :
    x p b = T p := by exact h.2.2.2.2.eq_dwell_of_eq_one hy

/-- In any flexible-length super-frame LP-feasible solution, `y p b = 1` and `y p b' = 1` imply
`x p b = x p b'`. -/
theorem IsForm3LPFeasible.dwell_eq_of_eq_one {P B : Type*} [Fintype P]
    {G : SimpleGraph B} {D : B → ℝ} {M : ℝ}
    {z : P → ℝ} {y : P → B → ℝ} {T : P → ℝ} {x : P → B → ℝ}
    (h : IsForm3LPFeasible G D M z y T x) {p : P} {b b' : B}
    (hb : y p b = 1) (hb' : y p b' = 1) :
    x p b = x p b' := by exact h.2.2.2.2.dwell_eq_of_eq_one hb hb'

/-- In any flexible-length super-frame LP-feasible solution, `y p b = 0` forces `x p b = 0`. -/
theorem IsForm3LPFeasible.eq_zero_of_eq_zero {P B : Type*} [Fintype P]
    {G : SimpleGraph B} {D : B → ℝ} {M : ℝ}
    {z : P → ℝ} {y : P → B → ℝ} {T : P → ℝ} {x : P → B → ℝ}
    (h : IsForm3LPFeasible G D M z y T x) {p : P} {b : B} (hy : y p b = 0) :
    x p b = 0 := by
  have hx0 : 0 ≤ x p b := h.2.2.2.1 p b
  have hxle : x p b ≤ D b * y p b := h.2.2.2.2.2.1 p b
  rw [hy, mul_zero] at hxle
  exact le_antisymm hxle hx0

/-- In any flexible-length super-frame LP-feasible solution, `z p = 0` forces `y p b = 0`. -/
theorem IsForm3LPFeasible.eq_zero_of_z_eq_zero {P B : Type*} [Fintype P]
    {G : SimpleGraph B} {D : B → ℝ} {M : ℝ}
    {z : P → ℝ} {y : P → B → ℝ} {T : P → ℝ} {x : P → B → ℝ}
    (h : IsForm3LPFeasible G D M z y T x) {p : P} (hz : z p = 0) (b : B) :
    y p b = 0 := by
  have hy0 : 0 ≤ y p b := (h.2.1 p b).1
  have hle : y p b ≤ z p := h.2.2.2.2.1 p b
  linarith

/-- Any beam demand admitting a flexible-length super-frame LP-feasible solution is
nonnegative. -/
theorem IsForm3LPFeasible.demand_nonneg {P B : Type*} [Fintype P]
    {G : SimpleGraph B} {D : B → ℝ} {M : ℝ}
    {z : P → ℝ} {y : P → B → ℝ} {T : P → ℝ} {x : P → B → ℝ}
    (h : IsForm3LPFeasible G D M z y T x) (b : B) :
    0 ≤ D b := by
  rw [← h.2.2.2.2.2.2.1 b]
  exact Finset.sum_nonneg fun p _ ↦ h.2.2.2.1 p b

/-- Set of objective values achieved by LP-feasible solutions to the flexible-length super-frame
problem. -/
def form3LPValues (P : Type*) {B : Type*} [Fintype P] (G : SimpleGraph B)
    (D : B → ℝ) (M : ℝ) : Set ℝ :=
  {v | ∃ (z : P → ℝ) (y : P → B → ℝ) (T : P → ℝ) (x : P → B → ℝ),
    IsForm3LPFeasible G D M z y T x ∧ v = flexSFObj z}

/-- Definitional equality for `form3LPValues`. -/
lemma form3LPValues_def (P : Type*) {B : Type*} [Fintype P] (G : SimpleGraph B)
    (D : B → ℝ) (M : ℝ) :
    form3LPValues P G D M =
      {v | ∃ (z : P → ℝ) (y : P → B → ℝ) (T : P → ℝ) (x : P → B → ℝ),
        IsForm3LPFeasible G D M z y T x ∧ v = flexSFObj z} := by rfl

/-- Membership characterization for `form3LPValues`. -/
@[simp, grind =]
lemma mem_form3LPValues_iff (P : Type*) {B : Type*} [Fintype P] (G : SimpleGraph B)
    (D : B → ℝ) (M : ℝ) (v : ℝ) :
    v ∈ form3LPValues P G D M ↔
      ∃ (z : P → ℝ) (y : P → B → ℝ) (T : P → ℝ) (x : P → B → ℝ),
        IsForm3LPFeasible G D M z y T x ∧ v = flexSFObj z := by rfl

/-- The objective value of any LP-feasible flexible-length super-frame solution lies in
`form3LPValues`. -/
theorem IsForm3LPFeasible.mem_form3LPValues {P B : Type*} [Fintype P]
    {G : SimpleGraph B} {D : B → ℝ} {M : ℝ}
    {z : P → ℝ} {y : P → B → ℝ} {T : P → ℝ} {x : P → B → ℝ}
    (h : IsForm3LPFeasible G D M z y T x) :
    flexSFObj z ∈ form3LPValues P G D M := by exact ⟨z, y, T, x, h, rfl⟩

/-- The objective value of any unbounded-cardinality MILP-feasible flexible-length super-frame
solution lies in `form3LPValues`. -/
theorem IsForm3UnboundedCardFeasible.flexSFObj_mem_form3LPValues {P B : Type*} [Fintype P]
    {G : SimpleGraph B} {D : B → ℝ} {M : ℝ}
    {z : P → ℝ} {y : P → B → ℝ} {T : P → ℝ} {x : P → B → ℝ}
    (h : IsForm3UnboundedCardFeasible G D M z y T x) :
    flexSFObj z ∈ form3LPValues P G D M :=
  h.isForm3LPFeasible.mem_form3LPValues

/-- Every value in `form3LPValues P G D M` is nonnegative. -/
theorem form3LPValues_nonneg {P B : Type*} [Fintype P] {G : SimpleGraph B}
    {D : B → ℝ} {M : ℝ} :
    ∀ v ∈ form3LPValues P G D M, 0 ≤ v := by
  rintro v ⟨z, y, T, x, h, rfl⟩
  exact h.nonneg_flexSFObj

/-- `form3LPValues P G D M` is bounded below by `0`. -/
theorem bddBelow_form3LPValues (P : Type*) {B : Type*} [Fintype P] (G : SimpleGraph B)
    (D : B → ℝ) (M : ℝ) :
    BddBelow (form3LPValues P G D M) :=
  ⟨0, form3LPValues_nonneg⟩

/-- Symmetry-elimination condition ordering consecutive pattern dwell times `T` nondecreasingly
across `Fin m`. -/
def IsMonotoneDwell {m : ℕ} (T : Fin m → ℝ) : Prop :=
  ∀ i : Fin (m - 1),
    T ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le m 1)⟩ ≤
      T ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩

/-- Definitional equality for `IsMonotoneDwell`. -/
lemma isMonotoneDwell_def {m : ℕ} (T : Fin m → ℝ) :
    IsMonotoneDwell T =
      (∀ i : Fin (m - 1),
        T ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le m 1)⟩ ≤
          T ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) := by rfl

/-- Simplification equivalence for `IsMonotoneDwell`. -/
@[simp, grind =]
lemma isMonotoneDwell_iff {m : ℕ} (T : Fin m → ℝ) :
    IsMonotoneDwell T ↔
      ∀ i : Fin (m - 1),
        T ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le m 1)⟩ ≤
          T ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ := by rfl

/-- On `Fin (n + 1)`, `IsMonotoneDwell T` agrees with `∀ i : Fin n, T i.castSucc ≤ T i.succ`. -/
theorem isMonotoneDwell_succ_iff {n : ℕ} (T : Fin (n + 1) → ℝ) :
    IsMonotoneDwell T ↔ ∀ i : Fin n, T i.castSucc ≤ T i.succ := by rfl

/-- `IsMonotoneDwell T` is equivalent to `Monotone T` on `Fin m`. -/
theorem isMonotoneDwell_iff_monotone {m : ℕ} (T : Fin m → ℝ) :
    IsMonotoneDwell T ↔ Monotone T := by
  cases m with
  | zero =>
    refine ⟨fun _ i ↦ Fin.elim0 i, fun _ i ↦ Fin.elim0 i⟩
  | succ n =>
    rw [isMonotoneDwell_succ_iff, Fin.monotone_iff_le_succ]

/-- Any dwell-time vector satisfying `IsMonotoneDwell` is monotone. -/
theorem IsMonotoneDwell.monotone {m : ℕ} {T : Fin m → ℝ} (h : IsMonotoneDwell T) :
    Monotone T :=
  (isMonotoneDwell_iff_monotone T).mp h

/-- Any constant dwell-time vector satisfies `IsMonotoneDwell`. -/
theorem isMonotoneDwell_const {m : ℕ} (c : ℝ) :
    IsMonotoneDwell (fun _ : Fin m ↦ c) :=
  (isMonotoneDwell_iff_monotone _).mpr monotone_const

end Papers.arxiv_2408_09068
