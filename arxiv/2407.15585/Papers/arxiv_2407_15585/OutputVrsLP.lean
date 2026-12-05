module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Koronakos, Jose H. Dula, and
   Dimitris K. Despotis, "Competing DEA procedures: analysis, testing, and comparisons",
   arXiv:2407.15585 (2024-07-22), https://arxiv.org/abs/2407.15585. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Geometry.Convex.PolyhedralFrame.Basic
public import PaperLib.Geometry.Convex.PolyhedralFrame.Separation

import PaperLib.Optimization.LinearProgramming.StrongDuality
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Output-Oriented VRS Envelopment LP and Deleted-Domain Variant

Formalization of the Output-Oriented Variable Returns to Scale (VRS) Envelopment Linear Program
and its Deleted-Domain variant from Table 1 (`\label{table:LPmodelsinKZCT19}`, lines 304–321) of
Koronakos, Dulá, and Despotis, *Competing DEA procedures: analysis, testing, and comparisons*
(`main.tex`, `arXiv:2407.15585`):

1. **Output-oriented VRS envelopment and deleted-domain LPs**: `DEA.IsOutputVrsFeasible` and
   `DEA.IsOutputVrsOptimal` for reference inputs `X : ι → (m₁ → K)`, reference outputs
   `Y : ι → (m₂ → K)`, and test unit `(x₀, y₀)`, together with self-feasibility
   (`DEA.isOutputVrsFeasible_self`).
2. **Free-disposability hull equivalence and LP attainment**: via the translated embedding
   `Sum.elim (-x) y : m₁ ⊕ m₂ → K`, `DEA.isOutputVrsFeasible_one_iff_mem_freeDisposabilityHull`
   and `DEA.mem_freeDisposabilityHull_of_one_le_isOutputVrsFeasible` characterize `φ = 1`
   feasibility as hull membership; `DEA.exists_isOutputVrsOptimal` establishes unconditional LP
   attainment whenever `0 ≤ y₀`, `y₀ ≠ 0`, and the LP is feasible;
   `DEA.isOutputVrsOptimal_one_le_iff` and `DEA.isOutputVrsOptimal_lt_one_iff` formalize the Step 3
   exterior test (`φ* < 1 ↔ ∉ vrs`).
3. **Domination and frontier placement (Steps 2 and 4)**:
   `DEA.mem_freeDisposabilityHull_sdiff_of_one_lt_isOutputVrsFeasible` and
   `DEA.notMem_extremePoints_of_one_lt_isOutputVrsFeasible` prove that any unit with `0 ≤ Y j₀`,
   `Y j₀ ≠ 0`, and feasible `φ > 1` lies in the deleted hull `vrs(range a \ {a j₀})` and is
   excluded from `extremePoints`. Over `ℝ`, `DEA.exists_one_lt_isOutputVrsFeasible_of_mem_interior`
   and `DEA.isOutputVrsOptimal_eq_one_imp_mem_frontier` show unconditionally (without needing
   strict positivity on every output coordinate) that `φ* = 1` forces `a j₀ ∈ frontier`.
4. **Concrete `Fin` DEA witnesses and sharpness counterexamples**: positive/negative feasibility
   and optimality witnesses, Step 3 exterior detection, Step 2 domination, a weakly efficient
   boundary point (`φ* = 1`, `∈ frontier`, `∉ extremePoints`), and a boundary witness showing
   `1 < φ*` does not imply interior membership.

## Main declarations

- `DEA.IsOutputVrsFeasible`, `DEA.isOutputVrsFeasible_def`, `DEA.isOutputVrsFeasible_iff`,
  `DEA.IsOutputVrsFeasible.nonneg`, `DEA.IsOutputVrsFeasible.sum_eq_one`,
  `DEA.IsOutputVrsFeasible.input_le`, `DEA.IsOutputVrsFeasible.output_ge`.
- `DEA.IsOutputVrsOptimal`, `DEA.isOutputVrsOptimal_def`, `DEA.isOutputVrsOptimal_iff`,
  `DEA.IsOutputVrsOptimal.isFeasible`, `DEA.IsOutputVrsOptimal.le_of_feasible`,
  `DEA.isOutputVrsFeasible_self`.
- `DEA.isOutputVrsFeasible_one_iff_mem_freeDisposabilityHull`,
  `DEA.mem_freeDisposabilityHull_of_one_le_isOutputVrsFeasible`,
  `DEA.exists_isOutputVrsOptimal`, `DEA.isOutputVrsOptimal_one_le_iff`,
  `DEA.isOutputVrsOptimal_lt_one_iff`.
- `DEA.mem_freeDisposabilityHull_sdiff_of_one_lt_isOutputVrsFeasible`,
  `DEA.notMem_extremePoints_of_one_lt_isOutputVrsFeasible`,
  `DEA.exists_one_lt_isOutputVrsFeasible_of_mem_interior`,
  `DEA.isOutputVrsOptimal_eq_one_imp_mem_frontier`.
- `DEA.exists_isOutputVrsFeasible_fin2`, `DEA.exists_not_isOutputVrsFeasible_fin2`,
  `DEA.exists_isOutputVrsOptimal_witness_fin2`, `DEA.exists_not_isOutputVrsOptimal_fin2`,
  `DEA.exists_step3_exterior_witness_fin2`, `DEA.exists_step2_dominated_witness_fin2`,
  `DEA.weaklyEfficient_zeroOutput_boundary_not_extreme_fin2`,
  `DEA.strictExpansion_boundary_not_interior_fin2`.

## Source correspondence

- `main.tex`:
  - `\label{eq:TranslatedDataPoint}` (lines 222–230): input-negated embedding `Sum.elim (-X) Y`.
  - `\label{table:LPmodelsinKZCT19}` (lines 304–321): Output-Oriented VRS Envelopment Form
    (Steps 2 and 4) and Deleted-Domain LP (Step 3) via `DEA.IsOutputVrsFeasible` and
    `DEA.IsOutputVrsOptimal`.
  - Steps 2–4 geometric properties (lines 287–296, 374–435):
    `DEA.isOutputVrsOptimal_lt_one_iff`,
    `DEA.mem_freeDisposabilityHull_sdiff_of_one_lt_isOutputVrsFeasible`,
    `DEA.notMem_extremePoints_of_one_lt_isOutputVrsFeasible`,
    `DEA.isOutputVrsOptimal_eq_one_imp_mem_frontier`.

## Formalization Notes

- In `main.tex` Table 1 (`\label{table:LPmodelsinKZCT19}`, line 313),
  the Step 3 deleted-domain LP displays `x_i` and `y_{jo}` for the evaluated unit outside `B^S`;
  both denote the same test unit `(x₀, y₀)` modeled explicitly as separate parameters in
  `DEA.IsOutputVrsFeasible`.
-/

@[expose] public section

namespace Papers.arxiv_2407_15585

open Set PaperLib
open scoped Matrix

namespace DEA

/-! ### 1. Output-Oriented VRS Envelopment LP Definitions and Self-Feasibility -/

section Definitions

variable {ι m₁ m₂ K : Type*} [Fintype ι] [Semiring K] [PartialOrder K]

/-- Feasibility for the output-oriented VRS envelopment LP (and deleted-domain LP) evaluating
test unit `(x₀, y₀)` against reference units `(X, Y)`: `lam ≥ 0`, `∑ j, lam j = 1`,
`∑ j, lam j * X j k ≤ x₀ k`, and `φ * y₀ r ≤ ∑ j, lam j * Y j r`. -/
def IsOutputVrsFeasible (X : ι → (m₁ → K)) (Y : ι → (m₂ → K))
    (x₀ : m₁ → K) (y₀ : m₂ → K) (lam : ι → K) (φ : K) : Prop :=
  (∀ j, 0 ≤ lam j) ∧ ∑ j, lam j = 1 ∧
    (∀ k, ∑ j, lam j * X j k ≤ x₀ k) ∧ (∀ r, φ * y₀ r ≤ ∑ j, lam j * Y j r)

lemma isOutputVrsFeasible_def (X : ι → (m₁ → K)) (Y : ι → (m₂ → K))
    (x₀ : m₁ → K) (y₀ : m₂ → K) (lam : ι → K) (φ : K) :
    IsOutputVrsFeasible X Y x₀ y₀ lam φ =
      ((∀ j, 0 ≤ lam j) ∧ ∑ j, lam j = 1 ∧
        (∀ k, ∑ j, lam j * X j k ≤ x₀ k) ∧ (∀ r, φ * y₀ r ≤ ∑ j, lam j * Y j r)) := rfl

variable {X : ι → (m₁ → K)} {Y : ι → (m₂ → K)} {x₀ : m₁ → K} {y₀ : m₂ → K}
  {lam : ι → K} {φ : K}

@[simp, grind =] lemma isOutputVrsFeasible_iff :
    IsOutputVrsFeasible X Y x₀ y₀ lam φ ↔
      (∀ j, 0 ≤ lam j) ∧ ∑ j, lam j = 1 ∧
        (∀ k, ∑ j, lam j * X j k ≤ x₀ k) ∧ (∀ r, φ * y₀ r ≤ ∑ j, lam j * Y j r) := Iff.rfl

/-- Every multiplier coordinate `lam j` of a feasible output-VRS solution is nonnegative. -/
lemma IsOutputVrsFeasible.nonneg (h : IsOutputVrsFeasible X Y x₀ y₀ lam φ) (j : ι) : 0 ≤ lam j :=
  h.1 j

/-- The multipliers of a feasible output-VRS solution sum to `1`. -/
lemma IsOutputVrsFeasible.sum_eq_one (h : IsOutputVrsFeasible X Y x₀ y₀ lam φ) :
    ∑ j, lam j = 1 := h.2.1

/-- Input domination constraint `∑ j, lam j * X j k ≤ x₀ k` of a feasible output-VRS solution. -/
lemma IsOutputVrsFeasible.input_le (h : IsOutputVrsFeasible X Y x₀ y₀ lam φ) (k : m₁) :
    ∑ j, lam j * X j k ≤ x₀ k := h.2.2.1 k

/-- Output expansion constraint `φ * y₀ r ≤ ∑ j, lam j * Y j r` of a feasible output-VRS
solution. -/
lemma IsOutputVrsFeasible.output_ge (h : IsOutputVrsFeasible X Y x₀ y₀ lam φ) (r : m₂) :
    φ * y₀ r ≤ ∑ j, lam j * Y j r := h.2.2.2 r

/-- Optimality for the output-oriented VRS envelopment LP: `(lam, φ)` is feasible and maximizes
the radial output expansion factor `φ`. -/
def IsOutputVrsOptimal (X : ι → (m₁ → K)) (Y : ι → (m₂ → K))
    (x₀ : m₁ → K) (y₀ : m₂ → K) (lam : ι → K) (φ : K) : Prop :=
  IsOutputVrsFeasible X Y x₀ y₀ lam φ ∧
    ∀ lam' φ', IsOutputVrsFeasible X Y x₀ y₀ lam' φ' → φ' ≤ φ

lemma isOutputVrsOptimal_def (X : ι → (m₁ → K)) (Y : ι → (m₂ → K))
    (x₀ : m₁ → K) (y₀ : m₂ → K) (lam : ι → K) (φ : K) :
    IsOutputVrsOptimal X Y x₀ y₀ lam φ =
      (IsOutputVrsFeasible X Y x₀ y₀ lam φ ∧
        ∀ lam' φ', IsOutputVrsFeasible X Y x₀ y₀ lam' φ' → φ' ≤ φ) := rfl

@[simp, grind =] lemma isOutputVrsOptimal_iff :
    IsOutputVrsOptimal X Y x₀ y₀ lam φ ↔
      IsOutputVrsFeasible X Y x₀ y₀ lam φ ∧
        ∀ lam' φ', IsOutputVrsFeasible X Y x₀ y₀ lam' φ' → φ' ≤ φ := Iff.rfl

/-- An optimal output-VRS solution is feasible. -/
lemma IsOutputVrsOptimal.isFeasible (h : IsOutputVrsOptimal X Y x₀ y₀ lam φ) :
    IsOutputVrsFeasible X Y x₀ y₀ lam φ := h.1

/-- An optimal output-VRS expansion factor `φ` bounds every feasible expansion factor `φ'`. -/
lemma IsOutputVrsOptimal.le_of_feasible (h : IsOutputVrsOptimal X Y x₀ y₀ lam φ)
    {lam' : ι → K} {φ' : K} (h' : IsOutputVrsFeasible X Y x₀ y₀ lam' φ') : φ' ≤ φ :=
  h.2 lam' φ' h'

end Definitions

section SelfFeasibility

/-- Any reference unit `j₀ : ι` is feasible for itself with unit weight `Pi.single j₀ 1` and
expansion factor `1`. -/
theorem isOutputVrsFeasible_self {ι m₁ m₂ K : Type*} [Fintype ι] [DecidableEq ι]
    [Semiring K] [PartialOrder K] [ZeroLEOneClass K]
    (X : ι → (m₁ → K)) (Y : ι → (m₂ → K)) (j₀ : ι) :
    IsOutputVrsFeasible X Y (X j₀) (Y j₀) (Pi.single j₀ 1) 1 :=
  ⟨fun j ↦ by by_cases hj : j = j₀ <;> simp [hj], by simp,
    fun k ↦ by simp [Pi.single_apply], fun r ↦ by simp [Pi.single_apply]⟩

end SelfFeasibility

/-! ### 2. Deleted-Domain & Full-Hull Membership, Attainment, and Exterior Test -/

section HullMembership

variable {ι m₁ m₂ K : Type*} [Fintype ι] [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Membership of the input-negated test vector `Sum.elim (-x₀) y₀` in the VRS
free-disposability hull generated by `j ↦ Sum.elim (-(X j)) (Y j)` is equivalent to feasibility
of `(x₀, y₀)` at expansion factor `φ = 1` in the output-oriented VRS LP. -/
theorem isOutputVrsFeasible_one_iff_mem_freeDisposabilityHull
    (X : ι → (m₁ → K)) (Y : ι → (m₂ → K)) (x₀ : m₁ → K) (y₀ : m₂ → K) :
    Sum.elim (-x₀) y₀ ∈
        Convex.freeDisposabilityHull K (Set.range fun j ↦ Sum.elim (-(X j)) (Y j)) ↔
      ∃ lam, IsOutputVrsFeasible X Y x₀ y₀ lam 1 := by
  rw [Convex.mem_freeDisposabilityHull_range_iff_exists_zero]
  refine exists_congr fun lam ↦ ?_
  rw [Convex.isSlackSepPrimalFeasible_iff, isOutputVrsFeasible_iff]
  constructor
  · rintro ⟨hnn, -, hsum, hle⟩
    refine ⟨hnn, hsum, fun k ↦ ?_, fun r ↦ ?_⟩
    · have hk := hle (.inl k)
      simp only [Sum.elim_inl, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, add_zero] at hk
      exact neg_le_neg_iff.mp hk
    · simpa only [Sum.elim_inr, add_zero, one_mul] using hle (.inr r)
  · rintro ⟨hnn, hsum, hin, hout⟩
    refine ⟨hnn, le_rfl, hsum, ?_⟩
    rintro (k | r)
    · simp only [Sum.elim_inl, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, add_zero]
      exact neg_le_neg (hin k)
    · simpa only [Sum.elim_inr, add_zero, one_mul] using hout r

/-- Any feasible output-VRS solution with `1 ≤ φ` for nonnegative output `0 ≤ y₀` certifies
membership of `Sum.elim (-x₀) y₀` in the VRS free-disposability hull generated by `(X, Y)`. -/
theorem mem_freeDisposabilityHull_of_one_le_isOutputVrsFeasible
    {X : ι → (m₁ → K)} {Y : ι → (m₂ → K)} {x₀ : m₁ → K} {y₀ : m₂ → K}
    {lam : ι → K} {φ : K} (hy₀ : 0 ≤ y₀) (hφ : 1 ≤ φ)
    (hfeas : IsOutputVrsFeasible X Y x₀ y₀ lam φ) :
    Sum.elim (-x₀) y₀ ∈
      Convex.freeDisposabilityHull K (Set.range fun j ↦ Sum.elim (-(X j)) (Y j)) := by
  rw [isOutputVrsFeasible_one_iff_mem_freeDisposabilityHull]
  refine ⟨lam, hfeas.nonneg, hfeas.sum_eq_one, hfeas.input_le, fun r ↦ ?_⟩
  calc
    1 * y₀ r ≤ φ * y₀ r := mul_le_mul_of_nonneg_right hφ (hy₀ r)
    _ ≤ ∑ j, lam j * Y j r := hfeas.output_ge r

end HullMembership

section OutputVrsLPTranslation

private noncomputable def outputVrsMat {ι m₁ m₂ K : Type*} [Ring K]
    (X : ι → (m₁ → K)) (Y : ι → (m₂ → K)) (y₀ : m₂ → K) :
    Matrix (Unit ⊕ Unit ⊕ m₁ ⊕ m₂) (ι ⊕ Unit ⊕ Unit) K :=
  Matrix.of fun row col ↦ match row, col with
    | .inl (), .inl _ => 1 | .inl (), .inr _ => 0
    | .inr (.inl ()), .inl _ => -1 | .inr (.inl ()), .inr _ => 0
    | .inr (.inr (.inl k)), .inl j => -X j k | .inr (.inr (.inl _)), .inr _ => 0
    | .inr (.inr (.inr r)), .inl j => Y j r
    | .inr (.inr (.inr r)), .inr (.inl ()) => -y₀ r
    | .inr (.inr (.inr r)), .inr (.inr ()) => y₀ r

private def outputVrsRhs {m₁ m₂ K : Type*} [Ring K] (x₀ : m₁ → K) :
    Unit ⊕ Unit ⊕ m₁ ⊕ m₂ → K
  | .inl () => 1 | .inr (.inl ()) => -1 | .inr (.inr (.inl k)) => -x₀ k | .inr (.inr (.inr _)) => 0

private def outputVrsCost {ι K : Type*} [Ring K] : ι ⊕ Unit ⊕ Unit → K
  | .inl _ => 0 | .inr (.inl ()) => -1 | .inr (.inr ()) => 1

private lemma max_sub_max_neg {K : Type*} [Ring K] [LinearOrder K] [IsOrderedAddMonoid K]
    (φ : K) : max φ 0 - max (-φ) 0 = φ := by
  rcases le_or_gt 0 φ with h0 | h0
  · simp [h0, neg_nonpos.mpr h0]
  · simp [max_eq_right h0.le, max_eq_left (neg_nonneg.mpr h0.le)]

private lemma outputVrsCost_dotProduct {ι K : Type*} [Fintype ι] [CommRing K]
    (z : ι ⊕ Unit ⊕ Unit → K) :
    outputVrsCost ⬝ᵥ z = -(z (.inr (.inl ())) - z (.inr (.inr ()))) := by
  simp only [outputVrsCost, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, zero_mul,
    Finset.sum_const_zero, neg_mul, one_mul, zero_add]
  ring

private lemma isIneqPrimalFeasible_outputVrs_iff {ι m₁ m₂ K : Type*} [Fintype ι]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {X : ι → (m₁ → K)} {Y : ι → (m₂ → K)} {x₀ : m₁ → K} {y₀ : m₂ → K}
    {z : ι ⊕ Unit ⊕ Unit → K} :
    LinearProgramming.IsIneqPrimalFeasible (outputVrsMat X Y y₀) (outputVrsRhs x₀) z ↔
      (∀ col, 0 ≤ z col) ∧
        IsOutputVrsFeasible X Y x₀ y₀ (fun j ↦ z (.inl j))
          (z (.inr (.inl ())) - z (.inr (.inr ()))) := by
  rw [LinearProgramming.isIneqPrimalFeasible_def, isOutputVrsFeasible_iff]
  have hrow1 : (outputVrsMat X Y y₀ *ᵥ z) (.inl ()) = ∑ j, z (.inl j) := by
    simp [outputVrsMat, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have hrow2 : (outputVrsMat X Y y₀ *ᵥ z) (.inr (.inl ())) = -∑ j, z (.inl j) := by
    simp [outputVrsMat, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Finset.sum_neg_distrib]
  have hrow_in (k : m₁) :
      (outputVrsMat X Y y₀ *ᵥ z) (.inr (.inr (.inl k))) = -∑ j, z (.inl j) * X j k := by
    simp [outputVrsMat, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Finset.sum_neg_distrib,
      mul_comm]
  have hrow_out (r : m₂) :
      (outputVrsMat X Y y₀ *ᵥ z) (.inr (.inr (.inr r))) =
        (∑ j, z (.inl j) * Y j r) - (z (.inr (.inl ())) - z (.inr (.inr ()))) * y₀ r := by
    simp only [outputVrsMat, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
      Fintype.sum_unique, neg_mul]
    have hcomm : ∑ j, Y j r * z (.inl j) = ∑ j, z (.inl j) * Y j r :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    linarith
  constructor
  · rintro ⟨hle, hnn⟩
    refine ⟨hnn, fun j ↦ hnn (.inl j), le_antisymm ?_ ?_, fun k ↦ ?_, fun r ↦ ?_⟩
    · have h := hle (.inr (.inl ())); simp only [outputVrsRhs, hrow2] at h
      exact neg_le_neg_iff.mp h
    · simpa [outputVrsRhs, hrow1] using hle (.inl ())
    · have h := hle (.inr (.inr (.inl k))); simp only [outputVrsRhs, hrow_in] at h
      exact neg_le_neg_iff.mp h
    · have h := hle (.inr (.inr (.inr r))); simp only [outputVrsRhs, hrow_out] at h
      exact sub_nonneg.mp h
  · rintro ⟨hnn, -, hsum, hin, hout⟩
    refine ⟨?_, hnn⟩
    rintro (u | (u | (k | r)))
    · rw [show u = () from rfl, hrow1]; exact hsum.ge
    · rw [show u = () from rfl, hrow2, outputVrsRhs, hsum]
    · rw [hrow_in, outputVrsRhs]; exact neg_le_neg (hin k)
    · rw [hrow_out, outputVrsRhs]; exact sub_nonneg.mpr (hout r)

private lemma isIneqPrimalFeasible_of_isOutputVrsFeasible {ι m₁ m₂ K : Type*} [Fintype ι]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {X : ι → (m₁ → K)} {Y : ι → (m₂ → K)} {x₀ : m₁ → K} {y₀ : m₂ → K}
    {lam : ι → K} {φ : K} (hfeas : IsOutputVrsFeasible X Y x₀ y₀ lam φ) :
    LinearProgramming.IsIneqPrimalFeasible (outputVrsMat X Y y₀) (outputVrsRhs x₀)
      (Sum.elim lam (Sum.elim (fun _ ↦ max φ 0) (fun _ ↦ max (-φ) 0))) :=
  isIneqPrimalFeasible_outputVrs_iff.mpr
    ⟨fun col ↦ by rcases col with j | (u | u); exacts [hfeas.nonneg j, le_max_right _ _,
      le_max_right _ _], by simpa [max_sub_max_neg] using hfeas⟩

end OutputVrsLPTranslation

section HullMembership

variable {ι m₁ m₂ K : Type*} [Fintype ι] [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **LP Attainment for Output-Oriented VRS Envelopment**: whenever `m₁` and `m₂` are finite,
`0 ≤ y₀`, `y₀ ≠ 0`, and the output-VRS LP is feasible for `(x₀, y₀)`, there exists an optimal
pair `(lam*, φ*)`. -/
theorem exists_isOutputVrsOptimal [Finite m₁] [Finite m₂]
    {X : ι → (m₁ → K)} {Y : ι → (m₂ → K)} {x₀ : m₁ → K} {y₀ : m₂ → K}
    (hy₀ : 0 ≤ y₀) (hy₀_ne : y₀ ≠ 0)
    (hfeas : ∃ lam φ, IsOutputVrsFeasible X Y x₀ y₀ lam φ) :
    ∃ lam φ, IsOutputVrsOptimal X Y x₀ y₀ lam φ := by
  let _ := Fintype.ofFinite m₁
  let _ := Fintype.ofFinite m₂
  obtain ⟨lam₀, φ₀, hfeas₀⟩ := hfeas
  obtain ⟨r₀, hr₀_ne⟩ := Function.ne_iff.mp hy₀_ne
  have hr₀ : 0 < y₀ r₀ := (hy₀ r₀).lt_of_ne' hr₀_ne
  let M : K := ∑ j : ι, max (Y j r₀) 0
  have hP : ∃ z : ι ⊕ Unit ⊕ Unit → K,
      LinearProgramming.IsIneqPrimalFeasible (outputVrsMat X Y y₀) (outputVrsRhs x₀) z :=
    ⟨_, isIneqPrimalFeasible_of_isOutputVrsFeasible hfeas₀⟩
  have hbound : ∀ (lam : ι → K) (φ : K),
      IsOutputVrsFeasible X Y x₀ y₀ lam φ → φ ≤ M / y₀ r₀ := fun lam φ h ↦ by
    have hlam_le (j : ι) : lam j ≤ 1 :=
      (Finset.single_le_sum (fun i _ ↦ h.nonneg i) (Finset.mem_univ j)).trans_eq h.sum_eq_one
    have hsum_le : ∑ j, lam j * Y j r₀ ≤ M := Finset.sum_le_sum fun j _ ↦
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (h.nonneg j)).trans
        ((mul_le_mul_of_nonneg_right (hlam_le j) (le_max_right _ _)).trans_eq (one_mul _))
    exact (le_div_iff₀ hr₀).mpr ((h.output_ge r₀).trans hsum_le)
  have hbdd : BddBelow ((outputVrsCost ⬝ᵥ ·) ''
      {z : ι ⊕ Unit ⊕ Unit → K |
        LinearProgramming.IsIneqPrimalFeasible (outputVrsMat X Y y₀) (outputVrsRhs x₀) z}) :=
    ⟨-(M / y₀ r₀), fun _ ⟨z, hz, hEq⟩ ↦ hEq ▸ by
      dsimp only; rw [outputVrsCost_dotProduct]
      exact neg_le_neg (hbound _ _ (isIneqPrimalFeasible_outputVrs_iff.mp hz).2)⟩
  obtain ⟨z, _, hz_opt, -, -⟩ :=
    LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_bddBelow hP hbdd
  refine ⟨fun j ↦ z (.inl j), z (.inr (.inl ())) - z (.inr (.inr ())),
    (isIneqPrimalFeasible_outputVrs_iff.mp hz_opt.isIneqPrimalFeasible).2,
    fun lam' φ' hfeas' ↦ ?_⟩
  have hle := hz_opt.le_dotProduct (isIneqPrimalFeasible_of_isOutputVrsFeasible hfeas')
  rw [outputVrsCost_dotProduct, outputVrsCost_dotProduct] at hle
  simp only [Sum.elim_inl, Sum.elim_inr, max_sub_max_neg] at hle
  exact neg_le_neg_iff.mp hle

/-- At an optimal output-VRS solution `(lam, φ)` for nonnegative output `0 ≤ y₀`, `1 ≤ φ` holds
if and only if `Sum.elim (-x₀) y₀` lies in the VRS free-disposability hull generated by
`(X, Y)`. -/
theorem isOutputVrsOptimal_one_le_iff
    {X : ι → (m₁ → K)} {Y : ι → (m₂ → K)} {x₀ : m₁ → K} {y₀ : m₂ → K}
    {lam : ι → K} {φ : K} (hy₀ : 0 ≤ y₀) (hopt : IsOutputVrsOptimal X Y x₀ y₀ lam φ) :
    1 ≤ φ ↔
      Sum.elim (-x₀) y₀ ∈
        Convex.freeDisposabilityHull K (Set.range fun j ↦ Sum.elim (-(X j)) (Y j)) :=
  ⟨fun h1 ↦ mem_freeDisposabilityHull_of_one_le_isOutputVrsFeasible hy₀ h1 hopt.isFeasible,
    fun hmem ↦ hopt.le_of_feasible
      ((isOutputVrsFeasible_one_iff_mem_freeDisposabilityHull X Y x₀ y₀).mp hmem).choose_spec⟩

/-- **Exterior Test (Table 1 Step 3)**: at an optimal output-VRS solution `(lam, φ)` for
nonnegative output `0 ≤ y₀`, `φ < 1` holds if and only if `Sum.elim (-x₀) y₀` is strictly
exterior to the VRS free-disposability hull generated by `(X, Y)`. -/
theorem isOutputVrsOptimal_lt_one_iff
    {X : ι → (m₁ → K)} {Y : ι → (m₂ → K)} {x₀ : m₁ → K} {y₀ : m₂ → K}
    {lam : ι → K} {φ : K} (hy₀ : 0 ≤ y₀) (hopt : IsOutputVrsOptimal X Y x₀ y₀ lam φ) :
    φ < 1 ↔
      Sum.elim (-x₀) y₀ ∉
        Convex.freeDisposabilityHull K (Set.range fun j ↦ Sum.elim (-(X j)) (Y j)) := by
  rw [← not_le, isOutputVrsOptimal_one_le_iff hy₀ hopt]

end HullMembership

/-! ### 3. Step 2 & Step 4 Domination and Boundary Equivalence -/

section DominationAndBoundary

variable {ι m₁ m₂ K : Type*} [Fintype ι] [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Step 2 & Step 4 Domination**: if unit `j₀` has nonnegative, nonzero output `Y j₀` and
admits a feasible output-VRS solution `(lam, φ)` against `(X, Y)` with `1 < φ`, then
`Sum.elim (-(X j₀)) (Y j₀)` lies in the free-disposability hull of the deleted generating set
`(Set.range fun j ↦ Sum.elim (-(X j)) (Y j)) \ {Sum.elim (-(X j₀)) (Y j₀)}`. -/
theorem mem_freeDisposabilityHull_sdiff_of_one_lt_isOutputVrsFeasible
    {X : ι → (m₁ → K)} {Y : ι → (m₂ → K)} {j₀ : ι} {lam : ι → K} {φ : K}
    (hy₀ : 0 ≤ Y j₀) (hy₀_ne : Y j₀ ≠ 0)
    (hfeas : IsOutputVrsFeasible X Y (X j₀) (Y j₀) lam φ) (hφ : 1 < φ) :
    Sum.elim (-(X j₀)) (Y j₀) ∈
      Convex.freeDisposabilityHull K
        ((Set.range fun j ↦ Sum.elim (-(X j)) (Y j)) \ {Sum.elim (-(X j₀)) (Y j₀)}) := by
  classical
  let a : ι → (m₁ ⊕ m₂ → K) := fun j ↦ Sum.elim (-(X j)) (Y j)
  change a j₀ ∈ Convex.freeDisposabilityHull K ((Set.range a) \ {a j₀})
  let T : Finset ι := Finset.univ.filter (fun j ↦ a j ≠ a j₀)
  let c : K := ∑ j ∈ Finset.univ with a j = a j₀, lam j
  have hsplit_sum : c + ∑ j ∈ T, lam j = 1 := by
    have h := Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ a j = a j₀) lam
    simpa [c, T, hfeas.sum_eq_one] using h
  have hsplit_fn : ∀ (f : ι → K), (∀ j, a j = a j₀ → f j = f j₀) →
      ∑ j, lam j * f j = c * f j₀ + ∑ j ∈ T, lam j * f j := fun f hf ↦ by
    have hsp := Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ a j = a j₀)
      (fun j ↦ lam j * f j)
    have h1 : ∑ j ∈ Finset.univ with a j = a j₀, lam j * f j = c * f j₀ := by
      rw [show c = ∑ j ∈ Finset.univ with a j = a j₀, lam j from rfl, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j hj ↦ by rw [hf j (Finset.mem_filter.mp hj).2]
    rw [← hsp, h1]
  have hc_lt : c < 1 := by
    by_contra hge
    have hT_nn : 0 ≤ ∑ j ∈ T, lam j := Finset.sum_nonneg fun j _ ↦ hfeas.nonneg j
    have hc1 : c = 1 := le_antisymm (by linarith) (not_lt.mp hge)
    have hT0 : ∑ j ∈ T, lam j = 0 := by linarith
    have hlam0 : ∀ j ∈ T, lam j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hfeas.nonneg j).mp hT0
    obtain ⟨r₀, hr₀_ne⟩ := Function.ne_iff.mp hy₀_ne
    have hr₀ : 0 < Y j₀ r₀ := (hy₀ r₀).lt_of_ne' hr₀_ne
    have hsum_Y : ∑ j, lam j * Y j r₀ = Y j₀ r₀ := by
      rw [hsplit_fn (fun j ↦ Y j r₀) fun j haj ↦ by simpa [a] using congrFun haj (.inr r₀)]
      have h2 : ∑ j ∈ T, lam j * Y j r₀ = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by rw [hlam0 j hj, zero_mul]
      rw [h2, hc1, one_mul, add_zero]
    have hge_Y := hfeas.output_ge r₀; rw [hsum_Y] at hge_Y
    have hlt_Y : Y j₀ r₀ < φ * Y j₀ r₀ := by simpa using mul_lt_mul_of_pos_right hφ hr₀
    linarith
  have h1c_pos : 0 < 1 - c := sub_pos.mpr hc_lt
  let mu : ι → K := fun j ↦ lam j / (1 - c)
  have hmu_nn : ∀ j ∈ T, 0 ≤ mu j := fun j _ ↦ div_nonneg (hfeas.nonneg j) h1c_pos.le
  have hmu_sum : ∑ j ∈ T, mu j = 1 := by
    simp only [mu, ← Finset.sum_div]
    rw [show ∑ j ∈ T, lam j = 1 - c by linarith, div_self h1c_pos.ne']
  have hcm_mem : T.centerMass mu a ∈ convexHull K ((Set.range a) \ {a j₀}) :=
    Finset.centerMass_mem_convexHull _ hmu_nn (by rw [hmu_sum]; exact zero_lt_one)
      fun j hj ↦ ⟨Set.mem_range_self j, (Finset.mem_filter.mp hj).2⟩
  refine Convex.mem_freeDisposabilityHull_iff.mpr ⟨T.centerMass mu a, hcm_mem, ?_⟩
  rw [T.centerMass_eq_of_sum_1 a hmu_sum]
  rintro (k | r)
  · simp only [a, Sum.elim_inl, Finset.sum_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul,
      mul_neg, Finset.sum_neg_distrib, neg_le_neg_iff]
    have hin := hfeas.input_le k
    rw [hsplit_fn (fun j ↦ X j k) fun j haj ↦
      neg_inj.mp (by simpa [a] using congrFun haj (.inl k))] at hin
    have hdiv : ∑ j ∈ T, mu j * X j k = (∑ j ∈ T, lam j * X j k) / (1 - c) := by
      simp only [mu, div_mul_eq_mul_div, ← Finset.sum_div]
    exact hdiv ▸ (div_le_iff₀ h1c_pos).mpr (by linarith)
  · simp only [a, Sum.elim_inr, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hge_r : Y j₀ r ≤ ∑ j, lam j * Y j r :=
      (le_mul_of_one_le_left (hy₀ r) hφ.le).trans (hfeas.output_ge r)
    rw [hsplit_fn (fun j ↦ Y j r) fun j haj ↦ by simpa [a] using congrFun haj (.inr r)] at hge_r
    have hdiv : ∑ j ∈ T, mu j * Y j r = (∑ j ∈ T, lam j * Y j r) / (1 - c) := by
      simp only [mu, div_mul_eq_mul_div, ← Finset.sum_div]
    exact hdiv ▸ (le_div_iff₀ h1c_pos).mpr (by linarith)

/-- Any unit `j₀` with nonnegative, nonzero output `Y j₀` and feasible output-VRS expansion
`1 < φ` is excluded from `extremePoints` of the VRS free-disposability hull. -/
theorem notMem_extremePoints_of_one_lt_isOutputVrsFeasible
    {X : ι → (m₁ → K)} {Y : ι → (m₂ → K)} {j₀ : ι} {lam : ι → K} {φ : K}
    (hy₀ : 0 ≤ Y j₀) (hy₀_ne : Y j₀ ≠ 0)
    (hfeas : IsOutputVrsFeasible X Y (X j₀) (Y j₀) lam φ) (hφ : 1 < φ) :
    Sum.elim (-(X j₀)) (Y j₀) ∉
      extremePoints K
        (Convex.freeDisposabilityHull K (Set.range fun j ↦ Sum.elim (-(X j)) (Y j))) := by
  rw [Convex.mem_extremePoints_freeDisposabilityHull_iff]
  exact fun h ↦ h.2 (mem_freeDisposabilityHull_sdiff_of_one_lt_isOutputVrsFeasible
    hy₀ hy₀_ne hfeas hφ)

end DominationAndBoundary

section RealFrontier

variable {ι m₁ m₂ : Type*} [Fintype ι]

/-- Over `ℝ`, if `Sum.elim (-(X j₀)) (Y j₀)` lies in the topological interior of the VRS
free-disposability hull generated by `(X, Y)`, then `(X j₀, Y j₀)` admits a feasible output-VRS
solution `(lam, φ)` with `1 < φ` (unconditionally, with no positivity assumption on `Y j₀`). -/
theorem exists_one_lt_isOutputVrsFeasible_of_mem_interior
    {X : ι → (m₁ → ℝ)} {Y : ι → (m₂ → ℝ)} {j₀ : ι}
    (hint : Sum.elim (-(X j₀)) (Y j₀) ∈
      interior (Convex.freeDisposabilityHull ℝ
        (Set.range fun j ↦ Sum.elim (-(X j)) (Y j)))) :
    ∃ lam φ, IsOutputVrsFeasible X Y (X j₀) (Y j₀) lam φ ∧ 1 < φ := by
  let γ : ℝ → (m₁ ⊕ m₂ → ℝ) := fun t ↦ Sum.elim (-(X j₀)) ((1 + t) • Y j₀)
  have hcont : Continuous γ := continuous_pi fun z ↦ match z with
    | .inl _ => continuous_const
    | .inr _ => (continuous_const.add continuous_id).mul continuous_const
  have hnhds : Convex.freeDisposabilityHull ℝ
      (Set.range fun j ↦ Sum.elim (-(X j)) (Y j)) ∈ nhds (γ 0) := by
    rw [show γ 0 = Sum.elim (-(X j₀)) (Y j₀) by ext (k | r) <;> simp [γ]]
    exact mem_interior_iff_mem_nhds.mp hint
  have hev := hcont.continuousAt.tendsto.eventually hnhds
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ_pos, hδ⟩ := hev
  have ht_pos : 0 < δ / 2 := half_pos hδ_pos
  have ht_mem : γ (δ / 2) ∈ Convex.freeDisposabilityHull ℝ
      (Set.range fun j ↦ Sum.elim (-(X j)) (Y j)) :=
    hδ (by rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]; exact half_lt_self hδ_pos)
  obtain ⟨lam, hfeas⟩ := (isOutputVrsFeasible_one_iff_mem_freeDisposabilityHull X Y (X j₀)
    ((1 + δ / 2) • Y j₀)).mp ht_mem
  exact ⟨lam, 1 + δ / 2, ⟨hfeas.nonneg, hfeas.sum_eq_one, hfeas.input_le,
    fun r ↦ by simpa using hfeas.output_ge r⟩, lt_add_of_pos_right 1 ht_pos⟩

/-- Over `ℝ`, if unit `j₀` attains optimal output-VRS expansion `φ* = 1`, then
`Sum.elim (-(X j₀)) (Y j₀)` lies on the topological frontier of the VRS free-disposability hull
generated by `(X, Y)`. -/
theorem isOutputVrsOptimal_eq_one_imp_mem_frontier
    {X : ι → (m₁ → ℝ)} {Y : ι → (m₂ → ℝ)} {j₀ : ι} {lam : ι → ℝ}
    (hopt : IsOutputVrsOptimal X Y (X j₀) (Y j₀) lam 1) :
    Sum.elim (-(X j₀)) (Y j₀) ∈
      frontier (Convex.freeDisposabilityHull ℝ
        (Set.range fun j ↦ Sum.elim (-(X j)) (Y j))) := by
  refine ⟨subset_closure (Convex.mem_freeDisposabilityHull_of_mem (Set.mem_range_self j₀)),
    fun hint ↦ ?_⟩
  obtain ⟨_, φ, hfeas, hgt⟩ := exists_one_lt_isOutputVrsFeasible_of_mem_interior hint
  exact hgt.not_ge (hopt.le_of_feasible hfeas)

end RealFrontier

/-! ### 4. Concrete `Fin` DEA Witnesses and Boundary Sharpness -/

section Witnesses

/-- Positive `Fin` witness for `IsOutputVrsFeasible` with `lam = ![0.5, 0.5]` and `φ = 1.5`. -/
theorem exists_isOutputVrsFeasible_fin2 :
    let X : Fin 2 → (Fin 1 → ℝ) := ![ ![1], ![3] ]
    let Y : Fin 2 → (Fin 1 → ℝ) := ![ ![2], ![4] ]
    ∃ lam : Fin 2 → ℝ, ∃ φ : ℝ, IsOutputVrsFeasible X Y ![2] ![2] lam φ ∧ 1 < φ :=
  ⟨![(0.5 : ℝ), 0.5], 1.5, ⟨fun j ↦ by fin_cases j <;> norm_num,
    by norm_num [Fin.sum_univ_two], fun k ↦ by fin_cases k; norm_num [Fin.sum_univ_two],
    fun r ↦ by fin_cases r; norm_num [Fin.sum_univ_two]⟩, by norm_num⟩

/-- Negative `Fin` witness for `IsOutputVrsFeasible`: `φ = 2` is infeasible when both reference
units produce at most `1` output. -/
theorem exists_not_isOutputVrsFeasible_fin2 :
    let X : Fin 2 → (Fin 1 → ℝ) := ![ ![1], ![2] ]
    let Y : Fin 2 → (Fin 1 → ℝ) := ![ ![1], ![1] ]
    ∀ lam : Fin 2 → ℝ, ¬ IsOutputVrsFeasible X Y ![1] ![1] lam 2 := by
  intro X Y lam hfeas
  have h1 := hfeas.output_ge 0
  have hsum : ∑ j : Fin 2, lam j * Y j 0 = 1 := by
    simpa [Y, Fin.sum_univ_two] using hfeas.sum_eq_one
  simp only [Matrix.cons_val_zero, mul_one] at h1; linarith

/-- Positive `Fin` witness for `IsOutputVrsOptimal`: `(Pi.single 0 1, 1)` is optimal for DMU `0`. -/
theorem exists_isOutputVrsOptimal_witness_fin2 :
    let X : Fin 2 → (Fin 1 → ℝ) := ![ ![1], ![2] ]
    let Y : Fin 2 → (Fin 1 → ℝ) := ![ ![1], ![1] ]
    IsOutputVrsOptimal X Y (X 0) (Y 0) (Pi.single 0 1) 1 := by
  refine ⟨isOutputVrsFeasible_self _ _ 0, fun lam' φ' hfeas' ↦ ?_⟩
  have h1 := hfeas'.output_ge 0
  have hsum : ∑ j : Fin 2, lam' j * ![ ![1], ![1] ] j 0 = 1 := by
    simpa [Fin.sum_univ_two] using hfeas'.sum_eq_one
  simp only [Matrix.cons_val_zero, mul_one] at h1; linarith

/-- Negative `Fin` witness for `IsOutputVrsOptimal`: `(Pi.single 0 1, 1)` is feasible yet strictly
suboptimal when DMU `1` allows radial expansion `φ = 2`. -/
theorem exists_not_isOutputVrsOptimal_fin2 :
    let X : Fin 2 → (Fin 1 → ℝ) := ![ ![2], ![1] ]
    let Y : Fin 2 → (Fin 1 → ℝ) := ![ ![1], ![2] ]
    IsOutputVrsFeasible X Y (X 0) (Y 0) (Pi.single 0 1) 1 ∧
      ¬ IsOutputVrsOptimal X Y (X 0) (Y 0) (Pi.single 0 1) 1 := by
  intro X Y
  refine ⟨isOutputVrsFeasible_self X Y 0, fun hopt ↦ ?_⟩
  have hle := hopt.le_of_feasible (lam' := Pi.single 1 1) (φ' := 2)
    ⟨fun j ↦ by by_cases hj : j = 1 <;> simp [hj], by simp,
      fun k ↦ by fin_cases k; simp [X, Fin.sum_univ_two],
      fun r ↦ by fin_cases r; simp [Y, Fin.sum_univ_two]⟩
  norm_num at hle

/-- Step 3 exterior-detection witness on `Fin 2`: deleted-domain evaluation of `(![1], ![2])`
against `![1] ↦ ![1]` and `![2] ↦ ![2]` yields `φ* = 1/2 < 1`, certifying exteriority. -/
theorem exists_step3_exterior_witness_fin2 :
    let X : Fin 2 → (Fin 1 → ℝ) := ![ ![1], ![2] ]
    let Y : Fin 2 → (Fin 1 → ℝ) := ![ ![1], ![2] ]
    IsOutputVrsOptimal X Y ![1] ![2] (Pi.single 0 1) (1 / 2) ∧
      Sum.elim (-(![1] : Fin 1 → ℝ)) ![2] ∉
        Convex.freeDisposabilityHull ℝ (Set.range fun j ↦ Sum.elim (-(X j)) (Y j)) := by
  intro X Y
  have hopt : IsOutputVrsOptimal X Y ![1] ![2] (Pi.single 0 1) (1 / 2) := by
    refine ⟨⟨fun j ↦ by by_cases hj : j = 0 <;> simp [hj], by simp,
      fun k ↦ by fin_cases k; simp [X, Fin.sum_univ_two],
      fun r ↦ by fin_cases r; simp [Y, Fin.sum_univ_two]⟩, fun lam' φ' hfeas' ↦ ?_⟩
    have hin := hfeas'.input_le 0; have hout := hfeas'.output_ge 0
    have hsum := hfeas'.sum_eq_one; have hnn1 : 0 ≤ lam' 1 := hfeas'.nonneg 1
    simp only [X, Y, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_one] at hin hout hsum
    have hlam1 : lam' 1 = 0 := le_antisymm (by linarith) hnn1; linarith
  exact ⟨hopt, (isOutputVrsOptimal_lt_one_iff
    (fun r ↦ by fin_cases r; norm_num) hopt).mp (by norm_num)⟩

/-- Step 2 domination witness on `Fin 2`: unit `0` admits `φ* = 2 > 1`, so
`Sum.elim (-(X 0)) (Y 0)` lies in the deleted hull and is excluded from `extremePoints`. -/
theorem exists_step2_dominated_witness_fin2 :
    let X : Fin 2 → (Fin 1 → ℝ) := ![ ![2], ![1] ]
    let Y : Fin 2 → (Fin 1 → ℝ) := ![ ![1], ![2] ]
    IsOutputVrsOptimal X Y (X 0) (Y 0) (Pi.single 1 1) 2 ∧
      Sum.elim (-(X 0)) (Y 0) ∈ Convex.freeDisposabilityHull ℝ
        ((Set.range fun j ↦ Sum.elim (-(X j)) (Y j)) \ {Sum.elim (-(X 0)) (Y 0)}) ∧
      Sum.elim (-(X 0)) (Y 0) ∉ extremePoints ℝ
        (Convex.freeDisposabilityHull ℝ (Set.range fun j ↦ Sum.elim (-(X j)) (Y j))) := by
  intro X Y
  have hfeas2 : IsOutputVrsFeasible X Y (X 0) (Y 0) (Pi.single 1 1) 2 :=
    ⟨fun j ↦ by by_cases hj : j = 1 <;> simp [hj], by simp,
      fun k ↦ by fin_cases k; simp [X, Fin.sum_univ_two],
      fun r ↦ by fin_cases r; simp [Y, Fin.sum_univ_two]⟩
  have hopt : IsOutputVrsOptimal X Y (X 0) (Y 0) (Pi.single 1 1) 2 := by
    refine ⟨hfeas2, fun lam' φ' hfeas' ↦ ?_⟩
    have hout := hfeas'.output_ge 0; have hsum := hfeas'.sum_eq_one
    have hnn0 := hfeas'.nonneg 0; have hnn1 := hfeas'.nonneg 1
    simp only [Y, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_one] at hout hsum; linarith
  have hy0_nn : 0 ≤ Y 0 := fun r ↦ by fin_cases r; norm_num [Y]
  have hy0_ne : Y 0 ≠ 0 := fun h ↦ by have h0 := congrFun h 0; norm_num [Y] at h0
  exact ⟨hopt,
    mem_freeDisposabilityHull_sdiff_of_one_lt_isOutputVrsFeasible
      hy0_nn hy0_ne hfeas2 (by norm_num),
    notMem_extremePoints_of_one_lt_isOutputVrsFeasible hy0_nn hy0_ne hfeas2 (by norm_num)⟩

/-- Weakly efficient boundary witness on `Fin 2`: for `X 0 = ![2], Y 0 = ![1, 0]` and
`X 1 = ![1], Y 1 = ![1, 1]`, DMU `0` attains `φ* = 1` and lies on `frontier`, yet is not an
extreme point because DMU `1` dominates it in input and the second output coordinate. -/
theorem weaklyEfficient_zeroOutput_boundary_not_extreme_fin2 :
    let X : Fin 2 → (Fin 1 → ℝ) := ![ ![2], ![1] ]
    let Y : Fin 2 → (Fin 2 → ℝ) := ![ ![1, 0], ![1, 1] ]
    IsOutputVrsOptimal X Y (X 0) (Y 0) (Pi.single 0 1) 1 ∧
      Sum.elim (-(X 0)) (Y 0) ∈
        frontier (Convex.freeDisposabilityHull ℝ (Set.range fun j ↦ Sum.elim (-(X j)) (Y j))) ∧
      Sum.elim (-(X 0)) (Y 0) ∉ extremePoints ℝ
        (Convex.freeDisposabilityHull ℝ (Set.range fun j ↦ Sum.elim (-(X j)) (Y j))) := by
  intro X Y
  have hopt : IsOutputVrsOptimal X Y (X 0) (Y 0) (Pi.single 0 1) 1 := by
    refine ⟨isOutputVrsFeasible_self X Y 0, fun lam' φ' hfeas' ↦ ?_⟩
    have hout := hfeas'.output_ge 0; have hsum := hfeas'.sum_eq_one
    simp only [Y, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_one] at hout hsum; linarith
  refine ⟨hopt, isOutputVrsOptimal_eq_one_imp_mem_frontier hopt, fun hext ↦ ?_⟩
  rw [Convex.mem_extremePoints_freeDisposabilityHull_iff] at hext
  apply hext.2
  refine Convex.mem_freeDisposabilityHull_of_le
    (Convex.mem_freeDisposabilityHull_of_mem ⟨⟨1, rfl⟩, fun heq ↦ ?_⟩) ?_
  · have h0 := congrFun heq (.inl 0); norm_num [X] at h0
  · rintro (k | r); · fin_cases k; norm_num [X]
    · fin_cases r <;> norm_num [Y]

/-- Converse-sharpness boundary witness on `Fin 2`: even when all outputs are strictly positive
(`X 0 = ![1], Y 0 = ![1, 1]`, `X 1 = ![1], Y 1 = ![2, 2]`), DMU `0` attains `φ* = 2 > 1` while
remaining outside the topological interior of the VRS free-disposability hull. -/
theorem strictExpansion_boundary_not_interior_fin2 :
    let X : Fin 2 → (Fin 1 → ℝ) := ![ ![1], ![1] ]
    let Y : Fin 2 → (Fin 2 → ℝ) := ![ ![1, 1], ![2, 2] ]
    IsOutputVrsOptimal X Y (X 0) (Y 0) (Pi.single 1 1) 2 ∧
      Sum.elim (-(X 0)) (Y 0) ∉
        interior (Convex.freeDisposabilityHull ℝ (Set.range fun j ↦ Sum.elim (-(X j)) (Y j))) := by
  intro X Y
  have hopt : IsOutputVrsOptimal X Y (X 0) (Y 0) (Pi.single 1 1) 2 := by
    refine ⟨⟨fun j ↦ by by_cases hj : j = 1 <;> simp [hj], by simp,
      fun k ↦ by fin_cases k; simp [X, Fin.sum_univ_two],
      fun r ↦ by fin_cases r <;> simp [Y, Fin.sum_univ_two]⟩, fun lam' φ' hfeas' ↦ ?_⟩
    have hout := hfeas'.output_ge 0; have hsum := hfeas'.sum_eq_one
    have hnn0 := hfeas'.nonneg 0; have hnn1 := hfeas'.nonneg 1
    simp only [Y, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_one] at hout hsum; linarith
  refine ⟨hopt, fun hint ↦ ?_⟩
  let δ : Fin 1 ⊕ Fin 2 → ℝ := Pi.single (.inl 0) 1
  have hcont : Continuous (fun t : ℝ ↦ Sum.elim (-(X 0)) (Y 0) + t • δ) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hnhds : Convex.freeDisposabilityHull ℝ (Set.range fun j ↦ Sum.elim (-(X j)) (Y j)) ∈
      nhds (Sum.elim (-(X 0)) (Y 0) + (0 : ℝ) • δ) := by
    simpa only [zero_smul, add_zero] using mem_interior_iff_mem_nhds.mp hint
  have hev := hcont.continuousAt.tendsto.eventually hnhds
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε, hball⟩ := hev
  obtain ⟨y, hy, hle⟩ := Convex.mem_freeDisposabilityHull_iff.mp (hball (y := ε / 2)
    (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; exact half_lt_self hε))
  have hy0 : y (.inl 0) ≤ -1 := convexHull_min
    (fun z hz ↦ by obtain ⟨j, rfl⟩ := hz; fin_cases j <;> norm_num [X])
    ((convex_Iic (-1 : ℝ)).linear_preimage
      (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ⊕ Fin 2 ↦ ℝ) (.inl 0))) hy
  have hz0 : -1 + ε / 2 ≤ y (.inl 0) := by simpa [δ, X] using hle (.inl 0)
  linarith

end Witnesses

end DEA

end Papers.arxiv_2407_15585
