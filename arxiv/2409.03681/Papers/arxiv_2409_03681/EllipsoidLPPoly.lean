module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars Rohwedder, Karol Węgrzycki,
   "Space-Efficient Algorithm for Integer Programming with Few Constraints", arXiv:2409.03681,
   https://arxiv.org/abs/2409.03681. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2409_03681/README.md.
-/

public import Papers.arxiv_2409_03681.EllipsoidLP
public import Papers.arxiv_2409_03681.EllipsoidPoly
public import CslibFrontier.Computability.PolyTime.LinearAlgebra.RationalElimination
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas
import CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recession-Ray Boundedness Tests and Polynomial-Time LP Certificates

Complements `EllipsoidLP.lean` with:

* `lpHasNegRay`: exact recession-ray decider for equality-form ILPs, together with boundedness
  equivalences `ineqILP_bounded_iff_lp` and `eqILP_unbounded_iff_lpHasNegRay` via Farkas' lemma
  (`Matrix.not_exists_nonneg_mulVec_eq_iff`).
* Multi-tape Turing machine `ComputableInPolyTime` certificates for `lpFindSolution`, `lpOptimize`,
  `ratLpFeasible`, `ratLpFindSolution`, `ratLpOptimize`, and `lpHasNegRay`.

## Main definitions

* `Papers.arxiv_2409_03681.eqNegRayLP`
* `Papers.arxiv_2409_03681.lpHasNegRay`

## Main results

* `Papers.arxiv_2409_03681.lpHasNegRay_iff`
* `Papers.arxiv_2409_03681.ineqILP_bounded_iff_lp`
* `Papers.arxiv_2409_03681.eqILP_unbounded_iff_lpHasNegRay`
* `Papers.arxiv_2409_03681.lpFindSolution_poly`
* `Papers.arxiv_2409_03681.lpOptimize_poly`
* `Papers.arxiv_2409_03681.ratLpFeasible_poly`
* `Papers.arxiv_2409_03681.ratLpFindSolution_poly`
* `Papers.arxiv_2409_03681.ratLpOptimize_poly`
* `Papers.arxiv_2409_03681.lpHasNegRay_poly`
-/

public section

namespace Papers.arxiv_2409_03681

open Matrix Turing.MultiTapeTM ComputableInPolyTime
open scoped BigOperators

private lemma getD_map_range_poly {α : Type*} (f : ℕ → α) (n i : ℕ) (d : α) (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  simp [List.getD_eq_getElem?_getD, hi]

section RecessionRaysAndBoundedness

/-- Entry `(i, j)` of the equality-form recession-ray LP `A r = 0, r ≥ 0, cᵀ r ≤ -1`. -/
@[expose] def eqNegRayEntry (P : EqILPInput) (i j : ℕ) : ℤ :=
  let m := P.numRows
  let n := P.numCols
  if i < m then (P.rows.getD i []).getD j 0
  else if i < m + m then -((P.rows.getD (i - m) []).getD j 0)
  else if i < m + m + n then if j == i - (m + m) then -1 else 0
  else P.obj.getD j 0

/-- Integer inequality system encoding a strictly improving recession ray for `EqILPInput`:
`A r ≤ 0`, `-A r ≤ 0`, `-r ≤ 0`, `cᵀ r ≤ -1`. -/
@[expose] def eqNegRayLP (P : EqILPInput) : IntLPIneq :=
  let m := P.numRows
  let n := P.numCols
  { numRows := m + m + n + 1
    numCols := n
    rows := (List.range (m + m + n + 1)).map fun i ↦
      (List.range n).map fun j ↦ eqNegRayEntry P i j
    rhs := (List.range (m + m + n + 1)).map fun i ↦ if i < m + m + n then 0 else -1 }

/-- Decides whether an equality-form ILP has a nonnegative recession ray `r ≥ 0` with `A r = 0`
and `cᵀ r < 0`. -/
@[expose] def lpHasNegRay (P : EqILPInput) : Bool :=
  lpFeasible (eqNegRayLP P)

private lemma eqNegRayLP_feasible_iff (P : EqILPInput) (r : Fin P.numCols → ℚ) :
    (eqNegRayLP P).toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ r ≤
        (fun i ↦ ((eqNegRayLP P).toRhs i : ℚ)) ↔
      (P.toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ r = 0 ∧
       0 ≤ r ∧
       (fun j : Fin P.numCols ↦ (P.toObj j : ℚ)) ⬝ᵥ r ≤ -1) := by
  let A := P.toMatrix.map (Int.cast : ℤ → ℚ)
  let c : Fin P.numCols → ℚ := fun j ↦ (P.toObj j : ℚ)
  have hmat : ∀ (i : Fin (eqNegRayLP P).numRows) (j : Fin P.numCols),
      (eqNegRayLP P).toMatrix i j = eqNegRayEntry P i.val j.val := by
    intro i j
    have hi : i.val < P.numRows + P.numRows + P.numCols + 1 := i.isLt
    change (((List.range (P.numRows + P.numRows + P.numCols + 1)).map fun i' ↦
      (List.range P.numCols).map fun j' ↦ eqNegRayEntry P i' j').getD i.val []).getD j.val 0 = _
    rw [getD_map_range_poly _ _ _ [] hi, getD_map_range_poly _ _ _ 0 j.isLt]
  have hrhs : ∀ i : Fin (eqNegRayLP P).numRows,
      (eqNegRayLP P).toRhs i = if i.val < P.numRows + P.numRows + P.numCols then 0 else -1 := by
    intro i
    have hi : i.val < P.numRows + P.numRows + P.numCols + 1 := i.isLt
    change ((List.range (P.numRows + P.numRows + P.numCols + 1)).map fun i' ↦
      if i' < P.numRows + P.numRows + P.numCols then (0 : ℤ) else -1).getD i.val 0 = _
    rw [getD_map_range_poly _ _ _ 0 hi]
  have hmul : ∀ i : Fin (eqNegRayLP P).numRows,
      ((eqNegRayLP P).toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ r) i =
        ∑ j : Fin P.numCols, (eqNegRayEntry P i.val j.val : ℚ) * r j := by
    intro i
    simp only [mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change ((eqNegRayLP P).toMatrix i j : ℚ) * r j = _
    rw [hmat i j]
  have hb1 : ∀ i : Fin P.numRows,
      ((eqNegRayLP P).toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ r)
          ⟨i.val, by change i.val < P.numRows + P.numRows + P.numCols + 1; omega⟩ = (A *ᵥ r) i ∧
        ((eqNegRayLP P).toRhs ⟨i.val, by
          change i.val < P.numRows + P.numRows + P.numCols + 1; omega⟩ : ℚ) = 0 := by
    intro i
    rw [hmul, hrhs]
    refine ⟨?_, by simp [show i.val < P.numRows + P.numRows + P.numCols by omega]⟩
    simp only [mulVec, dotProduct, A, Matrix.map_apply]
    refine Finset.sum_congr rfl fun j _ ↦ by simp [eqNegRayEntry, i.isLt, EqILPInput.toMatrix_apply]
  have hb2 : ∀ i : Fin P.numRows,
      ((eqNegRayLP P).toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ r)
          ⟨P.numRows + i.val, by
            change P.numRows + i.val < P.numRows + P.numRows + P.numCols + 1; omega⟩ =
          -((A *ᵥ r) i) ∧
        ((eqNegRayLP P).toRhs ⟨P.numRows + i.val, by
          change P.numRows + i.val < P.numRows + P.numRows + P.numCols + 1; omega⟩ : ℚ) = 0 := by
    intro i
    have h1 : ¬ (P.numRows + i.val < P.numRows) := by omega
    have h2 : P.numRows + i.val < P.numRows + P.numRows := by omega
    rw [hmul, hrhs]
    refine ⟨?_, by simp [show P.numRows + i.val < P.numRows + P.numRows + P.numCols by omega]⟩
    simp only [mulVec, dotProduct, A, Matrix.map_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by
      simp [eqNegRayEntry, h1, h2, EqILPInput.toMatrix_apply]
  have hb3 : ∀ k : Fin P.numCols,
      ((eqNegRayLP P).toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ r)
          ⟨P.numRows + P.numRows + k.val, by
            change P.numRows + P.numRows + k.val <
              P.numRows + P.numRows + P.numCols + 1; omega⟩ = -r k ∧
        ((eqNegRayLP P).toRhs ⟨P.numRows + P.numRows + k.val, by
          change P.numRows + P.numRows + k.val <
            P.numRows + P.numRows + P.numCols + 1; omega⟩ : ℚ) = 0 := by
    intro k
    have h1 : ¬ (P.numRows + P.numRows + k.val < P.numRows) := by omega
    have h2 : ¬ (P.numRows + P.numRows + k.val < P.numRows + P.numRows) := by omega
    have h3 : P.numRows + P.numRows + k.val < P.numRows + P.numRows + P.numCols := by omega
    rw [hmul, hrhs]
    refine ⟨?_, by simp [h3]⟩
    have hterm : ∀ j : Fin P.numCols,
        (eqNegRayEntry P (P.numRows + P.numRows + k.val) j.val : ℚ) * r j =
          if j = k then -r k else 0 := by
      intro j
      by_cases hjk : j = k
      · subst hjk; simp [eqNegRayEntry, h1, h2, h3]
      · have hne : j.val ≠ k.val := fun h ↦ hjk (Fin.ext h)
        simp [eqNegRayEntry, h1, h2, h3, hjk, hne]
    simp [hterm]
  have hb4 :
      ((eqNegRayLP P).toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ r)
          ⟨P.numRows + P.numRows + P.numCols, by
            change P.numRows + P.numRows + P.numCols <
              P.numRows + P.numRows + P.numCols + 1; omega⟩ = c ⬝ᵥ r ∧
        ((eqNegRayLP P).toRhs ⟨P.numRows + P.numRows + P.numCols, by
          change P.numRows + P.numRows + P.numCols <
            P.numRows + P.numRows + P.numCols + 1; omega⟩ : ℚ) = -1 := by
    have h1 : ¬ (P.numRows + P.numRows + P.numCols < P.numRows) := by omega
    have h2 : ¬ (P.numRows + P.numRows + P.numCols < P.numRows + P.numRows) := by omega
    rw [hmul, hrhs]
    refine ⟨?_, by simp⟩
    simp only [dotProduct, c, EqILPInput.toObj_apply]
    refine Finset.sum_congr rfl fun j _ ↦ by simp [eqNegRayEntry, h1, h2]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · funext i
      have h1 : ((eqNegRayLP P).toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ r)
          ⟨i.val, by change i.val < P.numRows + P.numRows + P.numCols + 1; omega⟩ ≤
          ((eqNegRayLP P).toRhs ⟨i.val, by
            change i.val < P.numRows + P.numRows + P.numCols + 1; omega⟩ : ℚ) :=
        h ⟨i.val, by change i.val < P.numRows + P.numRows + P.numCols + 1; omega⟩
      have h2 : ((eqNegRayLP P).toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ r)
          ⟨P.numRows + i.val, by
            change P.numRows + i.val < P.numRows + P.numRows + P.numCols + 1; omega⟩ ≤
          ((eqNegRayLP P).toRhs ⟨P.numRows + i.val, by
            change P.numRows + i.val < P.numRows + P.numRows + P.numCols + 1; omega⟩ : ℚ) :=
        h ⟨P.numRows + i.val, by
          change P.numRows + i.val < P.numRows + P.numRows + P.numCols + 1; omega⟩
      rw [(hb1 i).1, (hb1 i).2] at h1
      rw [(hb2 i).1, (hb2 i).2] at h2
      change (A *ᵥ r) i = 0
      linarith
    · intro k
      have h3 : ((eqNegRayLP P).toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ r)
          ⟨P.numRows + P.numRows + k.val, by
            change P.numRows + P.numRows + k.val <
              P.numRows + P.numRows + P.numCols + 1; omega⟩ ≤
          ((eqNegRayLP P).toRhs ⟨P.numRows + P.numRows + k.val, by
            change P.numRows + P.numRows + k.val <
              P.numRows + P.numRows + P.numCols + 1; omega⟩ : ℚ) :=
        h ⟨P.numRows + P.numRows + k.val, by
          change P.numRows + P.numRows + k.val < P.numRows + P.numRows + P.numCols + 1; omega⟩
      rw [(hb3 k).1, (hb3 k).2] at h3
      exact neg_nonpos.mp h3
    · have h4 : ((eqNegRayLP P).toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ r)
          ⟨P.numRows + P.numRows + P.numCols, by
            change P.numRows + P.numRows + P.numCols <
              P.numRows + P.numRows + P.numCols + 1; omega⟩ ≤
          ((eqNegRayLP P).toRhs ⟨P.numRows + P.numRows + P.numCols, by
            change P.numRows + P.numRows + P.numCols <
              P.numRows + P.numRows + P.numCols + 1; omega⟩ : ℚ) :=
        h ⟨P.numRows + P.numRows + P.numCols, by
          change P.numRows + P.numRows + P.numCols <
            P.numRows + P.numRows + P.numCols + 1; omega⟩
      rw [hb4.1, hb4.2] at h4
      exact h4
  · rintro ⟨hAr, hr0, hcr⟩ i
    change ((eqNegRayLP P).toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ r) i ≤ ((eqNegRayLP P).toRhs i : ℚ)
    have hilt : i.val < P.numRows + P.numRows + P.numCols + 1 := i.isLt
    by_cases h1 : i.val < P.numRows
    · have hi : i = ⟨i.val, hilt⟩ := Fin.ext rfl
      rw [hi, (hb1 ⟨i.val, h1⟩).1, (hb1 ⟨i.val, h1⟩).2, hAr]; rfl
    · by_cases h2 : i.val < P.numRows + P.numRows
      · have hi : i = ⟨P.numRows + (i.val - P.numRows), by
          change P.numRows + (i.val - P.numRows) <
            P.numRows + P.numRows + P.numCols + 1; omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hi, (hb2 ⟨i.val - P.numRows, by omega⟩).1,
          (hb2 ⟨i.val - P.numRows, by omega⟩).2, hAr]; simp
      · by_cases h3 : i.val < P.numRows + P.numRows + P.numCols
        · have hi : i = ⟨P.numRows + P.numRows + (i.val - (P.numRows + P.numRows)), by
            change P.numRows + P.numRows + (i.val - (P.numRows + P.numRows)) <
              P.numRows + P.numRows + P.numCols + 1; omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hi, (hb3 ⟨i.val - (P.numRows + P.numRows), by omega⟩).1,
            (hb3 ⟨i.val - (P.numRows + P.numRows), by omega⟩).2]
          have h0 : 0 ≤ r ⟨i.val - (P.numRows + P.numRows), by omega⟩ :=
            hr0 ⟨i.val - (P.numRows + P.numRows), by omega⟩
          linarith
        · have hi : i = ⟨P.numRows + P.numRows + P.numCols, by
            change P.numRows + P.numRows + P.numCols <
              P.numRows + P.numRows + P.numCols + 1; omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hi, hb4.1, hb4.2]; exact hcr

/-- `lpHasNegRay P = true` iff there exists a rational nonnegative recession ray `r ≥ 0` with
`A r = 0` and `cᵀ r < 0`. -/
theorem lpHasNegRay_iff (P : EqILPInput) :
    lpHasNegRay P = true ↔
      ∃ r : Fin P.numCols → ℚ,
        P.toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ r = 0 ∧
        0 ≤ r ∧
        (fun j : Fin P.numCols ↦ (P.toObj j : ℚ)) ⬝ᵥ r < 0 := by
  rw [lpHasNegRay, lpFeasible_iff]
  constructor
  · rintro ⟨r, hr⟩
    obtain ⟨hAr, hr0, hcr⟩ := (eqNegRayLP_feasible_iff P r).mp hr
    exact ⟨r, hAr, hr0, by linarith⟩
  · rintro ⟨r, hAr, hr0, hcr⟩
    set s : ℚ := (-((fun j : Fin P.numCols ↦ (P.toObj j : ℚ)) ⬝ᵥ r))⁻¹
    have hs_pos : 0 < s := inv_pos.mpr (by linarith)
    refine ⟨s • r, (eqNegRayLP_feasible_iff P (s • r)).mpr ⟨?_, ?_, ?_⟩⟩
    · rw [mulVec_smul, hAr, smul_zero]
    · exact fun j ↦ mul_nonneg hs_pos.le (hr0 j)
    · rw [dotProduct_smul, smul_eq_mul]
      have hne : (fun j : Fin P.numCols ↦ (P.toObj j : ℚ)) ⬝ᵥ r ≠ 0 := hcr.ne
      have : s * ((fun j : Fin P.numCols ↦ (P.toObj j : ℚ)) ⬝ᵥ r) = -1 := by
        dsimp only [s]; field_simp [hne]
      linarith

private lemma exists_pos_clear_rat_vec {n : ℕ} (r : Fin n → ℚ) :
    ∃ (D : ℕ) (rZ : Fin n → ℤ), 0 < D ∧ ∀ j : Fin n, (rZ j : ℚ) = (D : ℚ) * r j := by
  let D : ℕ := ∏ j : Fin n, (r j).den
  have hD : 0 < D := Finset.prod_pos fun j _ ↦ (r j).den_pos
  refine ⟨D, fun j ↦ (r j).num * ((D / (r j).den : ℕ) : ℤ), hD, fun j ↦ ?_⟩
  obtain ⟨e, he⟩ := Finset.dvd_prod_of_mem (fun j : Fin n ↦ (r j).den) (Finset.mem_univ j)
  dsimp only [D]
  rw [he, Nat.mul_div_cancel_left e (r j).den_pos]
  push_cast
  linear_combination -(e : ℚ) * Rat.mul_den_eq_num (r j)

/-- For any feasible inequality-form integer program `A x ≤ b` (`x ∈ ℤ^n`), the integer program is
bounded above iff its rational LP relaxation is bounded above. -/
theorem ineqILP_bounded_iff_lp {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
    (c : Fin n → ℤ) (hfeas : ∃ x : Fin n → ℤ, IneqFeasible A b x) :
    IneqBounded A b c ↔
      BddAbove (((fun j : Fin n ↦ (c j : ℚ)) ⬝ᵥ ·) ''
        {x : Fin n → ℚ | A.map (Int.cast : ℤ → ℚ) *ᵥ x ≤ fun i ↦ (b i : ℚ)}) := by
  set Aq := A.map (Int.cast : ℤ → ℚ)
  set bq : Fin m → ℚ := fun i ↦ (b i : ℚ)
  set cq : Fin n → ℚ := fun j ↦ (c j : ℚ)
  obtain ⟨x₀, hx₀⟩ := hfeas
  have hx₀_q : Aq *ᵥ (fun j ↦ (x₀ j : ℚ)) ≤ bq := fun i ↦ by
    have hcast : (Aq *ᵥ (fun j ↦ (x₀ j : ℚ))) i = ((A *ᵥ x₀) i : ℚ) := by
      simp [Aq, mulVec, dotProduct]
    rw [hcast]; dsimp only [bq]; exact_mod_cast hx₀ i
  constructor
  · intro ⟨U, hU⟩
    rw [Matrix.bddAbove_image_dotProduct_iff Aq bq cq ⟨_, hx₀_q⟩]
    by_contra hnoDual
    have hnoDual' : ¬ ∃ y : Fin m → ℚ, 0 ≤ y ∧ Aqᵀ *ᵥ y = cq := by
      rintro ⟨y, hy, hyA⟩
      exact hnoDual ⟨y, hy, by rwa [← mulVec_transpose]⟩
    obtain ⟨r, hrA, hrc⟩ := (Matrix.not_exists_nonneg_mulVec_eq_iff Aqᵀ cq).mp hnoDual'
    obtain ⟨D, rZ, hD, hrZ⟩ := exists_pos_clear_rat_vec (-r)
    have hD_pos : (0 : ℚ) < (D : ℚ) := by exact_mod_cast hD
    have hArZ : ∀ i : Fin m, (A *ᵥ rZ) i ≤ 0 := by
      intro i
      have h1 : 0 ≤ (Aq *ᵥ r) i := by simpa [vecMul_transpose] using hrA i
      have hcast : ((A *ᵥ rZ) i : ℚ) = (D : ℚ) * -((Aq *ᵥ r) i) := by
        simp only [mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Finset.mul_sum,
          ← Finset.sum_neg_distrib, Aq, Matrix.map_apply]
        refine Finset.sum_congr rfl fun j _ ↦ by rw [hrZ j, Pi.neg_apply]; ring
      exact_mod_cast (show ((A *ᵥ rZ) i : ℚ) ≤ 0 by rw [hcast]; nlinarith)
    have hcrZ : 0 < c ⬝ᵥ rZ := by
      have hcast : ((c ⬝ᵥ rZ : ℤ) : ℚ) = (D : ℚ) * -(cq ⬝ᵥ r) := by
        simp only [dotProduct, Int.cast_sum, Int.cast_mul, Finset.mul_sum,
          ← Finset.sum_neg_distrib, cq]
        refine Finset.sum_congr rfl fun j _ ↦ by rw [hrZ j, Pi.neg_apply]; ring
      have hdot : r ⬝ᵥ cq = cq ⬝ᵥ r := dotProduct_comm r cq
      exact_mod_cast (show (0 : ℚ) < ((c ⬝ᵥ rZ : ℤ) : ℚ) by rw [hcast]; nlinarith)
    let k : ℤ := max 0 (U - c ⬝ᵥ x₀ + 1)
    let xk : Fin n → ℤ := x₀ + k • rZ
    have hxk_feas : IneqFeasible A b xk := fun i ↦ by
      have hmul : (A *ᵥ xk) i = (A *ᵥ x₀) i + k * (A *ᵥ rZ) i := by
        rw [show xk = x₀ + k • rZ from rfl, mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul]
      rw [hmul]
      nlinarith [hx₀ i, hArZ i, le_max_left (0 : ℤ) (U - c ⬝ᵥ x₀ + 1)]
    have hxk_obj : c ⬝ᵥ xk = c ⬝ᵥ x₀ + k * (c ⬝ᵥ rZ) := by
      rw [show xk = x₀ + k • rZ from rfl, dotProduct_add, dotProduct_smul, smul_eq_mul]
    have hk0 : 0 ≤ k := le_max_left _ _
    have hk1 : U - c ⬝ᵥ x₀ + 1 ≤ k := le_max_right _ _
    nlinarith [hU xk hxk_feas, hxk_obj, hcrZ]
  · rintro ⟨U, hU⟩
    refine ⟨⌈U⌉, fun x hx ↦ ?_⟩
    have hxq : Aq *ᵥ (fun j ↦ (x j : ℚ)) ≤ bq := fun i ↦ by
      have hcast : (Aq *ᵥ (fun j ↦ (x j : ℚ))) i = ((A *ᵥ x) i : ℚ) := by
        simp [Aq, mulVec, dotProduct]
      rw [hcast]; dsimp only [bq]; exact_mod_cast hx i
    have hle : cq ⬝ᵥ (fun j ↦ (x j : ℚ)) ≤ U := hU ⟨_, hxq, rfl⟩
    have hcast : ((c ⬝ᵥ x : ℤ) : ℚ) = cq ⬝ᵥ (fun j ↦ (x j : ℚ)) := by simp [cq, dotProduct]
    exact_mod_cast le_trans (hcast ▸ hle) (Int.le_ceil U)

/-- For a feasible equality-form ILP `P`, `P` is unbounded below iff `lpHasNegRay P = true`. -/
theorem eqILP_unbounded_iff_lpHasNegRay (P : EqILPInput)
    (hfeas : ∃ x : Fin P.numCols → ℕ, IsFeasible P.toMatrix P.toRhs x) :
    lpHasNegRay P = true ↔
      ¬ ∃ L : ℤ, ∀ x : Fin P.numCols → ℕ, IsFeasible P.toMatrix P.toRhs x →
        L ≤ objVal P.toObj x := by
  obtain ⟨x₀, hx₀⟩ := hfeas
  have hineq_feas : ∃ x : Fin P.numCols → ℤ,
      IneqFeasible (eqToIneqMatrix P.toMatrix) (eqToIneqRhs (n := P.numCols) P.toRhs) x :=
    ⟨toIntVec x₀, (eqToIneq_feasible_iff P.toMatrix P.toRhs (toIntVec x₀)).mpr
      ⟨fun j ↦ Int.natCast_nonneg _, hx₀⟩⟩
  constructor
  · intro hray ⟨L, hL⟩
    obtain ⟨r, hAr, hr0, hcr⟩ := (lpHasNegRay_iff P).mp hray
    obtain ⟨D, rZ, hD, hrZ⟩ := exists_pos_clear_rat_vec r
    have hD_pos : (0 : ℚ) < (D : ℚ) := by exact_mod_cast hD
    have hrZ0 : ∀ j : Fin P.numCols, 0 ≤ rZ j := fun j ↦ by
      exact_mod_cast (show (0 : ℚ) ≤ (rZ j : ℚ) by rw [hrZ j]; exact mul_nonneg hD_pos.le (hr0 j))
    let rN : Fin P.numCols → ℕ := fun j ↦ (rZ j).toNat
    have hrN_cast : toIntVec rN = rZ := by
      funext j; simp [toIntVec_apply, rN, Int.toNat_of_nonneg (hrZ0 j)]
    have hArN : P.toMatrix *ᵥ toIntVec rN = 0 := by
      funext i
      have hcast : ((P.toMatrix *ᵥ toIntVec rN) i : ℚ) =
          (D : ℚ) * (P.toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ r) i := by
        rw [hrN_cast]
        simp only [mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Finset.mul_sum,
          Matrix.map_apply]
        refine Finset.sum_congr rfl fun j _ ↦ by rw [hrZ j]; ring
      rw [hAr, Pi.zero_apply, mul_zero] at hcast
      exact_mod_cast hcast
    have hcrN : objVal P.toObj rN < 0 := by
      have hcast : ((objVal P.toObj rN : ℤ) : ℚ) =
          (D : ℚ) * ((fun j : Fin P.numCols ↦ (P.toObj j : ℚ)) ⬝ᵥ r) := by
        rw [objVal_eq_dotProduct, hrN_cast]
        simp only [dotProduct, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by rw [hrZ j]; ring
      exact_mod_cast (show ((objVal P.toObj rN : ℤ) : ℚ) < 0 by
        rw [hcast]; exact mul_neg_of_pos_of_neg hD_pos hcr)
    let k : ℕ := (max 0 (objVal P.toObj x₀ - L + 1)).toNat
    let xk : Fin P.numCols → ℕ := fun j ↦ x₀ j + k * rN j
    have hvec : toIntVec xk = toIntVec x₀ + (k : ℤ) • toIntVec rN := by
      funext j; simp [toIntVec_apply, xk]
    have hxk_feas : IsFeasible P.toMatrix P.toRhs xk := by
      rw [isFeasible_iff, hvec, mulVec_add, mulVec_smul, hArN, smul_zero, add_zero]; exact hx₀
    have hxk_obj : objVal P.toObj xk = objVal P.toObj x₀ + (k : ℤ) * objVal P.toObj rN := by
      rw [objVal_eq_dotProduct, objVal_eq_dotProduct, objVal_eq_dotProduct, hvec, dotProduct_add,
        dotProduct_smul, smul_eq_mul]
    have hk_ge : objVal P.toObj x₀ - L + 1 ≤ (k : ℤ) := by
      have : max 0 (objVal P.toObj x₀ - L + 1) ≤ (k : ℤ) := by dsimp only [k]; omega
      exact le_trans (le_max_right _ _) this
    nlinarith [hL xk hxk_feas]
  · intro hunbdd
    have hnotBdd : ¬ IneqBounded (eqToIneqMatrix P.toMatrix)
        (eqToIneqRhs (n := P.numCols) P.toRhs) (-P.toObj) := by
      rintro ⟨U, hU⟩
      apply hunbdd
      refine ⟨-U, fun x hx ↦ ?_⟩
      have hle := hU (toIntVec x) ((eqToIneq_feasible_iff P.toMatrix P.toRhs (toIntVec x)).mpr
        ⟨fun j ↦ Int.natCast_nonneg _, hx⟩)
      simp only [neg_dotProduct] at hle
      rw [objVal_eq_dotProduct]; linarith
    have hnotLP := mt (ineqILP_bounded_iff_lp _ _ _ hineq_feas).mpr hnotBdd
    set Mq := (eqToIneqMatrix P.toMatrix).map (Int.cast : ℤ → ℚ)
    set bq : Fin (P.numRows + P.numRows + P.numCols) → ℚ :=
      fun i ↦ (eqToIneqRhs (n := P.numCols) P.toRhs i : ℚ)
    set cq : Fin P.numCols → ℚ := fun j ↦ ((-P.toObj) j : ℚ)
    have hLP_feas : ∃ x : Fin P.numCols → ℚ, Mq *ᵥ x ≤ bq := by
      refine ⟨fun j ↦ (x₀ j : ℚ), fun i ↦ ?_⟩
      have h1 := (eqToIneq_feasible_iff P.toMatrix P.toRhs (toIntVec x₀)).mpr
        ⟨fun j ↦ Int.natCast_nonneg _, hx₀⟩ i
      have hcast : (Mq *ᵥ (fun j ↦ (x₀ j : ℚ))) i =
          ((eqToIneqMatrix P.toMatrix *ᵥ toIntVec x₀) i : ℚ) := by
        simp [Mq, mulVec, dotProduct, toIntVec_apply]
      rw [hcast]; dsimp only [bq]; exact_mod_cast h1
    rw [Matrix.bddAbove_image_dotProduct_iff Mq bq cq hLP_feas] at hnotLP
    have hnoDual : ¬ ∃ y, 0 ≤ y ∧ Mqᵀ *ᵥ y = cq := by
      rintro ⟨y, hy, hyM⟩; exact hnotLP ⟨y, hy, by rwa [← mulVec_transpose]⟩
    obtain ⟨r, hrM, hrc⟩ := (Matrix.not_exists_nonneg_mulVec_eq_iff Mqᵀ cq).mp hnoDual
    rw [lpHasNegRay_iff]
    refine ⟨-r, ?_, ?_, ?_⟩
    · funext i
      have h1 : 0 ≤ (Mq *ᵥ r) ⟨i.val, by omega⟩ := by
        simpa [vecMul_transpose] using hrM ⟨i.val, by omega⟩
      have h2 : 0 ≤ (Mq *ᵥ r) ⟨P.numRows + i.val, by omega⟩ := by
        simpa [vecMul_transpose] using hrM ⟨P.numRows + i.val, by omega⟩
      have he1 : (Mq *ᵥ r) ⟨i.val, by omega⟩ = (P.toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ r) i := by
        simp only [Mq, mulVec, dotProduct, Matrix.map_apply]
        refine Finset.sum_congr rfl fun j _ ↦ by simp [eqToIneqMatrix_apply, i.isLt]
      have he2 : (Mq *ᵥ r) ⟨P.numRows + i.val, by omega⟩ =
          -((P.toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ r) i) := by
        simp only [Mq, mulVec, dotProduct, Matrix.map_apply, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by
          simp [eqToIneqMatrix_apply, show ¬ (P.numRows + i.val < P.numRows) by omega,
            show P.numRows + i.val < P.numRows + P.numRows by omega]
      rw [mulVec_neg, Pi.neg_apply, Pi.zero_apply]; linarith
    · intro k
      have h3 : 0 ≤ (Mq *ᵥ r) ⟨P.numRows + P.numRows + k.val, by omega⟩ := by
        simpa [vecMul_transpose] using hrM ⟨P.numRows + P.numRows + k.val, by omega⟩
      have he3 : (Mq *ᵥ r) ⟨P.numRows + P.numRows + k.val, by omega⟩ = -r k := by
        have hterm : ∀ j : Fin P.numCols,
            Mq ⟨P.numRows + P.numRows + k.val, by omega⟩ j * r j =
              if j = k then -r k else 0 := by
          intro j
          dsimp only [Mq, Matrix.map_apply]
          rw [eqToIneqMatrix_apply]
          have h1 : ¬ (P.numRows + P.numRows + k.val < P.numRows) := by omega
          have h2 : ¬ (P.numRows + P.numRows + k.val < P.numRows + P.numRows) := by omega
          by_cases hjk : j = k
          · subst hjk; simp [h1, h2]
          · have hne : k.val ≠ j.val := fun h ↦ hjk (Fin.ext h.symm)
            simp [h1, h2, hjk, hne]
        change ∑ j : Fin P.numCols, Mq ⟨P.numRows + P.numRows + k.val, by omega⟩ j * r j = -r k
        simp [hterm]
      rw [Pi.zero_apply, Pi.neg_apply]; linarith
    · have hdot : (fun j : Fin P.numCols ↦ (P.toObj j : ℚ)) ⬝ᵥ (-r) = r ⬝ᵥ cq := by
        simp only [dotProduct, Pi.neg_apply, cq, Int.cast_neg]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hdot]; exact hrc

end RecessionRaysAndBoundedness

section PolyTimeCerts

attribute [local irreducible] encRat encIntBin encNat encUnary IntLPIneq.enc RatLPIneq.enc
  EqILPInput.enc Cslib.LinearAlgebra.RatTable.enc Cslib.LinearAlgebra.IntTable.enc
  Cslib.LinearAlgebra.LinearSystemInput.enc Cslib.LinearAlgebra.LinearSolveResult.enc

open scoped IntLPIneq RatLPIneq EqILPInput Cslib.LinearAlgebra.RatTable
  Cslib.LinearAlgebra.IntTable Cslib.LinearAlgebra.LinearSystemInput
  Cslib.LinearAlgebra.LinearSolveResult

private theorem rowDenomProd_poly_local :
    ComputableInPolyTime Cslib.LinearAlgebra.rowDenomProd (encList encRat) encNat := by
  unfold Cslib.LinearAlgebra.rowDenomProd
  refine (ComputableInPolyTime.foldlWith_spec
    (encP := encBool) (encA := encRat) (encB := encNat)
    (par := fun _ ↦ false) (list := fun row ↦ row) (init := fun _ ↦ 1)
    (step := fun _ acc q ↦ acc * q.den)
    (.const false) (.id') (.const 1)
    (binary_mul' ((snd _ _).comp (fst _ _)) (rat_den.comp (snd _ _)))
    (fun _ consumed acc ↦ acc ≤ 2 ^ (encList encRat consumed).length)
    (fun _ ↦ Nat.one_le_two_pow)
    (fun _ consumed state value _ hinv ↦ by
      have hval : value.den ≤ 2 ^ (encRat value).length :=
        (den_lt_two_pow_length_encRat value).le
      have hlen : (encList encRat (consumed ++ [value])).length =
          (encList encRat consumed).length + (2 * (encRat value).length + 1) := by
        rw [encList_append, List.length_append, encList_cons, encList_nil,
          List.append_nil, length_frame]
      rw [hlen]
      have hpow : 2 ^ ((encList encRat consumed).length + (encRat value).length) ≤
          2 ^ ((encList encRat consumed).length + (2 * (encRat value).length + 1)) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      exact (Nat.mul_le_mul hinv hval).trans (by rw [← Nat.pow_add]; exact hpow))
    (size := fun row ↦ (encList encRat row).length + 1)
    (PolyBounded.self.add (.const 1))
    (fun row consumed state hpre hinv ↦ by
      have hpre_len : (encList encRat consumed).length ≤ (encList encRat row).length := by
        obtain ⟨rest, rfl⟩ := hpre
        simp only [encList_append, List.length_append, Nat.le_add_right]
      have hlt : state < 2 ^ ((encList encRat row).length + 1) :=
        (hinv.trans (Nat.pow_le_pow_right (by omega) hpre_len)).trans_lt
          (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _))
      have hsize : state.size ≤ (encList encRat row).length + 1 := Nat.size_le.mpr hlt
      simpa only [encNat_apply, Nat.size_eq_bits_len] using hsize)).1

@[local fun_prop]
private theorem clearRow_poly_local :
    ComputableInPolyTime Cslib.LinearAlgebra.clearRow (encList encRat) (encList encIntBin) := by
  unfold Cslib.LinearAlgebra.clearRow
  have hdiv : ComputableInPolyTime
      (fun p : List ℚ × ℚ ↦ Cslib.LinearAlgebra.rowDenomProd p.1 / p.2.den)
      (encPair (encList encRat) encRat) encNat :=
    binary_div' (rowDenomProd_poly_local.comp (fst (encList encRat) encRat))
      (rat_den.comp (snd _ _))
  have hmul : ComputableInPolyTime
      (fun p : List ℚ × ℚ ↦ p.2.num * Int.ofNat (Cslib.LinearAlgebra.rowDenomProd p.1 / p.2.den))
      (encPair (encList encRat) encRat) encIntBin :=
    intBin_mul' (rat_num.comp (snd _ _)) (intBin_natCast.comp hdiv)
  exact mapWithInput (.id') hmul

@[local fun_prop]
private theorem clearRatLP_poly :
    ComputableInPolyTime clearRatLP RatLPIneq.enc IntLPIneq.enc := by
  let augRow : RatLPIneq × ℕ → List ℚ := fun p ↦
    ((List.range p.1.numCols).map fun j ↦ (p.1.rows.getD p.2 []).getD j 0) ++ [p.1.rhs.getD p.2 0]
  have haugRow : ComputableInPolyTime augRow (encPair RatLPIneq.enc encUnary) (encList encRat) := by
    dsimp only [augRow]
    have hnorm : ComputableInPolyTime
        (fun p : RatLPIneq × ℕ ↦
          (List.range p.1.numCols).map fun j ↦ (p.1.rows.getD p.2 []).getD j 0)
        (encPair RatLPIneq.enc encUnary) (encList encRat) :=
      mapWithInput (unary_range' (by fun_prop)) (by fun_prop)
    have hrhs_el : ComputableInPolyTime (fun p : RatLPIneq × ℕ ↦ p.1.rhs.getD p.2 0)
        (encPair RatLPIneq.enc encUnary) encRat := by fun_prop
    have hrhs : ComputableInPolyTime (fun p : RatLPIneq × ℕ ↦ [p.1.rhs.getD p.2 0])
        (encPair RatLPIneq.enc encUnary) (encList encRat) :=
      (ComputableInPolyTime.cons encRat).comp (hrhs_el.prod (const []))
    exact listAppend' hnorm hrhs
  have haugRows : ComputableInPolyTime
      (fun P : RatLPIneq ↦ (List.range P.numRows).map fun i ↦
        Cslib.LinearAlgebra.clearRow (augRow (P, i)))
      RatLPIneq.enc (encList (encList encIntBin)) :=
    mapWithInput (unary_range' (by fun_prop)) (clearRow_poly_local.comp haugRow)
  have hrows : ComputableInPolyTime
      (fun P : RatLPIneq ↦
        ((List.range P.numRows).map fun i ↦
          Cslib.LinearAlgebra.clearRow (augRow (P, i))).map fun r ↦ r.take P.numCols)
      RatLPIneq.enc (encList (encList encIntBin)) :=
    mapWithInput haugRows
      (listTakeWithInput (snd _ _) (RatLPIneq.enc_numCols_polyTime (fst _ _)))
  have hrhs : ComputableInPolyTime
      (fun P : RatLPIneq ↦
        ((List.range P.numRows).map fun i ↦
          Cslib.LinearAlgebra.clearRow (augRow (P, i))).map fun r ↦ r.getD P.numCols 0)
      RatLPIneq.enc (encList encIntBin) :=
    mapWithInput haugRows
      (listGetDWithInput (snd _ _) (RatLPIneq.enc_numCols_polyTime (fst _ _)) (0 : ℤ))
  have hmk : ComputableInPolyTime
      (fun P : RatLPIneq ↦
        ({ numRows := P.numRows
           numCols := P.numCols
           rows := ((List.range P.numRows).map fun i ↦
             Cslib.LinearAlgebra.clearRow (augRow (P, i))).map fun r ↦ r.take P.numCols
           rhs := ((List.range P.numRows).map fun i ↦
             Cslib.LinearAlgebra.clearRow (augRow (P, i))).map fun r ↦
             r.getD P.numCols 0 } : IntLPIneq))
      RatLPIneq.enc IntLPIneq.enc := by
    fun_prop
  exact hmk.of_enc_eq fun P ↦ congrArg IntLPIneq.enc (clearRatLP_eq_mk P)

private theorem intLPNormRow_poly :
    ComputableInPolyTime (fun p : IntLPIneq × ℕ ↦ intLPNormRow p.1 p.2)
      (encPair IntLPIneq.enc encUnary) (encList encIntBin) := by
  exact mapWithInput (unary_range' (by fun_prop)) (by fun_prop)

private theorem tightenedLP_poly :
    ComputableInPolyTime (fun p : IntLPIneq × List ℕ ↦ tightenedLP p.1 p.2)
      (encPair IntLPIneq.enc (encList encUnary)) IntLPIneq.enc := by
  have hP_proj : ComputableInPolyTime (fun q : (IntLPIneq × List ℕ) × ℕ ↦ q.1.1)
      (encPair (encPair IntLPIneq.enc (encList encUnary)) encUnary) IntLPIneq.enc :=
    (fst IntLPIneq.enc (encList encUnary)).comp (fst _ _)
  have h1 : ComputableInPolyTime
      (fun p : IntLPIneq × List ℕ ↦ (List.range p.1.numRows).map (intLPNormRow p.1))
      (encPair IntLPIneq.enc (encList encUnary)) (encList (encList encIntBin)) :=
    mapWithInput (unary_range' (by fun_prop)) (intLPNormRow_poly.comp (hP_proj.prod (snd _ _)))
  have hnegRow : ComputableInPolyTime
      (fun r : List ℤ ↦ r.map (-·)) (encList encIntBin) (encList encIntBin) :=
    mapWithInput (id') (by fun_prop)
  have h2 : ComputableInPolyTime
      (fun p : IntLPIneq × List ℕ ↦ p.2.map fun k ↦ (intLPNormRow p.1 k).map (-·))
      (encPair IntLPIneq.enc (encList encUnary)) (encList (encList encIntBin)) :=
    mapWithInput (snd _ _) (hnegRow.comp (intLPNormRow_poly.comp (hP_proj.prod (snd _ _))))
  have hr1 : ComputableInPolyTime
      (fun p : IntLPIneq × List ℕ ↦ (List.range p.1.numRows).map fun i ↦ p.1.rhs.getD i 0)
      (encPair IntLPIneq.enc (encList encUnary)) (encList encIntBin) :=
    mapWithInput (unary_range' (by fun_prop)) (by fun_prop)
  have hr2 : ComputableInPolyTime
      (fun p : IntLPIneq × List ℕ ↦ p.2.map fun k ↦ -(p.1.rhs.getD k 0))
      (encPair IntLPIneq.enc (encList encUnary)) (encList encIntBin) :=
    mapWithInput (snd _ _) (by fun_prop)
  exact IntLPIneq.enc_mk_polyTime (by fun_prop) (by fun_prop) (listAppend' h1 h2)
    (listAppend' hr1 hr2)

private theorem findTightRows_poly :
    ComputableInPolyTime findTightRows IntLPIneq.enc (encList encUnary) := by
  have hstep : ComputableInPolyTime
      (fun p : (IntLPIneq × List ℕ) × ℕ ↦ tightenStep p.1.1 p.1.2 p.2)
      (encPair (encPair IntLPIneq.enc (encList encUnary)) encUnary) (encList encUnary) := by
    have hP_proj : ComputableInPolyTime (fun p : (IntLPIneq × List ℕ) × ℕ ↦ p.1.1)
        (encPair (encPair IntLPIneq.enc (encList encUnary)) encUnary) IntLPIneq.enc :=
      (fst IntLPIneq.enc (encList encUnary)).comp (fst _ _)
    have happ : ComputableInPolyTime
        (fun p : (IntLPIneq × List ℕ) × ℕ ↦ p.1.2 ++ [p.2])
        (encPair (encPair IntLPIneq.enc (encList encUnary)) encUnary) (encList encUnary) :=
      listAppend' (by fun_prop)
        ((ComputableInPolyTime.cons encUnary).comp ((snd _ _).prod (const [])))
    have hcond : ComputableInPolyTime
        (fun p : (IntLPIneq × List ℕ) × ℕ ↦ lpFeasible (tightenedLP p.1.1 (p.1.2 ++ [p.2])))
        (encPair (encPair IntLPIneq.enc (encList encUnary)) encUnary) encBool :=
      lpFeasible_poly.comp (tightenedLP_poly.comp (hP_proj.prod happ))
    exact hcond.ite happ (by fun_prop)
  have hnumRows_le : ∀ P : IntLPIneq, P.numRows ≤ (IntLPIneq.enc P).length := fun P ↦ by
    have h := length_le_encPair_left encUnary
      (encPair encUnary (encPair (encList (encList encIntBin)) (encList encIntBin)))
      (P.numRows, P.numCols, P.rows, P.rhs)
    rw [← IntLPIneq.enc_apply] at h
    simpa only [encUnary_apply, List.length_replicate] using h
  have hpoly : PolyBounded (fun P : IntLPIneq ↦ (IntLPIneq.enc P).length)
      (fun P ↦ P.numRows * (2 * P.numRows + 1)) := by
    have h1 : PolyBounded (fun P : IntLPIneq ↦ (IntLPIneq.enc P).length)
        (fun P ↦ P.numRows) := PolyBounded.self.mono hnumRows_le
    exact h1.mul (((PolyBounded.const 2).mul h1).add (.const 1))
  refine (ComputableInPolyTime.foldlWith_spec
    (encP := IntLPIneq.enc) (encA := encUnary) (encB := encList encUnary)
    (par := fun P ↦ P) (list := fun P ↦ List.range P.numRows) (init := fun _ ↦ [])
    (step := fun P tight i ↦ tightenStep P tight i)
    (.id') (unary_range' (by fun_prop)) (.const []) hstep
    (fun P consumed tight ↦ tight.length ≤ consumed.length ∧ ∀ k ∈ tight, k < P.numRows)
    (fun _ ↦ ⟨le_rfl, fun _ h ↦ (by cases h)⟩)
    (fun P consumed tight i hpre ⟨hlen, hbd⟩ ↦ by
      have hi_lt : i < P.numRows := List.mem_range.mp (hpre.subset (by simp))
      refine ⟨(tightenStep_length_le P tight i).trans (by simp; omega), fun k hk ↦ ?_⟩
      rcases mem_tightenStep_subset P tight i k hk with h1 | rfl
      · exact hbd k h1
      · exact hi_lt)
    hpoly
    (fun P consumed tight hpre ⟨hlen, hbd⟩ ↦ by
      have hc_le : consumed.length ≤ P.numRows := by
        have := hpre.length_le; simpa using this
      refine (length_encList_le encUnary tight (b := P.numRows) fun k hk ↦ ?_).trans
        (Nat.mul_le_mul_right _ (hlen.trans hc_le))
      simpa only [encUnary_apply, List.length_replicate] using (hbd k hk).le)).1

private theorem tightEqSystem_poly :
    ComputableInPolyTime (fun p : IntLPIneq × List ℕ ↦ tightEqSystem p.1 p.2)
      (encPair IntLPIneq.enc (encList encUnary)) Cslib.LinearAlgebra.LinearSystemInput.enc := by
  have hP_proj : ComputableInPolyTime (fun q : (IntLPIneq × List ℕ) × ℕ ↦ q.1.1)
      (encPair (encPair IntLPIneq.enc (encList encUnary)) encUnary) IntLPIneq.enc :=
    (fst IntLPIneq.enc (encList encUnary)).comp (fst _ _)
  have hcastRow : ComputableInPolyTime
      (fun r : List ℤ ↦ r.map (Int.cast : ℤ → ℚ)) (encList encIntBin) (encList encRat) :=
    mapWithInput (id') (rat_intCast.comp (snd _ _))
  have hrows : ComputableInPolyTime
      (fun p : IntLPIneq × List ℕ ↦ p.2.map fun k ↦ (intLPNormRow p.1 k).map (Int.cast : ℤ → ℚ))
      (encPair IntLPIneq.enc (encList encUnary)) (encList (encList encRat)) :=
    mapWithInput (snd _ _) (hcastRow.comp (intLPNormRow_poly.comp (hP_proj.prod (snd _ _))))
  have hrhs : ComputableInPolyTime
      (fun p : IntLPIneq × List ℕ ↦ p.2.map fun k ↦ (p.1.rhs.getD k 0 : ℚ))
      (encPair IntLPIneq.enc (encList encUnary)) (encList encRat) :=
    mapWithInput (snd _ _) (rat_intCast.comp (by fun_prop))
  have hmat : ComputableInPolyTime
      (fun p : IntLPIneq × List ℕ ↦
        ({ numRows := p.2.length
           numCols := p.1.numCols
           rows := p.2.map fun k ↦ (intLPNormRow p.1 k).map (Int.cast : ℤ → ℚ) } :
          Cslib.LinearAlgebra.RatTable))
      (encPair IntLPIneq.enc (encList encUnary)) Cslib.LinearAlgebra.RatTable.enc :=
    Cslib.LinearAlgebra.RatTable.enc_mk_polyTime (by fun_prop) (by fun_prop) hrows
  exact Cslib.LinearAlgebra.LinearSystemInput.enc_mk_polyTime hmat hrhs

/-- `lpFindSolution` is computable in polynomial time on multi-tape Turing machines. -/
theorem lpFindSolution_poly :
    ComputableInPolyTime lpFindSolution IntLPIneq.enc (encOption (encList encRat)) := by
  have hsolve : ComputableInPolyTime
      (fun P : IntLPIneq ↦
        (Cslib.LinearAlgebra.ratSolve (tightEqSystem P (findTightRows P))).solution)
      IntLPIneq.enc (encOption (encList encRat)) :=
    Cslib.LinearAlgebra.LinearSolveResult.enc_solution_polyTime
      (Cslib.LinearAlgebra.ratSolve_computableInPolyTime.comp
        (tightEqSystem_poly.comp ((id' (encIn := IntLPIneq.enc)).prod findTightRows_poly)))
  exact lpFeasible_poly.ite hsolve (const none)

private theorem primalDualLP_poly :
    ComputableInPolyTime (fun p : IntLPIneq × List ℤ ↦ primalDualLP p.1 p.2)
      (encPair IntLPIneq.enc (encList encIntBin)) IntLPIneq.enc := by
  have hentry : ComputableInPolyTime
      (fun q : ((IntLPIneq × List ℤ) × ℕ) × ℕ ↦ primalDualEntry q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair IntLPIneq.enc (encList encIntBin)) encUnary) encUnary)
      encIntBin := by
    change ComputableInPolyTime
      (fun q : ((IntLPIneq × List ℤ) × ℕ) × ℕ ↦
        let m := q.1.1.1.numRows
        let n := q.1.1.1.numCols
        if q.1.2 < m then
          if q.2 < n then (q.1.1.1.rows.getD q.1.2 []).getD q.2 0 else 0
        else if q.1.2 < m + m then
          let i' := q.1.2 - m
          if q.2 == n + i' then -1 else 0
        else if q.1.2 < m + m + n then
          let j := q.1.2 - (m + m)
          if q.2 < n then 0 else (q.1.1.1.rows.getD (q.2 - n) []).getD j 0
        else if q.1.2 < m + m + n + n then
          let j := q.1.2 - (m + m + n)
          if q.2 < n then 0 else -((q.1.1.1.rows.getD (q.2 - n) []).getD j 0)
        else
          if q.2 < n then -(q.1.1.2.getD q.2 0) else q.1.1.1.rhs.getD (q.2 - n) 0) _ _
    dsimp only
    fun_prop
  have hrhsFn : ComputableInPolyTime
      (fun q : (IntLPIneq × List ℤ) × ℕ ↦ primalDualRhs q.1.1 q.1.2 q.2)
      (encPair (encPair IntLPIneq.enc (encList encIntBin)) encUnary) encIntBin := by
    change ComputableInPolyTime
      (fun q : (IntLPIneq × List ℤ) × ℕ ↦
        let m := q.1.1.numRows
        let n := q.1.1.numCols
        if q.2 < m then q.1.1.rhs.getD q.2 0
        else if q.2 < m + m then 0
        else if q.2 < m + m + n then q.1.2.getD (q.2 - (m + m)) 0
        else if q.2 < m + m + n + n then -(q.1.2.getD (q.2 - (m + m + n)) 0)
        else 0) _ _
    dsimp only
    fun_prop
  have hrows : ComputableInPolyTime
      (fun p : IntLPIneq × List ℤ ↦
        (List.range (p.1.numRows + p.1.numRows + p.1.numCols + p.1.numCols + 1)).map fun i ↦
          (List.range (p.1.numCols + p.1.numRows)).map fun k ↦ primalDualEntry p.1 p.2 i k)
      (encPair IntLPIneq.enc (encList encIntBin)) (encList (encList encIntBin)) :=
    mapWithInput (unary_range' (by fun_prop))
      (mapWithInput (unary_range' (by fun_prop)) hentry)
  have hrhs : ComputableInPolyTime
      (fun p : IntLPIneq × List ℤ ↦
        (List.range (p.1.numRows + p.1.numRows + p.1.numCols + p.1.numCols + 1)).map fun i ↦
          primalDualRhs p.1 p.2 i)
      (encPair IntLPIneq.enc (encList encIntBin)) (encList encIntBin) :=
    mapWithInput (unary_range' (by fun_prop)) hrhsFn
  exact IntLPIneq.enc_mk_polyTime (by fun_prop) (by fun_prop) hrows hrhs

/-- `lpOptimize` is computable in polynomial time on multi-tape Turing machines. -/
theorem lpOptimize_poly :
    ComputableInPolyTime (fun p : IntLPIneq × List ℤ ↦ lpOptimize p.1 p.2)
      (encPair IntLPIneq.enc (encList encIntBin)) (encOption (encList encRat)) := by
  have hopt : ComputableInPolyTime
      (fun p : IntLPIneq × List ℤ ↦
        (lpFindSolution (primalDualLP p.1 p.2)).elim none fun xy ↦ some (xy.take p.1.numCols))
      (encPair IntLPIneq.enc (encList encIntBin)) (encOption (encList encRat)) :=
    optionElimWithInput (lpFindSolution_poly.comp primalDualLP_poly) (const none)
      ((optionSome (encList encRat)).comp
        (listTakeWithInput (snd _ _) (by fun_prop)))
  exact hopt.of_enc_eq fun p ↦ congrArg (encOption (encList encRat)) <| by
    rw [lpOptimize_eq_map]
    cases lpFindSolution (primalDualLP p.1 p.2) <;> rfl

/-- `ratLpFeasible` is computable in polynomial time on multi-tape Turing machines. -/
theorem ratLpFeasible_poly :
    ComputableInPolyTime ratLpFeasible RatLPIneq.enc encBool :=
  lpFeasible_poly.comp clearRatLP_poly

/-- `ratLpFindSolution` is computable in polynomial time on multi-tape Turing machines. -/
theorem ratLpFindSolution_poly :
    ComputableInPolyTime ratLpFindSolution RatLPIneq.enc (encOption (encList encRat)) :=
  lpFindSolution_poly.comp clearRatLP_poly

/-- `ratLpOptimize` is computable in polynomial time on multi-tape Turing machines. -/
theorem ratLpOptimize_poly :
    ComputableInPolyTime (fun p : RatLPIneq × List ℚ ↦ ratLpOptimize p.1 p.2)
      (encPair RatLPIneq.enc (encList encRat)) (encOption (encList encRat)) := by
  have hcNorm : ComputableInPolyTime
      (fun p : RatLPIneq × List ℚ ↦ (List.range p.1.numCols).map fun j ↦ p.2.getD j 0)
      (encPair RatLPIneq.enc (encList encRat)) (encList encRat) :=
    mapWithInput (unary_range' (by fun_prop)) (by fun_prop)
  exact lpOptimize_poly.comp ((clearRatLP_poly.comp (fst _ _)).prod
    (clearRow_poly_local.comp hcNorm))

/-- `lpHasNegRay` is computable in polynomial time on multi-tape Turing machines. -/
theorem lpHasNegRay_poly :
    ComputableInPolyTime lpHasNegRay EqILPInput.enc encBool := by
  have hentry : ComputableInPolyTime
      (fun q : (EqILPInput × ℕ) × ℕ ↦ eqNegRayEntry q.1.1 q.1.2 q.2)
      (encPair (encPair EqILPInput.enc encUnary) encUnary) encIntBin := by
    unfold eqNegRayEntry; dsimp only; fun_prop
  have hray : ComputableInPolyTime eqNegRayLP EqILPInput.enc IntLPIneq.enc := by
    unfold eqNegRayLP; dsimp only
    have hrows : ComputableInPolyTime
        (fun P : EqILPInput ↦
          (List.range (P.numRows + P.numRows + P.numCols + 1)).map fun i ↦
            (List.range P.numCols).map fun j ↦ eqNegRayEntry P i j)
        EqILPInput.enc (encList (encList encIntBin)) :=
      mapWithInput (unary_range' (by fun_prop))
        (mapWithInput (unary_range' (by fun_prop)) hentry)
    have hrhs : ComputableInPolyTime
        (fun P : EqILPInput ↦
          (List.range (P.numRows + P.numRows + P.numCols + 1)).map fun i ↦
            if i < P.numRows + P.numRows + P.numCols then (0 : ℤ) else -1)
        EqILPInput.enc (encList encIntBin) :=
      mapWithInput (unary_range' (by fun_prop)) (by fun_prop)
    exact IntLPIneq.enc_mk_polyTime (by fun_prop) (by fun_prop) hrows hrhs
  exact lpFeasible_poly.comp hray

end PolyTimeCerts

end Papers.arxiv_2409_03681
