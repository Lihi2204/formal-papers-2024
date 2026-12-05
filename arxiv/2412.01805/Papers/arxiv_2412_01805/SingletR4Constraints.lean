module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Liebert, Federico Castillo,
   Jean-Philippe Labbé, Tomasz Maciazek, Christian Schilling, "Solving one-body ensemble
   N-representability problems with spin", arXiv:2412.01805 (v1),
   https://arxiv.org/abs/2412.01805v1, DOI: https://doi.org/10.22331/q-2025-12-02-1921. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_01805.SingletPolytopeConstraints

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Singlet Spectral Polytope V-Representation (`S = 0`, `r = 4`)

Formalization of the eight generating vertices and V-representation of the singlet (`S = 0`)
spectral polytope for `r = 4` from Section 4.4 (`Eq. (37)`) and Appendix A.2 of
Liebert–Castillo–Labbé–Maciazek–Schilling (`arXiv:2412.01805v1`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`). The H-representation equivalence and hierarchy
reduction live in `SingletR4HRep.lean`.

1. **Generating vertices (`Eq. (37)`)**: `singletV4_1`–`singletV4_8`, patch-vector forms, and
   exact prefix-sum evaluations (`singletV4_1_prefixSum`–`singletV4_8_prefixSum`). Note that the
   third nonzero coordinate `2 - 2 * w 0 - w 1 - w 2` of `singletV4_5` repairs the typographic
   missing subscript in `w-spin-v5quantum.tex:609`.
2. **V-representation completeness**: `generatingVertices_singlet_four` showing that under
   `Even N`, `6 ≤ N`, `N / 2 + 3 ≤ d`, and `w 0 + w 1 + w 2 + w 3 = 1`, the generating vertices
   of `Σ_{N,0}(w)` for `r = 4` are precisely `{singletV4_1, ..., singletV4_8}`.

## Main declarations

* `Papers.arxiv_2412_01805.singletV4_1`–`singletV4_8`,
  `Papers.arxiv_2412_01805.singletV4_1_prefixSum`–`singletV4_8_prefixSum`.
* `Papers.arxiv_2412_01805.generatingVertices_singlet_four`.

## Source correspondence

* `w-spin-v5quantum.tex` (`arXiv:2412.01805v1`), Section 4.4
  (`\label{sec:singlet}`, Eq. (37)) and Appendix A.2.

## Formalization Notes

* `w-spin-v5quantum.tex:609` prints `2-2w_1-w-2-w_3` for the third nonzero entry of `v^{(5)}`;
  `singletV4_5` implements the valid value `2 - 2 * w 0 - w 1 - w 2` (see
  `erratum_singletV4_5_typo_witness` in `SingletR4HRep.lean`).
-/

public section

namespace Papers.arxiv_2412_01805

open Finset

section SingletR4Vertices

/-- First generating vertex `(2,...,2, 1+w 0, w 1, w 2, 1-w 0-w 1-w 2, 0,...)` of
`Σ_{N,0}(w)` for `r = 4` (`Eq. (37)`, lineup `(c₀, c₁, c₂a, c₃a)`). -/
def singletV4_1 (N d : ℕ) (w : Fin 4 → ℝ) : Fin d → ℝ :=
  fun i ↦ if i.1 < N / 2 - 1 then 2
    else if i.1 = N / 2 - 1 then 1 + w 0
    else if i.1 = N / 2 then w 1
    else if i.1 = N / 2 + 1 then w 2
    else if i.1 = N / 2 + 2 then 1 - w 0 - w 1 - w 2
    else 0

/-- Definitional expansion of `singletV4_1`. -/
theorem singletV4_1_def (N d : ℕ) (w : Fin 4 → ℝ) :
    singletV4_1 N d w = fun i ↦ if i.1 < N / 2 - 1 then 2
      else if i.1 = N / 2 - 1 then 1 + w 0
      else if i.1 = N / 2 then w 1
      else if i.1 = N / 2 + 1 then w 2
      else if i.1 = N / 2 + 2 then 1 - w 0 - w 1 - w 2
      else 0 := by
  delta singletV4_1; rfl

/-- Coordinate evaluation of `singletV4_1`. -/
@[simp, grind =]
theorem singletV4_1_apply (N d : ℕ) (w : Fin 4 → ℝ) (i : Fin d) :
    singletV4_1 N d w i = if i.1 < N / 2 - 1 then 2
      else if i.1 = N / 2 - 1 then 1 + w 0
      else if i.1 = N / 2 then w 1
      else if i.1 = N / 2 + 1 then w 2
      else if i.1 = N / 2 + 2 then 1 - w 0 - w 1 - w 2
      else 0 := by
  rw [singletV4_1_def]

/-- Second generating vertex `(2,...,2, 2w 0+w 1+w 2, 2-2w 0-w 1-2w 2, w 2, 0,...)` of
`Σ_{N,0}(w)` for `r = 4` (`Eq. (37)`, lineup `(c₀, c₁, c₂a, c₂b)`). -/
def singletV4_2 (N d : ℕ) (w : Fin 4 → ℝ) : Fin d → ℝ :=
  fun i ↦ if i.1 < N / 2 - 1 then 2
    else if i.1 = N / 2 - 1 then 2 * w 0 + w 1 + w 2
    else if i.1 = N / 2 then 2 - 2 * w 0 - w 1 - 2 * w 2
    else if i.1 = N / 2 + 1 then w 2
    else 0

/-- Definitional expansion of `singletV4_2`. -/
theorem singletV4_2_def (N d : ℕ) (w : Fin 4 → ℝ) :
    singletV4_2 N d w = fun i ↦ if i.1 < N / 2 - 1 then 2
      else if i.1 = N / 2 - 1 then 2 * w 0 + w 1 + w 2
      else if i.1 = N / 2 then 2 - 2 * w 0 - w 1 - 2 * w 2
      else if i.1 = N / 2 + 1 then w 2
      else 0 := by
  delta singletV4_2; rfl

/-- Coordinate evaluation of `singletV4_2`. -/
@[simp, grind =]
theorem singletV4_2_apply (N d : ℕ) (w : Fin 4 → ℝ) (i : Fin d) :
    singletV4_2 N d w i = if i.1 < N / 2 - 1 then 2
      else if i.1 = N / 2 - 1 then 2 * w 0 + w 1 + w 2
      else if i.1 = N / 2 then 2 - 2 * w 0 - w 1 - 2 * w 2
      else if i.1 = N / 2 + 1 then w 2
      else 0 := by
  rw [singletV4_2_def]

/-- Third generating vertex `(2,...,2, 1+w 0-w 2, w 1+2w 2, 1-w 0-w 1-w 2, 0,...)` of
`Σ_{N,0}(w)` for `r = 4` (`Eq. (37)`, lineup `(c₀, c₁, c₂b, c₂a)`). -/
def singletV4_3 (N d : ℕ) (w : Fin 4 → ℝ) : Fin d → ℝ :=
  fun i ↦ if i.1 < N / 2 - 1 then 2
    else if i.1 = N / 2 - 1 then 1 + w 0 - w 2
    else if i.1 = N / 2 then w 1 + 2 * w 2
    else if i.1 = N / 2 + 1 then 1 - w 0 - w 1 - w 2
    else 0

/-- Definitional expansion of `singletV4_3`. -/
theorem singletV4_3_def (N d : ℕ) (w : Fin 4 → ℝ) :
    singletV4_3 N d w = fun i ↦ if i.1 < N / 2 - 1 then 2
      else if i.1 = N / 2 - 1 then 1 + w 0 - w 2
      else if i.1 = N / 2 then w 1 + 2 * w 2
      else if i.1 = N / 2 + 1 then 1 - w 0 - w 1 - w 2
      else 0 := by
  delta singletV4_3; rfl

/-- Coordinate evaluation of `singletV4_3`. -/
@[simp, grind =]
theorem singletV4_3_apply (N d : ℕ) (w : Fin 4 → ℝ) (i : Fin d) :
    singletV4_3 N d w i = if i.1 < N / 2 - 1 then 2
      else if i.1 = N / 2 - 1 then 1 + w 0 - w 2
      else if i.1 = N / 2 then w 1 + 2 * w 2
      else if i.1 = N / 2 + 1 then 1 - w 0 - w 1 - w 2
      else 0 := by
  rw [singletV4_3_def]

/-- Fourth generating vertex `(2,...,2, 1+w 0+w 1+w 2, 2-w 1-2w 2, 1-w 0+w 2, 0,...)` of
`Σ_{N,0}(w)` for `r = 4` (`Eq. (37)`, lineup `(c₀, c₁, c₂b, c₂c)`). -/
def singletV4_4 (N d : ℕ) (w : Fin 4 → ℝ) : Fin d → ℝ :=
  fun i ↦ if i.1 < N / 2 - 2 then 2
    else if i.1 = N / 2 - 2 then 1 + w 0 + w 1 + w 2
    else if i.1 = N / 2 - 1 then 2 - w 1 - 2 * w 2
    else if i.1 = N / 2 then 1 - w 0 + w 2
    else 0

/-- Definitional expansion of `singletV4_4`. -/
theorem singletV4_4_def (N d : ℕ) (w : Fin 4 → ℝ) :
    singletV4_4 N d w = fun i ↦ if i.1 < N / 2 - 2 then 2
      else if i.1 = N / 2 - 2 then 1 + w 0 + w 1 + w 2
      else if i.1 = N / 2 - 1 then 2 - w 1 - 2 * w 2
      else if i.1 = N / 2 then 1 - w 0 + w 2
      else 0 := by
  delta singletV4_4; rfl

/-- Coordinate evaluation of `singletV4_4`. -/
@[simp, grind =]
theorem singletV4_4_apply (N d : ℕ) (w : Fin 4 → ℝ) (i : Fin d) :
    singletV4_4 N d w i = if i.1 < N / 2 - 2 then 2
      else if i.1 = N / 2 - 2 then 1 + w 0 + w 1 + w 2
      else if i.1 = N / 2 - 1 then 2 - w 1 - 2 * w 2
      else if i.1 = N / 2 then 1 - w 0 + w 2
      else 0 := by
  rw [singletV4_4_def]

/-- Fifth generating vertex `(2,...,2, 2-w 2, 2w 0+w 1+2w 2, 2-2w 0-w 1-w 2, 0,...)` of
`Σ_{N,0}(w)` for `r = 4` (`Eq. (37)`, lineup `(c₀, c₁, c₂c, c₂b)`). -/
def singletV4_5 (N d : ℕ) (w : Fin 4 → ℝ) : Fin d → ℝ :=
  fun i ↦ if i.1 < N / 2 - 2 then 2
    else if i.1 = N / 2 - 2 then 2 - w 2
    else if i.1 = N / 2 - 1 then 2 * w 0 + w 1 + 2 * w 2
    else if i.1 = N / 2 then 2 - 2 * w 0 - w 1 - w 2
    else 0

/-- Definitional expansion of `singletV4_5`. -/
theorem singletV4_5_def (N d : ℕ) (w : Fin 4 → ℝ) :
    singletV4_5 N d w = fun i ↦ if i.1 < N / 2 - 2 then 2
      else if i.1 = N / 2 - 2 then 2 - w 2
      else if i.1 = N / 2 - 1 then 2 * w 0 + w 1 + 2 * w 2
      else if i.1 = N / 2 then 2 - 2 * w 0 - w 1 - w 2
      else 0 := by
  delta singletV4_5; rfl

/-- Coordinate evaluation of `singletV4_5`. -/
@[simp, grind =]
theorem singletV4_5_apply (N d : ℕ) (w : Fin 4 → ℝ) (i : Fin d) :
    singletV4_5 N d w i = if i.1 < N / 2 - 2 then 2
      else if i.1 = N / 2 - 2 then 2 - w 2
      else if i.1 = N / 2 - 1 then 2 * w 0 + w 1 + 2 * w 2
      else if i.1 = N / 2 then 2 - 2 * w 0 - w 1 - w 2
      else 0 := by
  rw [singletV4_5_def]

/-- Sixth generating vertex `(2,...,2, 1+w 0+w 1+w 2, 2-w 1-w 2, 1-w 0-w 2, w 2, 0,...)` of
`Σ_{N,0}(w)` for `r = 4` (`Eq. (37)`, lineup `(c₀, c₁, c₂a, c₂c)`). -/
def singletV4_6 (N d : ℕ) (w : Fin 4 → ℝ) : Fin d → ℝ :=
  fun i ↦ if i.1 < N / 2 - 2 then 2
    else if i.1 = N / 2 - 2 then 1 + w 0 + w 1 + w 2
    else if i.1 = N / 2 - 1 then 2 - w 1 - w 2
    else if i.1 = N / 2 then 1 - w 0 - w 2
    else if i.1 = N / 2 + 1 then w 2
    else 0

/-- Definitional expansion of `singletV4_6`. -/
theorem singletV4_6_def (N d : ℕ) (w : Fin 4 → ℝ) :
    singletV4_6 N d w = fun i ↦ if i.1 < N / 2 - 2 then 2
      else if i.1 = N / 2 - 2 then 1 + w 0 + w 1 + w 2
      else if i.1 = N / 2 - 1 then 2 - w 1 - w 2
      else if i.1 = N / 2 then 1 - w 0 - w 2
      else if i.1 = N / 2 + 1 then w 2
      else 0 := by
  delta singletV4_6; rfl

/-- Coordinate evaluation of `singletV4_6`. -/
@[simp, grind =]
theorem singletV4_6_apply (N d : ℕ) (w : Fin 4 → ℝ) (i : Fin d) :
    singletV4_6 N d w i = if i.1 < N / 2 - 2 then 2
      else if i.1 = N / 2 - 2 then 1 + w 0 + w 1 + w 2
      else if i.1 = N / 2 - 1 then 2 - w 1 - w 2
      else if i.1 = N / 2 then 1 - w 0 - w 2
      else if i.1 = N / 2 + 1 then w 2
      else 0 := by
  rw [singletV4_6_def]

/-- Seventh generating vertex `(2,...,2, 2-w 2, 1+w 0+w 2, w 1+w 2, 1-w 0-w 1-w 2, 0,...)` of
`Σ_{N,0}(w)` for `r = 4` (`Eq. (37)`, lineup `(c₀, c₁, c₂c, c₂a)`). -/
def singletV4_7 (N d : ℕ) (w : Fin 4 → ℝ) : Fin d → ℝ :=
  fun i ↦ if i.1 < N / 2 - 2 then 2
    else if i.1 = N / 2 - 2 then 2 - w 2
    else if i.1 = N / 2 - 1 then 1 + w 0 + w 2
    else if i.1 = N / 2 then w 1 + w 2
    else if i.1 = N / 2 + 1 then 1 - w 0 - w 1 - w 2
    else 0

/-- Definitional expansion of `singletV4_7`. -/
theorem singletV4_7_def (N d : ℕ) (w : Fin 4 → ℝ) :
    singletV4_7 N d w = fun i ↦ if i.1 < N / 2 - 2 then 2
      else if i.1 = N / 2 - 2 then 2 - w 2
      else if i.1 = N / 2 - 1 then 1 + w 0 + w 2
      else if i.1 = N / 2 then w 1 + w 2
      else if i.1 = N / 2 + 1 then 1 - w 0 - w 1 - w 2
      else 0 := by
  delta singletV4_7; rfl

/-- Coordinate evaluation of `singletV4_7`. -/
@[simp, grind =]
theorem singletV4_7_apply (N d : ℕ) (w : Fin 4 → ℝ) (i : Fin d) :
    singletV4_7 N d w i = if i.1 < N / 2 - 2 then 2
      else if i.1 = N / 2 - 2 then 2 - w 2
      else if i.1 = N / 2 - 1 then 1 + w 0 + w 2
      else if i.1 = N / 2 then w 1 + w 2
      else if i.1 = N / 2 + 1 then 1 - w 0 - w 1 - w 2
      else 0 := by
  rw [singletV4_7_def]

/-- Eighth generating vertex `(2,...,2, 1+w 0+w 1+w 2, 2-w 2, 2-w 1, 1-w 0, 0,...)` of
`Σ_{N,0}(w)` for `r = 4` (`Eq. (37)`, lineup `(c₀, c₁, c₂c, c₃e)`). -/
def singletV4_8 (N d : ℕ) (w : Fin 4 → ℝ) : Fin d → ℝ :=
  fun i ↦ if i.1 < N / 2 - 3 then 2
    else if i.1 = N / 2 - 3 then 1 + w 0 + w 1 + w 2
    else if i.1 = N / 2 - 2 then 2 - w 2
    else if i.1 = N / 2 - 1 then 2 - w 1
    else if i.1 = N / 2 then 1 - w 0
    else 0

/-- Definitional expansion of `singletV4_8`. -/
theorem singletV4_8_def (N d : ℕ) (w : Fin 4 → ℝ) :
    singletV4_8 N d w = fun i ↦ if i.1 < N / 2 - 3 then 2
      else if i.1 = N / 2 - 3 then 1 + w 0 + w 1 + w 2
      else if i.1 = N / 2 - 2 then 2 - w 2
      else if i.1 = N / 2 - 1 then 2 - w 1
      else if i.1 = N / 2 then 1 - w 0
      else 0 := by
  delta singletV4_8; rfl

/-- Coordinate evaluation of `singletV4_8`. -/
@[simp, grind =]
theorem singletV4_8_apply (N d : ℕ) (w : Fin 4 → ℝ) (i : Fin d) :
    singletV4_8 N d w i = if i.1 < N / 2 - 3 then 2
      else if i.1 = N / 2 - 3 then 1 + w 0 + w 1 + w 2
      else if i.1 = N / 2 - 2 then 2 - w 2
      else if i.1 = N / 2 - 1 then 2 - w 1
      else if i.1 = N / 2 then 1 - w 0
      else 0 := by
  rw [singletV4_8_def]

/-- Patch-vector form of `singletV4_1`. -/
theorem singletV4_1_eq_patchVec {N d : ℕ} (hN2 : 2 ≤ N) (w : Fin 4 → ℝ) :
    singletV4_1 N d w =
      patchVec d (N / 2 - 1) 4 ![1 + w 0, w 1, w 2, 1 - w 0 - w 1 - w 2] :=
  eq_patchVec_of_cases (fun i hi ↦ by simp [singletV4_1_apply, hi])
    (fun j i hij ↦ by
      fin_cases j <;> (dsimp at hij; simp only [singletV4_1_apply]
                       split_ifs <;> first | rfl | omega))
    (fun i hi ↦ by
      simp [singletV4_1_apply, show ¬ i.1 < N / 2 - 1 by omega,
        show i.1 ≠ N / 2 - 1 by omega, show i.1 ≠ N / 2 by omega,
        show i.1 ≠ N / 2 + 1 by omega, show i.1 ≠ N / 2 + 2 by omega])

/-- Patch-vector form of `singletV4_2`. -/
theorem singletV4_2_eq_patchVec {N d : ℕ} (hN2 : 2 ≤ N) (w : Fin 4 → ℝ) :
    singletV4_2 N d w =
      patchVec d (N / 2 - 1) 3 ![2 * w 0 + w 1 + w 2, 2 - 2 * w 0 - w 1 - 2 * w 2, w 2] :=
  eq_patchVec_of_cases (fun i hi ↦ by simp [singletV4_2_apply, hi])
    (fun j i hij ↦ by
      fin_cases j <;> (dsimp at hij; simp only [singletV4_2_apply]
                       split_ifs <;> first | rfl | omega))
    (fun i hi ↦ by
      simp [singletV4_2_apply, show ¬ i.1 < N / 2 - 1 by omega,
        show i.1 ≠ N / 2 - 1 by omega, show i.1 ≠ N / 2 by omega,
        show i.1 ≠ N / 2 + 1 by omega])

/-- Patch-vector form of `singletV4_3`. -/
theorem singletV4_3_eq_patchVec {N d : ℕ} (hN2 : 2 ≤ N) (w : Fin 4 → ℝ) :
    singletV4_3 N d w =
      patchVec d (N / 2 - 1) 3 ![1 + w 0 - w 2, w 1 + 2 * w 2, 1 - w 0 - w 1 - w 2] :=
  eq_patchVec_of_cases (fun i hi ↦ by simp [singletV4_3_apply, hi])
    (fun j i hij ↦ by
      fin_cases j <;> (dsimp at hij; simp only [singletV4_3_apply]
                       split_ifs <;> first | rfl | omega))
    (fun i hi ↦ by
      simp [singletV4_3_apply, show ¬ i.1 < N / 2 - 1 by omega,
        show i.1 ≠ N / 2 - 1 by omega, show i.1 ≠ N / 2 by omega,
        show i.1 ≠ N / 2 + 1 by omega])

/-- Patch-vector form of `singletV4_4`. -/
theorem singletV4_4_eq_patchVec {N d : ℕ} (hN4 : 4 ≤ N) (w : Fin 4 → ℝ) :
    singletV4_4 N d w =
      patchVec d (N / 2 - 2) 3 ![1 + w 0 + w 1 + w 2, 2 - w 1 - 2 * w 2, 1 - w 0 + w 2] :=
  eq_patchVec_of_cases (fun i hi ↦ by simp [singletV4_4_apply, hi])
    (fun j i hij ↦ by
      fin_cases j <;> (dsimp at hij; simp only [singletV4_4_apply]
                       split_ifs <;> first | rfl | omega))
    (fun i hi ↦ by
      simp [singletV4_4_apply, show ¬ i.1 < N / 2 - 2 by omega,
        show i.1 ≠ N / 2 - 2 by omega, show i.1 ≠ N / 2 - 1 by omega,
        show i.1 ≠ N / 2 by omega])

/-- Patch-vector form of `singletV4_5`. -/
theorem singletV4_5_eq_patchVec {N d : ℕ} (hN4 : 4 ≤ N) (w : Fin 4 → ℝ) :
    singletV4_5 N d w =
      patchVec d (N / 2 - 2) 3 ![2 - w 2, 2 * w 0 + w 1 + 2 * w 2, 2 - 2 * w 0 - w 1 - w 2] :=
  eq_patchVec_of_cases (fun i hi ↦ by simp [singletV4_5_apply, hi])
    (fun j i hij ↦ by
      fin_cases j <;> (dsimp at hij; simp only [singletV4_5_apply]
                       split_ifs <;> first | rfl | omega))
    (fun i hi ↦ by
      simp [singletV4_5_apply, show ¬ i.1 < N / 2 - 2 by omega,
        show i.1 ≠ N / 2 - 2 by omega, show i.1 ≠ N / 2 - 1 by omega,
        show i.1 ≠ N / 2 by omega])

/-- Patch-vector form of `singletV4_6`. -/
theorem singletV4_6_eq_patchVec {N d : ℕ} (hN4 : 4 ≤ N) (w : Fin 4 → ℝ) :
    singletV4_6 N d w =
      patchVec d (N / 2 - 2) 4 ![1 + w 0 + w 1 + w 2, 2 - w 1 - w 2, 1 - w 0 - w 2, w 2] :=
  eq_patchVec_of_cases (fun i hi ↦ by simp [singletV4_6_apply, hi])
    (fun j i hij ↦ by
      fin_cases j <;> (dsimp at hij; simp only [singletV4_6_apply]
                       split_ifs <;> first | rfl | omega))
    (fun i hi ↦ by
      simp [singletV4_6_apply, show ¬ i.1 < N / 2 - 2 by omega,
        show i.1 ≠ N / 2 - 2 by omega, show i.1 ≠ N / 2 - 1 by omega,
        show i.1 ≠ N / 2 by omega, show i.1 ≠ N / 2 + 1 by omega])

/-- Patch-vector form of `singletV4_7`. -/
theorem singletV4_7_eq_patchVec {N d : ℕ} (hN4 : 4 ≤ N) (w : Fin 4 → ℝ) :
    singletV4_7 N d w =
      patchVec d (N / 2 - 2) 4 ![2 - w 2, 1 + w 0 + w 2, w 1 + w 2, 1 - w 0 - w 1 - w 2] :=
  eq_patchVec_of_cases (fun i hi ↦ by simp [singletV4_7_apply, hi])
    (fun j i hij ↦ by
      fin_cases j <;> (dsimp at hij; simp only [singletV4_7_apply]
                       split_ifs <;> first | rfl | omega))
    (fun i hi ↦ by
      simp [singletV4_7_apply, show ¬ i.1 < N / 2 - 2 by omega,
        show i.1 ≠ N / 2 - 2 by omega, show i.1 ≠ N / 2 - 1 by omega,
        show i.1 ≠ N / 2 by omega, show i.1 ≠ N / 2 + 1 by omega])

/-- Patch-vector form of `singletV4_8`. -/
theorem singletV4_8_eq_patchVec {N d : ℕ} (hN6 : 6 ≤ N) (w : Fin 4 → ℝ) :
    singletV4_8 N d w =
      patchVec d (N / 2 - 3) 4 ![1 + w 0 + w 1 + w 2, 2 - w 2, 2 - w 1, 1 - w 0] :=
  eq_patchVec_of_cases (fun i hi ↦ by simp [singletV4_8_apply, hi])
    (fun j i hij ↦ by
      fin_cases j <;> (dsimp at hij; simp only [singletV4_8_apply]
                       split_ifs <;> first | rfl | omega))
    (fun i hi ↦ by
      simp [singletV4_8_apply, show ¬ i.1 < N / 2 - 3 by omega,
        show i.1 ≠ N / 2 - 3 by omega, show i.1 ≠ N / 2 - 2 by omega,
        show i.1 ≠ N / 2 - 1 by omega, show i.1 ≠ N / 2 by omega])

/-- Prefix sum of `singletV4_1`. -/
theorem singletV4_1_prefixSum {N d : ℕ} (hN : Even N) (hN6 : 6 ≤ N) (hd : N / 2 + 3 ≤ d)
    (w : Fin 4 → ℝ) (m : ℕ) :
    TauCeti.prefixSum m (singletV4_1 N d w) =
      if m < N / 2 then 2 * (m : ℝ)
      else if m = N / 2 then (N : ℝ) - 1 + w 0
      else if m = N / 2 + 1 then (N : ℝ) - 1 + w 0 + w 1
      else if m = N / 2 + 2 then (N : ℝ) - 1 + w 0 + w 1 + w 2
      else (N : ℝ) := by
  rw [singletV4_1_eq_patchVec (by omega), patchVec_prefixSum (by omega),
    two_mul_min_sub_eq hN (by omega) m, Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.val_zero, Fin.val_one,
    Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl, add_zero,
    show N / 2 - 1 + 1 = N / 2 from by omega, show N / 2 - 1 + 2 = N / 2 + 1 from by omega,
    show N / 2 - 1 + 3 = N / 2 + 2 from by omega, Nat.cast_one]
  split_ifs <;> first | omega | ring

/-- Prefix sum of `singletV4_2`. -/
theorem singletV4_2_prefixSum {N d : ℕ} (hN : Even N) (hN6 : 6 ≤ N) (hd : N / 2 + 3 ≤ d)
    (w : Fin 4 → ℝ) (m : ℕ) :
    TauCeti.prefixSum m (singletV4_2 N d w) =
      if m < N / 2 then 2 * (m : ℝ)
      else if m = N / 2 then (N : ℝ) - 2 + 2 * w 0 + w 1 + w 2
      else if m = N / 2 + 1 then (N : ℝ) - w 2
      else (N : ℝ) := by
  rw [singletV4_2_eq_patchVec (by omega), patchVec_prefixSum (by omega),
    two_mul_min_sub_eq hN (by omega) m, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Fin.val_zero, Fin.val_one, Fin.val_two, add_zero,
    show N / 2 - 1 + 1 = N / 2 from by omega, show N / 2 - 1 + 2 = N / 2 + 1 from by omega,
    Nat.cast_one]
  split_ifs <;> first | omega | ring

/-- Prefix sum of `singletV4_3`. -/
theorem singletV4_3_prefixSum {N d : ℕ} (hN : Even N) (hN6 : 6 ≤ N) (hd : N / 2 + 3 ≤ d)
    (w : Fin 4 → ℝ) (m : ℕ) :
    TauCeti.prefixSum m (singletV4_3 N d w) =
      if m < N / 2 then 2 * (m : ℝ)
      else if m = N / 2 then (N : ℝ) - 1 + w 0 - w 2
      else if m = N / 2 + 1 then (N : ℝ) - 1 + w 0 + w 1 + w 2
      else (N : ℝ) := by
  rw [singletV4_3_eq_patchVec (by omega), patchVec_prefixSum (by omega),
    two_mul_min_sub_eq hN (by omega) m, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Fin.val_zero, Fin.val_one, Fin.val_two, add_zero,
    show N / 2 - 1 + 1 = N / 2 from by omega, show N / 2 - 1 + 2 = N / 2 + 1 from by omega,
    Nat.cast_one]
  split_ifs <;> first | omega | ring

/-- Prefix sum of `singletV4_4`. -/
theorem singletV4_4_prefixSum {N d : ℕ} (hN : Even N) (hN6 : 6 ≤ N) (hd : N / 2 + 3 ≤ d)
    (w : Fin 4 → ℝ) (m : ℕ) :
    TauCeti.prefixSum m (singletV4_4 N d w) =
      if m < N / 2 - 1 then 2 * (m : ℝ)
      else if m = N / 2 - 1 then (N : ℝ) - 3 + w 0 + w 1 + w 2
      else if m = N / 2 then (N : ℝ) - 1 + w 0 - w 2
      else (N : ℝ) := by
  rw [singletV4_4_eq_patchVec (by omega), patchVec_prefixSum (by omega),
    two_mul_min_sub_eq hN (by omega) m, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Fin.val_zero, Fin.val_one, Fin.val_two, add_zero,
    show N / 2 - 2 + 1 = N / 2 - 1 from by omega, show N / 2 - 2 + 2 = N / 2 from by omega,
    Nat.cast_two]
  split_ifs <;> first | omega | ring

/-- Prefix sum of `singletV4_5`. -/
theorem singletV4_5_prefixSum {N d : ℕ} (hN : Even N) (hN6 : 6 ≤ N) (hd : N / 2 + 3 ≤ d)
    (w : Fin 4 → ℝ) (m : ℕ) :
    TauCeti.prefixSum m (singletV4_5 N d w) =
      if m < N / 2 - 1 then 2 * (m : ℝ)
      else if m = N / 2 - 1 then (N : ℝ) - 2 - w 2
      else if m = N / 2 then (N : ℝ) - 2 + 2 * w 0 + w 1 + w 2
      else (N : ℝ) := by
  rw [singletV4_5_eq_patchVec (by omega), patchVec_prefixSum (by omega),
    two_mul_min_sub_eq hN (by omega) m, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Fin.val_zero, Fin.val_one, Fin.val_two, add_zero,
    show N / 2 - 2 + 1 = N / 2 - 1 from by omega, show N / 2 - 2 + 2 = N / 2 from by omega,
    Nat.cast_two]
  split_ifs <;> first | omega | ring

/-- Prefix sum of `singletV4_6`. -/
theorem singletV4_6_prefixSum {N d : ℕ} (hN : Even N) (hN6 : 6 ≤ N) (hd : N / 2 + 3 ≤ d)
    (w : Fin 4 → ℝ) (m : ℕ) :
    TauCeti.prefixSum m (singletV4_6 N d w) =
      if m < N / 2 - 1 then 2 * (m : ℝ)
      else if m = N / 2 - 1 then (N : ℝ) - 3 + w 0 + w 1 + w 2
      else if m = N / 2 then (N : ℝ) - 1 + w 0
      else if m = N / 2 + 1 then (N : ℝ) - w 2
      else (N : ℝ) := by
  rw [singletV4_6_eq_patchVec (by omega), patchVec_prefixSum (by omega),
    two_mul_min_sub_eq hN (by omega) m, Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.val_zero, Fin.val_one,
    Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl, add_zero,
    show N / 2 - 2 + 1 = N / 2 - 1 from by omega, show N / 2 - 2 + 2 = N / 2 from by omega,
    show N / 2 - 2 + 3 = N / 2 + 1 from by omega, Nat.cast_two]
  split_ifs <;> first | omega | ring

/-- Prefix sum of `singletV4_7`. -/
theorem singletV4_7_prefixSum {N d : ℕ} (hN : Even N) (hN6 : 6 ≤ N) (hd : N / 2 + 3 ≤ d)
    (w : Fin 4 → ℝ) (m : ℕ) :
    TauCeti.prefixSum m (singletV4_7 N d w) =
      if m < N / 2 - 1 then 2 * (m : ℝ)
      else if m = N / 2 - 1 then (N : ℝ) - 2 - w 2
      else if m = N / 2 then (N : ℝ) - 1 + w 0
      else if m = N / 2 + 1 then (N : ℝ) - 1 + w 0 + w 1 + w 2
      else (N : ℝ) := by
  rw [singletV4_7_eq_patchVec (by omega), patchVec_prefixSum (by omega),
    two_mul_min_sub_eq hN (by omega) m, Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.val_zero, Fin.val_one,
    Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl, add_zero,
    show N / 2 - 2 + 1 = N / 2 - 1 from by omega, show N / 2 - 2 + 2 = N / 2 from by omega,
    show N / 2 - 2 + 3 = N / 2 + 1 from by omega, Nat.cast_two]
  split_ifs <;> first | omega | ring

/-- Prefix sum of `singletV4_8`. -/
theorem singletV4_8_prefixSum {N d : ℕ} (hN : Even N) (hN6 : 6 ≤ N) (hd : N / 2 + 3 ≤ d)
    (w : Fin 4 → ℝ) (m : ℕ) :
    TauCeti.prefixSum m (singletV4_8 N d w) =
      if m < N / 2 - 2 then 2 * (m : ℝ)
      else if m = N / 2 - 2 then (N : ℝ) - 5 + w 0 + w 1 + w 2
      else if m = N / 2 - 1 then (N : ℝ) - 3 + w 0 + w 1
      else if m = N / 2 then (N : ℝ) - 1 + w 0
      else (N : ℝ) := by
  rw [singletV4_8_eq_patchVec hN6, patchVec_prefixSum (by omega),
    two_mul_min_sub_eq hN (by omega) m, Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.val_zero, Fin.val_one,
    Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl, add_zero,
    show N / 2 - 3 + 1 = N / 2 - 2 from by omega, show N / 2 - 3 + 2 = N / 2 - 1 from by omega,
    show N / 2 - 3 + 3 = N / 2 from by omega, show ((3 : ℕ) : ℝ) = 3 by norm_num]
  split_ifs <;> first | omega | ring

end SingletR4Vertices

section SingletR4VRep

private def singletLineup4 {N d : ℕ} (hN : Even N) (hN6 : 6 ≤ N) (hd : N / 2 + 3 ≤ d)
    (c₂ c₃ : SpinConfigState N 0 d) : Fin 4 → SpinConfigState N 0 d :=
  ![singletState (cfgC0 N d hN (by omega)) (cfgC0_spin hN (by omega)).1
      (cfgC0_spin hN (by omega)).2,
    singletState (cfgC1 N d hN (by omega) (by omega)) (cfgC1_spin hN (by omega) (by omega)).1
      (cfgC1_spin hN (by omega) (by omega)).2,
    c₂, c₃]

private lemma cfgC2_pairwise_ne {N d : ℕ} (hN : Even N) (hN6 : 6 ≤ N) (hd : N / 2 + 3 ≤ d) :
    cfgC2a N d hN (by omega) (by omega) ≠ cfgC2b N d hN (by omega) (by omega) ∧
    cfgC2a N d hN (by omega) (by omega) ≠ cfgC2c N d hN (by omega) (by omega) ∧
    cfgC2b N d hN (by omega) (by omega) ≠ cfgC2c N d hN (by omega) (by omega) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;>
    have hocc := congrArg (fun c : OrbitalConfig N d ↦ c.occ ⟨N / 2 - 1, by omega⟩) h <;>
    simp only [cfgC2a_def, cfgC2b_def, cfgC2c_def, mkSingletCfg_occ] at hocc
  · rw [patchOcc_eq_of_add _ (j := 0) rfl,
      patchOcc_eq_of_add _ (j := 0) rfl] at hocc
    norm_num at hocc
  · rw [patchOcc_eq_of_add _ (j := 0) rfl,
      patchOcc_eq_of_add _ (j := 1) (by dsimp; omega)] at hocc
    norm_num at hocc
  · rw [patchOcc_eq_of_add _ (j := 0) rfl,
      patchOcc_eq_of_add _ (j := 1) (by dsimp; omega)] at hocc
    norm_num at hocc

private lemma singletLineup4_valid_of {N d : ℕ} (hN : Even N) (hN6 : 6 ≤ N)
    (hd : N / 2 + 3 ≤ d) (c₂ c₃ : SpinConfigState N 0 d)
    (hm2 : spinMultiplicity 0 c₂.1.1 = 1) (hm3 : spinMultiplicity 0 c₃.1.1 = 1)
    (hlt12 : cfgC1 N d hN (by omega) (by omega) < c₂.1.1)
    (hlt13 : cfgC1 N d hN (by omega) (by omega) < c₃.1.1)
    (hne23 : c₂.1.1 ≠ c₃.1.1)
    (g : Fin (d - 1) → ℝ) (hg : ∀ j, 0 < g j)
    (hlt_23 : ∑ i, ηOfG g i * c₃.1.1.occVec i < ∑ i, ηOfG g i * c₂.1.1.occVec i)
    (hne_2a : c₂.1.1 ≠ cfgC2a N d hN (by omega) (by omega) →
      c₃.1.1 ≠ cfgC2a N d hN (by omega) (by omega) →
      ∑ i, ηOfG g i * (cfgC2a N d hN (by omega) (by omega)).occVec i <
        ∑ i, ηOfG g i * c₃.1.1.occVec i)
    (hne_2b : c₂.1.1 ≠ cfgC2b N d hN (by omega) (by omega) →
      c₃.1.1 ≠ cfgC2b N d hN (by omega) (by omega) →
      ∑ i, ηOfG g i * (cfgC2b N d hN (by omega) (by omega)).occVec i <
        ∑ i, ηOfG g i * c₃.1.1.occVec i)
    (hne_2c : c₂.1.1 ≠ cfgC2c N d hN (by omega) (by omega) →
      c₃.1.1 ≠ cfgC2c N d hN (by omega) (by omega) →
      ∑ i, ηOfG g i * (cfgC2c N d hN (by omega) (by omega)).occVec i <
        ∑ i, ηOfG g i * c₃.1.1.occVec i)
    (hne_3a : c₃.1.1 ≠ cfgC3a N d hN (by omega) hd →
      ∑ i, ηOfG g i * (cfgC3a N d hN (by omega) hd).occVec i < ∑ i, ηOfG g i * c₃.1.1.occVec i)
    (hne_3b : c₃.1.1 ≠ cfgC3b N d hN (by omega) (by omega) →
      ∑ i, ηOfG g i * (cfgC3b N d hN (by omega) (by omega)).occVec i <
        ∑ i, ηOfG g i * c₃.1.1.occVec i)
    (hne_3c : c₃.1.1 ≠ cfgC3c N d hN (by omega) (by omega) →
      ∑ i, ηOfG g i * (cfgC3c N d hN (by omega) (by omega)).occVec i <
        ∑ i, ηOfG g i * c₃.1.1.occVec i)
    (hne_3d : c₃.1.1 ≠ cfgC3d N d hN (by omega) (by omega) →
      ∑ i, ηOfG g i * (cfgC3d N d hN (by omega) (by omega)).occVec i <
        ∑ i, ηOfG g i * c₃.1.1.occVec i)
    (hne_3e : c₃.1.1 ≠ cfgC3e N d hN hN6 (by omega) →
      ∑ i, ηOfG g i * (cfgC3e N d hN hN6 (by omega)).occVec i <
        ∑ i, ηOfG g i * c₃.1.1.occVec i) :
    IsValidLineup (singletLineup4 hN hN6 hd c₂ c₃) := by
  let l := singletLineup4 hN hN6 hd c₂ c₃
  have hl0 : (l 0).1.1 = cfgC0 N d hN (by omega) := by
    dsimp [l, singletLineup4]; rw [singletState_cfg]
  have hl1 : (l 1).1.1 = cfgC1 N d hN (by omega) (by omega) := by
    dsimp [l, singletLineup4]; rw [singletState_cfg]
  have hl2 : (l 2).1.1 = c₂.1.1 := rfl
  have hl3 : (l 3).1.1 = c₃.1.1 := rfl
  have hlt01 := singlet_strict_order hN (by omega) (show N / 2 + 1 ≤ d by omega)
  have hAnti := ηOfG_strictAnti hg
  have h01 : (l 0).1.1 ≠ (l 1).1.1 := by rw [hl0, hl1]; exact hlt01.ne
  have h02 : (l 0).1.1 ≠ (l 2).1.1 := by rw [hl0, hl2]; exact (hlt01.trans hlt12).ne
  have h03 : (l 0).1.1 ≠ (l 3).1.1 := by rw [hl0, hl3]; exact (hlt01.trans hlt13).ne
  have h12 : (l 1).1.1 ≠ (l 2).1.1 := by rw [hl1, hl2]; exact hlt12.ne
  have h13 : (l 1).1.1 ≠ (l 3).1.1 := by rw [hl1, hl3]; exact hlt13.ne
  have h23 : (l 2).1.1 ≠ (l 3).1.1 := by rw [hl2, hl3]; exact hne23
  have hinj : Function.Injective l := fun a b hab ↦ by
    have hcfg : (l a).1.1 = (l b).1.1 := congrArg (fun x ↦ x.1.1) hab
    fin_cases a <;> fin_cases b <;>
      (first | rfl | exact absurd hcfg h01 | exact absurd hcfg h02 |
        exact absurd hcfg h03 | exact absurd hcfg h01.symm | exact absurd hcfg h12 |
        exact absurd hcfg h13 | exact absurd hcfg h02.symm | exact absurd hcfg h12.symm |
        exact absurd hcfg h23 | exact absurd hcfg h03.symm | exact absurd hcfg h13.symm |
        exact absurd hcfg h23.symm)
  have hsc01 : ∑ i, ηOfG g i * (l 1).1.1.occVec i < ∑ i, ηOfG g i * (l 0).1.1.occVec i := by
    rw [hl0, hl1]; exact sum_occVec_mul_lt_of_lt_of_strictAnti hlt01 hAnti
  have hsc12 : ∑ i, ηOfG g i * (l 2).1.1.occVec i < ∑ i, ηOfG g i * (l 1).1.1.occVec i := by
    rw [hl1, hl2]; exact sum_occVec_mul_lt_of_lt_of_strictAnti hlt12 hAnti
  have hsc23 : ∑ i, ηOfG g i * (l 3).1.1.occVec i < ∑ i, ηOfG g i * (l 2).1.1.occVec i :=
    hlt_23
  rw [isValidLineup_def]; refine ⟨ηOfG g, ?_⟩
  rw [isEnforcedBy_def]; refine ⟨hinj, hAnti.antitone, ?_, ?_⟩
  · intro a b hab _
    change ∑ i, ηOfG g i * (l b).1.1.occVec i < ∑ i, ηOfG g i * (l a).1.1.occVec i
    fin_cases a <;> fin_cases b <;>
      (first | exact absurd hab (by decide) |
        exact hsc01 | exact hsc12.trans hsc01 | exact hsc23.trans (hsc12.trans hsc01) |
        exact hsc12 | exact hsc23.trans hsc12 | exact hsc23)
  · intro a s hs _
    have hs0 : s.1.1 ≠ cfgC0 N d hN (by omega) := fun h ↦ hs ⟨0, spinState_eq_of_cfg_eq
      (hl0.trans h.symm) (by rw [h]; exact (cfgC0_spin hN (by omega)).2)⟩
    have hs1 : s.1.1 ≠ cfgC1 N d hN (by omega) (by omega) := fun h ↦ hs ⟨1, spinState_eq_of_cfg_eq
      (hl1.trans h.symm) (by rw [h]; exact (cfgC1_spin hN (by omega) (by omega)).2)⟩
    have hs2 : s.1.1 ≠ c₂.1.1 := fun h ↦
      hs ⟨2, spinState_eq_of_cfg_eq (hl2.trans h.symm) (by rw [h]; exact hm2)⟩
    have hs3 : s.1.1 ≠ c₃.1.1 := fun h ↦
      hs ⟨3, spinState_eq_of_cfg_eq (hl3.trans h.symm) (by rw [h]; exact hm3)⟩
    have hgt1 : cfgC1 N d hN (by omega) (by omega) < s.1.1 :=
      lt_of_le_of_ne (cfgC1_le_of_ne_cfgC0 hN (by omega) (by omega) hs0) (Ne.symm hs1)
    have hfrom_c3 : ∀ (x : OrbitalConfig N d), x ≤ s.1.1 →
        (c₃.1.1 ≠ x → ∑ i, ηOfG g i * x.occVec i < ∑ i, ηOfG g i * c₃.1.1.occVec i) →
        ∑ i, ηOfG g i * s.1.1.occVec i < ∑ i, ηOfG g i * c₃.1.1.occVec i := fun x hx hne ↦ by
      by_cases heq : c₃.1.1 = x
      · exact sum_occVec_mul_lt_of_lt_of_strictAnti
          (lt_of_le_of_ne (heq ▸ hx) (heq ▸ hs3.symm)) hAnti
      · exact (sum_occVec_mul_le_of_le_of_antitone hx hAnti.antitone).trans_lt (hne heq)
    have hsc3 : ∑ i, ηOfG g i * s.1.1.occVec i < ∑ i, ηOfG g i * c₃.1.1.occVec i := by
      rcases cfgC2_cover_of_gt_cfgC1 hN (by omega) (by omega) hgt1 with ha | hb | hc
      · by_cases heq : s.1.1 = cfgC2a N d hN (by omega) (by omega)
        · rw [heq]
          exact hne_2a (fun h ↦ hs2 (heq.trans h.symm)) (fun h ↦ hs3 (heq.trans h.symm))
        · rcases cfgC3_cover_of_gt_cfgC2a hN (by omega) hd (lt_of_le_of_ne ha (Ne.symm heq)) with
            h3a | h3b | h3d
          · exact hfrom_c3 _ h3a hne_3a
          · exact hfrom_c3 _ h3b hne_3b
          · exact hfrom_c3 _ h3d hne_3d
      · by_cases heq : s.1.1 = cfgC2b N d hN (by omega) (by omega)
        · rw [heq]
          exact hne_2b (fun h ↦ hs2 (heq.trans h.symm)) (fun h ↦ hs3 (heq.trans h.symm))
        · rcases cfgC3_cover_of_gt_cfgC2b hN (by omega) (by omega)
              (lt_of_le_of_ne hb (Ne.symm heq)) with h3b | h3c
          · exact hfrom_c3 _ h3b hne_3b
          · exact hfrom_c3 _ h3c hne_3c
      · by_cases heq : s.1.1 = cfgC2c N d hN (by omega) (by omega)
        · rw [heq]
          exact hne_2c (fun h ↦ hs2 (heq.trans h.symm)) (fun h ↦ hs3 (heq.trans h.symm))
        · rcases cfgC3_cover_of_gt_cfgC2c hN hN6 (by omega)
              (lt_of_le_of_ne hc (Ne.symm heq)) with h3c | h3d | h3e
          · exact hfrom_c3 _ h3c hne_3c
          · exact hfrom_c3 _ h3d hne_3d
          · exact hfrom_c3 _ h3e hne_3e
    fin_cases a
    · exact hsc3.trans (hlt_23.trans (hsc12.trans hsc01))
    · exact hsc3.trans (hlt_23.trans hsc12)
    · exact hsc3.trans hlt_23
    · exact hsc3

private def r4TestG (d N : ℕ) (g₀ g₁ g₂ g₃ g₄ : ℝ) : Fin (d - 1) → ℝ :=
  fun j ↦ if j.1 = N / 2 - 3 then g₀
    else if j.1 = N / 2 - 2 then g₁
    else if j.1 = N / 2 - 1 then g₂
    else if j.1 = N / 2 then g₃
    else if j.1 = N / 2 + 1 then g₄
    else 1

private lemma r4TestG_pos {d N : ℕ} {g₀ g₁ g₂ g₃ g₄ : ℝ} (h0 : 0 < g₀) (h1 : 0 < g₁)
    (h2 : 0 < g₂) (h3 : 0 < g₃) (h4 : 0 < g₄) (j : Fin (d - 1)) :
    0 < r4TestG d N g₀ g₁ g₂ g₃ g₄ j := by
  dsimp [r4TestG]; split_ifs <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 |
    norm_num

private lemma r4_score_diff_helper {N d : ℕ} (hN : Even N) (hN6 : 6 ≤ N) (hd : N / 2 + 3 ≤ d)
    (g₀ g₁ g₂ g₃ g₄ : ℝ) (m k : ℕ) (a : Fin k → ℕ)
    (hm : m + k ≤ d) (ha : ∀ j, a j ≤ 2) (hs : 2 * m + ∑ j, a j = N)
    (h1 : N / 2 - 3 ≤ m ∧ m + k ≤ N / 2 + 3) (u : Fin 5 → ℕ)
    (hu : ∀ t : Fin 5,
      ∑ i ∈ Finset.Iic (⟨N / 2 - 3 + t.1, by have := t.2; omega⟩ : Fin d),
        patchOcc d m k a i = u t) :
    ∑ i, ηOfG (r4TestG d N g₀ g₁ g₂ g₃ g₄) i * (cfgC0 N d hN (by omega)).occVec i -
      ∑ i, ηOfG (r4TestG d N g₀ g₁ g₂ g₃ g₄) i * (mkSingletCfg m k a hm ha hs).occVec i =
      ∑ t : Fin 5, ![g₀, g₁, g₂, g₃, g₄] t *
        (((![N - 4, N - 2, N, N, N] t : ℕ) : ℝ) - (u t : ℝ)) := by
  obtain ⟨q, hq⟩ := id hN
  rw [cfgC0_def, score_diff_window (M := N / 2 - 3) (K₀ := 5) (by omega) _
    _ _ _ hm ha hs ⟨by omega, by omega⟩ ⟨h1.1, by omega⟩]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hg : r4TestG d N g₀ g₁ g₂ g₃ g₄ ⟨N / 2 - 3 + t.1, by have := t.2; omega⟩ =
      ![g₀, g₁, g₂, g₃, g₄] t := by
    fin_cases t <;> dsimp [r4TestG] <;> split_ifs <;> first | rfl | omega
  have hc0 : ∑ i ∈ Finset.Iic (⟨N / 2 - 3 + t.1, by have := t.2; omega⟩ : Fin d),
      patchOcc d (N / 2) 0 Fin.elim0 i = ![N - 4, N - 2, N, N, N] t := by
    rw [patchOcc_sum_Iic (by omega), Fin.sum_univ_zero, add_zero]
    fin_cases t <;> dsimp <;> omega
  rw [hg, hc0, hu t]

private lemma r4_score_sub_c0 {N d : ℕ} (hN : Even N) (hN6 : 6 ≤ N) (hd : N / 2 + 3 ≤ d)
    (g₀ g₁ g₂ g₃ g₄ : ℝ) :
    let sc : OrbitalConfig N d → ℝ := fun c ↦ ∑ i, ηOfG (r4TestG d N g₀ g₁ g₂ g₃ g₄) i * c.occVec i
    (sc (cfgC0 N d hN (by omega)) - sc (cfgC2a N d hN (by omega) (by omega)) = g₂ + g₃) ∧
    (sc (cfgC0 N d hN (by omega)) - sc (cfgC2b N d hN (by omega) (by omega)) = 2 * g₂) ∧
    (sc (cfgC0 N d hN (by omega)) - sc (cfgC2c N d hN (by omega) (by omega)) = g₁ + g₂) ∧
    (sc (cfgC0 N d hN (by omega)) - sc (cfgC3a N d hN (by omega) hd) = g₂ + g₃ + g₄) ∧
    (sc (cfgC0 N d hN (by omega)) - sc (cfgC3b N d hN (by omega) (by omega)) = 2 * g₂ + g₃) ∧
    (sc (cfgC0 N d hN (by omega)) - sc (cfgC3c N d hN (by omega) (by omega)) = g₁ + 2 * g₂) ∧
    (sc (cfgC0 N d hN (by omega)) - sc (cfgC3d N d hN (by omega) (by omega)) = g₁ + g₂ + g₃) ∧
    (sc (cfgC0 N d hN (by omega)) - sc (cfgC3e N d hN hN6 (by omega)) = g₀ + g₁ + g₂) := by
  obtain ⟨q, hq⟩ := id hN
  have hcast : ∀ c : ℕ, c ≤ 4 → ((N - c : ℕ) : ℝ) = (N : ℝ) - (c : ℝ) := fun c hc ↦ by
    rw [Nat.cast_sub (by omega)]
  have h1 := hcast 1 (by omega); have h2 := hcast 2 (by omega)
  have h3 := hcast 3 (by omega); have h4 := hcast 4 (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [cfgC2a_def, r4_score_diff_helper hN hN6 hd g₀ g₁ g₂ g₃ g₄ _ _ _ _ _ _
      ⟨by omega, by omega⟩ ![N - 4, N - 2, N - 1, N - 1, N] (fun t ↦ by
        rw [patchOcc_sum_Iic_three _ _ _ (by omega)]
        fin_cases t <;> dsimp <;> split_ifs <;> omega)]
    simp [Fin.sum_univ_five, h1, h2, h4]
  · rw [cfgC2b_def, r4_score_diff_helper hN hN6 hd g₀ g₁ g₂ g₃ g₄ _ _ _ _ _ _
      ⟨by omega, by omega⟩ ![N - 4, N - 2, N - 2, N, N] (fun t ↦ by
        rw [patchOcc_sum_Iic_two _ _ (by omega)]
        fin_cases t <;> dsimp <;> split_ifs <;> omega)]
    simp [Fin.sum_univ_five, h2, h4]; ring
  · rw [cfgC2c_def, r4_score_diff_helper hN hN6 hd g₀ g₁ g₂ g₃ g₄ _ _ _ _ _ _
      ⟨by omega, by omega⟩ ![N - 4, N - 3, N - 1, N, N] (fun t ↦ by
        rw [patchOcc_sum_Iic_three _ _ _ (by omega)]
        fin_cases t <;> dsimp <;> split_ifs <;> omega)]
    simp [Fin.sum_univ_five, h1, h2, h3, h4]; ring
  · rw [cfgC3a_def, r4_score_diff_helper hN hN6 hd g₀ g₁ g₂ g₃ g₄ _ _ _ _ _ _
      ⟨by omega, by omega⟩ ![N - 4, N - 2, N - 1, N - 1, N - 1] (fun t ↦ by
        rw [patchOcc_sum_Iic_four _ _ _ _ (by omega)]
        fin_cases t <;> dsimp <;> split_ifs <;> omega)]
    simp [Fin.sum_univ_five, h1, h2, h4]
  · rw [cfgC3b_def, r4_score_diff_helper hN hN6 hd g₀ g₁ g₂ g₃ g₄ _ _ _ _ _ _
      ⟨by omega, by omega⟩ ![N - 4, N - 2, N - 2, N - 1, N] (fun t ↦ by
        rw [patchOcc_sum_Iic_three _ _ _ (by omega)]
        fin_cases t <;> dsimp <;> split_ifs <;> omega)]
    simp [Fin.sum_univ_five, h1, h2, h4]; ring
  · rw [cfgC3c_def, r4_score_diff_helper hN hN6 hd g₀ g₁ g₂ g₃ g₄ _ _ _ _ _ _
      ⟨by omega, by omega⟩ ![N - 4, N - 3, N - 2, N, N] (fun t ↦ by
        rw [patchOcc_sum_Iic_three _ _ _ (by omega)]
        fin_cases t <;> dsimp <;> split_ifs <;> omega)]
    simp [Fin.sum_univ_five, h2, h3, h4]; ring
  · rw [cfgC3d_def, r4_score_diff_helper hN hN6 hd g₀ g₁ g₂ g₃ g₄ _ _ _ _ _ _
      ⟨by omega, by omega⟩ ![N - 4, N - 3, N - 1, N - 1, N] (fun t ↦ by
        rw [patchOcc_sum_Iic_four _ _ _ _ (by omega)]
        fin_cases t <;> dsimp <;> split_ifs <;> omega)]
    simp [Fin.sum_univ_five, h1, h2, h3, h4]; ring
  · rw [cfgC3e_def, r4_score_diff_helper hN hN6 hd g₀ g₁ g₂ g₃ g₄ _ _ _ _ _ _
      ⟨by omega, by omega⟩ ![N - 5, N - 3, N - 1, N, N] (fun t ↦ by
        rw [patchOcc_sum_Iic_four _ _ _ _ (by omega)]
        fin_cases t <;> dsimp <;> split_ifs <;> omega)]
    have h5 : ((N - 5 : ℕ) : ℝ) = (N : ℝ) - 5 := by rw [Nat.cast_sub (by omega)]; norm_num
    simp [Fin.sum_univ_five, h1, h2, h3, h4, h5]; ring

private lemma singletLineup4_valid_of_gaps {N d : ℕ} (hN : Even N) (hN6 : 6 ≤ N)
    (hd : N / 2 + 3 ≤ d) (c₂ c₃ : SpinConfigState N 0 d)
    (hm2 : spinMultiplicity 0 c₂.1.1 = 1) (hm3 : spinMultiplicity 0 c₃.1.1 = 1)
    (hlt12 : cfgC1 N d hN (by omega) (by omega) < c₂.1.1)
    (hlt13 : cfgC1 N d hN (by omega) (by omega) < c₃.1.1)
    (hne23 : c₂.1.1 ≠ c₃.1.1)
    (g₀ g₁ g₂ g₃ g₄ : ℝ) (hg₀ : 0 < g₀) (hg₁ : 0 < g₁) (hg₂ : 0 < g₂) (hg₃ : 0 < g₃)
    (hg₄ : 0 < g₄)
    (h23 : ∑ i, ηOfG (r4TestG d N g₀ g₁ g₂ g₃ g₄) i * c₃.1.1.occVec i <
      ∑ i, ηOfG (r4TestG d N g₀ g₁ g₂ g₃ g₄) i * c₂.1.1.occVec i)
    (h_strict :
      (c₂.1.1 ≠ cfgC2a N d hN (by omega) (by omega) →
        c₃.1.1 ≠ cfgC2a N d hN (by omega) (by omega) →
        ∑ i, ηOfG (r4TestG d N g₀ g₁ g₂ g₃ g₄) i *
            (cfgC2a N d hN (by omega) (by omega)).occVec i <
          ∑ i, ηOfG (r4TestG d N g₀ g₁ g₂ g₃ g₄) i * c₃.1.1.occVec i) ∧
      (c₂.1.1 ≠ cfgC2b N d hN (by omega) (by omega) →
        c₃.1.1 ≠ cfgC2b N d hN (by omega) (by omega) →
        ∑ i, ηOfG (r4TestG d N g₀ g₁ g₂ g₃ g₄) i *
            (cfgC2b N d hN (by omega) (by omega)).occVec i <
          ∑ i, ηOfG (r4TestG d N g₀ g₁ g₂ g₃ g₄) i * c₃.1.1.occVec i) ∧
      (c₂.1.1 ≠ cfgC2c N d hN (by omega) (by omega) →
        c₃.1.1 ≠ cfgC2c N d hN (by omega) (by omega) →
        ∑ i, ηOfG (r4TestG d N g₀ g₁ g₂ g₃ g₄) i *
            (cfgC2c N d hN (by omega) (by omega)).occVec i <
          ∑ i, ηOfG (r4TestG d N g₀ g₁ g₂ g₃ g₄) i * c₃.1.1.occVec i) ∧
      (c₃.1.1 ≠ cfgC3a N d hN (by omega) hd →
        ∑ i, ηOfG (r4TestG d N g₀ g₁ g₂ g₃ g₄) i *
            (cfgC3a N d hN (by omega) hd).occVec i <
          ∑ i, ηOfG (r4TestG d N g₀ g₁ g₂ g₃ g₄) i * c₃.1.1.occVec i) ∧
      (c₃.1.1 ≠ cfgC3b N d hN (by omega) (by omega) →
        ∑ i, ηOfG (r4TestG d N g₀ g₁ g₂ g₃ g₄) i *
            (cfgC3b N d hN (by omega) (by omega)).occVec i <
          ∑ i, ηOfG (r4TestG d N g₀ g₁ g₂ g₃ g₄) i * c₃.1.1.occVec i) ∧
      (c₃.1.1 ≠ cfgC3c N d hN (by omega) (by omega) →
        ∑ i, ηOfG (r4TestG d N g₀ g₁ g₂ g₃ g₄) i *
            (cfgC3c N d hN (by omega) (by omega)).occVec i <
          ∑ i, ηOfG (r4TestG d N g₀ g₁ g₂ g₃ g₄) i * c₃.1.1.occVec i) ∧
      (c₃.1.1 ≠ cfgC3d N d hN (by omega) (by omega) →
        ∑ i, ηOfG (r4TestG d N g₀ g₁ g₂ g₃ g₄) i *
            (cfgC3d N d hN (by omega) (by omega)).occVec i <
          ∑ i, ηOfG (r4TestG d N g₀ g₁ g₂ g₃ g₄) i * c₃.1.1.occVec i) ∧
      (c₃.1.1 ≠ cfgC3e N d hN hN6 (by omega) →
        ∑ i, ηOfG (r4TestG d N g₀ g₁ g₂ g₃ g₄) i *
            (cfgC3e N d hN hN6 (by omega)).occVec i <
          ∑ i, ηOfG (r4TestG d N g₀ g₁ g₂ g₃ g₄) i * c₃.1.1.occVec i)) :
    IsValidLineup (singletLineup4 hN hN6 hd c₂ c₃) :=
  singletLineup4_valid_of hN hN6 hd c₂ c₃ hm2 hm3 hlt12 hlt13 hne23 _
    (r4TestG_pos hg₀ hg₁ hg₂ hg₃ hg₄) h23 h_strict.1 h_strict.2.1 h_strict.2.2.1
    h_strict.2.2.2.1 h_strict.2.2.2.2.1 h_strict.2.2.2.2.2.1 h_strict.2.2.2.2.2.2.1
    h_strict.2.2.2.2.2.2.2

private lemma singletLineup4_all_valid {N d : ℕ} (hN : Even N) (hN6 : 6 ≤ N)
    (hd : N / 2 + 3 ≤ d) :
    let s2a := singletState (cfgC2a N d hN (by omega) (by omega))
      (cfgC2a_spin hN (by omega) (by omega)).1 (cfgC2a_spin hN (by omega) (by omega)).2
    let s2b := singletState (cfgC2b N d hN (by omega) (by omega))
      (cfgC2b_spin hN (by omega) (by omega)).1 (cfgC2b_spin hN (by omega) (by omega)).2
    let s2c := singletState (cfgC2c N d hN (by omega) (by omega))
      (cfgC2c_spin hN (by omega) (by omega)).1 (cfgC2c_spin hN (by omega) (by omega)).2
    let s3a := singletState (cfgC3a N d hN (by omega) hd)
      (cfgC3a_spin hN (by omega) hd).1 (cfgC3a_spin hN (by omega) hd).2
    let s3e := singletState (cfgC3e N d hN hN6 (by omega))
      (cfgC3e_spin hN hN6 (by omega)).1 (cfgC3e_spin hN hN6 (by omega)).2
    IsValidLineup (singletLineup4 hN hN6 hd s2a s3a) ∧
    IsValidLineup (singletLineup4 hN hN6 hd s2a s2b) ∧
    IsValidLineup (singletLineup4 hN hN6 hd s2b s2a) ∧
    IsValidLineup (singletLineup4 hN hN6 hd s2b s2c) ∧
    IsValidLineup (singletLineup4 hN hN6 hd s2c s2b) ∧
    IsValidLineup (singletLineup4 hN hN6 hd s2a s2c) ∧
    IsValidLineup (singletLineup4 hN hN6 hd s2c s2a) ∧
    IsValidLineup (singletLineup4 hN hN6 hd s2c s3e) := by
  intro s2a s2b s2c s3a s3e
  have h3 := singlet_r3_strict_order hN (by omega) (show N / 2 + 2 ≤ d by omega)
  have h4 := singlet_r4_strict_order hN hN6 hd
  have hne := cfgC2_pairwise_ne hN hN6 hd
  have hm2a : spinMultiplicity 0 s2a.1.1 = 1 := by
    rw [singletState_cfg]; exact (cfgC2a_spin hN (by omega) (by omega)).2
  have hm2b : spinMultiplicity 0 s2b.1.1 = 1 := by
    rw [singletState_cfg]; exact (cfgC2b_spin hN (by omega) (by omega)).2
  have hm2c : spinMultiplicity 0 s2c.1.1 = 1 := by
    rw [singletState_cfg]; exact (cfgC2c_spin hN (by omega) (by omega)).2
  have hm3a : spinMultiplicity 0 s3a.1.1 = 1 := by
    rw [singletState_cfg]; exact (cfgC3a_spin hN (by omega) hd).2
  have hm3e : spinMultiplicity 0 s3e.1.1 = 1 := by
    rw [singletState_cfg]; exact (cfgC3e_spin hN hN6 (by omega)).2
  have hc2a : s2a.1.1 = cfgC2a N d hN (by omega) (by omega) := singletState_cfg ..
  have hc2b : s2b.1.1 = cfgC2b N d hN (by omega) (by omega) := singletState_cfg ..
  have hc2c : s2c.1.1 = cfgC2c N d hN (by omega) (by omega) := singletState_cfg ..
  have hc3a : s3a.1.1 = cfgC3a N d hN (by omega) hd := singletState_cfg ..
  have hc3e : s3e.1.1 = cfgC3e N d hN hN6 (by omega) := singletState_cfg ..
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨da, db, dc, d3a, d3b, d3c, d3d, d3e⟩ := r4_score_sub_c0 hN hN6 hd 5 4 5 1 1
    refine singletLineup4_valid_of_gaps hN hN6 hd s2a s3a hm2a hm3a (hc2a ▸ h3.1)
      (hc3a ▸ h3.1.trans h4.1) (by rw [hc2a, hc3a]; exact h4.1.ne) 5 4 5 1 1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [hc2a, hc3a]; linarith) ⟨fun h _ ↦ absurd hc2a h,
        fun _ _ ↦ by rw [hc3a]; linarith, fun _ _ ↦ by rw [hc3a]; linarith,
        fun h ↦ absurd hc3a h, fun _ ↦ by rw [hc3a]; linarith, fun _ ↦ by rw [hc3a]; linarith,
        fun _ ↦ by rw [hc3a]; linarith, fun _ ↦ by rw [hc3a]; linarith⟩
  · obtain ⟨da, db, dc, d3a, d3b, d3c, d3d, d3e⟩ := r4_score_sub_c0 hN hN6 hd 5 4 3 1 4
    refine singletLineup4_valid_of_gaps hN hN6 hd s2a s2b hm2a hm2b (hc2a ▸ h3.1)
      (hc2b ▸ h3.2.1) (by rw [hc2a, hc2b]; exact hne.1) 5 4 3 1 4
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [hc2a, hc2b]; linarith) ⟨fun h _ ↦ absurd hc2a h,
        fun _ h ↦ absurd hc2b h, fun _ _ ↦ by rw [hc2b]; linarith,
        fun _ ↦ by rw [hc2b]; linarith, fun _ ↦ by rw [hc2b]; linarith,
        fun _ ↦ by rw [hc2b]; linarith, fun _ ↦ by rw [hc2b]; linarith,
        fun _ ↦ by rw [hc2b]; linarith⟩
  · obtain ⟨da, db, dc, d3a, d3b, d3c, d3d, d3e⟩ := r4_score_sub_c0 hN hN6 hd 5 4 1 3 4
    refine singletLineup4_valid_of_gaps hN hN6 hd s2b s2a hm2b hm2a (hc2b ▸ h3.2.1)
      (hc2a ▸ h3.1) (by rw [hc2b, hc2a]; exact hne.1.symm) 5 4 1 3 4
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [hc2b, hc2a]; linarith) ⟨fun _ h ↦ absurd hc2a h,
        fun h _ ↦ absurd hc2b h, fun _ _ ↦ by rw [hc2a]; linarith,
        fun _ ↦ by rw [hc2a]; linarith, fun _ ↦ by rw [hc2a]; linarith,
        fun _ ↦ by rw [hc2a]; linarith, fun _ ↦ by rw [hc2a]; linarith,
        fun _ ↦ by rw [hc2a]; linarith⟩
  · obtain ⟨da, db, dc, d3a, d3b, d3c, d3d, d3e⟩ := r4_score_sub_c0 hN hN6 hd 5 2 1 4 4
    refine singletLineup4_valid_of_gaps hN hN6 hd s2b s2c hm2b hm2c (hc2b ▸ h3.2.1)
      (hc2c ▸ h3.2.2) (by rw [hc2b, hc2c]; exact hne.2.2) 5 2 1 4 4
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [hc2b, hc2c]; linarith) ⟨fun _ _ ↦ by rw [hc2c]; linarith,
        fun h _ ↦ absurd hc2b h, fun _ h ↦ absurd hc2c h,
        fun _ ↦ by rw [hc2c]; linarith, fun _ ↦ by rw [hc2c]; linarith,
        fun _ ↦ by rw [hc2c]; linarith, fun _ ↦ by rw [hc2c]; linarith,
        fun _ ↦ by rw [hc2c]; linarith⟩
  · obtain ⟨da, db, dc, d3a, d3b, d3c, d3d, d3e⟩ := r4_score_sub_c0 hN hN6 hd 5 1 3 4 4
    refine singletLineup4_valid_of_gaps hN hN6 hd s2c s2b hm2c hm2b (hc2c ▸ h3.2.2)
      (hc2b ▸ h3.2.1) (by rw [hc2c, hc2b]; exact hne.2.2.symm) 5 1 3 4 4
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [hc2c, hc2b]; linarith) ⟨fun _ _ ↦ by rw [hc2b]; linarith,
        fun _ h ↦ absurd hc2b h, fun h _ ↦ absurd hc2c h,
        fun _ ↦ by rw [hc2b]; linarith, fun _ ↦ by rw [hc2b]; linarith,
        fun _ ↦ by rw [hc2b]; linarith, fun _ ↦ by rw [hc2b]; linarith,
        fun _ ↦ by rw [hc2b]; linarith⟩
  · obtain ⟨da, db, dc, d3a, d3b, d3c, d3d, d3e⟩ := r4_score_sub_c0 hN hN6 hd 5 2 4 1 4
    refine singletLineup4_valid_of_gaps hN hN6 hd s2a s2c hm2a hm2c (hc2a ▸ h3.1)
      (hc2c ▸ h3.2.2) (by rw [hc2a, hc2c]; exact hne.2.1) 5 2 4 1 4
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [hc2a, hc2c]; linarith) ⟨fun h _ ↦ absurd hc2a h,
        fun _ _ ↦ by rw [hc2c]; linarith, fun _ h ↦ absurd hc2c h,
        fun _ ↦ by rw [hc2c]; linarith, fun _ ↦ by rw [hc2c]; linarith,
        fun _ ↦ by rw [hc2c]; linarith, fun _ ↦ by rw [hc2c]; linarith,
        fun _ ↦ by rw [hc2c]; linarith⟩
  · obtain ⟨da, db, dc, d3a, d3b, d3c, d3d, d3e⟩ := r4_score_sub_c0 hN hN6 hd 5 1 4 2 4
    refine singletLineup4_valid_of_gaps hN hN6 hd s2c s2a hm2c hm2a (hc2c ▸ h3.2.2)
      (hc2a ▸ h3.1) (by rw [hc2c, hc2a]; exact hne.2.1.symm) 5 1 4 2 4
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [hc2c, hc2a]; linarith) ⟨fun _ h ↦ absurd hc2a h,
        fun _ _ ↦ by rw [hc2a]; linarith, fun h _ ↦ absurd hc2c h,
        fun _ ↦ by rw [hc2a]; linarith, fun _ ↦ by rw [hc2a]; linarith,
        fun _ ↦ by rw [hc2a]; linarith, fun _ ↦ by rw [hc2a]; linarith,
        fun _ ↦ by rw [hc2a]; linarith⟩
  · obtain ⟨da, db, dc, d3a, d3b, d3c, d3d, d3e⟩ := r4_score_sub_c0 hN hN6 hd 1 1 5 5 5
    refine singletLineup4_valid_of_gaps hN hN6 hd s2c s3e hm2c hm3e (hc2c ▸ h3.2.2)
      (hc3e ▸ h3.2.2.trans h4.2.2.2.2.2.2.2) (by rw [hc2c, hc3e]; exact h4.2.2.2.2.2.2.2.ne)
      1 1 5 5 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [hc2c, hc3e]; linarith) ⟨fun _ _ ↦ by rw [hc3e]; linarith,
        fun _ _ ↦ by rw [hc3e]; linarith, fun h _ ↦ absurd hc2c h,
        fun _ ↦ by rw [hc3e]; linarith, fun _ ↦ by rw [hc3e]; linarith,
        fun _ ↦ by rw [hc3e]; linarith, fun _ ↦ by rw [hc3e]; linarith,
        fun h ↦ absurd hc3e h⟩

private lemma patchOcc_eq_ite0 {d m : ℕ} (a : Fin 0 → ℕ) (i : Fin d) :
    patchOcc d m 0 a i = if i.1 < m then 2 else 0 := by
  rw [patchOcc_eq_dite]; split_ifs with h1 h2 <;> [rfl; omega; rfl]

private lemma patchOcc_eq_ite2 {d m a₀ a₁ : ℕ} (i : Fin d) :
    patchOcc d m 2 ![a₀, a₁] i =
      if i.1 < m then 2 else if i.1 = m then a₀ else if i.1 = m + 1 then a₁ else 0 := by
  rcases lt_or_ge i.1 m with h | h
  · simp [patchOcc_eq_of_lt _ h, h]
  · rcases eq_or_ne i.1 m with h0 | h0
    · rw [patchOcc_eq_of_add _ (j := 0) (by dsimp; omega)]; simp [h0]
    · rcases eq_or_ne i.1 (m + 1) with h1 | h1
      · rw [patchOcc_eq_of_add _ (j := 1) (by dsimp; omega)]; simp [h1]
      · rw [patchOcc_eq_zero_of_ge _ (by omega)]
        simp [show ¬ i.1 < m by omega, h0, h1]

private lemma patchOcc_eq_ite3 {d m a₀ a₁ a₂ : ℕ} (i : Fin d) :
    patchOcc d m 3 ![a₀, a₁, a₂] i =
      if i.1 < m then 2 else if i.1 = m then a₀
      else if i.1 = m + 1 then a₁ else if i.1 = m + 2 then a₂ else 0 := by
  rcases lt_or_ge i.1 m with h | h
  · simp [patchOcc_eq_of_lt _ h, h]
  · rcases eq_or_ne i.1 m with h0 | h0
    · rw [patchOcc_eq_of_add _ (j := 0) (by dsimp; omega)]; simp [h0]
    · rcases eq_or_ne i.1 (m + 1) with h1 | h1
      · rw [patchOcc_eq_of_add _ (j := 1) (by dsimp; omega)]; simp [h1]
      · rcases eq_or_ne i.1 (m + 2) with h2 | h2
        · rw [patchOcc_eq_of_add _ (j := 2) (by dsimp; omega)]; simp [h2]
        · rw [patchOcc_eq_zero_of_ge _ (by omega)]
          simp [show ¬ i.1 < m by omega, h0, h1, h2]

private lemma patchOcc_eq_ite4 {d m a₀ a₁ a₂ a₃ : ℕ} (i : Fin d) :
    patchOcc d m 4 ![a₀, a₁, a₂, a₃] i =
      if i.1 < m then 2 else if i.1 = m then a₀
      else if i.1 = m + 1 then a₁ else if i.1 = m + 2 then a₂
      else if i.1 = m + 3 then a₃ else 0 := by
  rcases lt_or_ge i.1 m with h | h
  · simp [patchOcc_eq_of_lt _ h, h]
  · rcases eq_or_ne i.1 m with h0 | h0
    · rw [patchOcc_eq_of_add _ (j := 0) (by dsimp; omega)]; simp [h0]
    · rcases eq_or_ne i.1 (m + 1) with h1 | h1
      · rw [patchOcc_eq_of_add _ (j := 1) (by dsimp; omega)]; simp [h1]
      · rcases eq_or_ne i.1 (m + 2) with h2 | h2
        · rw [patchOcc_eq_of_add _ (j := 2) (by dsimp; omega)]; simp [h2]
        · rcases eq_or_ne i.1 (m + 3) with h3 | h3
          · rw [patchOcc_eq_of_add _ (j := 3) (by dsimp; omega)]; simp [h3]
          · rw [patchOcc_eq_zero_of_ge _ (by omega)]
            simp [show ¬ i.1 < m by omega, h0, h1, h2, h3]

private lemma singletV4_1_eq_lineupVertex {N d : ℕ} (hN : Even N) (hN6 : 6 ≤ N)
    (hd : N / 2 + 3 ≤ d) {w : Fin 4 → ℝ} (hsum : w 0 + w 1 + w 2 + w 3 = 1) :
    singletV4_1 N d w = lineupVertex w (singletLineup4 hN hN6 hd
      (singletState (cfgC2a N d hN (by omega) (by omega))
        (cfgC2a_spin hN (by omega) (by omega)).1 (cfgC2a_spin hN (by omega) (by omega)).2)
      (singletState (cfgC3a N d hN (by omega) hd)
        (cfgC3a_spin hN (by omega) hd).1 (cfgC3a_spin hN (by omega) hd).2)) := by
  rw [singletV4_1_eq_patchVec (by omega)]
  refine (lineupVertex_eq_patchVec (M := N / 2 - 1) (k := 4)
    (by simpa [Fin.sum_univ_four] using hsum)
    (a := ![ ![2, 0, 0, 0], ![1, 1, 0, 0], ![1, 0, 1, 0], ![1, 0, 0, 1] ])
    (fun J ↦ ?_) (fun t ↦ ?_)).symm
  · fin_cases J <;> (dsimp [singletLineup4]; rw [singletState_cfg]) <;>
      (first | rw [cfgC0_def] | rw [cfgC1_def] | rw [cfgC2a_def] | rw [cfgC3a_def]) <;>
      refine occVec_mkSingletCfg_eq_patchVec (M := N / 2 - 1) (k := 4)
        (by omega) _ _ (by omega) (by omega) (by omega)
        fun t ↦ by
          fin_cases t <;> dsimp <;>
            (first | rw [patchOcc_eq_ite0] | rw [patchOcc_eq_ite2] |
              rw [patchOcc_eq_ite3] | rw [patchOcc_eq_ite4]) <;>
            dsimp <;> split_ifs <;> first | omega | norm_num
  · fin_cases t <;> simp [Fin.sum_univ_four] <;> linarith

private lemma singletV4_2_eq_lineupVertex {N d : ℕ} (hN : Even N) (hN6 : 6 ≤ N)
    (hd : N / 2 + 3 ≤ d) {w : Fin 4 → ℝ} (hsum : w 0 + w 1 + w 2 + w 3 = 1) :
    singletV4_2 N d w = lineupVertex w (singletLineup4 hN hN6 hd
      (singletState (cfgC2a N d hN (by omega) (by omega))
        (cfgC2a_spin hN (by omega) (by omega)).1 (cfgC2a_spin hN (by omega) (by omega)).2)
      (singletState (cfgC2b N d hN (by omega) (by omega))
        (cfgC2b_spin hN (by omega) (by omega)).1 (cfgC2b_spin hN (by omega) (by omega)).2)) := by
  rw [singletV4_2_eq_patchVec (by omega)]
  refine (lineupVertex_eq_patchVec (M := N / 2 - 1) (k := 3)
    (by simpa [Fin.sum_univ_four] using hsum)
    (a := ![ ![2, 0, 0], ![1, 1, 0], ![1, 0, 1], ![0, 2, 0] ])
    (fun J ↦ ?_) (fun t ↦ ?_)).symm
  · fin_cases J <;> (dsimp [singletLineup4]; rw [singletState_cfg]) <;>
      (first | rw [cfgC0_def] | rw [cfgC1_def] | rw [cfgC2a_def] | rw [cfgC2b_def]) <;>
      refine occVec_mkSingletCfg_eq_patchVec (M := N / 2 - 1) (k := 3)
        (by omega) _ _ (by omega) (by omega) (by omega)
        fun t ↦ by
          fin_cases t <;> dsimp <;>
            (first | rw [patchOcc_eq_ite0] | rw [patchOcc_eq_ite2] | rw [patchOcc_eq_ite3]) <;>
            dsimp <;> split_ifs <;> first | omega | norm_num
  · fin_cases t <;> simp [Fin.sum_univ_four] <;> linarith

private lemma singletV4_3_eq_lineupVertex {N d : ℕ} (hN : Even N) (hN6 : 6 ≤ N)
    (hd : N / 2 + 3 ≤ d) {w : Fin 4 → ℝ} (hsum : w 0 + w 1 + w 2 + w 3 = 1) :
    singletV4_3 N d w = lineupVertex w (singletLineup4 hN hN6 hd
      (singletState (cfgC2b N d hN (by omega) (by omega))
        (cfgC2b_spin hN (by omega) (by omega)).1 (cfgC2b_spin hN (by omega) (by omega)).2)
      (singletState (cfgC2a N d hN (by omega) (by omega))
        (cfgC2a_spin hN (by omega) (by omega)).1 (cfgC2a_spin hN (by omega) (by omega)).2)) := by
  rw [singletV4_3_eq_patchVec (by omega)]
  refine (lineupVertex_eq_patchVec (M := N / 2 - 1) (k := 3)
    (by simpa [Fin.sum_univ_four] using hsum)
    (a := ![ ![2, 0, 0], ![1, 1, 0], ![0, 2, 0], ![1, 0, 1] ])
    (fun J ↦ ?_) (fun t ↦ ?_)).symm
  · fin_cases J <;> (dsimp [singletLineup4]; rw [singletState_cfg]) <;>
      (first | rw [cfgC0_def] | rw [cfgC1_def] | rw [cfgC2b_def] | rw [cfgC2a_def]) <;>
      refine occVec_mkSingletCfg_eq_patchVec (M := N / 2 - 1) (k := 3)
        (by omega) _ _ (by omega) (by omega) (by omega)
        fun t ↦ by
          fin_cases t <;> dsimp <;>
            (first | rw [patchOcc_eq_ite0] | rw [patchOcc_eq_ite2] | rw [patchOcc_eq_ite3]) <;>
            dsimp <;> split_ifs <;> first | omega | norm_num
  · fin_cases t <;> simp [Fin.sum_univ_four] <;> linarith

private lemma singletV4_4_eq_lineupVertex {N d : ℕ} (hN : Even N) (hN6 : 6 ≤ N)
    (hd : N / 2 + 3 ≤ d) {w : Fin 4 → ℝ} (hsum : w 0 + w 1 + w 2 + w 3 = 1) :
    singletV4_4 N d w = lineupVertex w (singletLineup4 hN hN6 hd
      (singletState (cfgC2b N d hN (by omega) (by omega))
        (cfgC2b_spin hN (by omega) (by omega)).1 (cfgC2b_spin hN (by omega) (by omega)).2)
      (singletState (cfgC2c N d hN (by omega) (by omega))
        (cfgC2c_spin hN (by omega) (by omega)).1 (cfgC2c_spin hN (by omega) (by omega)).2)) := by
  rw [singletV4_4_eq_patchVec (by omega)]
  refine (lineupVertex_eq_patchVec (M := N / 2 - 2) (k := 3)
    (by simpa [Fin.sum_univ_four] using hsum)
    (a := ![ ![2, 2, 0], ![2, 1, 1], ![2, 0, 2], ![1, 2, 1] ])
    (fun J ↦ ?_) (fun t ↦ ?_)).symm
  · fin_cases J <;> (dsimp [singletLineup4]; rw [singletState_cfg]) <;>
      (first | rw [cfgC0_def] | rw [cfgC1_def] | rw [cfgC2b_def] | rw [cfgC2c_def]) <;>
      refine occVec_mkSingletCfg_eq_patchVec (M := N / 2 - 2) (k := 3)
        (by omega) _ _ (by omega) (by omega) (by omega)
        fun t ↦ by
          fin_cases t <;> dsimp <;>
            (first | rw [patchOcc_eq_ite0] | rw [patchOcc_eq_ite2] | rw [patchOcc_eq_ite3]) <;>
            dsimp <;> split_ifs <;> first | omega | norm_num
  · fin_cases t <;> simp [Fin.sum_univ_four] <;> linarith

private lemma singletV4_5_eq_lineupVertex {N d : ℕ} (hN : Even N) (hN6 : 6 ≤ N)
    (hd : N / 2 + 3 ≤ d) {w : Fin 4 → ℝ} (hsum : w 0 + w 1 + w 2 + w 3 = 1) :
    singletV4_5 N d w = lineupVertex w (singletLineup4 hN hN6 hd
      (singletState (cfgC2c N d hN (by omega) (by omega))
        (cfgC2c_spin hN (by omega) (by omega)).1 (cfgC2c_spin hN (by omega) (by omega)).2)
      (singletState (cfgC2b N d hN (by omega) (by omega))
        (cfgC2b_spin hN (by omega) (by omega)).1 (cfgC2b_spin hN (by omega) (by omega)).2)) := by
  rw [singletV4_5_eq_patchVec (by omega)]
  refine (lineupVertex_eq_patchVec (M := N / 2 - 2) (k := 3)
    (by simpa [Fin.sum_univ_four] using hsum)
    (a := ![ ![2, 2, 0], ![2, 1, 1], ![1, 2, 1], ![2, 0, 2] ])
    (fun J ↦ ?_) (fun t ↦ ?_)).symm
  · fin_cases J <;> (dsimp [singletLineup4]; rw [singletState_cfg]) <;>
      (first | rw [cfgC0_def] | rw [cfgC1_def] | rw [cfgC2c_def] | rw [cfgC2b_def]) <;>
      refine occVec_mkSingletCfg_eq_patchVec (M := N / 2 - 2) (k := 3)
        (by omega) _ _ (by omega) (by omega) (by omega)
        fun t ↦ by
          fin_cases t <;> dsimp <;>
            (first | rw [patchOcc_eq_ite0] | rw [patchOcc_eq_ite2] | rw [patchOcc_eq_ite3]) <;>
            dsimp <;> split_ifs <;> first | omega | norm_num
  · fin_cases t <;> simp [Fin.sum_univ_four] <;> linarith

private lemma singletV4_6_eq_lineupVertex {N d : ℕ} (hN : Even N) (hN6 : 6 ≤ N)
    (hd : N / 2 + 3 ≤ d) {w : Fin 4 → ℝ} (hsum : w 0 + w 1 + w 2 + w 3 = 1) :
    singletV4_6 N d w = lineupVertex w (singletLineup4 hN hN6 hd
      (singletState (cfgC2a N d hN (by omega) (by omega))
        (cfgC2a_spin hN (by omega) (by omega)).1 (cfgC2a_spin hN (by omega) (by omega)).2)
      (singletState (cfgC2c N d hN (by omega) (by omega))
        (cfgC2c_spin hN (by omega) (by omega)).1 (cfgC2c_spin hN (by omega) (by omega)).2)) := by
  rw [singletV4_6_eq_patchVec (by omega)]
  refine (lineupVertex_eq_patchVec (M := N / 2 - 2) (k := 4)
    (by simpa [Fin.sum_univ_four] using hsum)
    (a := ![ ![2, 2, 0, 0], ![2, 1, 1, 0], ![2, 1, 0, 1], ![1, 2, 1, 0] ])
    (fun J ↦ ?_) (fun t ↦ ?_)).symm
  · fin_cases J <;> (dsimp [singletLineup4]; rw [singletState_cfg]) <;>
      (first | rw [cfgC0_def] | rw [cfgC1_def] | rw [cfgC2a_def] | rw [cfgC2c_def]) <;>
      refine occVec_mkSingletCfg_eq_patchVec (M := N / 2 - 2) (k := 4)
        (by omega) _ _ (by omega) (by omega) (by omega)
        fun t ↦ by
          fin_cases t <;> dsimp <;>
            (first | rw [patchOcc_eq_ite0] | rw [patchOcc_eq_ite2] | rw [patchOcc_eq_ite3]) <;>
            dsimp <;> split_ifs <;> first | omega | norm_num
  · fin_cases t <;> simp [Fin.sum_univ_four] <;> linarith

private lemma singletV4_7_eq_lineupVertex {N d : ℕ} (hN : Even N) (hN6 : 6 ≤ N)
    (hd : N / 2 + 3 ≤ d) {w : Fin 4 → ℝ} (hsum : w 0 + w 1 + w 2 + w 3 = 1) :
    singletV4_7 N d w = lineupVertex w (singletLineup4 hN hN6 hd
      (singletState (cfgC2c N d hN (by omega) (by omega))
        (cfgC2c_spin hN (by omega) (by omega)).1 (cfgC2c_spin hN (by omega) (by omega)).2)
      (singletState (cfgC2a N d hN (by omega) (by omega))
        (cfgC2a_spin hN (by omega) (by omega)).1 (cfgC2a_spin hN (by omega) (by omega)).2)) := by
  rw [singletV4_7_eq_patchVec (by omega)]
  refine (lineupVertex_eq_patchVec (M := N / 2 - 2) (k := 4)
    (by simpa [Fin.sum_univ_four] using hsum)
    (a := ![ ![2, 2, 0, 0], ![2, 1, 1, 0], ![1, 2, 1, 0], ![2, 1, 0, 1] ])
    (fun J ↦ ?_) (fun t ↦ ?_)).symm
  · fin_cases J <;> (dsimp [singletLineup4]; rw [singletState_cfg]) <;>
      (first | rw [cfgC0_def] | rw [cfgC1_def] | rw [cfgC2c_def] | rw [cfgC2a_def]) <;>
      refine occVec_mkSingletCfg_eq_patchVec (M := N / 2 - 2) (k := 4)
        (by omega) _ _ (by omega) (by omega) (by omega)
        fun t ↦ by
          fin_cases t <;> dsimp <;>
            (first | rw [patchOcc_eq_ite0] | rw [patchOcc_eq_ite2] | rw [patchOcc_eq_ite3]) <;>
            dsimp <;> split_ifs <;> first | omega | norm_num
  · fin_cases t <;> simp [Fin.sum_univ_four] <;> linarith

private lemma singletV4_8_eq_lineupVertex {N d : ℕ} (hN : Even N) (hN6 : 6 ≤ N)
    (hd : N / 2 + 3 ≤ d) {w : Fin 4 → ℝ} (hsum : w 0 + w 1 + w 2 + w 3 = 1) :
    singletV4_8 N d w = lineupVertex w (singletLineup4 hN hN6 hd
      (singletState (cfgC2c N d hN (by omega) (by omega))
        (cfgC2c_spin hN (by omega) (by omega)).1 (cfgC2c_spin hN (by omega) (by omega)).2)
      (singletState (cfgC3e N d hN hN6 (by omega))
        (cfgC3e_spin hN hN6 (by omega)).1 (cfgC3e_spin hN hN6 (by omega)).2)) := by
  rw [singletV4_8_eq_patchVec hN6]
  refine (lineupVertex_eq_patchVec (M := N / 2 - 3) (k := 4)
    (by simpa [Fin.sum_univ_four] using hsum)
    (a := ![ ![2, 2, 2, 0], ![2, 2, 1, 1], ![2, 1, 2, 1], ![1, 2, 2, 1] ])
    (fun J ↦ ?_) (fun t ↦ ?_)).symm
  · fin_cases J <;> (dsimp [singletLineup4]; rw [singletState_cfg]) <;>
      (first | rw [cfgC0_def] | rw [cfgC1_def] | rw [cfgC2c_def] | rw [cfgC3e_def]) <;>
      refine occVec_mkSingletCfg_eq_patchVec (M := N / 2 - 3) (k := 4)
        (by omega) _ _ (by omega) (by omega) (by omega)
        fun t ↦ by
          fin_cases t <;> dsimp <;>
            (first | rw [patchOcc_eq_ite0] | rw [patchOcc_eq_ite2] |
              rw [patchOcc_eq_ite3] | rw [patchOcc_eq_ite4]) <;>
            dsimp <;> split_ifs <;> first | omega | norm_num
  · fin_cases t <;> simp [Fin.sum_univ_four] <;> linarith

/-- **Singlet `r = 4` generating vertices (`Eq. (37)`)**: under `Even N`, `6 ≤ N`,
`N / 2 + 3 ≤ d`, and `w 0 + w 1 + w 2 + w 3 = 1`, the generating vertices of `Σ_{N,0}(w)` are
`singletV4_1` through `singletV4_8`. -/
theorem generatingVertices_singlet_four {N d : ℕ} (hN : Even N) (hN6 : 6 ≤ N)
    (hd : N / 2 + 3 ≤ d) {w : Fin 4 → ℝ} (hsum : w 0 + w 1 + w 2 + w 3 = 1) :
    generatingVertices N 0 d 4 w =
      {singletV4_1 N d w, singletV4_2 N d w, singletV4_3 N d w, singletV4_4 N d w,
       singletV4_5 N d w, singletV4_6 N d w, singletV4_7 N d w, singletV4_8 N d w} := by
  ext v
  simp only [generatingVertices_def, Set.mem_ofPred_eq, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨l, hl, rfl⟩
    obtain ⟨hl0, hl1⟩ := validLineup_singlet_head hN (by omega) (by omega) (by omega) hl
    have hl0 : l 0 = singletState (cfgC0 N d hN (by omega))
        (cfgC0_spin hN (by omega)).1 (cfgC0_spin hN (by omega)).2 := hl0
    have hl1 : l 1 = singletState (cfgC1 N d hN (by omega) (by omega))
        (cfgC1_spin hN (by omega) (by omega)).1 (cfgC1_spin hN (by omega) (by omega)).2 := hl1
    have h0cfg : (l 0).1.1 = cfgC0 N d hN (by omega) := by rw [hl0, singletState_cfg]
    have h1cfg : (l 1).1.1 = cfgC1 N d hN (by omega) (by omega) := by rw [hl1, singletState_cfg]
    have hord0 := singlet_strict_order hN (by omega) (show N / 2 + 1 ≤ d by omega)
    have hord3 := singlet_r3_strict_order hN (by omega) (show N / 2 + 2 ≤ d by omega)
    have hord4 := singlet_r4_strict_order hN hN6 hd
    have hne := cfgC2_pairwise_ne hN hN6 hd
    have hgt1_of : ∀ k : Fin 4, 2 ≤ k.1 → cfgC1 N d hN (by omega) (by omega) < (l k).1.1 := by
      intro k hk
      have hne0 : (l k).1.1 ≠ cfgC0 N d hN (by omega) := fun h ↦ by
        have hk0 : l k = l 0 := spinState_eq_of_cfg_eq (h.trans h0cfg.symm)
          (by rw [h0cfg]; exact (cfgC0_spin hN (by omega)).2)
        have hv := congrArg Fin.val (hl.injective hk0); dsimp at hv; omega
      have hne1 : (l k).1.1 ≠ cfgC1 N d hN (by omega) (by omega) := fun h ↦ by
        have hk1 : l k = l 1 := spinState_eq_of_cfg_eq (h.trans h1cfg.symm)
          (by rw [h1cfg]; exact (cfgC1_spin hN (by omega) (by omega)).2)
        have hv := congrArg Fin.val (hl.injective hk1); dsimp at hv; omega
      exact lt_of_le_of_ne (cfgC1_le_of_ne_cfgC0 hN (by omega) (by omega) hne0) (Ne.symm hne1)
    have h_not_lt2 : ∀ {x : OrbitalConfig N d}, x.IsSpinValid 0 → spinMultiplicity 0 x = 1 →
        cfgC1 N d hN (by omega) (by omega) < x → ¬ (x < (l 2).1.1) := by
      intro x hx hm h1x hlt
      obtain ⟨a, ha, haeq⟩ := hl.respects_le (s₁ := singletState x hx hm)
        (by rw [singletState_cfg]; exact hlt) rfl
      have ha01 : a = 0 ∨ a = 1 := by have := Fin.lt_def.mp ha; dsimp at this; omega
      have hcfg : (l a).1.1 = x := by rw [haeq, singletState_cfg]
      rcases ha01 with rfl | rfl
      · rw [h0cfg] at hcfg; exact (hord0.trans h1x).ne hcfg
      · rw [h1cfg] at hcfg; exact h1x.ne hcfg
    have h_not_lt3 : ∀ {x : OrbitalConfig N d}, x.IsSpinValid 0 → spinMultiplicity 0 x = 1 →
        cfgC1 N d hN (by omega) (by omega) < x → x ≠ (l 2).1.1 → ¬ (x < (l 3).1.1) := by
      intro x hx hm h1x hx2 hlt
      obtain ⟨a, ha, haeq⟩ := hl.respects_le (s₁ := singletState x hx hm)
        (by rw [singletState_cfg]; exact hlt) rfl
      have ha012 : a = 0 ∨ a = 1 ∨ a = 2 := by have := Fin.lt_def.mp ha; dsimp at this; omega
      have hcfg : (l a).1.1 = x := by rw [haeq, singletState_cfg]
      rcases ha012 with rfl | rfl | rfl
      · rw [h0cfg] at hcfg; exact (hord0.trans h1x).ne hcfg
      · rw [h1cfg] at hcfg; exact h1x.ne hcfg
      · exact hx2 hcfg.symm
    have pin_l2 : ∀ {x : OrbitalConfig N d} (hx : x.IsSpinValid 0) (hm : spinMultiplicity 0 x = 1),
        cfgC1 N d hN (by omega) (by omega) < x → x ≤ (l 2).1.1 →
        l 2 = singletState x hx hm := fun hx hm h1x hle ↦
      spinState_eq_of_cfg_eq (by
        rw [singletState_cfg]; by_contra hne
        exact h_not_lt2 hx hm h1x (lt_of_le_of_ne hle (Ne.symm hne)))
        (by rw [singletState_cfg]; exact hm)
    have pin_l3 : ∀ {x : OrbitalConfig N d} (hx : x.IsSpinValid 0) (hm : spinMultiplicity 0 x = 1),
        cfgC1 N d hN (by omega) (by omega) < x → x ≠ (l 2).1.1 → x ≤ (l 3).1.1 →
        l 3 = singletState x hx hm := fun hx hm h1x hx2 hle ↦
      spinState_eq_of_cfg_eq (by
        rw [singletState_cfg]; by_contra hne
        exact h_not_lt3 hx hm h1x hx2 (lt_of_le_of_ne hle (Ne.symm hne)))
        (by rw [singletState_cfg]; exact hm)
    have hl_match : ∀ c₂ c₃, l 2 = c₂ → l 3 = c₃ →
        l = singletLineup4 hN hN6 hd c₂ c₃ := fun c₂ c₃ h2 h3 ↦ funext fun i ↦ by
      fin_cases i <;> [exact hl0; exact hl1; exact h2; exact h3]
    rcases cfgC2_cover_of_gt_cfgC1 hN (by omega) (by omega) (hgt1_of 2 (by decide)) with
      ha2 | hb2 | hc2
    · have hl2 := pin_l2 (cfgC2a_spin hN (by omega) (by omega)).1
        (cfgC2a_spin hN (by omega) (by omega)).2 hord3.1 ha2
      have h2cfg : (l 2).1.1 = cfgC2a N d hN (by omega) (by omega) := by
        rw [hl2, singletState_cfg]
      rcases cfgC2_cover_of_gt_cfgC1 hN (by omega) (by omega) (hgt1_of 3 (by decide)) with
        ha3 | hb3 | hc3
      · have hne2a3 : (l 3).1.1 ≠ cfgC2a N d hN (by omega) (by omega) := fun h ↦ by
          have h32 : l 3 = l 2 := spinState_eq_of_cfg_eq (h.trans h2cfg.symm)
            (by rw [h2cfg]; exact (cfgC2a_spin hN (by omega) (by omega)).2)
          exact absurd (hl.injective h32) (by decide)
        rcases cfgC3_cover_of_gt_cfgC2a hN (by omega) hd (lt_of_le_of_ne ha3 (Ne.symm hne2a3))
          with h3a | h3b | h3d
        · have hl3 := pin_l3 (cfgC3a_spin hN (by omega) hd).1
            (cfgC3a_spin hN (by omega) hd).2 (hord3.1.trans hord4.1)
            (by rw [h2cfg]; exact hord4.1.ne') h3a
          left; rw [hl_match _ _ hl2 hl3, ← singletV4_1_eq_lineupVertex hN hN6 hd hsum]
        · exact absurd (lt_of_lt_of_le hord4.2.2.2.1 h3b)
            (h_not_lt3 (cfgC2b_spin hN (by omega) (by omega)).1
              (cfgC2b_spin hN (by omega) (by omega)).2 hord3.2.1 (by rw [h2cfg]; exact hne.1.symm))
        · exact absurd (lt_of_lt_of_le hord4.2.2.2.2.2.2.1 h3d)
            (h_not_lt3 (cfgC2c_spin hN (by omega) (by omega)).1
              (cfgC2c_spin hN (by omega) (by omega)).2 hord3.2.2
              (by rw [h2cfg]; exact hne.2.1.symm))
      · have hl3 := pin_l3 (cfgC2b_spin hN (by omega) (by omega)).1
          (cfgC2b_spin hN (by omega) (by omega)).2 hord3.2.1 (by rw [h2cfg]; exact hne.1.symm) hb3
        right; left; rw [hl_match _ _ hl2 hl3, ← singletV4_2_eq_lineupVertex hN hN6 hd hsum]
      · have hl3 := pin_l3 (cfgC2c_spin hN (by omega) (by omega)).1
          (cfgC2c_spin hN (by omega) (by omega)).2 hord3.2.2 (by rw [h2cfg]; exact hne.2.1.symm) hc3
        right; right; right; right; right; left
        rw [hl_match _ _ hl2 hl3, ← singletV4_6_eq_lineupVertex hN hN6 hd hsum]
    · have hl2 := pin_l2 (cfgC2b_spin hN (by omega) (by omega)).1
        (cfgC2b_spin hN (by omega) (by omega)).2 hord3.2.1 hb2
      have h2cfg : (l 2).1.1 = cfgC2b N d hN (by omega) (by omega) := by
        rw [hl2, singletState_cfg]
      rcases cfgC2_cover_of_gt_cfgC1 hN (by omega) (by omega) (hgt1_of 3 (by decide)) with
        ha3 | hb3 | hc3
      · have hl3 := pin_l3 (cfgC2a_spin hN (by omega) (by omega)).1
          (cfgC2a_spin hN (by omega) (by omega)).2 hord3.1 (by rw [h2cfg]; exact hne.1) ha3
        right; right; left
        rw [hl_match _ _ hl2 hl3, ← singletV4_3_eq_lineupVertex hN hN6 hd hsum]
      · have hne2b3 : (l 3).1.1 ≠ cfgC2b N d hN (by omega) (by omega) := fun h ↦ by
          have h32 : l 3 = l 2 := spinState_eq_of_cfg_eq (h.trans h2cfg.symm)
            (by rw [h2cfg]; exact (cfgC2b_spin hN (by omega) (by omega)).2)
          exact absurd (hl.injective h32) (by decide)
        rcases cfgC3_cover_of_gt_cfgC2b hN (by omega) (by omega)
            (lt_of_le_of_ne hb3 (Ne.symm hne2b3)) with h3b | h3c
        · exact absurd (lt_of_lt_of_le hord4.2.1 h3b)
            (h_not_lt3 (cfgC2a_spin hN (by omega) (by omega)).1
              (cfgC2a_spin hN (by omega) (by omega)).2 hord3.1 (by rw [h2cfg]; exact hne.1))
        · exact absurd (lt_of_lt_of_le hord4.2.2.2.2.2.1 h3c)
            (h_not_lt3 (cfgC2c_spin hN (by omega) (by omega)).1
              (cfgC2c_spin hN (by omega) (by omega)).2 hord3.2.2
              (by rw [h2cfg]; exact hne.2.2.symm))
      · have hl3 := pin_l3 (cfgC2c_spin hN (by omega) (by omega)).1
          (cfgC2c_spin hN (by omega) (by omega)).2 hord3.2.2 (by rw [h2cfg]; exact hne.2.2.symm) hc3
        right; right; right; left
        rw [hl_match _ _ hl2 hl3, ← singletV4_4_eq_lineupVertex hN hN6 hd hsum]
    · have hl2 := pin_l2 (cfgC2c_spin hN (by omega) (by omega)).1
        (cfgC2c_spin hN (by omega) (by omega)).2 hord3.2.2 hc2
      have h2cfg : (l 2).1.1 = cfgC2c N d hN (by omega) (by omega) := by
        rw [hl2, singletState_cfg]
      rcases cfgC2_cover_of_gt_cfgC1 hN (by omega) (by omega) (hgt1_of 3 (by decide)) with
        ha3 | hb3 | hc3
      · have hl3 := pin_l3 (cfgC2a_spin hN (by omega) (by omega)).1
          (cfgC2a_spin hN (by omega) (by omega)).2 hord3.1 (by rw [h2cfg]; exact hne.2.1) ha3
        right; right; right; right; right; right; left
        rw [hl_match _ _ hl2 hl3, ← singletV4_7_eq_lineupVertex hN hN6 hd hsum]
      · have hl3 := pin_l3 (cfgC2b_spin hN (by omega) (by omega)).1
          (cfgC2b_spin hN (by omega) (by omega)).2 hord3.2.1 (by rw [h2cfg]; exact hne.2.2) hb3
        right; right; right; right; left
        rw [hl_match _ _ hl2 hl3, ← singletV4_5_eq_lineupVertex hN hN6 hd hsum]
      · have hne2c3 : (l 3).1.1 ≠ cfgC2c N d hN (by omega) (by omega) := fun h ↦ by
          have h32 : l 3 = l 2 := spinState_eq_of_cfg_eq (h.trans h2cfg.symm)
            (by rw [h2cfg]; exact (cfgC2c_spin hN (by omega) (by omega)).2)
          exact absurd (hl.injective h32) (by decide)
        rcases cfgC3_cover_of_gt_cfgC2c hN hN6 (by omega)
            (lt_of_le_of_ne hc3 (Ne.symm hne2c3)) with h3c | h3d | h3e
        · exact absurd (lt_of_lt_of_le hord4.2.2.2.2.1 h3c)
            (h_not_lt3 (cfgC2b_spin hN (by omega) (by omega)).1
              (cfgC2b_spin hN (by omega) (by omega)).2 hord3.2.1 (by rw [h2cfg]; exact hne.2.2))
        · exact absurd (lt_of_lt_of_le hord4.2.2.1 h3d)
            (h_not_lt3 (cfgC2a_spin hN (by omega) (by omega)).1
              (cfgC2a_spin hN (by omega) (by omega)).2 hord3.1 (by rw [h2cfg]; exact hne.2.1))
        · have hl3 := pin_l3 (cfgC3e_spin hN hN6 (by omega)).1
            (cfgC3e_spin hN hN6 (by omega)).2 (hord3.2.2.trans hord4.2.2.2.2.2.2.2)
            (by rw [h2cfg]; exact hord4.2.2.2.2.2.2.2.ne') h3e
          right; right; right; right; right; right; right
          rw [hl_match _ _ hl2 hl3, ← singletV4_8_eq_lineupVertex hN hN6 hd hsum]
  · obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8⟩ := singletLineup4_all_valid hN hN6 hd
    rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨_, v1, singletV4_1_eq_lineupVertex hN hN6 hd hsum⟩
    · exact ⟨_, v2, singletV4_2_eq_lineupVertex hN hN6 hd hsum⟩
    · exact ⟨_, v3, singletV4_3_eq_lineupVertex hN hN6 hd hsum⟩
    · exact ⟨_, v4, singletV4_4_eq_lineupVertex hN hN6 hd hsum⟩
    · exact ⟨_, v5, singletV4_5_eq_lineupVertex hN hN6 hd hsum⟩
    · exact ⟨_, v6, singletV4_6_eq_lineupVertex hN hN6 hd hsum⟩
    · exact ⟨_, v7, singletV4_7_eq_lineupVertex hN hN6 hd hsum⟩
    · exact ⟨_, v8, singletV4_8_eq_lineupVertex hN hN6 hd hsum⟩

end SingletR4VRep

end Papers.arxiv_2412_01805
