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

public import Papers.arxiv_2412_01805.GenericPolytopeConstraints
public import Papers.arxiv_2412_01805.GenericExcitations

import PaperLib.Analysis.Convex.MajorizationPolytope
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Generic Spin-Adapted Spectral Polytope Constraints (`r = 3`)

Formalization of Section 4.3, Eqs. (30)–(31), and Appendix A.1 (`r = 3`) of
Liebert–Castillo–Labbé–Maciazek–Schilling (`arXiv:2412.01805v1`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Generic `r = 3` V-rep (`Sec. 4.3`, Eq. (30))**:
   `genericV3_1`–`genericV3_6` and `generatingVertices_generic_three` proving that under
   `SatisfiesStability N twoS d 3` the generating vertices are `{v⁽¹⁾, …, v⁽⁶⁾}`.
2. **Generic `r = 3` H-rep equivalence (`Sec. 4.3`, Eq. (31), App. A.1)**:
   `SatisfiesGenericR3Constraints` and `generic_r3_vrep_iff_hrep` via the 6-cone normal-fan ray
   decomposition (`f_K + f_J`, `f_{K-1} + f_{K+1} + f_J`, `f_K + f_{J-1} + f_{J+1}`).
3. **Hierarchy limit and strict refinement (`Sec. 4.3`)**:
   `satisfiesGenericR3Constraints_zero_last_iff`, `spectralPolytopeVRep_three_zero_last_eq_two`,
   and `generic_r3_strict_refinement_witness` (`N = d = 6, twoS = 2` at `w = ![1/2, 1/3, 1/6]`).

## Main declarations

* `Papers.arxiv_2412_01805.genericV3_1`–`genericV3_6`,
  `Papers.arxiv_2412_01805.generatingVertices_generic_three`.
* `Papers.arxiv_2412_01805.SatisfiesGenericR3Constraints`,
  `Papers.arxiv_2412_01805.generic_r3_vrep_iff_hrep`.
* `Papers.arxiv_2412_01805.satisfiesGenericR3Constraints_zero_last_iff`,
  `Papers.arxiv_2412_01805.spectralPolytopeVRep_three_zero_last_eq_two`,
  `Papers.arxiv_2412_01805.generic_r3_strict_refinement_witness`.

## Source correspondence

* `w-spin-v5quantum.tex` (`arXiv:2412.01805v1`), Section 4.3
  (`\label{sec:r3}`, Eqs. (30)–(31)) and Appendix A.1.

## Formalization Notes

None in this module; see `ConfigurationPoset.lean`.
-/

public section

namespace Papers.arxiv_2412_01805

open Finset Function

section GenericR3

/-- First generating vertex `v⁽¹⁾` for generic `r = 3` (`Eq. (30)`, lineup `(c₀, eB, eA)`). -/
def genericV3_1 (N twoS d : ℕ) (w : Fin 3 → ℝ) : Fin d → ℝ := fun i ↦
  if i.1 < (N - twoS) / 2 - 1 then 2
  else if i.1 = (N - twoS) / 2 - 1 then 2 - w 1
  else if i.1 = (N - twoS) / 2 then 1 + w 1
  else if i.1 = (N + twoS) / 2 - 1 then w 0 + w 1
  else if i.1 = (N + twoS) / 2 then 1 - w 0 - w 1
  else if i.1 < (N + twoS) / 2 then 1
  else 0

/-- Definitional expansion of `genericV3_1`. -/
theorem genericV3_1_def (N twoS d : ℕ) (w : Fin 3 → ℝ) :
    genericV3_1 N twoS d w = fun i ↦
      if i.1 < (N - twoS) / 2 - 1 then 2
      else if i.1 = (N - twoS) / 2 - 1 then 2 - w 1
      else if i.1 = (N - twoS) / 2 then 1 + w 1
      else if i.1 = (N + twoS) / 2 - 1 then w 0 + w 1
      else if i.1 = (N + twoS) / 2 then 1 - w 0 - w 1
      else if i.1 < (N + twoS) / 2 then 1
      else 0 := by
  delta genericV3_1; rfl

/-- Coordinate evaluation of `genericV3_1`. -/
@[simp, grind =]
theorem genericV3_1_apply (N twoS d : ℕ) (w : Fin 3 → ℝ) (i : Fin d) :
    genericV3_1 N twoS d w i =
      if i.1 < (N - twoS) / 2 - 1 then 2
      else if i.1 = (N - twoS) / 2 - 1 then 2 - w 1
      else if i.1 = (N - twoS) / 2 then 1 + w 1
      else if i.1 = (N + twoS) / 2 - 1 then w 0 + w 1
      else if i.1 = (N + twoS) / 2 then 1 - w 0 - w 1
      else if i.1 < (N + twoS) / 2 then 1
      else 0 := by
  rw [genericV3_1_def]

/-- Second generating vertex `v⁽²⁾` for generic `r = 3` (`Eq. (30)`, lineup `(c₀, eA, eB)`). -/
def genericV3_2 (N twoS d : ℕ) (w : Fin 3 → ℝ) : Fin d → ℝ := fun i ↦
  if i.1 < (N - twoS) / 2 - 1 then 2
  else if i.1 = (N - twoS) / 2 - 1 then 1 + w 0 + w 1
  else if i.1 = (N - twoS) / 2 then 2 - w 0 - w 1
  else if i.1 = (N + twoS) / 2 - 1 then 1 - w 1
  else if i.1 = (N + twoS) / 2 then w 1
  else if i.1 < (N + twoS) / 2 then 1
  else 0

/-- Definitional expansion of `genericV3_2`. -/
theorem genericV3_2_def (N twoS d : ℕ) (w : Fin 3 → ℝ) :
    genericV3_2 N twoS d w = fun i ↦
      if i.1 < (N - twoS) / 2 - 1 then 2
      else if i.1 = (N - twoS) / 2 - 1 then 1 + w 0 + w 1
      else if i.1 = (N - twoS) / 2 then 2 - w 0 - w 1
      else if i.1 = (N + twoS) / 2 - 1 then 1 - w 1
      else if i.1 = (N + twoS) / 2 then w 1
      else if i.1 < (N + twoS) / 2 then 1
      else 0 := by
  delta genericV3_2; rfl

/-- Coordinate evaluation of `genericV3_2`. -/
@[simp, grind =]
theorem genericV3_2_apply (N twoS d : ℕ) (w : Fin 3 → ℝ) (i : Fin d) :
    genericV3_2 N twoS d w i =
      if i.1 < (N - twoS) / 2 - 1 then 2
      else if i.1 = (N - twoS) / 2 - 1 then 1 + w 0 + w 1
      else if i.1 = (N - twoS) / 2 then 2 - w 0 - w 1
      else if i.1 = (N + twoS) / 2 - 1 then 1 - w 1
      else if i.1 = (N + twoS) / 2 then w 1
      else if i.1 < (N + twoS) / 2 then 1
      else 0 := by
  rw [genericV3_2_def]

/-- Third generating vertex `v⁽³⁾` for generic `r = 3` (`Eq. (30)`, `(c₀, eB, excB3)`). -/
def genericV3_3 (N twoS d : ℕ) (w : Fin 3 → ℝ) : Fin d → ℝ := fun i ↦
  if i.1 < (N - twoS) / 2 - 1 then 2
  else if i.1 = (N - twoS) / 2 - 1 then 1 + w 0
  else if i.1 = (N - twoS) / 2 then 1 + w 1
  else if i.1 = (N - twoS) / 2 + 1 then 2 - w 0 - w 1
  else if i.1 < (N + twoS) / 2 then 1
  else 0

/-- Definitional expansion of `genericV3_3`. -/
theorem genericV3_3_def (N twoS d : ℕ) (w : Fin 3 → ℝ) :
    genericV3_3 N twoS d w = fun i ↦
      if i.1 < (N - twoS) / 2 - 1 then 2
      else if i.1 = (N - twoS) / 2 - 1 then 1 + w 0
      else if i.1 = (N - twoS) / 2 then 1 + w 1
      else if i.1 = (N - twoS) / 2 + 1 then 2 - w 0 - w 1
      else if i.1 < (N + twoS) / 2 then 1
      else 0 := by
  delta genericV3_3; rfl

/-- Coordinate evaluation of `genericV3_3`. -/
@[simp, grind =]
theorem genericV3_3_apply (N twoS d : ℕ) (w : Fin 3 → ℝ) (i : Fin d) :
    genericV3_3 N twoS d w i =
      if i.1 < (N - twoS) / 2 - 1 then 2
      else if i.1 = (N - twoS) / 2 - 1 then 1 + w 0
      else if i.1 = (N - twoS) / 2 then 1 + w 1
      else if i.1 = (N - twoS) / 2 + 1 then 2 - w 0 - w 1
      else if i.1 < (N + twoS) / 2 then 1
      else 0 := by
  rw [genericV3_3_def]

/-- Fourth generating vertex `v⁽⁴⁾` for generic `r = 3` (`Eq. (30)`, `(c₀, eB, excB4)`). -/
def genericV3_4 (N twoS d : ℕ) (w : Fin 3 → ℝ) : Fin d → ℝ := fun i ↦
  if i.1 < (N - twoS) / 2 - 2 then 2
  else if i.1 = (N - twoS) / 2 - 2 then 1 + w 0 + w 1
  else if i.1 = (N - twoS) / 2 - 1 then 2 - w 1
  else if i.1 = (N - twoS) / 2 then 2 - w 0
  else if i.1 < (N + twoS) / 2 then 1
  else 0

/-- Definitional expansion of `genericV3_4`. -/
theorem genericV3_4_def (N twoS d : ℕ) (w : Fin 3 → ℝ) :
    genericV3_4 N twoS d w = fun i ↦
      if i.1 < (N - twoS) / 2 - 2 then 2
      else if i.1 = (N - twoS) / 2 - 2 then 1 + w 0 + w 1
      else if i.1 = (N - twoS) / 2 - 1 then 2 - w 1
      else if i.1 = (N - twoS) / 2 then 2 - w 0
      else if i.1 < (N + twoS) / 2 then 1
      else 0 := by
  delta genericV3_4; rfl

/-- Coordinate evaluation of `genericV3_4`. -/
@[simp, grind =]
theorem genericV3_4_apply (N twoS d : ℕ) (w : Fin 3 → ℝ) (i : Fin d) :
    genericV3_4 N twoS d w i =
      if i.1 < (N - twoS) / 2 - 2 then 2
      else if i.1 = (N - twoS) / 2 - 2 then 1 + w 0 + w 1
      else if i.1 = (N - twoS) / 2 - 1 then 2 - w 1
      else if i.1 = (N - twoS) / 2 then 2 - w 0
      else if i.1 < (N + twoS) / 2 then 1
      else 0 := by
  rw [genericV3_4_def]

/-- Fifth generating vertex `v⁽⁵⁾` for generic `r = 3` (`Eq. (30)`, `(c₀, eA, excA2)`). -/
def genericV3_5 (N twoS d : ℕ) (w : Fin 3 → ℝ) : Fin d → ℝ := fun i ↦
  if i.1 < (N - twoS) / 2 then 2
  else if i.1 = (N + twoS) / 2 - 1 then w 0
  else if i.1 = (N + twoS) / 2 then w 1
  else if i.1 = (N + twoS) / 2 + 1 then 1 - w 0 - w 1
  else if i.1 < (N + twoS) / 2 - 1 then 1
  else 0

/-- Definitional expansion of `genericV3_5`. -/
theorem genericV3_5_def (N twoS d : ℕ) (w : Fin 3 → ℝ) :
    genericV3_5 N twoS d w = fun i ↦
      if i.1 < (N - twoS) / 2 then 2
      else if i.1 = (N + twoS) / 2 - 1 then w 0
      else if i.1 = (N + twoS) / 2 then w 1
      else if i.1 = (N + twoS) / 2 + 1 then 1 - w 0 - w 1
      else if i.1 < (N + twoS) / 2 - 1 then 1
      else 0 := by
  delta genericV3_5; rfl

/-- Coordinate evaluation of `genericV3_5`. -/
@[simp, grind =]
theorem genericV3_5_apply (N twoS d : ℕ) (w : Fin 3 → ℝ) (i : Fin d) :
    genericV3_5 N twoS d w i =
      if i.1 < (N - twoS) / 2 then 2
      else if i.1 = (N + twoS) / 2 - 1 then w 0
      else if i.1 = (N + twoS) / 2 then w 1
      else if i.1 = (N + twoS) / 2 + 1 then 1 - w 0 - w 1
      else if i.1 < (N + twoS) / 2 - 1 then 1
      else 0 := by
  rw [genericV3_5_def]

/-- Sixth generating vertex `v⁽⁶⁾` for generic `r = 3` (`Eq. (30)`, `(c₀, eA, excA3)`). -/
def genericV3_6 (N twoS d : ℕ) (w : Fin 3 → ℝ) : Fin d → ℝ := fun i ↦
  if i.1 < (N - twoS) / 2 then 2
  else if i.1 = (N + twoS) / 2 - 2 then w 0 + w 1
  else if i.1 = (N + twoS) / 2 - 1 then 1 - w 1
  else if i.1 = (N + twoS) / 2 then 1 - w 0
  else if i.1 < (N + twoS) / 2 - 2 then 1
  else 0

/-- Definitional expansion of `genericV3_6`. -/
theorem genericV3_6_def (N twoS d : ℕ) (w : Fin 3 → ℝ) :
    genericV3_6 N twoS d w = fun i ↦
      if i.1 < (N - twoS) / 2 then 2
      else if i.1 = (N + twoS) / 2 - 2 then w 0 + w 1
      else if i.1 = (N + twoS) / 2 - 1 then 1 - w 1
      else if i.1 = (N + twoS) / 2 then 1 - w 0
      else if i.1 < (N + twoS) / 2 - 2 then 1
      else 0 := by
  delta genericV3_6; rfl

/-- Coordinate evaluation of `genericV3_6`. -/
@[simp, grind =]
theorem genericV3_6_apply (N twoS d : ℕ) (w : Fin 3 → ℝ) (i : Fin d) :
    genericV3_6 N twoS d w i =
      if i.1 < (N - twoS) / 2 then 2
      else if i.1 = (N + twoS) / 2 - 2 then w 0 + w 1
      else if i.1 = (N + twoS) / 2 - 1 then 1 - w 1
      else if i.1 = (N + twoS) / 2 then 1 - w 0
      else if i.1 < (N + twoS) / 2 - 2 then 1
      else 0 := by
  rw [genericV3_6_def]

/-- Generic `r = 3` spectral polytope hyperplane constraints (`Eq. (31)`): the `r = 1`
spin-adapted Pauli constraints, the `r = 2` constraint, and the two new `r = 3` constraints. -/
def SatisfiesGenericR3Constraints (N twoS d : ℕ) (w : Fin 3 → ℝ) (lam : Fin d → ℝ) : Prop :=
  let x := TauCeti.decSort lam
  SatisfiesGenericR2Constraints N twoS d ![w 0, 1 - w 0] lam ∧
    3 * (∑ i : Fin d with i.1 < (N - twoS) / 2 - 1, x i) +
      2 * (∑ i : Fin d with (N - twoS) / 2 - 1 ≤ i.1 ∧ i.1 ≤ (N - twoS) / 2, x i) +
      (∑ i : Fin d with (N - twoS) / 2 + 1 ≤ i.1 ∧ i.1 < (N + twoS) / 2, x i) ≤
        3 * (N : ℝ) - 2 * (twoS : ℝ) - 2 + w 0 + w 1 ∧
    3 * (∑ i : Fin d with i.1 < (N - twoS) / 2, x i) +
      2 * (∑ i : Fin d with (N - twoS) / 2 ≤ i.1 ∧ i.1 < (N + twoS) / 2 - 1, x i) +
      (∑ i : Fin d with (N + twoS) / 2 - 1 ≤ i.1 ∧ i.1 ≤ (N + twoS) / 2, x i) ≤
        3 * (N : ℝ) - (twoS : ℝ) - 2 + w 0 + w 1

/-- Definitional expansion of `SatisfiesGenericR3Constraints`. -/
theorem satisfiesGenericR3Constraints_def (N twoS d : ℕ) (w : Fin 3 → ℝ) (lam : Fin d → ℝ) :
    SatisfiesGenericR3Constraints N twoS d w lam ↔
      SatisfiesGenericR2Constraints N twoS d ![w 0, 1 - w 0] lam ∧
        3 * (∑ i : Fin d with i.1 < (N - twoS) / 2 - 1, TauCeti.decSort lam i) +
          2 * (∑ i : Fin d with (N - twoS) / 2 - 1 ≤ i.1 ∧ i.1 ≤ (N - twoS) / 2,
            TauCeti.decSort lam i) +
          (∑ i : Fin d with (N - twoS) / 2 + 1 ≤ i.1 ∧ i.1 < (N + twoS) / 2,
            TauCeti.decSort lam i) ≤
            3 * (N : ℝ) - 2 * (twoS : ℝ) - 2 + w 0 + w 1 ∧
        3 * (∑ i : Fin d with i.1 < (N - twoS) / 2, TauCeti.decSort lam i) +
          2 * (∑ i : Fin d with (N - twoS) / 2 ≤ i.1 ∧ i.1 < (N + twoS) / 2 - 1,
            TauCeti.decSort lam i) +
          (∑ i : Fin d with (N + twoS) / 2 - 1 ≤ i.1 ∧ i.1 ≤ (N + twoS) / 2,
            TauCeti.decSort lam i) ≤
            3 * (N : ℝ) - (twoS : ℝ) - 2 + w 0 + w 1 := by
  rw [SatisfiesGenericR3Constraints]

/-- Any point satisfying `SatisfiesGenericR3Constraints N twoS d w` satisfies
`SatisfiesGenericR2Constraints N twoS d ![w 0, w1']` for any `w1'`. -/
theorem satisfiesGenericR2Constraints_of_satisfiesGenericR3Constraints {N twoS d : ℕ}
    {w : Fin 3 → ℝ} (w1' : ℝ) {lam : Fin d → ℝ}
    (h : SatisfiesGenericR3Constraints N twoS d w lam) :
    SatisfiesGenericR2Constraints N twoS d ![w 0, w1'] lam := by
  rw [satisfiesGenericR3Constraints_def] at h
  rw [satisfiesGenericR2Constraints_def] at h ⊢
  simpa only [Matrix.cons_val_zero] using h.1

/-- Prefix-sum rewriting identity for the first new generic `r = 3` constraint (`Eq. (31)`). -/
theorem sum_r3_ineq2_eq {d K J : ℕ} (hK : 1 ≤ K) (hKJ : K + 1 ≤ J) (x : Fin d → ℝ) :
    3 * (∑ i : Fin d with i.1 < K - 1, x i) +
      2 * (∑ i : Fin d with K - 1 ≤ i.1 ∧ i.1 ≤ K, x i) +
      (∑ i : Fin d with K + 1 ≤ i.1 ∧ i.1 < J, x i) =
      TauCeti.prefixSum (K - 1) x + TauCeti.prefixSum (K + 1) x + TauCeti.prefixSum J x := by
  have split_prefix : ∀ a b : ℕ, a ≤ b →
      TauCeti.prefixSum b x = TauCeti.prefixSum a x + ∑ i : Fin d with a ≤ i.1 ∧ i.1 < b, x i :=
    fun a b hab ↦ by
      simp only [TauCeti.prefixSum_def]
      rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega)]
      refine Finset.sum_congr (by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega)
        fun _ _ ↦ rfl
  have h1 := split_prefix (K - 1) (K + 1) (by omega)
  have h2 := split_prefix (K + 1) J hKJ
  have hmid : (∑ i : Fin d with K - 1 ≤ i.1 ∧ i.1 < K + 1, x i) =
      ∑ i : Fin d with K - 1 ≤ i.1 ∧ i.1 ≤ K, x i :=
    Finset.sum_congr (by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega) fun _ _ ↦ rfl
  rw [h2, h1, hmid, ← TauCeti.prefixSum_def]
  ring

/-- Prefix-sum rewriting identity for the second new generic `r = 3` constraint (`Eq. (31)`). -/
theorem sum_r3_ineq3_eq {d K J : ℕ} (hKJ : K + 1 ≤ J) (x : Fin d → ℝ) :
    3 * (∑ i : Fin d with i.1 < K, x i) +
      2 * (∑ i : Fin d with K ≤ i.1 ∧ i.1 < J - 1, x i) +
      (∑ i : Fin d with J - 1 ≤ i.1 ∧ i.1 ≤ J, x i) =
      TauCeti.prefixSum K x + TauCeti.prefixSum (J - 1) x + TauCeti.prefixSum (J + 1) x := by
  have split_prefix : ∀ a b : ℕ, a ≤ b →
      TauCeti.prefixSum b x = TauCeti.prefixSum a x + ∑ i : Fin d with a ≤ i.1 ∧ i.1 < b, x i :=
    fun a b hab ↦ by
      simp only [TauCeti.prefixSum_def]
      rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega)]
      refine Finset.sum_congr (by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega)
        fun _ _ ↦ rfl
  have h1 := split_prefix K (J - 1) (by omega)
  have h2 := split_prefix (J - 1) (J + 1) (by omega)
  have htail : (∑ i : Fin d with J - 1 ≤ i.1 ∧ i.1 < J + 1, x i) =
      ∑ i : Fin d with J - 1 ≤ i.1 ∧ i.1 ≤ J, x i :=
    Finset.sum_congr (by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega) fun _ _ ↦ rfl
  rw [h2, h1, htail, ← TauCeti.prefixSum_def]
  ring

private lemma lineupVertex_three_hwExc {N twoS d : ℕ} (hle : twoS ≤ N) (heven : Even (N - twoS))
    (hd : (N + twoS) / 2 ≤ d)
    (a₁ b₁ a₂ b₂ : ℕ) (hb₁ : b₁ < d) (hb₂ : b₂ < d) (hab₁ : a₁ < b₁) (hab₂ : a₂ < b₂)
    (hpos₁ : ((N - twoS) / 2 ≤ a₁ ∧ a₁ < (N + twoS) / 2 ∧ (N + twoS) / 2 ≤ b₁) ∨
      (a₁ < (N - twoS) / 2 ∧ (N - twoS) / 2 ≤ b₁ ∧ b₁ < (N + twoS) / 2))
    (hpos₂ : ((N - twoS) / 2 ≤ a₂ ∧ a₂ < (N + twoS) / 2 ∧ (N + twoS) / 2 ≤ b₂) ∨
      (a₂ < (N - twoS) / 2 ∧ (N - twoS) / 2 ≤ b₂ ∧ b₂ < (N + twoS) / 2))
    {w : Fin 3 → ℝ} (hwsum : w 0 + w 1 + w 2 = 1) (i : Fin d) :
    lineupVertex w
      ![mkSpinState (highestWeightConfig N twoS d hle heven hd)
          (highestWeightConfig_unpairedCount N twoS d hle heven hd),
        mkSpinState (hwExc hle heven hd a₁ b₁ hb₁ hab₁ hpos₁) (hwExc_unpaired ..),
        mkSpinState (hwExc hle heven hd a₂ b₂ hb₂ hab₂ hpos₂) (hwExc_unpaired ..)] i =
      spinPauliVertex N twoS d i - w 1 * (if i.1 = a₁ then 1 else 0) +
        w 1 * (if i.1 = b₁ then 1 else 0) -
        (1 - w 0 - w 1) * (if i.1 = a₂ then 1 else 0) +
        (1 - w 0 - w 1) * (if i.1 = b₂ then 1 else 0) := by
  let s₀ := mkSpinState (highestWeightConfig N twoS d hle heven hd)
    (highestWeightConfig_unpairedCount N twoS d hle heven hd)
  let s₁ := mkSpinState (hwExc hle heven hd a₁ b₁ hb₁ hab₁ hpos₁) (hwExc_unpaired ..)
  let s₂ := mkSpinState (hwExc hle heven hd a₂ b₂ hb₂ hab₂ hpos₂) (hwExc_unpaired ..)
  have h0 : ![s₀, s₁, s₂] 0 = s₀ := rfl
  have h1 : ![s₀, s₁, s₂] 1 = s₁ := rfl
  have h2 : ![s₀, s₁, s₂] 2 = s₂ := rfl
  change lineupVertex w ![s₀, s₁, s₂] i = _
  rw [lineupVertex_apply, Fin.sum_univ_three, h0, h1, h2]
  dsimp only [s₀, s₁, s₂]
  rw [mkSpinState_cfg, mkSpinState_cfg, mkSpinState_cfg, highestWeightConfig_occVec_eq,
    hwExc_occVec, hwExc_occVec]
  have hw2 : w 2 = 1 - w 0 - w 1 := by linarith
  rw [hw2]
  ring

private lemma prefixSum_lineupVertex_three_hwExc {N twoS d : ℕ} (hle : twoS ≤ N)
    (heven : Even (N - twoS)) (hd : (N + twoS) / 2 ≤ d)
    (a₁ b₁ a₂ b₂ : ℕ) (hb₁ : b₁ < d) (hb₂ : b₂ < d) (hab₁ : a₁ < b₁) (hab₂ : a₂ < b₂)
    (hpos₁ : ((N - twoS) / 2 ≤ a₁ ∧ a₁ < (N + twoS) / 2 ∧ (N + twoS) / 2 ≤ b₁) ∨
      (a₁ < (N - twoS) / 2 ∧ (N - twoS) / 2 ≤ b₁ ∧ b₁ < (N + twoS) / 2))
    (hpos₂ : ((N - twoS) / 2 ≤ a₂ ∧ a₂ < (N + twoS) / 2 ∧ (N + twoS) / 2 ≤ b₂) ∨
      (a₂ < (N - twoS) / 2 ∧ (N - twoS) / 2 ≤ b₂ ∧ b₂ < (N + twoS) / 2))
    {w : Fin 3 → ℝ} (hwsum : w 0 + w 1 + w 2 = 1) (m : ℕ) :
    TauCeti.prefixSum m (lineupVertex w
      ![mkSpinState (highestWeightConfig N twoS d hle heven hd)
          (highestWeightConfig_unpairedCount N twoS d hle heven hd),
        mkSpinState (hwExc hle heven hd a₁ b₁ hb₁ hab₁ hpos₁) (hwExc_unpaired ..),
        mkSpinState (hwExc hle heven hd a₂ b₂ hb₂ hab₂ hpos₂) (hwExc_unpaired ..)]) =
      ((min m ((N - twoS) / 2) + min m ((N + twoS) / 2) : ℕ) : ℝ) -
        w 1 * (if a₁ < m ∧ m ≤ b₁ then 1 else 0) -
        (1 - w 0 - w 1) * (if a₂ < m ∧ m ≤ b₂ then 1 else 0) := by
  let s₀ := mkSpinState (highestWeightConfig N twoS d hle heven hd)
    (highestWeightConfig_unpairedCount N twoS d hle heven hd)
  let s₁ := mkSpinState (hwExc hle heven hd a₁ b₁ hb₁ hab₁ hpos₁) (hwExc_unpaired ..)
  let s₂ := mkSpinState (hwExc hle heven hd a₂ b₂ hb₂ hab₂ hpos₂) (hwExc_unpaired ..)
  have h0 : ![s₀, s₁, s₂] 0 = s₀ := rfl
  have h1 : ![s₀, s₁, s₂] 1 = s₁ := rfl
  have h2 : ![s₀, s₁, s₂] 2 = s₂ := rfl
  change TauCeti.prefixSum m (lineupVertex w ![s₀, s₁, s₂]) = _
  rw [prefixSum_lineupVertex, Fin.sum_univ_three, h0, h1, h2]
  dsimp only [s₀, s₁, s₂]
  rw [mkSpinState_cfg, mkSpinState_cfg, mkSpinState_cfg, highestWeightConfig_occVec_eq,
    hwExc_prefixSum_occVec, hwExc_prefixSum_occVec, prefixSum_spinPauliVertex hle hd m]
  have hw2 : w 2 = 1 - w 0 - w 1 := by linarith
  rw [hw2]
  ring

private lemma genericV3_eq_lineupVertex_of {N twoS d : ℕ} (hle : twoS ≤ N)
    (heven : Even (N - twoS)) (hd : (N + twoS) / 2 ≤ d)
    (a₁ b₁ a₂ b₂ : ℕ) (hb₁ : b₁ < d) (hb₂ : b₂ < d) (hab₁ : a₁ < b₁) (hab₂ : a₂ < b₂)
    (hpos₁ : ((N - twoS) / 2 ≤ a₁ ∧ a₁ < (N + twoS) / 2 ∧ (N + twoS) / 2 ≤ b₁) ∨
      (a₁ < (N - twoS) / 2 ∧ (N - twoS) / 2 ≤ b₁ ∧ b₁ < (N + twoS) / 2))
    (hpos₂ : ((N - twoS) / 2 ≤ a₂ ∧ a₂ < (N + twoS) / 2 ∧ (N + twoS) / 2 ≤ b₂) ∨
      (a₂ < (N - twoS) / 2 ∧ (N - twoS) / 2 ≤ b₂ ∧ b₂ < (N + twoS) / 2))
    {w : Fin 3 → ℝ} (hwsum : w 0 + w 1 + w 2 = 1) (f : Fin d → ℝ)
    (hf : ∀ (k : ℕ), (N - twoS) / 2 = k → (N + twoS) / 2 = k + twoS → ∀ i : Fin d,
      f i = (if i.1 < k then 2 else if i.1 < k + twoS then 1 else 0) -
        w 1 * (if i.1 = a₁ then 1 else 0) + w 1 * (if i.1 = b₁ then 1 else 0) -
        (1 - w 0 - w 1) * (if i.1 = a₂ then 1 else 0) +
        (1 - w 0 - w 1) * (if i.1 = b₂ then 1 else 0)) :
    f = lineupVertex w
      ![mkSpinState (highestWeightConfig N twoS d hle heven hd)
          (highestWeightConfig_unpairedCount N twoS d hle heven hd),
        mkSpinState (hwExc hle heven hd a₁ b₁ hb₁ hab₁ hpos₁) (hwExc_unpaired ..),
        mkSpinState (hwExc hle heven hd a₂ b₂ hb₂ hab₂ hpos₂) (hwExc_unpaired ..)] := by
  obtain ⟨k, hk⟩ := id heven
  have hK_eq : (N - twoS) / 2 = k := by omega
  have hJ_eq : (N + twoS) / 2 = k + twoS := by omega
  ext i
  rw [lineupVertex_three_hwExc hle heven hd a₁ b₁ a₂ b₂ hb₁ hb₂ hab₁ hab₂ hpos₁ hpos₂ hwsum i,
    spinPauliVertex_apply, hK_eq, hJ_eq]
  exact hf k hK_eq hJ_eq i

/-- Vertex `genericV3_1` expressed as `lineupVertex w ![c₀, eB, eA]`. -/
theorem genericV3_1_eq_lineupVertex {N twoS d : ℕ} (hle : twoS ≤ N) (heven : Even (N - twoS))
    (hd : (N + twoS) / 2 + 2 ≤ d) (hK : 2 ≤ (N - twoS) / 2) (htwoS : 2 ≤ twoS)
    {w : Fin 3 → ℝ} (hwsum : w 0 + w 1 + w 2 = 1) :
    genericV3_1 N twoS d w = lineupVertex w
      ![mkSpinState (highestWeightConfig N twoS d hle heven (by omega))
          (highestWeightConfig_unpairedCount N twoS d hle heven (by omega)),
        mkSpinState (excB hle heven (by omega) (by omega) (by omega))
          (by rw [excB_def]; exact hwExc_unpaired ..),
        mkSpinState (excA hle heven (by omega) (by omega))
          (by rw [excA_def]; exact hwExc_unpaired ..)] := by
  simp only [excB_def, excA_def]
  refine genericV3_eq_lineupVertex_of hle heven (by omega) _ _ _ _ (by omega) (by omega)
    (by omega) (by omega) _ _ hwsum _ fun k hK_eq hJ_eq i ↦ ?_
  rw [genericV3_1_apply, hK_eq, hJ_eq]
  rcases lt_or_ge i.1 (k - 1) with h1 | h1
  · simp only [h1, show i.1 < k from by omega, show i.1 ≠ k - 1 from by omega,
      show i.1 ≠ k from by omega, show i.1 ≠ k + twoS - 1 from by omega,
      show i.1 ≠ k + twoS from by omega, ↓reduceIte]; ring
  · rcases eq_or_ne i.1 (k - 1) with h2 | h2
    · rw [h2]; simp only [show ¬(k - 1 < k - 1) from by omega, show k - 1 < k from by omega,
        show k - 1 ≠ k from by omega, show k - 1 ≠ k + twoS - 1 from by omega,
        show k - 1 ≠ k + twoS from by omega, ↓reduceIte]; ring
    · rcases eq_or_ne i.1 k with h3 | h3
      · rw [h3]; simp only [show ¬(k < k - 1) from by omega, show ¬(k < k) from by omega,
          show k ≠ k - 1 from by omega, show k ≠ k + twoS - 1 from by omega,
          show k ≠ k + twoS from by omega, show k < k + twoS from by omega, ↓reduceIte]; ring
      · rcases eq_or_ne i.1 (k + twoS - 1) with h4 | h4
        · rw [h4]; simp only [show ¬(k + twoS - 1 < k - 1) from by omega,
            show ¬(k + twoS - 1 < k) from by omega, show k + twoS - 1 ≠ k - 1 from by omega,
            show k + twoS - 1 ≠ k from by omega, show k + twoS - 1 ≠ k + twoS from by omega,
            show k + twoS - 1 < k + twoS from by omega, ↓reduceIte]; ring
        · rcases eq_or_ne i.1 (k + twoS) with h5 | h5
          · rw [h5]; simp only [show ¬(k + twoS < k - 1) from by omega,
              show ¬(k + twoS < k) from by omega, show k + twoS ≠ k - 1 from by omega,
              show k + twoS ≠ k from by omega, show k + twoS ≠ k + twoS - 1 from by omega,
              show ¬(k + twoS < k + twoS) from by omega, ↓reduceIte]; ring
          · rcases lt_or_ge i.1 (k + twoS) with h6 | h6
            · simp only [not_lt.mpr h1, show ¬(i.1 < k) from by omega, h2, h3, h4, h5, h6,
                ↓reduceIte]; ring
            · simp only [not_lt.mpr h1, show ¬(i.1 < k) from by omega, h2, h3, h4, h5,
                not_lt.mpr h6, ↓reduceIte]; ring

/-- Vertex `genericV3_2` expressed as `lineupVertex w ![c₀, eA, eB]`. -/
theorem genericV3_2_eq_lineupVertex {N twoS d : ℕ} (hle : twoS ≤ N) (heven : Even (N - twoS))
    (hd : (N + twoS) / 2 + 2 ≤ d) (hK : 2 ≤ (N - twoS) / 2) (htwoS : 2 ≤ twoS)
    {w : Fin 3 → ℝ} (hwsum : w 0 + w 1 + w 2 = 1) :
    genericV3_2 N twoS d w = lineupVertex w
      ![mkSpinState (highestWeightConfig N twoS d hle heven (by omega))
          (highestWeightConfig_unpairedCount N twoS d hle heven (by omega)),
        mkSpinState (excA hle heven (by omega) (by omega))
          (by rw [excA_def]; exact hwExc_unpaired ..),
        mkSpinState (excB hle heven (by omega) (by omega) (by omega))
          (by rw [excB_def]; exact hwExc_unpaired ..)] := by
  simp only [excB_def, excA_def]
  refine genericV3_eq_lineupVertex_of hle heven (by omega) _ _ _ _ (by omega) (by omega)
    (by omega) (by omega) _ _ hwsum _ fun k hK_eq hJ_eq i ↦ ?_
  rw [genericV3_2_apply, hK_eq, hJ_eq]
  rcases lt_or_ge i.1 (k - 1) with h1 | h1
  · simp only [h1, show i.1 < k from by omega, show i.1 ≠ k - 1 from by omega,
      show i.1 ≠ k from by omega, show i.1 ≠ k + twoS - 1 from by omega,
      show i.1 ≠ k + twoS from by omega, ↓reduceIte]; ring
  · rcases eq_or_ne i.1 (k - 1) with h2 | h2
    · rw [h2]; simp only [show ¬(k - 1 < k - 1) from by omega, show k - 1 < k from by omega,
        show k - 1 ≠ k from by omega, show k - 1 ≠ k + twoS - 1 from by omega,
        show k - 1 ≠ k + twoS from by omega, ↓reduceIte]; ring
    · rcases eq_or_ne i.1 k with h3 | h3
      · rw [h3]; simp only [show ¬(k < k - 1) from by omega, show ¬(k < k) from by omega,
          show k ≠ k - 1 from by omega, show k ≠ k + twoS - 1 from by omega,
          show k ≠ k + twoS from by omega, show k < k + twoS from by omega, ↓reduceIte]; ring
      · rcases eq_or_ne i.1 (k + twoS - 1) with h4 | h4
        · rw [h4]; simp only [show ¬(k + twoS - 1 < k - 1) from by omega,
            show ¬(k + twoS - 1 < k) from by omega, show k + twoS - 1 ≠ k - 1 from by omega,
            show k + twoS - 1 ≠ k from by omega, show k + twoS - 1 ≠ k + twoS from by omega,
            show k + twoS - 1 < k + twoS from by omega, ↓reduceIte]; ring
        · rcases eq_or_ne i.1 (k + twoS) with h5 | h5
          · rw [h5]; simp only [show ¬(k + twoS < k - 1) from by omega,
              show ¬(k + twoS < k) from by omega, show k + twoS ≠ k - 1 from by omega,
              show k + twoS ≠ k from by omega, show k + twoS ≠ k + twoS - 1 from by omega,
              show ¬(k + twoS < k + twoS) from by omega, ↓reduceIte]; ring
          · rcases lt_or_ge i.1 (k + twoS) with h6 | h6
            · simp only [not_lt.mpr h1, show ¬(i.1 < k) from by omega, h2, h3, h4, h5, h6,
                ↓reduceIte]; ring
            · simp only [not_lt.mpr h1, show ¬(i.1 < k) from by omega, h2, h3, h4, h5,
                not_lt.mpr h6, ↓reduceIte]; ring

/-- Vertex `genericV3_3` expressed as `lineupVertex w ![c₀, eB, excB3]`. -/
theorem genericV3_3_eq_lineupVertex {N twoS d : ℕ} (hle : twoS ≤ N) (heven : Even (N - twoS))
    (hd : (N + twoS) / 2 + 2 ≤ d) (hK : 2 ≤ (N - twoS) / 2) (htwoS : 2 ≤ twoS)
    {w : Fin 3 → ℝ} (hwsum : w 0 + w 1 + w 2 = 1) :
    genericV3_3 N twoS d w = lineupVertex w
      ![mkSpinState (highestWeightConfig N twoS d hle heven (by omega))
          (highestWeightConfig_unpairedCount N twoS d hle heven (by omega)),
        mkSpinState (excB hle heven (by omega) (by omega) (by omega))
          (by rw [excB_def]; exact hwExc_unpaired ..),
        mkSpinState (excB3 hle heven hd hK htwoS)
          (by rw [excB3_def]; exact hwExc_unpaired ..)] := by
  simp only [excB_def, excB3_def]
  refine genericV3_eq_lineupVertex_of hle heven (by omega) _ _ _ _ (by omega) (by omega)
    (by omega) (by omega) _ _ hwsum _ fun k hK_eq hJ_eq i ↦ ?_
  rw [genericV3_3_apply, hK_eq, hJ_eq]
  rcases lt_or_ge i.1 (k - 1) with h1 | h1
  · simp only [h1, show i.1 < k from by omega, show i.1 ≠ k - 1 from by omega,
      show i.1 ≠ k from by omega, show i.1 ≠ k + 1 from by omega, ↓reduceIte]; ring
  · rcases eq_or_ne i.1 (k - 1) with h2 | h2
    · rw [h2]; simp only [show ¬(k - 1 < k - 1) from by omega, show k - 1 < k from by omega,
        show k - 1 ≠ k from by omega, show k - 1 ≠ k + 1 from by omega, ↓reduceIte]; ring
    · rcases eq_or_ne i.1 k with h3 | h3
      · rw [h3]; simp only [show ¬(k < k - 1) from by omega, show ¬(k < k) from by omega,
          show k ≠ k - 1 from by omega, show k ≠ k + 1 from by omega,
          show k < k + twoS from by omega, ↓reduceIte]; ring
      · rcases eq_or_ne i.1 (k + 1) with h4 | h4
        · rw [h4]; simp only [show ¬(k + 1 < k - 1) from by omega, show ¬(k + 1 < k) from by omega,
            show k + 1 ≠ k - 1 from by omega, show k + 1 ≠ k from by omega,
            show k + 1 < k + twoS from by omega, ↓reduceIte]; ring
        · rcases lt_or_ge i.1 (k + twoS) with h5 | h5
          · simp only [not_lt.mpr h1, show ¬(i.1 < k) from by omega, h2, h3, h4, h5, ↓reduceIte]
            ring
          · simp only [not_lt.mpr h1, show ¬(i.1 < k) from by omega, h2, h3, h4,
              not_lt.mpr h5, ↓reduceIte]; ring

/-- Vertex `genericV3_4` expressed as `lineupVertex w ![c₀, eB, excB4]`. -/
theorem genericV3_4_eq_lineupVertex {N twoS d : ℕ} (hle : twoS ≤ N) (heven : Even (N - twoS))
    (hd : (N + twoS) / 2 + 2 ≤ d) (hK : 2 ≤ (N - twoS) / 2) (htwoS : 2 ≤ twoS)
    {w : Fin 3 → ℝ} (hwsum : w 0 + w 1 + w 2 = 1) :
    genericV3_4 N twoS d w = lineupVertex w
      ![mkSpinState (highestWeightConfig N twoS d hle heven (by omega))
          (highestWeightConfig_unpairedCount N twoS d hle heven (by omega)),
        mkSpinState (excB hle heven (by omega) (by omega) (by omega))
          (by rw [excB_def]; exact hwExc_unpaired ..),
        mkSpinState (excB4 hle heven hd hK htwoS)
          (by rw [excB4_def]; exact hwExc_unpaired ..)] := by
  simp only [excB_def, excB4_def]
  refine genericV3_eq_lineupVertex_of hle heven (by omega) _ _ _ _ (by omega) (by omega)
    (by omega) (by omega) _ _ hwsum _ fun k hK_eq hJ_eq i ↦ ?_
  rw [genericV3_4_apply, hK_eq, hJ_eq]
  rcases lt_or_ge i.1 (k - 2) with h1 | h1
  · simp only [h1, show i.1 < k from by omega, show i.1 ≠ k - 2 from by omega,
      show i.1 ≠ k - 1 from by omega, show i.1 ≠ k from by omega, ↓reduceIte]; ring
  · rcases eq_or_ne i.1 (k - 2) with h2 | h2
    · rw [h2]; simp only [show ¬(k - 2 < k - 2) from by omega, show k - 2 < k from by omega,
        show k - 2 ≠ k - 1 from by omega, show k - 2 ≠ k from by omega, ↓reduceIte]; ring
    · rcases eq_or_ne i.1 (k - 1) with h3 | h3
      · rw [h3]; simp only [show ¬(k - 1 < k - 2) from by omega, show k - 1 < k from by omega,
          show k - 1 ≠ k - 2 from by omega, show k - 1 ≠ k from by omega, ↓reduceIte]; ring
      · rcases eq_or_ne i.1 k with h4 | h4
        · rw [h4]; simp only [show ¬(k < k - 2) from by omega, show ¬(k < k) from by omega,
            show k ≠ k - 2 from by omega, show k ≠ k - 1 from by omega,
            show k < k + twoS from by omega, ↓reduceIte]; ring
        · rcases lt_or_ge i.1 (k + twoS) with h5 | h5
          · simp only [not_lt.mpr h1, show ¬(i.1 < k) from by omega, h2, h3, h4, h5, ↓reduceIte]
            ring
          · simp only [not_lt.mpr h1, show ¬(i.1 < k) from by omega, h2, h3, h4,
              not_lt.mpr h5, ↓reduceIte]; ring

/-- Vertex `genericV3_5` expressed as `lineupVertex w ![c₀, eA, excA2]`. -/
theorem genericV3_5_eq_lineupVertex {N twoS d : ℕ} (hle : twoS ≤ N) (heven : Even (N - twoS))
    (hd : (N + twoS) / 2 + 2 ≤ d) (htwoS : 2 ≤ twoS)
    {w : Fin 3 → ℝ} (hwsum : w 0 + w 1 + w 2 = 1) :
    genericV3_5 N twoS d w = lineupVertex w
      ![mkSpinState (highestWeightConfig N twoS d hle heven (by omega))
          (highestWeightConfig_unpairedCount N twoS d hle heven (by omega)),
        mkSpinState (excA hle heven (by omega) (by omega))
          (by rw [excA_def]; exact hwExc_unpaired ..),
        mkSpinState (excA2 hle heven hd (by omega))
          (by rw [excA2_def]; exact hwExc_unpaired ..)] := by
  simp only [excA_def, excA2_def]
  refine genericV3_eq_lineupVertex_of hle heven (by omega) _ _ _ _ (by omega) (by omega)
    (by omega) (by omega) _ _ hwsum _ fun k hK_eq hJ_eq i ↦ ?_
  rw [genericV3_5_apply, hK_eq, hJ_eq]
  rcases lt_or_ge i.1 k with h1 | h1
  · simp only [h1, show i.1 ≠ k + twoS - 1 from by omega, show i.1 ≠ k + twoS from by omega,
      show i.1 ≠ k + twoS + 1 from by omega, ↓reduceIte]; ring
  · rcases eq_or_ne i.1 (k + twoS - 1) with h2 | h2
    · rw [h2]; simp only [show ¬(k + twoS - 1 < k) from by omega,
        show k + twoS - 1 < k + twoS from by omega, show k + twoS - 1 ≠ k + twoS from by omega,
        show k + twoS - 1 ≠ k + twoS + 1 from by omega, ↓reduceIte]; ring
    · rcases eq_or_ne i.1 (k + twoS) with h3 | h3
      · rw [h3]; simp only [show ¬(k + twoS < k) from by omega,
          show ¬(k + twoS < k + twoS) from by omega, show k + twoS ≠ k + twoS - 1 from by omega,
          show k + twoS ≠ k + twoS + 1 from by omega, ↓reduceIte]; ring
      · rcases eq_or_ne i.1 (k + twoS + 1) with h4 | h4
        · rw [h4]; simp only [show ¬(k + twoS + 1 < k) from by omega,
            show ¬(k + twoS + 1 < k + twoS) from by omega, show k + twoS + 1 ≠ k + twoS - 1
              from by omega, show k + twoS + 1 ≠ k + twoS from by omega, ↓reduceIte]; ring
        · rcases lt_or_ge i.1 (k + twoS - 1) with h5 | h5
          · simp only [not_lt.mpr h1, h2, h3, h4, h5, show i.1 < k + twoS from by omega, ↓reduceIte]
            ring
          · simp only [not_lt.mpr h1, h2, h3, h4, not_lt.mpr h5,
              show ¬(i.1 < k + twoS) from by omega, ↓reduceIte]; ring

/-- Vertex `genericV3_6` expressed as `lineupVertex w ![c₀, eA, excA3]`. -/
theorem genericV3_6_eq_lineupVertex {N twoS d : ℕ} (hle : twoS ≤ N) (heven : Even (N - twoS))
    (hd : (N + twoS) / 2 + 2 ≤ d) (htwoS : 2 ≤ twoS)
    {w : Fin 3 → ℝ} (hwsum : w 0 + w 1 + w 2 = 1) :
    genericV3_6 N twoS d w = lineupVertex w
      ![mkSpinState (highestWeightConfig N twoS d hle heven (by omega))
          (highestWeightConfig_unpairedCount N twoS d hle heven (by omega)),
        mkSpinState (excA hle heven (by omega) (by omega))
          (by rw [excA_def]; exact hwExc_unpaired ..),
        mkSpinState (excA3 hle heven hd htwoS)
          (by rw [excA3_def]; exact hwExc_unpaired ..)] := by
  simp only [excA_def, excA3_def]
  refine genericV3_eq_lineupVertex_of hle heven (by omega) _ _ _ _ (by omega) (by omega)
    (by omega) (by omega) _ _ hwsum _ fun k hK_eq hJ_eq i ↦ ?_
  rw [genericV3_6_apply, hK_eq, hJ_eq]
  rcases lt_or_ge i.1 k with h1 | h1
  · simp only [h1, show i.1 ≠ k + twoS - 2 from by omega, show i.1 ≠ k + twoS - 1 from by omega,
      show i.1 ≠ k + twoS from by omega, ↓reduceIte]; ring
  · rcases eq_or_ne i.1 (k + twoS - 2) with h2 | h2
    · rw [h2]; simp only [show ¬(k + twoS - 2 < k) from by omega,
        show k + twoS - 2 < k + twoS from by omega, show k + twoS - 2 ≠ k + twoS - 1 from by omega,
        show k + twoS - 2 ≠ k + twoS from by omega, ↓reduceIte]; ring
    · rcases eq_or_ne i.1 (k + twoS - 1) with h3 | h3
      · rw [h3]; simp only [show ¬(k + twoS - 1 < k) from by omega,
          show k + twoS - 1 < k + twoS from by omega,
          show k + twoS - 1 ≠ k + twoS - 2 from by omega,
          show k + twoS - 1 ≠ k + twoS from by omega, ↓reduceIte]; ring
      · rcases eq_or_ne i.1 (k + twoS) with h4 | h4
        · rw [h4]; simp only [show ¬(k + twoS < k) from by omega,
            show ¬(k + twoS < k + twoS) from by omega,
            show k + twoS ≠ k + twoS - 2 from by omega,
            show k + twoS ≠ k + twoS - 1 from by omega, ↓reduceIte]; ring
        · rcases lt_or_ge i.1 (k + twoS - 2) with h5 | h5
          · simp only [not_lt.mpr h1, h2, h3, h4, h5, show i.1 < k + twoS from by omega, ↓reduceIte]
            ring
          · simp only [not_lt.mpr h1, h2, h3, h4, not_lt.mpr h5,
              show ¬(i.1 < k + twoS) from by omega, ↓reduceIte]; ring

/-- Exact prefix-sum formula for `genericV3_1 N twoS d w`. -/
theorem prefixSum_genericV3_1 {N twoS d : ℕ} (hle : twoS ≤ N) (heven : Even (N - twoS))
    (hd : (N + twoS) / 2 + 2 ≤ d) (hK : 2 ≤ (N - twoS) / 2) (htwoS : 2 ≤ twoS)
    {w : Fin 3 → ℝ} (hwsum : w 0 + w 1 + w 2 = 1) (m : ℕ) :
    TauCeti.prefixSum m (genericV3_1 N twoS d w) =
      ((min m ((N - twoS) / 2) + min m ((N + twoS) / 2) : ℕ) : ℝ) -
        w 1 * (if m = (N - twoS) / 2 then 1 else 0) -
        (1 - w 0 - w 1) * (if m = (N + twoS) / 2 then 1 else 0) := by
  rw [genericV3_1_eq_lineupVertex hle heven hd hK htwoS hwsum]
  simp only [excB_def, excA_def]
  rw [prefixSum_lineupVertex_three_hwExc hle heven (by omega) _ _ _ _ (by omega) (by omega)
    (by omega) (by omega) _ _ hwsum m]
  simp only [show ((N - twoS) / 2 - 1 < m ∧ m ≤ (N - twoS) / 2) ↔ m = (N - twoS) / 2 from
    by omega, show ((N + twoS) / 2 - 1 < m ∧ m ≤ (N + twoS) / 2) ↔ m = (N + twoS) / 2 from
    by omega]

/-- Exact prefix-sum formula for `genericV3_2 N twoS d w`. -/
theorem prefixSum_genericV3_2 {N twoS d : ℕ} (hle : twoS ≤ N) (heven : Even (N - twoS))
    (hd : (N + twoS) / 2 + 2 ≤ d) (hK : 2 ≤ (N - twoS) / 2) (htwoS : 2 ≤ twoS)
    {w : Fin 3 → ℝ} (hwsum : w 0 + w 1 + w 2 = 1) (m : ℕ) :
    TauCeti.prefixSum m (genericV3_2 N twoS d w) =
      ((min m ((N - twoS) / 2) + min m ((N + twoS) / 2) : ℕ) : ℝ) -
        w 1 * (if m = (N + twoS) / 2 then 1 else 0) -
        (1 - w 0 - w 1) * (if m = (N - twoS) / 2 then 1 else 0) := by
  rw [genericV3_2_eq_lineupVertex hle heven hd hK htwoS hwsum]
  simp only [excA_def, excB_def]
  rw [prefixSum_lineupVertex_three_hwExc hle heven (by omega) _ _ _ _ (by omega) (by omega)
    (by omega) (by omega) _ _ hwsum m]
  simp only [show ((N + twoS) / 2 - 1 < m ∧ m ≤ (N + twoS) / 2) ↔ m = (N + twoS) / 2 from
    by omega, show ((N - twoS) / 2 - 1 < m ∧ m ≤ (N - twoS) / 2) ↔ m = (N - twoS) / 2 from
    by omega]

/-- Exact prefix-sum formula for `genericV3_3 N twoS d w`. -/
theorem prefixSum_genericV3_3 {N twoS d : ℕ} (hle : twoS ≤ N) (heven : Even (N - twoS))
    (hd : (N + twoS) / 2 + 2 ≤ d) (hK : 2 ≤ (N - twoS) / 2) (htwoS : 2 ≤ twoS)
    {w : Fin 3 → ℝ} (hwsum : w 0 + w 1 + w 2 = 1) (m : ℕ) :
    TauCeti.prefixSum m (genericV3_3 N twoS d w) =
      ((min m ((N - twoS) / 2) + min m ((N + twoS) / 2) : ℕ) : ℝ) -
        w 1 * (if m = (N - twoS) / 2 then 1 else 0) -
        (1 - w 0 - w 1) * (if m = (N - twoS) / 2 ∨ m = (N - twoS) / 2 + 1 then 1 else 0) := by
  rw [genericV3_3_eq_lineupVertex hle heven hd hK htwoS hwsum]
  simp only [excB_def, excB3_def]
  rw [prefixSum_lineupVertex_three_hwExc hle heven (by omega) _ _ _ _ (by omega) (by omega)
    (by omega) (by omega) _ _ hwsum m]
  simp only [show ((N - twoS) / 2 - 1 < m ∧ m ≤ (N - twoS) / 2) ↔ m = (N - twoS) / 2 from
    by omega, show ((N - twoS) / 2 - 1 < m ∧ m ≤ (N - twoS) / 2 + 1) ↔
      m = (N - twoS) / 2 ∨ m = (N - twoS) / 2 + 1 from by omega]

/-- Exact prefix-sum formula for `genericV3_4 N twoS d w`. -/
theorem prefixSum_genericV3_4 {N twoS d : ℕ} (hle : twoS ≤ N) (heven : Even (N - twoS))
    (hd : (N + twoS) / 2 + 2 ≤ d) (hK : 2 ≤ (N - twoS) / 2) (htwoS : 2 ≤ twoS)
    {w : Fin 3 → ℝ} (hwsum : w 0 + w 1 + w 2 = 1) (m : ℕ) :
    TauCeti.prefixSum m (genericV3_4 N twoS d w) =
      ((min m ((N - twoS) / 2) + min m ((N + twoS) / 2) : ℕ) : ℝ) -
        w 1 * (if m = (N - twoS) / 2 then 1 else 0) -
        (1 - w 0 - w 1) *
          (if m = (N - twoS) / 2 - 1 ∨ m = (N - twoS) / 2 then 1 else 0) := by
  rw [genericV3_4_eq_lineupVertex hle heven hd hK htwoS hwsum]
  simp only [excB_def, excB4_def]
  rw [prefixSum_lineupVertex_three_hwExc hle heven (by omega) _ _ _ _ (by omega) (by omega)
    (by omega) (by omega) _ _ hwsum m]
  simp only [show ((N - twoS) / 2 - 1 < m ∧ m ≤ (N - twoS) / 2) ↔ m = (N - twoS) / 2 from
    by omega, show ((N - twoS) / 2 - 2 < m ∧ m ≤ (N - twoS) / 2) ↔
      m = (N - twoS) / 2 - 1 ∨ m = (N - twoS) / 2 from by omega]

/-- Exact prefix-sum formula for `genericV3_5 N twoS d w`. -/
theorem prefixSum_genericV3_5 {N twoS d : ℕ} (hle : twoS ≤ N) (heven : Even (N - twoS))
    (hd : (N + twoS) / 2 + 2 ≤ d) (htwoS : 2 ≤ twoS)
    {w : Fin 3 → ℝ} (hwsum : w 0 + w 1 + w 2 = 1) (m : ℕ) :
    TauCeti.prefixSum m (genericV3_5 N twoS d w) =
      ((min m ((N - twoS) / 2) + min m ((N + twoS) / 2) : ℕ) : ℝ) -
        w 1 * (if m = (N + twoS) / 2 then 1 else 0) -
        (1 - w 0 - w 1) * (if m = (N + twoS) / 2 ∨ m = (N + twoS) / 2 + 1 then 1 else 0) := by
  rw [genericV3_5_eq_lineupVertex hle heven hd htwoS hwsum]
  simp only [excA_def, excA2_def]
  rw [prefixSum_lineupVertex_three_hwExc hle heven (by omega) _ _ _ _ (by omega) (by omega)
    (by omega) (by omega) _ _ hwsum m]
  simp only [show ((N + twoS) / 2 - 1 < m ∧ m ≤ (N + twoS) / 2) ↔ m = (N + twoS) / 2 from
    by omega, show ((N + twoS) / 2 - 1 < m ∧ m ≤ (N + twoS) / 2 + 1) ↔
      m = (N + twoS) / 2 ∨ m = (N + twoS) / 2 + 1 from by omega]

/-- Exact prefix-sum formula for `genericV3_6 N twoS d w`. -/
theorem prefixSum_genericV3_6 {N twoS d : ℕ} (hle : twoS ≤ N) (heven : Even (N - twoS))
    (hd : (N + twoS) / 2 + 2 ≤ d) (htwoS : 2 ≤ twoS)
    {w : Fin 3 → ℝ} (hwsum : w 0 + w 1 + w 2 = 1) (m : ℕ) :
    TauCeti.prefixSum m (genericV3_6 N twoS d w) =
      ((min m ((N - twoS) / 2) + min m ((N + twoS) / 2) : ℕ) : ℝ) -
        w 1 * (if m = (N + twoS) / 2 then 1 else 0) -
        (1 - w 0 - w 1) *
          (if m = (N + twoS) / 2 - 1 ∨ m = (N + twoS) / 2 then 1 else 0) := by
  rw [genericV3_6_eq_lineupVertex hle heven hd htwoS hwsum]
  simp only [excA_def, excA3_def]
  rw [prefixSum_lineupVertex_three_hwExc hle heven (by omega) _ _ _ _ (by omega) (by omega)
    (by omega) (by omega) _ _ hwsum m]
  simp only [show ((N + twoS) / 2 - 1 < m ∧ m ≤ (N + twoS) / 2) ↔ m = (N + twoS) / 2 from
    by omega, show ((N + twoS) / 2 - 2 < m ∧ m ≤ (N + twoS) / 2) ↔
      m = (N + twoS) / 2 - 1 ∨ m = (N + twoS) / 2 from by omega]

private lemma filter_singleton_eq {d' : ℕ} (a : ℕ) (ha : a + 1 ≤ d') :
    (Finset.univ.filter fun j : Fin d' ↦ a ≤ j.1 ∧ j.1 < a + 1) = {⟨a, by omega⟩} := by
  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
  omega

private lemma filter_pair_eq {d' : ℕ} (a : ℕ) (ha : a + 2 ≤ d') :
    (Finset.univ.filter fun j : Fin d' ↦ a ≤ j.1 ∧ j.1 < a + 2) =
      {⟨a, by omega⟩, ⟨a + 1, by omega⟩} := by
  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, Fin.ext_iff]; omega

private lemma sum_filter_Ico_one {d' : ℕ} (f : Fin d' → ℝ) (a b : ℕ) (hb : b ≤ d')
    (hab : b = a + 1) :
    ∑ j : Fin d' with a ≤ j.1 ∧ j.1 < b, f j = f ⟨a, by omega⟩ := by
  subst hab
  rw [filter_singleton_eq a hb, Finset.sum_singleton]

private lemma sum_filter_Ico_two {d' : ℕ} (f : Fin d' → ℝ) (a₀ a₁ b : ℕ) (hb : b ≤ d')
    (ha : a₁ = a₀ + 1) (hb' : b = a₀ + 2) :
    ∑ j : Fin d' with a₀ ≤ j.1 ∧ j.1 < b, f j =
      f ⟨a₀, by omega⟩ + f ⟨a₁, by omega⟩ := by
  subst ha hb'
  rw [filter_pair_eq a₀ hb, Finset.sum_pair (by simp [Fin.ext_iff])]

private lemma mkSixCoeff_evals {d' K J : ℕ} (hK : 2 ≤ K) (hKJ : K + 2 ≤ J) (hJd : J + 1 ≤ d')
    (vKm2 vKm1 vK vJm1 vJ : ℝ) :
    let c := mkSixCoeff d' K J vKm2 vKm1 vK vJm1 vJ
    c ⟨K - 2, by omega⟩ = vKm2 ∧ c ⟨K - 1, by omega⟩ = vKm1 ∧ c ⟨K, by omega⟩ = vK ∧
      c ⟨J - 2, by omega⟩ = vK ∧ c ⟨J - 1, by omega⟩ = vJm1 ∧ c ⟨J, by omega⟩ = vJ := by
  intro c
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · dsimp only [c]; rw [mkSixCoeff_apply]; dsimp only
      split_ifs <;> first | rfl | omega

private lemma score_sub_six_mkSix {N twoS d' : ℕ} (hle : twoS ≤ N) (heven : Even (N - twoS))
    (hd : (N + twoS) / 2 + 2 ≤ d' + 1) (hK : 2 ≤ (N - twoS) / 2) (htwoS : 2 ≤ twoS)
    (vKm2 vKm1 vK vJm1 vJ : ℝ) :
    let K := (N - twoS) / 2
    let J := (N + twoS) / 2
    let η := dualFromDiff (mkSixCoeff d' K J vKm2 vKm1 vK vJm1 vJ)
    let hw := highestWeightConfig N twoS (d' + 1) hle heven (by omega)
    let score := fun x : OrbitalConfig N (d' + 1) ↦ ∑ i, η i * x.occVec i
    score hw - score (excA hle heven (by omega) (by omega)) = vJm1 ∧
      score hw - score (excB hle heven (by omega) (by omega) (by omega)) = vKm1 ∧
      score hw - score (excA2 hle heven hd (by omega)) = vJm1 + vJ ∧
      score hw - score (excA3 hle heven hd htwoS) = vK + vJm1 ∧
      score hw - score (excB3 hle heven hd hK htwoS) = vKm1 + vK ∧
      score hw - score (excB4 hle heven hd hK htwoS) = vKm2 + vKm1 := by
  intro K J η hw score
  obtain ⟨k, hk⟩ := id heven
  have hK_eq : K = k := by dsimp [K]; omega
  have hJ_eq : J = k + twoS := by dsimp [J]; omega
  obtain ⟨hKm2, hKm1, hKv, hJm2, hJm1, hJv⟩ :=
    mkSixCoeff_evals (by omega : 2 ≤ K) (by omega : K + 2 ≤ J) (by omega : J + 1 ≤ d')
      vKm2 vKm1 vK vJm1 vJ
  have hscore : ∀ a b hb hab hpos,
      score hw - score (hwExc hle heven (by omega) a b hb hab hpos) =
        ∑ j : Fin d' with a ≤ j.1 ∧ j.1 < b, mkSixCoeff d' K J vKm2 vKm1 vK vJm1 vJ j :=
    fun a b hb hab hpos ↦ score_sub_hwExc hle heven (by omega) _ a b hb hab hpos
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [excA_def, hscore, sum_filter_Ico_one _ _ _ (by omega) (by omega)]; exact hJm1
  · rw [excB_def, hscore, sum_filter_Ico_one _ _ _ (by omega) (by omega)]; exact hKm1
  · rw [excA2_def, hscore, sum_filter_Ico_two _ _ J _ (by omega) (by omega) (by omega)]
    exact congrArg₂ (· + ·) hJm1 hJv
  · rw [excA3_def, hscore, sum_filter_Ico_two _ _ (J - 1) _ (by omega) (by omega) (by omega)]
    exact congrArg₂ (· + ·) hJm2 hJm1
  · rw [excB3_def, hscore, sum_filter_Ico_two _ _ K _ (by omega) (by omega) (by omega)]
    exact congrArg₂ (· + ·) hKm1 hKv
  · rw [excB4_def, hscore, sum_filter_Ico_two _ _ (K - 1) _ (by omega) (by omega) (by omega)]
    exact congrArg₂ (· + ·) hKm2 hKm1

private lemma exc_band_lt_helpers {N twoS d : ℕ} (hle : twoS ≤ N) (heven : Even (N - twoS))
    (hd : (N + twoS) / 2 + 2 ≤ d) (hK : 2 ≤ (N - twoS) / 2) (htwoS : 2 ≤ twoS) :
    excA (d := d) hle heven (by omega) (by omega) ≠
        excB (d := d) hle heven (by omega) (by omega) (by omega) ∧
      excA (d := d) hle heven (by omega) (by omega) < excA2 hle heven hd (by omega) ∧
      excA (d := d) hle heven (by omega) (by omega) < excA3 hle heven hd htwoS ∧
      excB (d := d) hle heven (by omega) (by omega) (by omega) < excB3 hle heven hd hK htwoS ∧
      excB (d := d) hle heven (by omega) (by omega) (by omega) < excB4 hle heven hd hK htwoS ∧
      excB (d := d) hle heven (by omega) (by omega) (by omega) ≠ excA2 hle heven hd (by omega) ∧
      excB (d := d) hle heven (by omega) (by omega) (by omega) ≠ excA3 hle heven hd htwoS ∧
      excA (d := d) hle heven (by omega) (by omega) ≠ excB3 hle heven hd hK htwoS ∧
      excA (d := d) hle heven (by omega) (by omega) ≠ excB4 hle heven hd hK htwoS := by
  obtain ⟨k, hk⟩ := id heven
  have hK_eq : (N - twoS) / 2 = k := by omega
  have hJ_eq : (N + twoS) / 2 = k + twoS := by omega
  have hneqK : ∀ (x y : OrbitalConfig N d),
      TauCeti.prefixSum k x.occVec ≠ TauCeti.prefixSum k y.occVec → x ≠ y :=
    fun x y h hxy ↦ h (congrArg (fun c : OrbitalConfig N d ↦ TauCeti.prefixSum k c.occVec) hxy)
  have hneqJ : ∀ (x y : OrbitalConfig N d),
      TauCeti.prefixSum (k + twoS) x.occVec ≠ TauCeti.prefixSum (k + twoS) y.occVec → x ≠ y :=
    fun x y h hxy ↦ h (congrArg (fun c : OrbitalConfig N d ↦
      TauCeti.prefixSum (k + twoS) c.occVec) hxy)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (hneqK _ _ ?_).symm
    simp only [excA_def, excB_def, hwExc_prefixSum_occVec, hK_eq, hJ_eq]
    rw [ite_eq_left_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]; linarith
  · rw [excA_def, excA2_def]
    exact hwExc_lt_of_band hle heven (by omega) (by omega) (by omega) (by omega) (by omega)
      _ _ ⟨le_rfl, by omega⟩ (Or.inr (by omega))
  · rw [excA_def, excA3_def]
    exact hwExc_lt_of_band hle heven (by omega) (by omega) (by omega) (by omega) (by omega)
      _ _ ⟨by omega, le_rfl⟩ (Or.inl (by omega))
  · rw [excB_def, excB3_def]
    exact hwExc_lt_of_band hle heven (by omega) (by omega) (by omega) (by omega) (by omega)
      _ _ ⟨le_rfl, by omega⟩ (Or.inr (by omega))
  · rw [excB_def, excB4_def]
    exact hwExc_lt_of_band hle heven (by omega) (by omega) (by omega) (by omega) (by omega)
      _ _ ⟨by omega, le_rfl⟩ (Or.inl (by omega))
  · refine hneqK _ _ ?_
    simp only [excB_def, excA2_def, hwExc_prefixSum_occVec, hK_eq, hJ_eq]
    rw [ite_eq_left_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]; linarith
  · refine hneqK _ _ ?_
    simp only [excB_def, excA3_def, hwExc_prefixSum_occVec, hK_eq, hJ_eq]
    rw [ite_eq_left_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]; linarith
  · refine hneqJ _ _ ?_
    simp only [excA_def, excB3_def, hwExc_prefixSum_occVec, hK_eq, hJ_eq]
    rw [ite_eq_left_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]; linarith
  · refine hneqJ _ _ ?_
    simp only [excA_def, excB4_def, hwExc_prefixSum_occVec, hK_eq, hJ_eq]
    rw [ite_eq_left_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]; linarith

private lemma isValidLineup_r3_of_drop {N twoS d' : ℕ} (hle : twoS ≤ N) (heven : Even (N - twoS))
    (hd : (N + twoS) / 2 + 2 ≤ d' + 1) (hK : 2 ≤ (N - twoS) / 2) (htwoS : 2 ≤ twoS)
    (c : Fin d' → ℝ) (hc : ∀ j, 0 < c j)
    (s₁ s₂ : SpinConfigState N twoS (d' + 1))
    (hs₁ : s₁.1.1 = excA hle heven (by omega) (by omega) ∨
      s₁.1.1 = excB hle heven (by omega) (by omega) (by omega))
    (hs₂ : s₂.1.1 = excA hle heven (by omega) (by omega) ∨
      s₂.1.1 = excB hle heven (by omega) (by omega) (by omega) ∨
      s₂.1.1 = excA2 hle heven hd (by omega) ∨
      s₂.1.1 = excA3 hle heven hd htwoS ∨
      s₂.1.1 = excB3 hle heven hd hK htwoS ∨
      s₂.1.1 = excB4 hle heven hd hK htwoS)
    (hne12 : s₁.1.1 ≠ s₂.1.1)
    (hlt12 : ∑ i, dualFromDiff c i * s₂.1.1.occVec i < ∑ i, dualFromDiff c i * s₁.1.1.occVec i)
    (hdrop : ∀ x : OrbitalConfig N (d' + 1),
      (x = excA hle heven (by omega) (by omega) ∨
        x = excB hle heven (by omega) (by omega) (by omega) ∨
        x = excA2 hle heven hd (by omega) ∨
        x = excA3 hle heven hd htwoS ∨
        x = excB3 hle heven hd hK htwoS ∨
        x = excB4 hle heven hd hK htwoS) →
      x ≠ s₁.1.1 → x ≠ s₂.1.1 →
      ∑ i, dualFromDiff c i * x.occVec i < ∑ i, dualFromDiff c i * s₂.1.1.occVec i) :
    let hw := highestWeightConfig N twoS (d' + 1) hle heven (by omega)
    let s₀ := mkSpinState hw
      (highestWeightConfig_unpairedCount N twoS (d' + 1) hle heven (by omega))
    IsValidLineup ![s₀, s₁, s₂] := by
  intro hw s₀
  have hstrict := dualFromDiff_strictAnti hc
  have hs₀_cfg : s₀.1.1 = hw := mkSpinState_cfg _ _
  obtain ⟨hAneB, hA_A2, hA_A3, hB_B3, hB_B4, hB_neA2, hB_neA3, hA_neB3, hA_neB4⟩ :=
    exc_band_lt_helpers hle heven hd hK htwoS
  have hhw_lt : ∀ x : OrbitalConfig N (d' + 1),
      (x = excA hle heven (by omega) (by omega) ∨
        x = excB hle heven (by omega) (by omega) (by omega) ∨
        x = excA2 hle heven hd (by omega) ∨
        x = excA3 hle heven hd htwoS ∨
        x = excB3 hle heven hd hK htwoS ∨
        x = excB4 hle heven hd hK htwoS) → hw < x := by
    intro x hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [excA_def]; exact hwExc_lt ..
    · rw [excB_def]; exact hwExc_lt ..
    · rw [excA2_def]; exact hwExc_lt ..
    · rw [excA3_def]; exact hwExc_lt ..
    · rw [excB3_def]; exact hwExc_lt ..
    · rw [excB4_def]; exact hwExc_lt ..
  have hu_eq : ∀ x : OrbitalConfig N (d' + 1),
      (x = excA hle heven (by omega) (by omega) ∨
        x = excB hle heven (by omega) (by omega) (by omega) ∨
        x = excA2 hle heven hd (by omega) ∨
        x = excA3 hle heven hd htwoS ∨
        x = excB3 hle heven hd hK htwoS ∨
        x = excB4 hle heven hd hK htwoS) → x.unpairedCount = twoS := by
    intro x hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [excA_def]; exact hwExc_unpaired ..
    · rw [excB_def]; exact hwExc_unpaired ..
    · rw [excA2_def]; exact hwExc_unpaired ..
    · rw [excA3_def]; exact hwExc_unpaired ..
    · rw [excB3_def]; exact hwExc_unpaired ..
    · rw [excB4_def]; exact hwExc_unpaired ..
  have hs₀_lt1 : s₀.1.1 < s₁.1.1 :=
    hs₀_cfg ▸ hhw_lt _ (by rcases hs₁ with h | h <;> [exact Or.inl h; exact Or.inr (Or.inl h)])
  have hs₀_lt2 : s₀.1.1 < s₂.1.1 := hs₀_cfg ▸ hhw_lt _ hs₂
  have hs₀_lt : ∀ {x : OrbitalConfig N (d' + 1)}, x.IsSpinValid twoS → x ≠ hw → s₀.1.1 < x :=
    fun hx hne ↦ lt_of_le_of_ne (hs₀_cfg ▸ highestWeightConfig_le hle heven (by omega) hx)
      (by rw [hs₀_cfg]; exact hne.symm)
  have hidx0 : ![s₀, s₁, s₂] 0 = s₀ := rfl
  have hidx1 : ![s₀, s₁, s₂] 1 = s₁ := rfl
  have hidx2 : ![s₀, s₁, s₂] 2 = s₂ := rfl
  have hinj : Function.Injective ![s₀, s₁, s₂] := fun a b hab ↦ by
    have hcfg := congrArg (fun x ↦ x.1.1) hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hcfg hs₀_lt1.ne
    · exact absurd hcfg hs₀_lt2.ne
    · exact absurd hcfg hs₀_lt1.ne'
    · rfl
    · exact absurd hcfg hne12
    · exact absurd hcfg hs₀_lt2.ne'
    · exact absurd hcfg hne12.symm
    · rfl
  rw [isValidLineup_def]
  refine ⟨dualFromDiff c, ?_⟩
  rw [isEnforcedBy_def]
  refine ⟨hinj, hstrict.antitone, fun a b hab _ ↦ ?_, fun a s hs _ ↦ ?_⟩
  · fin_cases a <;> fin_cases b
    · exact absurd rfl hab.ne
    · exact sum_occVec_mul_lt_of_lt_of_strictAnti hs₀_lt1 hstrict
    · exact sum_occVec_mul_lt_of_lt_of_strictAnti hs₀_lt2 hstrict
    · exact absurd hab (by decide)
    · exact absurd rfl hab.ne
    · exact hlt12
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
    · exact absurd rfl hab.ne
  · have hne0 : s.1.1 ≠ hw := fun heq ↦ hs ⟨0, spinState_eq_of_occ_eq
      (by rw [hidx0, hs₀_cfg]; exact heq.symm)
      (by rw [hidx0, hs₀_cfg]; exact spinMultiplicity_highestWeightConfig_eq_one ..)⟩
    have hne1 : s.1.1 ≠ s₁.1.1 := fun heq ↦ hs ⟨1, spinState_eq_of_occ_eq
      (by rw [hidx1]; exact heq.symm)
      (by rw [hidx1, spinMultiplicity_eq_choose_sub s₁.1.2,
          hu_eq _ (by rcases hs₁ with h | h <;> [exact Or.inl h; exact Or.inr (Or.inl h)]),
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h])⟩
    have hne2 : s.1.1 ≠ s₂.1.1 := fun heq ↦ hs ⟨2, spinState_eq_of_occ_eq
      (by rw [hidx2]; exact heq.symm)
      (by rw [hidx2, spinMultiplicity_eq_choose_sub s₂.1.2, hu_eq _ hs₂,
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h])⟩
    have hs2_lt : ∑ i, dualFromDiff c i * s.1.1.occVec i <
        ∑ i, dualFromDiff c i * s₂.1.1.occVec i := by
      by_cases hA : s.1.1 = excA hle heven (by omega) (by omega)
      · rw [hA]; exact hdrop _ (Or.inl rfl) (hA ▸ hne1) (hA ▸ hne2)
      · by_cases hB : s.1.1 = excB hle heven (by omega) (by omega) (by omega)
        · rw [hB]; exact hdrop _ (Or.inr (Or.inl rfl)) (hB ▸ hne1) (hB ▸ hne2)
        · have hle_drop : ∀ x : OrbitalConfig N (d' + 1),
              (x = excA2 hle heven hd (by omega) ∨ x = excA3 hle heven hd htwoS ∨
                x = excB3 hle heven hd hK htwoS ∨ x = excB4 hle heven hd hK htwoS) →
              x ≤ s.1.1 → ∑ i, dualFromDiff c i * s.1.1.occVec i <
                ∑ i, dualFromDiff c i * s₂.1.1.occVec i := by
            intro x hx hxs
            have hx_cand : x = excA hle heven (by omega) (by omega) ∨
                x = excB hle heven (by omega) (by omega) (by omega) ∨
                x = excA2 hle heven hd (by omega) ∨ x = excA3 hle heven hd htwoS ∨
                x = excB3 hle heven hd hK htwoS ∨ x = excB4 hle heven hd hK htwoS :=
              Or.inr (Or.inr hx)
            have hx_ne1 : x ≠ s₁.1.1 := by
              rcases hs₁ with h | h <;> rw [h] <;> rcases hx with rfl | rfl | rfl | rfl
              · exact hA_A2.ne'
              · exact hA_A3.ne'
              · exact hA_neB3.symm
              · exact hA_neB4.symm
              · exact hB_neA2.symm
              · exact hB_neA3.symm
              · exact hB_B3.ne'
              · exact hB_B4.ne'
            by_cases hxs2 : x = s₂.1.1
            · rw [← hxs2]
              exact sum_occVec_mul_lt_of_lt_of_strictAnti
                (lt_of_le_of_ne hxs (by rw [hxs2]; exact hne2.symm)) hstrict
            · exact (sum_occVec_mul_le_of_le_of_antitone hxs hstrict.antitone).trans_lt
                (hdrop x hx_cand hx_ne1 hxs2)
          rcases exists_min_exc2_le hle heven hd hK htwoS s.1.2 hne0 hA hB with
            hA2 | hA3 | hB3 | hB4 | ⟨hAlt, hBlt⟩
          · exact hle_drop _ (Or.inl rfl) hA2
          · exact hle_drop _ (Or.inr (Or.inl rfl)) hA3
          · exact hle_drop _ (Or.inr (Or.inr (Or.inl rfl))) hB3
          · exact hle_drop _ (Or.inr (Or.inr (Or.inr rfl))) hB4
          · by_cases hs2A : s₂.1.1 = excA hle heven (by omega) (by omega)
            · rw [hs2A]; exact sum_occVec_mul_lt_of_lt_of_strictAnti hAlt hstrict
            · by_cases hs2B : s₂.1.1 = excB hle heven (by omega) (by omega) (by omega)
              · rw [hs2B]; exact sum_occVec_mul_lt_of_lt_of_strictAnti hBlt hstrict
              · rcases hs₁ with hs1A | hs1B
                · exact (sum_occVec_mul_lt_of_lt_of_strictAnti hBlt hstrict).trans
                    (hdrop _ (Or.inr (Or.inl rfl)) (by rw [hs1A]; exact hAneB.symm)
                      (Ne.symm hs2B))
                · exact (sum_occVec_mul_lt_of_lt_of_strictAnti hAlt hstrict).trans
                    (hdrop _ (Or.inl rfl) (by rw [hs1B]; exact hAneB) (Ne.symm hs2A))
    fin_cases a
    · exact sum_occVec_mul_lt_of_lt_of_strictAnti (hs₀_lt s.1.2 hne0) hstrict
    · exact hs2_lt.trans hlt12
    · exact hs2_lt

private lemma isValidLineup_r3_six {N twoS d' : ℕ} (hle : twoS ≤ N) (heven : Even (N - twoS))
    (hd : (N + twoS) / 2 + 2 ≤ d' + 1) (hK : 2 ≤ (N - twoS) / 2) (htwoS : 2 ≤ twoS) :
    let hw := highestWeightConfig N twoS (d' + 1) hle heven (by omega)
    let s₀ := mkSpinState hw
      (highestWeightConfig_unpairedCount N twoS (d' + 1) hle heven (by omega))
    let sA := mkSpinState (excA hle heven (by omega) (by omega))
      (by rw [excA_def]; exact hwExc_unpaired ..)
    let sB := mkSpinState (excB hle heven (by omega) (by omega) (by omega))
      (by rw [excB_def]; exact hwExc_unpaired ..)
    let sA2 := mkSpinState (excA2 hle heven hd (by omega))
      (by rw [excA2_def]; exact hwExc_unpaired ..)
    let sA3 := mkSpinState (excA3 hle heven hd htwoS) (by rw [excA3_def]; exact hwExc_unpaired ..)
    let sB3 := mkSpinState (excB3 hle heven hd hK htwoS)
      (by rw [excB3_def]; exact hwExc_unpaired ..)
    let sB4 := mkSpinState (excB4 hle heven hd hK htwoS)
      (by rw [excB4_def]; exact hwExc_unpaired ..)
    IsValidLineup ![s₀, sB, sA] ∧ IsValidLineup ![s₀, sA, sB] ∧
      IsValidLineup ![s₀, sB, sB3] ∧ IsValidLineup ![s₀, sB, sB4] ∧
      IsValidLineup ![s₀, sA, sA2] ∧ IsValidLineup ![s₀, sA, sA3] := by
  intro hw s₀ sA sB sA2 sA3 sB3 sB4
  obtain ⟨hAneB, hA_A2, hA_A3, hB_B3, hB_B4, _⟩ := exc_band_lt_helpers hle heven hd hK htwoS
  have mk_valid : ∀ (vKm2 vKm1 vK vJm1 vJ : ℝ),
      0 < vKm2 → 0 < vKm1 → 0 < vK → 0 < vJm1 → 0 < vJ →
      ∀ (s₁ s₂ : SpinConfigState N twoS (d' + 1)),
      (s₁.1.1 = excA hle heven (by omega) (by omega) ∨
        s₁.1.1 = excB hle heven (by omega) (by omega) (by omega)) →
      (s₂.1.1 = excA hle heven (by omega) (by omega) ∨
        s₂.1.1 = excB hle heven (by omega) (by omega) (by omega) ∨
        s₂.1.1 = excA2 hle heven hd (by omega) ∨ s₂.1.1 = excA3 hle heven hd htwoS ∨
        s₂.1.1 = excB3 hle heven hd hK htwoS ∨ s₂.1.1 = excB4 hle heven hd hK htwoS) →
      s₁.1.1 ≠ s₂.1.1 →
      (let c := mkSixCoeff d' ((N - twoS) / 2) ((N + twoS) / 2) vKm2 vKm1 vK vJm1 vJ
      (∑ i, dualFromDiff c i * s₂.1.1.occVec i < ∑ i, dualFromDiff c i * s₁.1.1.occVec i) ∧
      (∀ x : OrbitalConfig N (d' + 1),
        (x = excA hle heven (by omega) (by omega) ∨
          x = excB hle heven (by omega) (by omega) (by omega) ∨
          x = excA2 hle heven hd (by omega) ∨ x = excA3 hle heven hd htwoS ∨
          x = excB3 hle heven hd hK htwoS ∨ x = excB4 hle heven hd hK htwoS) →
        x ≠ s₁.1.1 → x ≠ s₂.1.1 →
        ∑ i, dualFromDiff c i * x.occVec i < ∑ i, dualFromDiff c i * s₂.1.1.occVec i)) →
      IsValidLineup ![s₀, s₁, s₂] := by
    intro vKm2 vKm1 vK vJm1 vJ h1 h2 h3 h4 h5 s₁ s₂ hs₁ hs₂ hne ⟨hlt12, hdrop⟩
    exact isValidLineup_r3_of_drop hle heven hd hK htwoS
      (mkSixCoeff d' ((N - twoS) / 2) ((N + twoS) / 2) vKm2 vKm1 vK vJm1 vJ)
      (mkSixCoeff_pos h1 h2 h3 h4 h5) s₁ s₂ hs₁ hs₂ hne hlt12 hdrop
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine mk_valid 2 1 2 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) sB sA (Or.inr (mkSpinState_cfg _ _)) (Or.inl (mkSpinState_cfg _ _))
      (by rw [mkSpinState_cfg, mkSpinState_cfg]; exact hAneB.symm) ?_
    obtain ⟨dA, dB, dA2, dA3, dB3, dB4⟩ := score_sub_six_mkSix hle heven hd hK htwoS 2 1 2 2 1
    dsimp only at dA dB dA2 dA3 dB3 dB4; dsimp only [sB, sA]; simp only [mkSpinState_cfg]
    refine ⟨by linarith, fun x hx h1 h2 ↦ ?_⟩
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl h1 | exact absurd rfl h2 | linarith
  · refine mk_valid 1 2 2 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) sA sB (Or.inl (mkSpinState_cfg _ _)) (Or.inr (Or.inl (mkSpinState_cfg _ _)))
      (by rw [mkSpinState_cfg, mkSpinState_cfg]; exact hAneB) ?_
    obtain ⟨dA, dB, dA2, dA3, dB3, dB4⟩ := score_sub_six_mkSix hle heven hd hK htwoS 1 2 2 1 2
    dsimp only at dA dB dA2 dA3 dB3 dB4; dsimp only [sA, sB]; simp only [mkSpinState_cfg]
    refine ⟨by linarith, fun x hx h1 h2 ↦ ?_⟩
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl h1 | exact absurd rfl h2 | linarith
  · refine mk_valid 3 1 1 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) sB sB3 (Or.inr (mkSpinState_cfg _ _))
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mkSpinState_cfg _ _))))))
      (by rw [mkSpinState_cfg, mkSpinState_cfg]; exact hB_B3.ne) ?_
    obtain ⟨dA, dB, dA2, dA3, dB3, dB4⟩ := score_sub_six_mkSix hle heven hd hK htwoS 3 1 1 3 1
    dsimp only at dA dB dA2 dA3 dB3 dB4; dsimp only [sB, sB3]; simp only [mkSpinState_cfg]
    refine ⟨by linarith, fun x hx h1 h2 ↦ ?_⟩
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl h1 | exact absurd rfl h2 | linarith
  · refine mk_valid 1 1 3 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) sB sB4 (Or.inr (mkSpinState_cfg _ _))
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (mkSpinState_cfg _ _))))))
      (by rw [mkSpinState_cfg, mkSpinState_cfg]; exact hB_B4.ne) ?_
    obtain ⟨dA, dB, dA2, dA3, dB3, dB4⟩ := score_sub_six_mkSix hle heven hd hK htwoS 1 1 3 3 1
    dsimp only at dA dB dA2 dA3 dB3 dB4; dsimp only [sB, sB4]; simp only [mkSpinState_cfg]
    refine ⟨by linarith, fun x hx h1 h2 ↦ ?_⟩
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl h1 | exact absurd rfl h2 | linarith
  · refine mk_valid 1 3 3 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) sA sA2 (Or.inl (mkSpinState_cfg _ _))
      (Or.inr (Or.inr (Or.inl (mkSpinState_cfg _ _))))
      (by rw [mkSpinState_cfg, mkSpinState_cfg]; exact hA_A2.ne) ?_
    obtain ⟨dA, dB, dA2, dA3, dB3, dB4⟩ := score_sub_six_mkSix hle heven hd hK htwoS 1 3 3 1 1
    dsimp only at dA dB dA2 dA3 dB3 dB4; dsimp only [sA, sA2]; simp only [mkSpinState_cfg]
    refine ⟨by linarith, fun x hx h1 h2 ↦ ?_⟩
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl h1 | exact absurd rfl h2 | linarith
  · refine mk_valid 1 3 1 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) sA sA3 (Or.inl (mkSpinState_cfg _ _))
      (Or.inr (Or.inr (Or.inr (Or.inl (mkSpinState_cfg _ _)))))
      (by rw [mkSpinState_cfg, mkSpinState_cfg]; exact hA_A3.ne) ?_
    obtain ⟨dA, dB, dA2, dA3, dB3, dB4⟩ := score_sub_six_mkSix hle heven hd hK htwoS 1 3 1 1 3
    dsimp only at dA dB dA2 dA3 dB3 dB4; dsimp only [sA, sA3]; simp only [mkSpinState_cfg]
    refine ⟨by linarith, fun x hx h1 h2 ↦ ?_⟩
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl h1 | exact absurd rfl h2 | linarith

/-- Under `SatisfiesStability N twoS d 3` and `w 0 + w 1 + w 2 = 1`, `generatingVertices` for
`r = 3` consists of the six vertices `{genericV3_1, …, genericV3_6}` (`Eq. (30)`). -/
theorem generatingVertices_generic_three {N twoS d : ℕ} (hstab : SatisfiesStability N twoS d 3)
    {w : Fin 3 → ℝ} (hwsum : w 0 + w 1 + w 2 = 1) :
    generatingVertices N twoS d 3 w =
      {genericV3_1 N twoS d w, genericV3_2 N twoS d w, genericV3_3 N twoS d w,
        genericV3_4 N twoS d w, genericV3_5 N twoS d w, genericV3_6 N twoS d w} := by
  obtain ⟨_, hle, heven, hd, hK, htwoS⟩ := (satisfiesStability_def N twoS d 3).mp hstab
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have hd2 : (N + twoS) / 2 + 2 ≤ d' + 1 := by omega
  have hK2 : 2 ≤ (N - twoS) / 2 := by omega
  have h2S2 : 2 ≤ twoS := by omega
  obtain ⟨hl1, hl2, hl3, hl4, hl5, hl6⟩ := isValidLineup_r3_six hle heven hd2 hK2 h2S2
  obtain ⟨hAneB, hA_A2, hA_A3, hB_B3, hB_B4, _⟩ := exc_band_lt_helpers hle heven hd2 hK2 h2S2
  ext v
  simp only [generatingVertices_def, Set.mem_ofPred_eq, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨l, hl, rfl⟩
    let hw := highestWeightConfig N twoS (d' + 1) hle heven (by omega)
    let s₀ : SpinConfigState N twoS (d' + 1) :=
      mkSpinState hw (highestWeightConfig_unpairedCount N twoS (d' + 1) hle heven (by omega))
    let sA : SpinConfigState N twoS (d' + 1) :=
      mkSpinState (excA hle heven (by omega) (by omega)) (by rw [excA_def]; exact hwExc_unpaired ..)
    let sB : SpinConfigState N twoS (d' + 1) :=
      mkSpinState (excB hle heven (by omega) (by omega) (by omega))
        (by rw [excB_def]; exact hwExc_unpaired ..)
    have hl0 : (l 0).1.1 = hw := by
      by_contra hne
      have hlt : hw < (l 0).1.1 :=
        lt_of_le_of_ne (highestWeightConfig_le hle heven (by omega) (l 0).1.2) (Ne.symm hne)
      obtain ⟨a, ha, _⟩ := hl.respects_le (s₁ := s₀) (s₂ := l 0)
        (by dsimp only [s₀]; rw [mkSpinState_cfg]; exact hlt) rfl
      exact (Fin.lt_def.mp ha).not_ge (Nat.zero_le _)
    have hneq0 : ∀ k : Fin 3, k ≠ 0 → (l k).1.1 ≠ hw := fun k hk heq ↦ hk (hl.injective
      (spinState_eq_of_occ_eq (heq.trans hl0.symm)
        (by rw [heq]; exact spinMultiplicity_highestWeightConfig_eq_one ..)))
    have hl1_cfg : (l 1).1.1 = excA hle heven (by omega) (by omega) ∨
        (l 1).1.1 = excB hle heven (by omega) (by omega) (by omega) := by
      rcases exists_min_exc1_le hle heven (by omega) (by omega) (by omega) (l 1).1.2
          (hneq0 1 (by decide)) with hA | hB
      · left; by_contra hne
        obtain ⟨a, ha, haeq⟩ := hl.respects_le (s₁ := sA) (s₂ := l 1)
          (by dsimp only [sA]; rw [mkSpinState_cfg]; exact lt_of_le_of_ne hA (Ne.symm hne)) rfl
        have ha0 : a = 0 := Fin.ext (by have := Fin.lt_def.mp ha; omega)
        subst ha0
        have hbad := hl0.symm.trans ((congrArg (fun x ↦ x.1.1) haeq).trans (mkSpinState_cfg _ _))
        rw [excA_def] at hbad; exact (hwExc_lt ..).ne hbad
      · right; by_contra hne
        obtain ⟨a, ha, haeq⟩ := hl.respects_le (s₁ := sB) (s₂ := l 1)
          (by dsimp only [sB]; rw [mkSpinState_cfg]; exact lt_of_le_of_ne hB (Ne.symm hne)) rfl
        have ha0 : a = 0 := Fin.ext (by have := Fin.lt_def.mp ha; omega)
        subst ha0
        have hbad := hl0.symm.trans ((congrArg (fun x ↦ x.1.1) haeq).trans (mkSpinState_cfg _ _))
        rw [excB_def] at hbad; exact (hwExc_lt ..).ne hbad
    have hmatch : ∀ {s₁ s₂ : SpinConfigState N twoS (d' + 1)},
        (l 1).1.1 = s₁.1.1 → (l 2).1.1 = s₂.1.1 →
        lineupVertex w l = lineupVertex w ![s₀, s₁, s₂] := by
      intro s₁ s₂ h1 h2
      ext i
      have h0l : l 0 = s₀ := by
        dsimp only [s₀]
        refine spinState_eq_of_occ_eq (by rw [hl0, mkSpinState_cfg])
          (by rw [hl0]; exact spinMultiplicity_highestWeightConfig_eq_one ..)
      have hl_eval : ∀ k : Fin 3, ![s₀, s₁, s₂] k = l k →
          (![s₀, s₁, s₂] k).1.1 = (l k).1.1 := fun k h ↦ congrArg (fun x ↦ x.1.1) h
      simp only [lineupVertex_apply, Fin.sum_univ_three]
      have hidx0 : ![s₀, s₁, s₂] 0 = s₀ := rfl
      have hidx1 : ![s₀, s₁, s₂] 1 = s₁ := rfl
      have hidx2 : ![s₀, s₁, s₂] 2 = s₂ := rfl
      rw [hidx0, hidx1, hidx2, ← h1, ← h2, hl0, show s₀.1.1 = hw from mkSpinState_cfg _ _]
    have hlt_reject : ∀ (x : OrbitalConfig N (d' + 1)) (hx_u : x.unpairedCount = twoS),
        hw < x → x ≠ (l 1).1.1 → ¬ (x < (l 2).1.1) := by
      intro x hx_u hhwx hx1 hlt
      let sx : SpinConfigState N twoS (d' + 1) := mkSpinState x hx_u
      obtain ⟨a, ha, haeq⟩ := hl.respects_le (s₁ := sx) (s₂ := l 2)
        (by dsimp only [sx]; rw [mkSpinState_cfg]; exact hlt) rfl
      have ha01 : a = 0 ∨ a = 1 := by
        have := Fin.lt_def.mp ha
        fin_cases a <;> first | exact Or.inl rfl | exact Or.inr rfl | omega
      rcases ha01 with rfl | rfl
      · exact hhwx.ne (hl0.symm.trans ((congrArg (fun y ↦ y.1.1) haeq).trans (mkSpinState_cfg _ _)))
      · exact hx1.symm ((congrArg (fun y ↦ y.1.1) haeq).trans (mkSpinState_cfg _ _))
    rcases hl1_cfg with hl1A | hl1B
    · by_cases hl2B : (l 2).1.1 = excB hle heven (by omega) (by omega) (by omega)
      · right; left
        rw [genericV3_2_eq_lineupVertex hle heven hd2 hK2 h2S2 hwsum]
        exact hmatch (by rw [mkSpinState_cfg]; exact hl1A) (by rw [mkSpinState_cfg]; exact hl2B)
      · have hl2_neA : (l 2).1.1 ≠ excA hle heven (by omega) (by omega) := fun heq ↦ by
          have h12 : l 1 = l 2 := spinState_eq_of_occ_eq (hl1A.trans heq.symm) (by
            rw [spinMultiplicity_eq_choose_sub (l 1).1.2, hl1A, excA_def, hwExc_unpaired]
            exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h)
          exact absurd (hl.injective h12) (by decide)
        have hnoB : ¬ (excB hle heven (by omega) (by omega) (by omega) < (l 2).1.1) :=
          hlt_reject _ (by rw [excB_def]; exact hwExc_unpaired ..)
            (by rw [excB_def]; exact hwExc_lt ..) (by rw [hl1A]; exact hAneB.symm)
        rcases exists_min_exc2_le hle heven hd2 hK2 h2S2 (l 2).1.2 (hneq0 2 (by decide))
            hl2_neA hl2B with hA2 | hA3 | hB3 | hB4 | ⟨_, hBlt⟩
        · have hl2A2 : (l 2).1.1 = excA2 hle heven hd2 (by omega) := by
            by_contra hne
            exact hlt_reject _ (by rw [excA2_def]; exact hwExc_unpaired ..)
              (by rw [excA2_def]; exact hwExc_lt ..) (by rw [hl1A]; exact hA_A2.ne')
              (lt_of_le_of_ne hA2 (Ne.symm hne))
          right; right; right; right; left
          rw [genericV3_5_eq_lineupVertex hle heven hd2 h2S2 hwsum]
          exact hmatch (by rw [mkSpinState_cfg]; exact hl1A) (by rw [mkSpinState_cfg]; exact hl2A2)
        · have hl2A3 : (l 2).1.1 = excA3 hle heven hd2 h2S2 := by
            by_contra hne
            exact hlt_reject _ (by rw [excA3_def]; exact hwExc_unpaired ..)
              (by rw [excA3_def]; exact hwExc_lt ..) (by rw [hl1A]; exact hA_A3.ne')
              (lt_of_le_of_ne hA3 (Ne.symm hne))
          right; right; right; right; right
          rw [genericV3_6_eq_lineupVertex hle heven hd2 h2S2 hwsum]
          exact hmatch (by rw [mkSpinState_cfg]; exact hl1A) (by rw [mkSpinState_cfg]; exact hl2A3)
        · exact absurd (lt_of_lt_of_le hB_B3 hB3) hnoB
        · exact absurd (lt_of_lt_of_le hB_B4 hB4) hnoB
        · exact absurd hBlt hnoB
    · by_cases hl2A : (l 2).1.1 = excA hle heven (by omega) (by omega)
      · left
        rw [genericV3_1_eq_lineupVertex hle heven hd2 hK2 h2S2 hwsum]
        exact hmatch (by rw [mkSpinState_cfg]; exact hl1B) (by rw [mkSpinState_cfg]; exact hl2A)
      · have hl2_neB : (l 2).1.1 ≠ excB hle heven (by omega) (by omega) (by omega) := fun heq ↦ by
          have h12 : l 1 = l 2 := spinState_eq_of_occ_eq (hl1B.trans heq.symm) (by
            rw [spinMultiplicity_eq_choose_sub (l 1).1.2, hl1B, excB_def, hwExc_unpaired]
            exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h)
          exact absurd (hl.injective h12) (by decide)
        have hnoA : ¬ (excA hle heven (by omega) (by omega) < (l 2).1.1) :=
          hlt_reject _ (by rw [excA_def]; exact hwExc_unpaired ..)
            (by rw [excA_def]; exact hwExc_lt ..) (by rw [hl1B]; exact hAneB)
        rcases exists_min_exc2_le hle heven hd2 hK2 h2S2 (l 2).1.2 (hneq0 2 (by decide))
            hl2A hl2_neB with hA2 | hA3 | hB3 | hB4 | ⟨hAlt, _⟩
        · exact absurd (lt_of_lt_of_le hA_A2 hA2) hnoA
        · exact absurd (lt_of_lt_of_le hA_A3 hA3) hnoA
        · have hl2B3 : (l 2).1.1 = excB3 hle heven hd2 hK2 h2S2 := by
            by_contra hne
            exact hlt_reject _ (by rw [excB3_def]; exact hwExc_unpaired ..)
              (by rw [excB3_def]; exact hwExc_lt ..) (by rw [hl1B]; exact hB_B3.ne')
              (lt_of_le_of_ne hB3 (Ne.symm hne))
          right; right; left
          rw [genericV3_3_eq_lineupVertex hle heven hd2 hK2 h2S2 hwsum]
          exact hmatch (by rw [mkSpinState_cfg]; exact hl1B) (by rw [mkSpinState_cfg]; exact hl2B3)
        · have hl2B4 : (l 2).1.1 = excB4 hle heven hd2 hK2 h2S2 := by
            by_contra hne
            exact hlt_reject _ (by rw [excB4_def]; exact hwExc_unpaired ..)
              (by rw [excB4_def]; exact hwExc_lt ..) (by rw [hl1B]; exact hB_B4.ne')
              (lt_of_le_of_ne hB4 (Ne.symm hne))
          right; right; right; left
          rw [genericV3_4_eq_lineupVertex hle heven hd2 hK2 h2S2 hwsum]
          exact hmatch (by rw [mkSpinState_cfg]; exact hl1B) (by rw [mkSpinState_cfg]; exact hl2B4)
        · exact absurd hAlt hnoA
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨_, hl1, genericV3_1_eq_lineupVertex hle heven hd2 hK2 h2S2 hwsum⟩
    · exact ⟨_, hl2, genericV3_2_eq_lineupVertex hle heven hd2 hK2 h2S2 hwsum⟩
    · exact ⟨_, hl3, genericV3_3_eq_lineupVertex hle heven hd2 hK2 h2S2 hwsum⟩
    · exact ⟨_, hl4, genericV3_4_eq_lineupVertex hle heven hd2 hK2 h2S2 hwsum⟩
    · exact ⟨_, hl5, genericV3_5_eq_lineupVertex hle heven hd2 h2S2 hwsum⟩
    · exact ⟨_, hl6, genericV3_6_eq_lineupVertex hle heven hd2 h2S2 hwsum⟩

end GenericR3

end Papers.arxiv_2412_01805
