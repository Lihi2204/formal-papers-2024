module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Aebi, Grant Cairns, "Equable
   Parallelograms on the Eisenstein Lattice", arXiv:2401.08827,
   https://arxiv.org/abs/2401.08827. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08827.HeightsAltitudes

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

/-!
# Classification of ELEPs with a Horizontal Diagonal

This module formalizes Section 7 (`\label{S:horh}`, "ELEPs with horizontal diagonal") of
Christian Aebi and Grant Cairns, *Equable Parallelograms on the Eisenstein Lattice*
(`arXiv:2401.08827v1`):

1. **Recurrence sequences and Pell equation (`\label{L:xrec}`, `\eqref{E:pell}`, `\eqref{E:qu}`)**:
   `uHor`, `qHor`, `qHor_add_two_mul_uHor`, `lemma_xrec_a`, `lemma_xrec_b`,
   `qHor_sq_sub_three_mul_uHor_sq`, and complete Pell solution classification
   `exists_uHor_qHor_of_pell` for $q^2 - 3u^2 = 1$.
2. **Horizontal-diagonal family and Table `\label{T:hd}`**:
   `horDiagELEP`, `isELEP_horDiagELEP`, `hasHorizontalDiag_horDiagELEP`,
   `hasSideLengths_horDiagELEP`, `hasSideLengths_horDiagELEP_succ`, `horDiagELEP_zero_eq_rootELEP`,
   `horDiagELEP_diagLengths`, and `table_hd_rows`.
3. **Complete classification**:
   `exists_isCongruent_horDiagELEP_of_hasHorizontalDiag`, showing that every ELEP with a
   horizontal diagonal is planar congruent to `horDiagELEP n` for some $n \in \mathbb{N}$.
4. **Nonexistence of horizontal long diagonal (Corollary 2) and sharpness (Remark 6)**:
   `not_exists_isELEP_horizontal_longDiag` and `rootELEP_attains_altitude_bounds`.

All declarations in this module use only standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- **Recurrence and Pell solutions**: `uHor`, `qHor`, `qHor_add_two_mul_uHor`, `lemma_xrec_a`,
  `lemma_xrec_b`, `qHor_sq_sub_three_mul_uHor_sq`, `exists_uHor_qHor_of_pell`.
- **Example `\label{E:hor}` and Table `\label{T:hd}`**: `horDiagELEP`, `horDiagELEP_def`,
  `horDiagELEP_zero`, `horDiagELEP_one`, `horDiagELEP_two`, `horDiagELEP_three`,
  `isELEP_horDiagELEP`, `hasHorizontalDiag_horDiagELEP`, `hasSideLengths_horDiagELEP`,
  `hasSideLengths_horDiagELEP_succ`, `horDiagELEP_zero_eq_rootELEP`, `horDiagELEP_diagLengths`,
  `table_hd_rows`.
- **Theorem `\label{T:hor}`**: `exists_isCongruent_horDiagELEP_of_hasHorizontalDiag`.
- **Corollary 2 and Remark 6**: `not_exists_isELEP_horizontal_longDiag`,
  `rootELEP_attains_altitude_bounds`, `horDiagELEP_zero_altitudes`.

## Source correspondence

- `arXiv:2401.08827v1`, Section 7:
  - Lemma `\label{L:xrec}`: `lemma_xrec_a`, `lemma_xrec_b`.
  - Equations `\eqref{E:pell}`, `\eqref{E:qu}`: `qHor_sq_sub_three_mul_uHor_sq`,
    `qHor_add_two_mul_uHor`, `exists_uHor_qHor_of_pell`.
  - Example `\label{E:hor}` and Table `\label{T:hd}`: `horDiagELEP`, `isELEP_horDiagELEP`,
    `hasHorizontalDiag_horDiagELEP`, `hasSideLengths_horDiagELEP`, `horDiagELEP_zero_eq_rootELEP`,
    `table_hd_rows`.
  - Theorem `\label{T:hor}`: `exists_isCongruent_horDiagELEP_of_hasHorizontalDiag`.
  - Corollary 2: `not_exists_isELEP_horizontal_longDiag`.
  - Remark 6: `rootELEP_attains_altitude_bounds`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_08827

open PaperLib PaperLib.Polygon Polygon EuclideanGeometry MeasureTheory
open scoped EuclideanGeometry Real RealInnerProductSpace

/-! ### Recurrence Sequences and Pell Classification (`\label{L:xrec}`, `\eqref{E:pell}`) -/

section RecurrenceAndPell

/-- The sequence $(u_n)_{n \ge 0}$ defined by $u_0 = 0$, $u_1 = 1$, and
$u_{n+2} = 4u_{n+1} - u_n$ (OEIS A001353). -/
def uHor : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => 4 * uHor (n + 1) - uHor n

/-- Initial value `uHor 0 = 0`. -/
@[simp, grind =]
theorem uHor_zero : uHor 0 = 0 := rfl

/-- Initial value `uHor 1 = 1`. -/
@[simp, grind =]
theorem uHor_one : uHor 1 = 1 := rfl

/-- Recurrence relation `uHor (n + 2) = 4 * uHor (n + 1) - uHor n`. -/
theorem uHor_succ_succ (n : ℕ) : uHor (n + 2) = 4 * uHor (n + 1) - uHor n := rfl

/-- The companion Pell sequence $(q_n)_{n \ge 0}$ defined by $q_0 = 1$, $q_1 = 2$, and
$q_{n+2} = 4q_{n+1} - q_n$. -/
def qHor : ℕ → ℤ
  | 0 => 1
  | 1 => 2
  | n + 2 => 4 * qHor (n + 1) - qHor n

/-- Initial value `qHor 0 = 1`. -/
@[simp, grind =]
theorem qHor_zero : qHor 0 = 1 := rfl

/-- Initial value `qHor 1 = 2`. -/
@[simp, grind =]
theorem qHor_one : qHor 1 = 2 := rfl

/-- Recurrence relation `qHor (n + 2) = 4 * qHor (n + 1) - qHor n`. -/
theorem qHor_succ_succ (n : ℕ) : qHor (n + 2) = 4 * qHor (n + 1) - qHor n := rfl

private lemma uHor_nonneg_and_lt_succ (n : ℕ) : 0 ≤ uHor n ∧ uHor n < uHor (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine ⟨by linarith, ?_⟩
    rw [uHor_succ_succ]
    linarith

/-- For every `n : ℕ`, `0 ≤ uHor n`. -/
theorem uHor_nonneg (n : ℕ) : 0 ≤ uHor n :=
  (uHor_nonneg_and_lt_succ n).1

/-- For every `n : ℕ`, `uHor n < uHor (n + 1)`. -/
theorem uHor_lt_succ (n : ℕ) : uHor n < uHor (n + 1) :=
  (uHor_nonneg_and_lt_succ n).2

/-- For every positive `n : ℕ`, `0 < uHor n`. -/
theorem uHor_pos {n : ℕ} (hn : 0 < n) : 0 < uHor n := by
  rcases Nat.exists_eq_succ_of_ne_zero hn.ne' with ⟨k, rfl⟩
  linarith [uHor_nonneg k, uHor_lt_succ k]

/-- The sequence `uHor` is strictly increasing. -/
theorem uHor_strictMono : StrictMono uHor :=
  strictMono_nat_of_lt_succ uHor_lt_succ

private lemma qHor_pos_and_lt_succ (n : ℕ) : 0 < qHor n ∧ qHor n < qHor (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine ⟨by linarith, ?_⟩
    rw [qHor_succ_succ]
    linarith

/-- For every `n : ℕ`, `0 < qHor n`. -/
theorem qHor_pos (n : ℕ) : 0 < qHor n :=
  (qHor_pos_and_lt_succ n).1

/-- For every `n : ℕ`, `qHor n < qHor (n + 1)`. -/
theorem qHor_lt_succ (n : ℕ) : qHor n < qHor (n + 1) :=
  (qHor_pos_and_lt_succ n).2

/-- The sequence `qHor` is strictly increasing. -/
theorem qHor_strictMono : StrictMono qHor :=
  strictMono_nat_of_lt_succ qHor_lt_succ

/-- Equation `\eqref{E:qu}`: for all `n : ℕ`, `qHor n + 2 * uHor n = uHor (n + 1)`. -/
theorem qHor_add_two_mul_uHor (n : ℕ) : qHor n + 2 * uHor n = uHor (n + 1) := by
  have hpair : ∀ k : ℕ,
      qHor k + 2 * uHor k = uHor (k + 1) ∧
        qHor (k + 1) + 2 * uHor (k + 1) = uHor (k + 2) := by
    intro k
    induction k with
    | zero => simp [uHor_succ_succ]
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [qHor_succ_succ, uHor_succ_succ, uHor_succ_succ]
      linear_combination 4 * ih.2 - ih.1
  exact (hpair n).1

/-- Formula `qHor (n + 1) = 2 * uHor (n + 1) - uHor n` for all `n : ℕ`. -/
theorem qHor_succ_eq (n : ℕ) : qHor (n + 1) = 2 * uHor (n + 1) - uHor n := by
  have h := qHor_add_two_mul_uHor (n + 1)
  rw [uHor_succ_succ] at h
  linarith

/-- **Lemma `\label{L:xrec}`(a)**: for all `n : ℕ`,
`uHor (n + 2) * uHor n = uHor (n + 1) ^ 2 - 1`. -/
theorem lemma_xrec_a (n : ℕ) : uHor (n + 2) * uHor n = uHor (n + 1) ^ 2 - 1 := by
  induction n with
  | zero => simp [uHor_succ_succ]
  | succ n ih =>
    have hdiff : uHor (n + 3) * uHor (n + 1) - uHor (n + 2) ^ 2 =
        uHor (n + 2) * uHor n - uHor (n + 1) ^ 2 := by
      rw [uHor_succ_succ (n + 1), uHor_succ_succ n]
      ring
    linarith

/-- **Lemma `\label{L:xrec}`(b)**: for all `n : ℕ`,
`3 * uHor (n + 1) ^ 2 + 1 = (2 * uHor (n + 1) - uHor n) ^ 2`. -/
theorem lemma_xrec_b (n : ℕ) :
    3 * uHor (n + 1) ^ 2 + 1 = (2 * uHor (n + 1) - uHor n) ^ 2 := by
  have hid : 3 * uHor (n + 1) ^ 2 + 1 - (2 * uHor (n + 1) - uHor n) ^ 2 =
      1 - uHor (n + 1) ^ 2 + (4 * uHor (n + 1) - uHor n) * uHor n := by ring
  rw [← uHor_succ_succ n] at hid
  linear_combination hid + lemma_xrec_a n

/-- Pell equation `\eqref{E:pell}`: for all `n : ℕ`, `qHor n ^ 2 - 3 * uHor n ^ 2 = 1`. -/
theorem qHor_sq_sub_three_mul_uHor_sq (n : ℕ) : qHor n ^ 2 - 3 * uHor n ^ 2 = 1 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [qHor_succ_eq]
    linear_combination -lemma_xrec_b n

/-- Complete classification of non-negative integer solutions to Pell's equation
$q^2 - 3u^2 = 1$: every pair `(q, u)` with `0 ≤ u`, `0 < q`, and `q ^ 2 - 3 * u ^ 2 = 1`
equals `(qHor n, uHor n)` for a unique `n : ℕ`. -/
theorem exists_uHor_qHor_of_pell {q u : ℤ} (hu : 0 ≤ u) (hq : 0 < q)
    (hpell : q ^ 2 - 3 * u ^ 2 = 1) :
    ∃ n : ℕ, q = qHor n ∧ u = uHor n := by
  have hdesc : ∀ m : ℕ, ∀ q u : ℤ, u.natAbs = m → 0 ≤ u → 0 < q →
      q ^ 2 - 3 * u ^ 2 = 1 → ∃ n : ℕ, q = qHor n ∧ u = uHor n := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro q u hm hu0 hq0 hp
      by_cases huz : u = 0
      · subst huz
        have hq1 : q = 1 := by nlinarith
        exact ⟨0, hq1, rfl⟩
      · have hu_pos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm huz)
        let q' : ℤ := 2 * q - 3 * u
        let u' : ℤ := 2 * u - q
        have hp' : q' ^ 2 - 3 * u' ^ 2 = 1 := by
          dsimp [q', u']
          linear_combination hp
        have hu1 : 1 ≤ u ^ 2 := by nlinarith
        have hu'_nn : 0 ≤ u' := by
          dsimp [u']
          have hle : q ≤ 2 * u := by nlinarith
          linarith
        have hu'_lt : u' < u := by
          dsimp [u']
          have hgt : u < q := by nlinarith
          linarith
        have hq'_pos : 0 < q' := by
          dsimp [q']
          have hgt : 3 * u < 2 * q := by nlinarith
          linarith
        have hm' : u'.natAbs < m := by omega
        obtain ⟨n, hqn, hun⟩ := ih u'.natAbs hm' q' u' rfl hu'_nn hq'_pos hp'
        refine ⟨n + 1, ?_, ?_⟩
        · rw [qHor_succ_eq, ← qHor_add_two_mul_uHor, ← hqn, ← hun]
          dsimp [q', u']
          ring
        · rw [← qHor_add_two_mul_uHor, ← hqn, ← hun]
          dsimp [q', u']
          ring
  exact hdesc u.natAbs q u rfl hu hq hpell

end RecurrenceAndPell

/-! ### Horizontal-Diagonal Family and Table `\label{T:hd}` -/

section HorizontalDiagFamily

/-- The $n$-th parallelogram $O A_n B_n C_n$ of Example `\label{E:hor}` with vertices
$O = (0, 0)$, $A_n = (-6 u_n, -2\sqrt{3})$, $B_n = (6(u_{n+1} - u_n), 0)$, and
$C_n = (6 u_{n+1}, 2\sqrt{3})$. -/
noncomputable def horDiagELEP (n : ℕ) : Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  ⟨![!₂[0, 0],
    !₂[-6 * (uHor n : ℝ), -2 * Real.sqrt 3],
    !₂[6 * ((uHor (n + 1) : ℝ) - (uHor n : ℝ)), 0],
    !₂[6 * (uHor (n + 1) : ℝ), 2 * Real.sqrt 3]]⟩

/-- Definitional unfolding of `horDiagELEP`. -/
theorem horDiagELEP_def (n : ℕ) :
    horDiagELEP n =
      ⟨![!₂[0, 0],
        !₂[-6 * (uHor n : ℝ), -2 * Real.sqrt 3],
        !₂[6 * ((uHor (n + 1) : ℝ) - (uHor n : ℝ)), 0],
        !₂[6 * (uHor (n + 1) : ℝ), 2 * Real.sqrt 3]]⟩ := rfl

/-- Vertex `0` of `horDiagELEP n` is `(0, 0)`. -/
@[simp, grind =]
theorem horDiagELEP_zero (n : ℕ) : horDiagELEP n 0 = !₂[0, 0] := rfl

/-- Vertex `1` of `horDiagELEP n` is `(-6 * uHor n, -2√3)`. -/
@[simp, grind =]
theorem horDiagELEP_one (n : ℕ) :
    horDiagELEP n 1 = !₂[-6 * (uHor n : ℝ), -2 * Real.sqrt 3] := rfl

/-- Vertex `2` of `horDiagELEP n` is `(6 * (uHor (n + 1) - uHor n), 0)`. -/
@[simp, grind =]
theorem horDiagELEP_two (n : ℕ) :
    horDiagELEP n 2 = !₂[6 * ((uHor (n + 1) : ℝ) - (uHor n : ℝ)), 0] := rfl

/-- Vertex `3` of `horDiagELEP n` is `(6 * uHor (n + 1), 2√3)`. -/
@[simp, grind =]
theorem horDiagELEP_three (n : ℕ) :
    horDiagELEP n 3 = !₂[6 * (uHor (n + 1) : ℝ), 2 * Real.sqrt 3] := rfl

private lemma horDiagELEP_areaForm (n : ℕ) :
    stdPlaneOrientation.areaForm ((horDiagELEP n).edgeVec 0) ((horDiagELEP n).edgeVec 1) =
      12 * Real.sqrt 3 * ((uHor (n + 1) : ℝ) - (uHor n : ℝ)) := by
  simp only [edgeVec_def, finRotate_apply, Fin.reduceAdd, vsub_eq_sub,
    stdPlaneOrientation_areaForm_apply, PiLp.sub_apply, horDiagELEP_zero, horDiagELEP_one,
    horDiagELEP_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- For every `n : ℕ`, `horDiagELEP n` is a planar parallelogram. -/
theorem isParallelogram_horDiagELEP (n : ℕ) : IsParallelogram (horDiagELEP n) := by
  have h02 : (horDiagELEP n).edgeVec 0 + (horDiagELEP n).edgeVec 2 = 0 := by
    ext j
    fin_cases j <;> simp [edgeVec_def, finRotate_apply]; ring
  have hlt : (uHor n : ℝ) < (uHor (n + 1) : ℝ) := Int.cast_lt.mpr (uHor_lt_succ n)
  have harea : stdPlaneOrientation.areaForm
      ((horDiagELEP n).edgeVec 0) ((horDiagELEP n).edgeVec 1) ≠ 0 := by
    rw [horDiagELEP_areaForm]
    have hdiff : (0 : ℝ) < (uHor (n + 1) : ℝ) - (uHor n : ℝ) := sub_pos.mpr hlt
    positivity
  exact isParallelogram_of_vectors h02 harea

/-- For every `n : ℕ`, `horDiagELEP n` is an Eisenstein lattice polygon. -/
theorem isEisensteinLatticePolygon_horDiagELEP (n : ℕ) :
    IsEisensteinLatticePolygon (horDiagELEP n) := by
  rw [isEisensteinLatticePolygon_iff]
  intro i
  fin_cases i
  · refine ⟨0, ?_⟩
    apply Complex.ext <;> simp
  · refine ⟨⟨-6 * uHor n - 2, -4⟩, ?_⟩
    apply Complex.ext <;> simp <;> ring
  · refine ⟨⟨6 * (uHor (n + 1) - uHor n), 0⟩, ?_⟩
    apply Complex.ext <;>
      simp only [planeToComplexL2_re, planeToComplexL2_im,
        EisensteinInt.toComplex_re, EisensteinInt.toComplex_im] <;>
      norm_num
  · refine ⟨⟨6 * uHor (n + 1) + 2, 4⟩, ?_⟩
    apply Complex.ext <;> simp <;> ring

/-- Edge `0` of `horDiagELEP n` has length `2 * (qHor n).natAbs * √3`. -/
theorem horDiagELEP_edgeLength_zero (n : ℕ) :
    (horDiagELEP n).edgeLength 0 = (2 * (qHor n).natAbs : ℝ) * Real.sqrt 3 := by
  have hq_cast : ((qHor n).natAbs : ℝ) = (qHor n : ℝ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg (qHor_pos n).le]
  have hpellR : (qHor n : ℝ) ^ 2 - 3 * (uHor n : ℝ) ^ 2 = 1 := by
    exact_mod_cast qHor_sq_sub_three_mul_uHor_sq n
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq : (horDiagELEP n).edgeLength 0 ^ 2 =
      ((2 * (qHor n).natAbs : ℝ) * Real.sqrt 3) ^ 2 := by
    rw [edgeLength_def, show finRotate 4 0 = 1 by decide, dist_eq_norm,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [horDiagELEP_zero, horDiagELEP_one, PiLp.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [hq_cast, mul_pow, mul_pow, h3]
    linear_combination -12 * hpellR + 4 * h3
  exact (sq_eq_sq₀ ((horDiagELEP n).edgeLength_nonneg 0) (by positivity)).mp hsq

/-- Edge `1` of `horDiagELEP n` has length `2 * (qHor (n + 1)).natAbs * √3`. -/
theorem horDiagELEP_edgeLength_one (n : ℕ) :
    (horDiagELEP n).edgeLength 1 = (2 * (qHor (n + 1)).natAbs : ℝ) * Real.sqrt 3 := by
  have hq_cast : ((qHor (n + 1)).natAbs : ℝ) = (qHor (n + 1) : ℝ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg (qHor_pos (n + 1)).le]
  have hpellR : (qHor (n + 1) : ℝ) ^ 2 - 3 * (uHor (n + 1) : ℝ) ^ 2 = 1 := by
    exact_mod_cast qHor_sq_sub_three_mul_uHor_sq (n + 1)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq : (horDiagELEP n).edgeLength 1 ^ 2 =
      ((2 * (qHor (n + 1)).natAbs : ℝ) * Real.sqrt 3) ^ 2 := by
    rw [edgeLength_def, show finRotate 4 1 = 2 by decide, dist_eq_norm,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [horDiagELEP_one, horDiagELEP_two, PiLp.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [hq_cast, mul_pow, mul_pow, h3]
    linear_combination -12 * hpellR + 4 * h3
  exact (sq_eq_sq₀ ((horDiagELEP n).edgeLength_nonneg 1) (by positivity)).mp hsq

/-- For every `n : ℕ`, `horDiagELEP n` is equable. -/
theorem isEquable_horDiagELEP (n : ℕ) : IsEquable (horDiagELEP n) := by
  rw [(isParallelogram_horDiagELEP n).isEquable_iff_areaForm, horDiagELEP_areaForm]
  have hlt : (uHor n : ℝ) < (uHor (n + 1) : ℝ) := Int.cast_lt.mpr (uHor_lt_succ n)
  have hdiff : (0 : ℝ) < (uHor (n + 1) : ℝ) - (uHor n : ℝ) := sub_pos.mpr hlt
  rw [abs_of_pos (by positivity), horDiagELEP_edgeLength_zero, horDiagELEP_edgeLength_one]
  have hq0 : ((qHor n).natAbs : ℝ) = (qHor n : ℝ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg (qHor_pos n).le]
  have hq1 : ((qHor (n + 1)).natAbs : ℝ) = (qHor (n + 1) : ℝ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg (qHor_pos (n + 1)).le]
  have hqu0 : (qHor n : ℝ) + 2 * (uHor n : ℝ) = (uHor (n + 1) : ℝ) := by
    exact_mod_cast qHor_add_two_mul_uHor n
  have hqu1 : (qHor (n + 1) : ℝ) = 2 * (uHor (n + 1) : ℝ) - (uHor n : ℝ) := by
    exact_mod_cast qHor_succ_eq n
  rw [hq0, hq1]
  linear_combination (4 * Real.sqrt 3) * (hqu0 + hqu1)

/-- For every `n : ℕ`, `horDiagELEP n` is an ELEP (Example `\label{E:hor}`). -/
theorem isELEP_horDiagELEP (n : ℕ) : IsELEP (horDiagELEP n) :=
  ⟨isParallelogram_horDiagELEP n, isEisensteinLatticePolygon_horDiagELEP n,
    isEquable_horDiagELEP n⟩

/-- For every `n : ℕ`, `horDiagELEP n` has a horizontal diagonal. -/
theorem hasHorizontalDiag_horDiagELEP (n : ℕ) : HasHorizontalDiag (horDiagELEP n) :=
  Or.inl (by simp)

/-- For every `n : ℕ`, `horDiagELEP n` has side lengths
`(2 * qHor n * √3, 2 * qHor (n + 1) * √3)`. -/
theorem hasSideLengths_horDiagELEP (n : ℕ) :
    HasSideLengths (horDiagELEP n) (2 * (qHor n).natAbs) (2 * (qHor (n + 1)).natAbs) := by
  rw [hasSideLengths_iff]
  left
  exact ⟨by simpa using horDiagELEP_edgeLength_zero n,
    by simpa using horDiagELEP_edgeLength_one n⟩

/-- For every `n : ℕ`, `horDiagELEP (n + 1)` has side lengths
`(2 * (2 * uHor (n + 1) - uHor n) * √3, 2 * (2 * uHor (n + 2) - uHor (n + 1)) * √3)`. -/
theorem hasSideLengths_horDiagELEP_succ (n : ℕ) :
    HasSideLengths (horDiagELEP (n + 1))
      (2 * (2 * uHor (n + 1) - uHor n).natAbs)
      (2 * (2 * uHor (n + 2) - uHor (n + 1)).natAbs) := by
  have h1 : qHor (n + 1) = 2 * uHor (n + 1) - uHor n := qHor_succ_eq n
  have h2 : qHor (n + 2) = 2 * uHor (n + 2) - uHor (n + 1) := qHor_succ_eq (n + 1)
  simpa only [h1, h2] using hasSideLengths_horDiagELEP (n + 1)

/-- For `n = 0`, `horDiagELEP 0` equals `rootELEP`. -/
theorem horDiagELEP_zero_eq_rootELEP : horDiagELEP 0 = rootELEP := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [horDiagELEP, rootELEP_zero, rootELEP_one, rootELEP_two, rootELEP_three]

/-- For every `n : ℕ`, the horizontal diagonal `(0, 2)` of `horDiagELEP n` is strictly shorter
than its other diagonal `(1, 3)`. -/
theorem horDiagELEP_diagLengths (n : ℕ) :
    dist (horDiagELEP n 0) (horDiagELEP n 2) = shortDiagLength (horDiagELEP n) ∧
      shortDiagLength (horDiagELEP n) < longDiagLength (horDiagELEP n) := by
  have hlt_sq : dist (horDiagELEP n 0) (horDiagELEP n 2) ^ 2 <
      dist (horDiagELEP n 1) (horDiagELEP n 3) ^ 2 := by
    have hd02 : dist (horDiagELEP n 0) (horDiagELEP n 2) ^ 2 =
        36 * ((uHor (n + 1) : ℝ) - (uHor n : ℝ)) ^ 2 := by
      rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [horDiagELEP_zero, horDiagELEP_two]; ring
    have hd13 : dist (horDiagELEP n 1) (horDiagELEP n 3) ^ 2 =
        36 * ((uHor (n + 1) : ℝ) + (uHor n : ℝ)) ^ 2 + 48 := by
      rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [horDiagELEP_one, horDiagELEP_three]
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      linear_combination 16 * h3
    have hu0 : (0 : ℝ) ≤ (uHor n : ℝ) := Int.cast_nonneg (uHor_nonneg n)
    have hu1 : (0 : ℝ) < (uHor (n + 1) : ℝ) := Int.cast_pos.mpr (uHor_pos (Nat.succ_pos n))
    rw [hd02, hd13]
    nlinarith
  have hlt : dist (horDiagELEP n 0) (horDiagELEP n 2) <
      dist (horDiagELEP n 1) (horDiagELEP n 3) := by
    by_contra hge
    push Not at hge
    have : dist (horDiagELEP n 1) (horDiagELEP n 3) ^ 2 ≤
        dist (horDiagELEP n 0) (horDiagELEP n 2) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg hge 2
    linarith
  rw [shortDiagLength_def, longDiagLength_def, min_eq_left hlt.le, max_eq_right hlt.le]
  exact ⟨rfl, hlt⟩

/-- Verification of Table `\label{T:hd}` rows `n = 0, 1, 2` for `(q_n, u_n)`, side-length
parameters `(a_n, b_n)`, Eisenstein vertices `(A_n, B_n)`, and `(s_n, t_n)`. -/
theorem table_hd_rows :
    (qHor 0 = 1 ∧ uHor 0 = 0 ∧
      HasSideLengths (horDiagELEP 0) 2 4 ∧
      planeToComplexL2 (horDiagELEP 0 1) = EisensteinInt.toComplex ⟨-2, -4⟩ ∧
      planeToComplexL2 (horDiagELEP 0 2) = EisensteinInt.toComplex 6 ∧
      (1 : ℤ) ^ 2 + 3 * (1 : ℤ) ^ 2 + 2 * (qHor 0) ^ 2 = 6 * 1 * 1 * qHor 0) ∧
    (qHor 1 = 2 ∧ uHor 1 = 1 ∧
      HasSideLengths (horDiagELEP 1) 4 14 ∧
      planeToComplexL2 (horDiagELEP 1 1) = EisensteinInt.toComplex ⟨-8, -4⟩ ∧
      planeToComplexL2 (horDiagELEP 1 2) = EisensteinInt.toComplex 18 ∧
      (1 : ℤ) ^ 2 + 3 * (3 : ℤ) ^ 2 + 2 * (qHor 1) ^ 2 = 6 * 1 * 3 * qHor 1) ∧
    (qHor 2 = 7 ∧ uHor 2 = 4 ∧
      HasSideLengths (horDiagELEP 2) 14 52 ∧
      planeToComplexL2 (horDiagELEP 2 1) = EisensteinInt.toComplex ⟨-26, -4⟩ ∧
      planeToComplexL2 (horDiagELEP 2 2) = EisensteinInt.toComplex 66 ∧
      (1 : ℤ) ^ 2 + 3 * (11 : ℤ) ^ 2 + 2 * (qHor 2) ^ 2 = 6 * 1 * 11 * qHor 2) := by
  have hu2 : uHor 2 = 4 := rfl
  have hu3 : uHor 3 = 15 := rfl
  have hq2 : qHor 2 = 7 := rfl
  have hq3 : qHor 3 = 26 := rfl
  have hnat_toC : ∀ k : ℕ, EisensteinInt.toComplex (k : EisensteinInt) = (k : ℂ) :=
    fun k ↦ map_natCast EisensteinInt.toComplex k
  refine ⟨⟨rfl, rfl, ?_, ?_, ?_, by norm_num⟩,
    ⟨rfl, rfl, ?_, ?_, ?_, by norm_num⟩,
    ⟨hq2, hu2, ?_, ?_, ?_, by simp [hq2]⟩⟩
  · simpa using hasSideLengths_horDiagELEP 0
  · apply Complex.ext <;> simp <;> ring
  · change planeToComplexL2 (horDiagELEP 0 2) = EisensteinInt.toComplex ((6 : ℕ) : EisensteinInt)
    rw [hnat_toC]; apply Complex.ext <;> simp
  · simpa [hq2] using hasSideLengths_horDiagELEP 1
  · apply Complex.ext <;> simp <;> ring
  · change planeToComplexL2 (horDiagELEP 1 2) = EisensteinInt.toComplex ((18 : ℕ) : EisensteinInt)
    rw [hnat_toC]; apply Complex.ext <;> simp [hu2]; ring
  · simpa [hq2, hq3] using hasSideLengths_horDiagELEP 2
  · apply Complex.ext <;> simp [hu2] <;> ring
  · change planeToComplexL2 (horDiagELEP 2 2) = EisensteinInt.toComplex ((66 : ℕ) : EisensteinInt)
    rw [hnat_toC]; apply Complex.ext <;> simp [hu2, hu3]; ring

end HorizontalDiagFamily

/-! ### Classification Theorem `\label{T:hor}` -/

section HorizontalDiagClassification

private noncomputable def reflectX :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := !₂[v 0, -v 1]
  invFun v := !₂[v 0, -v 1]
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp
  map_add' u v := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c v := by ext i; fin_cases i <;> simp
  norm_map' v := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two])

private noncomputable def reflectY :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := !₂[-v 0, v 1]
  invFun v := !₂[-v 0, v 1]
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp
  map_add' u v := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c v := by ext i; fin_cases i <;> simp
  norm_map' v := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two])

private lemma reflectX_apply_zero (v : EuclideanSpace ℝ (Fin 2)) : reflectX v 0 = v 0 := rfl

private lemma reflectX_apply_one (v : EuclideanSpace ℝ (Fin 2)) : reflectX v 1 = -v 1 := rfl

private lemma reflectY_apply_zero (v : EuclideanSpace ℝ (Fin 2)) : reflectY v 0 = -v 0 := rfl

private lemma reflectY_apply_one (v : EuclideanSpace ℝ (Fin 2)) : reflectY v 1 = v 1 := rfl

private lemma coord_eq_of_toComplex_eq {v : EuclideanSpace ℝ (Fin 2)} {w : EisensteinInt}
    (hw : EisensteinInt.toComplex w = planeToComplexL2 v) :
    v 0 = (w.re : ℝ) - (w.im : ℝ) / 2 ∧ v 1 = (w.im : ℝ) * Real.sqrt 3 / 2 := by
  have hre : v 0 = (EisensteinInt.toComplex w).re := by rw [← planeToComplexL2_re, hw]
  have him : v 1 = (EisensteinInt.toComplex w).im := by rw [← planeToComplexL2_im, hw]
  rw [hre, him, EisensteinInt.toComplex_re, EisensteinInt.toComplex_im]
  exact ⟨rfl, rfl⟩

private lemma isELEP_map_reflectX {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (h : IsELEP poly) : IsELEP (poly.map reflectX.toAffineIsometryEquiv) := by
  rw [isELEP_iff]
  refine ⟨(isParallelogram_map_affineIsometryEquiv_iff _ _).mpr h.isParallelogram,
    isEisensteinLatticePolygon_iff.mpr fun i ↦ ?_,
    (isEquable_map_affineIsometryEquiv_iff _ _).mpr h.isEquable⟩
  obtain ⟨w, hw⟩ := isEisensteinLatticePolygon_iff.mp h.isEisensteinLatticePolygon i
  obtain ⟨hv0, hv1⟩ := coord_eq_of_toComplex_eq hw
  refine ⟨star w, ?_⟩
  apply Complex.ext
  · simp [reflectX_apply_zero, hv0]
  · simp [reflectX_apply_one, hv1]

private lemma isELEP_map_reflectY {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (h : IsELEP poly) : IsELEP (poly.map reflectY.toAffineIsometryEquiv) := by
  rw [isELEP_iff]
  refine ⟨(isParallelogram_map_affineIsometryEquiv_iff _ _).mpr h.isParallelogram,
    isEisensteinLatticePolygon_iff.mpr fun i ↦ ?_,
    (isEquable_map_affineIsometryEquiv_iff _ _).mpr h.isEquable⟩
  obtain ⟨w, hw⟩ := isEisensteinLatticePolygon_iff.mp h.isEisensteinLatticePolygon i
  obtain ⟨hv0, hv1⟩ := coord_eq_of_toComplex_eq hw
  refine ⟨-star w, ?_⟩
  apply Complex.ext
  · simp [reflectY_apply_zero, hv0]
  · simp [reflectY_apply_one, hv1]

private lemma isELEP_map_translate_origin {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (h : IsELEP poly) :
    IsELEP (poly.map (AffineIsometryEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin 2)) (-poly 0))) := by
  let f := AffineIsometryEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin 2)) (-poly 0)
  rw [isELEP_iff]
  refine ⟨(isParallelogram_map_affineIsometryEquiv_iff _ _).mpr h.isParallelogram,
    isEisensteinLatticePolygon_iff.mpr fun i ↦ ?_,
    (isEquable_map_affineIsometryEquiv_iff _ _).mpr h.isEquable⟩
  obtain ⟨w₀, hw₀⟩ := isEisensteinLatticePolygon_iff.mp h.isEisensteinLatticePolygon 0
  obtain ⟨wᵢ, hwᵢ⟩ := isEisensteinLatticePolygon_iff.mp h.isEisensteinLatticePolygon i
  refine ⟨wᵢ - w₀, ?_⟩
  have hf_apply : f (poly i) = poly i - poly 0 := by
    change -poly 0 +ᵥ poly i = poly i - poly 0
    rw [vadd_eq_add, add_comm, sub_eq_add_neg]
  rw [map_apply, hf_apply, planeToComplexL2.map_sub, ← hw₀, ← hwᵢ, map_sub]

private lemma isCongruent_map_affineIsometryEquiv
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4)
    (f : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    IsCongruent poly (poly.map f) :=
  ⟨f, equivalence_isDihedralRelabel.refl (poly.map f)⟩

private lemma isCongruent_reverse (poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4) :
    IsCongruent poly poly.reverse :=
  ⟨AffineIsometryEquiv.refl ℝ _, ⟨0, Or.inr (by ext i; simp)⟩⟩

private lemma isCongruent_rotate_self (poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4) :
    IsCongruent poly poly.rotate :=
  ⟨AffineIsometryEquiv.refl ℝ _, ⟨1, Or.inl (by ext i; simp [rotate_apply])⟩⟩

private lemma normalize_horizontalDiag_step1
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (hELEP : IsELEP poly) (hHor : HasHorizontalDiag poly) :
    ∃ p : Polygon (EuclideanSpace ℝ (Fin 2)) 4,
      IsCongruent poly p ∧ IsELEP p ∧
      (p 2 - p 0) 1 = 0 ∧ p.edgeLength 0 < p.edgeLength 1 := by
  have h02 : ∃ q : Polygon (EuclideanSpace ℝ (Fin 2)) 4,
      IsCongruent poly q ∧ IsELEP q ∧ (q 2 - q 0) 1 = 0 := by
    rcases hHor with h | h
    · exact ⟨poly, equivalence_isCongruent.refl poly, hELEP, h⟩
    · refine ⟨poly.rotate, isCongruent_rotate_self poly,
        (isELEP_rotate_iff poly).mpr hELEP, ?_⟩
      simpa only [rotate_apply, finRotate_apply, Fin.reduceAdd] using h
  obtain ⟨q, hcong_q, hELEP_q, hq02⟩ := h02
  have hne : q.edgeLength 0 ≠ q.edgeLength 1 := no_eisenstein_rhombus hELEP_q
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨q, hcong_q, hELEP_q, hq02, hlt⟩
  · refine ⟨q.reverse, equivalence_isCongruent.trans hcong_q (isCongruent_reverse q),
      (isELEP_reverse_iff q).mpr hELEP_q, ?_, ?_⟩
    · simpa [reverse_apply, show (-2 : Fin 4) = 2 by decide] using hq02
    · have hr0 : q.reverse.edgeLength 0 = q.edgeLength 1 := by
        rw [q.edgeLength_reverse 0, show -finRotate 4 0 = 3 by decide,
          ← hELEP_q.isParallelogram.edgeLength_one_eq_three]
      have hr1 : q.reverse.edgeLength 1 = q.edgeLength 0 := by
        rw [q.edgeLength_reverse 1, show -finRotate 4 1 = 2 by decide,
          ← hELEP_q.isParallelogram.edgeLength_zero_eq_two]
      rw [hr0, hr1]
      exact hgt

private lemma normalize_horizontalDiag_full
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (hELEP : IsELEP poly) (hHor : HasHorizontalDiag poly) :
    ∃ p : Polygon (EuclideanSpace ℝ (Fin 2)) 4,
      IsCongruent poly p ∧ IsELEP p ∧
      p 0 = !₂[0, 0] ∧ (p 2) 1 = 0 ∧ 0 < (p 2) 0 ∧
      (p 1) 1 < 0 ∧ p.edgeLength 0 < p.edgeLength 1 := by
  obtain ⟨p₁, hc₁, hE₁, h02₁, hlt₁⟩ := normalize_horizontalDiag_step1 hELEP hHor
  let f₀ := AffineIsometryEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin 2)) (-p₁ 0)
  let p₂ := p₁.map f₀
  have hc₂ : IsCongruent poly p₂ :=
    equivalence_isCongruent.trans hc₁ (isCongruent_map_affineIsometryEquiv p₁ f₀)
  have hE₂ : IsELEP p₂ := isELEP_map_translate_origin hE₁
  have hp₂0 : p₂ 0 = !₂[0, 0] := by
    ext j; fin_cases j <;> simp [p₂, f₀, vadd_eq_add]
  have hp₂2_y : (p₂ 2) 1 = 0 := by
    have : (p₂ 2) 1 = (p₁ 2 - p₁ 0) 1 := by
      simp [p₂, f₀, vadd_eq_add, add_comm, sub_eq_add_neg]
    rw [this, h02₁]
  have hp₂_lt : p₂.edgeLength 0 < p₂.edgeLength 1 := by
    simpa [p₂, edgeLength_def] using hlt₁
  have hp₂2_ne : (p₂ 2) 0 ≠ 0 := by
    intro hx0
    have h20 : p₂ 2 = p₂ 0 := by
      ext j; fin_cases j <;> simp [hp₂0, hx0, hp₂2_y]
    have hzero : p₂.edgeVec 0 + p₂.edgeVec 1 = 0 := by
      rw [edgeVec_def, edgeVec_def]; simp only [finRotate_apply, Fin.reduceAdd]
      rw [add_comm, vsub_add_vsub_cancel, h20, vsub_self]
    exact hE₂.isParallelogram.areaForm_ne_zero (by
      rw [eq_neg_of_add_eq_zero_right hzero, map_neg,
        stdPlaneOrientation.areaForm_apply_self, neg_zero])
  have ex_pos_x : ∃ p₃ : Polygon (EuclideanSpace ℝ (Fin 2)) 4,
      IsCongruent poly p₃ ∧ IsELEP p₃ ∧
      p₃ 0 = !₂[0, 0] ∧ (p₃ 2) 1 = 0 ∧ 0 < (p₃ 2) 0 ∧ p₃.edgeLength 0 < p₃.edgeLength 1 := by
    rcases lt_or_gt_of_ne hp₂2_ne with hx_neg | hx_pos
    · let fy := reflectY.toAffineIsometryEquiv
      refine ⟨p₂.map fy,
        equivalence_isCongruent.trans hc₂ (isCongruent_map_affineIsometryEquiv p₂ fy),
        isELEP_map_reflectY hE₂, ?_, ?_, ?_, ?_⟩
      · ext j; fin_cases j <;> simp [fy, hp₂0, reflectY_apply_zero, reflectY_apply_one]
      · simp [fy, reflectY_apply_one, hp₂2_y]
      · simp [fy, reflectY_apply_zero]; linarith
      · simpa [fy, edgeLength_def] using hp₂_lt
    · exact ⟨p₂, hc₂, hE₂, hp₂0, hp₂2_y, hx_pos, hp₂_lt⟩
  obtain ⟨p₃, hc₃, hE₃, hp₃0, hp₃2_y, hp₃2_x, hp₃_lt⟩ := ex_pos_x
  have hp₃1_ne : (p₃ 1) 1 ≠ 0 := by
    have hne := not_hasHorizontalSide_of_isELEP hE₃ 0
    have he0 : (p₃.edgeVec 0) 1 = (p₃ 1) 1 := by
      simp [edgeVec_def, finRotate_apply, hp₃0]
    rwa [← he0]
  rcases lt_or_gt_of_ne hp₃1_ne with hy_neg | hy_pos
  · exact ⟨p₃, hc₃, hE₃, hp₃0, hp₃2_y, hp₃2_x, hy_neg, hp₃_lt⟩
  · let fx := reflectX.toAffineIsometryEquiv
    refine ⟨p₃.map fx,
      equivalence_isCongruent.trans hc₃ (isCongruent_map_affineIsometryEquiv p₃ fx),
      isELEP_map_reflectX hE₃, ?_, ?_, ?_, ?_, ?_⟩
    · ext j; fin_cases j <;> simp [fx, hp₃0, reflectX_apply_zero, reflectX_apply_one]
    · simp [fx, reflectX_apply_one, hp₃2_y]
    · simp [fx, reflectX_apply_zero, hp₃2_x]
    · simp [fx, reflectX_apply_one]; linarith
    · simpa [fx, edgeLength_def] using hp₃_lt

private lemma horDiag_s_eq_one
    {p : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (hE : IsELEP p) {a b q r s t : ℕ}
    (hs : HasSideLengths p a b) (ha_eq : a = 2 * q) (hb_eq : b = 2 * r)
    (hs0 : 0 < s) (ht0 : 0 < t)
    (heq_r2 : (s : ℤ) ^ 2 + 3 * (t : ℤ) ^ 2 + 2 * (q : ℤ) ^ 2 =
      6 * (s : ℤ) * (t : ℤ) * (q : ℤ))
    (hr_eq : (r : ℤ) = 3 * (s : ℤ) * (t : ℤ) - (q : ℤ))
    (halt0_val : diagAltitude p 0 = 2 * Real.sqrt 3) : s = 1 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs1 : (1 : ℝ) ≤ (s : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ s := by exact_mod_cast hs0
    nlinarith
  have ht1 : (1 : ℝ) ≤ (t : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ t := by exact_mod_cast ht0
    nlinarith
  obtain ⟨_, ⟨_, hlong_hi⟩⟩ := altitudes_bounds_of_isELEP hE
  have hlong_eq : longAltitude p = 2 * Real.sqrt 3 := by
    have hle : diagAltitude p 0 ≤ longAltitude p := by
      rw [longAltitude_def]; exact le_max_left _ _
    linarith
  have hlong_sq : longAltitude p ^ 2 = 12 := by
    rw [hlong_eq, mul_pow, h3]; ring
  have hadd_nat : a + b = 6 * s * t := ab_add_eq_of_mem_mathcalT ha_eq hb_eq hr_eq
  have hadd_ab : (a : ℝ) + b = 6 * (s : ℝ) * t := by exact_mod_cast hadd_nat
  have hds_sq := shortDiagLength_sq_eq_of_st hE hs ha_eq hb_eq heq_r2 hr_eq
  have hnum : (2 * Real.sqrt 3 * ((a : ℝ) + b)) ^ 2 =
      12 * (36 * (s : ℝ) ^ 2 * t ^ 2) := by
    rw [mul_pow, mul_pow, h3, hadd_ab]; ring
  have hform : (12 : ℝ) = (36 * (s : ℝ) ^ 2 * t ^ 2) /
      (9 * (s : ℝ) ^ 2 * t ^ 2 - 2 * max ((s : ℝ) ^ 2) (3 * t ^ 2)) := by
    rw [← hlong_sq, longAltitude_eq_of_isELEP hE hs, div_pow, hnum, hds_sq,
      mul_div_mul_left _ _ (by norm_num)]
  rcases le_total ((s : ℝ) ^ 2) (3 * (t : ℝ) ^ 2) with hle | hge
  · rw [max_eq_right hle] at hform
    have hden_pos : 0 < 9 * (s : ℝ) ^ 2 * t ^ 2 - 2 * (3 * t ^ 2) := by nlinarith
    have hcleared : 12 * (9 * (s : ℝ) ^ 2 * t ^ 2 - 2 * (3 * t ^ 2)) =
        36 * (s : ℝ) ^ 2 * t ^ 2 := by
      have := (eq_div_iff hden_pos.ne').mp hform
      linarith
    have hs2_one : (s : ℝ) ^ 2 = 1 := by
      have hfac : 72 * (t : ℝ) ^ 2 * ((s : ℝ) ^ 2 - 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h72 | hs1'
      · have : (0 : ℝ) < 72 * (t : ℝ) ^ 2 := by positivity
        linarith
      · linarith
    have hs2_nat : s ^ 2 = 1 := by exact_mod_cast hs2_one
    nlinarith
  · exfalso
    rw [max_eq_left hge] at hform
    have hden_pos : 0 < 9 * (s : ℝ) ^ 2 * t ^ 2 - 2 * (s : ℝ) ^ 2 := by nlinarith
    have hcleared : 12 * (9 * (s : ℝ) ^ 2 * t ^ 2 - 2 * (s : ℝ) ^ 2) =
        36 * (s : ℝ) ^ 2 * t ^ 2 := by
      have := (eq_div_iff hden_pos.ne').mp hform
      linarith
    have : 72 * (s : ℝ) ^ 2 * (t : ℝ) ^ 2 = 24 * (s : ℝ) ^ 2 := by linarith
    nlinarith

private lemma horDiag_y_eq_four
    {p : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (hE : IsELEP p) (hp0 : p 0 = !₂[0, 0])
    (hp2_y : (p 2) 1 = 0) (hp2_x : 0 < (p 2) 0)
    (hp1_y : (p 1) 1 < 0) (hlt_edges : p.edgeLength 0 < p.edgeLength 1) :
    ∃ (x z : ℤ) (a b : ℕ),
      (a, b) ∈ mathcalT ∧ HasSideLengths p a b ∧
      p.edgeLength 0 = (a : ℝ) * Real.sqrt 3 ∧
      p.edgeLength 1 = (b : ℝ) * Real.sqrt 3 ∧
      p 1 = !₂[(x : ℝ) + 2, -2 * Real.sqrt 3] ∧
      p 2 = !₂[(z : ℝ), 0] ∧ 0 < z ∧
      3 * (a : ℤ) ^ 2 = x ^ 2 + 4 * x + 16 ∧
      stdPlaneOrientation.areaForm (p.edgeVec 0) (p.edgeVec 1) =
        (z : ℝ) * (2 * Real.sqrt 3) ∧
      diagAltitude p 0 = 2 * Real.sqrt 3 := by
  obtain ⟨w₁, hw₁⟩ := isEisensteinLatticePolygon_iff.mp hE.isEisensteinLatticePolygon 1
  obtain ⟨w₂, hw₂⟩ := isEisensteinLatticePolygon_iff.mp hE.isEisensteinLatticePolygon 2
  obtain ⟨hp1_0, hp1_1⟩ := coord_eq_of_toComplex_eq hw₁
  obtain ⟨hp2_0, hp2_1⟩ := coord_eq_of_toComplex_eq hw₂
  let x : ℤ := w₁.re
  let y : ℤ := -w₁.im
  let z : ℤ := w₂.re
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hp1_coords : p 1 = !₂[(x : ℝ) + (y : ℝ) / 2, -(y : ℝ) * Real.sqrt 3 / 2] := by
    ext j
    fin_cases j
    · simp only [x, y]; push_cast; linarith [hp1_0]
    · simp only [y]; push_cast; linarith [hp1_1]
  have hy_pos : 0 < y := by
    rw [hp1_coords] at hp1_y; simp at hp1_y
    exact Int.cast_pos.mp (by nlinarith : (0 : ℝ) < (y : ℝ))
  have hw₂_im : w₂.im = 0 := by
    have himR : (w₂.im : ℝ) * Real.sqrt 3 / 2 = 0 := by linarith [hp2_1, hp2_y]
    have hwR : (w₂.im : ℝ) = 0 :=
      (mul_eq_zero.mp (by linarith : (w₂.im : ℝ) * Real.sqrt 3 = 0)).resolve_right hs3.ne'
    exact Int.cast_injective (hwR.trans Int.cast_zero.symm)
  have hp2_coords : p 2 = !₂[(z : ℝ), 0] := by
    ext j; fin_cases j
    · simp [z, hp2_0, hw₂_im]
    · simpa using hp2_y
  have hz_pos : 0 < z := by
    rw [hp2_coords] at hp2_x
    simp only [Matrix.cons_val_zero] at hp2_x
    exact Int.cast_pos.mp hp2_x
  obtain ⟨a, b, hab_mem, hs⟩ := exists_sideLengths_mem_mathcalT_of_isELEP hE
  obtain ⟨_, hab_lt, _⟩ := (mem_mathcalT_iff).mp hab_mem
  have hab_ltR : (a : ℝ) * Real.sqrt 3 < (b : ℝ) * Real.sqrt 3 :=
    mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hab_lt) hs3
  have he0 : p.edgeLength 0 = (a : ℝ) * Real.sqrt 3 := by
    rcases hasSideLengths_iff.mp hs with ⟨h0, _⟩ | ⟨h0, h1⟩ <;> [exact h0; linarith]
  have he1 : p.edgeLength 1 = (b : ℝ) * Real.sqrt 3 := by
    rcases hasSideLengths_iff.mp hs with ⟨_, h1⟩ | ⟨h0, _⟩ <;> [exact h1; linarith]
  have hOA : 3 * (a : ℤ) ^ 2 = x ^ 2 + x * y + y ^ 2 := by
    have hR : 3 * (a : ℝ) ^ 2 = (x : ℝ) ^ 2 + (x : ℝ) * (y : ℝ) + (y : ℝ) ^ 2 := by
      have hsq1 : p.edgeLength 0 ^ 2 = 3 * (a : ℝ) ^ 2 := by rw [he0, mul_pow, h3]; ring
      have hsq2 : p.edgeLength 0 ^ 2 =
          (x : ℝ) ^ 2 + (x : ℝ) * (y : ℝ) + (y : ℝ) ^ 2 := by
        rw [edgeLength_def, show finRotate 4 0 = 1 by decide, dist_eq_norm,
          EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hp0, hp1_coords]
        simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination ((y : ℝ) ^ 2 / 4) * h3
      linarith
    exact_mod_cast hR
  have harea_p :
      stdPlaneOrientation.areaForm (p.edgeVec 0) (p.edgeVec 1) =
        (z : ℝ) * ((y : ℝ) * Real.sqrt 3 / 2) := by
    simp only [edgeVec_def, finRotate_apply, Fin.reduceAdd, vsub_eq_sub,
      stdPlaneOrientation_areaForm_apply, PiLp.sub_apply, hp0, hp1_coords, hp2_coords,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have halt0 : diagAltitude p 0 = (y : ℝ) * Real.sqrt 3 / 2 := by
    rw [hE.isParallelogram.diagAltitude_zero,
      hE.isParallelogram.measureReal_enclosedRegion_eq_abs_areaForm, harea_p]
    have hyR : (0 : ℝ) < (y : ℝ) := Int.cast_pos.mpr hy_pos
    have hzR : (0 : ℝ) < (z : ℝ) := Int.cast_pos.mpr hz_pos
    rw [abs_of_pos (by positivity)]
    have hd02 : dist (p 0) (p 2) = (z : ℝ) := by
      have hsq : dist (p 0) (p 2) ^ 2 = (z : ℝ) ^ 2 := by
        rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hp0, hp2_coords]; simp
      exact (sq_eq_sq₀ dist_nonneg hzR.le).mp hsq
    rw [hd02]; field_simp
  obtain ⟨⟨hshort_lo, _⟩, ⟨_, hlong_hi⟩⟩ := altitudes_bounds_of_isELEP hE
  have halt_lo : 2 < (y : ℝ) * Real.sqrt 3 / 2 :=
    lt_of_lt_of_le hshort_lo (halt0 ▸ (shortAltitude_def p ▸ min_le_left _ _))
  have halt_hi : (y : ℝ) * Real.sqrt 3 / 2 ≤ 2 * Real.sqrt 3 :=
    le_trans (halt0 ▸ (longAltitude_def p ▸ le_max_left _ _)) hlong_hi
  have hy_le4 : y ≤ 4 := Int.cast_le.mp (by nlinarith : (y : ℝ) ≤ 4)
  have hy_ge3 : 3 ≤ y := by
    have hsq : (16 : ℝ) < 3 * (y : ℝ) ^ 2 := by
      have : (2 : ℝ) ^ 2 < ((y : ℝ) * Real.sqrt 3 / 2) ^ 2 := by nlinarith
      linear_combination 4 * this + (y : ℝ) ^ 2 * h3
    have hsqZ : (16 : ℤ) < 3 * y ^ 2 := by exact_mod_cast hsq
    nlinarith
  have hy_four : y = 4 := by
    have hy_cases : y = 3 ∨ y = 4 := by omega
    rcases hy_cases with hy3 | hy4
    · exfalso; rw [hy3] at hOA
      obtain ⟨x', hx'⟩ := Int.prime_three.dvd_of_dvd_pow
        (⟨(a : ℤ) ^ 2 - x - 3, by linarith⟩ : (3 : ℤ) ∣ x ^ 2)
      have h3a2 : (3 : ℤ) ∣ (a : ℤ) ^ 2 := ⟨x' ^ 2 + x' + 1, by rw [hx'] at hOA; linarith⟩
      have h3a : (3 : ℤ) ∣ (a : ℤ) := Int.prime_three.dvd_of_dvd_pow h3a2
      exact not_three_dvd_mul_of_mem_mathcalT hab_mem
        (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mp h3a) b)
    · exact hy4
  have hp1_four : p 1 = !₂[(x : ℝ) + 2, -2 * Real.sqrt 3] := by
    rw [hp1_coords, hy_four]; push_cast; ext j; fin_cases j <;> simp <;> ring
  have hOA_four : 3 * (a : ℤ) ^ 2 = x ^ 2 + 4 * x + 16 := by
    rw [hy_four] at hOA; linear_combination hOA
  have harea_four : stdPlaneOrientation.areaForm (p.edgeVec 0) (p.edgeVec 1) =
      (z : ℝ) * (2 * Real.sqrt 3) := by
    rw [harea_p, hy_four]; push_cast; ring
  have halt0_four : diagAltitude p 0 = 2 * Real.sqrt 3 := by
    rw [halt0, hy_four]; push_cast; ring
  exact ⟨x, z, a, b, hab_mem, hs, he0, he1, hp1_four, hp2_coords, hz_pos,
    hOA_four, harea_four, halt0_four⟩

private lemma normalized_horDiag_params
    {p : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (hE : IsELEP p) (hp0 : p 0 = !₂[0, 0])
    (hp2_y : (p 2) 1 = 0) (hp2_x : 0 < (p 2) 0)
    (hp1_y : (p 1) 1 < 0) (hlt_edges : p.edgeLength 0 < p.edgeLength 1) :
    ∃ (n : ℕ) (x z : ℤ) (b : ℕ),
      p 1 = !₂[(x : ℝ) + 2, -2 * Real.sqrt 3] ∧
      p 2 = !₂[(z : ℝ), 0] ∧
      p.edgeLength 1 = (b : ℝ) * Real.sqrt 3 ∧
      (b : ℤ) = 6 * uHor n + 4 * qHor n ∧
      z = 6 * (uHor n + qHor n) ∧
      (x = 6 * uHor n - 2 ∨ x = -6 * uHor n - 2) := by
  obtain ⟨x, z, a, b, hab_mem, hs, he0, he1, hp1_four, hp2_coords, hz_pos,
    hOA, harea_p, halt0_val⟩ :=
    horDiag_y_eq_four hE hp0 hp2_y hp2_x hp1_y hlt_edges
  obtain ⟨q, r, ha_eq, hb_eq, hq0, hqr_lt, _, _, ⟨s, t⟩,
    ⟨hs0, ht0, _, _, _, heq_r2, _, hr_eq⟩, _⟩ :=
    existsUnique_st_of_mem_mathcalT hab_mem
  dsimp only at hs0 ht0 heq_r2 hr_eq
  have hs_one : s = 1 :=
    horDiag_s_eq_one hE hs ha_eq hb_eq hs0 ht0 heq_r2 hr_eq halt0_val
  subst hs_one
  let u : ℤ := (t : ℤ) - (q : ℤ)
  have hpell_u : (q : ℤ) ^ 2 - 3 * u ^ 2 = 1 := by
    dsimp [u]; push_cast at heq_r2; linear_combination -heq_r2
  have hu_nn : 0 ≤ u := by
    by_contra hlt
    have hqt : (q : ℤ) - (t : ℤ) ≥ 1 := by dsimp [u] at hlt; omega
    have hqrZ : (q : ℤ) < (r : ℤ) := Int.ofNat_lt.mpr hqr_lt
    have h3t2q : 3 * (t : ℤ) - 2 * (q : ℤ) ≥ 1 := by push_cast at hr_eq; omega
    have ht1 : (1 : ℤ) ≤ (t : ℤ) := Int.ofNat_lt.mpr ht0
    have hq1 : (1 : ℤ) ≤ (q : ℤ) := Int.ofNat_lt.mpr hq0
    push_cast at heq_r2
    nlinarith
  obtain ⟨n, hqn, hun⟩ := exists_uHor_qHor_of_pell hu_nn (Int.ofNat_lt.mpr hq0) hpell_u
  have ha_Z : (a : ℤ) = 2 * qHor n := by
    have : (a : ℤ) = 2 * (q : ℤ) := by exact_mod_cast ha_eq
    linarith
  have hb_Z : (b : ℤ) = 6 * uHor n + 4 * qHor n := by
    have hb2r : (b : ℤ) = 2 * (r : ℤ) := by exact_mod_cast hb_eq
    have ht_Z : (t : ℤ) = qHor n + uHor n := by dsimp [u] at hun; linarith
    push_cast at hr_eq
    linarith
  have hx_cases : x = 6 * uHor n - 2 ∨ x = -6 * uHor n - 2 := by
    have hx_sq : (x + 2) ^ 2 = (6 * uHor n) ^ 2 := by
      have hpell_n := qHor_sq_sub_three_mul_uHor_sq n
      linear_combination -hOA + 3 * (a + 2 * qHor n) * ha_Z + 12 * hpell_n
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx_sq with hpos | hneg
    · left; linarith
    · right; linarith
  have hz_eq : z = 6 * (uHor n + qHor n) := by
    have heq_area : 2 * (p.edgeLength 0 + p.edgeLength 1) =
        |stdPlaneOrientation.areaForm (p.edgeVec 0) (p.edgeVec 1)| :=
      (hE.isParallelogram.isEquable_iff_areaForm).mp hE.isEquable
    rw [he0, he1, harea_p] at heq_area
    have hzR : (0 : ℝ) < (z : ℝ) := Int.cast_pos.mpr hz_pos
    rw [abs_of_pos (by positivity)] at heq_area
    have hz_ab : (z : ℝ) = (a : ℝ) + (b : ℝ) := by
      have : 2 * (z : ℝ) * Real.sqrt 3 = 2 * ((a : ℝ) + (b : ℝ)) * Real.sqrt 3 := by
        linarith
      exact mul_right_cancel₀ (by positivity : 2 * Real.sqrt 3 ≠ 0) (by linear_combination this)
    have hz_abZ : z = (a : ℤ) + (b : ℤ) := by exact_mod_cast hz_ab
    linarith
  exact ⟨n, x, z, b, hp1_four, hp2_coords, he1, hb_Z, hz_eq, hx_cases⟩

private lemma eq_horDiagELEP_of_params
    {p : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (hE : IsELEP p) (hp0 : p 0 = !₂[0, 0])
    {n : ℕ} {x z : ℤ} {b : ℕ}
    (hp1 : p 1 = !₂[(x : ℝ) + 2, -2 * Real.sqrt 3])
    (hp2 : p 2 = !₂[(z : ℝ), 0])
    (he1 : p.edgeLength 1 = (b : ℝ) * Real.sqrt 3)
    (hb_Z : (b : ℤ) = 6 * uHor n + 4 * qHor n)
    (hz_eq : z = 6 * (uHor n + qHor n))
    (hx_cases : x = 6 * uHor n - 2 ∨ x = -6 * uHor n - 2) :
    p = horDiagELEP n := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hx_neg_case : x = -6 * uHor n - 2 := by
    rcases hx_cases with hx_pos_case | hx_neg_case
    · by_cases hu0 : uHor n = 0
      · linarith
      · exfalso
        have hp1_c : p 1 = !₂[6 * (uHor n : ℝ), -2 * Real.sqrt 3] := by
          rw [hp1, hx_pos_case]; push_cast; ext j; fin_cases j <;> simp
        have hp2_c : p 2 = !₂[6 * ((uHor n : ℝ) + (qHor n : ℝ)), 0] := by
          rw [hp2, hz_eq]; push_cast; rfl
        have hb_sq_R : p.edgeLength 1 ^ 2 = 3 * (6 * (uHor n : ℝ) + 4 * (qHor n : ℝ)) ^ 2 := by
          have hbR : (b : ℝ) = 6 * (uHor n : ℝ) + 4 * (qHor n : ℝ) := by exact_mod_cast hb_Z
          rw [he1, hbR, mul_pow, h3]; ring
        have he1_sq_R : p.edgeLength 1 ^ 2 = 36 * (qHor n : ℝ) ^ 2 + 12 := by
          rw [edgeLength_def, show finRotate 4 1 = 2 by decide, dist_eq_norm,
            EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hp1_c, hp2_c]
          simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
          linear_combination 4 * h3
        have hcontraZ : qHor n ^ 2 + 12 * qHor n * uHor n + 9 * uHor n ^ 2 = 1 := by
          have hR : (qHor n : ℝ) ^ 2 + 12 * (qHor n : ℝ) * (uHor n : ℝ) +
              9 * (uHor n : ℝ) ^ 2 = 1 := by
            linarith
          exact_mod_cast hR
        have hq_ge1 : 1 ≤ qHor n := qHor_pos n
        have hu_ge0 : 0 ≤ uHor n := uHor_nonneg n
        have hu_ge1 : 1 ≤ uHor n := by omega
        nlinarith
    · exact hx_neg_case
  have hqu : (uHor n : ℝ) + (qHor n : ℝ) = (uHor (n + 1) : ℝ) - (uHor n : ℝ) := by
    have : uHor n + qHor n = uHor (n + 1) - uHor n := by
      linarith [qHor_add_two_mul_uHor n]
    exact_mod_cast this
  have hp1_eq : p 1 = horDiagELEP n 1 := by
    rw [hp1, hx_neg_case, horDiagELEP_one]
    push_cast
    ext j; fin_cases j <;> simp
  have hp2_eq : p 2 = horDiagELEP n 2 := by
    rw [hp2, hz_eq, horDiagELEP_two]
    push_cast
    rw [hqu]
  have hp3_eq : p 3 = horDiagELEP n 3 := by
    have hp3_vec : p 3 = p 0 + (p 2 - p 1) := by
      have h3e := hE.isParallelogram.edgeVec_three
      simp only [edgeVec_def, finRotate_apply, Fin.reduceAdd, vsub_eq_sub] at h3e
      calc p 3 = p 0 - (p 0 - p 3) := by abel
        _ = p 0 + (p 2 - p 1) := by rw [h3e]; abel
    rw [hp3_vec, hp0, hp1_eq, hp2_eq]
    ext j; fin_cases j <;> simp [horDiagELEP_one, horDiagELEP_two, horDiagELEP_three]; ring
  refine Polygon.ext fun i ↦ ?_
  fin_cases i
  · exact hp0
  · exact hp1_eq
  · exact hp2_eq
  · exact hp3_eq

/-- **Theorem `\label{T:hor}`**: up to planar Euclidean congruence, the only ELEPs with a
horizontal diagonal are those of Example `\label{E:hor}` (`horDiagELEP n`). -/
theorem exists_isCongruent_horDiagELEP_of_hasHorizontalDiag
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (hELEP : IsELEP poly) (hHor : HasHorizontalDiag poly) :
    ∃ n : ℕ, IsCongruent poly (horDiagELEP n) := by
  obtain ⟨p, hcong_p, hE, hp0, hp2_y, hp2_x, hp1_y, hlt_edges⟩ :=
    normalize_horizontalDiag_full hELEP hHor
  obtain ⟨n, x, z, b, hp1, hp2, he1, hb_Z, hz_eq, hx_cases⟩ :=
    normalized_horDiag_params hE hp0 hp2_y hp2_x hp1_y hlt_edges
  have hp_eq : p = horDiagELEP n :=
    eq_horDiagELEP_of_params hE hp0 hp1 hp2 he1 hb_Z hz_eq hx_cases
  exact ⟨n, hp_eq ▸ hcong_p⟩

end HorizontalDiagClassification

/-! ### Nonexistence of Horizontal Long Diagonal (Corollary 2) and Sharpness (Remark 6) -/

section HorizontalLongDiagAndBounds

private lemma diag_zero_two_eq_shortDiag_of_hor
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (hELEP : IsELEP poly) (h02 : (poly 2 - poly 0) 1 = 0) :
    dist (poly 0) (poly 2) = shortDiagLength poly ∧
      shortDiagLength poly < longDiagLength poly := by
  obtain ⟨n, hcong⟩ := exists_isCongruent_horDiagELEP_of_hasHorizontalDiag hELEP (Or.inl h02)
  obtain ⟨_, hlt_n⟩ := horDiagELEP_diagLengths n
  have hlt : shortDiagLength poly < longDiagLength poly := by
    rwa [hcong.shortDiagLength_eq, hcong.longDiagLength_eq]
  obtain ⟨z₀, hz₀⟩ := isEisensteinLatticePolygon_iff.mp hELEP.isEisensteinLatticePolygon 0
  obtain ⟨z₁, hz₁⟩ := isEisensteinLatticePolygon_iff.mp hELEP.isEisensteinLatticePolygon 1
  let w : EisensteinInt := z₁ - z₀
  have hw_im : (poly 1 - poly 0) 1 = (w.im : ℝ) * Real.sqrt 3 / 2 := by
    have hsub : planeToComplexL2 (poly 1 - poly 0) = EisensteinInt.toComplex w := by
      rw [planeToComplexL2.map_sub, ← hz₀, ← hz₁, ← map_sub]
    have him := congrArg Complex.im hsub
    rw [planeToComplexL2_im, EisensteinInt.toComplex_im] at him
    exact him
  have halt0_eq : diagAltitude poly 0 = ((w.im.natAbs : ℝ) * Real.sqrt 3) / 2 := by
    rw [hELEP.isParallelogram.diagAltitude_zero,
      hELEP.isParallelogram.measureReal_enclosedRegion_eq_abs_areaForm]
    have h20 : poly 2 -ᵥ poly 0 = poly.edgeVec 0 + poly.edgeVec 1 := by
      rw [edgeVec_def, edgeVec_def]; simp only [finRotate_apply, Fin.reduceAdd]
      rw [add_comm, vsub_add_vsub_cancel]
    have h02' : (poly 2) 1 = (poly 0) 1 :=
      sub_eq_zero.mp (by simpa only [PiLp.sub_apply] using h02)
    have harea : stdPlaneOrientation.areaForm (poly.edgeVec 0) (poly.edgeVec 1) =
        -(((poly 2 - poly 0) 0) * ((poly 1 - poly 0) 1)) := by
      simp only [edgeVec_def, finRotate_apply, Fin.reduceAdd, vsub_eq_sub,
        stdPlaneOrientation_areaForm_apply, PiLp.sub_apply, h02']
      ring
    have hd02 : dist (poly 0) (poly 2) = |(poly 2 - poly 0) 0| := by
      rw [dist_comm, dist_eq_norm]
      have hsq : ‖poly 2 - poly 0‖ ^ 2 = |(poly 2 - poly 0) 0| ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, h02, sq_abs]
        simp
      exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hsq
    have hd02_ne : |(poly 2 - poly 0) 0| ≠ 0 := by
      rw [← hd02]
      exact (dist_pos.mpr fun h ↦ by
        have hzero : poly.edgeVec 0 + poly.edgeVec 1 = 0 := by
          rw [← h20, h, vsub_self]
        exact hELEP.isParallelogram.areaForm_ne_zero (by
          rw [eq_neg_of_add_eq_zero_right hzero, map_neg,
            stdPlaneOrientation.areaForm_apply_self, neg_zero])).ne'
    rw [harea, hd02, abs_neg, abs_mul, mul_div_cancel_left₀ _ hd02_ne, hw_im, abs_div, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < Real.sqrt 3),
      abs_of_pos (by norm_num : (0 : ℝ) < 2), ← Int.cast_abs, Int.abs_eq_natAbs,
      Int.cast_natCast]
  obtain ⟨⟨hshort_lo, hshort_hi⟩, _⟩ := altitudes_bounds_of_isELEP hELEP
  have hnot_short : diagAltitude poly 0 ≠ shortAltitude poly := by
    intro heq
    have hgt2 : 2 < ((w.im.natAbs : ℝ) * Real.sqrt 3) / 2 := by
      rw [← halt0_eq, heq]; exact hshort_lo
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
    have hge3 : 3 ≤ w.im.natAbs := by
      by_contra hlt3
      have hle2 : (w.im.natAbs : ℝ) ≤ 2 := by exact_mod_cast (by omega : w.im.natAbs ≤ 2)
      have hsq : ((w.im.natAbs : ℝ) * Real.sqrt 3 / 2) ^ 2 ≤ 3 := by
        have : (w.im.natAbs : ℝ) ^ 2 ≤ 4 := by nlinarith
        linear_combination (3 / 4 : ℝ) * this + ((w.im.natAbs : ℝ) ^ 2 / 4) * h3
      linarith [show (4 : ℝ) < ((w.im.natAbs : ℝ) * Real.sqrt 3 / 2) ^ 2 by nlinarith]
    have hge3R : (3 : ℝ) ≤ w.im.natAbs := Nat.cast_le.mpr hge3
    have hsq_lo : (6 / Real.sqrt 7) ^ 2 < ((w.im.natAbs : ℝ) * Real.sqrt 3 / 2) ^ 2 := by
      rw [div_pow, h7]
      have hsq_rhs : ((w.im.natAbs : ℝ) * Real.sqrt 3 / 2) ^ 2 =
          3 * (w.im.natAbs : ℝ) ^ 2 / 4 := by
        linear_combination ((w.im.natAbs : ℝ) ^ 2 / 4) * h3
      rw [hsq_rhs]
      nlinarith
    have : 6 / Real.sqrt 7 < shortAltitude poly := by
      rw [← heq, halt0_eq]
      by_contra hle
      push Not at hle
      have : ((w.im.natAbs : ℝ) * Real.sqrt 3 / 2) ^ 2 ≤ (6 / Real.sqrt 7) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hle 2
      linarith
    linarith
  have hd_le : dist (poly 0) (poly 2) ≤ dist (poly 1) (poly 3) := by
    by_contra hgt
    push Not at hgt
    have hlong : longDiagLength poly = dist (poly 0) (poly 2) := by
      rw [longDiagLength_def, max_eq_left hgt.le]
    have hshort_eq : shortAltitude poly = diagAltitude poly 0 := by
      rw [hELEP.isParallelogram.shortAltitude_eq_div_longDiag,
        hELEP.isParallelogram.diagAltitude_zero, hlong]
    exact hnot_short hshort_eq.symm
  have hlt' : dist (poly 0) (poly 2) < longDiagLength poly := by
    rwa [shortDiagLength_def, min_eq_left hd_le] at hlt
  rw [shortDiagLength_def, min_eq_left hd_le]
  exact ⟨rfl, hlt'⟩

/-- **Corollary 2**: no ELEP has a horizontal long diagonal; whichever diagonal of an ELEP is
horizontal must be strictly the shorter diagonal. -/
theorem not_exists_isELEP_horizontal_longDiag
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4} (hELEP : IsELEP poly) :
    ((poly 2 - poly 0) 1 = 0 →
      dist (poly 0) (poly 2) = shortDiagLength poly ∧
        shortDiagLength poly < longDiagLength poly) ∧
    ((poly 3 - poly 1) 1 = 0 →
      dist (poly 1) (poly 3) = shortDiagLength poly ∧
        shortDiagLength poly < longDiagLength poly) := by
  refine ⟨diag_zero_two_eq_shortDiag_of_hor hELEP, fun h13 ↦ ?_⟩
  have hrot02 : (poly.rotate 2 - poly.rotate 0) 1 = 0 := by
    simpa only [rotate_apply, finRotate_apply, Fin.reduceAdd] using h13
  obtain ⟨hd, hlt⟩ :=
    diag_zero_two_eq_shortDiag_of_hor ((isELEP_rotate_iff poly).mpr hELEP) hrot02
  have hshort_rot : shortDiagLength poly.rotate = shortDiagLength poly := by
    simp only [shortDiagLength_def, rotate_apply, finRotate_apply, Fin.reduceAdd, dist_comm]
    exact min_comm _ _
  have hlong_rot : longDiagLength poly.rotate = longDiagLength poly := by
    simp only [longDiagLength_def, rotate_apply, finRotate_apply, Fin.reduceAdd, dist_comm]
    exact max_comm _ _
  have hd_rot : dist (poly.rotate 0) (poly.rotate 2) = dist (poly 1) (poly 3) := by
    simp only [rotate_apply, finRotate_apply, Fin.reduceAdd]
  rw [hshort_rot, hd_rot] at hd
  rw [hshort_rot, hlong_rot] at hlt
  exact ⟨hd, hlt⟩

/-- **Remark 6**: the root ELEP `rootELEP` (`horDiagELEP 0`) attains both sharp upper altitude
bounds `shortAltitude rootELEP = 6 / Real.sqrt 7` and `longAltitude rootELEP = 2 * Real.sqrt 3`
of Theorem `\label{T:altbd}`. -/
theorem rootELEP_attains_altitude_bounds :
    shortAltitude rootELEP = 6 / Real.sqrt 7 ∧ longAltitude rootELEP = 2 * Real.sqrt 3 :=
  rootELEP_altitudes

/-- `horDiagELEP 0` attains both sharp upper altitude bounds of Theorem `\label{T:altbd}`. -/
theorem horDiagELEP_zero_altitudes :
    shortAltitude (horDiagELEP 0) = 6 / Real.sqrt 7 ∧
      longAltitude (horDiagELEP 0) = 2 * Real.sqrt 3 := by
  rw [horDiagELEP_zero_eq_rootELEP]
  exact rootELEP_attains_altitude_bounds

end HorizontalLongDiagAndBounds

end Papers.arxiv_2401_08827
