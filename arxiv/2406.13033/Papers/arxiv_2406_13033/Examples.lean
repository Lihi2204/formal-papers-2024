module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Petersen, Ibrahim Salama, "Arrival of
   information at a target set in a network", arXiv:2406.13033,
   https://arxiv.org/abs/2406.13033, DOI: https://doi.org/10.1007/s00605-025-02066-1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_13033.MatrixProducts
public import Papers.arxiv_2406_13033.SwitchReplace

/-!
# Matrix Examples, Stabilization Witnesses, and Matrix Products

Concrete transition-matrix examples, relation-round computations, exact height-degree checks,
joint intended-domain non-vacuity witnesses, and matrix-product computations from *Arrival of
information at a target set in a network* (`arXiv:2406.13033`, `Arrival2025_03_14.tex`) (see
`Papers.arxiv_2406_13033.Benchmarks` for Figure 1 and the $k < s_A$ sharpness family):

* Example 4.4 (Section 4): transition matrix `[110 | 001 | 100]` (`ex1Matrix`), explicit relation
  rounds $R_0, \dots, R_5$, exact relation degrees `0, 1, 2, 3, 4`, fairness for $k \ge 2, n \ge 4$
  and non-fairness for $n < 4$, plus joint intended-domain non-vacuity of Theorem 5.6
  (`thm_disc_intended_domain_nonvacuity`).
* Example 4.5 (Section 4): transition matrix `[1001 | 1000 | 0100 | 0010]` (`ex2Matrix`), explicit
  relation rounds $R_0, \dots, R_7$, exact relation degrees, fairness for $k \ge 2, n \ge 6$, and
  non-fairness for $n < 6$ (note: `erratum_ex2_r5_counterexample` also records that v1's printed
  $R_5 = [1450|1150|2250|3335]$ was fixed to `[1450|1150|2210|3331]` in `Arrival2025_03_14.tex`).
* Example 4.6 (Section 4): transition matrix `[0111 | 1000 | 0100 | 0010]` (`ex3Matrix`),
  stabilization of $R_n$ at Round 2 with zeros, non-fairness for all $k \ge 3$ and all $n$, and
  $1$-tree completeness/fairness at height `7` via $A^7 > 0$.
* Section 6 Matrix products: concrete dimensions and entries of `levelTransition` and `levelProd`
  on `SymbolicDynamics.FullShift.goldenMeanMarkovMatrix` (`[[1, 1], [1, 0]]`), verifying the
  concrete indexing and dimension witnesses (`erratum_sec6_matrix_products_index_witness`).

## Main declarations

* Example 4.4 & Theorem 5.6 non-vacuity:
  `Papers.arxiv_2406_13033.ex1Matrix`, `Papers.arxiv_2406_13033.ex1R4Matrix`,
  `Papers.arxiv_2406_13033.relMatrix_ex1Matrix_four`,
  `Papers.arxiv_2406_13033.ex1Matrix_isFair`, `Papers.arxiv_2406_13033.ex1Matrix_not_isFair`,
  `Papers.arxiv_2406_13033.ex1Matrix_hasDegree_of_ne`,
  `Papers.arxiv_2406_13033.thm_disc_intended_domain_nonvacuity`.
* Example 4.5:
  `Papers.arxiv_2406_13033.ex2Matrix`, `Papers.arxiv_2406_13033.ex2R5Matrix`,
  `Papers.arxiv_2406_13033.erratumEx2R5Matrix`, `Papers.arxiv_2406_13033.ex2R6Matrix`,
  `Papers.arxiv_2406_13033.erratum_ex2_r5_counterexample`,
  `Papers.arxiv_2406_13033.ex2Matrix_hasDegree_of_ne`,
  `Papers.arxiv_2406_13033.ex2Matrix_isFair`, `Papers.arxiv_2406_13033.ex2Matrix_not_isFair`.
* Example 4.6:
  `Papers.arxiv_2406_13033.ex3Matrix`, `Papers.arxiv_2406_13033.ex3R2Matrix`,
  `Papers.arxiv_2406_13033.ex3Matrix_not_isEventuallyFair`,
  `Papers.arxiv_2406_13033.ex3Matrix_isComplete_one_seven`.
* Section 6 Matrix products:
  `Papers.arxiv_2406_13033.levelTransition_goldenMean_zero`,
  `Papers.arxiv_2406_13033.erratum_sec6_matrix_products_index_witness`.

## Source correspondence

* `Arrival2025_03_14.tex`:
  - Example 4.4: `ex1Matrix`, `ex1R4Matrix`, `relMatrix_ex1Matrix_four`,
    `relMatrix_ex1Matrix_of_ge_four`, `ex1Matrix_hasHeight_of_ne`, `ex1Matrix_hasDegree_of_ne`,
    `ex1Matrix_isFair`, `ex1Matrix_not_isFair`, `thm_disc_intended_domain_nonvacuity`.
  - Example 4.5: `ex2Matrix`, `ex2R5Matrix`, `erratumEx2R5Matrix`, `ex2R6Matrix`,
    `relMatrix_ex2Matrix_five`, `relMatrix_ex2Matrix_six`, `relMatrix_ex2Matrix_of_ge_six`,
    `erratum_ex2_r5_counterexample`, `ex2Matrix_hasHeight_of_ne`, `ex2Matrix_hasDegree_of_ne`,
    `ex2Matrix_isFair`, `ex2Matrix_not_isFair`.
  - Example 4.6: `ex3Matrix`, `ex3R2Matrix`, `relMatrix_ex3Matrix_two`,
    `relMatrix_ex3Matrix_of_ge_two`, `ex3Matrix_not_isEventuallyFair`,
    `ex3Matrix_pow_seven_pos`, `ex3Matrix_isComplete_one_seven`.
  - Section 6 Matrix products example: `card_treeLevel_bool_eq`,
    `levelTransition_goldenMean_zero`, `erratum_sec6_matrix_products_index_witness`.
-/

@[expose] public section

namespace Papers.«arxiv_2406_13033»

open Set

/-! ### Part 1: Computable `relMatrix` evaluation helpers -/

section RelMatrixEval

private def canStepRelBool {d : ℕ} (A R : Matrix (Fin d) (Fin d) ℕ) (i j : Fin d) : Bool :=
  (List.finRange d).all fun a ↦
    decide (A i a = 0) ||
      (List.finRange d).any fun b ↦ decide (0 < A j b) && decide (0 < R a b)

private theorem canStepRelBool_eq_true_iff {d : ℕ} (A R : Matrix (Fin d) (Fin d) ℕ)
    (i j : Fin d) :
    canStepRelBool A R i j = true ↔
      ∀ a : Fin d, 0 < A i a → ∃ b : Fin d, 0 < A j b ∧ 0 < R a b := by
  simp only [canStepRelBool, List.all_eq_true, List.mem_finRange, true_implies,
    Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true]
  refine ⟨fun h a ha ↦ ?_, fun h a ↦ ?_⟩
  · rcases h a with h0 | ⟨b, -, hjb, hab⟩
    · exact absurd ha (by omega)
    · exact ⟨b, hjb, hab⟩
  · by_cases ha : 0 < A i a
    · obtain ⟨b, hjb, hab⟩ := h a ha
      exact Or.inr ⟨b, trivial, hjb, hab⟩
    · exact Or.inl (by omega)

private def oneStepRelMat {d : ℕ} (A R : Matrix (Fin d) (Fin d) ℕ) (step : ℕ) :
    Matrix (Fin d) (Fin d) ℕ :=
  Matrix.of fun i j ↦
    if 0 < R i j then R i j
    else if canStepRelBool A R i j = true then step else 0

private theorem relMatrix_zero_eq_fin {d : ℕ} (A : Matrix (Fin d) (Fin d) ℕ) :
    relMatrix A 0 = Matrix.of fun i j : Fin d ↦ if i = j then 1 else 0 := by
  ext i j
  rw [relMatrix_zero_apply]
  dsimp only [Matrix.of_apply]
  by_cases h : i = j
  · subst h
    rw [ite_eq_left rfl, ite_eq_left rfl]
  · rw [ite_eq_right h, ite_eq_right h]

private theorem relMatrix_succ_eq_oneStepRelMat {d : ℕ} (A : Matrix (Fin d) (Fin d) ℕ)
    (n : ℕ) :
    relMatrix A (n + 1) = oneStepRelMat A (relMatrix A n) (n + 1) := by
  ext i j
  rw [relMatrix_succ_apply]
  dsimp only [oneStepRelMat, Matrix.of_apply]
  by_cases hpos : 0 < relMatrix A n i j
  · rw [ite_eq_left hpos, ite_eq_left hpos]
  · rw [ite_eq_right hpos, ite_eq_right hpos]
    by_cases hstep : ∀ a : Fin d, 0 < A i a → ∃ b : Fin d, 0 < A j b ∧ 0 < relMatrix A n a b
    · rw [ite_eq_left hstep, ite_eq_left ((canStepRelBool_eq_true_iff _ _ _ _).mpr hstep)]
    · rw [ite_eq_right hstep,
        ite_eq_right (fun h ↦ hstep ((canStepRelBool_eq_true_iff _ _ _ _).mp h))]

private theorem maxRowSum_eq_of_le {d : ℕ} [NeZero d] {A : Matrix (Fin d) (Fin d) ℕ} {m : ℕ}
    (i₀ : Fin d) (hi₀ : rowSum A i₀ = m) (hle : ∀ i : Fin d, rowSum A i ≤ m) :
    maxRowSum A = m :=
  le_antisymm (maxRowSum_le_iff.mpr hle) (hi₀ ▸ rowSum_le_maxRowSum A i₀)

end RelMatrixEval

/-! ### Part 2: Example 1 (`\label{ex:ex1}`) and `thm:disc` intended-domain non-vacuity -/

section Ex1

/-- The $3 \times 3$ transition matrix `[110 | 001 | 100]` of Example `\label{ex:ex1}`. -/
def ex1Matrix : Matrix (Fin 3) (Fin 3) ℕ :=
  Matrix.of fun i j ↦
    match i.1 with
    | 0 => match j.1 with | 0 => 1 | 1 => 1 | _ => 0
    | 1 => match j.1 with | 0 => 0 | 1 => 0 | _ => 1
    | _ => match j.1 with | 0 => 1 | _ => 0

/-- Definitional expansion of `ex1Matrix`. -/
theorem ex1Matrix_def :
    ex1Matrix = Matrix.of fun i j : Fin 3 ↦
      match i.1 with
      | 0 => match j.1 with | 0 => 1 | 1 => 1 | _ => 0
      | 1 => match j.1 with | 0 => 0 | 1 => 0 | _ => 1
      | _ => match j.1 with | 0 => 1 | _ => 0 := rfl

/-- Entrywise evaluation of `ex1Matrix`. -/
@[simp, grind =]
theorem ex1Matrix_apply (i j : Fin 3) :
    ex1Matrix i j =
      match i.1 with
      | 0 => match j.1 with | 0 => 1 | 1 => 1 | _ => 0
      | 1 => match j.1 with | 0 => 0 | 1 => 0 | _ => 1
      | _ => match j.1 with | 0 => 1 | _ => 0 := rfl

/-- `ex1Matrix` is a `{0, 1}`-matrix. -/
theorem isZeroOne_ex1Matrix : ex1Matrix.IsZeroOne := fun i j ↦ by
  fin_cases i <;> fin_cases j <;> simp

/-- `ex1Matrix` is row-essential. -/
theorem essential_ex1Matrix : ∀ i : Fin 3, ∃ j : Fin 3, 0 < ex1Matrix i j := fun i ↦ by
  fin_cases i
  · exact ⟨0, by simp⟩
  · exact ⟨2, by simp⟩
  · exact ⟨0, by simp⟩

/-- Maximum row sum $s_A = 2$ for `ex1Matrix`. -/
theorem maxRowSum_ex1Matrix : maxRowSum ex1Matrix = 2 :=
  maxRowSum_eq_of_le 0 (by rw [rowSum_apply]; simp [Fin.sum_univ_three]) fun i ↦ by
    rw [rowSum_apply]
    fin_cases i <;> simp [Fin.sum_univ_three]

/-- Final stabilized relation matrix `R_4 = [143 | 212 | 141]` for `ex1Matrix`. -/
def ex1R4Matrix : Matrix (Fin 3) (Fin 3) ℕ :=
  Matrix.of fun i j ↦
    match i.1 with
    | 0 => match j.1 with | 0 => 1 | 1 => 4 | _ => 3
    | 1 => match j.1 with | 0 => 2 | 1 => 1 | _ => 2
    | _ => match j.1 with | 0 => 1 | 1 => 4 | _ => 1

/-- Definitional expansion of `ex1R4Matrix`. -/
theorem ex1R4Matrix_def :
    ex1R4Matrix = Matrix.of fun i j : Fin 3 ↦
      match i.1 with
      | 0 => match j.1 with | 0 => 1 | 1 => 4 | _ => 3
      | 1 => match j.1 with | 0 => 2 | 1 => 1 | _ => 2
      | _ => match j.1 with | 0 => 1 | 1 => 4 | _ => 1 := rfl

/-- Entrywise evaluation of `ex1R4Matrix`. -/
@[simp, grind =]
theorem ex1R4Matrix_apply (i j : Fin 3) :
    ex1R4Matrix i j =
      match i.1 with
      | 0 => match j.1 with | 0 => 1 | 1 => 4 | _ => 3
      | 1 => match j.1 with | 0 => 2 | 1 => 1 | _ => 2
      | _ => match j.1 with | 0 => 1 | 1 => 4 | _ => 1 := rfl

private def ex1R1Matrix : Matrix (Fin 3) (Fin 3) ℕ :=
  Matrix.of fun i j ↦
    match i.1 with
    | 0 => match j.1 with | 0 => 1 | _ => 0
    | 1 => match j.1 with | 0 => 0 | 1 => 1 | _ => 0
    | _ => match j.1 with | 0 => 1 | 1 => 0 | _ => 1

private def ex1R2Matrix : Matrix (Fin 3) (Fin 3) ℕ :=
  Matrix.of fun i j ↦
    match i.1 with
    | 0 => match j.1 with | 0 => 1 | _ => 0
    | 1 => match j.1 with | 0 => 2 | 1 => 1 | _ => 2
    | _ => match j.1 with | 0 => 1 | 1 => 0 | _ => 1

private def ex1R3Matrix : Matrix (Fin 3) (Fin 3) ℕ :=
  Matrix.of fun i j ↦
    match i.1 with
    | 0 => match j.1 with | 0 => 1 | 1 => 0 | _ => 3
    | 1 => match j.1 with | 0 => 2 | 1 => 1 | _ => 2
    | _ => match j.1 with | 0 => 1 | 1 => 0 | _ => 1

private theorem relMatrix_ex1Matrix_one : relMatrix ex1Matrix 1 = ex1R1Matrix := by
  rw [relMatrix_succ_eq_oneStepRelMat, relMatrix_zero_eq_fin]
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private theorem relMatrix_ex1Matrix_two : relMatrix ex1Matrix 2 = ex1R2Matrix := by
  rw [relMatrix_succ_eq_oneStepRelMat, relMatrix_ex1Matrix_one]
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private theorem relMatrix_ex1Matrix_three : relMatrix ex1Matrix 3 = ex1R3Matrix := by
  rw [relMatrix_succ_eq_oneStepRelMat, relMatrix_ex1Matrix_two]
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Round 4 of the algorithm on `ex1Matrix` yields `ex1R4Matrix = [143 | 212 | 141]`. -/
theorem relMatrix_ex1Matrix_four : relMatrix ex1Matrix 4 = ex1R4Matrix := by
  rw [relMatrix_succ_eq_oneStepRelMat, relMatrix_ex1Matrix_three]
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Round 5 leaves `relMatrix ex1Matrix` unchanged, so `relMatrix ex1Matrix n = ex1R4Matrix`
for all `n ≥ 4`. -/
theorem relMatrix_ex1Matrix_of_ge_four {n : ℕ} (hn : 4 ≤ n) :
    relMatrix ex1Matrix n = ex1R4Matrix := by
  have h5 : relMatrix ex1Matrix 5 = relMatrix ex1Matrix 4 := by
    rw [relMatrix_succ_eq_oneStepRelMat, relMatrix_ex1Matrix_four]
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  rw [relMatrix_eq_of_succ_eq h5 n hn, relMatrix_ex1Matrix_four]

private def ex1RoundEntry (m : ℕ) (i j : Fin 3) : ℕ :=
  match m with
  | 0 => if i = j then 1 else 0
  | 1 => ex1R1Matrix i j
  | 2 => ex1R2Matrix i j
  | 3 => ex1R3Matrix i j
  | _ => ex1R4Matrix i j

private theorem relMatrix_ex1Matrix_eq_roundEntry (m : ℕ) (i j : Fin 3) :
    relMatrix ex1Matrix m i j = ex1RoundEntry m i j := by
  rcases m with _ | _ | _ | _ | m
  · exact congrFun (congrFun (relMatrix_zero_eq_fin ex1Matrix) i) j
  · simp [relMatrix_ex1Matrix_one, ex1RoundEntry]
  · simp [relMatrix_ex1Matrix_two, ex1RoundEntry]
  · simp [relMatrix_ex1Matrix_three, ex1RoundEntry]
  · simp [relMatrix_ex1Matrix_of_ge_four (n := m + 4) (by omega), ex1RoundEntry]

private theorem ex1_le_four (i j : Fin 3) : ex1R4Matrix i j ≤ 4 := by
  fin_cases i <;> fin_cases j <;> decide

private theorem ex1_final_pos (i j : Fin 3) :
    0 < ex1RoundEntry (ex1R4Matrix i j) i j := by
  fin_cases i <;> fin_cases j <;> decide

private theorem ex1_not_early (m : Fin 4) (i j : Fin 3) :
    i = j ∨ ¬ m.1 < ex1R4Matrix i j ∨ ex1RoundEntry m.1 i j = 0 := by
  fin_cases m <;> fin_cases i <;> fin_cases j <;> decide

private theorem relMatrix_ex1Matrix_lt_four_apply (n : ℕ) (hn : n < 4) :
    relMatrix ex1Matrix n 0 1 = 0 := by
  rw [relMatrix_ex1Matrix_eq_roundEntry]
  rcases ex1_not_early ⟨n, hn⟩ 0 1 with heq | hlt | hz
  · exact absurd heq (by decide)
  · exact absurd (by simpa using hn) hlt
  · exact hz

/-- For every `i ≠ j`, the height of `(i, j)` in `ex1Matrix` is the off-diagonal entry
`ex1R4Matrix i j` (lines 545–549). -/
theorem ex1Matrix_hasHeight_of_ne {i j : Fin 3} (hne : i ≠ j) :
    HasHeight ex1Matrix (ex1R4Matrix i j) i j := by
  rw [hasHeight_iff]
  refine ⟨?_, fun m hm hpos ↦ ?_⟩
  · rw [relMatrix_ex1Matrix_eq_roundEntry]
    exact ex1_final_pos i j
  · have hm4 : m < 4 := lt_of_lt_of_le hm (ex1_le_four i j)
    rw [relMatrix_ex1Matrix_eq_roundEntry] at hpos
    rcases ex1_not_early ⟨m, hm4⟩ i j with heq | hnot | hz
    · exact hne heq
    · exact hnot hm
    · rw [hz] at hpos
      exact lt_irrefl 0 hpos

/-- Line 546: for `k ≥ 2` and `i ≠ j`, the degree of `i ⇒ j` on `ex1Matrix` equals the
off-diagonal entry `ex1R4Matrix i j`. -/
theorem ex1Matrix_hasDegree_of_ne {k : ℕ} (hk : 2 ≤ k) {i j : Fin 3} (hne : i ≠ j) :
    HasDegree ex1Matrix k (ex1R4Matrix i j) i j :=
  (hasDegree_iff_hasHeight_of_maxRowSum_le isZeroOne_ex1Matrix essential_ex1Matrix
    (by rw [maxRowSum_ex1Matrix]; exact hk)).mpr (ex1Matrix_hasHeight_of_ne hne)

/-- Line 551: `ex1Matrix ∈ P(k, n)` for all `k ≥ 2` and `n ≥ 4`. -/
theorem ex1Matrix_isFair {k n : ℕ} (hk : 2 ≤ k) (hn : 4 ≤ n) : IsFair ex1Matrix k n := by
  refine (isFair_iff_forall_relMatrix_pos isZeroOne_ex1Matrix essential_ex1Matrix
    (by rw [maxRowSum_ex1Matrix]; exact hk) n).mpr fun i j ↦ ?_
  rw [relMatrix_ex1Matrix_of_ge_four hn]
  fin_cases i <;> fin_cases j <;> simp

/-- Sharpness of `n = 4` in `\label{ex:ex1}`: for `k ≥ 2` and `n < 4`, `ex1Matrix ∉ P(k, n)`. -/
theorem ex1Matrix_not_isFair {k n : ℕ} (hk : 2 ≤ k) (hn : n < 4) : ¬ IsFair ex1Matrix k n := by
  intro hfair
  have hpos :=
    (isFair_iff_forall_relMatrix_pos isZeroOne_ex1Matrix essential_ex1Matrix
      (by rw [maxRowSum_ex1Matrix]; exact hk) n).mp hfair 0 1
  rw [relMatrix_ex1Matrix_lt_four_apply n hn] at hpos
  exact lt_irrefl 0 hpos

/-- Joint intended-domain non-vacuity witness for Theorem `\label{thm:disc}`: on the 3-symbol
row-essential tree shift `ex1Matrix` with `k = 2 = maxRowSum ex1Matrix`, all hypotheses of
`\label{thm:disc}` hold simultaneously while realizing five distinct degrees `0, 1, 2, 3, 4`
matching their discovery heights, `knownRelations ex1Matrix 4 = ⋃ m ≤ 4, degreeSet ex1Matrix 2 m`,
`¬ IsFair ex1Matrix 2 3`, `IsFair ex1Matrix 2 4`, and `IsEventuallyFair ex1Matrix 2`. -/
theorem thm_disc_intended_domain_nonvacuity :
    ex1Matrix.IsZeroOne ∧
    (∀ i : Fin 3, ∃ j : Fin 3, 0 < ex1Matrix i j) ∧
    maxRowSum ex1Matrix ≤ 2 ∧
    HasDegree ex1Matrix 2 0 0 0 ∧ HasHeight ex1Matrix 0 0 0 ∧
    HasDegree ex1Matrix 2 1 2 0 ∧ HasHeight ex1Matrix 1 2 0 ∧
    HasDegree ex1Matrix 2 2 1 0 ∧ HasHeight ex1Matrix 2 1 0 ∧
    HasDegree ex1Matrix 2 3 0 2 ∧ HasHeight ex1Matrix 3 0 2 ∧
    HasDegree ex1Matrix 2 4 0 1 ∧ HasHeight ex1Matrix 4 0 1 ∧
    knownRelations ex1Matrix 4 = (⋃ m ≤ 4, degreeSet ex1Matrix 2 m) ∧
    ¬ IsFair ex1Matrix 2 3 ∧
    IsFair ex1Matrix 2 4 ∧
    IsEventuallyFair ex1Matrix 2 := by
  refine ⟨isZeroOne_ex1Matrix, essential_ex1Matrix, by rw [maxRowSum_ex1Matrix],
    hasDegree_zero_iff.mpr rfl, hasHeight_zero_iff.mpr rfl,
    by simpa using ex1Matrix_hasDegree_of_ne (i := 2) (j := 0) le_rfl (by decide),
    by simpa using ex1Matrix_hasHeight_of_ne (i := 2) (j := 0) (by decide),
    by simpa using ex1Matrix_hasDegree_of_ne (i := 1) (j := 0) le_rfl (by decide),
    by simpa using ex1Matrix_hasHeight_of_ne (i := 1) (j := 0) (by decide),
    by simpa using ex1Matrix_hasDegree_of_ne (i := 0) (j := 2) le_rfl (by decide),
    by simpa using ex1Matrix_hasHeight_of_ne (i := 0) (j := 2) (by decide),
    by simpa using ex1Matrix_hasDegree_of_ne (i := 0) (j := 1) le_rfl (by decide),
    by simpa using ex1Matrix_hasHeight_of_ne (i := 0) (j := 1) (by decide),
    knownRelations_eq_biUnion_degreeSet isZeroOne_ex1Matrix essential_ex1Matrix
      (by rw [maxRowSum_ex1Matrix]) 4,
    ex1Matrix_not_isFair le_rfl (by decide),
    ex1Matrix_isFair le_rfl le_rfl,
    ⟨4, ex1Matrix_isFair le_rfl le_rfl⟩⟩

end Ex1

/-! ### Part 3: Example 2 (`\label{ex:ex2}`) and Erratum 6 -/

section Ex2

/-- The $4 \times 4$ transition matrix `[1001 | 1000 | 0100 | 0010]` of `\label{ex:ex2}`. -/
def ex2Matrix : Matrix (Fin 4) (Fin 4) ℕ :=
  Matrix.of fun i j ↦
    match i.1 with
    | 0 => match j.1 with | 0 => 1 | 1 => 0 | 2 => 0 | _ => 1
    | 1 => match j.1 with | 0 => 1 | _ => 0
    | 2 => match j.1 with | 1 => 1 | _ => 0
    | _ => match j.1 with | 2 => 1 | _ => 0

/-- Definitional expansion of `ex2Matrix`. -/
theorem ex2Matrix_def :
    ex2Matrix = Matrix.of fun i j : Fin 4 ↦
      match i.1 with
      | 0 => match j.1 with | 0 => 1 | 1 => 0 | 2 => 0 | _ => 1
      | 1 => match j.1 with | 0 => 1 | _ => 0
      | 2 => match j.1 with | 1 => 1 | _ => 0
      | _ => match j.1 with | 2 => 1 | _ => 0 := rfl

/-- Entrywise evaluation of `ex2Matrix`. -/
@[simp, grind =]
theorem ex2Matrix_apply (i j : Fin 4) :
    ex2Matrix i j =
      match i.1 with
      | 0 => match j.1 with | 0 => 1 | 1 => 0 | 2 => 0 | _ => 1
      | 1 => match j.1 with | 0 => 1 | _ => 0
      | 2 => match j.1 with | 1 => 1 | _ => 0
      | _ => match j.1 with | 2 => 1 | _ => 0 := rfl

/-- `ex2Matrix` is a `{0, 1}`-matrix. -/
theorem isZeroOne_ex2Matrix : ex2Matrix.IsZeroOne := fun i j ↦ by
  fin_cases i <;> fin_cases j <;> simp

/-- `ex2Matrix` is row-essential. -/
theorem essential_ex2Matrix : ∀ i : Fin 4, ∃ j : Fin 4, 0 < ex2Matrix i j := fun i ↦ by
  fin_cases i
  · exact ⟨0, by simp⟩
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · exact ⟨2, by simp⟩

/-- Maximum row sum $s_A = 2$ for `ex2Matrix`. -/
theorem maxRowSum_ex2Matrix : maxRowSum ex2Matrix = 2 :=
  maxRowSum_eq_of_le 0 (by rw [rowSum_apply]; simp [Fin.sum_univ_four]) fun i ↦ by
    rw [rowSum_apply]
    fin_cases i <;> simp [Fin.sum_univ_four]

/-- True Round 5 matrix `[1450 | 1150 | 2210 | 3331]` for `ex2Matrix` (diagonal preserved at
`1`). -/
def ex2R5Matrix : Matrix (Fin 4) (Fin 4) ℕ :=
  Matrix.of fun i j ↦
    match i.1 with
    | 0 => match j.1 with | 0 => 1 | 1 => 4 | 2 => 5 | _ => 0
    | 1 => match j.1 with | 0 => 1 | 1 => 1 | 2 => 5 | _ => 0
    | 2 => match j.1 with | 0 => 2 | 1 => 2 | 2 => 1 | _ => 0
    | _ => match j.1 with | 0 => 3 | 1 => 3 | 2 => 3 | _ => 1

/-- Definitional expansion of `ex2R5Matrix`. -/
theorem ex2R5Matrix_def :
    ex2R5Matrix = Matrix.of fun i j : Fin 4 ↦
      match i.1 with
      | 0 => match j.1 with | 0 => 1 | 1 => 4 | 2 => 5 | _ => 0
      | 1 => match j.1 with | 0 => 1 | 1 => 1 | 2 => 5 | _ => 0
      | 2 => match j.1 with | 0 => 2 | 1 => 2 | 2 => 1 | _ => 0
      | _ => match j.1 with | 0 => 3 | 1 => 3 | 2 => 3 | _ => 1 := rfl

/-- Entrywise evaluation of `ex2R5Matrix`. -/
@[simp, grind =]
theorem ex2R5Matrix_apply (i j : Fin 4) :
    ex2R5Matrix i j =
      match i.1 with
      | 0 => match j.1 with | 0 => 1 | 1 => 4 | 2 => 5 | _ => 0
      | 1 => match j.1 with | 0 => 1 | 1 => 1 | 2 => 5 | _ => 0
      | 2 => match j.1 with | 0 => 2 | 1 => 2 | 2 => 1 | _ => 0
      | _ => match j.1 with | 0 => 3 | 1 => 3 | 2 => 3 | _ => 1 := rfl

/-- Erroneously printed Round 5 matrix `[1450 | 1150 | 2250 | 3335]` in arXiv:2406.13033 v1
(corrected to `[1450 | 1150 | 2210 | 3331]` in `Arrival2025_03_14.tex` v3). -/
def erratumEx2R5Matrix : Matrix (Fin 4) (Fin 4) ℕ :=
  Matrix.of fun i j ↦
    match i.1 with
    | 0 => match j.1 with | 0 => 1 | 1 => 4 | 2 => 5 | _ => 0
    | 1 => match j.1 with | 0 => 1 | 1 => 1 | 2 => 5 | _ => 0
    | 2 => match j.1 with | 0 => 2 | 1 => 2 | 2 => 5 | _ => 0
    | _ => match j.1 with | 0 => 3 | 1 => 3 | 2 => 3 | _ => 5

/-- Definitional expansion of `erratumEx2R5Matrix`. -/
theorem erratumEx2R5Matrix_def :
    erratumEx2R5Matrix = Matrix.of fun i j : Fin 4 ↦
      match i.1 with
      | 0 => match j.1 with | 0 => 1 | 1 => 4 | 2 => 5 | _ => 0
      | 1 => match j.1 with | 0 => 1 | 1 => 1 | 2 => 5 | _ => 0
      | 2 => match j.1 with | 0 => 2 | 1 => 2 | 2 => 5 | _ => 0
      | _ => match j.1 with | 0 => 3 | 1 => 3 | 2 => 3 | _ => 5 := rfl

/-- Entrywise evaluation of `erratumEx2R5Matrix`. -/
@[simp, grind =]
theorem erratumEx2R5Matrix_apply (i j : Fin 4) :
    erratumEx2R5Matrix i j =
      match i.1 with
      | 0 => match j.1 with | 0 => 1 | 1 => 4 | 2 => 5 | _ => 0
      | 1 => match j.1 with | 0 => 1 | 1 => 1 | 2 => 5 | _ => 0
      | 2 => match j.1 with | 0 => 2 | 1 => 2 | 2 => 5 | _ => 0
      | _ => match j.1 with | 0 => 3 | 1 => 3 | 2 => 3 | _ => 5 := rfl

/-- Final stabilized degree matrix `R_6 = [1456 | 1156 | 2216 | 3331]` for `ex2Matrix`. -/
def ex2R6Matrix : Matrix (Fin 4) (Fin 4) ℕ :=
  Matrix.of fun i j ↦
    match i.1 with
    | 0 => match j.1 with | 0 => 1 | 1 => 4 | 2 => 5 | _ => 6
    | 1 => match j.1 with | 0 => 1 | 1 => 1 | 2 => 5 | _ => 6
    | 2 => match j.1 with | 0 => 2 | 1 => 2 | 2 => 1 | _ => 6
    | _ => match j.1 with | 0 => 3 | 1 => 3 | 2 => 3 | _ => 1

/-- Definitional expansion of `ex2R6Matrix`. -/
theorem ex2R6Matrix_def :
    ex2R6Matrix = Matrix.of fun i j : Fin 4 ↦
      match i.1 with
      | 0 => match j.1 with | 0 => 1 | 1 => 4 | 2 => 5 | _ => 6
      | 1 => match j.1 with | 0 => 1 | 1 => 1 | 2 => 5 | _ => 6
      | 2 => match j.1 with | 0 => 2 | 1 => 2 | 2 => 1 | _ => 6
      | _ => match j.1 with | 0 => 3 | 1 => 3 | 2 => 3 | _ => 1 := rfl

/-- Entrywise evaluation of `ex2R6Matrix`. -/
@[simp, grind =]
theorem ex2R6Matrix_apply (i j : Fin 4) :
    ex2R6Matrix i j =
      match i.1 with
      | 0 => match j.1 with | 0 => 1 | 1 => 4 | 2 => 5 | _ => 6
      | 1 => match j.1 with | 0 => 1 | 1 => 1 | 2 => 5 | _ => 6
      | 2 => match j.1 with | 0 => 2 | 1 => 2 | 2 => 1 | _ => 6
      | _ => match j.1 with | 0 => 3 | 1 => 3 | 2 => 3 | _ => 1 := rfl

private def ex2R1Matrix : Matrix (Fin 4) (Fin 4) ℕ :=
  Matrix.of fun i j ↦
    match i.1 with
    | 0 => match j.1 with | 0 => 1 | _ => 0
    | 1 => match j.1 with | 0 => 1 | 1 => 1 | _ => 0
    | 2 => match j.1 with | 2 => 1 | _ => 0
    | _ => match j.1 with | 3 => 1 | _ => 0

private def ex2R2Matrix : Matrix (Fin 4) (Fin 4) ℕ :=
  Matrix.of fun i j ↦
    match i.1 with
    | 0 => match j.1 with | 0 => 1 | _ => 0
    | 1 => match j.1 with | 0 => 1 | 1 => 1 | _ => 0
    | 2 => match j.1 with | 0 => 2 | 1 => 2 | 2 => 1 | _ => 0
    | _ => match j.1 with | 3 => 1 | _ => 0

private def ex2R3Matrix : Matrix (Fin 4) (Fin 4) ℕ :=
  Matrix.of fun i j ↦
    match i.1 with
    | 0 => match j.1 with | 0 => 1 | _ => 0
    | 1 => match j.1 with | 0 => 1 | 1 => 1 | _ => 0
    | 2 => match j.1 with | 0 => 2 | 1 => 2 | 2 => 1 | _ => 0
    | _ => match j.1 with | 0 => 3 | 1 => 3 | 2 => 3 | _ => 1

private def ex2R4Matrix : Matrix (Fin 4) (Fin 4) ℕ :=
  Matrix.of fun i j ↦
    match i.1 with
    | 0 => match j.1 with | 0 => 1 | 1 => 4 | _ => 0
    | 1 => match j.1 with | 0 => 1 | 1 => 1 | _ => 0
    | 2 => match j.1 with | 0 => 2 | 1 => 2 | 2 => 1 | _ => 0
    | _ => match j.1 with | 0 => 3 | 1 => 3 | 2 => 3 | _ => 1

private theorem relMatrix_ex2Matrix_one : relMatrix ex2Matrix 1 = ex2R1Matrix := by
  rw [relMatrix_succ_eq_oneStepRelMat, relMatrix_zero_eq_fin]
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private theorem relMatrix_ex2Matrix_two : relMatrix ex2Matrix 2 = ex2R2Matrix := by
  rw [relMatrix_succ_eq_oneStepRelMat, relMatrix_ex2Matrix_one]
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private theorem relMatrix_ex2Matrix_three : relMatrix ex2Matrix 3 = ex2R3Matrix := by
  rw [relMatrix_succ_eq_oneStepRelMat, relMatrix_ex2Matrix_two]
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private theorem relMatrix_ex2Matrix_four : relMatrix ex2Matrix 4 = ex2R4Matrix := by
  rw [relMatrix_succ_eq_oneStepRelMat, relMatrix_ex2Matrix_three]
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Round 5 of the algorithm on `ex2Matrix` yields `ex2R5Matrix = [1450 | 1150 | 2210 | 3331]`.
-/
theorem relMatrix_ex2Matrix_five : relMatrix ex2Matrix 5 = ex2R5Matrix := by
  rw [relMatrix_succ_eq_oneStepRelMat, relMatrix_ex2Matrix_four]
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- **Erratum 6 counterexample (`\label{ex:ex2}`, line 609)**: `relMatrix ex2Matrix 5` preserves
its diagonal entries at `1`, contradicting the printed `$R_5 = [1450|1150|2250|3335]$`
(`erratumEx2R5Matrix`), which wrongly puts `5` at `(2, 2)` and `(3, 3)`. -/
theorem erratum_ex2_r5_counterexample :
    relMatrix ex2Matrix 5 2 2 = 1 ∧
    relMatrix ex2Matrix 5 3 3 = 1 ∧
    erratumEx2R5Matrix 2 2 = 5 ∧
    erratumEx2R5Matrix 3 3 = 5 ∧
    relMatrix ex2Matrix 5 = ex2R5Matrix ∧
    relMatrix ex2Matrix 5 ≠ erratumEx2R5Matrix := by
  refine ⟨relMatrix_diag ex2Matrix 5 2, relMatrix_diag ex2Matrix 5 3, by simp, by simp,
    relMatrix_ex2Matrix_five, fun heq ↦ ?_⟩
  have h22 := congrFun (congrFun heq 2) 2
  rw [relMatrix_diag] at h22
  simp at h22

/-- Round 6 of the algorithm on `ex2Matrix` yields `ex2R6Matrix = [1456 | 1156 | 2216 | 3331]`.
-/
theorem relMatrix_ex2Matrix_six : relMatrix ex2Matrix 6 = ex2R6Matrix := by
  rw [relMatrix_succ_eq_oneStepRelMat, relMatrix_ex2Matrix_five]
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Round 7 stabilizes `ex2Matrix`, so `relMatrix ex2Matrix n = ex2R6Matrix` for all `n ≥ 6`. -/
theorem relMatrix_ex2Matrix_of_ge_six {n : ℕ} (hn : 6 ≤ n) :
    relMatrix ex2Matrix n = ex2R6Matrix := by
  have h7 : relMatrix ex2Matrix 7 = relMatrix ex2Matrix 6 := by
    rw [relMatrix_succ_eq_oneStepRelMat, relMatrix_ex2Matrix_six]
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  rw [relMatrix_eq_of_succ_eq h7 n hn, relMatrix_ex2Matrix_six]

private def ex2RoundEntry (m : ℕ) (i j : Fin 4) : ℕ :=
  match m with
  | 0 => if i = j then 1 else 0
  | 1 => ex2R1Matrix i j
  | 2 => ex2R2Matrix i j
  | 3 => ex2R3Matrix i j
  | 4 => ex2R4Matrix i j
  | 5 => ex2R5Matrix i j
  | _ => ex2R6Matrix i j

private theorem relMatrix_ex2Matrix_eq_roundEntry (m : ℕ) (i j : Fin 4) :
    relMatrix ex2Matrix m i j = ex2RoundEntry m i j := by
  rcases m with _ | _ | _ | _ | _ | _ | m
  · exact congrFun (congrFun (relMatrix_zero_eq_fin ex2Matrix) i) j
  · simp [relMatrix_ex2Matrix_one, ex2RoundEntry]
  · simp [relMatrix_ex2Matrix_two, ex2RoundEntry]
  · simp [relMatrix_ex2Matrix_three, ex2RoundEntry]
  · simp [relMatrix_ex2Matrix_four, ex2RoundEntry]
  · simp [relMatrix_ex2Matrix_five, ex2RoundEntry]
  · simp [relMatrix_ex2Matrix_of_ge_six (n := m + 6) (by omega), ex2RoundEntry]

private theorem ex2_le_six (i j : Fin 4) : ex2R6Matrix i j ≤ 6 := by
  fin_cases i <;> fin_cases j <;> decide

private theorem ex2_final_pos (i j : Fin 4) :
    0 < ex2RoundEntry (ex2R6Matrix i j) i j := by
  fin_cases i <;> fin_cases j <;> decide

private theorem ex2_not_early (m : Fin 6) (i j : Fin 4) :
    i = j ∨ ¬ m.1 < ex2R6Matrix i j ∨ ex2RoundEntry m.1 i j = 0 := by
  fin_cases m <;> fin_cases i <;> fin_cases j <;> decide

/-- For every `i ≠ j`, the height of `(i, j)` in `ex2Matrix` is the off-diagonal entry
`ex2R6Matrix i j` (lines 633–636). -/
theorem ex2Matrix_hasHeight_of_ne {i j : Fin 4} (hne : i ≠ j) :
    HasHeight ex2Matrix (ex2R6Matrix i j) i j := by
  rw [hasHeight_iff]
  refine ⟨?_, fun m hm hpos ↦ ?_⟩
  · rw [relMatrix_ex2Matrix_eq_roundEntry]
    exact ex2_final_pos i j
  · have hm6 : m < 6 := lt_of_lt_of_le hm (ex2_le_six i j)
    rw [relMatrix_ex2Matrix_eq_roundEntry] at hpos
    rcases ex2_not_early ⟨m, hm6⟩ i j with heq | hnot | hz
    · exact hne heq
    · exact hnot hm
    · rw [hz] at hpos
      exact lt_irrefl 0 hpos

/-- Lines 633–636: for `k ≥ 2` and `i ≠ j`, the degree of `i ⇒ j` on `ex2Matrix` equals the
off-diagonal entry `ex2R6Matrix i j`. -/
theorem ex2Matrix_hasDegree_of_ne {k : ℕ} (hk : 2 ≤ k) {i j : Fin 4} (hne : i ≠ j) :
    HasDegree ex2Matrix k (ex2R6Matrix i j) i j :=
  (hasDegree_iff_hasHeight_of_maxRowSum_le isZeroOne_ex2Matrix essential_ex2Matrix
    (by rw [maxRowSum_ex2Matrix]; exact hk)).mpr (ex2Matrix_hasHeight_of_ne hne)

/-- Line 638: `ex2Matrix ∈ P(k, n)` for all `k ≥ 2` and `n ≥ 6`. -/
theorem ex2Matrix_isFair {k n : ℕ} (hk : 2 ≤ k) (hn : 6 ≤ n) : IsFair ex2Matrix k n := by
  refine (isFair_iff_forall_relMatrix_pos isZeroOne_ex2Matrix essential_ex2Matrix
    (by rw [maxRowSum_ex2Matrix]; exact hk) n).mpr fun i j ↦ ?_
  rw [relMatrix_ex2Matrix_of_ge_six hn]
  fin_cases i <;> fin_cases j <;> simp

/-- Sharpness of `n = 6` in `\label{ex:ex2}`: for `k ≥ 2` and `n < 6`, `ex2Matrix ∉ P(k, n)`. -/
theorem ex2Matrix_not_isFair {k n : ℕ} (hk : 2 ≤ k) (hn : n < 6) : ¬ IsFair ex2Matrix k n := by
  intro hfair
  have hpos :=
    (isFair_iff_forall_relMatrix_pos isZeroOne_ex2Matrix essential_ex2Matrix
      (by rw [maxRowSum_ex2Matrix]; exact hk) n).mp hfair 0 3
  rw [relMatrix_ex2Matrix_eq_roundEntry] at hpos
  rcases ex2_not_early ⟨n, hn⟩ 0 3 with heq | hnot | hz
  · exact absurd heq (by decide)
  · exact hnot (by simpa using hn)
  · rw [hz] at hpos
    exact lt_irrefl 0 hpos

end Ex2

/-! ### Part 4: Example 3 (`\label{ex:ex3}`) and 1-tree primitivity -/

section Ex3

/-- The $4 \times 4$ transition matrix `[0111 | 1000 | 0100 | 0010]` of `\label{ex:ex3}`. -/
def ex3Matrix : Matrix (Fin 4) (Fin 4) ℕ :=
  Matrix.of fun i j ↦
    match i.1 with
    | 0 => match j.1 with | 0 => 0 | _ => 1
    | 1 => match j.1 with | 0 => 1 | _ => 0
    | 2 => match j.1 with | 1 => 1 | _ => 0
    | _ => match j.1 with | 2 => 1 | _ => 0

/-- Definitional expansion of `ex3Matrix`. -/
theorem ex3Matrix_def :
    ex3Matrix = Matrix.of fun i j : Fin 4 ↦
      match i.1 with
      | 0 => match j.1 with | 0 => 0 | _ => 1
      | 1 => match j.1 with | 0 => 1 | _ => 0
      | 2 => match j.1 with | 1 => 1 | _ => 0
      | _ => match j.1 with | 2 => 1 | _ => 0 := rfl

/-- Entrywise evaluation of `ex3Matrix`. -/
@[simp, grind =]
theorem ex3Matrix_apply (i j : Fin 4) :
    ex3Matrix i j =
      match i.1 with
      | 0 => match j.1 with | 0 => 0 | _ => 1
      | 1 => match j.1 with | 0 => 1 | _ => 0
      | 2 => match j.1 with | 1 => 1 | _ => 0
      | _ => match j.1 with | 2 => 1 | _ => 0 := rfl

/-- `ex3Matrix` is a `{0, 1}`-matrix. -/
theorem isZeroOne_ex3Matrix : ex3Matrix.IsZeroOne := fun i j ↦ by
  fin_cases i <;> fin_cases j <;> simp

/-- `ex3Matrix` is row-essential. -/
theorem essential_ex3Matrix : ∀ i : Fin 4, ∃ j : Fin 4, 0 < ex3Matrix i j := fun i ↦ by
  fin_cases i
  · exact ⟨1, by simp⟩
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · exact ⟨2, by simp⟩

/-- Maximum row sum $s_A = 3$ for `ex3Matrix`. -/
theorem maxRowSum_ex3Matrix : maxRowSum ex3Matrix = 3 :=
  maxRowSum_eq_of_le 0 (by rw [rowSum_apply]; simp [Fin.sum_univ_four]) fun i ↦ by
    rw [rowSum_apply]
    fin_cases i <;> simp [Fin.sum_univ_four]

/-- Stabilized Round 2 relation matrix `[1000 | 0100 | 1010 | 1201]` for `ex3Matrix`. -/
def ex3R2Matrix : Matrix (Fin 4) (Fin 4) ℕ :=
  Matrix.of fun i j ↦
    match i.1 with
    | 0 => match j.1 with | 0 => 1 | _ => 0
    | 1 => match j.1 with | 1 => 1 | _ => 0
    | 2 => match j.1 with | 0 => 1 | 2 => 1 | _ => 0
    | _ => match j.1 with | 0 => 1 | 1 => 2 | 2 => 0 | _ => 1

/-- Definitional expansion of `ex3R2Matrix`. -/
theorem ex3R2Matrix_def :
    ex3R2Matrix = Matrix.of fun i j : Fin 4 ↦
      match i.1 with
      | 0 => match j.1 with | 0 => 1 | _ => 0
      | 1 => match j.1 with | 1 => 1 | _ => 0
      | 2 => match j.1 with | 0 => 1 | 2 => 1 | _ => 0
      | _ => match j.1 with | 0 => 1 | 1 => 2 | 2 => 0 | _ => 1 := rfl

/-- Entrywise evaluation of `ex3R2Matrix`. -/
@[simp, grind =]
theorem ex3R2Matrix_apply (i j : Fin 4) :
    ex3R2Matrix i j =
      match i.1 with
      | 0 => match j.1 with | 0 => 1 | _ => 0
      | 1 => match j.1 with | 1 => 1 | _ => 0
      | 2 => match j.1 with | 0 => 1 | 2 => 1 | _ => 0
      | _ => match j.1 with | 0 => 1 | 1 => 2 | 2 => 0 | _ => 1 := rfl

private def ex3R1Matrix : Matrix (Fin 4) (Fin 4) ℕ :=
  Matrix.of fun i j ↦
    match i.1 with
    | 0 => match j.1 with | 0 => 1 | _ => 0
    | 1 => match j.1 with | 1 => 1 | _ => 0
    | 2 => match j.1 with | 0 => 1 | 2 => 1 | _ => 0
    | _ => match j.1 with | 0 => 1 | 1 => 0 | 2 => 0 | _ => 1

private theorem relMatrix_ex3Matrix_one : relMatrix ex3Matrix 1 = ex3R1Matrix := by
  rw [relMatrix_succ_eq_oneStepRelMat, relMatrix_zero_eq_fin]
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Round 2 of the algorithm on `ex3Matrix` yields `ex3R2Matrix = [1000 | 0100 | 1010 | 1201]`. -/
theorem relMatrix_ex3Matrix_two : relMatrix ex3Matrix 2 = ex3R2Matrix := by
  rw [relMatrix_succ_eq_oneStepRelMat, relMatrix_ex3Matrix_one]
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Round 3 stabilizes `ex3Matrix`, so `relMatrix ex3Matrix n = ex3R2Matrix` for all `n ≥ 2`. -/
theorem relMatrix_ex3Matrix_of_ge_two {n : ℕ} (hn : 2 ≤ n) :
    relMatrix ex3Matrix n = ex3R2Matrix := by
  have h3 : relMatrix ex3Matrix 3 = relMatrix ex3Matrix 2 := by
    rw [relMatrix_succ_eq_oneStepRelMat, relMatrix_ex3Matrix_two]
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  rw [relMatrix_eq_of_succ_eq h3 n hn, relMatrix_ex3Matrix_two]

/-- Lines 668–669: for every `k ≥ 3`, `ex3Matrix ∉ P(k)` (so `¬ IsFair ex3Matrix k n` for all
`n : ℕ`). -/
theorem ex3Matrix_not_isEventuallyFair {k : ℕ} (hk : 3 ≤ k) :
    ¬ IsEventuallyFair ex3Matrix k := by
  intro hev
  have hpos :=
    (isEventuallyFair_iff_forall_stabilized_pos isZeroOne_ex3Matrix essential_ex3Matrix
      (by rw [maxRowSum_ex3Matrix]; exact hk)).mp hev 0 1
  rw [relMatrix_ex3Matrix_of_ge_two (by decide)] at hpos
  simp at hpos

/-- Line 670: `(ex3Matrix ^ 7) i j > 0` for all `i, j : Fin 4`. -/
theorem ex3Matrix_pow_seven_pos (i j : Fin 4) : 0 < (ex3Matrix ^ 7) i j := by
  fin_cases i <;> fin_cases j <;> decide

/-- Line 670: `ex3Matrix ∈ P^*(1, 7)` and hence `ex3Matrix ∈ P(1, 7)`. -/
theorem ex3Matrix_isComplete_one_seven :
    IsComplete ex3Matrix 1 7 ∧ IsFair ex3Matrix 1 7 :=
  have hcomp : IsComplete ex3Matrix 1 7 :=
    isComplete_one_of_pow_pos (by decide) ex3Matrix_pow_seven_pos
  ⟨hcomp, isFair_of_isComplete hcomp⟩

end Ex3

/-! ### Part 5: Section 6 Matrix products concrete example & Erratum 5 -/

section Sec6MatrixProducts

/-- Cardinalities $|\Lambda_0| = 2$, $|\Lambda_1| = 4$, and $|\Lambda_2| = 16$ for `k = 2` and
alphabet `Bool`. -/
theorem card_treeLevel_bool_eq :
    Fintype.card (treeLevel 2 0 → Bool) = 2 ∧
    Fintype.card (treeLevel 2 1 → Bool) = 4 ∧
    Fintype.card (treeLevel 2 2 → Bool) = 16 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using card_treeLevel_fun Bool 2 0
  · simpa using card_treeLevel_fun Bool 2 1
  · simpa using card_treeLevel_fun Bool 2 2

private def gmCfg1 (b₀ b₁ : Bool) : treeLevel 2 1 → Bool :=
  fun x ↦ if x.1 = [0] then b₀ else b₁

private def levelOneBoolEquiv : (treeLevel 2 1 → Bool) ≃ Bool × Bool where
  toFun xi := (xi ⟨[0], rfl⟩, xi ⟨[1], rfl⟩)
  invFun p := gmCfg1 p.1 p.2
  left_inv xi := by
    ext ⟨x, hx⟩
    rw [mem_treeLevel_iff] at hx
    rcases x with _ | ⟨g, _ | ⟨h, xs⟩⟩ <;> simp at hx
    fin_cases g <;> simp [gmCfg1]
  right_inv p := by
    ext <;> simp [gmCfg1]

private theorem levelTransition_goldenMean_zero_iff (a b₀ b₁ : Bool) :
    levelTransition SymbolicDynamics.FullShift.goldenMeanMarkovMatrix 2 0 (fun _ ↦ a)
        (gmCfg1 b₀ b₁) = 1 ↔
      0 < SymbolicDynamics.FullShift.goldenMeanMarkovMatrix a b₀ ∧
      0 < SymbolicDynamics.FullShift.goldenMeanMarkovMatrix a b₁ := by
  rw [levelTransition_eq_one_iff]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h0, h1⟩ x g ↦ ?_⟩
  · simpa [gmCfg1] using h ⟨[], rfl⟩ 0
  · simpa [gmCfg1] using h ⟨[], rfl⟩ 1
  · have hx : x.1 = [] := List.eq_nil_of_length_eq_zero (mem_treeLevel_iff.mp x.2)
    fin_cases g
    · simpa [hx, gmCfg1] using h0
    · simpa [hx, gmCfg1] using h1

/-- Lines 1031–1035: exact $2 \times 4$ matrix entries of
`levelTransition SymbolicDynamics.FullShift.goldenMeanMarkovMatrix 2 0` (`[[1,1,1,1],[1,0,0,0]]`,
where `false` represents `1` and `true` represents `2`). -/
theorem levelTransition_goldenMean_zero (b₀ b₁ : Bool) :
    levelTransition SymbolicDynamics.FullShift.goldenMeanMarkovMatrix 2 0 (fun _ ↦ false)
        (fun x ↦ if x.1 = [0] then b₀ else b₁) = 1 ∧
    levelTransition SymbolicDynamics.FullShift.goldenMeanMarkovMatrix 2 0 (fun _ ↦ true)
        (fun _ ↦ false) = 1 ∧
    ((b₀ = true ∨ b₁ = true) →
      levelTransition SymbolicDynamics.FullShift.goldenMeanMarkovMatrix 2 0 (fun _ ↦ true)
        (fun x ↦ if x.1 = [0] then b₀ else b₁) = 0) := by
  change levelTransition SymbolicDynamics.FullShift.goldenMeanMarkovMatrix 2 0 (fun _ ↦ false)
      (gmCfg1 b₀ b₁) = 1 ∧
    levelTransition SymbolicDynamics.FullShift.goldenMeanMarkovMatrix 2 0 (fun _ ↦ true)
      (fun _ ↦ false) = 1 ∧
    ((b₀ = true ∨ b₁ = true) →
      levelTransition SymbolicDynamics.FullShift.goldenMeanMarkovMatrix 2 0 (fun _ ↦ true)
        (gmCfg1 b₀ b₁) = 0)
  have hff : (fun _ : treeLevel 2 1 ↦ false) = gmCfg1 false false := by
    ext x
    simp [gmCfg1]
  refine ⟨(levelTransition_goldenMean_zero_iff false b₀ b₁).mpr ⟨by simp, by simp⟩,
    ?_, fun hor ↦ ?_⟩
  · rw [hff]
    exact (levelTransition_goldenMean_zero_iff true false false).mpr ⟨by simp, by simp⟩
  · rcases isZeroOne_levelTransition SymbolicDynamics.FullShift.goldenMeanMarkovMatrix 2 0
        (fun _ ↦ true) (gmCfg1 b₀ b₁) with h0 | h1
    · exact h0
    · exfalso
      have hpos := (levelTransition_goldenMean_zero_iff true b₀ b₁).mp h1
      rcases hor with rfl | rfl <;> simp at hpos

/-- **Erratum 5 concrete witnesses (Section 6, lines 1024–1053)**:
on `SymbolicDynamics.FullShift.goldenMeanMarkovMatrix` (`[[1, 1], [1, 0]]`) with `k = 2`:
1. `levelTransition goldenMeanMarkovMatrix 2 0` already maps `treeLevel 2 0 → Bool` (size `2`) to
   `treeLevel 2 1 → Bool` (size `4 ≠ 2`, refuting line 1030's "$A_0 = A$" and line 1031's label
   "$A_1$" for the $2 \times 4$ transition matrix);
2. `levelProd goldenMeanMarkovMatrix 2 1` equals `levelTransition goldenMeanMarkovMatrix 2 0`
   (reaching $L_1$), whereas `levelProd goldenMeanMarkovMatrix 2 2 = A_0 * A_1` maps into $L_2$
   (`Fintype.card = 16`, not $L_1$), giving `4` valid $\Delta_2$-labelings from root `false` to
   constant `false` on $L_2$ and `1` valid $\Delta_2$-labeling from root `true` to constant `false`
   on $L_2$. -/
theorem erratum_sec6_matrix_products_index_witness :
    Fintype.card (treeLevel 2 1 → Bool) ≠ Fintype.card Bool ∧
    (∀ rootCfg leafCfg,
      levelProd SymbolicDynamics.FullShift.goldenMeanMarkovMatrix 2 1 rootCfg leafCfg =
        levelTransition SymbolicDynamics.FullShift.goldenMeanMarkovMatrix 2 0 rootCfg leafCfg) ∧
    levelProd SymbolicDynamics.FullShift.goldenMeanMarkovMatrix 2 2 (fun _ ↦ false)
      (fun _ ↦ false) = 4 ∧
    levelProd SymbolicDynamics.FullShift.goldenMeanMarkovMatrix 2 2 (fun _ ↦ true)
      (fun _ ↦ false) = 1 := by
  have h1 : ∀ rootCfg leafCfg,
      levelProd SymbolicDynamics.FullShift.goldenMeanMarkovMatrix 2 1 rootCfg leafCfg =
        levelTransition SymbolicDynamics.FullShift.goldenMeanMarkovMatrix 2 0 rootCfg leafCfg := by
    intro rootCfg leafCfg
    rw [levelProd_succ_apply]
    classical
    rw [Finset.sum_eq_single rootCfg]
    · rw [levelProd_zero_apply, ite_eq_left rfl, one_mul]
    · intro midCfg _ hne
      rw [levelProd_zero_apply, ite_eq_right hne.symm, zero_mul]
    · intro hnot
      exact absurd (Finset.mem_univ rootCfg) hnot
  have heval : ∀ r : Bool,
      levelProd SymbolicDynamics.FullShift.goldenMeanMarkovMatrix 2 2 (fun _ ↦ r) (fun _ ↦ false) =
        ∑ p : Bool × Bool,
          levelTransition SymbolicDynamics.FullShift.goldenMeanMarkovMatrix 2 0 (fun _ ↦ r)
            (fun x ↦ if x.1 = [0] then p.1 else p.2) *
          levelTransition SymbolicDynamics.FullShift.goldenMeanMarkovMatrix 2 1
            (gmCfg1 p.1 p.2) (fun _ ↦ false) := by
    intro r
    rw [levelProd_succ_apply]
    refine (Fintype.sum_equiv levelOneBoolEquiv.symm
      (fun p ↦
        levelTransition SymbolicDynamics.FullShift.goldenMeanMarkovMatrix 2 0 (fun _ ↦ r)
            (fun x ↦ if x.1 = [0] then p.1 else p.2) *
          levelTransition SymbolicDynamics.FullShift.goldenMeanMarkovMatrix 2 1
            (gmCfg1 p.1 p.2) (fun _ ↦ false))
      (fun midCfg ↦
        levelProd SymbolicDynamics.FullShift.goldenMeanMarkovMatrix 2 1 (fun _ ↦ r) midCfg *
          levelTransition SymbolicDynamics.FullShift.goldenMeanMarkovMatrix 2 1
            midCfg (fun _ ↦ false))
      fun p ↦ ?_).symm
    dsimp only [levelOneBoolEquiv]
    rw [h1]
    rfl
  have htofalse : ∀ b₀ b₁ : Bool,
      levelTransition SymbolicDynamics.FullShift.goldenMeanMarkovMatrix 2 1
        (gmCfg1 b₀ b₁) (fun _ ↦ false) = 1 := fun b₀ b₁ ↦
    levelTransition_eq_one_iff.mpr fun x g ↦ by
      cases b₀ <;> cases b₁ <;> simp [gmCfg1]
  have hff : (fun x : treeLevel 2 1 ↦ if x.1 = [0] then false else false) = fun _ ↦ false :=
    funext fun _ ↦ ite_self false
  refine ⟨by rw [card_treeLevel_bool_eq.2.1, Fintype.card_bool]; decide, h1, ?_, ?_⟩
  · rw [heval false]
    simp only [(levelTransition_goldenMean_zero _ _).1, htofalse, mul_one, Fintype.sum_prod_type,
      Fintype.sum_bool]
    rfl
  · rw [heval true, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    simp only [hff, (levelTransition_goldenMean_zero false false).2.1,
      (levelTransition_goldenMean_zero false true).2.2 (Or.inr rfl),
      (levelTransition_goldenMean_zero true false).2.2 (Or.inl rfl),
      (levelTransition_goldenMean_zero true true).2.2 (Or.inl rfl),
      htofalse, mul_one]
    rfl

end Sec6MatrixProducts

end Papers.«arxiv_2406_13033»
