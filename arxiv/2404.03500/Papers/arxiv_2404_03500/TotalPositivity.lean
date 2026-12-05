module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lili Mu, Volkmar Welker, "Total positivity
   and two inequalities by Athanasiadis and Tzanaki", arXiv:2404.03500 (arXiv:2404.03500v1),
   https://arxiv.org/abs/2404.03500. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.TotalPositivity.Basic
public import TauCeti.LinearAlgebra.Matrix.Minor

/-!
# Total Positivity Criteria and Multiplicative Closure

Formalization under standard Lean axioms of the total positivity terminology, the consecutive
`2 × 2` minor criterion via three-term condensation, standing-assumption counterexamples, and
Cauchy–Binet multiplicative and power closure from Lili Mu and Volkmar Welker, *Total positivity
and two inequalities by Athanasiadis and Tzanaki* (`arXiv:2404.03500v1`).

In the paper's terminology (`main.tex` lines 197–201), a real matrix is called *totally positive*
(`TP`) when all of its minors are nonnegative (`Matrix.IsTotallyNonnegRect`, agreeing on square
matrices with `Matrix.IsTotallyNonneg`), and has the *`TP_r` property* when all of its `k × k`
minors for `1 ≤ k ≤ r` are nonnegative (`Matrix.IsTotallyNonnegOfOrder r`).

## Main declarations

* Paper-terminology characterizations:
  - `Papers.«arxiv-2404.03500».isTotallyNonnegRect_iff_pos_minors`
  - `Papers.«arxiv-2404.03500».isTotallyNonnegOfOrder_iff_pos_minors`
  - `Papers.«arxiv-2404.03500».isTotallyNonnegOfOrder_one_iff`
  - `Papers.«arxiv-2404.03500».pairMinor_nonneg_of_isTotallyNonnegOfOrder_two`
  - `Papers.«arxiv-2404.03500».isTotallyNonnegOfOrder_two_iff_entry_and_pairMinor`
* Three-row and three-column condensation identities:
  - `Papers.«arxiv-2404.03500».mul_pairMinor_row_condensation_right`
  - `Papers.«arxiv-2404.03500».mul_pairMinor_row_condensation_left`
  - `Papers.«arxiv-2404.03500».mul_pairMinor_col_condensation_right`
  - `Papers.«arxiv-2404.03500».mul_pairMinor_col_condensation_left`
* Consecutive `2 × 2` minor predicate and repaired criteria:
  - `Papers.«arxiv-2404.03500».HasNonnegConsecutivePairMinors`
  - `Papers.«arxiv-2404.03500».pairMinor_nonneg_of_consecutive_rows`
  - `Papers.«arxiv-2404.03500».pairMinor_nonneg_of_consecutive_cols`
  - `Papers.«arxiv-2404.03500».isTotallyNonnegOfOrder_two_iff_consecutive_of_three_le`
  - `Papers.«arxiv-2404.03500».isTotallyNonnegOfOrder_two_iff_consecutive`
  - `Papers.«arxiv-2404.03500».isTotallyNonnegOfOrder_two_square_iff_consecutive`
  - `Papers.«arxiv-2404.03500».isTotallyNonnegOfOrder_two_two_col_iff_consecutive`
  - `Papers.«arxiv-2404.03500».isTotallyNonnegOfOrder_two_succ_two_col_iff_consecutive`
* Standing-assumption counterexamples to the literal consecutive-minor statement:
  - `Papers.«arxiv-2404.03500».exists_fin_two_counterexample_consecutive_not_tp2`
  - `Papers.«arxiv-2404.03500».exists_fin_three_pos_interior_counterexample_consecutive_not_tp2`
  - `Papers.«arxiv-2404.03500».exists_fin_three_two_col_counterexample_consecutive_not_tp2`
  - `Papers.«arxiv-2404.03500».exists_fin_two_three_col_counterexample_consecutive_not_tp2`
  - `Papers.«arxiv-2404.03500».exists_fin_three_zero_interior_counterexample_consecutive_not_tp2`
* Multiplicative and power closure:
  - `Papers.«arxiv-2404.03500».isTotallyNonnegOfOrder_two_mul`
  - `Papers.«arxiv-2404.03500».isTotallyNonnegRect_mul`
  - `Papers.«arxiv-2404.03500».isTotallyNonneg_pow`
  - `Papers.«arxiv-2404.03500».isTotallyNonnegOfOrder_pow`

## Source correspondence

* `main.tex` (`arXiv:2404.03500v1`):
  - Lines 197–201 (`TP` and `TP_r` definitions) ->
    `isTotallyNonnegRect_iff_pos_minors`, `isTotallyNonnegOfOrder_iff_pos_minors`,
    `isTotallyNonnegOfOrder_one_iff`, `isTotallyNonnegOfOrder_two_iff_entry_and_pairMinor`
  - Appendix `\label{lem:consecutive}` (lines 1069–1095) ->
    `HasNonnegConsecutivePairMinors`, `mul_pairMinor_row_condensation_right`,
    `mul_pairMinor_col_condensation_right`,
    `isTotallyNonnegOfOrder_two_iff_consecutive_of_three_le`,
    `isTotallyNonnegOfOrder_two_iff_consecutive`,
    `isTotallyNonnegOfOrder_two_square_iff_consecutive`,
    `isTotallyNonnegOfOrder_two_two_col_iff_consecutive`,
    `isTotallyNonnegOfOrder_two_succ_two_col_iff_consecutive`
  - Appendix `\label{lem；product}` (lines 1097–1108) ->
    `isTotallyNonnegOfOrder_two_mul`, `isTotallyNonnegRect_mul`,
    `isTotallyNonneg_pow`, `isTotallyNonnegOfOrder_pow`

## Formalization notes

* Statement discrepancy in Appendix `\label{lem:consecutive}` (`arXiv:2404.03500v1`, `main.tex`
  lines 1069–1073): the literal statement assumes only `a_{ij} > 0` for `1 < i < n` and `1 < j < m`
  and asserts that `A ∈ ℝ^{n × m}` is `TP_2` if and only if all consecutive `2 × 2` minors are
  nonnegative. Two boundary hypotheses used tacitly in the condensation argument are needed:
  1. Entrywise nonnegativity `a_{ij} ≥ 0` for all `i, j`: without it, even for `n = m = 3` with
     strictly positive interior entry `a_{2,2} = 1 > 0` and strictly positive consecutive `2 × 2`
     minors, both `1 × 1` minors and non-consecutive `2 × 2` minors can be negative
     (`exists_fin_three_pos_interior_counterexample_consecutive_not_tp2`; see also
     `exists_fin_two_counterexample_consecutive_not_tp2` for `n = m = 2`). When `n ≥ 3` and
     `m ≥ 3`, adding `a_{ij} ≥ 0` suffices completely
     (`isTotallyNonnegOfOrder_two_iff_consecutive_of_three_le`), and likewise for square matrices
     of every size `d` (`isTotallyNonnegOfOrder_two_square_iff_consecutive`).
  2. Nonvanishing interior rows when `m = 2` (and symmetrically nonvanishing interior columns when
     `n = 2`): when `m = 2` (the `(d + 1) × 2` shape to which `\label{lem:consecutive}` is applied
     in `\label{pro:preserve}`), the condition `1 < j < 2` is vacuous, and
     `A = [[0, 1], [0, 0], [1, 0]] ∈ ℝ^{3 × 2}` has nonnegative entries and nonnegative
     consecutive `2 × 2` minors yet `det A^{1,3}_{1,2} = -1 < 0`
     (`exists_fin_three_two_col_counterexample_consecutive_not_tp2`). Requiring each interior row
     to have at least one positive entry repairs `m = 2`
     (`isTotallyNonnegOfOrder_two_iff_consecutive` and
     `isTotallyNonnegOfOrder_two_two_col_iff_consecutive`), and holds in `\label{pro:preserve}`
     because `h_1^Δ, …, h_{d-1}^Δ > 0`.
-/

@[expose] public section

open scoped Matrix BigOperators

namespace Papers.arxiv_2404_03500

/-! ### 1. Paper-terminology minor characterizations -/

section Characterizations

variable {ι κ : Type*} [PartialOrder ι] [PartialOrder κ]

/-- Over `ℝ`, rectangular total nonnegativity is equivalent to nonnegativity of all positive-order
`k × k` minors (`1 ≤ k`), since `0 × 0` minors have determinant `1 ≥ 0`. -/
theorem isTotallyNonnegRect_iff_pos_minors (A : Matrix ι κ ℝ) :
    A.IsTotallyNonnegRect ↔
      ∀ ⦃k : ℕ⦄, 1 ≤ k → ∀ ⦃rows : Fin k → ι⦄ ⦃cols : Fin k → κ⦄,
        StrictMono rows → StrictMono cols → 0 ≤ (A.submatrix rows cols).det := by
  rw [Matrix.isTotallyNonnegRect_def]
  refine ⟨fun h _ _ _ _ hr hc ↦ h hr hc, fun h k rows cols hr hc ↦ ?_⟩
  rcases k with _ | k
  · simp [Matrix.det_isEmpty]
  · exact h (Nat.succ_pos k) hr hc

/-- Over `ℝ`, order-`r` total nonnegativity is equivalent to nonnegativity of all `k × k` minors
for `1 ≤ k ≤ r`. -/
theorem isTotallyNonnegOfOrder_iff_pos_minors (r : ℕ) (A : Matrix ι κ ℝ) :
    A.IsTotallyNonnegOfOrder r ↔
      ∀ ⦃k : ℕ⦄, 1 ≤ k → k ≤ r → ∀ ⦃rows : Fin k → ι⦄ ⦃cols : Fin k → κ⦄,
        StrictMono rows → StrictMono cols → 0 ≤ (A.submatrix rows cols).det := by
  rw [Matrix.isTotallyNonnegOfOrder_def]
  refine ⟨fun h _ _ hkr _ _ hr hc ↦ h hkr hr hc, fun h k hkr rows cols hr hc ↦ ?_⟩
  rcases k with _ | k
  · simp [Matrix.det_isEmpty]
  · exact h (Nat.succ_pos k) hkr hr hc

/-- A real matrix is totally nonnegative of order `1` if and only if all of its entries are
nonnegative. -/
theorem isTotallyNonnegOfOrder_one_iff (A : Matrix ι κ ℝ) :
    A.IsTotallyNonnegOfOrder 1 ↔ ∀ i j, 0 ≤ A i j := by
  refine ⟨fun h i j ↦ h.entry_nonneg le_rfl i j, fun h ↦ ?_⟩
  rw [Matrix.isTotallyNonnegOfOrder_def]
  intro k hk rows cols _ _
  interval_cases k
  · simp [Matrix.det_isEmpty]
  · rw [Matrix.det_fin_one]
    exact h (rows 0) (cols 0)

/-- Any `2 × 2` minor on strictly increasing row and column pairs of an order-`2` totally
nonnegative matrix is nonnegative. -/
theorem pairMinor_nonneg_of_isTotallyNonnegOfOrder_two {A : Matrix ι κ ℝ}
    (hA : A.IsTotallyNonnegOfOrder 2) {i₁ i₂ : ι} {j₁ j₂ : κ}
    (hi : i₁ < i₂) (hj : j₁ < j₂) : 0 ≤ A.pairMinor (i₁, i₂) (j₁, j₂) := by
  rw [Matrix.pairMinor_eq, sub_nonneg]
  exact hA.pairMinor_nonneg le_rfl hi hj

/-- A real matrix is totally nonnegative of order `2` (`TP_2`) if and only if all of its entries
are nonnegative and every `2 × 2` minor `A.pairMinor (i₁, i₂) (j₁, j₂)` with `i₁ < i₂` and
`j₁ < j₂` is nonnegative. -/
theorem isTotallyNonnegOfOrder_two_iff_entry_and_pairMinor (A : Matrix ι κ ℝ) :
    A.IsTotallyNonnegOfOrder 2 ↔
      (∀ i j, 0 ≤ A i j) ∧
        ∀ i₁ i₂ : ι, i₁ < i₂ → ∀ j₁ j₂ : κ, j₁ < j₂ → 0 ≤ A.pairMinor (i₁, i₂) (j₁, j₂) := by
  refine ⟨fun h ↦ ⟨h.entry_nonneg (by decide),
      fun _ _ hi _ _ hj ↦ pairMinor_nonneg_of_isTotallyNonnegOfOrder_two h hi hj⟩, ?_⟩
  rintro ⟨hnn, hpair⟩
  rw [Matrix.isTotallyNonnegOfOrder_def]
  intro k hk rows cols hrows hcols
  interval_cases k
  · simp [Matrix.det_isEmpty]
  · rw [Matrix.det_fin_one]
    exact hnn (rows 0) (cols 0)
  · rw [Matrix.det_fin_two]
    have hr01 : rows 0 < rows 1 := hrows (show (0 : Fin 2) < 1 by decide)
    have hc01 : cols 0 < cols 1 := hcols (show (0 : Fin 2) < 1 by decide)
    have hp := hpair (rows 0) (rows 1) hr01 (cols 0) (cols 1) hc01
    rwa [Matrix.pairMinor_eq] at hp

end Characterizations

/-! ### 2. Three-row and three-column condensation identities -/

section CondensationIdentities

variable {ι κ R : Type*} [CommRing R]

/-- Three-row `2 × 2` minor identity pivoting on the right-column middle entry `A i₂ j₂`:
`A i₂ j₂ * det A^{i₁,i₃}_{j₁,j₂}` equals
`A i₃ j₂ * det A^{i₁,i₂}_{j₁,j₂} + A i₁ j₂ * det A^{i₂,i₃}_{j₁,j₂}`. -/
theorem mul_pairMinor_row_condensation_right (A : Matrix ι κ R) (i₁ i₂ i₃ : ι) (j₁ j₂ : κ) :
    A i₂ j₂ * A.pairMinor (i₁, i₃) (j₁, j₂) =
      A i₃ j₂ * A.pairMinor (i₁, i₂) (j₁, j₂) + A i₁ j₂ * A.pairMinor (i₂, i₃) (j₁, j₂) := by
  simp only [Matrix.pairMinor_eq]
  ring

/-- Three-row `2 × 2` minor identity pivoting on the left-column middle entry `A i₂ j₁`:
`A i₂ j₁ * det A^{i₁,i₃}_{j₁,j₂}` equals
`A i₃ j₁ * det A^{i₁,i₂}_{j₁,j₂} + A i₁ j₁ * det A^{i₂,i₃}_{j₁,j₂}`. -/
theorem mul_pairMinor_row_condensation_left (A : Matrix ι κ R) (i₁ i₂ i₃ : ι) (j₁ j₂ : κ) :
    A i₂ j₁ * A.pairMinor (i₁, i₃) (j₁, j₂) =
      A i₃ j₁ * A.pairMinor (i₁, i₂) (j₁, j₂) + A i₁ j₁ * A.pairMinor (i₂, i₃) (j₁, j₂) := by
  simp only [Matrix.pairMinor_eq]
  ring

/-- Three-column `2 × 2` minor identity pivoting on the bottom-row middle entry `A i₂ j₂`:
`A i₂ j₂ * det A^{i₁,i₂}_{j₁,j₃}` equals
`A i₂ j₃ * det A^{i₁,i₂}_{j₁,j₂} + A i₂ j₁ * det A^{i₁,i₂}_{j₂,j₃}`. -/
theorem mul_pairMinor_col_condensation_right (A : Matrix ι κ R) (i₁ i₂ : ι) (j₁ j₂ j₃ : κ) :
    A i₂ j₂ * A.pairMinor (i₁, i₂) (j₁, j₃) =
      A i₂ j₃ * A.pairMinor (i₁, i₂) (j₁, j₂) + A i₂ j₁ * A.pairMinor (i₁, i₂) (j₂, j₃) := by
  simp only [Matrix.pairMinor_eq]
  ring

/-- Three-column `2 × 2` minor identity pivoting on the top-row middle entry `A i₁ j₂`:
`A i₁ j₂ * det A^{i₁,i₂}_{j₁,j₃}` equals
`A i₁ j₃ * det A^{i₁,i₂}_{j₁,j₂} + A i₁ j₁ * det A^{i₁,i₂}_{j₂,j₃}`. -/
theorem mul_pairMinor_col_condensation_left (A : Matrix ι κ R) (i₁ i₂ : ι) (j₁ j₂ j₃ : κ) :
    A i₁ j₂ * A.pairMinor (i₁, i₂) (j₁, j₃) =
      A i₁ j₃ * A.pairMinor (i₁, i₂) (j₁, j₂) + A i₁ j₁ * A.pairMinor (i₁, i₂) (j₂, j₃) := by
  simp only [Matrix.pairMinor_eq]
  ring

end CondensationIdentities

/-! ### 3. Consecutive `2 × 2` minors and repaired criteria -/

section ConsecutiveMinors

/-- Every `2 × 2` minor of `A : Matrix (Fin n) (Fin m) ℝ` formed by two consecutive rows and two
consecutive columns is nonnegative. -/
def HasNonnegConsecutivePairMinors {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) : Prop :=
  ∀ ⦃i₁ i₂ : Fin n⦄, i₁.val + 1 = i₂.val →
    ∀ ⦃j₁ j₂ : Fin m⦄, j₁.val + 1 = j₂.val →
      0 ≤ A.pairMinor (i₁, i₂) (j₁, j₂)

theorem hasNonnegConsecutivePairMinors_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    HasNonnegConsecutivePairMinors A ↔
      ∀ ⦃i₁ i₂ : Fin n⦄, i₁.val + 1 = i₂.val →
        ∀ ⦃j₁ j₂ : Fin m⦄, j₁.val + 1 = j₂.val →
          0 ≤ A.pairMinor (i₁, i₂) (j₁, j₂) := Iff.rfl

@[simp, grind =]
theorem hasNonnegConsecutivePairMinors_transpose_iff {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    HasNonnegConsecutivePairMinors Aᵀ ↔ HasNonnegConsecutivePairMinors A := by
  refine ⟨fun h i₁ i₂ hi j₁ j₂ hj ↦ ?_, fun h j₁ j₂ hj i₁ i₂ hi ↦ ?_⟩
  · rw [← Matrix.pairMinor_transpose]
    exact h hj hi
  · rw [Matrix.pairMinor_transpose]
    exact h hi hj

/-- On `(n + 1) × (m + 1)` matrices, `HasNonnegConsecutivePairMinors` is equivalent to
nonnegativity of `A.pairMinor (i.castSucc, i.succ) (j.castSucc, j.succ)` for all `i : Fin n` and
`j : Fin m`. -/
theorem hasNonnegConsecutivePairMinors_succ_iff {n m : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (m + 1)) ℝ) :
    HasNonnegConsecutivePairMinors A ↔
      ∀ (i : Fin n) (j : Fin m), 0 ≤ A.pairMinor (i.castSucc, i.succ) (j.castSucc, j.succ) := by
  refine ⟨fun h i j ↦ h (by simp [Fin.val_castSucc]) (by simp [Fin.val_castSucc]), ?_⟩
  intro h i₁ i₂ hi j₁ j₂ hj
  let i : Fin n := ⟨i₁.val, by omega⟩
  let j : Fin m := ⟨j₁.val, by omega⟩
  have hi₁ : i₁ = i.castSucc := Fin.ext rfl
  have hi₂ : i₂ = i.succ := Fin.ext (by simp [i, hi])
  have hj₁ : j₁ = j.castSucc := Fin.ext rfl
  have hj₂ : j₂ = j.succ := Fin.ext (by simp [j, hj])
  rw [hi₁, hi₂, hj₁, hj₂]
  exact h i j

/-- On `n × 2` matrices, `HasNonnegConsecutivePairMinors` reduces to consecutive row minors on
columns `(0, 1)`. -/
theorem hasNonnegConsecutivePairMinors_two_col_iff {n : ℕ} (A : Matrix (Fin n) (Fin 2) ℝ) :
    HasNonnegConsecutivePairMinors A ↔
      ∀ ⦃i₁ i₂ : Fin n⦄, i₁.val + 1 = i₂.val → 0 ≤ A.pairMinor (i₁, i₂) (0, 1) := by
  refine ⟨fun h i₁ i₂ hi ↦ h hi rfl, fun h i₁ i₂ hi j₁ j₂ hj ↦ ?_⟩
  have hj₁ : j₁ = 0 := Fin.ext (by omega)
  have hj₂ : j₂ = 1 := Fin.ext (by omega)
  rw [hj₁, hj₂]
  exact h hi

/-- On `(d + 1) × 2` matrices, `HasNonnegConsecutivePairMinors` is equivalent to
`0 ≤ A i.castSucc 0 * A i.succ 1 - A i.castSucc 1 * A i.succ 0` for every `i : Fin d`. -/
theorem hasNonnegConsecutivePairMinors_succ_two_col_iff {d : ℕ}
    (A : Matrix (Fin (d + 1)) (Fin 2) ℝ) :
    HasNonnegConsecutivePairMinors A ↔
      ∀ i : Fin d, 0 ≤ A i.castSucc 0 * A i.succ 1 - A i.castSucc 1 * A i.succ 0 := by
  rw [hasNonnegConsecutivePairMinors_succ_iff]
  refine ⟨fun h i ↦ ?_, fun h i j ↦ ?_⟩
  · have h0 := h i 0
    rwa [show (0 : Fin 1).castSucc = (0 : Fin 2) from rfl,
      show (0 : Fin 1).succ = (1 : Fin 2) from rfl, Matrix.pairMinor_eq] at h0
  · have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    rw [show (0 : Fin 1).castSucc = (0 : Fin 2) from rfl,
      show (0 : Fin 1).succ = (1 : Fin 2) from rfl, Matrix.pairMinor_eq]
    exact h i

/-- Every `TP_2` real matrix has nonnegative consecutive `2 × 2` minors. -/
theorem IsTotallyNonnegOfOrder.hasNonnegConsecutivePairMinors {n m : ℕ}
    {A : Matrix (Fin n) (Fin m) ℝ} (hA : A.IsTotallyNonnegOfOrder 2) :
    HasNonnegConsecutivePairMinors A := by
  intro i₁ i₂ hi j₁ j₂ hj
  exact pairMinor_nonneg_of_isTotallyNonnegOfOrder_two hA
    (show i₁ < i₂ by change i₁.val < i₂.val; omega)
    (show j₁ < j₂ by change j₁.val < j₂.val; omega)

/-- **Two-column row-condensation propagation**: if columns `j₁, j₂` of `A : Matrix (Fin n) κ ℝ`
have nonnegative entries, every interior row `0 < i < n - 1` has at least one strictly positive
entry in column `j₁` or `j₂`, and all consecutive-row `2 × 2` minors on `(j₁, j₂)` are nonnegative,
then `A.pairMinor (i₁, i₂) (j₁, j₂) ≥ 0` for all `i₁ < i₂`. -/
theorem pairMinor_nonneg_of_consecutive_rows {n : ℕ} {κ : Type*} (A : Matrix (Fin n) κ ℝ)
    (j₁ j₂ : κ) (hnn : ∀ i : Fin n, 0 ≤ A i j₁ ∧ 0 ≤ A i j₂)
    (hpos : ∀ i : Fin n, 0 < i.val → i.val + 1 < n → 0 < A i j₁ ∨ 0 < A i j₂)
    (hconsec : ∀ ⦃r₁ r₂ : Fin n⦄, r₁.val + 1 = r₂.val → 0 ≤ A.pairMinor (r₁, r₂) (j₁, j₂))
    {i₁ i₂ : Fin n} (hi : i₁ < i₂) :
    0 ≤ A.pairMinor (i₁, i₂) (j₁, j₂) := by
  have hstep : ∀ (k : ℕ) {r₁ r₂ : Fin n}, r₁.val + (k + 1) = r₂.val →
      0 ≤ A.pairMinor (r₁, r₂) (j₁, j₂) := by
    intro k
    induction k with
    | zero =>
      intro r₁ r₂ hr
      exact hconsec hr
    | succ k ih =>
      intro r₁ r₂ hr
      let r_mid : Fin n := ⟨r₁.val + 1, by omega⟩
      have h1 : 0 ≤ A.pairMinor (r₁, r_mid) (j₁, j₂) := hconsec rfl
      have h2 : 0 ≤ A.pairMinor (r_mid, r₂) (j₁, j₂) := ih (by simp [r_mid]; omega)
      have hmid_pos : 0 < A r_mid j₁ ∨ 0 < A r_mid j₂ :=
        hpos r_mid (by simp [r_mid]) (by simp [r_mid]; omega)
      rcases hmid_pos with hp1 | hp2
      · have hid := mul_pairMinor_row_condensation_left A r₁ r_mid r₂ j₁ j₂
        have hrhs : 0 ≤ A r₂ j₁ * A.pairMinor (r₁, r_mid) (j₁, j₂) +
            A r₁ j₁ * A.pairMinor (r_mid, r₂) (j₁, j₂) :=
          add_nonneg (mul_nonneg (hnn r₂).1 h1) (mul_nonneg (hnn r₁).1 h2)
        rw [← hid] at hrhs
        exact nonneg_of_mul_nonneg_right hrhs hp1
      · have hid := mul_pairMinor_row_condensation_right A r₁ r_mid r₂ j₁ j₂
        have hrhs : 0 ≤ A r₂ j₂ * A.pairMinor (r₁, r_mid) (j₁, j₂) +
            A r₁ j₂ * A.pairMinor (r_mid, r₂) (j₁, j₂) :=
          add_nonneg (mul_nonneg (hnn r₂).2 h1) (mul_nonneg (hnn r₁).2 h2)
        rw [← hid] at hrhs
        exact nonneg_of_mul_nonneg_right hrhs hp2
  have hlt : i₁.val < i₂.val := hi
  exact hstep (i₂.val - i₁.val - 1) (by omega)

/-- **Two-row column-condensation propagation**: if rows `i₁, i₂` of `A : Matrix ι (Fin m) ℝ`
have nonnegative entries, every interior column `0 < j < m - 1` has at least one strictly positive
entry in row `i₁` or `i₂`, and all consecutive-column `2 × 2` minors on `(i₁, i₂)` are nonnegative,
then `A.pairMinor (i₁, i₂) (j₁, j₂) ≥ 0` for all `j₁ < j₂`. -/
theorem pairMinor_nonneg_of_consecutive_cols {m : ℕ} {ι : Type*} (A : Matrix ι (Fin m) ℝ)
    (i₁ i₂ : ι) (hnn : ∀ j : Fin m, 0 ≤ A i₁ j ∧ 0 ≤ A i₂ j)
    (hpos : ∀ j : Fin m, 0 < j.val → j.val + 1 < m → 0 < A i₁ j ∨ 0 < A i₂ j)
    (hconsec : ∀ ⦃c₁ c₂ : Fin m⦄, c₁.val + 1 = c₂.val → 0 ≤ A.pairMinor (i₁, i₂) (c₁, c₂))
    {j₁ j₂ : Fin m} (hj : j₁ < j₂) :
    0 ≤ A.pairMinor (i₁, i₂) (j₁, j₂) := by
  rw [← Matrix.pairMinor_transpose]
  refine pairMinor_nonneg_of_consecutive_rows Aᵀ i₁ i₂ hnn hpos (fun c₁ c₂ hc ↦ ?_) hj
  rw [Matrix.pairMinor_transpose]
  exact hconsec hc

/-- **Consecutive-minor `TP_2` criterion for `3 ≤ n` and `3 ≤ m`**: if
`A : Matrix (Fin n) (Fin m) ℝ` with `n, m ≥ 3` has nonnegative entries and strictly positive
interior entries (`0 < A i j` whenever `0 < i < n - 1` and `0 < j < m - 1`), then `A` is `TP_2` if
and only if all consecutive `2 × 2` minors of `A` are nonnegative. -/
theorem isTotallyNonnegOfOrder_two_iff_consecutive_of_three_le {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m)
    (A : Matrix (Fin n) (Fin m) ℝ) (hnn : ∀ i j, 0 ≤ A i j)
    (hint : ∀ i : Fin n, 0 < i.val → i.val + 1 < n →
      ∀ j : Fin m, 0 < j.val → j.val + 1 < m → 0 < A i j) :
    A.IsTotallyNonnegOfOrder 2 ↔ HasNonnegConsecutivePairMinors A := by
  refine ⟨IsTotallyNonnegOfOrder.hasNonnegConsecutivePairMinors, fun hconsec ↦ ?_⟩
  rw [isTotallyNonnegOfOrder_two_iff_entry_and_pairMinor]
  refine ⟨hnn, ?_⟩
  -- Step 1: extend consecutive columns `(c₁, c₂)` across arbitrary row pairs `r₁ < r₂`.
  have hcol_consec : ∀ (r₁ r₂ : Fin n), r₁ < r₂ →
      ∀ ⦃c₁ c₂ : Fin m⦄, c₁.val + 1 = c₂.val → 0 ≤ A.pairMinor (r₁, r₂) (c₁, c₂) := by
    intro r₁ r₂ hr c₁ c₂ hc
    refine pairMinor_nonneg_of_consecutive_rows A c₁ c₂ (fun i ↦ ⟨hnn i c₁, hnn i c₂⟩)
      (fun i hi0 hin ↦ ?_) (fun i₁ i₂ hi ↦ hconsec hi hc) hr
    by_cases hc0 : c₁.val = 0
    · exact Or.inr (hint i hi0 hin c₂ (by omega) (by omega))
    · exact Or.inl (hint i hi0 hin c₁ (by omega) (by omega))
  -- Step 2: extend across arbitrary column pairs whenever `r₁` or `r₂` is an interior row.
  have hrow_int : ∀ (r₁ r₂ : Fin n), r₁ < r₂ →
      ((0 < r₁.val ∧ r₁.val + 1 < n) ∨ (0 < r₂.val ∧ r₂.val + 1 < n)) →
      ∀ (j₁ j₂ : Fin m), j₁ < j₂ → 0 ≤ A.pairMinor (r₁, r₂) (j₁, j₂) := by
    intro r₁ r₂ hr hint_r j₁ j₂ hj
    refine pairMinor_nonneg_of_consecutive_cols A r₁ r₂ (fun j ↦ ⟨hnn r₁ j, hnn r₂ j⟩)
      (fun j hj0 hjm ↦ ?_) (fun c₁ c₂ hc ↦ hcol_consec r₁ r₂ hr hc) hj
    rcases hint_r with ⟨hr10, hr1n⟩ | ⟨hr20, hr2n⟩
    · exact Or.inl (hint r₁ hr10 hr1n j hj0 hjm)
    · exact Or.inr (hint r₂ hr20 hr2n j hj0 hjm)
  -- Step 3: handle general `i₁ < i₂`, pivoting through row `1` when `(i₁, i₂) = (0, n - 1)`.
  intro i₁ i₂ hi j₁ j₂ hj
  by_cases h_or : (0 < i₁.val ∧ i₁.val + 1 < n) ∨ (0 < i₂.val ∧ i₂.val + 1 < n)
  · exact hrow_int i₁ i₂ hi h_or j₁ j₂ hj
  · have hi₁0 : i₁.val = 0 := by
      have hlt : i₁.val < i₂.val := hi
      omega
    have hi₂n : i₂.val = n - 1 := by
      have hlt : i₁.val < i₂.val := hi
      omega
    let i_mid : Fin n := ⟨1, by omega⟩
    have hmid_int : 0 < i_mid.val ∧ i_mid.val + 1 < n := ⟨by simp [i_mid], by simp [i_mid]; omega⟩
    have hi₁_mid : i₁ < i_mid := by change i₁.val < 1; omega
    have hmid_i₂ : i_mid < i₂ := by change 1 < i₂.val; omega
    have htop := hrow_int i₁ i_mid hi₁_mid (Or.inr hmid_int) j₁ j₂ hj
    have hbot := hrow_int i_mid i₂ hmid_i₂ (Or.inl hmid_int) j₁ j₂ hj
    by_cases hp1 : 0 < A i_mid j₁
    · have hid := mul_pairMinor_row_condensation_left A i₁ i_mid i₂ j₁ j₂
      have hrhs : 0 ≤ A i₂ j₁ * A.pairMinor (i₁, i_mid) (j₁, j₂) +
          A i₁ j₁ * A.pairMinor (i_mid, i₂) (j₁, j₂) :=
        add_nonneg (mul_nonneg (hnn i₂ j₁) htop) (mul_nonneg (hnn i₁ j₁) hbot)
      rw [← hid] at hrhs
      exact nonneg_of_mul_nonneg_right hrhs hp1
    · by_cases hp2 : 0 < A i_mid j₂
      · have hid := mul_pairMinor_row_condensation_right A i₁ i_mid i₂ j₁ j₂
        have hrhs : 0 ≤ A i₂ j₂ * A.pairMinor (i₁, i_mid) (j₁, j₂) +
            A i₁ j₂ * A.pairMinor (i_mid, i₂) (j₁, j₂) :=
          add_nonneg (mul_nonneg (hnn i₂ j₂) htop) (mul_nonneg (hnn i₁ j₂) hbot)
        rw [← hid] at hrhs
        exact nonneg_of_mul_nonneg_right hrhs hp2
      · -- Here `A i_mid j₂ = 0`, so `j₂ = m - 1 > 1`; column `1` forces `A i₁ j₂ = 0`.
        have hmid_j₂_zero : A i_mid j₂ = 0 := le_antisymm (not_lt.mp hp2) (hnn i_mid j₂)
        have hj₂_last : j₂.val + 1 = m := by
          by_contra hj₂_not_last
          have hj_lt : j₁.val < j₂.val := hj
          exact hp2 (hint i_mid hmid_int.1 hmid_int.2 j₂ (by omega) (by omega))
        let j_int : Fin m := ⟨1, by omega⟩
        have hj_int_pos : 0 < A i_mid j_int :=
          hint i_mid hmid_int.1 hmid_int.2 j_int (by simp [j_int]) (by simp [j_int]; omega)
        have hj_int_lt : j_int < j₂ := by change 1 < j₂.val; omega
        have hminor_corner := hrow_int i₁ i_mid hi₁_mid (Or.inr hmid_int) j_int j₂ hj_int_lt
        rw [Matrix.pairMinor_eq, hmid_j₂_zero, mul_zero, zero_sub, neg_nonneg] at hminor_corner
        have hprod_zero : A i₁ j₂ * A i_mid j_int = 0 :=
          le_antisymm hminor_corner (mul_nonneg (hnn i₁ j₂) hj_int_pos.le)
        have hi₁_j₂_zero : A i₁ j₂ = 0 :=
          (mul_eq_zero.mp hprod_zero).resolve_right hj_int_pos.ne'
        rw [Matrix.pairMinor_eq, hi₁_j₂_zero, zero_mul, sub_zero]
        exact mul_nonneg (hnn i₁ j₁) (hnn i₂ j₂)

/-- **Sharp general consecutive-minor `TP_2` criterion**: for any `n, m : ℕ` and
`A : Matrix (Fin n) (Fin m) ℝ` with nonnegative entries, strictly positive interior entries, no
all-zero interior row (`0 < i < n - 1`), and no all-zero interior column (`0 < j < m - 1`), `A` is
`TP_2` if and only if all consecutive `2 × 2` minors of `A` are nonnegative. -/
theorem isTotallyNonnegOfOrder_two_iff_consecutive {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (hnn : ∀ i j, 0 ≤ A i j)
    (hint : ∀ i : Fin n, 0 < i.val → i.val + 1 < n →
      ∀ j : Fin m, 0 < j.val → j.val + 1 < m → 0 < A i j)
    (hrow : ∀ i : Fin n, 0 < i.val → i.val + 1 < n → ∃ j : Fin m, 0 < A i j)
    (hcol : ∀ j : Fin m, 0 < j.val → j.val + 1 < m → ∃ i : Fin n, 0 < A i j) :
    A.IsTotallyNonnegOfOrder 2 ↔ HasNonnegConsecutivePairMinors A := by
  by_cases hn3 : 3 ≤ n
  · by_cases hm3 : 3 ≤ m
    · exact isTotallyNonnegOfOrder_two_iff_consecutive_of_three_le hn3 hm3 A hnn hint
    · refine ⟨IsTotallyNonnegOfOrder.hasNonnegConsecutivePairMinors, fun hconsec ↦ ?_⟩
      rw [isTotallyNonnegOfOrder_two_iff_entry_and_pairMinor]
      refine ⟨hnn, fun i₁ i₂ hi j₁ j₂ hj ↦ ?_⟩
      have hj_lt : j₁.val < j₂.val := hj
      have hm2 : m = 2 := by omega
      refine pairMinor_nonneg_of_consecutive_rows A j₁ j₂ (fun i ↦ ⟨hnn i j₁, hnn i j₂⟩)
        (fun i hi0 hin ↦ ?_) (fun r₁ r₂ hr ↦ hconsec hr (by omega)) hi
      obtain ⟨j, hjpos⟩ := hrow i hi0 hin
      by_cases hj0 : j.val = 0
      · have hjeq : j = j₁ := Fin.ext (by omega)
        exact Or.inl (hjeq ▸ hjpos)
      · have hjeq : j = j₂ := Fin.ext (by omega)
        exact Or.inr (hjeq ▸ hjpos)
  · refine ⟨IsTotallyNonnegOfOrder.hasNonnegConsecutivePairMinors, fun hconsec ↦ ?_⟩
    rw [isTotallyNonnegOfOrder_two_iff_entry_and_pairMinor]
    refine ⟨hnn, fun i₁ i₂ hi j₁ j₂ hj ↦ ?_⟩
    have hi_lt : i₁.val < i₂.val := hi
    have hn2 : n = 2 := by omega
    refine pairMinor_nonneg_of_consecutive_cols A i₁ i₂ (fun j ↦ ⟨hnn i₁ j, hnn i₂ j⟩)
      (fun j hj0 hjm ↦ ?_) (fun c₁ c₂ hc ↦ hconsec (by omega) hc) hj
    obtain ⟨i, hipos⟩ := hcol j hj0 hjm
    by_cases hi0 : i.val = 0
    · have hieq : i = i₁ := Fin.ext (by omega)
      exact Or.inl (hieq ▸ hipos)
    · have hieq : i = i₂ := Fin.ext (by omega)
      exact Or.inr (hieq ▸ hipos)

/-- **Square consecutive-minor `TP_2` criterion**: for every `d : ℕ`, a square nonnegative real
matrix `A : Matrix (Fin d) (Fin d) ℝ` whose interior entries (`0 < i, j < d - 1`) are strictly
positive is `TP_2` if and only if all consecutive `2 × 2` minors are nonnegative. -/
theorem isTotallyNonnegOfOrder_two_square_iff_consecutive {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (hnn : ∀ i j, 0 ≤ A i j)
    (hint : ∀ i : Fin d, 0 < i.val → i.val + 1 < d →
      ∀ j : Fin d, 0 < j.val → j.val + 1 < d → 0 < A i j) :
    A.IsTotallyNonnegOfOrder 2 ↔ HasNonnegConsecutivePairMinors A :=
  isTotallyNonnegOfOrder_two_iff_consecutive A hnn hint
    (fun i hi0 hid ↦ ⟨⟨1, by omega⟩, hint i hi0 hid ⟨1, by omega⟩ (by simp) (by simp; omega)⟩)
    (fun j hj0 hjd ↦ ⟨⟨1, by omega⟩, hint ⟨1, by omega⟩ (by simp) (by simp; omega) j hj0 hjd⟩)

/-- **Two-column consecutive-minor `TP_2` criterion**: an `n × 2` nonnegative real matrix `A`
whose interior rows (`0 < i < n - 1`) are not identically zero is `TP_2` if and only if every
consecutive-row `2 × 2` minor `A.pairMinor (i₁, i₂) (0, 1)` (`i₁ + 1 = i₂`) is nonnegative. -/
theorem isTotallyNonnegOfOrder_two_two_col_iff_consecutive {n : ℕ} (A : Matrix (Fin n) (Fin 2) ℝ)
    (hnn : ∀ i j, 0 ≤ A i j)
    (hrow : ∀ i : Fin n, 0 < i.val → i.val + 1 < n → 0 < A i 0 ∨ 0 < A i 1) :
    A.IsTotallyNonnegOfOrder 2 ↔
      ∀ ⦃i₁ i₂ : Fin n⦄, i₁.val + 1 = i₂.val → 0 ≤ A.pairMinor (i₁, i₂) (0, 1) := by
  rw [← hasNonnegConsecutivePairMinors_two_col_iff]
  exact isTotallyNonnegOfOrder_two_iff_consecutive A hnn
    (fun _ _ _ j hj0 hj2 ↦ absurd hj2 (by omega))
    (fun i hi0 hin ↦ (hrow i hi0 hin).elim (fun h0 ↦ ⟨0, h0⟩) (fun h1 ↦ ⟨1, h1⟩))
    (fun j hj0 hj2 ↦ absurd hj2 (by omega))

/-- **`(d + 1) × 2` consecutive-minor `TP_2` criterion**: a `(d + 1) × 2` nonnegative real matrix
`A` whose interior rows (`0 < i < d`) satisfy `0 < A i 0 ∨ 0 < A i 1` is `TP_2` if and only if
`0 ≤ A i.castSucc 0 * A i.succ 1 - A i.castSucc 1 * A i.succ 0` for every `i : Fin d`. -/
theorem isTotallyNonnegOfOrder_two_succ_two_col_iff_consecutive {d : ℕ}
    (A : Matrix (Fin (d + 1)) (Fin 2) ℝ) (hnn : ∀ i j, 0 ≤ A i j)
    (hrow : ∀ i : Fin (d + 1), 0 < i.val → i.val + 1 < d + 1 → 0 < A i 0 ∨ 0 < A i 1) :
    A.IsTotallyNonnegOfOrder 2 ↔
      ∀ i : Fin d, 0 ≤ A i.castSucc 0 * A i.succ 1 - A i.castSucc 1 * A i.succ 0 := by
  rw [← hasNonnegConsecutivePairMinors_succ_two_col_iff,
    hasNonnegConsecutivePairMinors_two_col_iff]
  exact isTotallyNonnegOfOrder_two_two_col_iff_consecutive A hnn hrow

end ConsecutiveMinors

/-! ### 4. Counterexamples to the literal consecutive-minor statement -/

section Counterexamples

/-- For `n = m = 2`, the matrix `A` with all entries `-1` satisfies the interior-positivity
hypothesis vacuously and has nonnegative consecutive `2 × 2` minor `0`, yet fails `TP_2` because
its entries are negative. -/
theorem exists_fin_two_counterexample_consecutive_not_tp2 :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      (∀ i : Fin 2, 0 < i.val → i.val + 1 < 2 →
        ∀ j : Fin 2, 0 < j.val → j.val + 1 < 2 → 0 < A i j) ∧
      HasNonnegConsecutivePairMinors A ∧
      ¬ A.IsTotallyNonnegOfOrder 2 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (-1 : ℝ)
  refine ⟨A, fun i hi0 hi2 _ _ _ ↦ absurd hi2 (by omega), ?_, ?_⟩
  · intro i₁ i₂ _ j₁ j₂ _
    rw [Matrix.pairMinor_eq]
    norm_num [A]
  · intro hA
    have h00 : (0 : ℝ) ≤ A 0 0 := hA.entry_nonneg (by decide) 0 0
    norm_num [A] at h00

private lemma fin_two_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 :=
  (show x.val = 0 ∨ x.val = 1 by omega).imp (fun h ↦ Fin.ext h) (fun h ↦ Fin.ext h)

private def negRowPosInteriorMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => -3
    | 0, 1 => -2
    | 0, 2 => -5
    | 1, 0 => 2
    | 1, 1 => 1
    | 1, 2 => 2
    | _, 0 => 1
    | _, 1 => 1
    | _, _ => 3

/-- Non-vacuous `3 × 3` counterexample showing that entrywise nonnegativity is indispensable even
when `n = m = 3` and every interior entry is strictly positive: `A = [[-3, -2, -5], [2, 1, 2],
[1, 1, 3]]` has `A 1 1 = 1 > 0` and all four consecutive `2 × 2` minors equal to `1 > 0`, yet both
`A 0 0 = -3 < 0` and its non-consecutive `2 × 2` minor `A.pairMinor (0, 2) (0, 2) = -4 < 0` are
strictly negative, so `A` is not `TP_2`. -/
theorem exists_fin_three_pos_interior_counterexample_consecutive_not_tp2 :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ,
      (∀ i : Fin 3, 0 < i.val → i.val + 1 < 3 →
        ∀ j : Fin 3, 0 < j.val → j.val + 1 < 3 → 0 < A i j) ∧
      HasNonnegConsecutivePairMinors A ∧
      A 0 0 < 0 ∧
      A.pairMinor (0, 2) (0, 2) < 0 ∧
      ¬ A.IsTotallyNonnegOfOrder 2 := by
  refine ⟨negRowPosInteriorMatrix, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi0 hi3 j hj0 hj3
    have hi1 : i = 1 := Fin.ext (by omega)
    have hj1 : j = 1 := Fin.ext (by omega)
    subst hi1 hj1
    norm_num [negRowPosInteriorMatrix]
  · rw [hasNonnegConsecutivePairMinors_succ_iff]
    intro i j
    rcases fin_two_eq_zero_or_one i with rfl | rfl <;>
      rcases fin_two_eq_zero_or_one j with rfl | rfl <;>
      · rw [Matrix.pairMinor_eq]
        norm_num [negRowPosInteriorMatrix, Fin.val_castSucc, Fin.val_succ]
  · norm_num [negRowPosInteriorMatrix]
  · rw [Matrix.pairMinor_eq]
    norm_num [negRowPosInteriorMatrix]
  · intro hA
    have h02 := pairMinor_nonneg_of_isTotallyNonnegOfOrder_two hA
      (show (0 : Fin 3) < 2 by decide) (show (0 : Fin 3) < 2 by decide)
    rw [Matrix.pairMinor_eq] at h02
    norm_num [negRowPosInteriorMatrix] at h02

private def zeroInteriorRowTwoColMatrix : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 1 => 1
    | 2, 0 => 1
    | _, _ => 0

/-- Entrywise nonnegative `3 × 2` counterexample showing that when `m = 2` (so `1 < j < m` is
vacuous), an all-zero interior row breaks consecutive-minor propagation: `A = [[0, 1], [0, 0],
[1, 0]]` has nonnegative entries, satisfies interior positivity vacuously, and has consecutive
`2 × 2` minors `0 ≥ 0`, yet `A.pairMinor (0, 2) (0, 1) = -1 < 0`, so `A` is not `TP_2`. -/
theorem exists_fin_three_two_col_counterexample_consecutive_not_tp2 :
    ∃ A : Matrix (Fin 3) (Fin 2) ℝ,
      (∀ i j, 0 ≤ A i j) ∧
      (∀ i : Fin 3, 0 < i.val → i.val + 1 < 3 →
        ∀ j : Fin 2, 0 < j.val → j.val + 1 < 2 → 0 < A i j) ∧
      HasNonnegConsecutivePairMinors A ∧
      A.pairMinor (0, 2) (0, 1) < 0 ∧
      ¬ A.IsTotallyNonnegOfOrder 2 := by
  refine ⟨zeroInteriorRowTwoColMatrix, ?_, fun _ _ _ j _ hj2 ↦ absurd hj2 (by omega), ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [zeroInteriorRowTwoColMatrix]
  · rw [hasNonnegConsecutivePairMinors_succ_two_col_iff]
    intro i
    rcases fin_two_eq_zero_or_one i with rfl | rfl <;>
      norm_num [zeroInteriorRowTwoColMatrix, Fin.val_castSucc, Fin.val_succ]
  · rw [Matrix.pairMinor_eq]
    norm_num [zeroInteriorRowTwoColMatrix]
  · intro hA
    have h02 := pairMinor_nonneg_of_isTotallyNonnegOfOrder_two hA
      (show (0 : Fin 3) < 2 by decide) (show (0 : Fin 2) < 1 by decide)
    rw [Matrix.pairMinor_eq] at h02
    norm_num [zeroInteriorRowTwoColMatrix] at h02

/-- Entrywise nonnegative `2 × 3` counterexample (transpose of
`exists_fin_three_two_col_counterexample_consecutive_not_tp2`) showing that when `n = 2`, an
all-zero interior column breaks consecutive-minor propagation. -/
theorem exists_fin_two_three_col_counterexample_consecutive_not_tp2 :
    ∃ A : Matrix (Fin 2) (Fin 3) ℝ,
      (∀ i j, 0 ≤ A i j) ∧
      (∀ i : Fin 2, 0 < i.val → i.val + 1 < 2 →
        ∀ j : Fin 3, 0 < j.val → j.val + 1 < 3 → 0 < A i j) ∧
      HasNonnegConsecutivePairMinors A ∧
      A.pairMinor (0, 1) (0, 2) < 0 ∧
      ¬ A.IsTotallyNonnegOfOrder 2 := by
  obtain ⟨B, hBnn, _, hBconsec, hBneg, hBnot⟩ :=
    exists_fin_three_two_col_counterexample_consecutive_not_tp2
  refine ⟨Bᵀ, fun i j ↦ hBnn j i, fun i _ hi2 _ _ _ ↦ absurd hi2 (by omega),
    (hasNonnegConsecutivePairMinors_transpose_iff B).mpr hBconsec, ?_, ?_⟩
  · rwa [Matrix.pairMinor_transpose]
  · rwa [Matrix.isTotallyNonnegOfOrder_transpose_iff]

private def zeroCenterThreeMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 2 => 1
    | 1, 0 => 1
    | 2, 0 => 1
    | 2, 1 => 1
    | _, _ => 0

/-- Entrywise nonnegative `3 × 3` sharpness witness showing that interior positivity `0 < A 1 1`
cannot be weakened to merely nonzero interior rows and columns: `A = [[0, 0, 1], [1, 0, 0],
[1, 1, 0]]` has nonnegative entries, nonzero interior row and column, and nonnegative consecutive
`2 × 2` minors, yet `A 1 1 = 0` and `A.pairMinor (0, 2) (0, 2) = -1 < 0`. -/
theorem exists_fin_three_zero_interior_counterexample_consecutive_not_tp2 :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ,
      (∀ i j, 0 ≤ A i j) ∧
      (∀ i : Fin 3, 0 < i.val → i.val + 1 < 3 → ∃ j : Fin 3, 0 < A i j) ∧
      (∀ j : Fin 3, 0 < j.val → j.val + 1 < 3 → ∃ i : Fin 3, 0 < A i j) ∧
      HasNonnegConsecutivePairMinors A ∧
      A.pairMinor (0, 2) (0, 2) < 0 ∧
      ¬ A.IsTotallyNonnegOfOrder 2 := by
  refine ⟨zeroCenterThreeMatrix, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [zeroCenterThreeMatrix]
  · intro i hi0 hi3
    have hi1 : i = 1 := Fin.ext (by omega)
    subst hi1
    exact ⟨0, by norm_num [zeroCenterThreeMatrix]⟩
  · intro j hj0 hj3
    have hj1 : j = 1 := Fin.ext (by omega)
    subst hj1
    exact ⟨2, by norm_num [zeroCenterThreeMatrix]⟩
  · rw [hasNonnegConsecutivePairMinors_succ_iff]
    intro i j
    rcases fin_two_eq_zero_or_one i with rfl | rfl <;>
      rcases fin_two_eq_zero_or_one j with rfl | rfl <;>
      · rw [Matrix.pairMinor_eq]
        norm_num [zeroCenterThreeMatrix, Fin.val_castSucc, Fin.val_succ]
  · rw [Matrix.pairMinor_eq]
    norm_num [zeroCenterThreeMatrix]
  · intro hA
    have h02 := pairMinor_nonneg_of_isTotallyNonnegOfOrder_two hA
      (show (0 : Fin 3) < 2 by decide) (show (0 : Fin 3) < 2 by decide)
    rw [Matrix.pairMinor_eq] at h02
    norm_num [zeroCenterThreeMatrix] at h02

end Counterexamples

/-! ### 5. Cauchy–Binet multiplicative and power closure -/

section MultiplicativeClosure

/-- **Multiplicative closure of `TP_2` matrices** via the `2 × 2` Cauchy–Binet formula: if
`A ∈ ℝ^{n × r}` and `B ∈ ℝ^{r × m}` are `TP_2`, then their product `A * B ∈ ℝ^{n × m}` is `TP_2`. -/
theorem isTotallyNonnegOfOrder_two_mul {n r m : ℕ} {A : Matrix (Fin n) (Fin r) ℝ}
    {B : Matrix (Fin r) (Fin m) ℝ} (hA : A.IsTotallyNonnegOfOrder 2)
    (hB : B.IsTotallyNonnegOfOrder 2) : (A * B).IsTotallyNonnegOfOrder 2 := by
  rw [isTotallyNonnegOfOrder_two_iff_entry_and_pairMinor] at hA hB ⊢
  refine ⟨fun i j ↦ ?_, fun i₁ i₂ hi j₁ j₂ hj ↦ ?_⟩
  · rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hA.1 i k) (hB.1 k j)
  · rw [Matrix.pairMinor_mul]
    refine Finset.sum_nonneg fun k hk ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    exact mul_nonneg (hA.2 i₁ i₂ hi k.1 k.2 hk) (hB.2 k.1 k.2 hk j₁ j₂ hj)

/-- **Multiplicative closure of rectangular totally nonnegative (`TP`) matrices**: if
`A ∈ ℝ^{n × r}` and `B ∈ ℝ^{r × m}` have all minors nonnegative, then so does `A * B ∈ ℝ^{n × m}`.
-/
theorem isTotallyNonnegRect_mul {n r m : ℕ} {A : Matrix (Fin n) (Fin r) ℝ}
    {B : Matrix (Fin r) (Fin m) ℝ} (hA : A.IsTotallyNonnegRect)
    (hB : B.IsTotallyNonnegRect) : (A * B).IsTotallyNonnegRect :=
  hA.mul hB

/-- Nonnegative integer powers of a square totally nonnegative (`TP`) real matrix are totally
nonnegative. -/
theorem isTotallyNonneg_pow {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsTotallyNonneg)
    (k : ℕ) : (A ^ k).IsTotallyNonneg := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact Matrix.IsTotallyNonneg.one
  | succ k ih =>
    rw [pow_succ]
    exact ih.mul hA

/-- Nonnegative integer powers of a square real matrix totally nonnegative of order `r` (`TP_r`)
remain totally nonnegative of order `r`. -/
theorem isTotallyNonnegOfOrder_pow {n r : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsTotallyNonnegOfOrder r) (k : ℕ) : (A ^ k).IsTotallyNonnegOfOrder r := by
  induction k with
  | zero =>
    rw [pow_zero]
    have hone : (1 : Matrix (Fin n) (Fin n) ℝ).IsTotallyNonnegRect :=
      (Matrix.isTotallyNonnegRect_iff_isTotallyNonneg _).mpr Matrix.IsTotallyNonneg.one
    exact hone.ofOrder r
  | succ k ih =>
    rw [pow_succ]
    exact ih.mul hA

end MultiplicativeClosure

end Papers.arxiv_2404_03500
