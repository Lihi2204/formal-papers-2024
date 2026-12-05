module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Projesh Nath Choudhury, Shivangi Yadav,
   "Constructing strictly sign regular matrices of all sizes and sign patterns",
   arXiv:2411.14287, https://arxiv.org/abs/2411.14287v2, DOI: https://doi.org/10.1112/blms.70080.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_14287.BorderInsertion

/-!
# Constructive Algorithms for Strictly Sign-Regular Matrices

Constructive algorithms producing real strictly sign-regular (`SSR(ε)`) and order-`p` strictly
sign-regular (`SSR_p(ε)`) matrices of arbitrary dimensions `m × n` and prescribed sign patterns
`ε : ℕ → ℤˣ`: top-left entry perturbation of singular `n × n` `SSR_{n - 1}(ε)` matrices
(`addPerturbation`), recursive square and rectangular `SSR(ε)` matrix construction
(`ssrSquareConstruction`, `ssrConstruction`), order-`p` `SSR_p(ε)` matrix construction with
vanishing minors above order `p` (`ssrOrderConstruction`), formal witnesses for the two compiled
pseudocode discrepancies in Section 4, and concrete intended-domain benchmarks.

All results in this module are proved under standard Lean axioms.

## Main declarations

* Top-left perturbation (`add_perturbation`): `perturbationAuxMatrix`, `updateTopLeft`,
  `perturbationMinBound`, `perturbationMaxBound`, `addPerturbation`, together with `_def` and
  `_apply` lemmas, `det_contiguousSubmatrix_perturbationAuxMatrix_leading`,
  `det_perturbationAuxMatrix`, `det_contiguousSubmatrix_updateTopLeft_leading`,
  `det_updateTopLeft`, `perturbationMinBound_pos`,
  `perturbationMinBound_le_perturbationMaxBound`, `perturbationMaxBound_pos`,
  `perturbationMaxBound_ne_zero`, `isStrictlySignRegularWith_updateTopLeft_of_bounds`,
  `isStrictlySignRegularWith_addPerturbation`, and `isStrictlySignRegular_addPerturbation`.
* Constructive `m × n` `SSR(ε)` matrices (`SSR_construction`): `ssrSeedTwo`, `det_ssrSeedTwo`,
  `isStrictlySignRegularWith_ssrSeedTwo`, `addColLeftIter`,
  `isStrictlySignRegularWith_addColLeftIter_of_le`, `ssrSquareConstruction`,
  `isStrictlySignRegularWith_ssrSquareConstruction`, `ssrConstruction`,
  `isStrictlySignRegularWith_ssrConstruction`, `isStrictlySignRegular_ssrConstruction`, and
  `exists_matrix_isStrictlySignRegularWith`.
* Constructive `m × n` `SSR_p(ε)` matrices (`SSR_p_construction`):
  `hasVanishingMinorsAbove_of_cols_le`,
  `hasVanishingMinorsAbove_prependCol_linear_combination_of_above`,
  `hasVanishingMinorsAbove_addColLeft_of_above`, `hasVanishingMinorsAbove_addColLeftOfOrder`,
  `addColLeftOfOrderIter`, `isStrictlySignRegularOfOrderWith_addColLeftOfOrderIter`,
  `hasVanishingMinorsAbove_addColLeftOfOrderIter`, `ssrOrderConstruction`,
  `isStrictlySignRegularOfOrderWith_ssrOrderConstruction`,
  `isStrictlySignRegularOfOrder_ssrOrderConstruction`,
  `hasVanishingMinorsAbove_ssrOrderConstruction`,
  `not_isStrictlySignRegular_ssrOrderConstruction`, `ssrOrderConstruction_spec_of_lt_min`, and
  `exists_matrix_isStrictlySignRegularOfOrderWith_not_ssr`.
* Discrepancy witnesses and intended-domain benchmarks: `algThreeLiteralPass_discrepancy`,
  `algFourLiteralStepFive_discrepancy`, `ssrConstruction_three_four_alt_props`, and
  `ssrOrderConstruction_four_five_two_alt_props`.

## Source correspondence

* `main.tex` (`arXiv:2411.14287v2`):
  - Section 4, Algorithm 2 (`add_perturbation`, lines 545–562)
    and Appendix A (`\label{appendixA}`, lines 1095–1135) -> `perturbationAuxMatrix`,
    `updateTopLeft`, `perturbationMinBound`, `perturbationMaxBound`,
    `isStrictlySignRegularWith_updateTopLeft_of_bounds`, `addPerturbation`, and
    `isStrictlySignRegularWith_addPerturbation`.
  - Section 4, Algorithm 3 (`SSR_construction`, lines 566–621)
    and Appendix A (`\label{appendixA}`, lines 1137–1194) -> `ssrSeedTwo`, `addColLeftIter`,
    `ssrSquareConstruction`, `ssrConstruction`, `isStrictlySignRegularWith_ssrConstruction`, and
    `isStrictlySignRegular_ssrConstruction`.
  - Section 4, Algorithm 4 (`SSR_p_construction`,
    lines 623–648) and Remark 2.8 -> `addColLeftOfOrderIter`,
    `ssrOrderConstruction`, `isStrictlySignRegularOfOrderWith_ssrOrderConstruction`,
    `hasVanishingMinorsAbove_ssrOrderConstruction`, and `ssrOrderConstruction_spec_of_lt_min`.

## Formalization Notes

* `arXiv:2411.14287v2`, Section 4, Algorithm 3 (`main.tex` lines 602–615): Step 6 checks only
  `max_dim = 2` before entering the `do ... while (i < 2 * min_dim - 3)` loop in Steps 7–12.
  For `(m, n) = (2, 3)` (`min_dim = 2`, `max_dim = 3`), entering Step 7 executes one pass of
  `(addColLeft ·)ᵀ` to produce a `3 × 2` matrix, after which Step 14's `|2 - 3| = 1` call to
  `addColLeft` produces a singular `3 × 3` matrix rather than a `2 × 3` `SSR` matrix; for
  `(m, n) = (3, 3)`, `2 * min_dim - 3 = 3` passes from `(2, 2)` reach dimension `(4, 3)` rather
  than `(3, 3)` (whereas Appendix A line 1178 uses `range(1, 2*min_dim - 3)`, which executes
  `2 * (min_dim - 2)` passes). Formalized in `algThreeLiteralPass_discrepancy`; repaired in
  `ssrSquareConstruction` and `ssrConstruction` by iterating `2 * (min m n - 2)` alternating
  column-insertion/transpose steps (`d - 2` full `(d' + 2) → (d' + 3)` rounds).
* `arXiv:2411.14287v2`, Section 4, Algorithm 4 (`main.tex` lines 645–646) and Appendix A
  (`main.tex` lines 1205–1207): Step 5 calls full-width `add_col_left(A)` `|n - p|` times on the
  `m × p` `SSR(ε)` matrix `A`. When `p < m` and `n - p ≥ 2` (for instance `(m, n, p) = (3, 4, 1)`),
  the first call produces an `m × (p + 1)` matrix of rank `p` that is only `SSR_p(ε)` (not full
  `SSR`), and after the second call all `(p + 1) × (p + 1)` minors vanish, causing the leading
  `(p + 1) × (p + 1)` minor denominators in Algorithm 1 Step 6 to vanish on subsequent calls.
  Formalized in `algFourLiteralStepFive_discrepancy`; repaired in `ssrOrderConstruction` by
  iterating `addColLeftOfOrder p` (restricting column combinations to the first `p` columns, as in
  Remark 2.8).
-/

@[expose] public section

open scoped Matrix BigOperators

namespace Papers.arxiv_2411_14287

/-! ### 1. Top-left perturbation of singular `SSR_{n - 1}` square matrices -/

section Perturbation

private lemma units_int_cast_sq (u : ℤˣ) : (u : ℝ) * (u : ℝ) = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num

private lemma abs_units_int_cast (u : ℤˣ) : |(u : ℝ)| = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num

private lemma units_int_cast_eq_neg_of_ne {u v : ℤˣ} (h : u ≠ v) : (v : ℝ) = -(u : ℝ) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;>
    rcases Int.units_eq_one_or v with rfl | rfl <;> simp_all

/-- Auxiliary `n × n` matrix obtained from `A` by replacing column `0` with the first standard
basis vector `(1, 0, …, 0)ᵀ`. -/
def perturbationAuxMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if j.1 = 0 then (if i.1 = 0 then 1 else 0) else A i j

theorem perturbationAuxMatrix_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    perturbationAuxMatrix A =
      Matrix.of fun i j ↦ if j.1 = 0 then (if i.1 = 0 then 1 else 0) else A i j := rfl

@[simp, grind =]
theorem perturbationAuxMatrix_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    perturbationAuxMatrix A i j = if j.1 = 0 then (if i.1 = 0 then 1 else 0) else A i j := rfl

/-- Add a real scalar perturbation `δ` to the `(0, 0)` entry of an `n × n` matrix `A`. -/
def updateTopLeft {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (δ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i.1 = 0 ∧ j.1 = 0 then A i j + δ else A i j

theorem updateTopLeft_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (δ : ℝ) :
    updateTopLeft A δ =
      Matrix.of fun i j ↦ if i.1 = 0 ∧ j.1 = 0 then A i j + δ else A i j := rfl

@[simp, grind =]
theorem updateTopLeft_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (δ : ℝ) (i j : Fin n) :
    updateTopLeft A δ i j = if i.1 = 0 ∧ j.1 = 0 then A i j + δ else A i j := rfl

@[simp, grind =]
theorem updateTopLeft_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    updateTopLeft A 0 = A := by
  ext i j
  simp

/-- Every leading `(k + 1) × (k + 1)` principal minor of `perturbationAuxMatrix A` equals the
contiguous `k × k` minor of `A` starting at `(1, 1)` (`1` when `k = 0`). -/
theorem det_contiguousSubmatrix_perturbationAuxMatrix_leading {n k : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (hk : 0 + (k + 1) ≤ n) (hk' : 1 + k ≤ n) :
    ((perturbationAuxMatrix A).contiguousSubmatrix (k + 1) (i₀ := 0) (j₀ := 0) hk hk).det =
      (A.contiguousSubmatrix k (i₀ := 1) (j₀ := 1) hk' hk').det := by
  let M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
    (perturbationAuxMatrix A).contiguousSubmatrix (k + 1) (i₀ := 0) (j₀ := 0) hk hk
  change M.det = _
  rw [Matrix.det_succ_column M 0, Finset.sum_eq_single (0 : Fin (k + 1))]
  · have hM00 : M 0 0 = 1 := by simp [M]
    have hsub : M.submatrix (0 : Fin (k + 1)).succAbove (0 : Fin (k + 1)).succAbove =
        A.contiguousSubmatrix k (i₀ := 1) (j₀ := 1) hk' hk' := by
      ext a b
      simp [M, Nat.add_comm 1]
    rw [hM00, hsub]
    simp
  · intro a _ ha0
    have hval : a.1 ≠ 0 := fun h ↦ ha0 (Fin.ext h)
    simp [M, hval]
  · intro hmem
    exact (hmem (Finset.mem_univ 0)).elim

/-- On `(d + 1) × (d + 1)` matrices, `(perturbationAuxMatrix A).det` equals the trailing cofactor
`(A.submatrix Fin.succ Fin.succ).det`. -/
theorem det_perturbationAuxMatrix {d : ℕ} (A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :
    (perturbationAuxMatrix A).det = (A.submatrix Fin.succ Fin.succ).det := by
  have hlhs : perturbationAuxMatrix A =
      (perturbationAuxMatrix A).contiguousSubmatrix (d + 1) (i₀ := 0) (j₀ := 0)
        (by omega) (by omega) := by
    ext a b
    simp
  have hrhs : A.submatrix Fin.succ Fin.succ =
      A.contiguousSubmatrix d (i₀ := 1) (j₀ := 1) (by omega) (by omega) := by
    ext a b
    simp only [Matrix.submatrix_apply, Matrix.contiguousSubmatrix_apply]
    congr 1 <;> ext <;> simp [Nat.add_comm 1]
  rw [hlhs, hrhs]
  exact det_contiguousSubmatrix_perturbationAuxMatrix_leading A (by omega) (by omega)

/-- Multilinear determinant decomposition for any leading `(k + 1) × (k + 1)` principal minor of
`updateTopLeft A δ`. -/
theorem det_contiguousSubmatrix_updateTopLeft_leading {n k : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (δ : ℝ) (hk : 0 + (k + 1) ≤ n) :
    ((updateTopLeft A δ).contiguousSubmatrix (k + 1) (i₀ := 0) (j₀ := 0) hk hk).det =
      (A.contiguousSubmatrix (k + 1) (i₀ := 0) (j₀ := 0) hk hk).det +
        δ * ((perturbationAuxMatrix A).contiguousSubmatrix
          (k + 1) (i₀ := 0) (j₀ := 0) hk hk).det := by
  let U := (updateTopLeft A δ).contiguousSubmatrix (k + 1) (i₀ := 0) (j₀ := 0) hk hk
  let A₀ := A.contiguousSubmatrix (k + 1) (i₀ := 0) (j₀ := 0) hk hk
  let B₀ := (perturbationAuxMatrix A).contiguousSubmatrix (k + 1) (i₀ := 0) (j₀ := 0) hk hk
  change U.det = A₀.det + δ * B₀.det
  have hU : U = A₀.updateCol 0 ((fun a ↦ A₀ a 0) + δ • fun a ↦ B₀ a 0) := by
    ext a b
    rcases eq_or_ne b 0 with rfl | hb
    · simp only [U, A₀, B₀, Matrix.contiguousSubmatrix_apply, updateTopLeft_apply,
        perturbationAuxMatrix_apply, Matrix.updateCol_self, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Fin.val_zero, zero_add, and_true]
      split_ifs <;> ring
    · have hb0 : b.1 ≠ 0 := fun h ↦ hb (Fin.ext h)
      simp [U, A₀, hb, hb0]
  have hA₀ : A₀.updateCol 0 (fun a ↦ A₀ a 0) = A₀ := by
    ext a b
    rcases eq_or_ne b 0 with rfl | hb
    · simp
    · simp [hb]
  have hB₀ : A₀.updateCol 0 (fun a ↦ B₀ a 0) = B₀ := by
    ext a b
    rcases eq_or_ne b 0 with rfl | hb
    · simp
    · have hb0 : b.1 ≠ 0 := fun h ↦ hb (Fin.ext h)
      simp [A₀, B₀, hb, hb0]
  rw [hU, Matrix.det_updateCol_add, Matrix.det_updateCol_smul, hA₀, hB₀]

/-- Full determinant expansion of `updateTopLeft A δ` on `(d + 1) × (d + 1)` matrices. -/
theorem det_updateTopLeft {d : ℕ} (A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (δ : ℝ) :
    (updateTopLeft A δ).det = A.det + δ * (A.submatrix Fin.succ Fin.succ).det := by
  have hlhs : updateTopLeft A δ =
      (updateTopLeft A δ).contiguousSubmatrix (d + 1) (i₀ := 0) (j₀ := 0)
        (by omega) (by omega) := by
    ext a b
    simp
  have hA : A = A.contiguousSubmatrix (d + 1) (i₀ := 0) (j₀ := 0) (by omega) (by omega) := by
    ext a b
    simp
  have hB : perturbationAuxMatrix A =
      (perturbationAuxMatrix A).contiguousSubmatrix (d + 1) (i₀ := 0) (j₀ := 0)
        (by omega) (by omega) := by
    ext a b
    simp
  rw [hlhs, det_contiguousSubmatrix_updateTopLeft_leading, ← hA, ← hB, det_perturbationAuxMatrix]

/-- Minimum modulus of all leading `r × r` principal minors (`1 ≤ r ≤ n - 1`) of `A` and
`perturbationAuxMatrix A` when `2 ≤ n` (`0` when `n < 2`). -/
noncomputable def perturbationMinBound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  if hn : 2 ≤ n then
    (Finset.univ : Finset (Bool × Fin (n - 1))).inf'
      ⟨(false, ⟨0, by omega⟩), Finset.mem_univ _⟩ fun p ↦
      if p.1 then
        |((perturbationAuxMatrix A).contiguousSubmatrix (p.2.1 + 1) (i₀ := 0) (j₀ := 0)
          (by omega) (by omega)).det|
      else
        |(A.contiguousSubmatrix (p.2.1 + 1) (i₀ := 0) (j₀ := 0) (by omega) (by omega)).det|
  else 0

theorem perturbationMinBound_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    perturbationMinBound A =
      if hn : 2 ≤ n then
        (Finset.univ : Finset (Bool × Fin (n - 1))).inf'
          ⟨(false, ⟨0, by omega⟩), Finset.mem_univ _⟩ fun p ↦
          if p.1 then
            |((perturbationAuxMatrix A).contiguousSubmatrix (p.2.1 + 1) (i₀ := 0) (j₀ := 0)
              (by omega) (by omega)).det|
          else
            |(A.contiguousSubmatrix (p.2.1 + 1) (i₀ := 0) (j₀ := 0) (by omega) (by omega)).det|
      else 0 := rfl

/-- Maximum modulus of all leading `r × r` principal minors (`1 ≤ r ≤ n - 1`) of `A` and
`perturbationAuxMatrix A` when `2 ≤ n` (`0` when `n < 2`). -/
noncomputable def perturbationMaxBound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  if hn : 2 ≤ n then
    (Finset.univ : Finset (Bool × Fin (n - 1))).sup'
      ⟨(false, ⟨0, by omega⟩), Finset.mem_univ _⟩ fun p ↦
      if p.1 then
        |((perturbationAuxMatrix A).contiguousSubmatrix (p.2.1 + 1) (i₀ := 0) (j₀ := 0)
          (by omega) (by omega)).det|
      else
        |(A.contiguousSubmatrix (p.2.1 + 1) (i₀ := 0) (j₀ := 0) (by omega) (by omega)).det|
  else 0

theorem perturbationMaxBound_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    perturbationMaxBound A =
      if hn : 2 ≤ n then
        (Finset.univ : Finset (Bool × Fin (n - 1))).sup'
          ⟨(false, ⟨0, by omega⟩), Finset.mem_univ _⟩ fun p ↦
          if p.1 then
            |((perturbationAuxMatrix A).contiguousSubmatrix (p.2.1 + 1) (i₀ := 0) (j₀ := 0)
              (by omega) (by omega)).det|
          else
            |(A.contiguousSubmatrix (p.2.1 + 1) (i₀ := 0) (j₀ := 0) (by omega) (by omega)).det|
      else 0 := rfl

/-- Lower-bound property of `perturbationMinBound` on leading `(r'.1 + 1) × (r'.1 + 1)` minors of
`A`. -/
theorem perturbationMinBound_le_abs_det_leading {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (r' : Fin (n - 1)) {hi hj : 0 + (r'.1 + 1) ≤ n} :
    perturbationMinBound A ≤
      |(A.contiguousSubmatrix (r'.1 + 1) (i₀ := 0) (j₀ := 0) hi hj).det| := by
  have hn : 2 ≤ n := by omega
  rw [perturbationMinBound_def]
  simp only [hn, ↓reduceDIte]
  exact Finset.inf'_le _ (Finset.mem_univ (false, r'))

/-- Upper-bound property of `perturbationMaxBound` on leading `(r'.1 + 1) × (r'.1 + 1)` minors of
`perturbationAuxMatrix A`. -/
theorem abs_det_aux_leading_le_perturbationMaxBound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (r' : Fin (n - 1)) {hi hj : 0 + (r'.1 + 1) ≤ n} :
    |((perturbationAuxMatrix A).contiguousSubmatrix (r'.1 + 1) (i₀ := 0) (j₀ := 0) hi hj).det| ≤
      perturbationMaxBound A := by
  have hn : 2 ≤ n := by omega
  rw [perturbationMaxBound_def]
  simp only [hn, ↓reduceDIte]
  exact Finset.le_sup'
    (f := fun p : Bool × Fin (n - 1) ↦
      if p.1 then
        |((perturbationAuxMatrix A).contiguousSubmatrix (p.2.1 + 1) (i₀ := 0) (j₀ := 0)
          (by omega) (by omega)).det|
      else
        |(A.contiguousSubmatrix (p.2.1 + 1) (i₀ := 0) (j₀ := 0) (by omega) (by omega)).det|)
    (Finset.mem_univ (true, r'))

/-- When `2 ≤ n` and `A` is strictly sign-regular of order `n - 1` with sign pattern `ε`,
`perturbationMinBound A` is strictly positive. -/
theorem perturbationMinBound_pos {n : ℕ} {ε : ℕ → ℤˣ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hn : 2 ≤ n) (hA : A.IsStrictlySignRegularOfOrderWith (n - 1) ε) :
    0 < perturbationMinBound A := by
  rw [perturbationMinBound_def]
  simp only [hn, ↓reduceDIte]
  refine (Finset.lt_inf'_iff _).mpr ?_
  rintro ⟨_ | _, r'⟩ _
  · simp only [Bool.false_eq_true, ↓reduceIte, abs_pos]
    intro h0
    have hpos := (karlin_isStrictlySignRegularOfOrderWith_iff (n - 1) ε A).mp hA
      (Nat.succ_pos r'.1) (by omega) (i₀ := 0) (j₀ := 0) (by omega) (by omega)
    rw [h0, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  · simp only [↓reduceIte, abs_pos]
    rw [det_contiguousSubmatrix_perturbationAuxMatrix_leading A (k := r'.1) (by omega) (by omega)]
    rcases r' with ⟨_ | s, hs⟩
    · simp
    · intro h0
      have hpos := (karlin_isStrictlySignRegularOfOrderWith_iff (n - 1) ε A).mp hA
        (Nat.succ_pos s) (by omega) (i₀ := 1) (j₀ := 1) (by omega) (by omega)
      rw [h0, mul_zero] at hpos
      exact lt_irrefl 0 hpos

/-- For every square matrix `A`, `perturbationMinBound A ≤ perturbationMaxBound A`. -/
theorem perturbationMinBound_le_perturbationMaxBound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    perturbationMinBound A ≤ perturbationMaxBound A := by
  rw [perturbationMinBound_def, perturbationMaxBound_def]
  split_ifs with hn
  · let x₀ : Bool × Fin (n - 1) := (false, ⟨0, by omega⟩)
    let f : Bool × Fin (n - 1) → ℝ := fun p ↦
      if p.1 then
        |((perturbationAuxMatrix A).contiguousSubmatrix (p.2.1 + 1) (i₀ := 0) (j₀ := 0)
          (by omega) (by omega)).det|
      else
        |(A.contiguousSubmatrix (p.2.1 + 1) (i₀ := 0) (j₀ := 0) (by omega) (by omega)).det|
    exact le_trans (Finset.inf'_le f (Finset.mem_univ x₀)) (Finset.le_sup' f (Finset.mem_univ x₀))
  · exact le_rfl

/-- Whenever `2 ≤ n`, `perturbationMaxBound A` is at least `1` (hence strictly positive), as the
leading `1 × 1` minor of `perturbationAuxMatrix A` equals `1`. -/
theorem perturbationMaxBound_pos {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hn : 2 ≤ n) :
    0 < perturbationMaxBound A := by
  have h1 := abs_det_aux_leading_le_perturbationMaxBound A ⟨0, by omega⟩
    (hi := by omega) (hj := by omega)
  rw [det_contiguousSubmatrix_perturbationAuxMatrix_leading A (k := 0) (by omega) (by omega),
    Matrix.det_fin_zero, abs_one] at h1
  linarith

/-- Nonvanishing denominator guard for `perturbationMaxBound A` when `2 ≤ n`. -/
theorem perturbationMaxBound_ne_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hn : 2 ≤ n) :
    perturbationMaxBound A ≠ 0 :=
  (perturbationMaxBound_pos A hn).ne'

/-- Perturbing the `(0, 0)` entry of a singular `n × n` (`2 ≤ n`) `SSR_{n - 1}(ε)` matrix `A` by
any `δ` in `(0, λ / Λ)` when `ε (n - 1) = ε n`, or in `(-(λ / Λ), 0)` when `ε (n - 1) ≠ ε n`,
yields a full `SSR(ε)` matrix. -/
theorem isStrictlySignRegularWith_updateTopLeft_of_bounds {n : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix (Fin n) (Fin n) ℝ} {δ : ℝ} (hn : 2 ≤ n)
    (hA : A.IsStrictlySignRegularOfOrderWith (n - 1) ε) (hdet : A.det = 0)
    (hδ_eq : ε (n - 1) = ε n →
      0 < δ ∧ δ < perturbationMinBound A / perturbationMaxBound A)
    (hδ_ne : ε (n - 1) ≠ ε n →
      -(perturbationMinBound A / perturbationMaxBound A) < δ ∧ δ < 0) :
    (updateTopLeft A δ).IsStrictlySignRegularWith ε := by
  have hMax_pos : 0 < perturbationMaxBound A := perturbationMaxBound_pos A hn
  have habs_δ : |δ| * perturbationMaxBound A < perturbationMinBound A := by
    rw [← lt_div_iff₀ hMax_pos]
    by_cases hε : ε (n - 1) = ε n
    · obtain ⟨h0, hlt⟩ := hδ_eq hε
      rwa [abs_of_pos h0]
    · obtain ⟨hgt, h0⟩ := hδ_ne hε
      rw [abs_of_neg h0]
      linarith
  rw [karlin_isStrictlySignRegularWith_iff]
  intro r hr1 i₀ j₀ hi hj
  by_cases hij0 : i₀ = 0 ∧ j₀ = 0
  · rcases hij0 with ⟨rfl, rfl⟩
    rcases lt_or_eq_of_le hj with hr_lt | hr_eq
    · rcases r with _ | k
      · omega
      let r' : Fin (n - 1) := ⟨k, by omega⟩
      rw [det_contiguousSubmatrix_updateTopLeft_leading A δ hi]
      set a := (A.contiguousSubmatrix (k + 1) (i₀ := 0) (j₀ := 0) hi hi).det
      set b := ((perturbationAuxMatrix A).contiguousSubmatrix
        (k + 1) (i₀ := 0) (j₀ := 0) hi hi).det
      have ha_sign : 0 < (ε (k + 1) : ℝ) * a :=
        (karlin_isStrictlySignRegularOfOrderWith_iff (n - 1) ε A).mp hA
          (Nat.succ_pos k) (by omega) hi hi
      have ha_abs : (ε (k + 1) : ℝ) * a = |a| := by
        rw [← one_mul |a|, ← abs_units_int_cast (ε (k + 1)), ← abs_mul, abs_of_pos ha_sign]
      have ha_ge : perturbationMinBound A ≤ |a| :=
        perturbationMinBound_le_abs_det_leading A r'
      have hb_le : |b| ≤ perturbationMaxBound A :=
        abs_det_aux_leading_le_perturbationMaxBound A r'
      have hterm_abs : |(ε (k + 1) : ℝ) * (δ * b)| ≤ |δ| * perturbationMaxBound A := by
        rw [abs_mul, abs_mul, abs_units_int_cast, one_mul]
        exact mul_le_mul_of_nonneg_left hb_le (abs_nonneg δ)
      have hneg_le : -|(ε (k + 1) : ℝ) * (δ * b)| ≤ (ε (k + 1) : ℝ) * (δ * b) :=
        neg_abs_le _
      have hexpand : (ε (k + 1) : ℝ) * (a + δ * b) =
          (ε (k + 1) : ℝ) * a + (ε (k + 1) : ℝ) * (δ * b) := mul_add _ _ _
      linarith
    · have hn_r : n = r := by omega
      subst hn_r
      obtain ⟨d, hd⟩ : ∃ d, n = d + 2 := ⟨n - 2, by omega⟩
      subst hd
      have hfull : (updateTopLeft A δ).contiguousSubmatrix (d + 2) hi hj = updateTopLeft A δ := by
        ext a b
        simp
      rw [hfull, det_updateTopLeft, hdet, zero_add]
      have hsub_pos : 0 < (ε (d + 1) : ℝ) * (A.submatrix Fin.succ Fin.succ).det :=
        hA (Nat.succ_pos d) (by omega) Fin.strictMono_succ Fin.strictMono_succ
      by_cases hε : ε (d + 1) = ε (d + 2)
      · obtain ⟨hδ_pos, _⟩ := hδ_eq (by simpa using hε)
        have hrew : (ε (d + 2) : ℝ) * (δ * (A.submatrix Fin.succ Fin.succ).det) =
            δ * ((ε (d + 1) : ℝ) * (A.submatrix Fin.succ Fin.succ).det) := by
          rw [← hε]
          ring
        rw [hrew]
        exact mul_pos hδ_pos hsub_pos
      · obtain ⟨_, hδ_neg⟩ := hδ_ne (by simpa using hε)
        have hneg_cast : (ε (d + 2) : ℝ) = -(ε (d + 1) : ℝ) := units_int_cast_eq_neg_of_ne hε
        have hrew : (ε (d + 2) : ℝ) * (δ * (A.submatrix Fin.succ Fin.succ).det) =
            (-δ) * ((ε (d + 1) : ℝ) * (A.submatrix Fin.succ Fin.succ).det) := by
          rw [hneg_cast]
          ring
        rw [hrew]
        exact mul_pos (neg_pos.mpr hδ_neg) hsub_pos
  · have hr_le : r ≤ n - 1 := by omega
    have hsub : (updateTopLeft A δ).contiguousSubmatrix r hi hj =
        A.contiguousSubmatrix r hi hj := by
      ext a b
      simp only [Matrix.contiguousSubmatrix_apply, updateTopLeft_apply, ite_eq_right_iff]
      rintro ⟨ha0, hb0⟩
      exact (hij0 ⟨by omega, by omega⟩).elim
    rw [hsub]
    exact (karlin_isStrictlySignRegularOfOrderWith_iff (n - 1) ε A).mp hA hr1 hr_le hi hj

/-- Concrete top-left perturbation adding `±(λ / (2 * Λ))` to the `(0, 0)` entry of `A`, with the
sign chosen according to whether `ε (n - 1) = ε n`. -/
noncomputable def addPerturbation {n : ℕ} (ε : ℕ → ℤˣ) (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  updateTopLeft A
    ((if ε (n - 1) = ε n then 1 else -1) *
      (perturbationMinBound A / (2 * perturbationMaxBound A)))

theorem addPerturbation_def {n : ℕ} (ε : ℕ → ℤˣ) (A : Matrix (Fin n) (Fin n) ℝ) :
    addPerturbation ε A =
      updateTopLeft A
        ((if ε (n - 1) = ε n then 1 else -1) *
          (perturbationMinBound A / (2 * perturbationMaxBound A))) := rfl

/-- Correctness of `addPerturbation`: for any singular `n × n` (`2 ≤ n`) `SSR_{n - 1}(ε)` matrix
`A`, `addPerturbation ε A` is strictly sign-regular with sign pattern `ε`. -/
theorem isStrictlySignRegularWith_addPerturbation {n : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hn : 2 ≤ n)
    (hA : A.IsStrictlySignRegularOfOrderWith (n - 1) ε) (hdet : A.det = 0) :
    (addPerturbation ε A).IsStrictlySignRegularWith ε := by
  have hmin_pos : 0 < perturbationMinBound A := perturbationMinBound_pos hn hA
  have hmax_pos : 0 < perturbationMaxBound A := perturbationMaxBound_pos A hn
  have hratio_pos : 0 < perturbationMinBound A / perturbationMaxBound A :=
    div_pos hmin_pos hmax_pos
  have hhalf_eq : perturbationMinBound A / (2 * perturbationMaxBound A) =
      (perturbationMinBound A / perturbationMaxBound A) / 2 := by
    rw [div_div, mul_comm]
  refine isStrictlySignRegularWith_updateTopLeft_of_bounds hn hA hdet (fun hε ↦ ?_) (fun hε ↦ ?_)
  · simp only [hε, ↓reduceIte, one_mul, hhalf_eq]
    exact ⟨by linarith, by linarith⟩
  · simp only [hε, ↓reduceIte, neg_one_mul, hhalf_eq]
    exact ⟨by linarith, by linarith⟩

/-- Pattern-free corollary of `isStrictlySignRegularWith_addPerturbation`. -/
theorem isStrictlySignRegular_addPerturbation {n : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hn : 2 ≤ n)
    (hA : A.IsStrictlySignRegularOfOrderWith (n - 1) ε) (hdet : A.det = 0) :
    (addPerturbation ε A).IsStrictlySignRegular :=
  (isStrictlySignRegularWith_addPerturbation hn hA hdet).isStrictlySignRegular

end Perturbation

/-! ### 2. Constructive `m × n` strictly sign-regular matrices -/

section SSRConstruction

/-- Canonical `2 × 2` strictly sign-regular seed matrix for any sign pattern `ε : ℕ → ℤˣ`:
`(2, 1; 1, 1)` for `(1, 1)`, `(1, 1; 2, 1)` for `(1, -1)`, `(-2, -1; -1, -1)` for `(-1, 1)`, and
`(-1, -1; -2, -1)` for `(-1, -1)`. -/
def ssrSeedTwo (ε : ℕ → ℤˣ) : Matrix (Fin 2) (Fin 2) ℝ :=
  if ε 1 = 1 then
    if ε 2 = 1 then
      Matrix.of fun i j ↦ if i.1 = 0 ∧ j.1 = 0 then 2 else 1
    else
      Matrix.of fun i j ↦ if i.1 = 1 ∧ j.1 = 0 then 2 else 1
  else
    if ε 2 = 1 then
      Matrix.of fun i j ↦ if i.1 = 0 ∧ j.1 = 0 then -2 else -1
    else
      Matrix.of fun i j ↦ if i.1 = 1 ∧ j.1 = 0 then -2 else -1

theorem ssrSeedTwo_def (ε : ℕ → ℤˣ) :
    ssrSeedTwo ε =
      if ε 1 = 1 then
        if ε 2 = 1 then
          Matrix.of fun i j ↦ if i.1 = 0 ∧ j.1 = 0 then 2 else 1
        else
          Matrix.of fun i j ↦ if i.1 = 1 ∧ j.1 = 0 then 2 else 1
      else
        if ε 2 = 1 then
          Matrix.of fun i j ↦ if i.1 = 0 ∧ j.1 = 0 then -2 else -1
        else
          Matrix.of fun i j ↦ if i.1 = 1 ∧ j.1 = 0 then -2 else -1 := rfl

/-- The determinant of `ssrSeedTwo ε` equals `(ε 2 : ℝ)`. -/
@[simp]
theorem det_ssrSeedTwo (ε : ℕ → ℤˣ) : (ssrSeedTwo ε).det = (ε 2 : ℝ) := by
  rcases Int.units_eq_one_or (ε 1) with h1 | h1 <;>
    rcases Int.units_eq_one_or (ε 2) with h2 | h2 <;>
    · rw [Matrix.det_fin_two]
      norm_num [ssrSeedTwo, h1, h2]

/-- For every sign pattern `ε`, `ssrSeedTwo ε` is strictly sign-regular with sign pattern `ε`. -/
theorem isStrictlySignRegularWith_ssrSeedTwo (ε : ℕ → ℤˣ) :
    (ssrSeedTwo ε).IsStrictlySignRegularWith ε := by
  rw [Matrix.isStrictlySignRegularWith_finTwo_iff, det_ssrSeedTwo, units_int_cast_sq]
  refine ⟨fun i j ↦ ?_, zero_lt_one⟩
  rcases Int.units_eq_one_or (ε 1) with h1 | h1 <;>
    rcases Int.units_eq_one_or (ε 2) with h2 | h2 <;>
    fin_cases i <;> fin_cases j <;> norm_num [ssrSeedTwo, h1, h2]

/-- Pattern-free strict sign-regularity of `ssrSeedTwo ε`. -/
theorem isStrictlySignRegular_ssrSeedTwo (ε : ℕ → ℤˣ) :
    (ssrSeedTwo ε).IsStrictlySignRegular :=
  (isStrictlySignRegularWith_ssrSeedTwo ε).isStrictlySignRegular

/-- Iterated left-column extension applying `addColLeft` `k` times to an `m × n` matrix, producing
an `m × (n + k)` matrix. -/
noncomputable def addColLeftIter {m n : ℕ} :
    ∀ (k : ℕ), Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin (n + k)) ℝ
  | 0, A => A
  | k + 1, A => addColLeft (addColLeftIter k A)

@[simp, grind =]
theorem addColLeftIter_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    addColLeftIter 0 A = A := rfl

@[simp, grind =]
theorem addColLeftIter_succ {m n : ℕ} (k : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) :
    addColLeftIter (k + 1) A = addColLeft (addColLeftIter k A) := rfl

/-- When `m ≤ n`, `k`-fold application of `addColLeft` preserves `IsStrictlySignRegularWith ε`. -/
theorem isStrictlySignRegularWith_addColLeftIter_of_le {m n : ℕ} {ε : ℕ → ℤˣ}
    (k : ℕ) {A : Matrix (Fin m) (Fin n) ℝ} (hm : m ≤ n)
    (hA : A.IsStrictlySignRegularWith ε) :
    (addColLeftIter k A).IsStrictlySignRegularWith ε := by
  induction k with
  | zero => exact hA
  | succ k ih =>
    exact isStrictlySignRegularWith_addColLeft_of_le (hm.trans (Nat.le_add_right n k)) ih

private lemma isStrictlySignRegularWith_const_of_min_le_one {m n : ℕ} (hmn : min m n ≤ 1)
    (ε : ℕ → ℤˣ) :
    (Matrix.of fun (_ : Fin m) (_ : Fin n) ↦ (ε 1 : ℝ)).IsStrictlySignRegularWith ε := by
  intro k hk1 rows cols hrows hcols
  have hk_le : k ≤ min m n :=
    le_min (by simpa [Fintype.card_fin] using Fintype.card_le_of_injective rows hrows.injective)
      (by simpa [Fintype.card_fin] using Fintype.card_le_of_injective cols hcols.injective)
  have hk_eq : k = 1 := by omega
  subst hk_eq
  rw [Matrix.det_fin_one]
  simp [units_int_cast_sq]

/-- Recursive square `d × d` `SSR(ε)` matrix construction: `0` for `d = 0`, constant `(ε 1)` for
`d = 1`, `ssrSeedTwo ε` for `d = 2`, and two alternating `(addColLeft ·)ᵀ` steps followed by
`addPerturbation ε` to advance from `d + 2` to `d + 3`. -/
noncomputable def ssrSquareConstruction : ∀ (d : ℕ), (ℕ → ℤˣ) → Matrix (Fin d) (Fin d) ℝ
  | 0, _ => 0
  | 1, ε => Matrix.of fun _ _ ↦ (ε 1 : ℝ)
  | 2, ε => ssrSeedTwo ε
  | d + 3, ε =>
    addPerturbation ε ((addColLeft ((addColLeft (ssrSquareConstruction (d + 2) ε))ᵀ))ᵀ)

@[simp, grind =]
theorem ssrSquareConstruction_zero (ε : ℕ → ℤˣ) :
    ssrSquareConstruction 0 ε = 0 := rfl

@[simp, grind =]
theorem ssrSquareConstruction_one (ε : ℕ → ℤˣ) :
    ssrSquareConstruction 1 ε = Matrix.of fun _ _ ↦ (ε 1 : ℝ) := rfl

@[simp, grind =]
theorem ssrSquareConstruction_two (ε : ℕ → ℤˣ) :
    ssrSquareConstruction 2 ε = ssrSeedTwo ε := rfl

@[simp, grind =]
theorem ssrSquareConstruction_add_three (d : ℕ) (ε : ℕ → ℤˣ) :
    ssrSquareConstruction (d + 3) ε =
      addPerturbation ε ((addColLeft ((addColLeft (ssrSquareConstruction (d + 2) ε))ᵀ))ᵀ) := rfl

/-- For every dimension `d : ℕ` and sign pattern `ε : ℕ → ℤˣ`, `ssrSquareConstruction d ε` is
strictly sign-regular with sign pattern `ε`. -/
theorem isStrictlySignRegularWith_ssrSquareConstruction (d : ℕ) (ε : ℕ → ℤˣ) :
    (ssrSquareConstruction d ε).IsStrictlySignRegularWith ε := by
  match d with
  | 0 =>
    intro k hk1 rows _ hrows _
    have hk0 : k ≤ 0 := by
      simpa [Fintype.card_fin] using Fintype.card_le_of_injective rows hrows.injective
    omega
  | 1 =>
    exact isStrictlySignRegularWith_const_of_min_le_one (by decide) ε
  | k + 2 =>
    induction k with
    | zero => exact isStrictlySignRegularWith_ssrSeedTwo ε
    | succ k ih =>
      rw [ssrSquareConstruction_add_three]
      let A₁ : Matrix (Fin (k + 3)) (Fin (k + 2)) ℝ :=
        (addColLeft (ssrSquareConstruction (k + 2) ε))ᵀ
      have hA₁ : A₁.IsStrictlySignRegularWith ε :=
        (isStrictlySignRegularWith_addColLeft_of_le le_rfl ih).transpose
      let A₂ : Matrix (Fin (k + 3)) (Fin (k + 3)) ℝ := (addColLeft A₁)ᵀ
      obtain ⟨hAdd_ord, hAdd_van⟩ :=
        hasVanishingMinorsAbove_addColLeft_of_gt (Nat.lt_succ_self (k + 2)) hA₁
      have hA₂_ord : A₂.IsStrictlySignRegularOfOrderWith (k + 2) ε := hAdd_ord.transpose
      have hA₂_van : A₂.HasVanishingMinorsAbove (k + 2) := hAdd_van.transpose
      have hA₂_det : A₂.det = 0 := by
        simpa using hA₂_van (Nat.lt_succ_self (k + 2)) strictMono_id strictMono_id
      exact isStrictlySignRegularWith_addPerturbation (by omega) hA₂_ord hA₂_det

/-- Pattern-free strict sign-regularity of `ssrSquareConstruction d ε`. -/
theorem isStrictlySignRegular_ssrSquareConstruction (d : ℕ) (ε : ℕ → ℤˣ) :
    (ssrSquareConstruction d ε).IsStrictlySignRegular :=
  (isStrictlySignRegularWith_ssrSquareConstruction d ε).isStrictlySignRegular

/-- Constructive `m × n` strictly sign-regular matrix for any dimensions `m, n : ℕ` and sign
pattern `ε : ℕ → ℤˣ`: returns `0` when `m = 0 ∨ n = 0`, the constant `(ε 1)` matrix when
`min m n = 1`, and extends `ssrSquareConstruction (min m n) ε` by `|m - n|` applications of
`addColLeft` (transposed when `n < m`) when `2 ≤ min m n`. -/
noncomputable def ssrConstruction (m n : ℕ) (ε : ℕ → ℤˣ) : Matrix (Fin m) (Fin n) ℝ :=
  if m = 0 ∨ n = 0 then 0
  else if min m n = 1 then Matrix.of fun _ _ ↦ (ε 1 : ℝ)
  else if hmn : m ≤ n then
    (addColLeftIter (n - m) (ssrSquareConstruction m ε)).submatrix id (Fin.cast (by omega))
  else
    ((addColLeftIter (m - n) (ssrSquareConstruction n ε)).submatrix id (Fin.cast (by omega)))ᵀ

theorem ssrConstruction_def (m n : ℕ) (ε : ℕ → ℤˣ) :
    ssrConstruction m n ε =
      if m = 0 ∨ n = 0 then 0
      else if min m n = 1 then Matrix.of fun _ _ ↦ (ε 1 : ℝ)
      else if hmn : m ≤ n then
        (addColLeftIter (n - m) (ssrSquareConstruction m ε)).submatrix id (Fin.cast (by omega))
      else
        ((addColLeftIter (m - n) (ssrSquareConstruction n ε)).submatrix id
          (Fin.cast (by omega)))ᵀ := rfl

/-- For all dimensions `m, n : ℕ` and every sign pattern `ε : ℕ → ℤˣ`, `ssrConstruction m n ε` is
strictly sign-regular with sign pattern `ε`. -/
theorem isStrictlySignRegularWith_ssrConstruction (m n : ℕ) (ε : ℕ → ℤˣ) :
    (ssrConstruction m n ε).IsStrictlySignRegularWith ε := by
  rw [ssrConstruction_def]
  split_ifs with h0 h1 hmn
  · intro k hk1 rows cols hrows hcols
    rcases h0 with rfl | rfl
    · have hk0 : k ≤ 0 := by
        simpa [Fintype.card_fin] using Fintype.card_le_of_injective rows hrows.injective
      omega
    · have hk0 : k ≤ 0 := by
        simpa [Fintype.card_fin] using Fintype.card_le_of_injective cols hcols.injective
      omega
  · exact isStrictlySignRegularWith_const_of_min_le_one (by omega) ε
  · exact (isStrictlySignRegularWith_addColLeftIter_of_le (n - m) le_rfl
      (isStrictlySignRegularWith_ssrSquareConstruction m ε)).submatrix
      strictMono_id (fun _ _ hab ↦ hab)
  · rw [Matrix.isStrictlySignRegularWith_transpose_iff]
    exact (isStrictlySignRegularWith_addColLeftIter_of_le (m - n) le_rfl
      (isStrictlySignRegularWith_ssrSquareConstruction n ε)).submatrix
      strictMono_id (fun _ _ hab ↦ hab)

/-- For all dimensions `m, n : ℕ` and every sign pattern `ε : ℕ → ℤˣ`, `ssrConstruction m n ε` is
strictly sign-regular. -/
theorem isStrictlySignRegular_ssrConstruction (m n : ℕ) (ε : ℕ → ℤˣ) :
    (ssrConstruction m n ε).IsStrictlySignRegular :=
  (isStrictlySignRegularWith_ssrConstruction m n ε).isStrictlySignRegular

/-- Constructive existence of an `m × n` real strictly sign-regular matrix for every matrix size
and sign pattern. -/
theorem exists_matrix_isStrictlySignRegularWith (m n : ℕ) (ε : ℕ → ℤˣ) :
    ∃ A : Matrix (Fin m) (Fin n) ℝ, A.IsStrictlySignRegularWith ε :=
  ⟨ssrConstruction m n ε, isStrictlySignRegularWith_ssrConstruction m n ε⟩

end SSRConstruction

/-! ### 3. Constructive `m × n` order-`p` strictly sign-regular matrices -/

section SSROrderConstruction

private lemma det_updateCol_finset_sum_order {α : Type*} {r : ℕ}
    (B : Matrix (Fin r) (Fin r) ℝ) (j : Fin r) (s : Finset α)
    (w : α → ℝ) (v : α → Fin r → ℝ) :
    (B.updateCol j (∑ x ∈ s, w x • v x)).det =
      ∑ x ∈ s, w x * (B.updateCol j (v x)).det := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, ← zero_smul ℝ (0 : Fin r → ℝ), Matrix.det_updateCol_smul,
      zero_mul, Finset.sum_empty]
  | insert x s' hx ih =>
    rw [Finset.sum_insert hx, Matrix.det_updateCol_add, Matrix.det_updateCol_smul,
      Finset.sum_insert hx, ih]

/-- Every `m × n` matrix with `n ≤ p` has vanishing minors above order `p`. -/
theorem hasVanishingMinorsAbove_of_cols_le {m n p : ℕ} {R : Type*} [CommRing R]
    (hnp : n ≤ p) (A : Matrix (Fin m) (Fin n) R) :
    A.HasVanishingMinorsAbove p := by
  intro k hpk _ cols _ hcols
  have hkn : k ≤ n := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective cols hcols.injective
  omega

/-- Prepending any linear combination of the columns of `A` preserves
`HasVanishingMinorsAbove p`. -/
theorem hasVanishingMinorsAbove_prependCol_linear_combination_of_above {m n p : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.HasVanishingMinorsAbove p) (w : Fin n → ℝ) :
    (prependCol A (fun r ↦ ∑ j : Fin n, w j * A r j)).HasVanishingMinorsAbove p := by
  classical
  intro k hpk rows cols hrows hcols
  rcases k with _ | s
  · omega
  let c : Fin m → ℝ := fun r ↦ ∑ j : Fin n, w j * A r j
  by_cases hc0 : cols 0 = 0
  · let cols' : Fin s → Fin n := fun b ↦
      ⟨(cols b.succ).1 - 1, by
        have hpos : 0 < (cols b.succ).1 := by
          rw [← Fin.val_zero (n + 1), ← hc0]
          exact hcols (Fin.succ_pos b)
        omega⟩
    have hcols_succ : ∀ b : Fin s, cols b.succ = (cols' b).succ := fun b ↦ by
      have hpos : 0 < (cols b.succ).1 := by
        rw [← Fin.val_zero (n + 1), ← hc0]
        exact hcols (Fin.succ_pos b)
      ext
      simp [cols']
      omega
    let M : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ := (prependCol A c).submatrix rows cols
    change M.det = 0
    have hM_upd : M = M.updateCol 0
        (∑ j ∈ (Finset.univ : Finset (Fin n)), w j • fun a : Fin (s + 1) ↦ A (rows a) j) := by
      ext a b
      rcases eq_or_ne b 0 with rfl | hb
      · simp [M, hc0, c, Finset.sum_apply]
      · simp [hb]
    have hcol_sub : ∀ j : Fin n,
        M.updateCol 0 (fun a : Fin (s + 1) ↦ A (rows a) j) =
          A.submatrix rows (Fin.cons j cols') := by
      intro j
      ext a b
      refine Fin.cases ?_ (fun b' ↦ ?_) b
      · simp
      · simp [M, hcols_succ b']
    rw [hM_upd, det_updateCol_finset_sum_order]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [hcol_sub j]
    let g : Fin (s + 1) → Fin n := Fin.cons j cols'
    by_cases hinj : Function.Injective g
    · let S : Finset (Fin n) := Finset.univ.image g
      have hcard : S.card = s + 1 := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
      let g' : Fin (s + 1) → S := fun b ↦ ⟨g b, Finset.mem_image_of_mem g (Finset.mem_univ b)⟩
      have hg'_bij : Function.Bijective g' :=
        (Fintype.bijective_iff_injective_and_card g').mpr
          ⟨fun u v huv ↦ hinj (Subtype.ext_iff.mp huv), by simp [hcard]⟩
      let isoS : Fin (s + 1) ≃o S := S.orderIsoOfFin hcard
      let σ : Equiv.Perm (Fin (s + 1)) := (Equiv.ofBijective g' hg'_bij).trans isoS.toEquiv.symm
      let e : Fin (s + 1) ↪o Fin n := S.orderEmbOfFin hcard
      have hfactor : A.submatrix rows g = (A.submatrix rows e).submatrix id σ := by
        ext a b
        have hgb : (e (σ b) : Fin n) = g b := by
          change ((isoS (isoS.symm (Equiv.ofBijective g' hg'_bij b)) : S) : Fin n) = g b
          simp [g']
        simp [hgb]
      rw [hfactor, Matrix.det_permute', hA hpk hrows e.strictMono, mul_zero, mul_zero]
    · simp only [Function.Injective, not_forall] at hinj
      obtain ⟨u, v, huv_eq, huv_ne⟩ := hinj
      have hcol_eq : ∀ a, (A.submatrix rows (Fin.cons j cols')) a u =
          (A.submatrix rows (Fin.cons j cols')) a v := fun a ↦ by
        change A (rows a) (g u) = A (rows a) (g v)
        rw [huv_eq]
      rw [Matrix.det_zero_of_column_eq huv_ne hcol_eq, mul_zero]
  · have hpos0 : ∀ b : Fin (s + 1), 0 < (cols b).1 := fun b ↦ by
      have hle : (cols 0).1 ≤ (cols b).1 := hcols.monotone (Fin.zero_le b)
      have h0 : (cols 0).1 ≠ 0 := fun h ↦ hc0 (Fin.ext h)
      omega
    let cols' : Fin (s + 1) → Fin n := fun b ↦ ⟨(cols b).1 - 1, by omega⟩
    have hcols'_mono : StrictMono cols' := fun u v huv ↦ by
      have hlt : (cols u).1 < (cols v).1 := hcols huv
      have hu := hpos0 u
      have hv := hpos0 v
      change (cols u).1 - 1 < (cols v).1 - 1
      omega
    have hsub : (prependCol A c).submatrix rows cols = A.submatrix rows cols' := by
      ext a b
      have hb : cols b = (cols' b).succ := by
        have := hpos0 b
        ext
        simp [cols']
        omega
      simp [hb]
    rw [hsub]
    exact hA hpk hrows hcols'_mono

/-- `addColLeft` preserves `HasVanishingMinorsAbove p` for every `p : ℕ`. -/
theorem hasVanishingMinorsAbove_addColLeft_of_above {m n p : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.HasVanishingMinorsAbove p) :
    (addColLeft A).HasVanishingMinorsAbove p := by
  let w : Fin n → ℝ := fun j ↦
    if hj : j.1 < min m n then (-1 : ℝ) ^ j.1 * addColLeftCoeffs A ⟨j.1, hj⟩ else 0
  have hcol : addColLeftCol A = fun r ↦ ∑ j : Fin n, w j * A r j := by
    ext r
    rw [addColLeftCol_apply]
    let emb : Fin (min m n) ↪ Fin n :=
      ⟨fun i ↦ ⟨i.1, i.2.trans_le (min_le_right m n)⟩, fun a b h ↦ Fin.ext (Fin.mk.inj h)⟩
    have hmap : ∑ i : Fin (min m n),
          (-1 : ℝ) ^ i.1 * addColLeftCoeffs A i * A r ⟨i.1, i.2.trans_le (min_le_right m n)⟩ =
        ∑ j ∈ (Finset.univ : Finset (Fin (min m n))).map emb, w j * A r j := by
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [emb, w]
      split_ifs with h
      · rfl
      · exact absurd i.2 h
    rw [hmap]
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj_not ↦ ?_
    dsimp only [w]
    split_ifs with h
    · exact absurd
        (Finset.mem_map.mpr ⟨(⟨j.1, h⟩ : Fin (min m n)), Finset.mem_univ _, Fin.ext rfl⟩) hj_not
    · exact zero_mul _
  rw [addColLeft_def, hcol]
  exact hasVanishingMinorsAbove_prependCol_linear_combination_of_above hA w

/-- `addColLeftOfOrder p` preserves `HasVanishingMinorsAbove p` for every `p : ℕ`. -/
theorem hasVanishingMinorsAbove_addColLeftOfOrder {m n p : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.HasVanishingMinorsAbove p) :
    (addColLeftOfOrder p A).HasVanishingMinorsAbove p := by
  rw [addColLeftOfOrder_def]
  split_ifs with hpn
  · let B : Matrix (Fin m) (Fin p) ℝ := A.submatrix id (Fin.castLE hpn)
    let w : Fin n → ℝ := fun j ↦
      if hj : j.1 < min m p then (-1 : ℝ) ^ j.1 * addColLeftCoeffs B ⟨j.1, hj⟩ else 0
    have hcol : addColLeftCol B = fun r ↦ ∑ j : Fin n, w j * A r j := by
      ext r
      rw [addColLeftCol_apply]
      let emb : Fin (min m p) ↪ Fin n :=
        ⟨fun i ↦ ⟨i.1, (i.2.trans_le (min_le_right m p)).trans_le hpn⟩,
          fun a b h ↦ Fin.ext (Fin.mk.inj h)⟩
      have hmap : ∑ i : Fin (min m p),
            (-1 : ℝ) ^ i.1 * addColLeftCoeffs B i * B r ⟨i.1, i.2.trans_le (min_le_right m p)⟩ =
          ∑ j ∈ (Finset.univ : Finset (Fin (min m p))).map emb, w j * A r j := by
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [emb, w, B]
        split_ifs with h
        · rfl
        · exact absurd i.2 h
      rw [hmap]
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj_not ↦ ?_
      dsimp only [w]
      split_ifs with h
      · exact absurd
          (Finset.mem_map.mpr ⟨(⟨j.1, h⟩ : Fin (min m p)), Finset.mem_univ _, Fin.ext rfl⟩) hj_not
      · exact zero_mul _
    rw [hcol]
    exact hasVanishingMinorsAbove_prependCol_linear_combination_of_above hA w
  · exact hasVanishingMinorsAbove_addColLeft_of_above hA

/-- Iterated order-`p` left-column extension applying `addColLeftOfOrder p` `k` times to an
`m × n` matrix, producing an `m × (n + k)` matrix. -/
noncomputable def addColLeftOfOrderIter {m n : ℕ} (p : ℕ) :
    ∀ (k : ℕ), Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin (n + k)) ℝ
  | 0, A => A
  | k + 1, A => addColLeftOfOrder p (addColLeftOfOrderIter p k A)

@[simp, grind =]
theorem addColLeftOfOrderIter_zero {m n : ℕ} (p : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) :
    addColLeftOfOrderIter p 0 A = A := rfl

@[simp, grind =]
theorem addColLeftOfOrderIter_succ {m n : ℕ} (p k : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) :
    addColLeftOfOrderIter p (k + 1) A = addColLeftOfOrder p (addColLeftOfOrderIter p k A) := rfl

/-- When `p ≤ m` and `p ≤ n`, `k`-fold application of `addColLeftOfOrder p` preserves
`IsStrictlySignRegularOfOrderWith p ε`. -/
theorem isStrictlySignRegularOfOrderWith_addColLeftOfOrderIter {m n p : ℕ} {ε : ℕ → ℤˣ}
    (k : ℕ) {A : Matrix (Fin m) (Fin n) ℝ} (hpm : p ≤ m) (hpn : p ≤ n)
    (hA : A.IsStrictlySignRegularOfOrderWith p ε) :
    (addColLeftOfOrderIter p k A).IsStrictlySignRegularOfOrderWith p ε := by
  induction k with
  | zero => exact hA
  | succ k ih =>
    exact isStrictlySignRegularOfOrderWith_addColLeftOfOrder hpm
      (hpn.trans (Nat.le_add_right n k)) ih

/-- `k`-fold application of `addColLeftOfOrder p` preserves `HasVanishingMinorsAbove p`. -/
theorem hasVanishingMinorsAbove_addColLeftOfOrderIter {m n p : ℕ} (k : ℕ)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.HasVanishingMinorsAbove p) :
    (addColLeftOfOrderIter p k A).HasVanishingMinorsAbove p := by
  induction k with
  | zero => exact hA
  | succ _ ih => exact hasVanishingMinorsAbove_addColLeftOfOrder ih

/-- Constructive `m × n` `SSR_p(ε)` matrix: when `p ≤ m ∧ p ≤ n`, builds `ssrConstruction p p ε`,
applies `m - p` steps of `addColLeft` and transposes to obtain an `m × p` `SSR(ε)` matrix, and
applies `n - p` steps of `addColLeftOfOrder p`; falls back to `ssrConstruction m n ε` when
`¬ (p ≤ m ∧ p ≤ n)`. -/
noncomputable def ssrOrderConstruction (m n p : ℕ) (ε : ℕ → ℤˣ) : Matrix (Fin m) (Fin n) ℝ :=
  if hp : p ≤ m ∧ p ≤ n then
    let A₀ : Matrix (Fin p) (Fin p) ℝ := ssrConstruction p p ε
    let A₁ : Matrix (Fin p) (Fin m) ℝ :=
      (addColLeftIter (m - p) A₀).submatrix id (Fin.cast (by omega))
    let A₂ : Matrix (Fin m) (Fin p) ℝ := A₁ᵀ
    (addColLeftOfOrderIter p (n - p) A₂).submatrix id (Fin.cast (by omega))
  else
    ssrConstruction m n ε

theorem ssrOrderConstruction_def (m n p : ℕ) (ε : ℕ → ℤˣ) :
    ssrOrderConstruction m n p ε =
      if hp : p ≤ m ∧ p ≤ n then
        let A₀ : Matrix (Fin p) (Fin p) ℝ := ssrConstruction p p ε
        let A₁ : Matrix (Fin p) (Fin m) ℝ :=
          (addColLeftIter (m - p) A₀).submatrix id (Fin.cast (by omega))
        let A₂ : Matrix (Fin m) (Fin p) ℝ := A₁ᵀ
        (addColLeftOfOrderIter p (n - p) A₂).submatrix id (Fin.cast (by omega))
      else
        ssrConstruction m n ε := rfl

/-- For all `m, n, p : ℕ` and every sign pattern `ε : ℕ → ℤˣ`, `ssrOrderConstruction m n p ε` is
strictly sign-regular of order `p` with sign pattern `ε`. -/
theorem isStrictlySignRegularOfOrderWith_ssrOrderConstruction (m n p : ℕ) (ε : ℕ → ℤˣ) :
    (ssrOrderConstruction m n p ε).IsStrictlySignRegularOfOrderWith p ε := by
  rw [ssrOrderConstruction_def]
  split_ifs with hp
  · have hA₀ : (ssrConstruction p p ε).IsStrictlySignRegularWith ε :=
      isStrictlySignRegularWith_ssrConstruction p p ε
    have hA₁ : ((addColLeftIter (m - p) (ssrConstruction p p ε)).submatrix id
        (Fin.cast (by omega) : Fin m → Fin (p + (m - p)))).IsStrictlySignRegularWith ε :=
      (isStrictlySignRegularWith_addColLeftIter_of_le (m - p) le_rfl hA₀).submatrix
        strictMono_id (fun _ _ hab ↦ hab)
    have hA₂ : ((addColLeftIter (m - p) (ssrConstruction p p ε)).submatrix id
        (Fin.cast (by omega) : Fin m → Fin (p + (m - p))))ᵀ.IsStrictlySignRegularOfOrderWith p ε :=
      hA₁.transpose.ofOrder p
    exact (isStrictlySignRegularOfOrderWith_addColLeftOfOrderIter (n - p) hp.1 le_rfl
      hA₂).submatrix strictMono_id (fun _ _ hab ↦ hab)
  · exact (isStrictlySignRegularWith_ssrConstruction m n ε).ofOrder p

/-- Pattern-free order-`p` strict sign-regularity of `ssrOrderConstruction m n p ε`. -/
theorem isStrictlySignRegularOfOrder_ssrOrderConstruction (m n p : ℕ) (ε : ℕ → ℤˣ) :
    (ssrOrderConstruction m n p ε).IsStrictlySignRegularOfOrder p :=
  (isStrictlySignRegularOfOrderWith_ssrOrderConstruction m n p ε).isStrictlySignRegularOfOrder

/-- Every minor of `ssrOrderConstruction m n p ε` of order strictly greater than `p` vanishes. -/
theorem hasVanishingMinorsAbove_ssrOrderConstruction (m n p : ℕ) (ε : ℕ → ℤˣ) :
    (ssrOrderConstruction m n p ε).HasVanishingMinorsAbove p := by
  rw [ssrOrderConstruction_def]
  split_ifs with hp
  · let A₂ : Matrix (Fin m) (Fin p) ℝ :=
      ((addColLeftIter (m - p) (ssrConstruction p p ε)).submatrix id
        (Fin.cast (by omega) : Fin m → Fin (p + (m - p))))ᵀ
    have hA₂ : A₂.HasVanishingMinorsAbove p := hasVanishingMinorsAbove_of_cols_le le_rfl A₂
    exact (hasVanishingMinorsAbove_addColLeftOfOrderIter (n - p) hA₂).submatrix
      strictMono_id (fun _ _ hab ↦ hab)
  · intro k hpk rows cols hrows hcols
    have hkm : k ≤ m := by
      simpa [Fintype.card_fin] using Fintype.card_le_of_injective rows hrows.injective
    have hkn : k ≤ n := by
      simpa [Fintype.card_fin] using Fintype.card_le_of_injective cols hcols.injective
    omega

/-- When `p < m` and `p < n`, `ssrOrderConstruction m n p ε` has vanishing `(p + 1) × (p + 1)`
minors and is therefore not fully strictly sign-regular. -/
theorem not_isStrictlySignRegular_ssrOrderConstruction {m n p : ℕ} (hpm : p < m) (hpn : p < n)
    (ε : ℕ → ℤˣ) :
    ¬ (ssrOrderConstruction m n p ε).IsStrictlySignRegular := by
  rintro ⟨η, hSSR⟩
  let rows : Fin (p + 1) → Fin m := Fin.castLE hpm
  let cols : Fin (p + 1) → Fin n := Fin.castLE hpn
  have hpos := hSSR (Nat.succ_pos p) (rows := rows) (cols := cols)
    (fun _ _ hab ↦ hab) (fun _ _ hab ↦ hab)
  have hzero := hasVanishingMinorsAbove_ssrOrderConstruction m n p ε (Nat.lt_succ_self p)
    (rows := rows) (cols := cols) (fun _ _ hab ↦ hab) (fun _ _ hab ↦ hab)
  rw [hzero, mul_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Full specification of `ssrOrderConstruction` in the strictly-submaximal regime `p < min m n`:
the constructed `m × n` matrix is `SSR_p(ε)`, has vanishing minors above order `p`, and is not
fully strictly sign-regular. -/
theorem ssrOrderConstruction_spec_of_lt_min {m n p : ℕ} (hp : p < min m n) (ε : ℕ → ℤˣ) :
    (ssrOrderConstruction m n p ε).IsStrictlySignRegularOfOrderWith p ε ∧
      (ssrOrderConstruction m n p ε).HasVanishingMinorsAbove p ∧
      ¬ (ssrOrderConstruction m n p ε).IsStrictlySignRegular :=
  ⟨isStrictlySignRegularOfOrderWith_ssrOrderConstruction m n p ε,
   hasVanishingMinorsAbove_ssrOrderConstruction m n p ε,
   not_isStrictlySignRegular_ssrOrderConstruction (lt_min_iff.mp hp).1 (lt_min_iff.mp hp).2 ε⟩

/-- Constructive existence of an `m × n` matrix that is strictly sign-regular of order `p` with
sign pattern `ε` and not fully strictly sign-regular whenever `p < min m n`. -/
theorem exists_matrix_isStrictlySignRegularOfOrderWith_not_ssr {m n p : ℕ} (hp : p < min m n)
    (ε : ℕ → ℤˣ) :
    ∃ A : Matrix (Fin m) (Fin n) ℝ,
      A.IsStrictlySignRegularOfOrderWith p ε ∧
        A.HasVanishingMinorsAbove p ∧ ¬ A.IsStrictlySignRegular :=
  ⟨ssrOrderConstruction m n p ε, ssrOrderConstruction_spec_of_lt_min hp ε⟩

end SSROrderConstruction

/-! ### 4. Compiled-pseudocode discrepancy witnesses and intended-domain benchmarks -/

section DiscrepanciesAndBenchmarks

/-- Witness for the loop-bound discrepancy in rectangular and square dimension progression:
for `(m, n) = (2, 3)` (`2 * min 2 3 - 3 = 1`), executing `1` pass of `(addColLeft ·)ᵀ` on
`ssrSeedTwo 1` produces a `3 × 2` matrix `M₁` for which one subsequent `addColLeft` step yields a
singular `3 × 3` matrix `M₂` (`M₂.det = 0`, `¬ M₂.IsStrictlySignRegular`); and for
`(m, n) = (3, 3)`, iterating `(r, c) ↦ (c + 1, r)` from `(2, 2)` reaches `(4, 3)` after
`2 * min 3 3 - 3 = 3` passes and `(3, 3)` after `2 * (min 3 3 - 2) = 2` passes. -/
theorem algThreeLiteralPass_discrepancy :
    let M₁ : Matrix (Fin 3) (Fin 2) ℝ := (addColLeft (ssrSeedTwo 1))ᵀ
    let M₂ : Matrix (Fin 3) (Fin 3) ℝ := addColLeft M₁
    M₁.IsStrictlySignRegularWith 1 ∧
      M₂.det = 0 ∧
      ¬ M₂.IsStrictlySignRegular ∧
      Nat.iterate (fun p : ℕ × ℕ ↦ (p.2 + 1, p.1)) (2 * min 3 3 - 3) (2, 2) = (4, 3) ∧
      Nat.iterate (fun p : ℕ × ℕ ↦ (p.2 + 1, p.1)) (2 * (min 3 3 - 2)) (2, 2) = (3, 3) := by
  dsimp only
  let M₁ : Matrix (Fin 3) (Fin 2) ℝ := (addColLeft (ssrSeedTwo 1))ᵀ
  let M₂ : Matrix (Fin 3) (Fin 3) ℝ := addColLeft M₁
  have hM₁ : M₁.IsStrictlySignRegularWith 1 :=
    (isStrictlySignRegularWith_addColLeft_of_le le_rfl
      (isStrictlySignRegularWith_ssrSeedTwo 1)).transpose
  have hdet : M₂.det = 0 := by
    have hvan := hasVanishingMinorsAbove_addColLeft M₁
    simpa using hvan (by decide : 2 < 3) strictMono_id strictMono_id
  have hnot_ssr : ¬ M₂.IsStrictlySignRegular :=
    fun hSSR ↦ hSSR.det_ne_zero (by decide) hdet
  exact ⟨hM₁, hdet, hnot_ssr, rfl, rfl⟩

/-- Witness for repeated full-width `addColLeft` on an `m × p` `SSR` matrix when `p < m` and
`n - p ≥ 2` (`(m, n, p) = (3, 4, 1)`, `ε = 1`): starting from the `3 × 1` `SSR(1)` matrix
`B₀ := (addColLeft (addColLeft (ssrConstruction 1 1 1)))ᵀ`, both `B₁ := addColLeft B₀` (`3 × 2`)
and `B₂ := addColLeft B₁` (`3 × 3`) fail to be strictly sign-regular, and every `2 × 2`
leading-column contiguous minor of `B₂` vanishes. -/
theorem algFourLiteralStepFive_discrepancy :
    let B₀ : Matrix (Fin 3) (Fin 1) ℝ :=
      (addColLeft (addColLeft (ssrConstruction 1 1 1)))ᵀ
    let B₁ : Matrix (Fin 3) (Fin 2) ℝ := addColLeft B₀
    let B₂ : Matrix (Fin 3) (Fin 3) ℝ := addColLeft B₁
    B₀.IsStrictlySignRegularWith 1 ∧
      ¬ B₁.IsStrictlySignRegular ∧
      ¬ B₂.IsStrictlySignRegular ∧
      ∀ (i₀ : ℕ) (hi : i₀ + 2 ≤ 3) (hj : 0 + 2 ≤ 3),
        (B₂.contiguousSubmatrix 2 hi hj).det = 0 := by
  dsimp only
  let B₀ : Matrix (Fin 3) (Fin 1) ℝ :=
    (addColLeft (addColLeft (ssrConstruction 1 1 1)))ᵀ
  let B₁ : Matrix (Fin 3) (Fin 2) ℝ := addColLeft B₀
  let B₂ : Matrix (Fin 3) (Fin 3) ℝ := addColLeft B₁
  have hB₀ : B₀.IsStrictlySignRegularWith 1 :=
    (isStrictlySignRegularWith_addColLeft_of_le (by decide)
      (isStrictlySignRegularWith_addColLeft_of_le (by decide)
        (isStrictlySignRegularWith_ssrConstruction 1 1 1))).transpose
  have hB₁_van : B₁.HasVanishingMinorsAbove 1 := hasVanishingMinorsAbove_addColLeft B₀
  have hB₂_van : B₂.HasVanishingMinorsAbove 1 := hasVanishingMinorsAbove_addColLeft_of_above hB₁_van
  have hB₁_not : ¬ B₁.IsStrictlySignRegular := by
    rintro ⟨η, hSSR⟩
    let rows : Fin 2 → Fin 3 := Fin.castLE (by decide)
    have hpos := hSSR (by decide : 1 ≤ 2) (rows := rows) (cols := id)
      (fun _ _ hab ↦ hab) strictMono_id
    have hzero := hB₁_van (by decide : 1 < 2) (rows := rows) (cols := id)
      (fun _ _ hab ↦ hab) strictMono_id
    rw [hzero, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  have hB₂_not : ¬ B₂.IsStrictlySignRegular := by
    rintro ⟨η, hSSR⟩
    have hpos := hSSR.det_sign (by decide)
    have hzero : B₂.det = 0 := by
      simpa using hB₂_van (by decide : 1 < 3) strictMono_id strictMono_id
    rw [hzero, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  refine ⟨hB₀, hB₁_not, hB₂_not, fun i₀ hi hj ↦ ?_⟩
  exact hB₂_van (by decide : 1 < 2)
    (rows := fun a : Fin 2 ↦ ⟨i₀ + a.1, by omega⟩)
    (cols := fun b : Fin 2 ↦ ⟨0 + b.1, by omega⟩)
    (fun u v huv ↦ by change i₀ + u.1 < i₀ + v.1; omega)
    (fun u v huv ↦ by change 0 + u.1 < 0 + v.1; omega)

/-- Intended-domain `3 × 4` non-vacuity benchmark: `ssrConstruction 3 4` with the alternating sign
pattern `k ↦ (-1) ^ (k - 1)` is strictly sign-regular with that sign pattern and is not totally
positive. -/
theorem ssrConstruction_three_four_alt_props :
    let A := ssrConstruction 3 4 (fun k ↦ (-1) ^ (k - 1))
    A.IsStrictlySignRegularWith (fun k ↦ (-1) ^ (k - 1)) ∧ ¬ A.IsTotallyPositive := by
  dsimp only
  let ε : ℕ → ℤˣ := fun k ↦ (-1) ^ (k - 1)
  let A : Matrix (Fin 3) (Fin 4) ℝ := ssrConstruction 3 4 ε
  have hA : A.IsStrictlySignRegularWith ε := isStrictlySignRegularWith_ssrConstruction 3 4 ε
  refine ⟨hA, fun hTP ↦ ?_⟩
  have hA1 : A.IsStrictlySignRegularWith 1 :=
    (Matrix.isStrictlySignRegularWith_one_iff_isTotallyPositive A).mpr hTP
  let rows : Fin 2 → Fin 3 := Fin.castLE (by decide)
  let cols : Fin 2 → Fin 4 := Fin.castLE (by decide)
  have hneg := hA (by decide : 1 ≤ 2) (rows := rows) (cols := cols)
    (fun _ _ hab ↦ hab) (fun _ _ hab ↦ hab)
  have hpos := hA1 (by decide : 1 ≤ 2) (rows := rows) (cols := cols)
    (fun _ _ hab ↦ hab) (fun _ _ hab ↦ hab)
  norm_num [ε] at hneg hpos
  linarith

/-- Intended-domain `4 × 5` order-`2` non-vacuity benchmark: `ssrOrderConstruction 4 5 2` with the
alternating sign pattern `k ↦ (-1) ^ (k - 1)` is strictly sign-regular of order `2` with that sign
pattern, has vanishing minors above order `2`, and is not fully strictly sign-regular. -/
theorem ssrOrderConstruction_four_five_two_alt_props :
    let A := ssrOrderConstruction 4 5 2 (fun k ↦ (-1) ^ (k - 1))
    A.IsStrictlySignRegularOfOrderWith 2 (fun k ↦ (-1) ^ (k - 1)) ∧
      A.HasVanishingMinorsAbove 2 ∧ ¬ A.IsStrictlySignRegular :=
  ssrOrderConstruction_spec_of_lt_min (by decide : 2 < min 4 5) (fun k ↦ (-1) ^ (k - 1))

end DiscrepanciesAndBenchmarks

end Papers.arxiv_2411_14287
