module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Projesh Nath Choudhury, Shivangi Yadav,
   "Sign regularity preserving linear operators", arXiv:2408.02428,
   https://arxiv.org/abs/2408.02428, DOI: https://doi.org/10.1112/blms.70209. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_02428.MonomialAction
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Test Matrices, Leading-Submatrix Restriction, and Rank-One Factorization

Shared test-matrix, induction-restriction, and rank-`1` factorization infrastructure for
classifying linear preservers of sign-regular and strictly sign-regular matrices:

* All-ones matrix `onesMatrix` and entry/corner/row/column test perturbations
  (`scaleEntry`, `scaleTwoEntries`, `topRowAsymOnes`, `scaleRow`,
  `scaleCol`), together with their sign-regularity certificates.
* Entrywise evaluation formula `monomial_apply_of_single_eq` for weighted-permutation
  monomial operators on `Matrix (Fin m) (Fin n) ℝ`.
* Leading-submatrix preserver restriction `restrictLeading` via `Matrix.padZero` and its
  action and preserver-invariance theorems (`restrictLeading_single`,
  `submatrix_castAdd_apply_eq_restrictLeading`,
  `apply_padZero_eq_padZero_restrictLeading`, `image_restrictLeading_eq_of_padZero`).
* Rank-`1` characterization via vanishing `2 × 2` minors (`rank_eq_one_iff_mul_eq`) and
  positive-diagonal factorization of identity-permutation monomial maps
  (`eq_diagEquivLin_of_fixing_perm_of_pairMinor_zero`).

## Main declarations

* Test matrices: `onesMatrix`, `isSignRegularWith_onesMatrix`,
  `isSignRegular_onesMatrix`, `scaleEntry`,
  `isSignRegularWith_scaleEntry_topLeft_onesMatrix`,
  `isSignRegularWith_scaleEntry_botRight_onesMatrix`,
  `isSignRegularWith_scaleEntry_topRight_onesMatrix`,
  `isSignRegularWith_scaleEntry_botLeft_onesMatrix`,
  `isSignRegular_scaleEntry_corner_onesMatrix`, `scaleTwoEntries`,
  `isSignRegular_scaleTwoEntries_diagCorners_onesMatrix`,
  `isSignRegular_scaleTwoEntries_antiDiagCorners_onesMatrix`,
  `topRowAsymOnes`, `isSignRegular_topRowAsymOnes`, `scaleRow`,
  `scaleCol`, `isSignRegularWith_scaleRow_onesMatrix`,
  `isSignRegular_scaleRow_onesMatrix`, `isSignRegularWith_scaleCol_onesMatrix`,
  `isSignRegular_scaleCol_onesMatrix`.
* Monomial action & leading restriction: `monomial_apply_of_single_eq`,
  `restrictLeading`, `restrictLeading_single`,
  `submatrix_castAdd_apply_eq_restrictLeading`,
  `apply_padZero_eq_padZero_restrictLeading`, `image_restrictLeading_eq_of_padZero`,
  `image_restrictLeading_isSignRegularOfOrder`, `image_restrictLeading_isSignRegular`,
  `image_restrictLeading_isSignRegularOfOrderWith`,
  `image_restrictLeading_isSignRegularWith`.
* Rank-`1` & diagonal factorization: `rank_eq_one_iff_mul_eq`,
  `eq_diagEquivLin_of_fixing_perm_of_pairMinor_zero`.

## Source correspondence

* `SR-LPP-BLMS-R3.tex` (`arXiv:2408.02428`):
  - Section 2–3 `J`, `J(c)`, corner, row, and column test matrices ->
    `onesMatrix`, `scaleEntry`, `scaleTwoEntries`, `topRowAsymOnes`,
    `scaleRow`, `scaleCol`
  - Induction step `padZero` restriction to the leading `(n - 1) × (n - 1)` submatrix ->
    `restrictLeading`, `image_restrictLeading_eq_of_padZero`
  - Rank-`1` `2 × 2` minor factorization `L = diagEquivLin d₁ d₂` ->
    `rank_eq_one_iff_mul_eq`, `eq_diagEquivLin_of_fixing_perm_of_pairMinor_zero`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_02428

open Matrix
open scoped Matrix BigOperators

/-! ### 1. All-ones matrix `J`, perturbed test matrices `J(c)`, and sign regularity -/

section TestMatrices

/-- The `m × n` real all-ones matrix `J_{m × n}`. -/
def onesMatrix (m n : ℕ) : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun _ _ ↦ 1

theorem onesMatrix_def (m n : ℕ) : onesMatrix m n = Matrix.of fun _ _ ↦ 1 := rfl

@[simp, grind =] theorem onesMatrix_apply (m n : ℕ) (i : Fin m) (j : Fin n) :
    onesMatrix m n i j = 1 := rfl

@[simp] theorem onesMatrix_transpose (m n : ℕ) : (onesMatrix m n)ᵀ = onesMatrix n m := rfl

private lemma det_const_one_eq_zero {k : ℕ} (hk : 2 ≤ k) :
    (Matrix.of fun (_ _ : Fin k) ↦ (1 : ℝ)).det = 0 :=
  det_zero_of_row_eq (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩)
    (Fin.ne_of_val_ne (by simp)) rfl

/-- `onesMatrix m n` belongs to `IsSignRegularWith ε` for any pattern `ε` with `ε 1 = 1`. -/
theorem isSignRegularWith_onesMatrix (m n : ℕ) {ε : ℕ → ℤˣ} (hε : ε 1 = 1) :
    (onesMatrix m n).IsSignRegularWith ε := by
  intro k hk1 rows cols _ _
  by_cases hk : k = 1
  · subst hk; simp [hε]
  · have hsub : (onesMatrix m n).submatrix rows cols = Matrix.of fun _ _ ↦ 1 := rfl
    rw [hsub, det_const_one_eq_zero (by omega), mul_zero]

theorem isSignRegularOfOrderWith_onesMatrix (m n r : ℕ) {ε : ℕ → ℤˣ} (hε : ε 1 = 1) :
    (onesMatrix m n).IsSignRegularOfOrderWith r ε :=
  (isSignRegularWith_onesMatrix m n hε).ofOrder r

theorem isSignRegular_onesMatrix (m n : ℕ) : (onesMatrix m n).IsSignRegular :=
  ⟨1, isSignRegularWith_onesMatrix m n rfl⟩

theorem isSignRegularOfOrder_onesMatrix (m n r : ℕ) : (onesMatrix m n).IsSignRegularOfOrder r :=
  (isSignRegular_onesMatrix m n).ofOrder r

/-- Scale the `(i₀, j₀)` entry of `A` by `c`. -/
def scaleEntry {m n : ℕ} (i₀ : Fin m) (j₀ : Fin n) (c : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i = i₀ ∧ j = j₀ then c * A i j else A i j

theorem scaleEntry_def {m n : ℕ} (i₀ : Fin m) (j₀ : Fin n) (c : ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    scaleEntry i₀ j₀ c A =
      Matrix.of fun i j ↦ if i = i₀ ∧ j = j₀ then c * A i j else A i j := rfl

@[simp, grind =] theorem scaleEntry_apply {m n : ℕ} (i₀ : Fin m) (j₀ : Fin n) (c : ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    scaleEntry i₀ j₀ c A i j = if i = i₀ ∧ j = j₀ then c * A i j else A i j := rfl

@[simp] theorem scaleEntry_submatrix_rev_id {m n : ℕ} (i₀ : Fin m) (j₀ : Fin n) (c : ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    (scaleEntry i₀ j₀ c A).submatrix Fin.rev id =
      scaleEntry (Fin.rev i₀) j₀ c (A.submatrix Fin.rev id) := by ext i j; simp [Fin.rev_eq_iff]

@[simp] theorem scaleEntry_submatrix_id_rev {m n : ℕ} (i₀ : Fin m) (j₀ : Fin n) (c : ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    (scaleEntry i₀ j₀ c A).submatrix id Fin.rev =
      scaleEntry i₀ (Fin.rev j₀) c (A.submatrix id Fin.rev) := by ext i j; simp [Fin.rev_eq_iff]

@[simp] theorem scaleEntry_submatrix_rev_rev {m n : ℕ} (i₀ : Fin m) (j₀ : Fin n) (c : ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    (scaleEntry i₀ j₀ c A).submatrix Fin.rev Fin.rev =
      scaleEntry (Fin.rev i₀) (Fin.rev j₀) c (A.submatrix Fin.rev Fin.rev) := by
  ext i j; simp [Fin.rev_eq_iff]

private lemma det_scaleEntry_onesMatrix_eq_zero_of_three_le {m n k : ℕ} (hk : 3 ≤ k)
    (i₀ : Fin m) (j₀ : Fin n) (c : ℝ)
    {rows : Fin k → Fin m} {cols : Fin k → Fin n} (hrows : StrictMono rows) :
    ((scaleEntry i₀ j₀ c (onesMatrix m n)).submatrix rows cols).det = 0 := by
  have hex : ∃ a b : Fin k, a ≠ b ∧ rows a ≠ i₀ ∧ rows b ≠ i₀ := by
    by_cases h0 : rows ⟨0, by omega⟩ = i₀
    · refine ⟨⟨1, by omega⟩, ⟨2, by omega⟩, Fin.ne_of_val_ne (by simp), ?_, ?_⟩
      · exact fun h ↦
          (hrows (show (⟨0, by omega⟩ : Fin k) < ⟨1, by omega⟩ by simp)).ne (h0.trans h.symm)
      · exact fun h ↦
          (hrows (show (⟨0, by omega⟩ : Fin k) < ⟨2, by omega⟩ by simp)).ne (h0.trans h.symm)
    · by_cases h1 : rows ⟨1, by omega⟩ = i₀
      · refine ⟨⟨0, by omega⟩, ⟨2, by omega⟩, Fin.ne_of_val_ne (by simp), h0, ?_⟩
        exact fun h ↦
          (hrows (show (⟨1, by omega⟩ : Fin k) < ⟨2, by omega⟩ by simp)).ne (h1.trans h.symm)
      · exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, Fin.ne_of_val_ne (by simp), h0, h1⟩
  obtain ⟨a, b, hab, ha, hb⟩ := hex
  exact det_zero_of_row_eq hab (by ext d; simp [ha, hb])

/-- Scaling the `(0, 0)` entry of `onesMatrix m n` (`2 ≤ m`, `2 ≤ n`) by `c > 0` yields a matrix
in `IsSignRegularWith ε` whenever `ε 1 = 1` and `0 ≤ (ε 2 : ℝ) * (c - 1)`. -/
theorem isSignRegularWith_scaleEntry_topLeft_onesMatrix {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {c : ℝ} (hc : 0 < c) {ε : ℕ → ℤˣ} (hε₁ : ε 1 = 1) (hε₂ : 0 ≤ (ε 2 : ℝ) * (c - 1)) :
    (scaleEntry ⟨0, by omega⟩ ⟨0, by omega⟩ c (onesMatrix m n)).IsSignRegularWith ε := by
  intro k hk1 rows cols hrows hcols
  by_cases hk : k = 1
  · subst hk; rw [hε₁, Units.val_one, Int.cast_one, one_mul, det_fin_one]
    simp only [submatrix_apply, scaleEntry_apply, onesMatrix_apply, mul_one]
    split_ifs <;> linarith
  · by_cases hk2 : k = 2
    · subst hk2; rw [det_fin_two]
      have hr1_ne : rows 1 ≠ ⟨0, by omega⟩ := fun h ↦ by
        have hlt : (rows 0).1 < (rows 1).1 := hrows (by decide)
        rw [h] at hlt; exact absurd hlt (by simp)
      have hc1_ne : cols 1 ≠ ⟨0, by omega⟩ := fun h ↦ by
        have hlt : (cols 0).1 < (cols 1).1 := hcols (by decide)
        rw [h] at hlt; exact absurd hlt (by simp)
      simp only [submatrix_apply, scaleEntry_apply, onesMatrix_apply, mul_one, hr1_ne, hc1_ne,
        false_and, and_false, ↓reduceIte]
      split_ifs <;> simp [hε₂]
    · rw [det_scaleEntry_onesMatrix_eq_zero_of_three_le (by omega) _ _ c hrows, mul_zero]

/-- Scaling the `(m - 1, n - 1)` entry of `onesMatrix m n` (`2 ≤ m`, `2 ≤ n`) by `c > 0` yields
a matrix in `IsSignRegularWith ε` whenever `ε 1 = 1` and `0 ≤ (ε 2 : ℝ) * (c - 1)`. -/
theorem isSignRegularWith_scaleEntry_botRight_onesMatrix {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {c : ℝ} (hc : 0 < c) {ε : ℕ → ℤˣ} (hε₁ : ε 1 = 1) (hε₂ : 0 ≤ (ε 2 : ℝ) * (c - 1)) :
    (scaleEntry ⟨m - 1, by omega⟩ ⟨n - 1, by omega⟩ c (onesMatrix m n)).IsSignRegularWith ε := by
  have hrev : (scaleEntry ⟨0, by omega⟩ ⟨0, by omega⟩ c (onesMatrix m n)).submatrix
      Fin.rev Fin.rev = scaleEntry ⟨m - 1, by omega⟩ ⟨n - 1, by omega⟩ c (onesMatrix m n) := by
    rw [scaleEntry_submatrix_rev_rev]
    have hm0 : Fin.rev (⟨0, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext (by simp)
    have hn0 : Fin.rev (⟨0, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext (by simp)
    have hJ : (onesMatrix m n).submatrix Fin.rev Fin.rev = onesMatrix m n := rfl
    rw [hm0, hn0, hJ]
  rw [← hrev, isSignRegularWith_rev_iff]
  exact isSignRegularWith_scaleEntry_topLeft_onesMatrix hm hn hc hε₁ hε₂

/-- Scaling the `(0, n - 1)` entry of `onesMatrix m n` (`2 ≤ m`, `2 ≤ n`) by `c > 0` yields a
matrix in `IsSignRegularWith ε` whenever `ε 1 = 1` and `0 ≤ (ε 2 : ℝ) * (1 - c)`. -/
theorem isSignRegularWith_scaleEntry_topRight_onesMatrix {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {c : ℝ} (hc : 0 < c) {ε : ℕ → ℤˣ} (hε₁ : ε 1 = 1) (hε₂ : 0 ≤ (ε 2 : ℝ) * (1 - c)) :
    (scaleEntry ⟨0, by omega⟩ ⟨n - 1, by omega⟩ c (onesMatrix m n)).IsSignRegularWith ε := by
  have hrev : (scaleEntry ⟨0, by omega⟩ ⟨0, by omega⟩ c (onesMatrix m n)).submatrix
      id Fin.rev = scaleEntry ⟨0, by omega⟩ ⟨n - 1, by omega⟩ c (onesMatrix m n) := by
    rw [scaleEntry_submatrix_id_rev]
    have hn0 : Fin.rev (⟨0, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext (by simp)
    have hJ : (onesMatrix m n).submatrix id Fin.rev = onesMatrix m n := rfl
    rw [hn0, hJ]
  rw [← hrev, isSignRegularWith_submatrix_id_rev_iff]
  refine isSignRegularWith_scaleEntry_topLeft_onesMatrix hm hn hc
    (by simp [revSignPattern_apply, hε₁]) ?_
  simp only [revSignPattern_apply, Nat.reduceDiv, pow_one, Units.val_mul, Units.val_neg,
    Units.val_one, Int.cast_mul, Int.cast_neg, Int.cast_one]
  linarith

/-- Scaling the `(m - 1, 0)` entry of `onesMatrix m n` (`2 ≤ m`, `2 ≤ n`) by `c > 0` yields a
matrix in `IsSignRegularWith ε` whenever `ε 1 = 1` and `0 ≤ (ε 2 : ℝ) * (1 - c)`. -/
theorem isSignRegularWith_scaleEntry_botLeft_onesMatrix {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {c : ℝ} (hc : 0 < c) {ε : ℕ → ℤˣ} (hε₁ : ε 1 = 1) (hε₂ : 0 ≤ (ε 2 : ℝ) * (1 - c)) :
    (scaleEntry ⟨m - 1, by omega⟩ ⟨0, by omega⟩ c (onesMatrix m n)).IsSignRegularWith ε := by
  have hrev : (scaleEntry ⟨0, by omega⟩ ⟨0, by omega⟩ c (onesMatrix m n)).submatrix
      Fin.rev id = scaleEntry ⟨m - 1, by omega⟩ ⟨0, by omega⟩ c (onesMatrix m n) := by
    rw [scaleEntry_submatrix_rev_id]
    have hm0 : Fin.rev (⟨0, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext (by simp)
    have hJ : (onesMatrix m n).submatrix Fin.rev id = onesMatrix m n := rfl
    rw [hm0, hJ]
  rw [← hrev, isSignRegularWith_submatrix_rev_id_iff]
  refine isSignRegularWith_scaleEntry_topLeft_onesMatrix hm hn hc
    (by simp [revSignPattern_apply, hε₁]) ?_
  simp only [revSignPattern_apply, Nat.reduceDiv, pow_one, Units.val_mul, Units.val_neg,
    Units.val_one, Int.cast_mul, Int.cast_neg, Int.cast_one]
  linarith

/-- For any `c > 0` and any of the four corners `(i₀, j₀)` (`2 ≤ m`, `2 ≤ n`), scaling the
`(i₀, j₀)` entry of `onesMatrix m n` by `c` produces a sign-regular matrix. -/
theorem isSignRegular_scaleEntry_corner_onesMatrix {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {i₀ : Fin m} {j₀ : Fin n} (hi₀ : i₀.1 = 0 ∨ i₀.1 = m - 1) (hj₀ : j₀.1 = 0 ∨ j₀.1 = n - 1)
    {c : ℝ} (hc : 0 < c) :
    (scaleEntry i₀ j₀ c (onesMatrix m n)).IsSignRegular := by
  let epPos : ℕ → ℤˣ := fun k ↦ if k = 2 then (if 1 ≤ c then 1 else -1) else 1
  let epNeg : ℕ → ℤˣ := fun k ↦ if k = 2 then (if c ≤ 1 then 1 else -1) else 1
  have hPos : 0 ≤ (epPos 2 : ℝ) * (c - 1) := by
    by_cases h : 1 ≤ c
    · simp only [epPos, ↓reduceIte, h, Units.val_one, Int.cast_one, one_mul]; linarith
    · simp only [epPos, ↓reduceIte, h, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
      linarith
  have hNeg : 0 ≤ (epNeg 2 : ℝ) * (1 - c) := by
    by_cases h : c ≤ 1
    · simp only [epNeg, ↓reduceIte, h, Units.val_one, Int.cast_one, one_mul]; linarith
    · simp only [epNeg, ↓reduceIte, h, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
      linarith
  have hPos1 : epPos 1 = 1 := rfl
  have hNeg1 : epNeg 1 = 1 := rfl
  rcases hi₀ with hi | hi <;> rcases hj₀ with hj | hj
  · rw [show i₀ = ⟨0, by omega⟩ from Fin.ext hi, show j₀ = ⟨0, by omega⟩ from Fin.ext hj]
    exact ⟨epPos, isSignRegularWith_scaleEntry_topLeft_onesMatrix hm hn hc hPos1 hPos⟩
  · rw [show i₀ = ⟨0, by omega⟩ from Fin.ext hi, show j₀ = ⟨n - 1, by omega⟩ from Fin.ext hj]
    exact ⟨epNeg, isSignRegularWith_scaleEntry_topRight_onesMatrix hm hn hc hNeg1 hNeg⟩
  · rw [show i₀ = ⟨m - 1, by omega⟩ from Fin.ext hi, show j₀ = ⟨0, by omega⟩ from Fin.ext hj]
    exact ⟨epNeg, isSignRegularWith_scaleEntry_botLeft_onesMatrix hm hn hc hNeg1 hNeg⟩
  · rw [show i₀ = ⟨m - 1, by omega⟩ from Fin.ext hi, show j₀ = ⟨n - 1, by omega⟩ from Fin.ext hj]
    exact ⟨epPos, isSignRegularWith_scaleEntry_botRight_onesMatrix hm hn hc hPos1 hPos⟩

/-- Scale two entries `(i₁, j₁)` and `(i₂, j₂)` of `A` by `c`. -/
def scaleTwoEntries {m n : ℕ} (i₁ : Fin m) (j₁ : Fin n) (i₂ : Fin m) (j₂ : Fin n) (c : ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if (i = i₁ ∧ j = j₁) ∨ (i = i₂ ∧ j = j₂) then c * A i j else A i j

theorem scaleTwoEntries_def {m n : ℕ} (i₁ : Fin m) (j₁ : Fin n) (i₂ : Fin m) (j₂ : Fin n) (c : ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    scaleTwoEntries i₁ j₁ i₂ j₂ c A =
      Matrix.of fun i j ↦ if (i = i₁ ∧ j = j₁) ∨ (i = i₂ ∧ j = j₂) then c * A i j else A i j := rfl

@[simp, grind =] theorem scaleTwoEntries_apply {m n : ℕ} (i₁ : Fin m) (j₁ : Fin n) (i₂ : Fin m)
    (j₂ : Fin n) (c : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    scaleTwoEntries i₁ j₁ i₂ j₂ c A i j =
      if (i = i₁ ∧ j = j₁) ∨ (i = i₂ ∧ j = j₂) then c * A i j else A i j := rfl

private lemma det_scaleTwoEntries_diagCorners_eq_zero_of_four_le {m n k : ℕ} (hm : 2 ≤ m)
    (hn : 2 ≤ n) (hk : 4 ≤ k) (c : ℝ) {rows : Fin k → Fin m} {cols : Fin k → Fin n}
    (hrows : StrictMono rows) :
    ((scaleTwoEntries ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨m - 1, by omega⟩ ⟨n - 1, by omega⟩ c
      (onesMatrix m n)).submatrix rows cols).det = 0 := by
  let a : Fin k := ⟨1, by omega⟩
  let b : Fin k := ⟨2, by omega⟩
  have h01 : (rows ⟨0, by omega⟩).1 < (rows a).1 := hrows (by simp [a])
  have h12 : (rows a).1 < (rows b).1 := hrows (by simp [a, b])
  have h23 : (rows b).1 < (rows ⟨3, by omega⟩).1 := hrows (by simp [b])
  have h3m : (rows ⟨3, by omega⟩).1 < m := (rows ⟨3, by omega⟩).2
  refine det_zero_of_row_eq (Fin.ne_of_val_ne (by simp [a, b] : a.1 ≠ b.1)) ?_
  ext d
  simp only [submatrix_apply, scaleTwoEntries_apply, onesMatrix_apply, mul_one, Fin.ext_iff]
  have ha0 : (rows a).1 ≠ 0 := by omega
  have ham : (rows a).1 ≠ m - 1 := by omega
  have hb0 : (rows b).1 ≠ 0 := by omega
  have hbm : (rows b).1 ≠ m - 1 := by omega
  simp [ha0, ham, hb0, hbm]

/-- Scaling the main-diagonal corners `(0, 0)` and `(m - 1, n - 1)` of `onesMatrix m n`
(`2 ≤ m`, `2 ≤ n`) by `c > 0` produces a sign-regular matrix. -/
theorem isSignRegular_scaleTwoEntries_diagCorners_onesMatrix {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {c : ℝ} (hc : 0 < c) :
    (scaleTwoEntries ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨m - 1, by omega⟩ ⟨n - 1, by omega⟩ c
      (onesMatrix m n)).IsSignRegular := by
  let ε₂ : ℤˣ := if 1 ≤ c then 1 else -1
  let ε : ℕ → ℤˣ := fun k ↦ if k = 2 then ε₂ else 1
  refine ⟨ε, fun k hk1 rows cols hrows hcols ↦ ?_⟩
  by_cases hk : k = 1
  · subst hk
    simp only [OfNat.one_ne_ofNat, ↓reduceIte, Units.val_one, Int.cast_one, one_mul, det_fin_one,
      submatrix_apply, scaleTwoEntries_apply, onesMatrix_apply, mul_one, ε]
    split_ifs <;> linarith
  · by_cases hk2 : k = 2
    · subst hk2
      simp only [↓reduceIte, det_fin_two, submatrix_apply, ε]
      have hrlt : (rows 0).1 < (rows 1).1 := hrows (by decide)
      have hclt : (cols 0).1 < (cols 1).1 := hcols (by decide)
      have hrm : (rows 1).1 < m := (rows 1).2
      have hcn : (cols 1).1 < n := (cols 1).2
      have hr0_m : (rows 0).1 ≠ m - 1 := by omega
      have hr1_0 : (rows 1).1 ≠ 0 := by omega
      have hc0_n : (cols 0).1 ≠ n - 1 := by omega
      have hc1_0 : (cols 1).1 ≠ 0 := by omega
      have h00 : scaleTwoEntries ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨m - 1, by omega⟩ ⟨n - 1, by omega⟩
          c (onesMatrix m n) (rows 0) (cols 0) =
          if (rows 0).1 = 0 ∧ (cols 0).1 = 0 then c else 1 := by
        simp [Fin.ext_iff, hr0_m]
      have h01 : scaleTwoEntries ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨m - 1, by omega⟩ ⟨n - 1, by omega⟩
          c (onesMatrix m n) (rows 0) (cols 1) = 1 := by simp [Fin.ext_iff, hr0_m, hc1_0]
      have h10 : scaleTwoEntries ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨m - 1, by omega⟩ ⟨n - 1, by omega⟩
          c (onesMatrix m n) (rows 1) (cols 0) = 1 := by simp [Fin.ext_iff, hr1_0, hc0_n]
      have h11 : scaleTwoEntries ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨m - 1, by omega⟩ ⟨n - 1, by omega⟩
          c (onesMatrix m n) (rows 1) (cols 1) =
          if (rows 1).1 = m - 1 ∧ (cols 1).1 = n - 1 then c else 1 := by
        simp [Fin.ext_iff, hr1_0]
      rw [h00, h01, h10, h11]
      by_cases h1 : 1 ≤ c <;> simp only [ε₂, h1, ↓reduceIte, Units.val_one, Units.val_neg,
        Int.cast_one, Int.cast_neg] <;> split_ifs <;> nlinarith
    · by_cases hk3 : k = 3
      · subst hk3
        simp only [show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, Units.val_one, Int.cast_one, one_mul, ε]
        have hr01 : (rows 0).1 < (rows 1).1 := hrows (by decide)
        have hr12 : (rows 1).1 < (rows 2).1 := hrows (by decide)
        have hc01 : (cols 0).1 < (cols 1).1 := hcols (by decide)
        have hc12 : (cols 1).1 < (cols 2).1 := hcols (by decide)
        have hrm : (rows 2).1 < m := (rows 2).2
        have hcn : (cols 2).1 < n := (cols 2).2
        have hr0_m : (rows 0).1 ≠ m - 1 := by omega
        have hr1_0 : (rows 1).1 ≠ 0 := by omega
        have hr1_m : (rows 1).1 ≠ m - 1 := by omega
        have hr2_0 : (rows 2).1 ≠ 0 := by omega
        have hc0_n : (cols 0).1 ≠ n - 1 := by omega
        have hc1_0 : (cols 1).1 ≠ 0 := by omega
        have hc1_n : (cols 1).1 ≠ n - 1 := by omega
        have hc2_0 : (cols 2).1 ≠ 0 := by omega
        by_cases h0 : (rows 0).1 = 0 ∧ (cols 0).1 = 0
        · by_cases h2 : (rows 2).1 = m - 1 ∧ (cols 2).1 = n - 1
          · rw [det_fin_three]
            simp only [submatrix_apply, scaleTwoEntries_apply, onesMatrix_apply, mul_one,
              Fin.ext_iff, h0.1, h0.2, h2.1, h2.2, hr1_0, hr1_m, hc1_0, hc1_n,
              show (0 : ℕ) ≠ m - 1 by omega, show (0 : ℕ) ≠ n - 1 by omega,
              show m - 1 ≠ 0 by omega, show n - 1 ≠ 0 by omega,
              true_and, false_and, and_false, or_self, or_false, false_or, ↓reduceIte]
            nlinarith [sq_nonneg (c - 1)]
          · have hdet0 : ((scaleTwoEntries ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨m - 1, by omega⟩
                ⟨n - 1, by omega⟩ c (onesMatrix m n)).submatrix rows cols).det = 0 := by
              refine det_zero_of_row_eq (i := (1 : Fin 3)) (j := (2 : Fin 3)) (by decide) ?_
              ext d
              simp only [submatrix_apply, scaleTwoEntries_apply, onesMatrix_apply, mul_one,
                Fin.ext_iff, hr1_0, hr1_m, hr2_0, false_and, or_self, ↓reduceIte, false_or]
              fin_cases d
              · simp [hc0_n]
              · simp [hc1_n]
              · have hnot : ¬((rows 2).1 = m - 1 ∧ (cols 2).1 = n - 1) := h2
                simp [hnot]
            rw [hdet0]
        · have hdet0 : ((scaleTwoEntries ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨m - 1, by omega⟩
              ⟨n - 1, by omega⟩ c (onesMatrix m n)).submatrix rows cols).det = 0 := by
            refine det_zero_of_row_eq (i := (0 : Fin 3)) (j := (1 : Fin 3)) (by decide) ?_
            ext d
            simp only [submatrix_apply, scaleTwoEntries_apply, onesMatrix_apply, mul_one,
              Fin.ext_iff, hr0_m, hr1_0, hr1_m, false_and, or_false, ↓reduceIte]
            fin_cases d
            · have hnot : ¬((rows 0).1 = 0 ∧ (cols 0).1 = 0) := h0
              simp [hnot]
            · simp [hc1_0]
            · simp [hc2_0]
          rw [hdet0]
      · rw [det_scaleTwoEntries_diagCorners_eq_zero_of_four_le hm hn (by omega) c hrows, mul_zero]

/-- Scaling the anti-diagonal corners `(0, n - 1)` and `(m - 1, 0)` of `onesMatrix m n`
(`2 ≤ m`, `2 ≤ n`) by `c > 0` produces a sign-regular matrix. -/
theorem isSignRegular_scaleTwoEntries_antiDiagCorners_onesMatrix {m n : ℕ} (hm : 2 ≤ m)
    (hn : 2 ≤ n) {c : ℝ} (hc : 0 < c) :
    (scaleTwoEntries ⟨0, by omega⟩ ⟨n - 1, by omega⟩ ⟨m - 1, by omega⟩ ⟨0, by omega⟩ c
      (onesMatrix m n)).IsSignRegular := by
  have hrev : (scaleTwoEntries ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨m - 1, by omega⟩ ⟨n - 1, by omega⟩ c
      (onesMatrix m n)).submatrix id Fin.rev =
      scaleTwoEntries ⟨0, by omega⟩ ⟨n - 1, by omega⟩ ⟨m - 1, by omega⟩ ⟨0, by omega⟩ c
        (onesMatrix m n) := by
    ext i j
    simp only [submatrix_apply, id_eq, scaleTwoEntries_apply, onesMatrix_apply, Fin.ext_iff,
      Fin.val_rev, mul_one]
    have h1 : n - (j.1 + 1) = 0 ↔ j.1 = n - 1 := by omega
    have h2 : n - (j.1 + 1) = n - 1 ↔ j.1 = 0 := by omega
    by_cases hi0 : i.1 = 0 <;> by_cases him : i.1 = m - 1 <;> simp [hi0, him, h1, h2]
  rw [← hrev, isSignRegular_submatrix_id_rev_iff]
  exact isSignRegular_scaleTwoEntries_diagCorners_onesMatrix hm hn hc

/-- Asymmetric `m × 2` test matrix: row `0` is `(1 + c, c)` and rows `i > 0` are `(1, 1)`. -/
def topRowAsymOnes (m : ℕ) (c : ℝ) : Matrix (Fin m) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i.1 = 0 then (if j = 0 then 1 + c else c) else 1

theorem topRowAsymOnes_def (m : ℕ) (c : ℝ) :
    topRowAsymOnes m c =
      Matrix.of fun i j ↦ if i.1 = 0 then (if j = 0 then 1 + c else c) else 1 := rfl

@[simp, grind =] theorem topRowAsymOnes_apply (m : ℕ) (c : ℝ) (i : Fin m) (j : Fin 2) :
    topRowAsymOnes m c i j = if i.1 = 0 then (if j = 0 then 1 + c else c) else 1 := rfl

/-- For `0 < c`, `topRowAsymOnes m c` is sign-regular. -/
theorem isSignRegular_topRowAsymOnes {m : ℕ} {c : ℝ} (hc : 0 < c) :
    (topRowAsymOnes m c).IsSignRegular := by
  refine ⟨1, fun k hk1 rows cols hrows hcols ↦ ?_⟩
  have hkle : k ≤ 2 := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective cols hcols.injective
  interval_cases k
  · simp only [Pi.one_apply, Units.val_one, Int.cast_one, one_mul, det_fin_one, submatrix_apply,
      topRowAsymOnes_apply]
    split_ifs <;> linarith
  · have hcol : cols = id := by
      have hlt : (cols 0).1 < (cols 1).1 := hcols (by decide)
      have h1 : (cols 1).1 < 2 := (cols 1).2
      ext u; fin_cases u <;> simp <;> omega
    rw [hcol]
    have hrlt : (rows 0).1 < (rows 1).1 := hrows (by decide)
    have hr1_ne : (rows 1).1 ≠ 0 := by omega
    simp only [Pi.one_apply, Units.val_one, Int.cast_one, one_mul, det_fin_two, submatrix_apply,
      id_eq, topRowAsymOnes_apply, hr1_ne, ↓reduceIte]
    split_ifs <;> linarith

/-- Scale row `i₀` of `A` by `c`. -/
def scaleRow {m n : ℕ} (i₀ : Fin m) (c : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j ↦ if i = i₀ then c * A i j else A i j

theorem scaleRow_def {m n : ℕ} (i₀ : Fin m) (c : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    scaleRow i₀ c A = Matrix.of fun i j ↦ if i = i₀ then c * A i j else A i j := rfl

@[simp, grind =] theorem scaleRow_apply {m n : ℕ} (i₀ : Fin m) (c : ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    scaleRow i₀ c A i j = if i = i₀ then c * A i j else A i j := rfl

/-- Scale column `j₀` of `A` by `c`. -/
def scaleCol {m n : ℕ} (j₀ : Fin n) (c : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j ↦ if j = j₀ then c * A i j else A i j

theorem scaleCol_def {m n : ℕ} (j₀ : Fin n) (c : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    scaleCol j₀ c A = Matrix.of fun i j ↦ if j = j₀ then c * A i j else A i j := rfl

@[simp, grind =] theorem scaleCol_apply {m n : ℕ} (j₀ : Fin n) (c : ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    scaleCol j₀ c A i j = if j = j₀ then c * A i j else A i j := rfl

/-- Scaling any row of `onesMatrix m n` by `c > 0` yields a matrix in `IsSignRegularWith ε` for
every sign pattern `ε` with `ε 1 = 1`. -/
theorem isSignRegularWith_scaleRow_onesMatrix {m n : ℕ} (i₀ : Fin m) {c : ℝ} (hc : 0 < c)
    {ε : ℕ → ℤˣ} (hε₁ : ε 1 = 1) : (scaleRow i₀ c (onesMatrix m n)).IsSignRegularWith ε := by
  let d₁ : Fin m → ℝ := fun i ↦ if i = i₀ then c else 1
  have hd₁ : ∀ i, 0 < d₁ i := fun i ↦ by dsimp [d₁]; split_ifs <;> linarith
  have heq : scaleRow i₀ c (onesMatrix m n) =
      Matrix.diagonal d₁ * onesMatrix m n * Matrix.diagonal (fun _ : Fin n ↦ (1 : ℝ)) := by
    ext i j; simp [d₁]
  rw [heq, isSignRegularWith_diagonal_mul_mul_diagonal_iff ε _ hd₁ (fun _ ↦ zero_lt_one)]
  exact isSignRegularWith_onesMatrix m n hε₁

theorem isSignRegular_scaleRow_onesMatrix {m n : ℕ} (i₀ : Fin m) {c : ℝ} (hc : 0 < c) :
    (scaleRow i₀ c (onesMatrix m n)).IsSignRegular :=
  ⟨1, isSignRegularWith_scaleRow_onesMatrix i₀ hc rfl⟩

/-- Scaling any column of `onesMatrix m n` by `c > 0` yields a matrix in `IsSignRegularWith ε`
for every sign pattern `ε` with `ε 1 = 1`. -/
theorem isSignRegularWith_scaleCol_onesMatrix {m n : ℕ} (j₀ : Fin n) {c : ℝ} (hc : 0 < c)
    {ε : ℕ → ℤˣ} (hε₁ : ε 1 = 1) : (scaleCol j₀ c (onesMatrix m n)).IsSignRegularWith ε := by
  let d₂ : Fin n → ℝ := fun j ↦ if j = j₀ then c else 1
  have hd₂ : ∀ j, 0 < d₂ j := fun j ↦ by dsimp [d₂]; split_ifs <;> linarith
  have heq : scaleCol j₀ c (onesMatrix m n) =
      Matrix.diagonal (fun _ : Fin m ↦ (1 : ℝ)) * onesMatrix m n * Matrix.diagonal d₂ := by
    ext i j; simp [d₂, mul_comm]
  rw [heq, isSignRegularWith_diagonal_mul_mul_diagonal_iff ε _ (fun _ ↦ zero_lt_one) hd₂]
  exact isSignRegularWith_onesMatrix m n hε₁

theorem isSignRegular_scaleCol_onesMatrix {m n : ℕ} (j₀ : Fin n) {c : ℝ} (hc : 0 < c) :
    (scaleCol j₀ c (onesMatrix m n)).IsSignRegular :=
  ⟨1, isSignRegularWith_scaleCol_onesMatrix j₀ hc rfl⟩

end TestMatrices

/-! ### 2. Monomial action evaluation and leading-submatrix `padZero` restriction -/

section MonomialActionAndRestriction

/-- Entrywise evaluation formula for a linear operator `L` acting as a weighted permutation
`(σ, w)` on standard matrix units. -/
theorem monomial_apply_of_single_eq {m n : ℕ}
    {L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ}
    {σ : Equiv.Perm (Fin m × Fin n)} {w : Fin m × Fin n → ℝ}
    (hact : ∀ i j, L (Matrix.single i j 1) =
      w (i, j) • Matrix.single (σ (i, j)).1 (σ (i, j)).2 1)
    (A : Matrix (Fin m) (Fin n) ℝ) (p : Fin m) (q : Fin n) :
    L A p q = w (σ.symm (p, q)) * A (σ.symm (p, q)).1 (σ.symm (p, q)).2 := by
  have hdecomp : A = ∑ i : Fin m, ∑ j : Fin n, A i j • Matrix.single i j (1 : ℝ) := by
    ext r s
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply, mul_ite,
      mul_one, mul_zero]
    rw [Finset.sum_eq_single r]
    · rw [Finset.sum_eq_single s]
      · simp
      · intro j _ hj; simp [hj]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · intro i _ hi; exact Finset.sum_eq_zero fun j _ ↦ by simp [hi]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  conv_lhs => rw [hdecomp]
  simp only [map_sum, map_smul, hact, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.single_apply]
  rw [Finset.sum_eq_single (σ.symm (p, q)).1]
  · rw [Finset.sum_eq_single (σ.symm (p, q)).2]
    · have hσ : σ (σ.symm (p, q)) = (p, q) := σ.apply_symm_apply (p, q)
      simp only [Prod.mk.eta, hσ, and_self, ↓reduceIte, mul_one]; ring
    · intro j _ hj
      have hne : σ ((σ.symm (p, q)).1, j) ≠ (p, q) := fun heq ↦
        hj (congrArg Prod.snd (σ.symm_apply_eq.mpr heq.symm)).symm
      have hnot : ¬((σ ((σ.symm (p, q)).1, j)).1 = p ∧ (σ ((σ.symm (p, q)).1, j)).2 = q) :=
        fun ⟨h1, h2⟩ ↦ hne (Prod.ext h1 h2)
      simp [hnot]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : σ (i, j) ≠ (p, q) := fun heq ↦
      hi (congrArg Prod.fst (σ.symm_apply_eq.mpr heq.symm)).symm
    have hnot : ¬((σ (i, j)).1 = p ∧ (σ (i, j)).2 = q) := fun ⟨h1, h2⟩ ↦ hne (Prod.ext h1 h2)
    simp [hnot]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Natural restriction of a linear operator `L` on `(m' + p) × (n' + q)` matrices to the leading
`m' × n'` submatrix via `padZero p q` and `submatrix (Fin.castAdd p) (Fin.castAdd q)`. -/
def restrictLeading {m' n' : ℕ} (p q : ℕ)
    (L : Matrix (Fin (m' + p)) (Fin (n' + q)) ℝ →ₗ[ℝ] Matrix (Fin (m' + p)) (Fin (n' + q)) ℝ) :
    Matrix (Fin m') (Fin n') ℝ →ₗ[ℝ] Matrix (Fin m') (Fin n') ℝ where
  toFun B := (L (B.padZero p q)).submatrix (Fin.castAdd p) (Fin.castAdd q)
  map_add' B₁ B₂ := by
    have hpad : (B₁ + B₂).padZero p q = B₁.padZero p q + B₂.padZero p q := by
      ext i j; by_cases hi : i.1 < m' <;> by_cases hj : j.1 < n' <;> simp [padZero_apply, hi, hj]
    rw [hpad, map_add]; rfl
  map_smul' c B := by
    have hpad : (c • B).padZero p q = c • B.padZero p q := by
      ext i j; by_cases hi : i.1 < m' <;> by_cases hj : j.1 < n' <;> simp [padZero_apply, hi, hj]
    rw [hpad, map_smul]; rfl

theorem restrictLeading_def {m' n' : ℕ} (p q : ℕ)
    (L : Matrix (Fin (m' + p)) (Fin (n' + q)) ℝ →ₗ[ℝ] Matrix (Fin (m' + p)) (Fin (n' + q)) ℝ)
    (B : Matrix (Fin m') (Fin n') ℝ) :
    restrictLeading p q L B = (L (B.padZero p q)).submatrix (Fin.castAdd p) (Fin.castAdd q) := rfl

@[simp, grind =] theorem restrictLeading_apply {m' n' : ℕ} (p q : ℕ)
    (L : Matrix (Fin (m' + p)) (Fin (n' + q)) ℝ →ₗ[ℝ] Matrix (Fin (m' + p)) (Fin (n' + q)) ℝ)
    (B : Matrix (Fin m') (Fin n') ℝ) (i : Fin m') (j : Fin n') :
    restrictLeading p q L B i j = L (B.padZero p q) (Fin.castAdd p i) (Fin.castAdd q j) := rfl

private lemma padZero_single {m' n' : ℕ} (p q : ℕ) (i : Fin m') (j : Fin n') (c : ℝ) :
    (Matrix.single i j c).padZero p q = Matrix.single (Fin.castAdd p i) (Fin.castAdd q j) c := by
  ext r s; simp only [padZero_apply, single_apply]
  by_cases hr : r.1 < m'
  · by_cases hs : s.1 < n'
    · simp only [hr, hs, ↓reduceDIte]
      have h1 : (i = ⟨r.1, hr⟩) ↔ (Fin.castAdd p i = r) :=
        ⟨fun h ↦ Fin.ext (by simpa using congrArg Fin.val h),
         fun h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
      have h2 : (j = ⟨s.1, hs⟩) ↔ (Fin.castAdd q j = s) :=
        ⟨fun h ↦ Fin.ext (by simpa using congrArg Fin.val h),
         fun h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
      simp [h1, h2]
    · have hnot : Fin.castAdd q j ≠ s := fun h ↦ hs (h ▸ j.2)
      simp [hr, hs, hnot]
  · have hnot : Fin.castAdd p i ≠ r := fun h ↦ hr (h ▸ i.2)
    simp [hr, hnot]

/-- Action of `restrictLeading p q L` on standard matrix units when `σ` stabilizes the leading
`m' × n'` index block. -/
theorem restrictLeading_single {m' n' : ℕ} (p q : ℕ)
    {L : Matrix (Fin (m' + p)) (Fin (n' + q)) ℝ →ₗ[ℝ] Matrix (Fin (m' + p)) (Fin (n' + q)) ℝ}
    {σ : Equiv.Perm (Fin (m' + p) × Fin (n' + q))} {w : Fin (m' + p) × Fin (n' + q) → ℝ}
    (hact : ∀ i j, L (Matrix.single i j 1) =
      w (i, j) • Matrix.single (σ (i, j)).1 (σ (i, j)).2 1)
    (hlead : ∀ (i : Fin m') (j : Fin n'),
      (σ (Fin.castAdd p i, Fin.castAdd q j)).1.1 < m' ∧
        (σ (Fin.castAdd p i, Fin.castAdd q j)).2.1 < n')
    (i : Fin m') (j : Fin n') :
    restrictLeading p q L (Matrix.single i j 1) =
      w (Fin.castAdd p i, Fin.castAdd q j) •
        Matrix.single ⟨(σ (Fin.castAdd p i, Fin.castAdd q j)).1.1, (hlead i j).1⟩
          ⟨(σ (Fin.castAdd p i, Fin.castAdd q j)).2.1, (hlead i j).2⟩ 1 := by
  ext r s; rw [restrictLeading_apply, padZero_single, hact]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.single_apply, mul_ite, mul_one, mul_zero]
  have h1 : ((σ (Fin.castAdd p i, Fin.castAdd q j)).1 = Fin.castAdd p r) ↔
      ((⟨(σ (Fin.castAdd p i, Fin.castAdd q j)).1.1, (hlead i j).1⟩ : Fin m') = r) :=
    ⟨fun h ↦ Fin.ext (by simpa using congrArg Fin.val h),
     fun h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  have h2 : ((σ (Fin.castAdd p i, Fin.castAdd q j)).2 = Fin.castAdd q s) ↔
      ((⟨(σ (Fin.castAdd p i, Fin.castAdd q j)).2.1, (hlead i j).2⟩ : Fin n') = s) :=
    ⟨fun h ↦ Fin.ext (by simpa using congrArg Fin.val h),
     fun h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  simp [h1, h2]

private lemma perm_leading_iff {m' n' p q : ℕ} {σ : Equiv.Perm (Fin (m' + p) × Fin (n' + q))}
    (hlead : ∀ (i : Fin m') (j : Fin n'),
      (σ (Fin.castAdd p i, Fin.castAdd q j)).1.1 < m' ∧
        (σ (Fin.castAdd p i, Fin.castAdd q j)).2.1 < n')
    (x : Fin (m' + p) × Fin (n' + q)) :
    ((σ x).1.1 < m' ∧ (σ x).2.1 < n') ↔ (x.1.1 < m' ∧ x.2.1 < n') := by
  let S : Finset (Fin (m' + p) × Fin (n' + q)) :=
    Finset.univ.filter fun y ↦ y.1.1 < m' ∧ y.2.1 < n'
  have hsub : S.image σ ⊆ S := fun z hz ↦ by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hy1, hy2⟩ := (Finset.mem_filter.mp hy).2
    have hy_eq : y = (Fin.castAdd p ⟨y.1.1, hy1⟩, Fin.castAdd q ⟨y.2.1, hy2⟩) :=
      Prod.ext (Fin.ext rfl) (Fin.ext rfl)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_eq ▸ hlead ⟨y.1.1, hy1⟩ ⟨y.2.1, hy2⟩⟩
  have heq : S.image σ = S :=
    Finset.eq_of_subset_of_card_le hsub (Finset.card_image_of_injective S σ.injective).ge
  refine ⟨fun hσx ↦ ?_, fun hx ↦
    (Finset.mem_filter.mp (hsub (Finset.mem_image_of_mem σ
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)))).2⟩
  have hmem_im : σ x ∈ S.image σ := by
    rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσx⟩
  obtain ⟨y, hy, hσy⟩ := Finset.mem_image.mp hmem_im
  have hyx : y = x := σ.injective hσy
  rw [← hyx]
  exact (Finset.mem_filter.mp hy).2

/-- When `σ` maps leading indices into leading indices, the leading `m' × n'` submatrix of `L A`
equals `restrictLeading p q L (A.submatrix (Fin.castAdd p) (Fin.castAdd q))`. -/
theorem submatrix_castAdd_apply_eq_restrictLeading {m' n' : ℕ} (p q : ℕ)
    {L : Matrix (Fin (m' + p)) (Fin (n' + q)) ℝ →ₗ[ℝ] Matrix (Fin (m' + p)) (Fin (n' + q)) ℝ}
    {σ : Equiv.Perm (Fin (m' + p) × Fin (n' + q))} {w : Fin (m' + p) × Fin (n' + q) → ℝ}
    (hact : ∀ i j, L (Matrix.single i j 1) =
      w (i, j) • Matrix.single (σ (i, j)).1 (σ (i, j)).2 1)
    (hlead : ∀ (i : Fin m') (j : Fin n'),
      (σ (Fin.castAdd p i, Fin.castAdd q j)).1.1 < m' ∧
        (σ (Fin.castAdd p i, Fin.castAdd q j)).2.1 < n')
    (A : Matrix (Fin (m' + p)) (Fin (n' + q)) ℝ) :
    (L A).submatrix (Fin.castAdd p) (Fin.castAdd q) =
      restrictLeading p q L (A.submatrix (Fin.castAdd p) (Fin.castAdd q)) := by
  ext i j
  rw [submatrix_apply, restrictLeading_apply, monomial_apply_of_single_eq hact,
    monomial_apply_of_single_eq hact]
  set u := σ.symm (Fin.castAdd p i, Fin.castAdd q j)
  have hu_lt : u.1.1 < m' ∧ u.2.1 < n' :=
    (perm_leading_iff hlead u).mp (by rw [σ.apply_symm_apply]; exact ⟨i.2, j.2⟩)
  simp [padZero_apply, hu_lt.1, hu_lt.2, Fin.castAdd]

/-- When `σ` stabilizes the leading `m' × n'` index block, `L` commutes with `padZero p q`. -/
theorem apply_padZero_eq_padZero_restrictLeading {m' n' : ℕ} (p q : ℕ)
    {L : Matrix (Fin (m' + p)) (Fin (n' + q)) ℝ →ₗ[ℝ] Matrix (Fin (m' + p)) (Fin (n' + q)) ℝ}
    {σ : Equiv.Perm (Fin (m' + p) × Fin (n' + q))} {w : Fin (m' + p) × Fin (n' + q) → ℝ}
    (hact : ∀ i j, L (Matrix.single i j 1) =
      w (i, j) • Matrix.single (σ (i, j)).1 (σ (i, j)).2 1)
    (hlead : ∀ (i : Fin m') (j : Fin n'),
      (σ (Fin.castAdd p i, Fin.castAdd q j)).1.1 < m' ∧
        (σ (Fin.castAdd p i, Fin.castAdd q j)).2.1 < n')
    (B : Matrix (Fin m') (Fin n') ℝ) :
    L (B.padZero p q) = (restrictLeading p q L B).padZero p q := by
  ext r s; rw [padZero_apply]
  have hzero : ¬(r.1 < m' ∧ s.1 < n') → L (B.padZero p q) r s = 0 := fun hnot ↦ by
    rw [monomial_apply_of_single_eq hact]
    have hu_not : ¬((σ.symm (r, s)).1.1 < m' ∧ (σ.symm (r, s)).2.1 < n') := by
      rw [← perm_leading_iff hlead, σ.apply_symm_apply]; exact hnot
    have hB0 : B.padZero p q (σ.symm (r, s)).1 (σ.symm (r, s)).2 = 0 := by
      rw [padZero_apply]
      by_cases h1 : (σ.symm (r, s)).1.1 < m'
      · have h2 : ¬ (σ.symm (r, s)).2.1 < n' := fun h ↦ hu_not ⟨h1, h⟩
        simp [h1, h2]
      · simp [h1]
    rw [hB0, mul_zero]
  by_cases hr : r.1 < m'
  · by_cases hs : s.1 < n'
    · simp only [hr, hs, ↓reduceDIte, restrictLeading_apply]; rfl
    · simp only [hr, hs, ↓reduceDIte]; exact hzero fun h ↦ hs h.2
  · simp only [hr, ↓reduceDIte]; exact hzero fun h ↦ hr h.1

/-- If `L '' S_big = S_big`, `L` acts via `(σ, w)` (`w > 0`) stabilizing the leading `m' × n'`
index block, and `padZero p q` reflects and preserves membership, then `restrictLeading p q L`
maps `S_small` onto `S_small`. -/
theorem image_restrictLeading_eq_of_padZero {m' n' : ℕ} (p q : ℕ)
    {L : Matrix (Fin (m' + p)) (Fin (n' + q)) ℝ →ₗ[ℝ] Matrix (Fin (m' + p)) (Fin (n' + q)) ℝ}
    {σ : Equiv.Perm (Fin (m' + p) × Fin (n' + q))} {w : Fin (m' + p) × Fin (n' + q) → ℝ}
    (hw : ∀ u, 0 < w u)
    (hact : ∀ i j, L (Matrix.single i j 1) =
      w (i, j) • Matrix.single (σ (i, j)).1 (σ (i, j)).2 1)
    (hlead : ∀ (i : Fin m') (j : Fin n'),
      (σ (Fin.castAdd p i, Fin.castAdd q j)).1.1 < m' ∧
        (σ (Fin.castAdd p i, Fin.castAdd q j)).2.1 < n')
    {S_big : Set (Matrix (Fin (m' + p)) (Fin (n' + q)) ℝ)}
    {S_small : Set (Matrix (Fin m') (Fin n') ℝ)}
    (hL : L '' S_big = S_big)
    (hpad : ∀ B : Matrix (Fin m') (Fin n') ℝ, B.padZero p q ∈ S_big ↔ B ∈ S_small) :
    restrictLeading p q L '' S_small = S_small := by
  ext C
  constructor
  · rintro ⟨B, hB, rfl⟩
    rw [← hpad, ← apply_padZero_eq_padZero_restrictLeading p q hact hlead B, ← hL]
    exact ⟨B.padZero p q, (hpad B).mpr hB, rfl⟩
  · intro hC
    obtain ⟨A, hA_big, hLA⟩ := hL ▸ (hpad C).mpr hC
    let B₀ := A.submatrix (Fin.castAdd p) (Fin.castAdd q)
    have hApad_eq : restrictLeading p q L B₀ = C := by
      rw [← submatrix_castAdd_apply_eq_restrictLeading p q hact hlead A, hLA,
        padZero_submatrix_castAdd]
    have hA_eq : B₀.padZero p q = A := by
      ext r s
      have h1 := monomial_apply_of_single_eq hact (B₀.padZero p q) (σ (r, s)).1 (σ (r, s)).2
      have h2 := monomial_apply_of_single_eq hact A (σ (r, s)).1 (σ (r, s)).2
      have hL_eq : L (B₀.padZero p q) = L A := by
        rw [apply_padZero_eq_padZero_restrictLeading p q hact hlead B₀, hApad_eq, hLA]
      rw [hL_eq] at h1
      have hsymm : σ.symm ((σ (r, s)).1, (σ (r, s)).2) = (r, s) := σ.symm_apply_apply (r, s)
      rw [hsymm] at h1 h2
      exact mul_left_cancel₀ (hw (r, s)).ne' (h1.symm.trans h2)
    exact ⟨B₀, (hpad B₀).mp (hA_eq ▸ hA_big), hApad_eq⟩

theorem image_restrictLeading_isSignRegularOfOrder {m' n' : ℕ} (p q r : ℕ)
    {L : Matrix (Fin (m' + p)) (Fin (n' + q)) ℝ →ₗ[ℝ] Matrix (Fin (m' + p)) (Fin (n' + q)) ℝ}
    {σ : Equiv.Perm (Fin (m' + p) × Fin (n' + q))} {w : Fin (m' + p) × Fin (n' + q) → ℝ}
    (hw : ∀ u, 0 < w u)
    (hact : ∀ i j, L (Matrix.single i j 1) =
      w (i, j) • Matrix.single (σ (i, j)).1 (σ (i, j)).2 1)
    (hlead : ∀ (i : Fin m') (j : Fin n'),
      (σ (Fin.castAdd p i, Fin.castAdd q j)).1.1 < m' ∧
        (σ (Fin.castAdd p i, Fin.castAdd q j)).2.1 < n')
    (hL : L '' {A | A.IsSignRegularOfOrder r} = {A | A.IsSignRegularOfOrder r}) :
    restrictLeading p q L '' {B | B.IsSignRegularOfOrder r} = {B | B.IsSignRegularOfOrder r} :=
  image_restrictLeading_eq_of_padZero p q hw hact hlead hL
    (fun B ↦ isSignRegularOfOrder_padZero_iff r p q B)

theorem image_restrictLeading_isSignRegular {m' n' : ℕ} (p q : ℕ)
    {L : Matrix (Fin (m' + p)) (Fin (n' + q)) ℝ →ₗ[ℝ] Matrix (Fin (m' + p)) (Fin (n' + q)) ℝ}
    {σ : Equiv.Perm (Fin (m' + p) × Fin (n' + q))} {w : Fin (m' + p) × Fin (n' + q) → ℝ}
    (hw : ∀ u, 0 < w u)
    (hact : ∀ i j, L (Matrix.single i j 1) =
      w (i, j) • Matrix.single (σ (i, j)).1 (σ (i, j)).2 1)
    (hlead : ∀ (i : Fin m') (j : Fin n'),
      (σ (Fin.castAdd p i, Fin.castAdd q j)).1.1 < m' ∧
        (σ (Fin.castAdd p i, Fin.castAdd q j)).2.1 < n')
    (hL : L '' {A | A.IsSignRegular} = {A | A.IsSignRegular}) :
    restrictLeading p q L '' {B | B.IsSignRegular} = {B | B.IsSignRegular} :=
  image_restrictLeading_eq_of_padZero p q hw hact hlead hL
    (fun B ↦ isSignRegular_padZero_iff p q B)

theorem image_restrictLeading_isSignRegularOfOrderWith {m' n' : ℕ} (p q r : ℕ) (ε : ℕ → ℤˣ)
    {L : Matrix (Fin (m' + p)) (Fin (n' + q)) ℝ →ₗ[ℝ] Matrix (Fin (m' + p)) (Fin (n' + q)) ℝ}
    {σ : Equiv.Perm (Fin (m' + p) × Fin (n' + q))} {w : Fin (m' + p) × Fin (n' + q) → ℝ}
    (hw : ∀ u, 0 < w u)
    (hact : ∀ i j, L (Matrix.single i j 1) =
      w (i, j) • Matrix.single (σ (i, j)).1 (σ (i, j)).2 1)
    (hlead : ∀ (i : Fin m') (j : Fin n'),
      (σ (Fin.castAdd p i, Fin.castAdd q j)).1.1 < m' ∧
        (σ (Fin.castAdd p i, Fin.castAdd q j)).2.1 < n')
    (hL : L '' {A | A.IsSignRegularOfOrderWith r ε} = {A | A.IsSignRegularOfOrderWith r ε}) :
    restrictLeading p q L '' {B | B.IsSignRegularOfOrderWith r ε} =
      {B | B.IsSignRegularOfOrderWith r ε} :=
  image_restrictLeading_eq_of_padZero p q hw hact hlead hL
    (fun B ↦ isSignRegularOfOrderWith_padZero_iff r ε p q B)

theorem image_restrictLeading_isSignRegularWith {m' n' : ℕ} (p q : ℕ) (ε : ℕ → ℤˣ)
    {L : Matrix (Fin (m' + p)) (Fin (n' + q)) ℝ →ₗ[ℝ] Matrix (Fin (m' + p)) (Fin (n' + q)) ℝ}
    {σ : Equiv.Perm (Fin (m' + p) × Fin (n' + q))} {w : Fin (m' + p) × Fin (n' + q) → ℝ}
    (hw : ∀ u, 0 < w u)
    (hact : ∀ i j, L (Matrix.single i j 1) =
      w (i, j) • Matrix.single (σ (i, j)).1 (σ (i, j)).2 1)
    (hlead : ∀ (i : Fin m') (j : Fin n'),
      (σ (Fin.castAdd p i, Fin.castAdd q j)).1.1 < m' ∧
        (σ (Fin.castAdd p i, Fin.castAdd q j)).2.1 < n')
    (hL : L '' {A | A.IsSignRegularWith ε} = {A | A.IsSignRegularWith ε}) :
    restrictLeading p q L '' {B | B.IsSignRegularWith ε} = {B | B.IsSignRegularWith ε} :=
  image_restrictLeading_eq_of_padZero p q hw hact hlead hL
    (fun B ↦ isSignRegularWith_padZero_iff ε p q B)

end MonomialActionAndRestriction

/-! ### 3. Rank-one characterization and positive-diagonal factorization -/

section RankOneAndDiagFactorization

/-- A real `m × n` matrix with at least one nonzero entry has rank `1` iff all of its `2 × 2`
minor expressions `A i₁ j₁ * A i₂ j₂ - A i₁ j₂ * A i₂ j₁` vanish. -/
theorem rank_eq_one_iff_mul_eq {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hnz : ∃ i₀ j₀, A i₀ j₀ ≠ 0) :
    A.rank = 1 ↔ ∀ i₁ i₂ j₁ j₂, A i₁ j₁ * A i₂ j₂ = A i₁ j₂ * A i₂ j₁ := by
  obtain ⟨i₀, j₀, hA₀⟩ := hnz
  have hge : 1 ≤ A.rank := by
    have hsub := A.rank_submatrix_le (fun _ : Fin 1 ↦ i₀) (fun _ : Fin 1 ↦ j₀)
    have hdet : (A.submatrix (fun _ : Fin 1 ↦ i₀) (fun _ : Fin 1 ↦ j₀)).det ≠ 0 := by
      simpa [det_fin_one] using hA₀
    have hr1 : (A.submatrix (fun _ : Fin 1 ↦ i₀) (fun _ : Fin 1 ↦ j₀)).rank = 1 := by
      simpa using rank_of_det_ne_zero hdet
    omega
  constructor
  · intro hrank i₁ i₂ j₁ j₂; by_contra hne
    let r : Fin 2 → Fin m := fun u ↦ if u = 0 then i₁ else i₂
    let c : Fin 2 → Fin n := fun v ↦ if v = 0 then j₁ else j₂
    have hdet : (A.submatrix r c).det ≠ 0 := by rw [det_fin_two]; exact sub_ne_zero.mpr hne
    have hr2 : (A.submatrix r c).rank = 2 := by simpa using rank_of_det_ne_zero hdet
    have hle := A.rank_submatrix_le r c
    omega
  · intro hmul
    have hfac : A = Matrix.vecMulVec (fun i ↦ A i j₀) (fun j ↦ A i₀ j / A i₀ j₀) := by
      ext i j; rw [vecMulVec_apply]
      calc A i j = A i j * A i₀ j₀ / A i₀ j₀ := (mul_div_cancel_right₀ (A i j) hA₀).symm
        _ = A i₀ j * A i j₀ / A i₀ j₀ := by rw [hmul i i₀ j j₀]; ring
        _ = A i j₀ * (A i₀ j / A i₀ j₀) := by ring
    have hle : A.rank ≤ 1 := by rw [hfac]; exact rank_vecMulVec_le _ _
    omega

/-- Any real linear endomorphism `L` of `Matrix (Fin m) (Fin n) ℝ` (`1 ≤ m`, `1 ≤ n`) scaling
every matrix unit `(i, j)` by a positive weight `w (i, j)` with vanishing `2 × 2` weight minors
equals `diagEquivLin d₁ d₂` for strictly positive diagonal vectors `d₁` and `d₂`. -/
theorem eq_diagEquivLin_of_fixing_perm_of_pairMinor_zero {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ}
    {w : Fin m × Fin n → ℝ} (hw : ∀ p, 0 < w p)
    (hact : ∀ i j, L (Matrix.single i j 1) = w (i, j) • Matrix.single i j 1)
    (hmul : ∀ i₁ i₂ j₁ j₂, w (i₁, j₁) * w (i₂, j₂) = w (i₁, j₂) * w (i₂, j₁)) :
    ∃ (d₁ : Fin m → ℝ) (d₂ : Fin n → ℝ),
      (∀ i, 0 < d₁ i) ∧ (∀ j, 0 < d₂ j) ∧ L = diagEquivLin d₁ d₂ := by
  let i₀ : Fin m := ⟨0, by omega⟩
  let j₀ : Fin n := ⟨0, by omega⟩
  refine ⟨fun i ↦ w (i, j₀), fun j ↦ w (i₀, j) / w (i₀, j₀),
    fun i ↦ hw (i, j₀), fun j ↦ div_pos (hw (i₀, j)) (hw (i₀, j₀)), ?_⟩
  ext A p q
  have hact' : ∀ i j, L (Matrix.single i j 1) =
      w (i, j) • Matrix.single ((1 : Equiv.Perm (Fin m × Fin n)) (i, j)).1
        ((1 : Equiv.Perm (Fin m × Fin n)) (i, j)).2 1 := hact
  rw [monomial_apply_of_single_eq hact', diagEquivLin_apply]
  have hid : (1 : Equiv.Perm (Fin m × Fin n)).symm (p, q) = (p, q) := rfl
  rw [hid]
  have hw₀ : w (i₀, j₀) ≠ 0 := (hw (i₀, j₀)).ne'
  calc w (p, q) * A p q = (w (p, q) * w (i₀, j₀) / w (i₀, j₀)) * A p q := by
        rw [mul_div_cancel_right₀ _ hw₀]
    _ = (w (p, j₀) * w (i₀, q) / w (i₀, j₀)) * A p q := by rw [hmul p i₀ q j₀]
    _ = w (p, j₀) * A p q * (w (i₀, q) / w (i₀, j₀)) := by ring

end RankOneAndDiagFactorization

end Papers.arxiv_2408_02428
