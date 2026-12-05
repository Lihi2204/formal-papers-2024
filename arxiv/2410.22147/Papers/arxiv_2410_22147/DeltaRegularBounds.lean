module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katrin Halbig, Timm Oertel, Dieter
   Weninger, "Exact Decomposition Branching exploiting Lattice Structures", arXiv:2410.22147,
   https://arxiv.org/abs/2410.22147. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22147.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Bounds on Minimal $\Delta$-Regularity (`arXiv:2410.22147v1`, §3.1)

This module formalizes the first half of Section 3 (`section_misl.tex:13-150`) of Halbig, Oertel,
and Weninger (`arXiv:2410.22147v1`), concerning structural comparisons and determinantal bounds on
the minimal $\Delta$-regularity of an integer matrix:

- **Comparison of `1`-regularity and total unimodularity (`section_misl.tex:13-19`)**: the
  non-integral `1 × 1` witness `halfOneMatrix = (1/2)` is `1`-regular yet not totally unimodular,
  while for integer matrices `1`-regularity coincides with total unimodularity.
- **Total $\Delta$-modularity vs. $\Delta$-regularity (`section_misl.tex:24-47`)**:
  `IsTotallyDeltaModular`, `IsMinimalTotallyDeltaModular`, `IsAbcModular`, and
  `HasDuplicativeRelation`, together with the separation matrices `matrixA1 = diag(5, 5, 1)`
  (minimal totally `25`-modular and minimal `5`-regular) and
  `matrixA2 = [[1, 0, 0], [0, 2, 3]]` (minimal totally `3`-modular and minimal `6`-regular).
- **Lower bound on minimal $\Delta$-regularity (`Lemma:lowerbound`, `section_misl.tex:73-76`)**:
  `lcmNonzeroNatAbs_le_minDeltaRegular` and `lcm_entries_le_minDeltaRegular`.
- **Upper bounds on minimal $\Delta$-regularity (`Lemma:upperbound`, `section_misl.tex:79-92`)**:
  exact subdeterminant `lcm` upper bound `subdetLcm` (`isDeltaRegular_subdetLcm`,
  `minDeltaRegular_le_subdetLcm`) and Hadamard row-norm upper bound `hadamardUpperBound`
  (`isDeltaRegular_hadamardUpperBound`, `minDeltaRegular_le_hadamardUpperBound`), illustrated on
  `matrixA3` and `matrixA4`.
- **Non-square row-norm power bound (`Remark:upperbound`, `section_misl.tex:125-144`)**:
  counterexample `remark3_3_real_counterexample` over `ℝ^{m × n}` without `max{1, ·}`, sharp
  repairs `remark3_3_real_submatrix_det_bound` and `remark3_3_int_nonsingular_submatrix_det_bound`,
  full-matrix bound `remark3_3_submatrix_det_bound`, `nonsquareUpperBound`,
  `isDeltaRegular_nonsquareUpperBound`, and the `6 × 2` witness `matrixA5`
  (`minDeltaRegular = 2`, `hadamardUpperBound = 27720`, `nonsquareUpperBound = 12`).

## Main declarations

- `Papers.arxiv_2410_22147.halfOneMatrix`,
  `Papers.arxiv_2410_22147.halfOneMatrix_isDeltaRegular_one`,
  `Papers.arxiv_2410_22147.halfOneMatrix_not_isTotallyUnimodular`: non-integral `1`-regular
  witness.
- `Papers.arxiv_2410_22147.IsTotallyDeltaModular`,
  `Papers.arxiv_2410_22147.IsMinimalTotallyDeltaModular`,
  `Papers.arxiv_2410_22147.IsAbcModular`, `Papers.arxiv_2410_22147.HasDuplicativeRelation`:
  total $\Delta$-modularity, $\{a, b, c\}$-modularity, and duplicative relations.
- `Papers.arxiv_2410_22147.matrixA1`, `Papers.arxiv_2410_22147.matrixA2`: separation witnesses
  contrasting minimal total $\Delta$-modularity and minimal $\Delta$-regularity.
- `Papers.arxiv_2410_22147.submatrixInvDenLcm`, `Papers.arxiv_2410_22147.bruteForceMinDelta`,
  `Papers.arxiv_2410_22147.isMinimalDeltaRegular_bruteForceMinDelta`,
  `Papers.arxiv_2410_22147.card_squareSubmatrixIndexPairs`: brute-force submatrix
  inverse-denominator `lcm` characterization and square-submatrix count (`section_misl.tex:59-67`).
- `Papers.arxiv_2410_22147.lcmNonzeroNatAbs_le_minDeltaRegular`: Lemma 3.1 (`Lemma:lowerbound`).
- `Papers.arxiv_2410_22147.subdetLcm`, `Papers.arxiv_2410_22147.isDeltaRegular_subdetLcm`,
  `Papers.arxiv_2410_22147.hadamardUpperBound`,
  `Papers.arxiv_2410_22147.isDeltaRegular_hadamardUpperBound`: Lemma 3.2 (`Lemma:upperbound`).
- `Papers.arxiv_2410_22147.matrixA3`, `Papers.arxiv_2410_22147.matrixA4`: concrete examples
  illustrating Lemmas 3.1 and 3.2.
- `Papers.arxiv_2410_22147.remark33CounterexampleMatrix`,
  `Papers.arxiv_2410_22147.remark3_3_real_counterexample`,
  `Papers.arxiv_2410_22147.remark3_3_real_submatrix_det_bound`,
  `Papers.arxiv_2410_22147.remark3_3_int_nonsingular_submatrix_det_bound`,
  `Papers.arxiv_2410_22147.remark3_3_submatrix_det_bound`,
  `Papers.arxiv_2410_22147.nonsquareUpperBound`,
  `Papers.arxiv_2410_22147.isDeltaRegular_nonsquareUpperBound`,
  `Papers.arxiv_2410_22147.matrixA5`: Remark 3.3 (`Remark:upperbound`) and its `6 × 2` witness.

## Source correspondence

Formalizes `section_misl.tex`, lines 13–150 (`arXiv:2410.22147v1`):

- `section_misl.tex:13-19`: `halfOneMatrix`, `halfOneMatrix_isDeltaRegular_one`,
  `halfOneMatrix_not_isTotallyUnimodular`, `int_isDeltaRegular_one_iff_isTotallyUnimodular`.
- `section_misl.tex:24-47`: `IsTotallyDeltaModular`, `IsMinimalTotallyDeltaModular`, `matrixA1`,
  `matrixA1_isMinimalTotallyDeltaModular`, `matrixA1_isMinimalDeltaRegular`, `matrixA2`,
  `matrixA2_isMinimalTotallyDeltaModular`, `matrixA2_isMinimalDeltaRegular`, `IsAbcModular`,
  `HasDuplicativeRelation`.
- `section_misl.tex:59-67`: `submatrixInvDenLcm`, `submatrixInvDenLcm_dvd_iff`,
  `bruteForceMinDelta`, `isMinimalDeltaRegular_bruteForceMinDelta`,
  `minDeltaRegular_eq_bruteForceMinDelta`, `card_squareSubmatrixIndexPairs`.
- `\label{Lemma:lowerbound}` (`section_misl.tex:73-76`): `lcmNonzeroNatAbs_le_minDeltaRegular`,
  `lcm_entries_le_minDeltaRegular`.
- `\label{Lemma:upperbound}`, `\label{Lemma:upperbound:maxdet}`
  (`section_misl.tex:79-92`): `subdetLcm`, `isDeltaRegular_subdetLcm`,
  `minDeltaRegular_le_subdetLcm`, `hadamardUpperBound`, `isDeltaRegular_hadamardUpperBound`,
  `minDeltaRegular_le_hadamardUpperBound`.
- `section_misl.tex:107-121`: `matrixA3`, `matrixA3_lcmNonzeroNatAbs`, `matrixA3_subdetLcm`,
  `matrixA3_hadamardUpperBound`, `matrixA3_isMinimalDeltaRegular`, `matrixA4`,
  `matrixA4_lcmNonzeroNatAbs`, `matrixA4_subdetLcm`, `matrixA4_hadamardUpperBound`,
  `matrixA4_isMinimalDeltaRegular`.
- `\label{Remark:upperbound}` (`section_misl.tex:125-144`): `remark33CounterexampleMatrix`,
  `remark3_3_real_counterexample`, `remark3_3_real_submatrix_det_bound`,
  `remark3_3_int_nonsingular_submatrix_det_bound`, `maxRowNormGeOne`,
  `remark3_3_submatrix_det_bound`, `nonsquareUpperBound`, `isDeltaRegular_nonsquareUpperBound`,
  `minDeltaRegular_le_nonsquareUpperBound`, `matrixA5`, `matrixA5_isMinimalDeltaRegular`,
  `matrixA5_hadamardUpperBound`, `matrixA5_nonsquareUpperBound`, `matrixA5_isAbcModular`,
  `matrixA5_hasDuplicativeRelation`.

## Formalization Notes

- **Remark 3.3 (`\label{Remark:upperbound}`, `section_misl.tex:125-135`, `arXiv:2410.22147v1`)**:
  the paper states for an arbitrary non-square real matrix `A ∈ ℝ^{m × n}` (`n < m`) and
  `w × w` submatrix `R` that `|det R| ≤ (max_{i=1,…,w} ‖a_i‖₂)^n`, omitting the `max{1, ·}`
  floor used in Lemma 3.2(ii). For `remark33CounterexampleMatrix = [[1/2, 0], [0, 1/2], [0, 0]]`
  in `ℝ^{3 × 2}` (`n = 2 < m = 3`) and the non-singular `1 × 1` submatrix `R = (1/2)`,
  `|det R| = 1/2 > 1/4 = (max_i ‖a_i‖₂)^2` under both the selected-row and all-row maxima
  (`remark3_3_real_counterexample`). The sharp repair over `ℝ^{m × n}` inserts `max{1, ·}`
  (`remark3_3_real_submatrix_det_bound`), and for non-singular `w × w` submatrices (`0 < w`) of
  integer matrices `A ∈ ℤ^{m × n}` no `max{1, ·}` floor is needed
  (`remark3_3_int_nonsingular_submatrix_det_bound`).
-/

public section

namespace Papers.arxiv_2410_22147

open Matrix

/-! ### `1`-regularity vs. total unimodularity (`section_misl.tex:13-19`) -/

/-- The `1 × 1` rational matrix `(1/2)`, witnessing that `1`-regular matrices need not be
integral or totally unimodular (`section_misl.tex:16-17`). -/
@[expose] def halfOneMatrix : Matrix (Fin 1) (Fin 1) ℚ :=
  Matrix.of fun _ _ ↦ (1 / 2 : ℚ)

@[simp]
lemma halfOneMatrix_apply (i j : Fin 1) : halfOneMatrix i j = 1 / 2 :=
  rfl

/-- `halfOneMatrix = (1/2)` is `1`-regular (`section_misl.tex:17`). -/
theorem halfOneMatrix_isDeltaRegular_one : halfOneMatrix.IsDeltaRegular 1 := by
  rw [Matrix.isDeltaRegular_iff]
  refine ⟨Nat.one_pos, fun k r c hdet i j ↦ ?_⟩
  match k with
  | 0 => exact Fin.elim0 i
  | 1 =>
    fin_cases i
    fin_cases j
    refine ⟨2, ?_⟩
    have hmul : ((halfOneMatrix.submatrix r c) * (halfOneMatrix.submatrix r c)⁻¹) 0 0 = 1 := by
      rw [mul_nonsing_inv _ hdet, one_apply_eq]
    change ∑ l : Fin 1, halfOneMatrix (r 0) (c l) * (halfOneMatrix.submatrix r c)⁻¹ l 0 = 1 at hmul
    rw [Finset.univ_unique, Finset.sum_singleton] at hmul
    have h0 : (default : Fin 1) = 0 := rfl
    rw [h0, halfOneMatrix_apply] at hmul
    norm_num at hmul ⊢
  | k' + 2 =>
    exfalso
    apply hdet.ne_zero
    obtain ⟨a, b, hab, hr_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt r (by simp)
    exact det_zero_of_row_eq hab (by ext col; simp [hr_eq])

/-- `halfOneMatrix = (1/2)` is not totally unimodular (`section_misl.tex:16-17`). -/
theorem halfOneMatrix_not_isTotallyUnimodular : ¬ halfOneMatrix.IsTotallyUnimodular := by
  intro htu
  obtain ⟨s, hs⟩ := htu.apply 0 0
  rw [halfOneMatrix_apply] at hs
  cases s <;> norm_num at hs

/-- For an integer matrix `A : Matrix m n ℤ`, `1`-regularity is equivalent to total unimodularity
(`section_misl.tex:18-19`). -/
theorem int_isDeltaRegular_one_iff_isTotallyUnimodular {m n : Type*} (A : Matrix m n ℤ) :
    (A.map (Int.cast : ℤ → ℚ)).IsDeltaRegular 1 ↔ A.IsTotallyUnimodular :=
  Matrix.int_isDeltaRegular_one_iff_isTotallyUnimodular A

/-! ### Total $\Delta$-modularity, $\{a, b, c\}$-modularity, and separation witnesses -/

/-- An integer matrix `A : Matrix m n ℤ` is *totally `Δ`-modular* (`Δ : ℕ`) if every square
submatrix `R` of `A` satisfies `|det R| ≤ Δ` (`section_misl.tex:25-26`). -/
@[expose] def IsTotallyDeltaModular {m n : Type*} (Δ : ℕ) (A : Matrix m n ℤ) : Prop :=
  ∀ (k : ℕ) (r : Fin k → m) (c : Fin k → n), (A.submatrix r c).det.natAbs ≤ Δ

@[simp]
lemma isTotallyDeltaModular_iff {m n : Type*} {Δ : ℕ} {A : Matrix m n ℤ} :
    IsTotallyDeltaModular Δ A ↔
      ∀ (k : ℕ) (r : Fin k → m) (c : Fin k → n), (A.submatrix r c).det.natAbs ≤ Δ :=
  Iff.rfl

/-- An integer matrix `A` is *minimal totally `Δ`-modular* if `A` is totally `Δ`-modular and not
totally `s`-modular for any `s < Δ` (`section_misl.tex:27`). -/
@[expose] def IsMinimalTotallyDeltaModular {m n : Type*} (Δ : ℕ) (A : Matrix m n ℤ) : Prop :=
  IsTotallyDeltaModular Δ A ∧ ∀ s : ℕ, s < Δ → ¬ IsTotallyDeltaModular s A

@[simp]
lemma isMinimalTotallyDeltaModular_iff {m n : Type*} {Δ : ℕ} {A : Matrix m n ℤ} :
    IsMinimalTotallyDeltaModular Δ A ↔
      IsTotallyDeltaModular Δ A ∧ ∀ s : ℕ, s < Δ → ¬ IsTotallyDeltaModular s A :=
  Iff.rfl

private lemma submatrix_two_det_natAbs_le {m n : Type*} (A : Matrix m n ℤ) (Δ : ℕ)
    (h : ∀ i₀ i₁ : m, ∀ j₀ j₁ : n, (A i₀ j₀ * A i₁ j₁ - A i₀ j₁ * A i₁ j₀).natAbs ≤ Δ)
    (r : Fin 2 → m) (c : Fin 2 → n) : (A.submatrix r c).det.natAbs ≤ Δ := by
  rw [det_fin_two]
  exact h (r 0) (r 1) (c 0) (c 1)

private lemma submatrix_two_det_natAbs_dvd {m n : Type*} (A : Matrix m n ℤ) (Δ : ℕ)
    (h : ∀ i₀ i₁ : m, ∀ j₀ j₁ : n,
      A i₀ j₀ * A i₁ j₁ - A i₀ j₁ * A i₁ j₀ ≠ 0 →
      (A i₀ j₀ * A i₁ j₁ - A i₀ j₁ * A i₁ j₀).natAbs ∣ Δ)
    (r : Fin 2 → m) (c : Fin 2 → n) (hdet : (A.submatrix r c).det ≠ 0) :
    (A.submatrix r c).det.natAbs ∣ Δ := by
  rw [det_fin_two] at hdet ⊢
  exact h (r 0) (r 1) (c 0) (c 1) hdet

/-- Separation matrix `A₁ = diag(5, 5, 1)` (`section_misl.tex:31-33`). -/
@[expose] def matrixA1 : Matrix (Fin 3) (Fin 3) ℤ :=
  diagonal ![5, 5, 1]

/-- `matrixA1` is minimal totally `25`-modular (`section_misl.tex:35`). -/
theorem matrixA1_isMinimalTotallyDeltaModular : IsMinimalTotallyDeltaModular 25 matrixA1 := by
  refine ⟨fun k r c ↦ ?_, fun s hs htot ↦ ?_⟩
  · match k with
    | 0 => simp
    | 1 =>
      rw [det_fin_one]
      change (matrixA1 (r 0) (c 0)).natAbs ≤ 25
      generalize r 0 = i₀
      generalize c 0 = j₀
      fin_cases i₀ <;> fin_cases j₀ <;> decide
    | 2 =>
      refine submatrix_two_det_natAbs_le matrixA1 25 (fun i₀ i₁ j₀ j₁ ↦ ?_) r c
      fin_cases i₀ <;> fin_cases i₁ <;> fin_cases j₀ <;> fin_cases j₁ <;> decide
    | 3 =>
      by_cases hrinj : Function.Injective r
      · by_cases hcinj : Function.Injective c
        · let er : Equiv.Perm (Fin 3) :=
            Equiv.ofBijective r ((Fintype.bijective_iff_injective_and_card r).mpr ⟨hrinj, rfl⟩)
          let ec : Equiv.Perm (Fin 3) :=
            Equiv.ofBijective c ((Fintype.bijective_iff_injective_and_card c).mpr ⟨hcinj, rfl⟩)
          have hsub : matrixA1.submatrix r c = (matrixA1.submatrix id ec).submatrix er id := by
            ext i j
            rfl
          rw [hsub, det_permute]
          rw [← det_transpose, transpose_submatrix, det_permute, det_transpose,
            Int.natAbs_mul, Int.natAbs_mul]
          have hdet : matrixA1.det = 25 := by
            rw [matrixA1, det_diagonal, Fin.prod_univ_three]
            decide
          rw [hdet]
          rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp (Equiv.Perm.sign er).val_inv with
            ⟨her, _⟩ | ⟨her, _⟩ <;>
          rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp (Equiv.Perm.sign ec).val_inv with
            ⟨hec, _⟩ | ⟨hec, _⟩ <;>
          simp [her, hec]
        · obtain ⟨a, b, hceq, hab⟩ := Function.not_injective_iff.mp hcinj
          rw [det_zero_of_column_eq hab (fun i ↦ by simp [hceq])]
          simp
      · obtain ⟨a, b, hreq, hab⟩ := Function.not_injective_iff.mp hrinj
        rw [det_zero_of_row_eq hab (by ext j; simp [hreq])]
        simp
    | k' + 4 =>
      obtain ⟨a, b, hab, hreq⟩ := Fintype.exists_ne_map_eq_of_card_lt r (by simp)
      rw [det_zero_of_row_eq hab (by ext j; simp [hreq])]
      simp
  · have h25 := htot 3 id id
    rw [submatrix_id_id, matrixA1, det_diagonal, Fin.prod_univ_three] at h25
    norm_num at h25
    omega

/-- `matrixA1` is minimal `5`-regular (`section_misl.tex:35`). -/
theorem matrixA1_isMinimalDeltaRegular :
    (matrixA1.map (Int.cast : ℤ → ℚ)).IsMinimalDeltaRegular 5 :=
  Matrix.isMinimalDeltaRegular_diag_five_five_one

/-- Separation matrix `A₂ = [[1, 0, 0], [0, 2, 3]]` (`section_misl.tex:33`). -/
@[expose] def matrixA2 : Matrix (Fin 2) (Fin 3) ℤ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0
    | 1, 0 => 0 | 1, 1 => 2 | 1, 2 => 3

/-- `matrixA2` is minimal totally `3`-modular (`section_misl.tex:36`). -/
theorem matrixA2_isMinimalTotallyDeltaModular : IsMinimalTotallyDeltaModular 3 matrixA2 := by
  refine ⟨fun k r c ↦ ?_, fun s hs htot ↦ ?_⟩
  · match k with
    | 0 => simp
    | 1 =>
      rw [det_fin_one]
      change (matrixA2 (r 0) (c 0)).natAbs ≤ 3
      generalize r 0 = i₀
      generalize c 0 = j₀
      fin_cases i₀ <;> fin_cases j₀ <;> decide
    | 2 =>
      refine submatrix_two_det_natAbs_le matrixA2 3 (fun i₀ i₁ j₀ j₁ ↦ ?_) r c
      fin_cases i₀ <;> fin_cases i₁ <;> fin_cases j₀ <;> fin_cases j₁ <;> decide
    | k' + 3 =>
      obtain ⟨a, b, hab, hreq⟩ := Fintype.exists_ne_map_eq_of_card_lt r (by simp)
      rw [det_zero_of_row_eq hab (by ext j; simp [hreq])]
      simp
  · have h3 := htot 1 (fun _ ↦ 1) (fun _ ↦ 2)
    rw [det_fin_one] at h3
    change (3 : ℤ).natAbs ≤ s at h3
    norm_num at h3
    omega

/-- `matrixA2` is minimal `6`-regular (`section_misl.tex:37`). -/
theorem matrixA2_isMinimalDeltaRegular :
    (matrixA2.map (Int.cast : ℤ → ℚ)).IsMinimalDeltaRegular 6 := by
  have hreg6 : (matrixA2.map (Int.cast : ℤ → ℚ)).IsDeltaRegular 6 := by
    apply isDeltaRegular_of_submatrix_det_dvd (by decide : 0 < 6) matrixA2
    intro k
    match k with
    | 0 => intro _ _ _; simp
    | 1 =>
      intro r c hdet
      rw [det_fin_one] at hdet ⊢
      change matrixA2 (r 0) (c 0) ≠ 0 at hdet
      change (matrixA2 (r 0) (c 0)).natAbs ∣ 6
      revert hdet
      generalize r 0 = i₀
      generalize c 0 = j₀
      fin_cases i₀ <;> fin_cases j₀ <;> decide
    | 2 =>
      refine submatrix_two_det_natAbs_dvd matrixA2 6 (fun i₀ i₁ j₀ j₁ hdet ↦ ?_)
      revert hdet
      fin_cases i₀ <;> fin_cases i₁ <;> fin_cases j₀ <;> fin_cases j₁ <;> decide
    | k' + 3 =>
      intro r c hdet
      exfalso
      apply hdet
      obtain ⟨a, b, hab, hreq⟩ := Fintype.exists_ne_map_eq_of_card_lt r (by simp)
      exact det_zero_of_row_eq hab (by ext j; simp [hreq])
  rw [Matrix.isMinimalDeltaRegular_iff]
  refine ⟨hreg6, fun s hs hreg ↦ ?_⟩
  have hdvd2 := natAbs_entry_dvd_of_isDeltaRegular hreg (i := 1) (j := 1) (by decide)
  have hdvd3 := natAbs_entry_dvd_of_isDeltaRegular hreg (i := 1) (j := 2) (by decide)
  change 2 ∣ s at hdvd2
  change 3 ∣ s at hdvd3
  have hdvd6 : 6 ∣ s := Nat.lcm_dvd hdvd2 hdvd3
  exact Nat.not_le_of_lt hs (Nat.le_of_dvd hreg.pos hdvd6)

/-- An integer matrix `A : Matrix m n ℤ` is `{a, b, c}`-modular with `a ≥ b ≥ c ≥ 0` if every
`(n × n)`-subdeterminant of `A` has absolute value in `{0, a, b, c}` (`section_misl.tex:40-43`). -/
@[expose] def IsAbcModular {m n : Type*} [Fintype n] [DecidableEq n]
    (a b c : ℤ) (A : Matrix m n ℤ) : Prop :=
  0 ≤ c ∧ c ≤ b ∧ b ≤ a ∧
    ∀ r : n → m,
      let d := |(A.submatrix r id).det|
      d = 0 ∨ d = a ∨ d = b ∨ d = c

/-- An integer matrix `A : Matrix m n ℤ` possesses a *duplicative relation* if it has nonzero
`(n × n)`-subdeterminants `k₁` and `k₂` satisfying `2 |k₁| = |k₂|` (`section_misl.tex:46-47`). -/
@[expose] def HasDuplicativeRelation {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℤ) : Prop :=
  ∃ r₁ r₂ : n → m,
    let k₁ := (A.submatrix r₁ id).det
    let k₂ := (A.submatrix r₂ id).det
    k₁ ≠ 0 ∧ k₂ ≠ 0 ∧ 2 * |k₁| = |k₂|

/-! ### Brute-force inverse-denominator characterization (`section_misl.tex:59-67`) -/

private lemma rat_mul_natCast_isInt_iff_den_dvd (q : ℚ) (d : ℕ) :
    (∃ z : ℤ, (z : ℚ) = (d : ℚ) * q) ↔ q.den ∣ d := by
  have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hmul_den : (q.den : ℚ) * q = (q.num : ℚ) := by
    calc
      (q.den : ℚ) * q = (q.den : ℚ) * ((q.num : ℚ) / (q.den : ℚ)) :=
        congrArg ((q.den : ℚ) * ·) (Rat.num_div_den q).symm
      _ = (q.num : ℚ) := mul_div_cancel₀ (q.num : ℚ) hden_ne
  constructor
  · rintro ⟨z, hz⟩
    have h1 : (z : ℚ) * (q.den : ℚ) = (d : ℚ) * (q.num : ℚ) := by
      calc
        (z : ℚ) * (q.den : ℚ) = (d : ℚ) * ((q.den : ℚ) * q) := by rw [hz]; ring
        _ = (d : ℚ) * (q.num : ℚ) := by rw [hmul_den]
    have h1_int : z * (q.den : ℤ) = (d : ℤ) * q.num := by exact_mod_cast h1
    have h1_nat : z.natAbs * q.den = d * q.num.natAbs := by
      simpa [Int.natAbs_mul] using congrArg Int.natAbs h1_int
    have hdvd_mul : q.den ∣ d * q.num.natAbs := ⟨z.natAbs, by linarith⟩
    exact q.reduced.symm.dvd_of_dvd_mul_right hdvd_mul
  · rintro ⟨m, rfl⟩
    refine ⟨(m : ℤ) * q.num, ?_⟩
    push_cast
    calc
      (m : ℚ) * (q.num : ℚ) = (m : ℚ) * ((q.den : ℚ) * q) := by rw [hmul_den]
      _ = ((q.den : ℚ) * (m : ℚ)) * q := by ring

/-- Least common multiple `Δ_R` of the denominators of all entries of `R⁻¹` for a square rational
matrix `R : Matrix (Fin w) (Fin w) ℚ` (`section_misl.tex:60-61`). -/
noncomputable def submatrixInvDenLcm {w : ℕ} (R : Matrix (Fin w) (Fin w) ℚ) : ℕ :=
  Finset.univ.lcm fun ij : Fin w × Fin w ↦ (R⁻¹ ij.1 ij.2).den

/-- `submatrixInvDenLcm R` is strictly positive. -/
theorem submatrixInvDenLcm_pos {w : ℕ} (R : Matrix (Fin w) (Fin w) ℚ) :
    0 < submatrixInvDenLcm R := by
  rw [submatrixInvDenLcm, Nat.pos_iff_ne_zero, Finset.lcm_ne_zero_iff]
  intro ij _
  exact (R⁻¹ ij.1 ij.2).den_nz

/-- `d • R⁻¹` has integer entries if and only if `submatrixInvDenLcm R` divides `d`
(`section_misl.tex:61`). -/
theorem submatrixInvDenLcm_dvd_iff {w : ℕ} (R : Matrix (Fin w) (Fin w) ℚ) (d : ℕ) :
    (∀ i j : Fin w, ∃ z : ℤ, (z : ℚ) = (d : ℚ) * R⁻¹ i j) ↔ submatrixInvDenLcm R ∣ d := by
  rw [submatrixInvDenLcm, Finset.lcm_dvd_iff]
  constructor
  · intro h ij _
    exact (rat_mul_natCast_isInt_iff_den_dvd _ d).mp (h ij.1 ij.2)
  · intro h i j
    exact (rat_mul_natCast_isInt_iff_den_dvd _ d).mpr (h (i, j) (Finset.mem_univ (i, j)))

/-- Brute-force formula for the minimal `Δ`-regularity of a rational (or integer) matrix `A`:
the least common multiple of `Δ_R = submatrixInvDenLcm R` over all non-singular `w × w`
submatrices `R` of `A` with `w ≤ min(|m|, |n|)` (`section_misl.tex:59-62`). -/
noncomputable def bruteForceMinDelta {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℚ) : ℕ :=
  (Finset.Iic (min (Fintype.card m) (Fintype.card n))).lcm fun w ↦
    Finset.univ.lcm fun rc : (Fin w → m) × (Fin w → n) ↦
      if (A.submatrix rc.1 rc.2).det = 0 then 1 else submatrixInvDenLcm (A.submatrix rc.1 rc.2)

/-- `bruteForceMinDelta A` is strictly positive. -/
theorem bruteForceMinDelta_pos {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℚ) :
    0 < bruteForceMinDelta A := by
  rw [bruteForceMinDelta, Nat.pos_iff_ne_zero, Finset.lcm_ne_zero_iff]
  intro w _
  rw [Finset.lcm_ne_zero_iff]
  intro rc _
  split_ifs
  · exact Nat.one_ne_zero
  · exact (submatrixInvDenLcm_pos _).ne'

/-- A finite rational matrix `A` is `Δ`-regular if and only if `0 < Δ` and `bruteForceMinDelta A`
divides `Δ` (`section_misl.tex:60-62`). -/
theorem bruteForceMinDelta_dvd_iff_isDeltaRegular {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℚ) (Δ : ℕ) :
    0 < Δ ∧ bruteForceMinDelta A ∣ Δ ↔ A.IsDeltaRegular Δ := by
  rw [Matrix.isDeltaRegular_iff]
  refine and_congr Iff.rfl ⟨fun hdvd k r c hdet ↦ ?_, fun hreg ↦ ?_⟩
  · have hdet_ne : (A.submatrix r c).det ≠ 0 := hdet.ne_zero
    have hr_inj : Function.Injective r := by
      intro a b hab
      by_contra hne
      exact hdet_ne (det_zero_of_row_eq hne (by ext j; simp [hab]))
    have hc_inj : Function.Injective c := by
      intro a b hab
      by_contra hne
      exact hdet_ne (det_zero_of_column_eq hne (fun i ↦ by simp [hab]))
    have hk_le : k ≤ min (Fintype.card m) (Fintype.card n) :=
      le_min (by simpa using Fintype.card_le_of_injective r hr_inj)
        (by simpa using Fintype.card_le_of_injective c hc_inj)
    have hdvd_inner : submatrixInvDenLcm (A.submatrix r c) ∣
        Finset.univ.lcm fun rc : (Fin k → m) × (Fin k → n) ↦
          if (A.submatrix rc.1 rc.2).det = 0 then 1
          else submatrixInvDenLcm (A.submatrix rc.1 rc.2) := by
      have hdvd0 := Finset.dvd_lcm
        (f := fun rc : (Fin k → m) × (Fin k → n) ↦
          if (A.submatrix rc.1 rc.2).det = 0 then 1
          else submatrixInvDenLcm (A.submatrix rc.1 rc.2))
        (Finset.mem_univ (r, c))
      simpa [hdet_ne] using hdvd0
    have hdvd_all : submatrixInvDenLcm (A.submatrix r c) ∣ bruteForceMinDelta A :=
      hdvd_inner.trans (Finset.dvd_lcm (Finset.mem_Iic.mpr hk_le))
    exact (submatrixInvDenLcm_dvd_iff _ Δ).mpr (hdvd_all.trans hdvd)
  · rw [bruteForceMinDelta, Finset.lcm_dvd_iff]
    intro w _
    rw [Finset.lcm_dvd_iff]
    rintro ⟨r, c⟩ _
    split_ifs with hdet0
    · exact one_dvd Δ
    · exact (submatrixInvDenLcm_dvd_iff _ Δ).mp (hreg w r c (IsUnit.mk0 _ hdet0))

/-- **Brute-force minimal `Δ`-regularity formula (`section_misl.tex:59-62`).** For every finite
rational matrix `A`, `bruteForceMinDelta A` is its minimal `Δ`-regularity. -/
theorem isMinimalDeltaRegular_bruteForceMinDelta {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℚ) :
    A.IsMinimalDeltaRegular (bruteForceMinDelta A) := by
  rw [Matrix.isMinimalDeltaRegular_iff]
  refine ⟨(bruteForceMinDelta_dvd_iff_isDeltaRegular A _).mp ⟨bruteForceMinDelta_pos A, dvd_rfl⟩,
    fun s hs hreg ↦ ?_⟩
  obtain ⟨hs_pos, hdvd⟩ := (bruteForceMinDelta_dvd_iff_isDeltaRegular A s).mpr hreg
  exact Nat.not_le_of_lt hs (Nat.le_of_dvd hs_pos hdvd)

/-- `A.minDeltaRegular` equals `bruteForceMinDelta A` (`section_misl.tex:62`). -/
theorem minDeltaRegular_eq_bruteForceMinDelta {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℚ) :
    A.minDeltaRegular = bruteForceMinDelta A := by
  have hreg := (Matrix.isMinimalDeltaRegular_iff.mp (isMinimalDeltaRegular_bruteForceMinDelta A)).1
  exact (Matrix.isMinimalDeltaRegular_minDeltaRegular ⟨_, hreg⟩).unique
    (isMinimalDeltaRegular_bruteForceMinDelta A)

/-- Number of non-empty square submatrix index-set pairs `(S, T)` of an `m × n` matrix equals
`∑_{w=1}^{min(m, n)} C(m, w) C(n, w)` (`section_misl.tex:65-67`). -/
theorem card_squareSubmatrixIndexPairs (m n : ℕ) :
    ((Finset.Icc 1 (min m n)).sigma fun w ↦
      (Finset.univ : Finset (Fin m)).powersetCard w ×ˢ
        (Finset.univ : Finset (Fin n)).powersetCard w).card =
      ∑ w ∈ Finset.Icc 1 (min m n), m.choose w * n.choose w := by
  simp [Finset.card_sigma, Finset.card_product, Finset.card_powersetCard]

/-! ### Lemma 3.1 (`Lemma:lowerbound`): Lower bound on minimal $\Delta$-regularity -/

/-- Every finite integer matrix `A : Matrix m n ℤ` is `Δ`-regular for at least one `Δ : ℕ`. -/
theorem exists_isDeltaRegular_int {m n : Type*} [Finite m] [Finite n] (A : Matrix m n ℤ) :
    ∃ Δ : ℕ, (A.map (Int.cast : ℤ → ℚ)).IsDeltaRegular Δ := by
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  exact ⟨A.hadamardDeltaBound, A.isDeltaRegular_hadamardDeltaBound⟩

/-- **Lemma 3.1 (`Lemma:lowerbound`, `section_misl.tex:73-76`).** The minimal `Δ`-regularity of an
integer matrix `A` is bounded from below by the least common multiple of the absolute values of all
nonzero entries of `A`. -/
theorem lcmNonzeroNatAbs_le_minDeltaRegular {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℤ) :
    A.lcmNonzeroNatAbs ≤ (A.map (Int.cast : ℤ → ℚ)).minDeltaRegular :=
  Matrix.lcmNonzeroNatAbs_le_of_isDeltaRegular
    (Matrix.isMinimalDeltaRegular_iff.mp
      (Matrix.isMinimalDeltaRegular_minDeltaRegular (exists_isDeltaRegular_int A))).1

/-- Variant of Lemma 3.1 over all entries of `A` (including `0`, for which `Finset.lcm` is `0`). -/
theorem lcm_entries_le_minDeltaRegular {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℤ) :
    (Finset.univ.lcm fun p : m × n ↦ (A p.1 p.2).natAbs) ≤
      (A.map (Int.cast : ℤ → ℚ)).minDeltaRegular := by
  by_cases hzero : ∃ p : m × n, A p.1 p.2 = 0
  · obtain ⟨p, hp⟩ := hzero
    have hlcm0 : (Finset.univ.lcm fun q : m × n ↦ (A q.1 q.2).natAbs) = 0 := by
      rw [← zero_dvd_iff]
      have hdvd := Finset.dvd_lcm (f := fun q : m × n ↦ (A q.1 q.2).natAbs) (Finset.mem_univ p)
      simpa [hp] using hdvd
    rw [hlcm0]
    exact Nat.zero_le _
  · push Not at hzero
    have heq : (Finset.univ.lcm fun p : m × n ↦ (A p.1 p.2).natAbs) = A.lcmNonzeroNatAbs := by
      rw [lcmNonzeroNatAbs_def]
      refine Finset.lcm_congr rfl fun p _ ↦ ?_
      simp [hzero p]
    rw [heq]
    exact lcmNonzeroNatAbs_le_minDeltaRegular A

/-! ### Lemma 3.2 (`Lemma:upperbound`): Upper bounds on minimal $\Delta$-regularity -/

/-- Least common multiple `lcm { |det R| : R non-singular square submatrix of A }`
(`Lemma:upperbound` (i), `section_misl.tex:82-83`). -/
@[expose] def subdetLcm {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℤ) : ℕ :=
  (Finset.Iic (Fintype.card m)).lcm fun k ↦
    Finset.univ.lcm fun rc : (Fin k → m) × (Fin k → n) ↦
      if (A.submatrix rc.1 rc.2).det = 0 then 1 else (A.submatrix rc.1 rc.2).det.natAbs

/-- `subdetLcm A` is strictly positive. -/
theorem subdetLcm_pos {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℤ) :
    0 < subdetLcm A := by
  rw [subdetLcm, Nat.pos_iff_ne_zero, Finset.lcm_ne_zero_iff]
  intro k _
  rw [Finset.lcm_ne_zero_iff]
  intro rc _
  split_ifs with h
  · exact Nat.one_ne_zero
  · exact Int.natAbs_ne_zero.mpr h

/-- **Lemma 3.2 (i) (`Lemma:upperbound`, `section_misl.tex:82-83`).** Every integer matrix `A` is
`(subdetLcm A)`-regular. -/
theorem isDeltaRegular_subdetLcm {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℤ) :
    (A.map (Int.cast : ℤ → ℚ)).IsDeltaRegular (subdetLcm A) := by
  apply isDeltaRegular_of_submatrix_det_dvd (subdetLcm_pos A) A
  intro k r c hdet_ne
  have hr_inj : Function.Injective r := by
    intro a b hab
    by_contra hne
    apply hdet_ne
    exact det_zero_of_row_eq hne (by ext j; simp [hab])
  have hk_le : k ≤ Fintype.card m := by
    simpa using Fintype.card_le_of_injective r hr_inj
  have hdvd_inner : (A.submatrix r c).det.natAbs ∣
      Finset.univ.lcm fun rc : (Fin k → m) × (Fin k → n) ↦
        if (A.submatrix rc.1 rc.2).det = 0 then 1 else (A.submatrix rc.1 rc.2).det.natAbs := by
    have hdvd := Finset.dvd_lcm
      (f := fun rc : (Fin k → m) × (Fin k → n) ↦
        if (A.submatrix rc.1 rc.2).det = 0 then 1 else (A.submatrix rc.1 rc.2).det.natAbs)
      (Finset.mem_univ (r, c))
    simpa [hdet_ne] using hdvd
  exact hdvd_inner.trans (Finset.dvd_lcm (Finset.mem_Iic.mpr hk_le))

/-- Upper bound `minDeltaRegular A ≤ subdetLcm A` (`Lemma:upperbound` (i),
`section_misl.tex:91`). -/
theorem minDeltaRegular_le_subdetLcm {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℤ) :
    (A.map (Int.cast : ℤ → ℚ)).minDeltaRegular ≤ subdetLcm A :=
  Matrix.minDeltaRegular_le (isDeltaRegular_subdetLcm A)

/-- Hadamard row-norm upper bound
`Δ^{UB} = lcm {1, …, ⌊∏_{i=1}^m max{1, ‖a_i‖₂}⌋}` (`eq:upperbound`, `section_misl.tex:86`). -/
noncomputable def hadamardUpperBound {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℤ) : ℕ :=
  Finset.lcm (Finset.Icc 1 ⌊∏ i : m, max (1 : ℝ) (Real.sqrt (∑ j : n, ((A i j : ℝ)) ^ 2))⌋₊) id

/-- Positivity of `hadamardUpperBound A` (`1 ∈ {1, …, N}`). -/
theorem hadamardUpperBound_pos {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℤ) :
    0 < hadamardUpperBound A := by
  rw [hadamardUpperBound, Nat.pos_iff_ne_zero, Finset.lcm_ne_zero_iff]
  intro k hk
  exact Nat.ne_of_gt (Finset.mem_Icc.mp hk).1

private lemma real_prod_le_prod' {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfga := hfg a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hfga (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))) hfs (hfa.trans hfga)

/-- **Lemma 3.2 (ii) (`Lemma:upperbound:maxdet`, `section_misl.tex:84-90`).** Every integer matrix
`A` is `(hadamardUpperBound A)`-regular. -/
theorem isDeltaRegular_hadamardUpperBound {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℤ) :
    (A.map (Int.cast : ℤ → ℚ)).IsDeltaRegular (hadamardUpperBound A) := by
  classical
  apply isDeltaRegular_of_submatrix_det_dvd (hadamardUpperBound_pos A) A
  intro k r c hdet_ne
  let R_ℤ : Matrix (Fin k) (Fin k) ℤ := A.submatrix r c
  let R_ℝ : Matrix (Fin k) (Fin k) ℝ := R_ℤ.map Int.cast
  have hr_inj : Function.Injective r := by
    intro a b hab
    by_contra hne
    apply hdet_ne
    exact det_zero_of_row_eq hne (by ext j; simp [hab])
  have hc_inj : Function.Injective c := by
    intro a b hab
    by_contra hne
    apply hdet_ne
    exact det_zero_of_column_eq hne (fun i ↦ by simp [hab])
  have h1 := Matrix.abs_det_le_prod_row_euclideanNorm R_ℝ
  have h2 : ∏ i : Fin k, Real.sqrt (∑ j : Fin k, (R_ℝ i j) ^ 2) ≤
      ∏ i : Fin k, Real.sqrt (∑ j : n, ((A (r i) j : ℝ)) ^ 2) := by
    refine real_prod_le_prod' Finset.univ (fun _ _ ↦ Real.sqrt_nonneg _) fun i _ ↦ ?_
    apply Real.sqrt_le_sqrt
    have hsum_img : ∑ j : Fin k, ((A (r i) (c j) : ℝ)) ^ 2 =
        ∑ col ∈ Finset.univ.image c, ((A (r i) col : ℝ)) ^ 2 :=
      (Finset.sum_image (f := fun col ↦ ((A (r i) col : ℝ)) ^ 2) (s := Finset.univ)
        fun _ _ _ _ hab ↦ hc_inj hab).symm
    simpa only [R_ℝ, R_ℤ, map_apply, submatrix_apply, hsum_img] using
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
  let w : m → ℝ := fun i ↦ max (1 : ℝ) (Real.sqrt (∑ j : n, ((A i j : ℝ)) ^ 2))
  have hw_ge1 : ∀ i : m, 1 ≤ w i := fun i ↦ le_max_left _ _
  have hprod_sub : ∀ s : Finset m, ∏ idx ∈ s, w idx ≤ ∏ idx : m, w idx := by
    intro s
    have hsdiff := Finset.prod_sdiff (f := w) (Finset.subset_univ s)
    have hge1 : 1 ≤ ∏ idx ∈ Finset.univ \ s, w idx := by
      simpa using real_prod_le_prod' (Finset.univ \ s) (f := fun _ ↦ 1) (g := w)
        (fun _ _ ↦ zero_le_one) fun idx _ ↦ hw_ge1 idx
    have hnonneg : 0 ≤ ∏ idx ∈ s, w idx :=
      Finset.prod_nonneg fun idx _ ↦ zero_le_one.trans (hw_ge1 idx)
    nlinarith
  have h3 : ∏ i : Fin k, Real.sqrt (∑ j : n, ((A (r i) j : ℝ)) ^ 2) ≤ ∏ i : m, w i := by
    calc
      ∏ i : Fin k, Real.sqrt (∑ j : n, ((A (r i) j : ℝ)) ^ 2)
          ≤ ∏ i : Fin k, w (r i) :=
            real_prod_le_prod' Finset.univ (fun _ _ ↦ Real.sqrt_nonneg _)
              fun _ _ ↦ le_max_right _ _
      _ = ∏ idx ∈ Finset.univ.image r, w idx :=
        (Finset.prod_image fun _ _ _ _ hab ↦ hr_inj hab).symm
      _ ≤ ∏ idx : m, w idx := hprod_sub _
  have hle_prod : (R_ℤ.det.natAbs : ℝ) ≤ ∏ i : m, w i := by
    have hdet_int : R_ℝ.det = (R_ℤ.det : ℝ) := by
      simpa [R_ℝ] using ((Int.castRingHom ℝ).map_det R_ℤ).symm
    have habs_cast : (R_ℤ.det.natAbs : ℝ) = |R_ℝ.det| := by
      rw [hdet_int, ← Int.cast_abs, ← Int.cast_natCast, Int.natCast_natAbs]
    rw [habs_cast]
    exact h1.trans (h2.trans h3)
  exact Finset.dvd_lcm (f := id)
    (Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hdet_ne),
      Nat.le_floor hle_prod⟩)

/-- Upper bound `minDeltaRegular A ≤ hadamardUpperBound A` (`Lemma:upperbound` (ii),
`section_misl.tex:91`). -/
theorem minDeltaRegular_le_hadamardUpperBound {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℤ) :
    (A.map (Int.cast : ℤ → ℚ)).minDeltaRegular ≤ hadamardUpperBound A :=
  Matrix.minDeltaRegular_le (isDeltaRegular_hadamardUpperBound A)

/-! ### Illustrative matrices `A₃` and `A₄` (`section_misl.tex:107-121`) -/

/-- Illustrative `2 × 2` matrix `A₃ = [[1, 1], [-1, 4]]` (`section_misl.tex:109-112`). -/
@[expose] def matrixA3 : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1  | 0, 1 => 1
    | 1, 0 => -1 | 1, 1 => 4

/-- Lemma 3.1 lower bound for `matrixA3` equals `lcm {1, 4} = 4` (`section_misl.tex:118`). -/
theorem matrixA3_lcmNonzeroNatAbs : matrixA3.lcmNonzeroNatAbs = 4 := by
  rw [Matrix.lcmNonzeroNatAbs_def]
  decide

/-- Lemma 3.2 (i) upper bound for `matrixA3` equals `lcm {1, 4, 5} = 20`
(`section_misl.tex:119`). -/
theorem matrixA3_subdetLcm : subdetLcm matrixA3 = 20 := by
  decide

/-- Lemma 3.2 (ii) Hadamard upper bound for `matrixA3` equals `lcm {1, …, 5} = 60`
(`section_misl.tex:120`). -/
theorem matrixA3_hadamardUpperBound : hadamardUpperBound matrixA3 = 60 := by
  have hfloor :
      ⌊∏ i : Fin 2, max (1 : ℝ) (Real.sqrt (∑ j : Fin 2, ((matrixA3 i j : ℝ)) ^ 2))⌋₊ = 5 := by
    rw [Fin.prod_univ_two]
    have h0 : max (1 : ℝ) (Real.sqrt (∑ j : Fin 2, ((matrixA3 0 j : ℝ)) ^ 2)) = Real.sqrt 2 := by
      have hs : ∑ j : Fin 2, ((matrixA3 0 j : ℝ)) ^ 2 = 2 := by
        rw [Fin.sum_univ_two]
        norm_num [matrixA3]
      rw [hs, max_eq_right]
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    have h1 : max (1 : ℝ) (Real.sqrt (∑ j : Fin 2, ((matrixA3 1 j : ℝ)) ^ 2)) = Real.sqrt 17 := by
      have hs : ∑ j : Fin 2, ((matrixA3 1 j : ℝ)) ^ 2 = 17 := by
        rw [Fin.sum_univ_two]
        norm_num [matrixA3]
      rw [hs, max_eq_right]
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    rw [h0, h1, Nat.floor_eq_iff (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsq17 : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
    have hsq_prod : (Real.sqrt 2 * Real.sqrt 17) ^ 2 = 34 := by
      calc
        (Real.sqrt 2 * Real.sqrt 17) ^ 2 = Real.sqrt 2 ^ 2 * Real.sqrt 17 ^ 2 := by ring
        _ = 34 := by rw [hsq2, hsq17]; norm_num
    have hpos : 0 ≤ Real.sqrt 2 * Real.sqrt 17 :=
      mul_nonneg (Real.sqrt_nonneg 2) (Real.sqrt_nonneg 17)
    push_cast
    constructor
    · nlinarith [sq_nonneg (Real.sqrt 2 * Real.sqrt 17 - 5), hsq_prod]
    · nlinarith [sq_nonneg (Real.sqrt 2 * Real.sqrt 17 - 6), hsq_prod]
  rw [hadamardUpperBound, hfloor]
  decide

/-- `matrixA3` is minimal `20`-regular (`section_misl.tex:119`). -/
theorem matrixA3_isMinimalDeltaRegular :
    (matrixA3.map (Int.cast : ℤ → ℚ)).IsMinimalDeltaRegular 20 := by
  have hreg20 : (matrixA3.map (Int.cast : ℤ → ℚ)).IsDeltaRegular 20 := by
    rw [← matrixA3_subdetLcm]
    exact isDeltaRegular_subdetLcm matrixA3
  rw [Matrix.isMinimalDeltaRegular_iff]
  refine ⟨hreg20, fun s hs hreg ↦ ?_⟩
  have hdvd4 := natAbs_entry_dvd_of_isDeltaRegular hreg (i := 1) (j := 1) (by decide)
  change 4 ∣ s at hdvd4
  let R : Matrix (Fin 2) (Fin 2) ℚ := (matrixA3.map (Int.cast : ℤ → ℚ)).submatrix id id
  have hR_det : IsUnit R.det := by
    rw [det_fin_two]
    norm_num [R, matrixA3]
  obtain ⟨z, hz⟩ := (Matrix.isDeltaRegular_iff.mp hreg).2 2 id id hR_det 0 0
  have hinv00 : R⁻¹ 0 0 = 4 / 5 := by
    have hmul0 : (R * R⁻¹) 0 0 = 1 := by rw [mul_nonsing_inv _ hR_det, one_apply_eq]
    have hmul1 : (R * R⁻¹) 1 0 = 0 := by rw [mul_nonsing_inv _ hR_det]; rfl
    change ∑ k : Fin 2, R 0 k * R⁻¹ k 0 = 1 at hmul0
    change ∑ k : Fin 2, R 1 k * R⁻¹ k 0 = 0 at hmul1
    have h00 : R 0 0 = 1 := by norm_num [R, matrixA3]
    have h01 : R 0 1 = 1 := by norm_num [R, matrixA3]
    have h10 : R 1 0 = -1 := by norm_num [R, matrixA3]
    have h11 : R 1 1 = 4 := by norm_num [R, matrixA3]
    rw [Fin.sum_univ_two, h00, h01] at hmul0
    rw [Fin.sum_univ_two, h10, h11] at hmul1
    linarith
  change (z : ℚ) = (s : ℚ) * R⁻¹ 0 0 at hz
  rw [hinv00] at hz
  have h5z : 5 * z = 4 * (s : ℤ) := by
    have hq : (5 : ℚ) * (z : ℚ) = 4 * (s : ℚ) := by linarith
    exact_mod_cast hq
  have hdvd5_int : (5 : ℤ) ∣ 4 * (s : ℤ) := ⟨z, h5z.symm⟩
  have hdvd5 : 5 ∣ 4 * s := Int.natCast_dvd_natCast.mp hdvd5_int
  have hdvd5s : 5 ∣ s := Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 5 4) hdvd5
  have hdvd20 : 20 ∣ s := Nat.lcm_dvd hdvd4 hdvd5s
  exact Nat.not_le_of_lt hs (Nat.le_of_dvd hreg.pos hdvd20)

/-- Illustrative `2 × 2` matrix `A₄ = [[1, 1], [0, 2]]` (`section_misl.tex:113-116`). -/
@[expose] def matrixA4 : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => 1
    | 1, 0 => 0 | 1, 1 => 2

/-- Lemma 3.1 lower bound for `matrixA4` equals `lcm {1, 2} = 2` (`section_misl.tex:121`). -/
theorem matrixA4_lcmNonzeroNatAbs : matrixA4.lcmNonzeroNatAbs = 2 := by
  rw [Matrix.lcmNonzeroNatAbs_def]
  decide

/-- Lemma 3.2 (i) upper bound for `matrixA4` equals `lcm {1, 2} = 2` (`section_misl.tex:121`). -/
theorem matrixA4_subdetLcm : subdetLcm matrixA4 = 2 := by
  decide

/-- Lemma 3.2 (ii) Hadamard upper bound for `matrixA4` equals `lcm {1, 2} = 2`
(`section_misl.tex:121`). -/
theorem matrixA4_hadamardUpperBound : hadamardUpperBound matrixA4 = 2 := by
  have hfloor :
      ⌊∏ i : Fin 2, max (1 : ℝ) (Real.sqrt (∑ j : Fin 2, ((matrixA4 i j : ℝ)) ^ 2))⌋₊ = 2 := by
    rw [Fin.prod_univ_two]
    have h0 : max (1 : ℝ) (Real.sqrt (∑ j : Fin 2, ((matrixA4 0 j : ℝ)) ^ 2)) = Real.sqrt 2 := by
      have hs : ∑ j : Fin 2, ((matrixA4 0 j : ℝ)) ^ 2 = 2 := by
        rw [Fin.sum_univ_two]
        norm_num [matrixA4]
      rw [hs, max_eq_right]
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    have h1 : max (1 : ℝ) (Real.sqrt (∑ j : Fin 2, ((matrixA4 1 j : ℝ)) ^ 2)) = 2 := by
      have hs : ∑ j : Fin 2, ((matrixA4 1 j : ℝ)) ^ 2 = 4 := by
        rw [Fin.sum_univ_two]
        norm_num [matrixA4]
      rw [hs]
      have h4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h4, max_eq_right (by norm_num)]
    rw [h0, h1, Nat.floor_eq_iff (mul_nonneg (Real.sqrt_nonneg _) (by norm_num))]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hpos2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    push_cast
    constructor
    · nlinarith [sq_nonneg (Real.sqrt 2 * 2 - 2)]
    · nlinarith [sq_nonneg (Real.sqrt 2 * 2 - 3)]
  rw [hadamardUpperBound, hfloor]
  decide

/-- `matrixA4` is minimal `2`-regular (`section_misl.tex:121`). -/
theorem matrixA4_isMinimalDeltaRegular :
    (matrixA4.map (Int.cast : ℤ → ℚ)).IsMinimalDeltaRegular 2 :=
  Matrix.isMinimalDeltaRegular_one_one_zero_two

/-! ### Remark 3.3 (`Remark:upperbound`) and `6 × 2` witness `A₅` (`section_misl.tex:125-144`) -/

/-- Real `3 × 2` matrix `[[1/2, 0], [0, 1/2], [0, 0]]` witnessing that the literal statement of
Remark 3.3 (`Remark:upperbound`, `section_misl.tex:125-135`) over `ℝ^{m × n}` fails when
`max{1, ·}` is omitted. -/
@[expose] noncomputable def remark33CounterexampleMatrix : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 / 2 | 0, 1 => 0
    | 1, 0 => 0     | 1, 1 => 1 / 2
    | 2, 0 => 0     | 2, 1 => 0

/-- Counterexample to the literal inequality in Remark 3.3 (`Remark:upperbound`,
`section_misl.tex:125-135`) over `ℝ^{m × n}` without `max{1, ·}`: for
`A = remark33CounterexampleMatrix ∈ ℝ^{3 × 2}` (`n = 2 < m = 3`) and the non-singular
`1 × 1` submatrix `R = (1/2)` (`w = 1 ≤ n`), both the selected-row maximum norm and the
all-rows maximum norm equal `1/2`, so `(max ‖a_i‖₂)^2 = 1/4 < 1/2 = |det R|`. -/
theorem remark3_3_real_counterexample :
    let r : Fin 1 → Fin 3 := fun _ ↦ 0
    let c : Fin 1 → Fin 2 := fun _ ↦ 0
    Fintype.card (Fin 2) < Fintype.card (Fin 3) ∧
      Function.Injective c ∧
      (remark33CounterexampleMatrix.submatrix r c).det ≠ 0 ∧
      (Finset.univ.sup' Finset.univ_nonempty
        fun i : Fin 1 ↦
          Real.sqrt (∑ j : Fin 2, (remark33CounterexampleMatrix (r i) j) ^ 2)) ^
        Fintype.card (Fin 2) < |(remark33CounterexampleMatrix.submatrix r c).det| ∧
      (Finset.univ.sup' Finset.univ_nonempty
        fun i : Fin 3 ↦
          Real.sqrt (∑ j : Fin 2, (remark33CounterexampleMatrix i j) ^ 2)) ^
        Fintype.card (Fin 2) < |(remark33CounterexampleMatrix.submatrix r c).det| := by
  dsimp only
  have hdet : (remark33CounterexampleMatrix.submatrix (fun _ : Fin 1 ↦ (0 : Fin 3))
      (fun _ : Fin 1 ↦ (0 : Fin 2))).det = 1 / 2 := by
    rw [det_fin_one]
    norm_num [remark33CounterexampleMatrix]
  have hrow0 : Real.sqrt (∑ j : Fin 2, (remark33CounterexampleMatrix 0 j) ^ 2) = 1 / 2 := by
    rw [Fin.sum_univ_two]
    have hsq : (remark33CounterexampleMatrix 0 0) ^ 2 +
        (remark33CounterexampleMatrix 0 1) ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      norm_num [remark33CounterexampleMatrix]
    rw [hsq, Real.sqrt_sq (by norm_num)]
  have hrow1 : Real.sqrt (∑ j : Fin 2, (remark33CounterexampleMatrix 1 j) ^ 2) = 1 / 2 := by
    rw [Fin.sum_univ_two]
    have hsq : (remark33CounterexampleMatrix 1 0) ^ 2 +
        (remark33CounterexampleMatrix 1 1) ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      norm_num [remark33CounterexampleMatrix]
    rw [hsq, Real.sqrt_sq (by norm_num)]
  have hrow2 : Real.sqrt (∑ j : Fin 2, (remark33CounterexampleMatrix 2 j) ^ 2) = 0 := by
    rw [Fin.sum_univ_two]
    norm_num [remark33CounterexampleMatrix]
  have hsup1 :
      (Finset.univ.sup' Finset.univ_nonempty fun i : Fin 1 ↦
        Real.sqrt (∑ j : Fin 2, (remark33CounterexampleMatrix 0 j) ^ 2)) = 1 / 2 :=
    le_antisymm
      (Finset.sup'_le _ _ fun _ _ ↦ hrow0.le)
      (hrow0.ge.trans (Finset.le_sup' (fun _ : Fin 1 ↦
        Real.sqrt (∑ j : Fin 2, (remark33CounterexampleMatrix 0 j) ^ 2))
        (Finset.mem_univ (0 : Fin 1))))
  have hsup3_nonneg : 0 ≤ Finset.univ.sup' Finset.univ_nonempty fun i : Fin 3 ↦
      Real.sqrt (∑ j : Fin 2, (remark33CounterexampleMatrix i j) ^ 2) :=
    (Real.sqrt_nonneg _).trans
      (Finset.le_sup' (fun i : Fin 3 ↦ Real.sqrt (∑ j : Fin 2,
        (remark33CounterexampleMatrix i j) ^ 2)) (Finset.mem_univ (0 : Fin 3)))
  have hsup3_le : (Finset.univ.sup' Finset.univ_nonempty fun i : Fin 3 ↦
      Real.sqrt (∑ j : Fin 2, (remark33CounterexampleMatrix i j) ^ 2)) ≤ 1 / 2 := by
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    fin_cases i
    · exact hrow0.le
    · exact hrow1.le
    · exact le_of_eq_of_le hrow2 (by norm_num)
  refine ⟨by decide, fun a b _ ↦ Subsingleton.elim a b, ?_, ?_, ?_⟩
  · rw [hdet]
    norm_num
  · rw [hdet, hsup1]
    simp only [Fintype.card_fin]
    norm_num
  · rw [hdet]
    simp only [Fintype.card_fin]
    have hpow : (Finset.univ.sup' Finset.univ_nonempty fun i : Fin 3 ↦
        Real.sqrt (∑ j : Fin 2, (remark33CounterexampleMatrix i j) ^ 2)) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
      pow_le_pow_left₀ hsup3_nonneg hsup3_le 2
    norm_num at hpow ⊢
    linarith

private lemma one_le_fold_max {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    1 ≤ s.fold max (1 : ℝ) f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    exact le_max_of_le_right ih

private lemma apply_le_fold_max {ι : Type*} (s : Finset ι) (f : ι → ℝ) {i : ι} (hi : i ∈ s) :
    f i ≤ s.fold max (1 : ℝ) f := by
  classical
  induction s using Finset.induction_on with
  | empty => exact False.elim (Finset.notMem_empty i hi)
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact le_max_left _ _
    · exact le_max_of_le_right (ih his)

/-- **Sharp real repair of Remark 3.3 (`Remark:upperbound`, `section_misl.tex:126-135`).** For
any `w × w` submatrix `R` of `A : Matrix m n ℝ` with `w ≤ n` and injective column selection
`c : Fin w → n`, inserting the `max{1, ·}` floor yields
`|det R| ≤ (max{1, max_{i=1,…,w} ‖a_{r i}‖₂})^n`. -/
theorem remark3_3_real_submatrix_det_bound {m n : Type*} [Fintype n] (A : Matrix m n ℝ)
    {w : ℕ} (hw : w ≤ Fintype.card n) (r : Fin w → m) (c : Fin w → n)
    (hc : Function.Injective c) :
    |(A.submatrix r c).det| ≤
      (Finset.univ.fold max (1 : ℝ) fun i : Fin w ↦
        Real.sqrt (∑ j : n, (A (r i) j) ^ 2)) ^ Fintype.card n :=
  Matrix.abs_submatrix_det_le_max_row_norm_pow A hw r c hc (one_le_fold_max Finset.univ _)
    fun i ↦ apply_le_fold_max Finset.univ (fun k : Fin w ↦
      Real.sqrt (∑ j : n, (A (r k) j) ^ 2)) (Finset.mem_univ i)

/-- **Sharp integer repair of Remark 3.3 (`Remark:upperbound`, `section_misl.tex:126-135`).** For
any non-singular `w × w` submatrix `R` (`0 < w`, `w ≤ n`, `det R ≠ 0`) of an integer matrix
`A : Matrix m n ℤ`, every selected row has Euclidean norm at least `1`, so
`|det R| ≤ (max_{i=1,…,w} ‖a_{r i}‖₂)^n` holds without inserting `max{1, ·}`. -/
theorem remark3_3_int_nonsingular_submatrix_det_bound {m n : Type*} [Fintype n]
    (A : Matrix m n ℤ) {w : ℕ} (hw0 : 0 < w) (hw : w ≤ Fintype.card n)
    (r : Fin w → m) (c : Fin w → n) (hdet : (A.submatrix r c).det ≠ 0) :
    |((A.map (Int.cast : ℤ → ℝ)).submatrix r c).det| ≤
      (Finset.univ.sup' ⟨⟨0, hw0⟩, Finset.mem_univ _⟩ fun i : Fin w ↦
        Real.sqrt (∑ j : n, ((A (r i) j : ℝ)) ^ 2)) ^ Fintype.card n := by
  classical
  let hne : (Finset.univ : Finset (Fin w)).Nonempty := ⟨⟨0, hw0⟩, Finset.mem_univ _⟩
  have hc : Function.Injective c := by
    intro a b hab
    by_contra hne_ab
    apply hdet
    exact det_zero_of_column_eq hne_ab (fun i ↦ by simp [hab])
  let i₀ : Fin w := ⟨0, hw0⟩
  have hrow_ne : ∃ j₀ : Fin w, A (r i₀) (c j₀) ≠ 0 := by
    by_contra hzero
    push Not at hzero
    apply hdet
    exact det_eq_zero_of_row_eq_zero i₀ (fun j ↦ hzero j)
  obtain ⟨j₀, hj₀⟩ := hrow_ne
  have hge1_int : (1 : ℝ) ≤ ((A (r i₀) (c j₀) : ℝ)) ^ 2 := by
    have h1 : (1 : ℤ) ≤ |A (r i₀) (c j₀)| := Int.one_le_abs hj₀
    have h1r : (1 : ℝ) ≤ |(A (r i₀) (c j₀) : ℝ)| := by exact_mod_cast h1
    nlinarith [sq_abs (A (r i₀) (c j₀) : ℝ)]
  have hge1_sum : (1 : ℝ) ≤ ∑ j : n, ((A (r i₀) j : ℝ)) ^ 2 :=
    hge1_int.trans (Finset.single_le_sum (f := fun j : n ↦ ((A (r i₀) j : ℝ)) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (c j₀)))
  have hge1_sqrt : (1 : ℝ) ≤ Real.sqrt (∑ j : n, ((A (r i₀) j : ℝ)) ^ 2) :=
    (Real.le_sqrt (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mpr
      (by simpa using hge1_sum)
  have hM1 : 1 ≤ Finset.univ.sup' hne fun i : Fin w ↦
      Real.sqrt (∑ j : n, ((A (r i) j : ℝ)) ^ 2) :=
    hge1_sqrt.trans (Finset.le_sup' (fun i : Fin w ↦
      Real.sqrt (∑ j : n, ((A (r i) j : ℝ)) ^ 2)) (Finset.mem_univ i₀))
  refine Matrix.abs_submatrix_det_le_max_row_norm_pow (A.map (Int.cast : ℤ → ℝ)) hw r c hc
    hM1 fun i ↦ ?_
  simpa only [Matrix.map_apply] using Finset.le_sup' (fun k : Fin w ↦
    Real.sqrt (∑ j : n, ((A (r k) j : ℝ)) ^ 2)) (Finset.mem_univ i)

/-- `max_{i} max{1, ‖a_i‖₂}` over all rows `a_i` of an integer matrix `A : Matrix m n ℤ`. -/
noncomputable def maxRowNormGeOne {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℤ) : ℝ :=
  Finset.univ.fold max (1 : ℝ) fun i : m ↦ Real.sqrt (∑ j : n, ((A i j : ℝ)) ^ 2)

lemma maxRowNormGeOne_def {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℤ) :
    maxRowNormGeOne A =
      Finset.univ.fold max (1 : ℝ) fun i : m ↦ Real.sqrt (∑ j : n, ((A i j : ℝ)) ^ 2) := by
  rfl

/-- **Remark 3.3 (`Remark:upperbound`, `section_misl.tex:126-135`, repaired with `max{1, ·}`).**
For any `w × w` submatrix `R` of `A : Matrix m n ℤ` with `w ≤ n` and injective column selection
`c : Fin w → n`, `|det R| ≤ (max_{i} max{1, ‖a_i‖₂})^n`. -/
theorem remark3_3_submatrix_det_bound {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℤ)
    {w : ℕ} (hw : w ≤ Fintype.card n) (r : Fin w → m) (c : Fin w → n) (hc : Function.Injective c) :
    |((A.map (Int.cast : ℤ → ℝ)).submatrix r c).det| ≤ (maxRowNormGeOne A) ^ Fintype.card n := by
  rw [maxRowNormGeOne_def]
  refine Matrix.abs_submatrix_det_le_max_row_norm_pow (A.map (Int.cast : ℤ → ℝ)) hw r c hc
    (one_le_fold_max Finset.univ _) fun i ↦ ?_
  simpa only [Matrix.map_apply] using apply_le_fold_max Finset.univ
    (fun idx : m ↦ Real.sqrt (∑ j : n, ((A idx j : ℝ)) ^ 2)) (Finset.mem_univ (r i))

/-- Non-square row-norm power upper bound
`lcm {1, …, ⌊(max_i max{1, ‖a_i‖₂})^n⌋}` (`Remark:upperbound`, `section_misl.tex:131, 144`). -/
noncomputable def nonsquareUpperBound {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℤ) : ℕ :=
  Finset.lcm (Finset.Icc 1 ⌊(maxRowNormGeOne A) ^ Fintype.card n⌋₊) id

/-- Positivity of `nonsquareUpperBound A` (`1 ∈ {1, …, N}`). -/
theorem nonsquareUpperBound_pos {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℤ) :
    0 < nonsquareUpperBound A := by
  rw [nonsquareUpperBound, Nat.pos_iff_ne_zero, Finset.lcm_ne_zero_iff]
  intro k hk
  exact Nat.ne_of_gt (Finset.mem_Icc.mp hk).1

/-- Every integer matrix `A : Matrix m n ℤ` is `(nonsquareUpperBound A)`-regular
(`Remark:upperbound`, `section_misl.tex:126-135`). -/
theorem isDeltaRegular_nonsquareUpperBound {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℤ) :
    (A.map (Int.cast : ℤ → ℚ)).IsDeltaRegular (nonsquareUpperBound A) := by
  apply isDeltaRegular_of_submatrix_det_dvd (nonsquareUpperBound_pos A) A
  intro k r c hdet_ne
  have hc_inj : Function.Injective c := by
    intro a b hab
    by_contra hne
    apply hdet_ne
    exact det_zero_of_column_eq hne (fun i ↦ by simp [hab])
  have hk_le : k ≤ Fintype.card n := by
    simpa using Fintype.card_le_of_injective c hc_inj
  have hbound := remark3_3_submatrix_det_bound A hk_le r c hc_inj
  have hdet_real :
      ((A.map (Int.cast : ℤ → ℝ)).submatrix r c).det = ((A.submatrix r c).det : ℝ) := by
    have hsub :
        (A.map (Int.cast : ℤ → ℝ)).submatrix r c =
          (Int.castRingHom ℝ).mapMatrix (A.submatrix r c) := by
      ext i j
      rfl
    rw [hsub, ← RingHom.map_det]
    rfl
  have habs_cast :
      ((A.submatrix r c).det.natAbs : ℝ) = |((A.map (Int.cast : ℤ → ℝ)).submatrix r c).det| := by
    rw [hdet_real, ← Int.cast_abs, ← Int.cast_natCast, Int.natCast_natAbs]
  rw [← habs_cast] at hbound
  have hle_floor : (A.submatrix r c).det.natAbs ≤ ⌊(maxRowNormGeOne A) ^ Fintype.card n⌋₊ :=
    Nat.le_floor hbound
  have hpos_det : 1 ≤ (A.submatrix r c).det.natAbs :=
    Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hdet_ne)
  exact Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨hpos_det, hle_floor⟩)

/-- Upper bound `minDeltaRegular A ≤ nonsquareUpperBound A` (`Remark:upperbound`). -/
theorem minDeltaRegular_le_nonsquareUpperBound {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℤ) :
    (A.map (Int.cast : ℤ → ℚ)).minDeltaRegular ≤ nonsquareUpperBound A :=
  Matrix.minDeltaRegular_le (isDeltaRegular_nonsquareUpperBound A)

/-- The `6 × 2` matrix `A₅` illustrating Remark 3.3 (`section_misl.tex:139-141`). -/
@[expose] def matrixA5 : Matrix (Fin 6) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -1 | 0, 1 => -1
    | 1, 0 => 0  | 1, 1 => -2
    | 2, 0 => 0  | 2, 1 => 2
    | 3, 0 => -1 | 3, 1 => 1
    | 4, 0 => 1  | 4, 1 => 0
    | 5, 0 => 1  | 5, 1 => 1

/-- `matrixA5` is minimal `2`-regular (`section_misl.tex:142`). -/
theorem matrixA5_isMinimalDeltaRegular :
    (matrixA5.map (Int.cast : ℤ → ℚ)).IsMinimalDeltaRegular 2 := by
  have hreg2 : (matrixA5.map (Int.cast : ℤ → ℚ)).IsDeltaRegular 2 := by
    apply isDeltaRegular_of_submatrix_det_dvd (by decide : 0 < 2) matrixA5
    intro k
    match k with
    | 0 => intro _ _ _; simp
    | 1 =>
      intro r c hdet
      rw [det_fin_one] at hdet ⊢
      change matrixA5 (r 0) (c 0) ≠ 0 at hdet
      change (matrixA5 (r 0) (c 0)).natAbs ∣ 2
      revert hdet
      generalize r 0 = i₀
      generalize c 0 = j₀
      fin_cases i₀ <;> fin_cases j₀ <;> decide
    | 2 =>
      refine submatrix_two_det_natAbs_dvd matrixA5 2 (fun i₀ i₁ j₀ j₁ hdet ↦ ?_)
      revert hdet
      fin_cases i₀ <;> fin_cases i₁ <;> fin_cases j₀ <;> fin_cases j₁ <;> decide
    | k' + 3 =>
      intro r c hdet
      exfalso
      apply hdet
      obtain ⟨a, b, hab, hceq⟩ := Fintype.exists_ne_map_eq_of_card_lt c (by simp)
      exact det_zero_of_column_eq hab (fun i ↦ by simp [hceq])
  rw [Matrix.isMinimalDeltaRegular_iff]
  refine ⟨hreg2, fun s hs hreg ↦ ?_⟩
  have hdvd2 := natAbs_entry_dvd_of_isDeltaRegular hreg (i := 2) (j := 1) (by decide)
  change 2 ∣ s at hdvd2
  exact Nat.not_le_of_lt hs (Nat.le_of_dvd hreg.pos hdvd2)

/-- `matrixA5` is `{2, 1, 0}`-modular and possesses a duplicative relation
(`section_misl.tex:40-47`). -/
theorem matrixA5_isAbcModular : IsAbcModular 2 1 0 matrixA5 := by
  refine ⟨le_rfl, zero_le_one, one_le_two, fun r ↦ ?_⟩
  dsimp only
  rw [det_fin_two]
  change let d := |matrixA5 (r 0) 0 * matrixA5 (r 1) 1 - matrixA5 (r 0) 1 * matrixA5 (r 1) 0|
    d = 0 ∨ d = 2 ∨ d = 1 ∨ d = 0
  generalize r 0 = i₀
  generalize r 1 = i₁
  fin_cases i₀ <;> fin_cases i₁ <;> decide

/-- `matrixA5` admits a duplicative `{0, 4}`/`{0, 1}` submatrix relation
(`section_misl.tex:44-47`). -/
theorem matrixA5_hasDuplicativeRelation : HasDuplicativeRelation matrixA5 := by
  refine ⟨![0, 4], ![0, 1], ?_⟩
  dsimp only
  rw [det_fin_two, det_fin_two]
  decide

private lemma matrixA5_rowNorm (i : Fin 6) :
    Real.sqrt (∑ j : Fin 2, ((matrixA5 i j : ℝ)) ^ 2) =
      match i with
      | 0 => Real.sqrt 2
      | 1 => 2
      | 2 => 2
      | 3 => Real.sqrt 2
      | 4 => 1
      | 5 => Real.sqrt 2 := by
  fin_cases i <;> dsimp only
  · rw [Fin.sum_univ_two]; norm_num [matrixA5]
  · rw [Fin.sum_univ_two]
    change Real.sqrt (((matrixA5 1 0 : ℝ)) ^ 2 + ((matrixA5 1 1 : ℝ)) ^ 2) = 2
    have hs : ((matrixA5 1 0 : ℝ)) ^ 2 + ((matrixA5 1 1 : ℝ)) ^ 2 = 2 ^ 2 := by
      norm_num [matrixA5]
    rw [hs, Real.sqrt_sq (by norm_num)]
  · rw [Fin.sum_univ_two]
    change Real.sqrt (((matrixA5 2 0 : ℝ)) ^ 2 + ((matrixA5 2 1 : ℝ)) ^ 2) = 2
    have hs : ((matrixA5 2 0 : ℝ)) ^ 2 + ((matrixA5 2 1 : ℝ)) ^ 2 = 2 ^ 2 := by
      norm_num [matrixA5]
    rw [hs, Real.sqrt_sq (by norm_num)]
  · rw [Fin.sum_univ_two]; norm_num [matrixA5]
  · rw [Fin.sum_univ_two]
    change Real.sqrt (((matrixA5 4 0 : ℝ)) ^ 2 + ((matrixA5 4 1 : ℝ)) ^ 2) = 1
    have hs : ((matrixA5 4 0 : ℝ)) ^ 2 + ((matrixA5 4 1 : ℝ)) ^ 2 = 1 ^ 2 := by
      norm_num [matrixA5]
    rw [hs, Real.sqrt_sq (by norm_num)]
  · rw [Fin.sum_univ_two]; norm_num [matrixA5]

/-- Lemma 3.2 (ii) Hadamard upper bound for `matrixA5` equals
`lcm {1, …, ⌊8 √2⌋} = 27720` (`section_misl.tex:143`). -/
theorem matrixA5_hadamardUpperBound : hadamardUpperBound matrixA5 = 27720 := by
  have h1le_sqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have hfloor :
      ⌊∏ i : Fin 6, max (1 : ℝ) (Real.sqrt (∑ j : Fin 2, ((matrixA5 i j : ℝ)) ^ 2))⌋₊ = 11 := by
    rw [Fin.prod_univ_six]
    simp only [matrixA5_rowNorm, max_eq_right h1le_sqrt2, max_eq_right (by norm_num : (1 : ℝ) ≤ 2),
      max_self]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hprod :
        Real.sqrt 2 * 2 * 2 * Real.sqrt 2 * 1 * Real.sqrt 2 = 8 * Real.sqrt 2 := by
      calc
        Real.sqrt 2 * 2 * 2 * Real.sqrt 2 * 1 * Real.sqrt 2
            = 4 * Real.sqrt 2 ^ 2 * Real.sqrt 2 := by ring
        _ = 8 * Real.sqrt 2 := by rw [hsq2]; ring
    rw [hprod, Nat.floor_eq_iff (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))]
    have hpos2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    push_cast
    constructor
    · nlinarith [sq_nonneg (8 * Real.sqrt 2 - 11)]
    · nlinarith [sq_nonneg (8 * Real.sqrt 2 - 12)]
  rw [hadamardUpperBound, hfloor]
  decide

/-- Remark 3.3 non-square upper bound for `matrixA5` equals `lcm {1, …, 4} = 12`
(`section_misl.tex:144`). -/
theorem matrixA5_nonsquareUpperBound : nonsquareUpperBound matrixA5 = 12 := by
  have hmax : maxRowNormGeOne matrixA5 = 2 := by
    apply le_antisymm
    · rw [maxRowNormGeOne]
      have hfold : ∀ s : Finset (Fin 6),
          s.fold max (1 : ℝ) (fun i ↦ Real.sqrt (∑ j : Fin 2, ((matrixA5 i j : ℝ)) ^ 2)) ≤ 2 := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => norm_num
        | insert a s ha ih =>
          rw [Finset.fold_insert ha]
          refine max_le ?_ ih
          have hsq2 : Real.sqrt 2 ≤ 2 := by
            rw [Real.sqrt_le_left (by norm_num)]
            norm_num
          fin_cases a <;> simp only [matrixA5_rowNorm] <;> first | exact hsq2 | norm_num
      exact hfold Finset.univ
    · rw [maxRowNormGeOne_def]
      have hle := apply_le_fold_max (Finset.univ : Finset (Fin 6))
        (fun i ↦ Real.sqrt (∑ j : Fin 2, ((matrixA5 i j : ℝ)) ^ 2)) (Finset.mem_univ 1)
      rw [matrixA5_rowNorm] at hle
      exact hle
  rw [nonsquareUpperBound, hmax]
  have hfloor : ⌊(2 : ℝ) ^ Fintype.card (Fin 2)⌋₊ = 4 := by
    simp only [Fintype.card_fin]
    norm_num
  rw [hfloor]
  decide

end Papers.arxiv_2410_22147
