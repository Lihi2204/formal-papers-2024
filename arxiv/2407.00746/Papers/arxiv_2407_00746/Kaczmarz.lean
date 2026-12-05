module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Johannes J. Brust and Michael A. Saunders, "Structured Sketching for Linear Systems",
arXiv:2407.00746 (v1), https://arxiv.org/abs/2407.00746. Original paper copyright (c) 2024 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.NumericalAnalysis.LinearAlgebra.WeightedMinNorm
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Kaczmarz and PLSS Kaczmarz Updates

This module formalizes the single-row randomized Kaczmarz update, its $B$-weighted generalization,
and the PLSS Kaczmarz recurrence with $B$-orthogonalized directions from Brust and Saunders,
"Structured Sketching for Linear Systems" (`arXiv:2407.00746v1`).

## Main declarations

- **Single-row Kaczmarz and $B$-weighted Kaczmarz updates**:
  `Papers.«arxiv-2407.00746».kaczmarzUpdate`,
  `Papers.«arxiv-2407.00746».weightedKaczmarzUpdate`,
  `Papers.«arxiv-2407.00746».weightedKaczmarzUpdate_one`,
  `Papers.«arxiv-2407.00746».row_dotProduct_weightedKaczmarzUpdate`,
  `Papers.«arxiv-2407.00746».mulVec_add_weightedKaczmarzUpdate_apply`,
  `Papers.«arxiv-2407.00746».isUnit_singleRow_sketchGram`,
  `Papers.«arxiv-2407.00746».weightedKaczmarzUpdate_eq_weightedMinNormSol`,
  `Papers.«arxiv-2407.00746».isLeast_weightedNormSq_weightedKaczmarzUpdate`,
  `Papers.«arxiv-2407.00746».eq_weightedKaczmarzUpdate_iff_weightedNormSq_eq`,
  `Papers.«arxiv-2407.00746».isLeast_norm_sq_kaczmarzUpdate`,
  `Papers.«arxiv-2407.00746».eq_kaczmarzUpdate_iff_norm_sq_eq`,
  `Papers.«arxiv-2407.00746».infinite_weightedKaczmarzUpdates`,
  `Papers.«arxiv-2407.00746».weightedKaczmarz_indefinite_denom_zero_counterexample`.
- **PLSS Kaczmarz recurrence and equivalence**:
  `Papers.«arxiv-2407.00746».plssKaczmarzGram`,
  `Papers.«arxiv-2407.00746».plssKaczmarzDir`,
  `Papers.«arxiv-2407.00746».plssKaczmarzUpdate`,
  `Papers.«arxiv-2407.00746».transpose_mulVec_mulVec_plssKaczmarzDir`,
  `Papers.«arxiv-2407.00746».sketchPrev_mul_mulVec_plssKaczmarzDir`,
  `Papers.«arxiv-2407.00746».row_dotProduct_plssKaczmarzDir_ne_zero`,
  `Papers.«arxiv-2407.00746».plssKaczmarzUpdate_eq_weightedMinNormSol`,
  `Papers.«arxiv-2407.00746».sketchCur_mul_mulVec_plssKaczmarzUpdate`,
  `Papers.«arxiv-2407.00746».transpose_mulVec_mulVec_plssKaczmarzUpdate`,
  `Papers.«arxiv-2407.00746».plssKaczmarzUpdate_properties`.
- **Concrete `Fin 3` witnesses**:
  `Papers.«arxiv-2407.00746».plssKaczmarz_literal_ne_weightedMinNormSol_counterexample`,
  `Papers.«arxiv-2407.00746».plssKaczmarz_fin_three_witness`.

## Source correspondence

- `article.tex` (`arXiv:2407.00746v1`):
  - `\label{eq:kaczmarzB}` (Section 1.2):
    `Papers.«arxiv-2407.00746».kaczmarzUpdate`,
    `Papers.«arxiv-2407.00746».weightedKaczmarzUpdate`,
    `Papers.«arxiv-2407.00746».weightedKaczmarzUpdate_one`,
    `Papers.«arxiv-2407.00746».row_dotProduct_weightedKaczmarzUpdate`,
    `Papers.«arxiv-2407.00746».mulVec_add_weightedKaczmarzUpdate_apply`,
    `Papers.«arxiv-2407.00746».isUnit_singleRow_sketchGram`,
    `Papers.«arxiv-2407.00746».weightedKaczmarzUpdate_eq_weightedMinNormSol`,
    `Papers.«arxiv-2407.00746».isLeast_weightedNormSq_weightedKaczmarzUpdate`,
    `Papers.«arxiv-2407.00746».eq_weightedKaczmarzUpdate_iff_weightedNormSq_eq`,
    `Papers.«arxiv-2407.00746».isLeast_norm_sq_kaczmarzUpdate`,
    `Papers.«arxiv-2407.00746».eq_kaczmarzUpdate_iff_norm_sq_eq`,
    `Papers.«arxiv-2407.00746».infinite_weightedKaczmarzUpdates`,
    `Papers.«arxiv-2407.00746».weightedKaczmarz_indefinite_denom_zero_counterexample`.
  - `\label{subsec:kaczmarz}` / `\label{eq:plssKZ}` (Section 2.6):
    `Papers.«arxiv-2407.00746».plssKaczmarzGram`,
    `Papers.«arxiv-2407.00746».plssKaczmarzDir`,
    `Papers.«arxiv-2407.00746».plssKaczmarzUpdate`,
    `Papers.«arxiv-2407.00746».transpose_mulVec_mulVec_plssKaczmarzDir`,
    `Papers.«arxiv-2407.00746».sketchPrev_mul_mulVec_plssKaczmarzDir`,
    `Papers.«arxiv-2407.00746».row_dotProduct_plssKaczmarzDir_ne_zero`,
    `Papers.«arxiv-2407.00746».plssKaczmarzUpdate_eq_weightedMinNormSol`,
    `Papers.«arxiv-2407.00746».sketchCur_mul_mulVec_plssKaczmarzUpdate`,
    `Papers.«arxiv-2407.00746».transpose_mulVec_mulVec_plssKaczmarzUpdate`,
    `Papers.«arxiv-2407.00746».plssKaczmarzUpdate_properties`,
    `Papers.«arxiv-2407.00746».plssKaczmarz_literal_ne_weightedMinNormSol_counterexample`,
    `Papers.«arxiv-2407.00746».plssKaczmarz_fin_three_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2407_00746

open Matrix

/-! ### 1. Single-Row Kaczmarz and $B$-Weighted Kaczmarz Updates -/

section SingleRowDefs

variable {m n : Type*} [Fintype n]

/-- Single-row randomized Kaczmarz update
`((b i - A i ⬝ᵥ x) / (A i ⬝ᵥ A i)) • A i` targeting row `i` of `A *ᵥ (x + p) = b`. -/
noncomputable def kaczmarzUpdate (A : Matrix m n ℝ) (b : m → ℝ) (i : m) (x : n → ℝ) : n → ℝ :=
  ((b i - A i ⬝ᵥ x) / (A i ⬝ᵥ A i)) • A i

/-- Definitional formula for `Papers.«arxiv-2407.00746».kaczmarzUpdate`. -/
theorem kaczmarzUpdate_def (A : Matrix m n ℝ) (b : m → ℝ) (i : m) (x : n → ℝ) :
    kaczmarzUpdate A b i x = ((b i - A i ⬝ᵥ x) / (A i ⬝ᵥ A i)) • A i := rfl

/-- Single-row $W$-weighted Kaczmarz update
`((b i - A i ⬝ᵥ x) / (A i ⬝ᵥ (W *ᵥ A i))) • (W *ᵥ A i)` (with `W = B⁻¹` in the $B$-weighted
formulation) targeting row `i` of `A *ᵥ (x + p) = b`. -/
noncomputable def weightedKaczmarzUpdate (W : Matrix n n ℝ) (A : Matrix m n ℝ) (b : m → ℝ)
    (i : m) (x : n → ℝ) : n → ℝ :=
  ((b i - A i ⬝ᵥ x) / (A i ⬝ᵥ (W *ᵥ A i))) • (W *ᵥ A i)

/-- Definitional formula for `Papers.«arxiv-2407.00746».weightedKaczmarzUpdate`. -/
theorem weightedKaczmarzUpdate_def (W : Matrix n n ℝ) (A : Matrix m n ℝ) (b : m → ℝ)
    (i : m) (x : n → ℝ) :
    weightedKaczmarzUpdate W A b i x =
      ((b i - A i ⬝ᵥ x) / (A i ⬝ᵥ (W *ᵥ A i))) • (W *ᵥ A i) := rfl

/-- With identity weight `W = 1`, `weightedKaczmarzUpdate` reduces to `kaczmarzUpdate`. -/
@[simp]
theorem weightedKaczmarzUpdate_one [DecidableEq n] (A : Matrix m n ℝ) (b : m → ℝ)
    (i : m) (x : n → ℝ) :
    weightedKaczmarzUpdate (1 : Matrix n n ℝ) A b i x = kaczmarzUpdate A b i x := by
  simp [weightedKaczmarzUpdate_def, kaczmarzUpdate_def]

/-- Whenever `A i ⬝ᵥ (W *ᵥ A i) ≠ 0`, `weightedKaczmarzUpdate W A b i x` satisfies the
single-row sketched residual equation `A i ⬝ᵥ p = b i - A i ⬝ᵥ x`. -/
theorem row_dotProduct_weightedKaczmarzUpdate {W : Matrix n n ℝ} {A : Matrix m n ℝ}
    {b : m → ℝ} {i : m} {x : n → ℝ} (hdenom : A i ⬝ᵥ (W *ᵥ A i) ≠ 0) :
    A i ⬝ᵥ weightedKaczmarzUpdate W A b i x = b i - A i ⬝ᵥ x := by
  rw [weightedKaczmarzUpdate_def, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hdenom]

/-- Whenever `A i ⬝ᵥ (W *ᵥ A i) ≠ 0`, the updated iterate `x + weightedKaczmarzUpdate W A b i x`
satisfies the `i`-th equation `(A *ᵥ (x + p)) i = b i`. -/
theorem mulVec_add_weightedKaczmarzUpdate_apply {W : Matrix n n ℝ} {A : Matrix m n ℝ}
    {b : m → ℝ} {i : m} {x : n → ℝ} (hdenom : A i ⬝ᵥ (W *ᵥ A i) ≠ 0) :
    (A *ᵥ (x + weightedKaczmarzUpdate W A b i x)) i = b i := by
  rw [mulVec_add, Pi.add_apply]
  change A i ⬝ᵥ x + A i ⬝ᵥ weightedKaczmarzUpdate W A b i x = b i
  rw [row_dotProduct_weightedKaczmarzUpdate hdenom, add_sub_cancel]

end SingleRowDefs

section SingleRowMinNorm

variable {m n : Type*} [Fintype n]

private lemma singleRow_gram_eq (W : Matrix n n ℝ) (a : n → ℝ) :
    let C : Matrix (Fin 1) n ℝ := Matrix.of fun _ ↦ a
    C * W * Cᵀ = Matrix.of fun (_ _ : Fin 1) ↦ a ⬝ᵥ (W *ᵥ a) := by
  intro C
  ext r s
  fin_cases r; fin_cases s
  simp only [C, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, dotProduct, mulVec]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  ring

private lemma singleRow_weightedMinNormSol_eq {W : Matrix n n ℝ} {a : n → ℝ} (β : ℝ)
    (hdenom : a ⬝ᵥ (W *ᵥ a) ≠ 0) :
    let C : Matrix (Fin 1) n ℝ := Matrix.of fun _ ↦ a
    Matrix.weightedMinNormSol W C (fun _ ↦ β) = (β / (a ⬝ᵥ (W *ᵥ a))) • (W *ᵥ a) := by
  intro C
  have hG : C * W * Cᵀ = Matrix.of fun (_ _ : Fin 1) ↦ a ⬝ᵥ (W *ᵥ a) :=
    singleRow_gram_eq W a
  have hGinv : (C * W * Cᵀ)⁻¹ = Matrix.of fun (_ _ : Fin 1) ↦ (a ⬝ᵥ (W *ᵥ a))⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hG]
    ext r s
    fin_cases r; fin_cases s
    simp [Matrix.mul_apply, mul_inv_cancel₀ hdenom]
  rw [Matrix.weightedMinNormSol_def, hGinv, ← Matrix.mulVec_mulVec]
  have h1 : (Matrix.of fun (_ _ : Fin 1) ↦ (a ⬝ᵥ (W *ᵥ a))⁻¹) *ᵥ (fun _ ↦ β) =
      fun _ ↦ β / (a ⬝ᵥ (W *ᵥ a)) := by
    ext r
    fin_cases r
    simp [mulVec, dotProduct, div_eq_mul_inv, mul_comm]
  rw [h1, ← Matrix.mulVec_mulVec]
  have h2 : Cᵀ *ᵥ (fun _ : Fin 1 ↦ β / (a ⬝ᵥ (W *ᵥ a))) = (β / (a ⬝ᵥ (W *ᵥ a))) • a := by
    ext k
    simp [C, mulVec, dotProduct, mul_comm]
  rw [h2, Matrix.mulVec_smul]

/-- For the single-row sketch `S = e_i`, the `1 × 1` sketched Gram matrix `Sᵀ * A * W * Aᵀ * S`
is invertible whenever `A i ⬝ᵥ (W *ᵥ A i) ≠ 0`. -/
theorem isUnit_singleRow_sketchGram [Fintype m] [DecidableEq m] {W : Matrix n n ℝ}
    {A : Matrix m n ℝ} {i : m} (hdenom : A i ⬝ᵥ (W *ᵥ A i) ≠ 0) :
    let S : Matrix m (Fin 1) ℝ := Matrix.of fun r _ ↦ if r = i then 1 else 0
    IsUnit (Sᵀ * A * W * Aᵀ * S) := by
  intro S
  have hSA : Sᵀ * A = Matrix.of fun (_ : Fin 1) ↦ A i := by
    ext r c
    fin_cases r
    simp [S, Matrix.mul_apply]
  have hG : Sᵀ * A * W * Aᵀ * S = Matrix.of fun (_ _ : Fin 1) ↦ A i ⬝ᵥ (W *ᵥ A i) := by
    calc Sᵀ * A * W * Aᵀ * S
        = (Sᵀ * A) * W * (Sᵀ * A)ᵀ := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = Matrix.of fun (_ _ : Fin 1) ↦ A i ⬝ᵥ (W *ᵥ A i) := by
            rw [hSA]
            exact singleRow_gram_eq W (A i)
  rw [hG, Matrix.isUnit_iff_isUnit_det]
  simp [hdenom]

/-- For the single-row sketch `S = e_i`, whenever `A i ⬝ᵥ (W *ᵥ A i) ≠ 0`, the weighted
minimum-norm solve `Matrix.weightedMinNormSol W (Sᵀ * A) (Sᵀ *ᵥ (b - A *ᵥ x))` equals
`weightedKaczmarzUpdate W A b i x`. -/
theorem weightedKaczmarzUpdate_eq_weightedMinNormSol [Fintype m] [DecidableEq m]
    {W : Matrix n n ℝ} {A : Matrix m n ℝ} (b : m → ℝ) {i : m} (x : n → ℝ)
    (hdenom : A i ⬝ᵥ (W *ᵥ A i) ≠ 0) :
    let S : Matrix m (Fin 1) ℝ := Matrix.of fun r _ ↦ if r = i then 1 else 0
    Matrix.weightedMinNormSol W (Sᵀ * A) (Sᵀ *ᵥ (b - A *ᵥ x)) =
      weightedKaczmarzUpdate W A b i x := by
  intro S
  have hSA : Sᵀ * A = Matrix.of fun (_ : Fin 1) ↦ A i := by
    ext r c
    fin_cases r
    simp [S, Matrix.mul_apply]
  have hSr : Sᵀ *ᵥ (b - A *ᵥ x) = fun _ ↦ b i - A i ⬝ᵥ x := by
    ext r
    fin_cases r
    simp [S, mulVec, dotProduct]
  rw [hSA, hSr, weightedKaczmarzUpdate_def]
  exact singleRow_weightedMinNormSol_eq (b i - A i ⬝ᵥ x) hdenom

private lemma weightedKaczmarzUpdate_eq_singleRow_weightedMinNormSolPinv [DecidableEq n]
    {B : Matrix n n ℝ} (hB : B.PosDef) (A : Matrix m n ℝ) (b : m → ℝ) (i : m) (x : n → ℝ)
    (hAi : A i ≠ 0) :
    let C : Matrix (Fin 1) n ℝ := Matrix.of fun _ ↦ A i
    let d : Fin 1 → ℝ := fun _ ↦ b i - A i ⬝ᵥ x
    Matrix.weightedMinNormSolPinv B⁻¹ C d = weightedKaczmarzUpdate B⁻¹ A b i x := by
  intro C d
  have hdenom : A i ⬝ᵥ (B⁻¹ *ᵥ A i) ≠ 0 := by
    have hpos : 0 < A i ⬝ᵥ (B⁻¹ *ᵥ A i) := by
      simpa using hB.inv.dotProduct_mulVec_pos hAi
    exact hpos.ne'
  have hCW : IsUnit (C * B⁻¹ * Cᵀ) := by
    rw [singleRow_gram_eq B⁻¹ (A i), Matrix.isUnit_iff_isUnit_det]
    simp [hdenom]
  rw [Matrix.weightedMinNormSolPinv_eq_weightedMinNormSol hCW d, weightedKaczmarzUpdate_def]
  exact singleRow_weightedMinNormSol_eq (b i - A i ⬝ᵥ x) hdenom

private lemma inv_inv_of_posDef [DecidableEq n] {B : Matrix n n ℝ} (hB : B.PosDef) :
    (B⁻¹)⁻¹ = B := by
  have hdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det _).mp hB.isUnit
  exact Matrix.inv_eq_right_inv (Matrix.nonsing_inv_mul _ hdet)

/-- **Variational optimality of the $B$-weighted Kaczmarz update.** For symmetric positive definite
`B` and nonzero row `A i`, `weightedKaczmarzUpdate B⁻¹ A b i x` minimizes `p ⬝ᵥ (B *ᵥ p)` over the
feasible hyperplane `{p | A i ⬝ᵥ p = b i - A i ⬝ᵥ x}`. -/
theorem isLeast_weightedNormSq_weightedKaczmarzUpdate [DecidableEq n] {B : Matrix n n ℝ}
    (hB : B.PosDef) {A : Matrix m n ℝ} (b : m → ℝ) {i : m} (x : n → ℝ) (hAi : A i ≠ 0) :
    let pStar := weightedKaczmarzUpdate B⁻¹ A b i x
    IsLeast ((fun p ↦ p ⬝ᵥ (B *ᵥ p)) '' {p | A i ⬝ᵥ p = b i - A i ⬝ᵥ x})
      (pStar ⬝ᵥ (B *ᵥ pStar)) := by
  intro pStar
  let C : Matrix (Fin 1) n ℝ := Matrix.of fun _ ↦ A i
  let d : Fin 1 → ℝ := fun _ ↦ b i - A i ⬝ᵥ x
  have hdenom : A i ⬝ᵥ (B⁻¹ *ᵥ A i) ≠ 0 := by
    have hpos : 0 < A i ⬝ᵥ (B⁻¹ *ᵥ A i) := by
      simpa using hB.inv.dotProduct_mulVec_pos hAi
    exact hpos.ne'
  have hset : {p : n → ℝ | C *ᵥ p = d} = {p : n → ℝ | A i ⬝ᵥ p = b i - A i ⬝ᵥ x} := by
    ext p
    simp only [Set.mem_ofPred_eq, funext_iff, Fin.forall_fin_one]
    rfl
  have hd : ∃ p : n → ℝ, C *ᵥ p = d := by
    refine ⟨pStar, ?_⟩
    rw [show C *ᵥ pStar = d ↔ A i ⬝ᵥ pStar = b i - A i ⬝ᵥ x by
      simp only [funext_iff, Fin.forall_fin_one]; rfl]
    exact row_dotProduct_weightedKaczmarzUpdate hdenom
  have hleast := Matrix.isLeast_weightedNormSq_weightedMinNormSolPinv hB.inv C hd
  rw [weightedKaczmarzUpdate_eq_singleRow_weightedMinNormSolPinv hB A b i x hAi,
    inv_inv_of_posDef hB, hset] at hleast
  exact hleast

/-- **Uniqueness of the $B$-weighted Kaczmarz minimizer.** For symmetric positive definite `B`,
nonzero row `A i`, and feasible `p` (`A i ⬝ᵥ p = b i - A i ⬝ᵥ x`),
`p ⬝ᵥ (B *ᵥ p) = pStar ⬝ᵥ (B *ᵥ pStar)` if and only if `p = weightedKaczmarzUpdate B⁻¹ A b i x`. -/
theorem eq_weightedKaczmarzUpdate_iff_weightedNormSq_eq [DecidableEq n] {B : Matrix n n ℝ}
    (hB : B.PosDef) {A : Matrix m n ℝ} {b : m → ℝ} {i : m} {x : n → ℝ} (hAi : A i ≠ 0)
    {p : n → ℝ} (hp : A i ⬝ᵥ p = b i - A i ⬝ᵥ x) :
    let pStar := weightedKaczmarzUpdate B⁻¹ A b i x
    p ⬝ᵥ (B *ᵥ p) = pStar ⬝ᵥ (B *ᵥ pStar) ↔ p = pStar := by
  intro pStar
  let C : Matrix (Fin 1) n ℝ := Matrix.of fun _ ↦ A i
  let d : Fin 1 → ℝ := fun _ ↦ b i - A i ⬝ᵥ x
  have hdenom : A i ⬝ᵥ (B⁻¹ *ᵥ A i) ≠ 0 := by
    have hpos : 0 < A i ⬝ᵥ (B⁻¹ *ᵥ A i) := by
      simpa using hB.inv.dotProduct_mulVec_pos hAi
    exact hpos.ne'
  have hCp : C *ᵥ p = d := by
    ext r
    fin_cases r
    exact hp
  have hd : ∃ q : n → ℝ, C *ᵥ q = d := ⟨p, hCp⟩
  have hiff := Matrix.eq_weightedMinNormSolPinv_iff_weightedNormSq_eq hB.inv hd hCp
  rw [weightedKaczmarzUpdate_eq_singleRow_weightedMinNormSolPinv hB A b i x hAi,
    inv_inv_of_posDef hB] at hiff
  exact hiff

/-- **Variational optimality of the unweighted Kaczmarz update.** For nonzero row `A i`,
`kaczmarzUpdate A b i x` minimizes `p ⬝ᵥ p` over `{p | A i ⬝ᵥ p = b i - A i ⬝ᵥ x}`. -/
theorem isLeast_norm_sq_kaczmarzUpdate {A : Matrix m n ℝ} (b : m → ℝ) {i : m} (x : n → ℝ)
    (hAi : A i ≠ 0) :
    let pStar := kaczmarzUpdate A b i x
    IsLeast ((fun p ↦ p ⬝ᵥ p) '' {p | A i ⬝ᵥ p = b i - A i ⬝ᵥ x}) (pStar ⬝ᵥ pStar) := by
  classical
  have h1 : (1 : Matrix n n ℝ).PosDef := Matrix.PosDef.one
  have hleast := isLeast_weightedNormSq_weightedKaczmarzUpdate h1 b x hAi
  simpa only [inv_one, weightedKaczmarzUpdate_one, Matrix.one_mulVec] using hleast

/-- **Uniqueness of the unweighted Kaczmarz minimizer.** For nonzero row `A i` and feasible `p`
(`A i ⬝ᵥ p = b i - A i ⬝ᵥ x`), `p ⬝ᵥ p = pStar ⬝ᵥ pStar` if and only if
`p = kaczmarzUpdate A b i x`. -/
theorem eq_kaczmarzUpdate_iff_norm_sq_eq {A : Matrix m n ℝ} {b : m → ℝ} {i : m} {x : n → ℝ}
    (hAi : A i ≠ 0) {p : n → ℝ} (hp : A i ⬝ᵥ p = b i - A i ⬝ᵥ x) :
    let pStar := kaczmarzUpdate A b i x
    p ⬝ᵥ p = pStar ⬝ᵥ pStar ↔ p = pStar := by
  classical
  have h1 : (1 : Matrix n n ℝ).PosDef := Matrix.PosDef.one
  have hiff := eq_weightedKaczmarzUpdate_iff_weightedNormSq_eq h1 hAi hp
  simpa only [inv_one, weightedKaczmarzUpdate_one, Matrix.one_mulVec] using hiff

/-- Whenever `A i ≠ 0`, the `i`-th residual `b i - A i ⬝ᵥ x` is nonzero, and there exists a nonzero
vector orthogonal to `A i`, varying the symmetric positive definite weight `B` produces infinitely
many distinct weighted Kaczmarz updates `weightedKaczmarzUpdate B⁻¹ A b i x`. -/
theorem infinite_weightedKaczmarzUpdates [DecidableEq n] {A : Matrix m n ℝ} {b : m → ℝ}
    {i : m} {x : n → ℝ} (hAi : A i ≠ 0) (hr : b i - A i ⬝ᵥ x ≠ 0)
    (hv : ∃ v : n → ℝ, A i ⬝ᵥ v = 0 ∧ v ≠ 0) :
    Set.Infinite {weightedKaczmarzUpdate B⁻¹ A b i x | (B : Matrix n n ℝ) (_ : B.PosDef)} := by
  obtain ⟨v, hav, hv_ne⟩ := hv
  let a : n → ℝ := A i
  have haa : a ⬝ᵥ a ≠ 0 := by
    have hpos : 0 < a ⬝ᵥ a := by
      simpa using Matrix.PosDef.one.dotProduct_mulVec_pos hAi
    exact hpos.ne'
  have hva : v ⬝ᵥ a = 0 := by rw [dotProduct_comm]; exact hav
  let V : Matrix n n ℝ := Matrix.vecMulVec v a
  have hVV : V * V = 0 := by
    ext r c
    simp only [V, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.zero_apply]
    have hsum : ∑ k, v r * a k * (v k * a c) = v r * (a ⬝ᵥ v) * a c := by
      simp only [dotProduct, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hsum, hav, mul_zero, zero_mul]
  let M : ℝ → Matrix n n ℝ := fun t ↦ 1 + t • V
  have hM_mul : ∀ t : ℝ, M t * M (-t) = 1 := fun t ↦ by
    calc M t * M (-t)
        = (1 + t • V) * (1 + (-t) • V) := rfl
      _ = 1 + (-t) • V + (t • V + (t * (-t)) • (V * V)) := by
            rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
              Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, smul_smul]
      _ = 1 := by
            rw [hVV, smul_zero, add_zero, neg_smul]
            abel
  let Bfun : ℝ → Matrix n n ℝ := fun t ↦ (M (-t))ᵀ * M (-t)
  have hB_posDef : ∀ t : ℝ, (Bfun t).PosDef := fun t ↦ by
    have hinj : Function.Injective (M (-t)).mulVec := by
      intro u₁ u₂ hu
      have h := congrArg (M t *ᵥ ·) hu
      simpa only [Matrix.mulVec_mulVec, hM_mul t, Matrix.one_mulVec] using h
    simpa only [Bfun, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.PosDef.conjTranspose_mul_self (M (-t)) hinj
  have hB_inv : ∀ t : ℝ, (Bfun t)⁻¹ = M t * (M t)ᵀ := fun t ↦ by
    refine Matrix.inv_eq_right_inv ?_
    calc Bfun t * (M t * (M t)ᵀ)
        = (M (-t))ᵀ * (M (-t) * M t) * (M t)ᵀ := by simp only [Bfun, Matrix.mul_assoc]
      _ = (M (-t))ᵀ * (M t)ᵀ := by
            have h := hM_mul (-t)
            rw [neg_neg] at h
            rw [h, Matrix.mul_one]
      _ = (M t * M (-t))ᵀ := by rw [Matrix.transpose_mul]
      _ = 1 := by rw [hM_mul t, Matrix.transpose_one]
  have hMT_a : ∀ t : ℝ, (M t)ᵀ *ᵥ a = a := fun t ↦ by
    ext r
    have hVTa : (Vᵀ *ᵥ a) r = 0 := by
      change ∑ c, v c * a r * a c = 0
      have hsum : ∑ c, v c * a r * a c = a r * (v ⬝ᵥ a) := by
        simp only [dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        ring
      rw [hsum, hva, mul_zero]
    rw [show M t = 1 + t • V from rfl, Matrix.transpose_add, Matrix.transpose_one,
      Matrix.transpose_smul, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      Pi.add_apply, Pi.smul_apply, hVTa, smul_zero, add_zero]
  have hM_a : ∀ t : ℝ, M t *ᵥ a = a + (t * (a ⬝ᵥ a)) • v := fun t ↦ by
    ext r
    have hVa : (V *ᵥ a) r = (a ⬝ᵥ a) * v r := by
      change ∑ c, v r * a c * a c = (a ⬝ᵥ a) * v r
      simp only [dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      ring
    rw [show M t = 1 + t • V from rfl, Matrix.add_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
      hVa, smul_eq_mul, smul_eq_mul, mul_assoc]
  let f : ℝ → n → ℝ := fun t ↦ weightedKaczmarzUpdate (Bfun t)⁻¹ A b i x
  have hf_eq : ∀ t : ℝ, f t = ((b i - a ⬝ᵥ x) / (a ⬝ᵥ a)) • a + (t * (b i - a ⬝ᵥ x)) • v := by
    intro t
    have hWa : (Bfun t)⁻¹ *ᵥ a = a + (t * (a ⬝ᵥ a)) • v := by
      rw [hB_inv t, ← Matrix.mulVec_mulVec, hMT_a t, hM_a t]
    have hdenom : a ⬝ᵥ ((Bfun t)⁻¹ *ᵥ a) = a ⬝ᵥ a := by
      rw [hWa, dotProduct_add, dotProduct_smul, smul_eq_mul, hav, mul_zero, add_zero]
    simp only [f, weightedKaczmarzUpdate_def]
    change ((b i - a ⬝ᵥ x) / (a ⬝ᵥ ((Bfun t)⁻¹ *ᵥ a))) • ((Bfun t)⁻¹ *ᵥ a) = _
    rw [hdenom, hWa, smul_add, smul_smul]
    congr 2
    field_simp [haa]
  have hf_inj : Function.Injective f := by
    intro t₁ t₂ hEq
    rw [hf_eq t₁, hf_eq t₂] at hEq
    have hsmul : (t₁ * (b i - a ⬝ᵥ x)) • v = (t₂ * (b i - a ⬝ᵥ x)) • v :=
      add_left_cancel hEq
    have hmul : t₁ * (b i - a ⬝ᵥ x) = t₂ * (b i - a ⬝ᵥ x) :=
      smul_left_injective ℝ hv_ne hsmul
    exact mul_right_cancel₀ hr hmul
  have hsub : Set.range f ⊆
      {weightedKaczmarzUpdate B⁻¹ A b i x | (B : Matrix n n ℝ) (_ : B.PosDef)} := by
    rintro _ ⟨t, rfl⟩
    exact ⟨Bfun t, hB_posDef t, rfl⟩
  exact (Set.infinite_range_of_injective hf_inj).mono hsub

end SingleRowMinNorm

/-! ### 2. PLSS Kaczmarz Recurrence and Equivalence -/

section PLSSKaczmarzDefs

variable {m n j : Type*} [Fintype n]

/-- Diagonal $B$-Gram matrix `diag(p_tᵀ B p_t)` of the previous $B$-orthogonal update directions
stored as the columns of `P`. -/
def plssKaczmarzGram [DecidableEq j] (B : Matrix n n ℝ) (P : Matrix n j ℝ) : Matrix j j ℝ :=
  Matrix.diagonal fun t ↦ (P.col t) ⬝ᵥ (B *ᵥ P.col t)

/-- Definitional formula for `Papers.«arxiv-2407.00746».plssKaczmarzGram`. -/
theorem plssKaczmarzGram_def [DecidableEq j] (B : Matrix n n ℝ) (P : Matrix n j ℝ) :
    plssKaczmarzGram B P = Matrix.diagonal fun t ↦ (P.col t) ⬝ᵥ (B *ᵥ P.col t) := rfl

/-- PLSS Kaczmarz search direction `W *ᵥ a - (P * (plssKaczmarzGram B P)⁻¹ * Pᵀ) *ᵥ a`, obtained
by $B$-orthogonalizing `W *ᵥ a` against the columns of `P`. -/
noncomputable def plssKaczmarzDir [Fintype j] [DecidableEq j] (W B : Matrix n n ℝ)
    (P : Matrix n j ℝ) (a : n → ℝ) : n → ℝ :=
  W *ᵥ a - (P * (plssKaczmarzGram B P)⁻¹ * Pᵀ) *ᵥ a

/-- Definitional formula for `Papers.«arxiv-2407.00746».plssKaczmarzDir`. -/
theorem plssKaczmarzDir_def [Fintype j] [DecidableEq j] (W B : Matrix n n ℝ)
    (P : Matrix n j ℝ) (a : n → ℝ) :
    plssKaczmarzDir W B P a = W *ᵥ a - (P * (plssKaczmarzGram B P)⁻¹ * Pᵀ) *ᵥ a := rfl

@[simp]
theorem plssKaczmarzDir_zero [Fintype j] [DecidableEq j] (W B : Matrix n n ℝ)
    (P : Matrix n j ℝ) :
    plssKaczmarzDir W B P 0 = 0 := by
  simp [plssKaczmarzDir_def]

@[simp]
theorem plssKaczmarzDir_add [Fintype j] [DecidableEq j] (W B : Matrix n n ℝ)
    (P : Matrix n j ℝ) (a₁ a₂ : n → ℝ) :
    plssKaczmarzDir W B P (a₁ + a₂) = plssKaczmarzDir W B P a₁ + plssKaczmarzDir W B P a₂ := by
  simp only [plssKaczmarzDir_def, Matrix.mulVec_add]
  abel

@[simp]
theorem plssKaczmarzDir_smul [Fintype j] [DecidableEq j] (W B : Matrix n n ℝ)
    (P : Matrix n j ℝ) (c : ℝ) (a : n → ℝ) :
    plssKaczmarzDir W B P (c • a) = c • plssKaczmarzDir W B P a := by
  simp only [plssKaczmarzDir_def, Matrix.mulVec_smul, smul_sub]

/-- PLSS Kaczmarz update `(r i / (A i ⬝ᵥ d)) • d` where `d = plssKaczmarzDir W B P (A i)` is the
$B$-orthogonalized direction generated from the selected row `A i`. -/
noncomputable def plssKaczmarzUpdate [Fintype j] [DecidableEq j] (W B : Matrix n n ℝ)
    (A : Matrix m n ℝ) (P : Matrix n j ℝ) (r : m → ℝ) (i : m) : n → ℝ :=
  (r i / (A i ⬝ᵥ plssKaczmarzDir W B P (A i))) • plssKaczmarzDir W B P (A i)

/-- Definitional formula for `Papers.«arxiv-2407.00746».plssKaczmarzUpdate`. -/
theorem plssKaczmarzUpdate_def [Fintype j] [DecidableEq j] (W B : Matrix n n ℝ)
    (A : Matrix m n ℝ) (P : Matrix n j ℝ) (r : m → ℝ) (i : m) :
    plssKaczmarzUpdate W B A P r i =
      (r i / (A i ⬝ᵥ plssKaczmarzDir W B P (A i))) • plssKaczmarzDir W B P (A i) := rfl

end PLSSKaczmarzDefs

section PLSSKaczmarzEquivalence

variable {m n j : Type*} [Fintype n] [Fintype j] [DecidableEq j]

private lemma isUnit_plssKaczmarzGram {B : Matrix n n ℝ} {P : Matrix n j ℝ}
    (hdiag : ∀ t, (P.col t) ⬝ᵥ (B *ᵥ P.col t) ≠ 0) :
    IsUnit (plssKaczmarzGram B P) := by
  rw [plssKaczmarzGram_def, Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
  exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun t _ ↦ hdiag t)

/-- Whenever `B` is invertible, `W = B⁻¹`, `Pᵀ * B * P = plssKaczmarzGram B P`, and every diagonal
entry `(P.col t) ⬝ᵥ (B *ᵥ P.col t)` is nonzero, the PLSS Kaczmarz direction
`plssKaczmarzDir W B P a` is $B$-orthogonal to all columns of `P`:
`Pᵀ *ᵥ (B *ᵥ plssKaczmarzDir W B P a) = 0`. -/
theorem transpose_mulVec_mulVec_plssKaczmarzDir [DecidableEq n] {W B : Matrix n n ℝ}
    (hB_unit : IsUnit B) (hW : W = B⁻¹) {P : Matrix n j ℝ}
    (hPBP : Pᵀ * B * P = plssKaczmarzGram B P)
    (hdiag : ∀ t, (P.col t) ⬝ᵥ (B *ᵥ P.col t) ≠ 0) (a : n → ℝ) :
    Pᵀ *ᵥ (B *ᵥ plssKaczmarzDir W B P a) = 0 := by
  have hB_det : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det _).mp hB_unit
  have hG_det : IsUnit (plssKaczmarzGram B P).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_plssKaczmarzGram hdiag)
  rw [plssKaczmarzDir_def, hW, Matrix.mulVec_sub, Matrix.mulVec_sub,
    show B *ᵥ (B⁻¹ *ᵥ a) = (B * B⁻¹) *ᵥ a by rw [Matrix.mulVec_mulVec],
    Matrix.mul_nonsing_inv _ hB_det, Matrix.one_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    show Pᵀ * B * (P * (plssKaczmarzGram B P)⁻¹ * Pᵀ) =
        (Pᵀ * B * P) * (plssKaczmarzGram B P)⁻¹ * Pᵀ by simp only [Matrix.mul_assoc],
    hPBP, Matrix.mul_nonsing_inv _ hG_det, Matrix.one_mul, sub_self]

/-- Under the PLSS Kaczmarz $B$-orthogonality and subspace-range assumptions, the direction
`plssKaczmarzDir W B P a` lies in the kernel of `S_prevᵀ * A`. -/
theorem sketchPrev_mul_mulVec_plssKaczmarzDir [DecidableEq n] [Fintype m] {W B : Matrix n n ℝ}
    (hB_symm : B.IsSymm) (hB_unit : IsUnit B) (hW : W = B⁻¹) {A : Matrix m n ℝ}
    {S_prev : Matrix m j ℝ} {P : Matrix n j ℝ} (hPBP : Pᵀ * B * P = plssKaczmarzGram B P)
    (hdiag : ∀ t, (P.col t) ⬝ᵥ (B *ᵥ P.col t) ≠ 0)
    (hRange : LinearMap.range P.mulVecLin = LinearMap.range (W * Aᵀ * S_prev).mulVecLin)
    (a : n → ℝ) :
    (S_prevᵀ * A) *ᵥ plssKaczmarzDir W B P a = 0 := by
  have hB_det : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det _).mp hB_unit
  have hBW : B * W = 1 := by rw [hW, Matrix.mul_nonsing_inv _ hB_det]
  have horth : Pᵀ *ᵥ (B *ᵥ plssKaczmarzDir W B P a) = 0 :=
    transpose_mulVec_mulVec_plssKaczmarzDir hB_unit hW hPBP hdiag a
  let d := plssKaczmarzDir W B P a
  ext t
  have hmem : (W * Aᵀ * S_prev) *ᵥ Pi.single t (1 : ℝ) ∈ LinearMap.range P.mulVecLin := by
    rw [hRange]
    exact ⟨Pi.single t 1, rfl⟩
  obtain ⟨v, hv⟩ := hmem
  have hv' : P *ᵥ v = (W * Aᵀ * S_prev) *ᵥ Pi.single t 1 := hv
  have h1 : ((S_prevᵀ * A) *ᵥ d) t = Pi.single t (1 : ℝ) ⬝ᵥ ((S_prevᵀ * A) *ᵥ d) := by
    rw [single_dotProduct, one_mul]
  have h2 : Pi.single t (1 : ℝ) ⬝ᵥ ((S_prevᵀ * A) *ᵥ d) = (B *ᵥ (P *ᵥ v)) ⬝ᵥ d := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_mul,
      Matrix.transpose_transpose, hv', Matrix.mulVec_mulVec,
      show B * (W * Aᵀ * S_prev) = (B * W) * (Aᵀ * S_prev) by simp only [Matrix.mul_assoc],
      hBW, Matrix.one_mul]
  have h3 : (B *ᵥ (P *ᵥ v)) ⬝ᵥ d = v ⬝ᵥ (Pᵀ *ᵥ (B *ᵥ d)) := by
    calc (B *ᵥ (P *ᵥ v)) ⬝ᵥ d
        = d ⬝ᵥ (B *ᵥ (P *ᵥ v)) := dotProduct_comm _ _
      _ = (d ᵥ* B) ⬝ᵥ (P *ᵥ v) := Matrix.dotProduct_mulVec d B (P *ᵥ v)
      _ = (Bᵀ *ᵥ d) ⬝ᵥ (P *ᵥ v) := by rw [← Matrix.mulVec_transpose]
      _ = (B *ᵥ d) ⬝ᵥ (P *ᵥ v) := by rw [hB_symm.eq]
      _ = ((B *ᵥ d) ᵥ* P) ⬝ᵥ v := Matrix.dotProduct_mulVec (B *ᵥ d) P v
      _ = (Pᵀ *ᵥ (B *ᵥ d)) ⬝ᵥ v := by rw [← Matrix.mulVec_transpose]
      _ = v ⬝ᵥ (Pᵀ *ᵥ (B *ᵥ d)) := dotProduct_comm _ _
  rw [h1, h2, h3, horth, dotProduct_zero, Pi.zero_apply]

private lemma plssKaczmarzDir_mem_range_sketchCur [Fintype m] [DecidableEq m]
    {W B : Matrix n n ℝ} {A : Matrix m n ℝ} {S_prev : Matrix m j ℝ} {P : Matrix n j ℝ} {i : m}
    (hRange : LinearMap.range P.mulVecLin = LinearMap.range (W * Aᵀ * S_prev).mulVecLin) :
    let S_cur : Matrix m (j ⊕ Unit) ℝ :=
      Matrix.fromCols S_prev (Matrix.of fun r _ ↦ if r = i then 1 else 0)
    ∃ u : j → ℝ,
      plssKaczmarzDir W B P (A i) = (W * Aᵀ * S_cur) *ᵥ Sum.elim (-u) (fun _ ↦ 1) := by
  intro S_cur
  let c : j → ℝ := (plssKaczmarzGram B P)⁻¹ *ᵥ (Pᵀ *ᵥ A i)
  have hmem : P *ᵥ c ∈ LinearMap.range (W * Aᵀ * S_prev).mulVecLin := by
    rw [← hRange]
    exact ⟨c, rfl⟩
  obtain ⟨u, hu⟩ := hmem
  have hu' : (W * Aᵀ * S_prev) *ᵥ u = P *ᵥ c := hu
  refine ⟨u, ?_⟩
  let e : Matrix m Unit ℝ := Matrix.of fun r _ ↦ if r = i then 1 else 0
  have he : Aᵀ *ᵥ (e *ᵥ fun _ ↦ (1 : ℝ)) = A i := by
    ext k
    simp [e, mulVec, dotProduct]
  have hScur : S_cur *ᵥ Sum.elim (-u) (fun _ ↦ (1 : ℝ)) =
      S_prev *ᵥ (-u) + e *ᵥ fun _ ↦ 1 := by
    exact Matrix.fromCols_mulVec_sumElim S_prev e (-u) (fun _ ↦ 1)
  have h1 : W *ᵥ A i = (W * Aᵀ) *ᵥ (e *ᵥ fun _ ↦ 1) := by
    rw [← Matrix.mulVec_mulVec, he]
  have h2 : P *ᵥ c = (W * Aᵀ) *ᵥ (S_prev *ᵥ u) := by
    rw [← hu', ← Matrix.mulVec_mulVec]
  calc plssKaczmarzDir W B P (A i)
      = W *ᵥ A i - P *ᵥ c := by
          rw [plssKaczmarzDir_def]
          simp only [c, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = (W * Aᵀ) *ᵥ (e *ᵥ fun _ ↦ 1) - (W * Aᵀ) *ᵥ (S_prev *ᵥ u) := by
          rw [h1, h2]
    _ = (W * Aᵀ) *ᵥ (S_prev *ᵥ (-u) + e *ᵥ fun _ ↦ 1) := by
          rw [Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_neg]
          abel
    _ = (W * Aᵀ * S_cur) *ᵥ Sum.elim (-u) (fun _ ↦ 1) := by
          rw [← hScur, Matrix.mulVec_mulVec]

private lemma sketchCur_mul_mulVec_plssKaczmarzDir [DecidableEq n] [Fintype m] [DecidableEq m]
    {W B : Matrix n n ℝ} (hB_symm : B.IsSymm) (hB_unit : IsUnit B) (hW : W = B⁻¹)
    {A : Matrix m n ℝ} {S_prev : Matrix m j ℝ} {P : Matrix n j ℝ} {i : m}
    (hPBP : Pᵀ * B * P = plssKaczmarzGram B P)
    (hdiag : ∀ t, (P.col t) ⬝ᵥ (B *ᵥ P.col t) ≠ 0)
    (hRange : LinearMap.range P.mulVecLin = LinearMap.range (W * Aᵀ * S_prev).mulVecLin) :
    let S_cur : Matrix m (j ⊕ Unit) ℝ :=
      Matrix.fromCols S_prev (Matrix.of fun r _ ↦ if r = i then 1 else 0)
    (S_curᵀ * A) *ᵥ plssKaczmarzDir W B P (A i) =
      Sum.elim (0 : j → ℝ) (fun _ ↦ A i ⬝ᵥ plssKaczmarzDir W B P (A i)) := by
  intro S_cur
  have hprev :=
    sketchPrev_mul_mulVec_plssKaczmarzDir hB_symm hB_unit hW hPBP hdiag hRange (A i)
  let d := plssKaczmarzDir W B P (A i)
  rw [← Matrix.mulVec_mulVec]
  ext (t | u)
  · have ht := congrFun hprev t
    rw [← Matrix.mulVec_mulVec] at ht
    simpa only [S_cur, mulVec, dotProduct, Matrix.transpose_apply, Matrix.fromCols_apply_inl,
      Sum.elim_inl, Pi.zero_apply] using ht
  · simp only [S_cur, mulVec, dotProduct, Matrix.transpose_apply, Matrix.fromCols_apply_inr,
      Matrix.of_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Sum.elim_inr]

/-- Under the PLSS Kaczmarz assumptions and invertibility of the augmented sketched Gram matrix
`S_curᵀ * A * W * Aᵀ * S_cur`, the denominator `A i ⬝ᵥ plssKaczmarzDir W B P (A i)` is nonzero. -/
theorem row_dotProduct_plssKaczmarzDir_ne_zero [DecidableEq n] [Fintype m] [DecidableEq m]
    {W B : Matrix n n ℝ} (hB_symm : B.IsSymm) (hB_unit : IsUnit B) (hW : W = B⁻¹)
    {A : Matrix m n ℝ} {S_prev : Matrix m j ℝ} {P : Matrix n j ℝ} {i : m}
    (hPBP : Pᵀ * B * P = plssKaczmarzGram B P)
    (hdiag : ∀ t, (P.col t) ⬝ᵥ (B *ᵥ P.col t) ≠ 0)
    (hRange : LinearMap.range P.mulVecLin = LinearMap.range (W * Aᵀ * S_prev).mulVecLin)
    (hCur : IsUnit (let S_cur : Matrix m (j ⊕ Unit) ℝ :=
        Matrix.fromCols S_prev (Matrix.of fun r _ ↦ if r = i then 1 else 0)
      S_curᵀ * A * W * Aᵀ * S_cur)) :
    A i ⬝ᵥ plssKaczmarzDir W B P (A i) ≠ 0 := by
  let S_cur : Matrix m (j ⊕ Unit) ℝ :=
    Matrix.fromCols S_prev (Matrix.of fun r _ ↦ if r = i then 1 else 0)
  intro hzero
  obtain ⟨u, hu⟩ := plssKaczmarzDir_mem_range_sketchCur (B := B) (i := i) hRange
  let z : j ⊕ Unit → ℝ := Sum.elim (-u) (fun _ ↦ 1)
  have hMz : (S_curᵀ * A * W * Aᵀ * S_cur) *ᵥ z = 0 := by
    calc (S_curᵀ * A * W * Aᵀ * S_cur) *ᵥ z
        = (S_curᵀ * A) *ᵥ ((W * Aᵀ * S_cur) *ᵥ z) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = (S_curᵀ * A) *ᵥ plssKaczmarzDir W B P (A i) := by rw [← hu]
      _ = Sum.elim (0 : j → ℝ) (fun _ ↦ A i ⬝ᵥ plssKaczmarzDir W B P (A i)) :=
            sketchCur_mul_mulVec_plssKaczmarzDir hB_symm hB_unit hW hPBP hdiag hRange
      _ = 0 := by
            ext (t | u') <;> simp [hzero]
  have hdet : IsUnit (S_curᵀ * A * W * Aᵀ * S_cur).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hCur
  have hz : z = 0 := by
    have h := congrArg ((S_curᵀ * A * W * Aᵀ * S_cur)⁻¹ *ᵥ ·) hMz
    simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec,
      Matrix.mulVec_zero] using h
  have h1 : z (Sum.inr ()) = 0 := congrFun hz (Sum.inr ())
  simp [z] at h1

/-- **PLSS Kaczmarz equivalence with the weighted minimum-norm solve.** For symmetric invertible
`B`, `W = B⁻¹`, $B$-orthogonal previous directions `P` spanning `range (W * Aᵀ * S_prev)`, previous
sketched residual `S_prevᵀ *ᵥ r = 0`, and invertible augmented Gram matrix
`S_curᵀ * A * W * Aᵀ * S_cur`, the PLSS Kaczmarz update `plssKaczmarzUpdate W B A P r i` coincides
with `Matrix.weightedMinNormSol W (S_curᵀ * A) (S_curᵀ *ᵥ r)`. -/
theorem plssKaczmarzUpdate_eq_weightedMinNormSol [DecidableEq n] [Fintype m] [DecidableEq m]
    {W B : Matrix n n ℝ} (hB_symm : B.IsSymm) (hB_unit : IsUnit B) (hW : W = B⁻¹)
    {A : Matrix m n ℝ} {S_prev : Matrix m j ℝ} {P : Matrix n j ℝ} {r : m → ℝ} {i : m}
    (hPBP : Pᵀ * B * P = plssKaczmarzGram B P)
    (hdiag : ∀ t, (P.col t) ⬝ᵥ (B *ᵥ P.col t) ≠ 0)
    (hRange : LinearMap.range P.mulVecLin = LinearMap.range (W * Aᵀ * S_prev).mulVecLin)
    (hPrevR : S_prevᵀ *ᵥ r = 0)
    (hCur : IsUnit (let S_cur : Matrix m (j ⊕ Unit) ℝ :=
        Matrix.fromCols S_prev (Matrix.of fun r _ ↦ if r = i then 1 else 0)
      S_curᵀ * A * W * Aᵀ * S_cur)) :
    let S_cur : Matrix m (j ⊕ Unit) ℝ :=
      Matrix.fromCols S_prev (Matrix.of fun r _ ↦ if r = i then 1 else 0)
    plssKaczmarzUpdate W B A P r i = Matrix.weightedMinNormSol W (S_curᵀ * A) (S_curᵀ *ᵥ r) := by
  intro S_cur
  have hα : A i ⬝ᵥ plssKaczmarzDir W B P (A i) ≠ 0 :=
    row_dotProduct_plssKaczmarzDir_ne_zero hB_symm hB_unit hW hPBP hdiag hRange hCur
  obtain ⟨u, hu⟩ := plssKaczmarzDir_mem_range_sketchCur (B := B) (i := i) hRange
  let α : ℝ := A i ⬝ᵥ plssKaczmarzDir W B P (A i)
  let z : j ⊕ Unit → ℝ := Sum.elim (-u) (fun _ ↦ 1)
  have hSr : S_curᵀ *ᵥ r = Sum.elim (0 : j → ℝ) (fun _ ↦ r i) := by
    ext (t | u')
    · have ht := congrFun hPrevR t
      simpa only [S_cur, mulVec, dotProduct, Matrix.transpose_apply, Matrix.fromCols_apply_inl,
        Sum.elim_inl, Pi.zero_apply] using ht
    · simp [S_cur, mulVec, dotProduct, Matrix.fromCols_apply_inr]
  have hGz : (S_curᵀ * A * W * Aᵀ * S_cur) *ᵥ ((r i / α) • z) = S_curᵀ *ᵥ r := by
    calc (S_curᵀ * A * W * Aᵀ * S_cur) *ᵥ ((r i / α) • z)
        = (r i / α) • ((S_curᵀ * A) *ᵥ ((W * Aᵀ * S_cur) *ᵥ z)) := by
            rw [Matrix.mulVec_smul]
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = (r i / α) • ((S_curᵀ * A) *ᵥ plssKaczmarzDir W B P (A i)) := by rw [← hu]
      _ = (r i / α) • Sum.elim (0 : j → ℝ) (fun _ ↦ α) := by
            rw [sketchCur_mul_mulVec_plssKaczmarzDir hB_symm hB_unit hW hPBP hdiag hRange]
      _ = Sum.elim (0 : j → ℝ) (fun _ ↦ r i) := by
            ext (t | u')
            · simp
            · change (r i / α) * α = r i
              exact div_mul_cancel₀ (r i) hα
      _ = S_curᵀ *ᵥ r := hSr.symm
  have hdet : IsUnit (S_curᵀ * A * W * Aᵀ * S_cur).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hCur
  have hz_eq : (r i / α) • z = (S_curᵀ * A * W * Aᵀ * S_cur)⁻¹ *ᵥ (S_curᵀ *ᵥ r) := by
    have h := congrArg ((S_curᵀ * A * W * Aᵀ * S_cur)⁻¹ *ᵥ ·) hGz
    simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec] using h
  have htrans : (S_curᵀ * A)ᵀ = Aᵀ * S_cur := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hGram_eq : (S_curᵀ * A) * W * (S_curᵀ * A)ᵀ = S_curᵀ * A * W * Aᵀ * S_cur := by
    rw [htrans]
    simp only [Matrix.mul_assoc]
  rw [plssKaczmarzUpdate_def, Matrix.weightedMinNormSol_def, hGram_eq, htrans,
    ← Matrix.mulVec_mulVec, ← hz_eq, Matrix.mulVec_smul, ← Matrix.mul_assoc, ← hu]

/-- Under the PLSS Kaczmarz assumptions, `plssKaczmarzUpdate W B A P r i` satisfies the augmented
sketched linear system `(S_curᵀ * A) *ᵥ p = S_curᵀ *ᵥ r`. -/
theorem sketchCur_mul_mulVec_plssKaczmarzUpdate [DecidableEq n] [Fintype m] [DecidableEq m]
    {W B : Matrix n n ℝ} (hB_symm : B.IsSymm) (hB_unit : IsUnit B) (hW : W = B⁻¹)
    {A : Matrix m n ℝ} {S_prev : Matrix m j ℝ} {P : Matrix n j ℝ} {r : m → ℝ} {i : m}
    (hPBP : Pᵀ * B * P = plssKaczmarzGram B P)
    (hdiag : ∀ t, (P.col t) ⬝ᵥ (B *ᵥ P.col t) ≠ 0)
    (hRange : LinearMap.range P.mulVecLin = LinearMap.range (W * Aᵀ * S_prev).mulVecLin)
    (hPrevR : S_prevᵀ *ᵥ r = 0)
    (hCur : IsUnit (let S_cur : Matrix m (j ⊕ Unit) ℝ :=
        Matrix.fromCols S_prev (Matrix.of fun r _ ↦ if r = i then 1 else 0)
      S_curᵀ * A * W * Aᵀ * S_cur)) :
    let S_cur : Matrix m (j ⊕ Unit) ℝ :=
      Matrix.fromCols S_prev (Matrix.of fun r _ ↦ if r = i then 1 else 0)
    (S_curᵀ * A) *ᵥ plssKaczmarzUpdate W B A P r i = S_curᵀ *ᵥ r := by
  intro S_cur
  rw [plssKaczmarzUpdate_eq_weightedMinNormSol hB_symm hB_unit hW hPBP hdiag hRange hPrevR hCur]
  have hCur' : IsUnit ((S_curᵀ * A) * W * (S_curᵀ * A)ᵀ) := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc] using hCur
  exact Matrix.mulVec_weightedMinNormSol hCur' (S_curᵀ *ᵥ r)

/-- Under the PLSS Kaczmarz $B$-orthogonality assumptions, `plssKaczmarzUpdate W B A P r i` is
$B$-orthogonal to all previous directions stored in `P`. -/
theorem transpose_mulVec_mulVec_plssKaczmarzUpdate [DecidableEq n] {W B : Matrix n n ℝ}
    (hB_unit : IsUnit B) (hW : W = B⁻¹) {A : Matrix m n ℝ} {P : Matrix n j ℝ} {r : m → ℝ} {i : m}
    (hPBP : Pᵀ * B * P = plssKaczmarzGram B P)
    (hdiag : ∀ t, (P.col t) ⬝ᵥ (B *ᵥ P.col t) ≠ 0) :
    Pᵀ *ᵥ (B *ᵥ plssKaczmarzUpdate W B A P r i) = 0 := by
  rw [plssKaczmarzUpdate_def, Matrix.mulVec_smul, Matrix.mulVec_smul,
    transpose_mulVec_mulVec_plssKaczmarzDir hB_unit hW hPBP hdiag (A i), smul_zero]

/-- **Combined PLSS Kaczmarz summary.** Under the PLSS Kaczmarz assumptions, the search direction
`d = plssKaczmarzDir W B P (A i)` is $B$-orthogonal to `P`, lies in `ker (S_prevᵀ * A)`, and has
nonzero inner product `A i ⬝ᵥ d ≠ 0`, while the resulting update `plssKaczmarzUpdate W B A P r i`
equals `Matrix.weightedMinNormSol W (S_curᵀ * A) (S_curᵀ *ᵥ r)`, satisfies the augmented sketched
system `(S_curᵀ * A) *ᵥ p = S_curᵀ *ᵥ r`, and is $B$-orthogonal to `P`. -/
theorem plssKaczmarzUpdate_properties [DecidableEq n] [Fintype m] [DecidableEq m]
    {W B : Matrix n n ℝ} (hB_symm : B.IsSymm) (hB_unit : IsUnit B) (hW : W = B⁻¹)
    {A : Matrix m n ℝ} {S_prev : Matrix m j ℝ} {P : Matrix n j ℝ} {r : m → ℝ} {i : m}
    (hPBP : Pᵀ * B * P = plssKaczmarzGram B P)
    (hdiag : ∀ t, (P.col t) ⬝ᵥ (B *ᵥ P.col t) ≠ 0)
    (hRange : LinearMap.range P.mulVecLin = LinearMap.range (W * Aᵀ * S_prev).mulVecLin)
    (hPrevR : S_prevᵀ *ᵥ r = 0)
    (hCur : IsUnit (let S_cur : Matrix m (j ⊕ Unit) ℝ :=
        Matrix.fromCols S_prev (Matrix.of fun r _ ↦ if r = i then 1 else 0)
      S_curᵀ * A * W * Aᵀ * S_cur)) :
    let S_cur : Matrix m (j ⊕ Unit) ℝ :=
      Matrix.fromCols S_prev (Matrix.of fun r _ ↦ if r = i then 1 else 0)
    Pᵀ *ᵥ (B *ᵥ plssKaczmarzDir W B P (A i)) = 0 ∧
      (S_prevᵀ * A) *ᵥ plssKaczmarzDir W B P (A i) = 0 ∧
      A i ⬝ᵥ plssKaczmarzDir W B P (A i) ≠ 0 ∧
      plssKaczmarzUpdate W B A P r i = Matrix.weightedMinNormSol W (S_curᵀ * A) (S_curᵀ *ᵥ r) ∧
      (S_curᵀ * A) *ᵥ plssKaczmarzUpdate W B A P r i = S_curᵀ *ᵥ r ∧
      Pᵀ *ᵥ (B *ᵥ plssKaczmarzUpdate W B A P r i) = 0 :=
  ⟨transpose_mulVec_mulVec_plssKaczmarzDir hB_unit hW hPBP hdiag (A i),
    sketchPrev_mul_mulVec_plssKaczmarzDir hB_symm hB_unit hW hPBP hdiag hRange (A i),
    row_dotProduct_plssKaczmarzDir_ne_zero hB_symm hB_unit hW hPBP hdiag hRange hCur,
    plssKaczmarzUpdate_eq_weightedMinNormSol hB_symm hB_unit hW hPBP hdiag hRange hPrevR hCur,
    sketchCur_mul_mulVec_plssKaczmarzUpdate hB_symm hB_unit hW hPBP hdiag hRange hPrevR hCur,
    transpose_mulVec_mulVec_plssKaczmarzUpdate hB_unit hW hPBP hdiag⟩

end PLSSKaczmarzEquivalence

/-! ### 3. Concrete `Fin 3` Erratum Counterexample and Positive Witness -/

section ConcreteWitnesses

/-- **Erratum counterexample for the printed `y_{k-1} = Aᵀ r_{k-1}` formula.** On `Fin 3` with
`A = B = W = 1`, `i₁ = 0`, `i₂ = 1`, `P = ![1, 0, 0]ᵀ`, and `r = ![0, 1, 1]`, all standing
hypotheses of `plssKaczmarzUpdate_eq_weightedMinNormSol` hold, yet substituting the literal printed
`y = Aᵀ *ᵥ r` into `d = W *ᵥ y - (P * G⁻¹ * Pᵀ) *ᵥ y` and `p = (r i₂ / (A i₂ ⬝ᵥ d)) • d` produces
`![0, 1, 1]`, which differs from the weighted minimum-norm solve `![0, 1, 0]`. -/
theorem plssKaczmarz_literal_ne_weightedMinNormSol_counterexample :
    let A : Matrix (Fin 3) (Fin 3) ℝ := 1
    let B : Matrix (Fin 3) (Fin 3) ℝ := 1
    let W : Matrix (Fin 3) (Fin 3) ℝ := 1
    let S_prev : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun r _ ↦ if r = (0 : Fin 3) then 1 else 0
    let S_cur : Matrix (Fin 3) (Fin 1 ⊕ Unit) ℝ :=
      Matrix.fromCols S_prev (Matrix.of fun r _ ↦ if r = (1 : Fin 3) then 1 else 0)
    let P : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun r _ ↦ if r = (0 : Fin 3) then 1 else 0
    let r : Fin 3 → ℝ := ![0, 1, 1]
    let y : Fin 3 → ℝ := Aᵀ *ᵥ r
    let d_lit : Fin 3 → ℝ := plssKaczmarzDir W B P y
    let p_lit : Fin 3 → ℝ := (r 1 / (A 1 ⬝ᵥ d_lit)) • d_lit
    let p_sol : Fin 3 → ℝ := Matrix.weightedMinNormSol W (S_curᵀ * A) (S_curᵀ *ᵥ r)
    B.IsSymm ∧ IsUnit B ∧ W = B⁻¹ ∧ Pᵀ * B * P = plssKaczmarzGram B P ∧
      (∀ t, (P.col t) ⬝ᵥ (B *ᵥ P.col t) ≠ 0) ∧
      LinearMap.range P.mulVecLin = LinearMap.range (W * Aᵀ * S_prev).mulVecLin ∧
      S_prevᵀ *ᵥ r = 0 ∧ IsUnit (S_curᵀ * A * W * Aᵀ * S_cur) ∧
      p_lit = ![0, 1, 1] ∧ p_sol = ![0, 1, 0] ∧ p_lit ≠ p_sol := by
  intro A B W S_prev S_cur P r y d_lit p_lit p_sol
  have hB_symm : B.IsSymm := Matrix.isSymm_one
  have hB_unit : IsUnit B := isUnit_one
  have hW : W = B⁻¹ := by simp [W, B]
  have hG : plssKaczmarzGram B P = 1 := by
    ext t s; fin_cases t; fin_cases s
    simp [plssKaczmarzGram_def, B, P, dotProduct]
  have hPBP : Pᵀ * B * P = plssKaczmarzGram B P := by
    rw [hG]; ext t s; fin_cases t; fin_cases s; simp [B, P, Matrix.mul_apply]
  have hdiag : ∀ t, (P.col t) ⬝ᵥ (B *ᵥ P.col t) ≠ 0 := fun t ↦ by
    fin_cases t; simp [B, P, dotProduct]
  have hRange : LinearMap.range P.mulVecLin = LinearMap.range (W * Aᵀ * S_prev).mulVecLin := by
    rw [show W * Aᵀ * S_prev = P by simp [W, A, S_prev, P]]
  have hPrevR : S_prevᵀ *ᵥ r = 0 := by
    ext t; fin_cases t; simp [S_prev, r, mulVec, dotProduct]
  have hGramCur : S_curᵀ * A * W * Aᵀ * S_cur = 1 := by
    rw [show S_curᵀ * A * W * Aᵀ * S_cur = S_curᵀ * S_cur by simp [A, W]]
    dsimp only [S_cur]
    ext a b
    rcases a with a | a <;> rcases b with b | b
    · fin_cases a; fin_cases b; simp [S_prev, Matrix.mul_apply]
    · fin_cases a; cases b; simp [S_prev, Matrix.mul_apply]
    · cases a; fin_cases b; simp [S_prev, Matrix.mul_apply]
    · cases a; cases b; simp [Matrix.mul_apply]
  have hCur : IsUnit (S_curᵀ * A * W * Aᵀ * S_cur) := hGramCur ▸ isUnit_one
  have hd_lit : d_lit = ![0, 1, 1] := by
    have hy : y = ![0, 1, 1] := by simp [y, A, r]
    change plssKaczmarzDir W B P y = ![0, 1, 1]
    rw [plssKaczmarzDir_def, hy, hG, inv_one, Matrix.mul_one, ← Matrix.mulVec_mulVec]
    have hPTy : Pᵀ *ᵥ ![0, 1, 1] = 0 := by ext t; fin_cases t; simp [P, mulVec, dotProduct]
    rw [hPTy, Matrix.mulVec_zero, sub_zero]; simp [W]
  have hp_lit : p_lit = ![0, 1, 1] := by
    have hdenom : A 1 ⬝ᵥ d_lit = 1 := by rw [hd_lit]; simp [A, dotProduct, Matrix.one_apply]
    change (r 1 / (A 1 ⬝ᵥ d_lit)) • d_lit = ![0, 1, 1]
    rw [hdenom, hd_lit]; ext k; fin_cases k <;> simp [r]
  have hp_sol : p_sol = ![0, 1, 0] := by
    have hGramCur' : (S_curᵀ * A) * W * (S_curᵀ * A)ᵀ = 1 := by
      simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc] using hGramCur
    change Matrix.weightedMinNormSol W (S_curᵀ * A) (S_curᵀ *ᵥ r) = ![0, 1, 0]
    rw [Matrix.weightedMinNormSol_def, hGramCur', inv_one, Matrix.mul_one,
      show W * (S_curᵀ * A)ᵀ = S_cur by simp [W, A]]
    have hSr : S_curᵀ *ᵥ r = Sum.elim (0 : Fin 1 → ℝ) (fun _ ↦ (1 : ℝ)) := by
      dsimp only [S_cur]; ext (t | u)
      · fin_cases t; simp [S_prev, r, mulVec, dotProduct]
      · cases u; simp [r, mulVec, dotProduct]
    rw [hSr]; dsimp only [S_cur]; ext k
    fin_cases k <;> simp [S_prev, mulVec, dotProduct, Fintype.sum_sum_type]
  have hne : p_lit ≠ p_sol := fun h ↦ by
    rw [hp_lit, hp_sol] at h
    have h2 := congrFun h 2; norm_num at h2
  exact ⟨hB_symm, hB_unit, hW, hPBP, hdiag, hRange, hPrevR, hCur, hp_lit, hp_sol, hne⟩

/-- **Non-degenerate `Fin 3` positive witness for `plssKaczmarzUpdate_eq_weightedMinNormSol`.**
With non-diagonal SPD `B = ![![2, 1, 0], ![1, 2, 0], ![0, 0, 2]]`, non-identity
`A = ![![1, 1, 0], ![0, 1, 1], ![1, 0, 1]]`, `P = ![![1], ![1], ![0]]`, and `r = ![0, 3, 5]`,
all hypotheses of `plssKaczmarzUpdate_eq_weightedMinNormSol` hold and the PLSS Kaczmarz update
equals `Matrix.weightedMinNormSol W (S_curᵀ * A) (S_curᵀ *ᵥ r) = ![-3/2, 3/2, 3/2]`. -/
theorem plssKaczmarz_fin_three_witness :
    let B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![2, 1, 0], ![1, 2, 0], ![0, 0, 2]]
    let W : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![2 / 3, -1 / 3, 0], ![-1 / 3, 2 / 3, 0], ![0, 0, 1 / 2]]
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, 1, 0], ![0, 1, 1], ![1, 0, 1]]
    let S_prev : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun r _ ↦ if r = (0 : Fin 3) then 1 else 0
    let S_cur : Matrix (Fin 3) (Fin 1 ⊕ Unit) ℝ :=
      Matrix.fromCols S_prev (Matrix.of fun r _ ↦ if r = (1 : Fin 3) then 1 else 0)
    let P : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of ![![1], ![1], ![0]]
    let r : Fin 3 → ℝ := ![0, 3, 5]
    B.PosDef ∧ B 0 1 ≠ 0 ∧ A ≠ 1 ∧ B.IsSymm ∧ IsUnit B ∧ W = B⁻¹ ∧
      Pᵀ * B * P = plssKaczmarzGram B P ∧ (∀ t, (P.col t) ⬝ᵥ (B *ᵥ P.col t) ≠ 0) ∧
      LinearMap.range P.mulVecLin = LinearMap.range (W * Aᵀ * S_prev).mulVecLin ∧
      S_prevᵀ *ᵥ r = 0 ∧ IsUnit (S_curᵀ * A * W * Aᵀ * S_cur) ∧
      plssKaczmarzUpdate W B A P r 1 =
        Matrix.weightedMinNormSol W (S_curᵀ * A) (S_curᵀ *ᵥ r) ∧
      plssKaczmarzUpdate W B A P r 1 = ![-3 / 2, 3 / 2, 3 / 2] := by
  intro B W A S_prev S_cur P r
  have hB_symm : B.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  have hB_posDef : B.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      exact hB_symm.eq, fun x hx ↦ ?_⟩
    have hquad : star x ⬝ᵥ (B *ᵥ x) =
        (x 0 + x 1) ^ 2 + (x 0) ^ 2 + (x 1) ^ 2 + 2 * (x 2) ^ 2 := by
      simp only [star_trivial, dotProduct, mulVec, B, Matrix.of_apply, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    rw [hquad]
    by_contra hle; push Not at hle
    have h0_sq : (x 0) ^ 2 ≤ 0 := by
      linarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 1), sq_nonneg (x 2)]
    have h1_sq : (x 1) ^ 2 ≤ 0 := by
      linarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0), sq_nonneg (x 2)]
    have h2_sq : (x 2) ^ 2 ≤ 0 := by
      linarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0), sq_nonneg (x 1)]
    have h0 : x 0 = 0 := sq_eq_zero_iff.mp (le_antisymm h0_sq (sq_nonneg _))
    have h1 : x 1 = 0 := sq_eq_zero_iff.mp (le_antisymm h1_sq (sq_nonneg _))
    have h2 : x 2 = 0 := sq_eq_zero_iff.mp (le_antisymm h2_sq (sq_nonneg _))
    exact hx (by ext k; fin_cases k <;> simp [h0, h1, h2])
  have hB_unit : IsUnit B := hB_posDef.isUnit
  have hBW : B * W = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [B, W, Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.one_apply] <;>
      norm_num
  have hW : W = B⁻¹ := (Matrix.inv_eq_right_inv hBW).symm
  have hB01 : B 0 1 ≠ 0 := by simp [B]
  have hAne : A ≠ 1 := fun h ↦ by have h01 := congrFun (congrFun h 0) 1; simp [A] at h01
  have hG : plssKaczmarzGram B P = Matrix.of ![![(6 : ℝ)]] := by
    ext t s; fin_cases t; fin_cases s
    simp [plssKaczmarzGram_def, B, P, dotProduct, mulVec, Fin.sum_univ_three]; norm_num
  have hPBP : Pᵀ * B * P = plssKaczmarzGram B P := by
    rw [hG]; ext t s; fin_cases t; fin_cases s
    simp [B, P, Matrix.mul_apply, Fin.sum_univ_three]; norm_num
  have hdiag : ∀ t, (P.col t) ⬝ᵥ (B *ᵥ P.col t) ≠ 0 := fun t ↦ by
    fin_cases t; simp [B, P, dotProduct, mulVec, Fin.sum_univ_three]; norm_num
  have hWAS : W * Aᵀ * S_prev = (1 / 3 : ℝ) • P := by
    ext i t; fin_cases t; fin_cases i <;>
      simp only [W, A, S_prev, P, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
        smul_eq_mul, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val] <;>
      norm_num
  have hRange : LinearMap.range P.mulVecLin = LinearMap.range (W * Aᵀ * S_prev).mulVecLin := by
    ext v; simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, hWAS]
    refine ⟨?_, ?_⟩
    · rintro ⟨c, rfl⟩
      exact ⟨(3 : ℝ) • c, by rw [Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul]; norm_num⟩
    · rintro ⟨c, rfl⟩
      exact ⟨(1 / 3 : ℝ) • c, by rw [Matrix.smul_mulVec, Matrix.mulVec_smul]⟩
  have hPrevR : S_prevᵀ *ᵥ r = 0 := by
    ext t; fin_cases t; simp [S_prev, r, mulVec, dotProduct]
  have hCur : IsUnit (S_curᵀ * A * W * Aᵀ * S_cur) := by
    have hSA : S_curᵀ * A = Matrix.of fun (a : Fin 1 ⊕ Unit) (k : Fin 3) ↦
        match a with | Sum.inl _ => A 0 k | Sum.inr _ => A 1 k := by
      dsimp only [S_cur]; ext a k; rcases a with a | a
      · fin_cases a; simp [S_prev, Matrix.mul_apply]
      · cases a; simp [Matrix.mul_apply]
    have hGramEq : S_curᵀ * A * W * Aᵀ * S_cur = (S_curᵀ * A) * W * (S_curᵀ * A)ᵀ := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    let invM : Matrix (Fin 1 ⊕ Unit) (Fin 1 ⊕ Unit) ℝ :=
      Matrix.fromBlocks (Matrix.of ![![(7 / 4 : ℝ)]]) (Matrix.of fun _ _ ↦ (-1 / 2 : ℝ))
        (Matrix.of fun _ _ ↦ (-1 / 2 : ℝ)) (Matrix.of fun _ _ ↦ (1 : ℝ))
    have hmul : ((S_curᵀ * A) * W * (S_curᵀ * A)ᵀ) * invM = 1 := by
      rw [hSA]; ext a b
      rcases a with a | a <;> rcases b with b | b
      · fin_cases a; fin_cases b
        simp [A, W, invM, Matrix.mul_apply, Fin.sum_univ_three, Fintype.sum_sum_type,
          Function.swap]; norm_num
      · fin_cases a; cases b
        simp [A, W, invM, Matrix.mul_apply, Fin.sum_univ_three, Fintype.sum_sum_type,
          Function.swap]; norm_num
      · cases a; fin_cases b
        simp [A, W, invM, Matrix.mul_apply, Fin.sum_univ_three, Fintype.sum_sum_type,
          Function.swap]; norm_num
      · cases a; cases b
        simp [A, W, invM, Matrix.mul_apply, Fin.sum_univ_three, Fintype.sum_sum_type,
          Function.swap]; norm_num
    rw [hGramEq]
    exact Matrix.isUnit_iff_isUnit_det _ |>.mpr <| by
      have hdet := congrArg Matrix.det hmul
      rw [Matrix.det_mul, Matrix.det_one] at hdet
      exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hdet)
  have heq : plssKaczmarzUpdate W B A P r 1 =
      Matrix.weightedMinNormSol W (S_curᵀ * A) (S_curᵀ *ᵥ r) :=
    plssKaczmarzUpdate_eq_weightedMinNormSol hB_symm hB_unit hW hPBP hdiag hRange hPrevR hCur
  have hGinv : (plssKaczmarzGram B P)⁻¹ = Matrix.of ![![(1 / 6 : ℝ)]] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hG]; ext t s; fin_cases t; fin_cases s; simp [Matrix.mul_apply]
  have hdir : plssKaczmarzDir W B P (A 1) = ![-1 / 2, 1 / 2, 1 / 2] := by
    have hA1 : A 1 = ![0, 1, 1] := by ext k; fin_cases k <;> simp [A]
    rw [hA1]
    have hWA1 : W *ᵥ ![0, 1, 1] = ![-1 / 3, 2 / 3, 1 / 2] := by
      ext k; fin_cases k <;> simp [W, mulVec, dotProduct, Fin.sum_univ_three]
    have hPA1 : Pᵀ *ᵥ ![0, 1, 1] = ![1] := by
      ext t; fin_cases t; simp [P, mulVec, dotProduct, Fin.sum_univ_three]
    have hGA1 : (plssKaczmarzGram B P)⁻¹ *ᵥ ![1] = ![1 / 6] := by
      rw [hGinv]; ext t; fin_cases t; simp [mulVec, dotProduct]
    have hPGA1 : (P * (plssKaczmarzGram B P)⁻¹ * Pᵀ) *ᵥ ![0, 1, 1] = ![1 / 6, 1 / 6, 0] := by
      calc (P * (plssKaczmarzGram B P)⁻¹ * Pᵀ) *ᵥ ![0, 1, 1]
          = P *ᵥ ((plssKaczmarzGram B P)⁻¹ *ᵥ (Pᵀ *ᵥ ![0, 1, 1])) := by
              simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = P *ᵥ ![1 / 6] := by rw [hPA1, hGA1]
        _ = ![1 / 6, 1 / 6, 0] := by ext k; fin_cases k <;> simp [P, mulVec, dotProduct]
    rw [plssKaczmarzDir_def, hWA1, hPGA1]
    ext k
    fin_cases k <;> simp only [Pi.sub_apply] <;> norm_num
  have hupd : plssKaczmarzUpdate W B A P r 1 = ![-3 / 2, 3 / 2, 3 / 2] := by
    have hdenom : A 1 ⬝ᵥ plssKaczmarzDir W B P (A 1) = 1 := by
      rw [hdir]; simp [A, dotProduct, Fin.sum_univ_three]; norm_num
    rw [plssKaczmarzUpdate_def, hdenom, hdir]
    ext k
    fin_cases k <;> simp only [r, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one] <;> norm_num
  exact ⟨hB_posDef, hB01, hAne, hB_symm, hB_unit, hW, hPBP, hdiag, hRange, hPrevR, hCur,
    heq, hupd⟩

/-- **Erratum counterexample for the $B$-weighted single-row Kaczmarz denominator under symmetric
indefinite weights.**
When `B` is symmetric full-rank (`IsUnit B`) but indefinite, the denominator
`A i ⬝ᵥ (B⁻¹ *ᵥ A i)` can vanish even when `A` is invertible, `A i ≠ 0`, and
`b i - A i ⬝ᵥ x ≠ 0`. On `Fin 2` with `B = diagonal ![1, -1]`, `A = ![![1, 1], ![0, 1]]`,
`b = ![1, 0]`, `x = 0`, `i = 0`, and `S = e₀`, `A 0 ⬝ᵥ (B⁻¹ *ᵥ A 0) = 0`, the `1 × 1` sketched
Schur complement `Sᵀ * A * B⁻¹ * Aᵀ * S` vanishes (is singular), no scalar multiple
`c • (B⁻¹ *ᵥ A 0)` solves `A 0 ⬝ᵥ p = b 0 - A 0 ⬝ᵥ x`, and `weightedKaczmarzUpdate` fails to
satisfy the single-row sketched equation. -/
theorem weightedKaczmarz_indefinite_denom_zero_counterexample :
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -1]
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
    let S : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun r _ ↦ if r = (0 : Fin 2) then 1 else 0
    let b : Fin 2 → ℝ := ![1, 0]
    let x : Fin 2 → ℝ := 0
    B.IsSymm ∧ IsUnit B ∧ ¬ B.PosSemidef ∧ IsUnit A ∧ A 0 ≠ 0 ∧
      b 0 - A 0 ⬝ᵥ x ≠ 0 ∧ A 0 ⬝ᵥ (B⁻¹ *ᵥ A 0) = 0 ∧
      Sᵀ * A * B⁻¹ * Aᵀ * S = 0 ∧ ¬ IsUnit (Sᵀ * A * B⁻¹ * Aᵀ * S) ∧
      (∀ c : ℝ, A 0 ⬝ᵥ (c • (B⁻¹ *ᵥ A 0)) ≠ b 0 - A 0 ⬝ᵥ x) ∧
      A 0 ⬝ᵥ weightedKaczmarzUpdate B⁻¹ A b 0 x ≠ b 0 - A 0 ⬝ᵥ x := by
  intro B A S b x
  have hB_symm : B.IsSymm := Matrix.isSymm_diagonal _
  have hBB : B * B = 1 := by
    rw [Matrix.diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hB_unit : IsUnit B := ⟨⟨B, B, hBB, hBB⟩, rfl⟩
  have hB_inv : B⁻¹ = B := Matrix.inv_eq_right_inv hBB
  have hB_not_psd : ¬ B.PosSemidef := fun hpsd ↦ by
    have hnn := hpsd.dotProduct_mulVec_nonneg ![0, 1]
    simp only [star_trivial] at hnn
    norm_num [B, dotProduct, Matrix.mulVec, Fin.sum_univ_two] at hnn
  have hA_unit : IsUnit A := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
    norm_num [A]
  have hA0_ne : A 0 ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0; norm_num [A] at h0
  have hres0_ne : b 0 - A 0 ⬝ᵥ x ≠ 0 := by
    norm_num [b, x, dotProduct]
  have hdenom0 : A 0 ⬝ᵥ (B⁻¹ *ᵥ A 0) = 0 := by
    rw [hB_inv]
    norm_num [B, A, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  have hSA : Sᵀ * A = Matrix.of fun (_ : Fin 1) ↦ A 0 := by
    ext r c; fin_cases r; simp [S, Matrix.mul_apply]
  have hSchur_zero : Sᵀ * A * B⁻¹ * Aᵀ * S = 0 := by
    calc Sᵀ * A * B⁻¹ * Aᵀ * S
        = (Sᵀ * A) * B⁻¹ * (Sᵀ * A)ᵀ := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = Matrix.of fun (_ _ : Fin 1) ↦ A 0 ⬝ᵥ (B⁻¹ *ᵥ A 0) := by
            rw [hSA]; exact singleRow_gram_eq B⁻¹ (A 0)
      _ = 0 := by ext i j; fin_cases i; fin_cases j; simp [hdenom0]
  have hSchur_not_unit : ¬ IsUnit (Sᵀ * A * B⁻¹ * Aᵀ * S) := by
    rw [hSchur_zero]; exact not_isUnit_zero
  have hno_mult : ∀ c : ℝ, A 0 ⬝ᵥ (c • (B⁻¹ *ᵥ A 0)) ≠ b 0 - A 0 ⬝ᵥ x := by
    intro c
    rw [dotProduct_smul, smul_eq_mul, hdenom0, mul_zero]
    exact hres0_ne.symm
  have hupd_fail : A 0 ⬝ᵥ weightedKaczmarzUpdate B⁻¹ A b 0 x ≠ b 0 - A 0 ⬝ᵥ x := by
    rw [weightedKaczmarzUpdate_def]
    exact hno_mult _
  exact ⟨hB_symm, hB_unit, hB_not_psd, hA_unit, hA0_ne, hres0_ne, hdenom0, hSchur_zero,
    hSchur_not_unit, hno_mult, hupd_fail⟩

end ConcreteWitnesses

end Papers.arxiv_2407_00746
