module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajeet Kumar, Subhamoy Maitra, Somjit Roy,
   "Almost Perfect Mutually Unbiased Bases that are Sparse", arXiv:2402.03964 (v2),
   https://arxiv.org/abs/2402.03964v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Complex and Real Weighing Matrices and Fourier Hadamard Matrices

Formalizes complex and real weighing matrices, row/column support weight identities, normalization
bridges from canonical `Matrix.IsHadamard` matrices, and the complex discrete Fourier transform
Hadamard matrix of arbitrary order `k : ℕ`, corresponding to Section 1 (Definition 1) of
`arXiv:2402.03964v2` under standard Lean axioms.

## Main declarations

- **Weighing matrices**:
  `Papers.arxiv_2402_03964.IsComplexWeighingMatrix`,
  `Papers.arxiv_2402_03964.isComplexWeighingMatrix_iff_norm`,
  `Papers.arxiv_2402_03964.IsComplexWeighingMatrix.conjTranspose`,
  `Papers.arxiv_2402_03964.IsComplexWeighingMatrix.card_col_support_eq`,
  `Papers.arxiv_2402_03964.IsComplexWeighingMatrix.card_row_support_eq`,
  `Papers.arxiv_2402_03964.IsRealWeighingMatrix`,
  `Papers.arxiv_2402_03964.isRealWeighingMatrix_iff_abs`,
  `Papers.arxiv_2402_03964.IsRealWeighingMatrix.transpose`,
  `Papers.arxiv_2402_03964.IsRealWeighingMatrix.toComplex`,
  `Papers.arxiv_2402_03964.IsRealWeighingMatrix.card_col_support_eq`,
  `Papers.arxiv_2402_03964.IsRealWeighingMatrix.card_row_support_eq`.
- **Hadamard bridges & complex Fourier Hadamard matrices**:
  `Papers.arxiv_2402_03964.isComplexWeighingMatrix_of_isHadamard`,
  `Papers.arxiv_2402_03964.isRealWeighingMatrix_of_isHadamard`,
  `Papers.arxiv_2402_03964.complexFourierHadamard`,
  `Papers.arxiv_2402_03964.isHadamard_complexFourierHadamard`.

## Source correspondence

- `main.tex` (`arXiv:2402.03964v2`):
  - Section 1, Definition 1 (lines 116–118): `IsComplexWeighingMatrix`, `IsRealWeighingMatrix`,
    `isComplexWeighingMatrix_iff_norm`, `isRealWeighingMatrix_iff_abs`,
    `IsComplexWeighingMatrix.card_col_support_eq`, `IsComplexWeighingMatrix.card_row_support_eq`,
    `IsRealWeighingMatrix.card_col_support_eq`, `IsRealWeighingMatrix.card_row_support_eq`,
    `isComplexWeighingMatrix_of_isHadamard`, `isRealWeighingMatrix_of_isHadamard`,
    `complexFourierHadamard`, `isHadamard_complexFourierHadamard`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_03964

open Finset Matrix
open scoped Matrix

/-! ### 1. Complex and Real Weighing Matrices and Hadamard Matrices -/

section WeighingMatrices

private lemma map_ofReal_mul {n : Type*} [Fintype n] (M₁ M₂ : Matrix n n ℝ) :
    M₁.map Complex.ofReal * M₂.map Complex.ofReal = (M₁ * M₂).map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply]

private lemma conjTranspose_map_ofReal {n : Type*} (M : Matrix n n ℝ) :
    (M.map Complex.ofReal)ᴴ = Mᵀ.map Complex.ofReal := by
  ext i j; simp

private lemma map_ofReal_one {n : Type*} [DecidableEq n] :
    (1 : Matrix n n ℝ).map Complex.ofReal = 1 := by
  ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A square complex matrix `W : Matrix n n ℂ` is a *complex weighing matrix* of weight `w : ℝ`
if `0 < w`, `Wᴴ * W = 1`, and every entry `W i j` is either `0` or of the form
`Complex.exp (Complex.I * θ) / Real.sqrt w` for some real phase angle `θ : ℝ`. -/
def IsComplexWeighingMatrix (w : ℝ) (W : Matrix n n ℂ) : Prop :=
  0 < w ∧ Wᴴ * W = 1 ∧
    ∀ i j : n, W i j = 0 ∨
      ∃ θ : ℝ, W i j = Complex.exp (Complex.I * (θ : ℂ)) / (Real.sqrt w : ℂ)

lemma isComplexWeighingMatrix_def (w : ℝ) (W : Matrix n n ℂ) :
    IsComplexWeighingMatrix w W ↔
      0 < w ∧ Wᴴ * W = 1 ∧
        ∀ i j : n, W i j = 0 ∨
          ∃ θ : ℝ, W i j = Complex.exp (Complex.I * (θ : ℂ)) / (Real.sqrt w : ℂ) := Iff.rfl

@[simp, grind =]
lemma isComplexWeighingMatrix_iff {w : ℝ} {W : Matrix n n ℂ} :
    IsComplexWeighingMatrix w W ↔
      0 < w ∧ Wᴴ * W = 1 ∧
        ∀ i j : n, W i j = 0 ∨
          ∃ θ : ℝ, W i j = Complex.exp (Complex.I * (θ : ℂ)) / (Real.sqrt w : ℂ) := Iff.rfl

/-- Norm characterization of a complex weighing matrix: `W` is a complex weighing matrix of weight
`w` if and only if `0 < w`, `Wᴴ * W = 1`, and every entry `W i j` satisfies `W i j = 0` or
`‖W i j‖ = 1 / Real.sqrt w`. -/
theorem isComplexWeighingMatrix_iff_norm {w : ℝ} {W : Matrix n n ℂ} :
    IsComplexWeighingMatrix w W ↔
      0 < w ∧ Wᴴ * W = 1 ∧ ∀ i j : n, W i j = 0 ∨ ‖W i j‖ = 1 / Real.sqrt w := by
  rw [isComplexWeighingMatrix_def]
  constructor
  · rintro ⟨hw, hW, hentry⟩
    have hsqrt_pos : 0 < Real.sqrt w := Real.sqrt_pos.mpr hw
    refine ⟨hw, hW, fun i j ↦ (hentry i j).imp_right ?_⟩
    rintro ⟨θ, hθ⟩
    rw [hθ, norm_div, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
      Real.norm_of_nonneg hsqrt_pos.le]
  · rintro ⟨hw, hW, hentry⟩
    refine ⟨hw, hW, fun i j ↦ (hentry i j).imp_right fun hnorm ↦ ⟨Complex.arg (W i j), ?_⟩⟩
    have hexp := Complex.norm_mul_exp_arg_mul_I (W i j)
    rw [hnorm, Complex.ofReal_div, Complex.ofReal_one,
      mul_comm (Complex.arg (W i j) : ℂ) Complex.I, one_div_mul_eq_div] at hexp
    exact hexp.symm

/-- The weight `w` of a complex weighing matrix is strictly positive. -/
lemma IsComplexWeighingMatrix.pos {w : ℝ} {W : Matrix n n ℂ}
    (h : IsComplexWeighingMatrix w W) : 0 < w :=
  (isComplexWeighingMatrix_iff.mp h).1

/-- A complex weighing matrix satisfies `Wᴴ * W = 1`. -/
lemma IsComplexWeighingMatrix.conjTranspose_mul {w : ℝ} {W : Matrix n n ℂ}
    (h : IsComplexWeighingMatrix w W) : Wᴴ * W = 1 :=
  (isComplexWeighingMatrix_iff.mp h).2.1

/-- A complex weighing matrix satisfies `W * Wᴴ = 1`. -/
lemma IsComplexWeighingMatrix.mul_conjTranspose {w : ℝ} {W : Matrix n n ℂ}
    (h : IsComplexWeighingMatrix w W) : W * Wᴴ = 1 :=
  mul_eq_one_comm.mpr h.conjTranspose_mul

/-- Every entry of a complex weighing matrix of weight `w` is `0` or has norm `1 / Real.sqrt w`. -/
lemma IsComplexWeighingMatrix.entry_eq_zero_or_norm_eq {w : ℝ} {W : Matrix n n ℂ}
    (h : IsComplexWeighingMatrix w W) (i j : n) : W i j = 0 ∨ ‖W i j‖ = 1 / Real.sqrt w :=
  (isComplexWeighingMatrix_iff_norm.mp h).2.2 i j

/-- Every non-zero entry of a complex weighing matrix of weight `w` has squared norm `1 / w`. -/
lemma IsComplexWeighingMatrix.norm_sq_eq {w : ℝ} {W : Matrix n n ℂ}
    (h : IsComplexWeighingMatrix w W) {i j : n} (hij : W i j ≠ 0) :
    ‖W i j‖ ^ 2 = 1 / w := by
  rcases h.entry_eq_zero_or_norm_eq i j with h0 | hnorm
  · exact False.elim (hij h0)
  · rw [hnorm, div_pow, one_pow, Real.sq_sqrt h.pos.le]

/-- The conjugate transpose `Wᴴ` of a complex weighing matrix of weight `w` is again a complex
weighing matrix of weight `w`. -/
theorem IsComplexWeighingMatrix.conjTranspose {w : ℝ} {W : Matrix n n ℂ}
    (h : IsComplexWeighingMatrix w W) : IsComplexWeighingMatrix w Wᴴ := by
  rw [isComplexWeighingMatrix_iff_norm]
  refine ⟨h.pos, by simpa using h.mul_conjTranspose, fun i j ↦ ?_⟩
  rcases h.entry_eq_zero_or_norm_eq j i with h0 | hnorm
  · exact Or.inl (by simp [h0])
  · exact Or.inr (by simpa using hnorm)

/-- In any complex weighing matrix `W` of weight `w`, every column `j` has `w` non-zero entries. -/
theorem IsComplexWeighingMatrix.card_col_support_eq {w : ℝ} {W : Matrix n n ℂ}
    (h : IsComplexWeighingMatrix w W) (j : n) :
    (#(Finset.univ.filter (fun i ↦ W i j ≠ 0)) : ℝ) = w := by
  have hdiag : (Wᴴ * W) j j = (1 : Matrix n n ℂ) j j := by rw [h.conjTranspose_mul]
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at hdiag
  have hre : (∑ i : n, Wᴴ j i * W i j).re = 1 := by rw [hdiag, Complex.one_re]
  have hsum : (∑ i : n, Wᴴ j i * W i j).re = ∑ i : n, ‖W i j‖ ^ 2 := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [conjTranspose_apply, Complex.star_def, Complex.conj_mul',
      ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hsum] at hre
  have hfilter : ∑ i : n, ‖W i j‖ ^ 2 =
      ∑ i ∈ Finset.univ.filter (fun i ↦ W i j ≠ 0), ‖W i j‖ ^ 2 := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
    have hi0 : W i j = 0 := by
      by_contra hne
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
    simp [hi0]
  have hconst : ∑ i ∈ Finset.univ.filter (fun i ↦ W i j ≠ 0), ‖W i j‖ ^ 2 =
      (#(Finset.univ.filter (fun i ↦ W i j ≠ 0)) : ℝ) * (1 / w) := by
    rw [Finset.sum_congr rfl fun i hi ↦ h.norm_sq_eq (Finset.mem_filter.mp hi).2,
      Finset.sum_const, nsmul_eq_mul]
  rw [hfilter, hconst] at hre
  have hw_ne : w ≠ 0 := h.pos.ne'
  calc
    (#(Finset.univ.filter (fun i ↦ W i j ≠ 0)) : ℝ)
      = (#(Finset.univ.filter (fun i ↦ W i j ≠ 0)) : ℝ) * (1 / w) * w := by
        rw [mul_assoc, one_div_mul_cancel hw_ne, mul_one]
    _ = 1 * w := by rw [hre]
    _ = w := one_mul w

/-- In any complex weighing matrix `W` of weight `w`, every row `i` has `w` non-zero entries. -/
theorem IsComplexWeighingMatrix.card_row_support_eq {w : ℝ} {W : Matrix n n ℂ}
    (h : IsComplexWeighingMatrix w W) (i : n) :
    (#(Finset.univ.filter (fun j ↦ W i j ≠ 0)) : ℝ) = w := by
  have hcol := h.conjTranspose.card_col_support_eq i
  have hfilter : Finset.univ.filter (fun j ↦ Wᴴ j i ≠ 0) =
      Finset.univ.filter (fun j ↦ W i j ≠ 0) := by ext j; simp [conjTranspose_apply]
  rwa [hfilter] at hcol

/-- A square real matrix `W : Matrix n n ℝ` is a *real weighing matrix* of weight `w : ℝ`
if `0 < w`, `Wᵀ * W = 1`, and every entry `W i j` belongs to
`{0, 1 / Real.sqrt w, -(1 / Real.sqrt w)}`. -/
def IsRealWeighingMatrix (w : ℝ) (W : Matrix n n ℝ) : Prop :=
  0 < w ∧ Wᵀ * W = 1 ∧
    ∀ i j : n, W i j = 0 ∨ W i j = 1 / Real.sqrt w ∨ W i j = -(1 / Real.sqrt w)

lemma isRealWeighingMatrix_def (w : ℝ) (W : Matrix n n ℝ) :
    IsRealWeighingMatrix w W ↔
      0 < w ∧ Wᵀ * W = 1 ∧
        ∀ i j : n, W i j = 0 ∨ W i j = 1 / Real.sqrt w ∨ W i j = -(1 / Real.sqrt w) := Iff.rfl

@[simp, grind =]
lemma isRealWeighingMatrix_iff {w : ℝ} {W : Matrix n n ℝ} :
    IsRealWeighingMatrix w W ↔
      0 < w ∧ Wᵀ * W = 1 ∧
        ∀ i j : n, W i j = 0 ∨ W i j = 1 / Real.sqrt w ∨ W i j = -(1 / Real.sqrt w) := Iff.rfl

/-- Absolute-value characterization of a real weighing matrix: `W` is a real weighing matrix of
weight `w` if and only if `0 < w`, `Wᵀ * W = 1`, and every entry satisfies `W i j = 0` or
`|W i j| = 1 / Real.sqrt w`. -/
theorem isRealWeighingMatrix_iff_abs {w : ℝ} {W : Matrix n n ℝ} :
    IsRealWeighingMatrix w W ↔
      0 < w ∧ Wᵀ * W = 1 ∧ ∀ i j : n, W i j = 0 ∨ |W i j| = 1 / Real.sqrt w := by
  have hpos : 0 ≤ 1 / Real.sqrt w := by positivity
  simp only [isRealWeighingMatrix_def, abs_eq hpos]

/-- The weight `w` of a real weighing matrix is strictly positive. -/
lemma IsRealWeighingMatrix.pos {w : ℝ} {W : Matrix n n ℝ} (h : IsRealWeighingMatrix w W) :
    0 < w := (isRealWeighingMatrix_iff.mp h).1

/-- A real weighing matrix satisfies `Wᵀ * W = 1`. -/
lemma IsRealWeighingMatrix.transpose_mul {w : ℝ} {W : Matrix n n ℝ}
    (h : IsRealWeighingMatrix w W) : Wᵀ * W = 1 := (isRealWeighingMatrix_iff.mp h).2.1

/-- A real weighing matrix satisfies `W * Wᵀ = 1`. -/
lemma IsRealWeighingMatrix.mul_transpose {w : ℝ} {W : Matrix n n ℝ}
    (h : IsRealWeighingMatrix w W) : W * Wᵀ = 1 := mul_eq_one_comm.mpr h.transpose_mul

/-- Every entry of a real weighing matrix of weight `w` is `0` or has absolute value
`1 / Real.sqrt w`. -/
lemma IsRealWeighingMatrix.entry_eq_zero_or_abs_eq {w : ℝ} {W : Matrix n n ℝ}
    (h : IsRealWeighingMatrix w W) (i j : n) : W i j = 0 ∨ |W i j| = 1 / Real.sqrt w :=
  (isRealWeighingMatrix_iff_abs.mp h).2.2 i j

/-- The transpose `Wᵀ` of a real weighing matrix of weight `w` is again a real weighing matrix of
weight `w`. -/
theorem IsRealWeighingMatrix.transpose {w : ℝ} {W : Matrix n n ℝ}
    (h : IsRealWeighingMatrix w W) : IsRealWeighingMatrix w Wᵀ := by
  rw [isRealWeighingMatrix_iff] at h ⊢
  exact ⟨h.1, by simpa using h.2.1 |> mul_eq_one_comm.mpr, fun i j ↦ h.2.2 j i⟩

/-- Embedding a real weighing matrix of weight `w` into `ℂ` via `Complex.ofReal` yields a complex
weighing matrix of weight `w`. -/
theorem IsRealWeighingMatrix.toComplex {w : ℝ} {W : Matrix n n ℝ}
    (h : IsRealWeighingMatrix w W) : IsComplexWeighingMatrix w (W.map Complex.ofReal) := by
  rw [isComplexWeighingMatrix_iff_norm]
  refine ⟨h.pos, ?_, fun i j ↦ ?_⟩
  · rw [conjTranspose_map_ofReal, map_ofReal_mul, h.transpose_mul, map_ofReal_one]
  · rcases h.entry_eq_zero_or_abs_eq i j with h0 | habs
    · exact Or.inl (by simp [h0])
    · exact Or.inr (by simpa [Complex.norm_real] using habs)

/-- In any real weighing matrix `W` of weight `w`, every column `j` has `w` non-zero entries. -/
theorem IsRealWeighingMatrix.card_col_support_eq {w : ℝ} {W : Matrix n n ℝ}
    (h : IsRealWeighingMatrix w W) (j : n) :
    (#(Finset.univ.filter (fun i ↦ W i j ≠ 0)) : ℝ) = w := by
  have hcol := h.toComplex.card_col_support_eq j
  have hfilter : Finset.univ.filter (fun i ↦ (W.map Complex.ofReal) i j ≠ 0) =
      Finset.univ.filter (fun i ↦ W i j ≠ 0) := by ext i; simp
  rwa [hfilter] at hcol

/-- In any real weighing matrix `W` of weight `w`, every row `i` has `w` non-zero entries. -/
theorem IsRealWeighingMatrix.card_row_support_eq {w : ℝ} {W : Matrix n n ℝ}
    (h : IsRealWeighingMatrix w W) (i : n) :
    (#(Finset.univ.filter (fun j ↦ W i j ≠ 0)) : ℝ) = w := by
  have hrow := h.toComplex.card_row_support_eq i
  have hfilter : Finset.univ.filter (fun j ↦ (W.map Complex.ofReal) i j ≠ 0) =
      Finset.univ.filter (fun j ↦ W i j ≠ 0) := by ext j; simp
  rwa [hfilter] at hrow

/-- Normalizing any complex `Matrix.IsHadamard` matrix `H : Matrix n n ℂ` (`0 < Fintype.card n`) by
`((Real.sqrt (Fintype.card n) : ℂ)⁻¹)` yields a complex weighing matrix of full weight
`Fintype.card n`. -/
theorem isComplexWeighingMatrix_of_isHadamard {H : Matrix n n ℂ} (hH : H.IsHadamard)
    (hn : 0 < Fintype.card n) :
    IsComplexWeighingMatrix (Fintype.card n : ℝ)
      (((Real.sqrt (Fintype.card n) : ℂ)⁻¹) • H) := by
  have hd_pos : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt (Fintype.card n) := Real.sqrt_pos.mpr hd_pos
  rw [isComplexWeighingMatrix_iff_norm]
  refine ⟨hd_pos, ?_, fun i j ↦ Or.inr ?_⟩
  · rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hH.conjTranspose_mul, smul_smul,
      smul_smul]
    have hinv : star ((Real.sqrt (Fintype.card n) : ℂ)⁻¹) *
        ((Real.sqrt (Fintype.card n) : ℂ)⁻¹) * (Fintype.card n : ℂ) = 1 := by
      have hsq : (Real.sqrt (Fintype.card n) : ℂ) * (Real.sqrt (Fintype.card n) : ℂ) =
          (Fintype.card n : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt hd_pos.le
      have hne : (Real.sqrt (Fintype.card n) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqrt_pos.ne'
      simp [hne, ← hsq, mul_assoc]
    rw [hinv, one_smul]
  · have hmem : H i j ∈ unitary ℂ := hH.apply_mem i j
    have hnorm1 : ‖H i j‖ = 1 := by
      have hmul : H i j * star (H i j) = 1 := Unitary.mem_iff.mp hmem |>.2
      have hre : (H i j * star (H i j)).re = 1 := by rw [hmul, Complex.one_re]
      rw [mul_comm, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
        Complex.ofReal_re] at hre
      nlinarith [norm_nonneg (H i j)]
    simp [hnorm1, Real.norm_of_nonneg hsqrt_pos.le, one_div]

/-- Normalizing any real `Matrix.IsHadamard` matrix `H : Matrix n n ℝ` (`0 < Fintype.card n`) by
`(Real.sqrt (Fintype.card n))⁻¹` yields a real weighing matrix of full weight `Fintype.card n`. -/
theorem isRealWeighingMatrix_of_isHadamard {H : Matrix n n ℝ} (hH : H.IsHadamard)
    (hn : 0 < Fintype.card n) :
    IsRealWeighingMatrix (Fintype.card n : ℝ) (((Real.sqrt (Fintype.card n))⁻¹) • H) := by
  have hd_pos : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt (Fintype.card n) := Real.sqrt_pos.mpr hd_pos
  rw [isRealWeighingMatrix_iff_abs]
  refine ⟨hd_pos, ?_, fun i j ↦ Or.inr ?_⟩
  · have hconj : Hᴴ = Hᵀ := by ext a b; simp
    have hmul : Hᵀ * H = (Fintype.card n : ℝ) • 1 := hconj ▸ hH.conjTranspose_mul
    rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, hmul, smul_smul, smul_smul]
    have hinv : (Real.sqrt (Fintype.card n))⁻¹ * (Real.sqrt (Fintype.card n))⁻¹ *
        (Fintype.card n : ℝ) = 1 := by
      rw [← mul_inv, Real.mul_self_sqrt hd_pos.le, inv_mul_cancel₀ hd_pos.ne']
    rw [hinv, one_smul]
  · have hmem : H i j ∈ unitary ℝ := hH.apply_mem i j
    have hsq : H i j * H i j = 1 := by simpa using (Unitary.mem_iff.mp hmem).1
    have habs1 : |H i j| = 1 := by
      have hsq' : |H i j| ^ 2 = 1 := by rw [sq_abs, sq, hsq]
      nlinarith [abs_nonneg (H i j)]
    simp [abs_mul, habs1, abs_of_pos hsqrt_pos, one_div]

end WeighingMatrices

/-! ### 2. Complex Fourier Hadamard Matrix of Arbitrary Order -/

section FourierHadamard

/-- The `k × k` complex discrete Fourier transform matrix with `(i, j)`-entry
`Complex.exp (2 * π * I * i * j / k)`, which satisfies `Matrix.IsHadamard` for every `k : ℕ`. -/
noncomputable def complexFourierHadamard (k : ℕ) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun i j : Fin k ↦
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (i.1 : ℂ) * (j.1 : ℂ) / (k : ℂ))

lemma complexFourierHadamard_def (k : ℕ) :
    complexFourierHadamard k =
      Matrix.of fun i j : Fin k ↦
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (i.1 : ℂ) * (j.1 : ℂ) / (k : ℂ)) := by
  rfl

@[simp, grind =]
lemma complexFourierHadamard_apply (k : ℕ) (i j : Fin k) :
    complexFourierHadamard k i j =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (i.1 : ℂ) * (j.1 : ℂ) / (k : ℂ)) := by
  rfl

/-- For every `k : ℕ`, `complexFourierHadamard k` is a complex Hadamard matrix
(`(complexFourierHadamard k).IsHadamard`). -/
theorem isHadamard_complexFourierHadamard (k : ℕ) :
    (complexFourierHadamard k).IsHadamard := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨fun i ↦ Fin.elim0 i, ?_, ?_⟩
    · ext i; exact Fin.elim0 i
    · ext i; exact Fin.elim0 i
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hentry : ∀ i j : Fin k, complexFourierHadamard k i j ∈ unitary ℂ := by
    intro i j
    rw [Unitary.mem_iff, complexFourierHadamard_apply]
    have hθ : 2 * (Real.pi : ℂ) * Complex.I * (i.1 : ℂ) * (j.1 : ℂ) / (k : ℂ) =
        ((2 * Real.pi * (i.1 : ℝ) * (j.1 : ℝ) / (k : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hθ, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
      mul_neg, ← Complex.exp_add, ← Complex.exp_add]
    simp
  have hmul : complexFourierHadamard k * (complexFourierHadamard k)ᴴ =
      (Fintype.card (Fin k) : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ) := by
    ext i₁ i₂
    rw [Matrix.mul_apply, Fintype.card_fin]
    by_cases hEq : i₁ = i₂
    · subst hEq
      rw [Matrix.smul_apply, Matrix.one_apply_eq, Nat.cast_smul_eq_nsmul, nsmul_eq_mul, mul_one]
      have hterm : ∀ j : Fin k,
          complexFourierHadamard k i₁ j * (complexFourierHadamard k)ᴴ j i₁ = 1 := fun j ↦ by
        rw [conjTranspose_apply]
        exact (Unitary.mem_iff.mp (hentry i₁ j)).2
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
    · rw [Matrix.smul_apply, Matrix.one_apply_ne hEq, smul_zero]
      let ζ : ℂ := Complex.exp
        (2 * (Real.pi : ℂ) * Complex.I * ((i₁.1 : ℂ) - (i₂.1 : ℂ)) / (k : ℂ))
      have hterm : ∀ j : Fin k,
          complexFourierHadamard k i₁ j * (complexFourierHadamard k)ᴴ j i₂ = ζ ^ j.1 := by
        intro j
        rw [conjTranspose_apply, complexFourierHadamard_apply, complexFourierHadamard_apply,
          Complex.star_def, ← Complex.exp_conj]
        have hconj : (starRingEnd ℂ)
            (2 * (Real.pi : ℂ) * Complex.I * (i₂.1 : ℂ) * (j.1 : ℂ) / (k : ℂ)) =
            -(2 * (Real.pi : ℂ) * Complex.I * (i₂.1 : ℂ) * (j.1 : ℂ) / (k : ℂ)) := by
          have hreal : 2 * (Real.pi : ℂ) * Complex.I * (i₂.1 : ℂ) * (j.1 : ℂ) / (k : ℂ) =
              ((2 * Real.pi * (i₂.1 : ℝ) * (j.1 : ℝ) / (k : ℝ) : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [hreal, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
        rw [hconj, ← Complex.exp_add]
        dsimp [ζ]
        rw [← Complex.exp_nat_mul]
        congr 1
        ring
      have hsum_eq : ∑ j : Fin k,
          complexFourierHadamard k i₁ j * (complexFourierHadamard k)ᴴ j i₂ =
          ∑ t ∈ Finset.range k, ζ ^ t := by
        rw [Finset.sum_congr rfl fun j _ ↦ hterm j]
        exact Fin.sum_univ_eq_sum_range (fun t ↦ ζ ^ t) k
      rw [hsum_eq]
      have hpow : ζ ^ k = 1 := by
        dsimp [ζ]
        rw [← Complex.exp_nat_mul]
        have hcancel : (k : ℂ) *
            (2 * (Real.pi : ℂ) * Complex.I * ((i₁.1 : ℂ) - (i₂.1 : ℂ)) / (k : ℂ)) =
            (((i₁.1 : ℤ) - (i₂.1 : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
          push_cast
          field_simp [hk_ne]
        rw [hcancel, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, _root_.one_zpow]
      have hζ_ne : ζ ≠ 1 := by
        intro h1
        dsimp [ζ] at h1
        rcases Complex.exp_eq_one_iff.mp h1 with ⟨m, hm⟩
        have h2pi_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
          mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
            Complex.I_ne_zero
        have heqC : ((i₁.1 : ℂ) - (i₂.1 : ℂ)) = (m : ℂ) * (k : ℂ) := by
          apply mul_right_cancel₀ h2pi_ne
          calc
            ((i₁.1 : ℂ) - (i₂.1 : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I)
              = (2 * (Real.pi : ℂ) * Complex.I * ((i₁.1 : ℂ) - (i₂.1 : ℂ)) / (k : ℂ)) *
                  (k : ℂ) := by field_simp [hk_ne]
            _ = ((m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) * (k : ℂ) := by rw [hm]
            _ = ((m : ℂ) * (k : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I) := by ring
        have heqZ : (i₁.1 : ℤ) - (i₂.1 : ℤ) = m * (k : ℤ) := by exact_mod_cast heqC
        have hi₁ : (i₁.1 : ℤ) < k := by exact_mod_cast i₁.2
        have hi₂ : (i₂.1 : ℤ) < k := by exact_mod_cast i₂.2
        have hm0 : m = 0 := by
          by_contra hm_ne
          rcases lt_or_gt_of_ne hm_ne with hmlt | hmgt
          · have hle : m * (k : ℤ) ≤ (-1) * (k : ℤ) :=
              Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
            omega
          · have hge : (1 : ℤ) * (k : ℤ) ≤ m * (k : ℤ) :=
              Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
            omega
        rw [hm0, zero_mul] at heqZ
        exact hEq (Fin.ext (by omega))
      rw [geom_sum_eq hζ_ne, hpow, sub_self, zero_div]
  refine Matrix.IsHadamard.of_mul_conjTranspose hentry hmul ?_
  rw [Fintype.card_fin]
  exact (Ne.isUnit hk_ne).isRegular

end FourierHadamard

end Papers.arxiv_2402_03964

namespace Matrix

open scoped Kronecker

/-- Existence of a real Hadamard matrix of order `n`. -/
def ExistsHadamard (n : ℕ) : Prop :=
  ∃ H : Matrix (Fin n) (Fin n) ℝ, H.IsHadamard

/-- Defining equivalence for `Matrix.ExistsHadamard`. -/
theorem existsHadamard_iff (n : ℕ) :
    ExistsHadamard n ↔ ∃ H : Matrix (Fin n) (Fin n) ℝ, H.IsHadamard :=
  Iff.rfl

/-- `Matrix.ExistsHadamard n` is equivalent to existence over any `Fintype` of cardinality `n`. -/
theorem existsHadamard_iff_fintype {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (h : Fintype.card ι = n) :
    ExistsHadamard n ↔ ∃ H : Matrix ι ι ℝ, H.IsHadamard := by
  let e : ι ≃ Fin n := Fintype.equivFinOfCardEq h
  exact ⟨fun ⟨H, hH⟩ ↦ ⟨H.reindex e.symm e.symm, hH.reindex e.symm e.symm⟩,
    fun ⟨H, hH⟩ ↦ ⟨H.reindex e e, hH.reindex e e⟩⟩

/-- Existence of real Sylvester Hadamard matrices of order `2 ^ k` for all `k : ℕ`. -/
theorem existsHadamard_two_pow : ∀ k : ℕ, ExistsHadamard (2 ^ k)
  | 0 => by
    refine ⟨Matrix.of fun _ _ ↦ (1 : ℝ), Matrix.IsHadamard.of_mul_conjTranspose ?_ ?_ ?_⟩
    · intro i j; simp
    · ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
    · simpa using (Ne.isUnit (one_ne_zero : (1 : ℝ) ≠ 0)).isRegular
  | k + 1 => by
    obtain ⟨H, hH⟩ := existsHadamard_two_pow k
    let H₂ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, -1]
    have hH₂ : H₂.IsHadamard := by
      refine Matrix.IsHadamard.of_mul_conjTranspose ?_ ?_ ?_
      · intro i j; fin_cases i <;> fin_cases j <;> simp [H₂, Unitary.mem_iff]
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [H₂, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
      · simpa using (Ne.isUnit (two_ne_zero : (2 : ℝ) ≠ 0)).isRegular
    have hcard : Fintype.card (Fin 2 × Fin (2 ^ k)) = 2 ^ (k + 1) := by
      simp [pow_succ, mul_comm]
    exact (existsHadamard_iff_fintype hcard).mpr ⟨H₂ ⊗ₖ H, hH₂.kronecker hH⟩

/-- Existence of a real Hadamard matrix of order `4`. -/
theorem existsHadamard_four : ExistsHadamard 4 :=
  existsHadamard_two_pow 2

end Matrix

