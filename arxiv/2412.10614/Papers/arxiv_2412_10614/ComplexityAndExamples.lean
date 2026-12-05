module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phil Howlett and Anatoli Torokhti,
   "Optimal approximation of a large matrix by a sum of projected linear mappings on prescribed
   subspaces", Electronic Journal of Linear Algebra, Vol. 40, pp. 585-605 (2024),
   DOI: 10.13001/ela.2024.8645, arXiv:2412.10614 (v1), https://arxiv.org/abs/2412.10614.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.PartitionedPinv
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation

/-!
# Numerical Complexity Analysis and Worked Examples for EBOS (`arXiv:2412.10614v1`)

This module formalizes the worked examples and floating-point complexity analysis of the Elementary
Block Operations Scheme (EBOS) from Phil Howlett and Anatoli Torokhti,
*Optimal approximation of a large matrix by a sum of projected linear mappings on prescribed
subspaces* (`main.tex`, `arXiv:2412.10614v1`).

1. **Section 4.1, Example 1**: over any star-ordered field `R` (covering `ℚ`,
   `ℝ`, and `ℂ`), explicit `3 × 6` blocks `ebosExample1R1` and `ebosExample1R2` fail row-block
   orthogonality (`ebosExample1R1 * ebosExample1R2ᴴ ≠ 0`), so `(fromRows R₁ R₂).pinv ≠ fromCols
   R₁.pinv R₂.pinv`; exact Moore–Penrose verifications for `R₁.pinv`, the sheared residual
   `R₂^{(1)} = R₂ * (1 - R₁.pinv * R₁)`, `(R₂^{(1)}).pinv`, and blockwise pseudoinverse decoupling
   for `rowOrthoShear R₁ R₂ * fromRows R₁ R₂`.
2. **Section 4.5, Flop-Count Analysis & Table 1**: exact finite summations for the EBOS block
   orthogonalization stage (`ebosFlopsN1`), elementary block product accumulation (`ebosFlopsN2`),
   final product (`ebosFlopsN3`), total EBOS count (`ebosTotalFlops`), and direct pseudoinverse
   count (`directFlops`), asymptotic leading-`n³` expressions under `m = n`, `h = ε * n`, strict
   flop-reduction regimes vs. small-`ε` reversal witnesses, and exact accounting of the `(q - 1)`
   factor in the asymptotic `N₁` expression.
3. **Section 4.5, Example 3**: exact rational and complex verification of the
   `12 × 8` approximation problem with `B = [B₁ | B₂]` (`12 × 6`) and `C` (`7 × 8`, partitioned as
   `2 + 3 + 2`), including `F₁`, `C^{(1)} = F₁ * C` (with the exact `-6/11` entry at `(2, 0)` vs.
   printed `-5/11`), `F₂`, `C^{(2)} = F₂ * C^{(1)}`, `Y_+`, normal-equation checks
   `Y_+ * C * Cᴴ = A * Cᴴ`, `E₁`, `B^{(1)} = B * E₁`, exact `X_+` (rational denominator `634`),
   and optimality `Bᴴ * B * X_+ * C * Cᴴ = Bᴴ * A * Cᴴ` and `B * X_+ * C = B * B.pinv * A *
   C.pinv * C`.

## Main declarations

- **Section 4.1, Example 1**: `Papers.arxiv_2412_10614.ebosExample1R1`,
  `Papers.arxiv_2412_10614.ebosExample1R1_def`,
  `Papers.arxiv_2412_10614.ebosExample1R2`,
  `Papers.arxiv_2412_10614.ebosExample1R2_def`,
  `Papers.arxiv_2412_10614.ebosExample1_pinv_fromRows_ne_fromCols`,
  `Papers.arxiv_2412_10614.ebosExample1R1_pinv`,
  `Papers.arxiv_2412_10614.ebosExample1R2_residual`,
  `Papers.arxiv_2412_10614.ebosExample1R2_residual_pinv`,
  `Papers.arxiv_2412_10614.pinv_rowOrthoShear_mul_ebosExample1`.
- **Section 4.5, Flop-count analysis**: `Papers.arxiv_2412_10614.ebosStage1Flops`,
  `Papers.arxiv_2412_10614.ebosStage1Flops_def`,
  `Papers.arxiv_2412_10614.ebosFlopsN1`, `Papers.arxiv_2412_10614.ebosFlopsN1_def`,
  `Papers.arxiv_2412_10614.ebosFlopsN1_eq`,
  `Papers.arxiv_2412_10614.ebosFlopsN2`, `Papers.arxiv_2412_10614.ebosFlopsN2_def`,
  `Papers.arxiv_2412_10614.ebosFlopsN2_eq`,
  `Papers.arxiv_2412_10614.ebosFlopsN3`, `Papers.arxiv_2412_10614.ebosFlopsN3_def`,
  `Papers.arxiv_2412_10614.ebosTotalFlops`,
  `Papers.arxiv_2412_10614.ebosTotalFlops_def`,
  `Papers.arxiv_2412_10614.directFlops`, `Papers.arxiv_2412_10614.directFlops_def`,
  `Papers.arxiv_2412_10614.ebosFlopsN1_leading`,
  `Papers.arxiv_2412_10614.ebosFlopsN2_leading`,
  `Papers.arxiv_2412_10614.ebosFlopsN3_leading`,
  `Papers.arxiv_2412_10614.directFlops_leading`,
  `Papers.arxiv_2412_10614.ebosTotalFlops_lt_directFlops`,
  `Papers.arxiv_2412_10614.directFlops_lt_ebosTotalFlops_quarter`,
  `Papers.arxiv_2412_10614.ebosFlopsN1_leading_undercount`,
  `Papers.arxiv_2412_10614.ebosFlopsN2_table1_discrepancy`.
- **Section 4.5, Example 3**: `Papers.arxiv_2412_10614.ebosEx3A`,
  `Papers.arxiv_2412_10614.ebosEx3B1`, `Papers.arxiv_2412_10614.ebosEx3B2`,
  `Papers.arxiv_2412_10614.ebosEx3B`, `Papers.arxiv_2412_10614.ebosEx3C`,
  `Papers.arxiv_2412_10614.ebosEx3F1`, `Papers.arxiv_2412_10614.ebosEx3C1`,
  `Papers.arxiv_2412_10614.ebosEx3F2`, `Papers.arxiv_2412_10614.ebosEx3C2`,
  `Papers.arxiv_2412_10614.ebosEx3YPlus`, `Papers.arxiv_2412_10614.ebosEx3E1`,
  `Papers.arxiv_2412_10614.ebosEx3BOne`, `Papers.arxiv_2412_10614.ebosEx3XPlus`,
  `Papers.arxiv_2412_10614.ebosEx3_C1_eq`,
  `Papers.arxiv_2412_10614.ebosEx3_C1_discrepancy`,
  `Papers.arxiv_2412_10614.ebosEx3_C2_eq`, `Papers.arxiv_2412_10614.ebosEx3_YPlus_eq`,
  `Papers.arxiv_2412_10614.ebosEx3_YPlus_normal_eq`,
  `Papers.arxiv_2412_10614.ebosEx3_BOne_eq`, `Papers.arxiv_2412_10614.ebosEx3_XPlus_eq`,
  `Papers.arxiv_2412_10614.ebosEx3_XPlus_normal_eq`,
  `Papers.arxiv_2412_10614.ebosEx3_normal_eq`,
  `Papers.arxiv_2412_10614.ebosEx3_optimal_approx_eq`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2412.10614v1`):
- Section 4.1, Example 1 (`\label{ex:1}`, lines 397–472): `ebosExample1R1` through
  `pinv_rowOrthoShear_mul_ebosExample1`.
- Section 4.5, numerical load analysis and Table 1 (`\label{tab1}`, lines 788–875):
  `ebosStage1Flops` through `ebosFlopsN2_table1_discrepancy`.
- Section 4.5, Example 3 (`\label{ex2}`, lines 939–1085): `ebosEx3A` through
  `ebosEx3_optimal_approx_eq`.

## Formalization Notes

1. In Section 4.5 (line 844 and Table 1), the asymptotic leading-`n³` expression for `𝒩₁` omits
   the `(q - 1)` factor present in the exact summation (line 810), and the `𝒩₂ / n³` column in
   Table 1 uses `q` rather than `q / 6` for the leading term of `(q⁴/6 + q³/3 - 13q²/6 + 5q/3)/q³`;
   `ebosFlopsN1_eq`, `ebosFlopsN2_eq`, `ebosFlopsN1_leading_undercount`, and
   `ebosFlopsN2_table1_discrepancy` record the exact formulas and discrepancies.
2. In Section 4.5, Example 3 (`\label{ex2}`, lines 969–1083): (a) the display for `C` (lines
   972–979) marks horizontal rules for a `2 + 2 + 3` partition, whereas all subsequent block
   matrices (`F₂`, `C^{(2)}`, `Y_+`, `X_+`) use the `2 + 3 + 2` partition; (b) line 1000 prints
   `(F₁ C)_{3,1} = -5/11`, whereas `(F₁ * C) 2 0 = -6/11` (which line 1025 then prints in
   `C^{(2)}`).
-/

@[expose] public section

open scoped ComplexOrder

namespace Papers.arxiv_2412_10614

open Matrix

/-! ### 1. Integer Matrix Lifting Helpers and Section 4.1, Example 1 -/

section IntLiftHelpers

private lemma intCast_conjTranspose {m n R : Type*} [Ring R] [StarRing R]
    (M : Matrix m n ℤ) :
    (M.map (Int.cast : ℤ → R))ᴴ = (Mᵀ).map (Int.cast : ℤ → R) := by
  ext i j
  simp [Matrix.conjTranspose_apply, star_intCast]

private lemma intCast_mul {m k n R : Type*} [Fintype k] [Ring R]
    (M : Matrix m k ℤ) (N : Matrix k n ℤ) :
    M.map (Int.cast : ℤ → R) * N.map (Int.cast : ℤ → R) =
      (M * N).map (Int.cast : ℤ → R) := by
  ext i j
  simp [Matrix.mul_apply]

private lemma intCast_zsmul {m n R : Type*} [Ring R] (d : ℤ) (M : Matrix m n ℤ) :
    (d • M).map (Int.cast : ℤ → R) = (d : R) • M.map (Int.cast : ℤ → R) := by
  ext i j
  simp

private lemma intCast_pinv {m n R : Type*} [Fintype m] [Fintype n]
    [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
    {dM dG : ℕ} (hdM : dM ≠ 0) (hdG : dG ≠ 0)
    {M : Matrix m n ℤ} {G : Matrix n m ℤ}
    (h1 : M * G * M = ((dM * dG : ℕ) : ℤ) • M)
    (h2 : G * M * G = ((dM * dG : ℕ) : ℤ) • G)
    (h3 : (M * G)ᵀ = M * G) (h4 : (G * M)ᵀ = G * M) :
    ((1 / (dM : R)) • M.map (Int.cast : ℤ → R)).pinv =
      (1 / (dG : R)) • G.map (Int.cast : ℤ → R) := by
  have hdMR : (dM : R) ≠ 0 := Nat.cast_ne_zero.mpr hdM
  have hdGR : (dG : R) ≠ 0 := Nat.cast_ne_zero.mpr hdG
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · simp only [Matrix.smul_mul, Matrix.mul_smul, intCast_mul, h1, intCast_zsmul, smul_smul]
    congr 1; push_cast; field_simp
  · simp only [Matrix.smul_mul, Matrix.mul_smul, intCast_mul, h2, intCast_zsmul, smul_smul]
    congr 1; push_cast; field_simp
  · rw [IsHermitian, Matrix.smul_mul, Matrix.mul_smul, smul_smul, intCast_mul,
      conjTranspose_smul, intCast_conjTranspose, h3]
    have hstar : star ((1 / (dM : R)) * (1 / (dG : R))) = (1 / (dM : R)) * (1 / (dG : R)) := by
      simp
    rw [hstar]
  · rw [IsHermitian, Matrix.smul_mul, Matrix.mul_smul, smul_smul, intCast_mul,
      conjTranspose_smul, intCast_conjTranspose, h4]
    have hstar : star ((1 / (dG : R)) * (1 / (dM : R))) = (1 / (dG : R)) * (1 / (dM : R)) := by
      simp
    rw [hstar]

end IntLiftHelpers

section Example1Defs

variable {R : Type*} [Ring R]

/-- First `3 × 6` row block `R₁` in Section 4.1, Example 1. -/
def ebosExample1R1 : Matrix (Fin 3) (Fin 6) R := Matrix.of
  ![![1, 0, 1, 0, 1, 0], ![-1, 0, 1, -1, 0, 1], ![1, 0, -1, 0, 1, 0]]

/-- Definitional formula for `ebosExample1R1`. -/
theorem ebosExample1R1_def :
    (ebosExample1R1 : Matrix (Fin 3) (Fin 6) R) = Matrix.of
      ![![1, 0, 1, 0, 1, 0], ![-1, 0, 1, -1, 0, 1], ![1, 0, -1, 0, 1, 0]] := rfl

/-- Second `3 × 6` row block `R₂` in Section 4.1, Example 1. -/
def ebosExample1R2 : Matrix (Fin 3) (Fin 6) R := Matrix.of
  ![![1, 0, 1, -1, 2, 1], ![1, 1, 1, 0, 0, 0], ![1, 2, -2, -2, 0, 1]]

/-- Definitional formula for `ebosExample1R2`. -/
theorem ebosExample1R2_def :
    (ebosExample1R2 : Matrix (Fin 3) (Fin 6) R) = Matrix.of
      ![![1, 0, 1, -1, 2, 1], ![1, 1, 1, 0, 0, 0], ![1, 2, -2, -2, 0, 1]] := rfl

end Example1Defs

section Example1Theorems

private def ebosEx1R1Z : Matrix (Fin 3) (Fin 6) ℤ := Matrix.of
  ![![1, 0, 1, 0, 1, 0], ![-1, 0, 1, -1, 0, 1], ![1, 0, -1, 0, 1, 0]]

private def ebosEx1R1PinvZ : Matrix (Fin 6) (Fin 3) ℤ := Matrix.of
  ![![3, -2, 1], ![0, 0, 0], ![5, 0, -5], ![1, -4, -3], ![2, 2, 4], ![-1, 4, 3]]

private def ebosEx1R2Z : Matrix (Fin 3) (Fin 6) ℤ := Matrix.of
  ![![1, 0, 1, -1, 2, 1], ![1, 1, 1, 0, 0, 0], ![1, 2, -2, -2, 0, 1]]

private def ebosEx1R2ResZ : Matrix (Fin 3) (Fin 6) ℤ := Matrix.of
  ![![0, 0, 0, 0, 0, 0], ![2, 5, 0, -1, -2, 1], ![5, 10, 0, -5, -5, 0]]

private def ebosEx1R2ResPinvZ : Matrix (Fin 6) (Fin 3) ℤ := Matrix.of
  ![![0, -1, 1], ![0, 5, -1], ![0, 0, 0], ![0, 8, -4], ![0, 1, -1], ![0, 7, -3]]

private lemma ebosEx1R1_mp :
    ebosEx1R1Z * ebosEx1R1PinvZ * ebosEx1R1Z = ((1 * 10 : ℕ) : ℤ) • ebosEx1R1Z ∧
      ebosEx1R1PinvZ * ebosEx1R1Z * ebosEx1R1PinvZ = ((1 * 10 : ℕ) : ℤ) • ebosEx1R1PinvZ ∧
      (ebosEx1R1Z * ebosEx1R1PinvZ)ᵀ = ebosEx1R1Z * ebosEx1R1PinvZ ∧
      (ebosEx1R1PinvZ * ebosEx1R1Z)ᵀ = ebosEx1R1PinvZ * ebosEx1R1Z := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

private lemma ebosEx1R2_res_calc :
    ebosEx1R2Z * ((10 : ℤ) • (1 : Matrix (Fin 6) (Fin 6) ℤ) - ebosEx1R1PinvZ * ebosEx1R1Z) =
        (2 : ℤ) • ebosEx1R2ResZ ∧
      ebosEx1R2ResZ * ebosEx1R2ResPinvZ * ebosEx1R2ResZ = ((5 * 4 : ℕ) : ℤ) • ebosEx1R2ResZ ∧
      ebosEx1R2ResPinvZ * ebosEx1R2ResZ * ebosEx1R2ResPinvZ =
        ((5 * 4 : ℕ) : ℤ) • ebosEx1R2ResPinvZ ∧
      (ebosEx1R2ResZ * ebosEx1R2ResPinvZ)ᵀ = ebosEx1R2ResZ * ebosEx1R2ResPinvZ ∧
      (ebosEx1R2ResPinvZ * ebosEx1R2ResZ)ᵀ = ebosEx1R2ResPinvZ * ebosEx1R2ResZ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

private lemma ebosExample1R1_eq_map {R : Type*} [Ring R] :
    (ebosExample1R1 : Matrix (Fin 3) (Fin 6) R) = ebosEx1R1Z.map (Int.cast : ℤ → R) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ebosExample1R1, ebosEx1R1Z]

private lemma ebosExample1R2_eq_map {R : Type*} [Ring R] :
    (ebosExample1R2 : Matrix (Fin 3) (Fin 6) R) = ebosEx1R2Z.map (Int.cast : ℤ → R) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ebosExample1R2, ebosEx1R2Z]

variable {R : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]

/-- In Section 4.1, Example 1, `R₁ * R₂ᴴ ≠ 0` (the `(0, 0)` entry is `4 ≠ 0`),
so `(fromRows R₁ R₂).pinv ≠ fromCols R₁.pinv R₂.pinv`. -/
theorem ebosExample1_pinv_fromRows_ne_fromCols :
    (fromRows (ebosExample1R1 : Matrix (Fin 3) (Fin 6) R) ebosExample1R2).pinv ≠
      fromCols (ebosExample1R1 : Matrix (Fin 3) (Fin 6) R).pinv
        (ebosExample1R2 : Matrix (Fin 3) (Fin 6) R).pinv := by
  rw [ne_eq, pinv_fromRows_eq_fromCols_iff]
  intro hzero
  have h00 := congrFun (congrFun hzero 0) 0
  rw [ebosExample1R1_eq_map, ebosExample1R2_eq_map, intCast_conjTranspose, intCast_mul,
    Matrix.map_apply] at h00
  have hval : (ebosEx1R1Z * ebosEx1R2Zᵀ) 0 0 = 4 := by decide
  rw [hval, Int.cast_ofNat] at h00
  exact four_ne_zero h00

private lemma ebosExample1R1_pinv_map :
    (ebosExample1R1 : Matrix (Fin 3) (Fin 6) R).pinv =
      (1 / (10 : R)) • ebosEx1R1PinvZ.map (Int.cast : ℤ → R) := by
  have h := intCast_pinv (R := R) (dM := 1) (dG := 10) (by decide) (by decide)
    ebosEx1R1_mp.1 ebosEx1R1_mp.2.1 ebosEx1R1_mp.2.2.1 ebosEx1R1_mp.2.2.2
  simpa [ebosExample1R1_eq_map] using h

/-- Exact closed form for `ebosExample1R1.pinv` in Section 4.1, Example 1. -/
theorem ebosExample1R1_pinv :
    (ebosExample1R1 : Matrix (Fin 3) (Fin 6) R).pinv = Matrix.of
      ![![3 / 10, -1 / 5, 1 / 10], ![0, 0, 0], ![1 / 2, 0, -1 / 2],
       ![1 / 10, -2 / 5, -3 / 10], ![1 / 5, 1 / 5, 2 / 5], ![-1 / 10, 2 / 5, 3 / 10]] := by
  rw [ebosExample1R1_pinv_map]
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [ebosEx1R1PinvZ]

private lemma ebosExample1R2_residual_map :
    (ebosExample1R2 : Matrix (Fin 3) (Fin 6) R) *
        (1 - (ebosExample1R1 : Matrix (Fin 3) (Fin 6) R).pinv *
          (ebosExample1R1 : Matrix (Fin 3) (Fin 6) R)) =
      (1 / (5 : R)) • ebosEx1R2ResZ.map (Int.cast : ℤ → R) := by
  rw [ebosExample1R1_pinv_map, ebosExample1R1_eq_map, ebosExample1R2_eq_map, Matrix.smul_mul,
    intCast_mul]
  have hsub : (1 : Matrix (Fin 6) (Fin 6) R) -
      (1 / (10 : R)) • (ebosEx1R1PinvZ * ebosEx1R1Z).map (Int.cast : ℤ → R) =
      (1 / (10 : R)) •
        (((10 : ℤ) • (1 : Matrix (Fin 6) (Fin 6) ℤ) - ebosEx1R1PinvZ * ebosEx1R1Z).map
          (Int.cast : ℤ → R)) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply,
      smul_eq_mul]
    split_ifs <;> push_cast <;> ring
  rw [hsub, Matrix.mul_smul, intCast_mul, ebosEx1R2_res_calc.1, intCast_zsmul, smul_smul]
  congr 1; norm_num

/-- Exact closed form for the orthogonalized second block `R₂^{(1)} = R₂ * (1 - R₁.pinv * R₁)` in
Section 4.1, Example 1. -/
theorem ebosExample1R2_residual :
    (ebosExample1R2 : Matrix (Fin 3) (Fin 6) R) *
        (1 - (ebosExample1R1 : Matrix (Fin 3) (Fin 6) R).pinv *
          (ebosExample1R1 : Matrix (Fin 3) (Fin 6) R)) =
      Matrix.of
        ![![0, 0, 0, 0, 0, 0], ![2 / 5, 1, 0, -1 / 5, -2 / 5, 1 / 5], ![1, 2, 0, -1, -1, 0]] := by
  rw [ebosExample1R2_residual_map]
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [ebosEx1R2ResZ]

/-- Exact closed form for `(R₂^{(1)}).pinv` in Section 4.1, Example 1. -/
theorem ebosExample1R2_residual_pinv :
    ((ebosExample1R2 : Matrix (Fin 3) (Fin 6) R) *
        (1 - (ebosExample1R1 : Matrix (Fin 3) (Fin 6) R).pinv *
          (ebosExample1R1 : Matrix (Fin 3) (Fin 6) R))).pinv =
      Matrix.of
        ![![0, -1 / 4, 1 / 4], ![0, 5 / 4, -1 / 4], ![0, 0, 0],
         ![0, 2, -1], ![0, 1 / 4, -1 / 4], ![0, 7 / 4, -3 / 4]] := by
  have hp := intCast_pinv (R := R) (dM := 5) (dG := 4) (by decide) (by decide)
    ebosEx1R2_res_calc.2.1 ebosEx1R2_res_calc.2.2.1
    ebosEx1R2_res_calc.2.2.2.1 ebosEx1R2_res_calc.2.2.2.2
  simp only [Nat.cast_ofNat] at hp
  rw [ebosExample1R2_residual_map, hp]
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [ebosEx1R2ResPinvZ]

/-- Blockwise pseudoinverse decoupling of the row-sheared matrix `R^{(1)} = rowOrthoShear R₁ R₂ *
fromRows R₁ R₂` in Section 4.1, Example 1. -/
theorem pinv_rowOrthoShear_mul_ebosExample1 :
    (rowOrthoShear (ebosExample1R1 : Matrix (Fin 3) (Fin 6) R) ebosExample1R2 *
        fromRows (ebosExample1R1 : Matrix (Fin 3) (Fin 6) R) ebosExample1R2).pinv =
      fromCols (ebosExample1R1 : Matrix (Fin 3) (Fin 6) R).pinv
        ((ebosExample1R2 : Matrix (Fin 3) (Fin 6) R) *
          (1 - (ebosExample1R1 : Matrix (Fin 3) (Fin 6) R).pinv *
            (ebosExample1R1 : Matrix (Fin 3) (Fin 6) R))).pinv :=
  pinv_rowOrthoShear_mul_fromRows ebosExample1R1 ebosExample1R2

end Example1Theorems

/-! ### 2. Section 4.5, Flop-Count Summations and Asymptotic Ratios -/

section FlopCounts

/-- Stage-`r` floating-point operation count (Section 4.5, line 808) for reducing `C^{(r-1)}` to
`C^{(r)}` when `h` rows are divided evenly into `q` blocks of height `h / q`. -/
noncomputable def ebosStage1Flops (h : ℝ) (q : ℕ) (n : ℝ) (r : ℕ) : ℝ :=
  21 * (h / (q : ℝ)) ^ 3 + 4 * n * (h / (q : ℝ)) ^ 2 +
    2 * ((q : ℝ) - (r : ℝ)) * n ^ 2 * (h / (q : ℝ)) + n + 2 * n ^ 2 * (h / (q : ℝ))

/-- Definitional formula for `ebosStage1Flops`. -/
theorem ebosStage1Flops_def (h : ℝ) (q : ℕ) (n : ℝ) (r : ℕ) :
    ebosStage1Flops h q n r =
      21 * (h / (q : ℝ)) ^ 3 + 4 * n * (h / (q : ℝ)) ^ 2 +
        2 * ((q : ℝ) - (r : ℝ)) * n ^ 2 * (h / (q : ℝ)) + n + 2 * n ^ 2 * (h / (q : ℝ)) := rfl

/-- Total flop count `𝒩₁` to compute `C^{(q-1)}` across stages `r = 1, …, q - 1`. -/
noncomputable def ebosFlopsN1 (h : ℝ) (q : ℕ) (n : ℝ) : ℝ :=
  ∑ r ∈ Finset.Icc 1 (q - 1), ebosStage1Flops h q n r

/-- Definitional formula for `ebosFlopsN1`. -/
theorem ebosFlopsN1_def (h : ℝ) (q : ℕ) (n : ℝ) :
    ebosFlopsN1 h q n = ∑ r ∈ Finset.Icc 1 (q - 1), ebosStage1Flops h q n r := rfl

private lemma sum_Icc_sub_real :
    ∀ q : ℕ, 1 ≤ q →
      (∑ r ∈ Finset.Icc 1 (q - 1), ((q : ℝ) - (r : ℝ))) = (q : ℝ) * ((q : ℝ) - 1) / 2 := by
  intro q hq
  induction q, hq using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rcases k with _ | k
    · omega
    have hsub : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    have hk_sub : (k + 1 + 1 - 1 : ℕ) = k + 1 := by omega
    rw [hk_sub]
    have hsplit : (∑ r ∈ Finset.Icc 1 (k + 1), (((k + 1 + 1 : ℕ) : ℝ) - (r : ℝ))) =
        ∑ r ∈ Finset.Icc 1 (k + 1), ((((k + 1 : ℕ) : ℝ) - (r : ℝ)) + 1) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      push_cast; ring
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one,
      hsub, Finset.sum_insert hnot]
    simp only [Nat.cast_add, Nat.cast_one, sub_self, zero_add]
    have hprev : (∑ r ∈ Finset.Icc 1 k, (((k : ℝ) + 1) - (r : ℝ))) =
        ∑ r ∈ Finset.Icc 1 (k + 1 - 1), (((k + 1 : ℕ) : ℝ) - (r : ℝ)) := by
      simp [Nat.cast_add, Nat.cast_one]
    rw [hprev, ih]
    push_cast; ring

/-- Exact closed-form summation formula for `𝒩₁` (Section 4.5, line 810) for every `1 ≤ q`. -/
theorem ebosFlopsN1_eq (h : ℝ) {q : ℕ} (hq : 1 ≤ q) (n : ℝ) :
    ebosFlopsN1 h q n =
      (21 * h ^ 3 / (q : ℝ) ^ 3 + 4 * n * h ^ 2 / (q : ℝ) ^ 2 +
        2 * n ^ 2 * h / (q : ℝ) + n ^ 2 * h + n) * ((q : ℝ) - 1) := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [ebosFlopsN1_def]
  simp_rw [ebosStage1Flops_def]
  have hsum : (∑ r ∈ Finset.Icc 1 (q - 1), (21 * (h / (q : ℝ)) ^ 3 + 4 * n * (h / (q : ℝ)) ^ 2 +
      2 * ((q : ℝ) - (r : ℝ)) * n ^ 2 * (h / (q : ℝ)) + n + 2 * n ^ 2 * (h / (q : ℝ)))) =
      (∑ _r ∈ Finset.Icc 1 (q - 1),
        (21 * (h / (q : ℝ)) ^ 3 + 4 * n * (h / (q : ℝ)) ^ 2 + n + 2 * n ^ 2 * (h / (q : ℝ)))) +
      (2 * n ^ 2 * (h / (q : ℝ))) * ∑ r ∈ Finset.Icc 1 (q - 1), ((q : ℝ) - (r : ℝ)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ring
  rw [hsum, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, sum_Icc_sub_real q hq]
  have hq1 : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by rw [Nat.cast_sub hq, Nat.cast_one]
  rw [show q - 1 + 1 - 1 = q - 1 by omega, hq1]
  field_simp
  ring

/-- Flop count `𝒩₂` to compute `F = F_{q-1} ⋯ F₁` (Section 4.5, line 831). -/
noncomputable def ebosFlopsN2 (h : ℝ) (q : ℕ) : ℝ :=
  2 * (h / (q : ℝ)) ^ 3 * ∑ r ∈ Finset.Icc 2 (q - 1), (r : ℝ) * ((q : ℝ) - r) * ((q : ℝ) - r + 1)

/-- Definitional formula for `ebosFlopsN2`. -/
theorem ebosFlopsN2_def (h : ℝ) (q : ℕ) :
    ebosFlopsN2 h q =
      2 * (h / (q : ℝ)) ^ 3 *
        ∑ r ∈ Finset.Icc 2 (q - 1), (r : ℝ) * ((q : ℝ) - r) * ((q : ℝ) - r + 1) := rfl

private noncomputable def n2Antideriv (Q R : ℝ) : ℝ :=
  R ^ 4 / 2 - (4 * Q + 5) * R ^ 3 / 3 + (Q ^ 2 + 3 * Q + 3 / 2) * R ^ 2 -
    (Q ^ 2 + 5 * Q / 3 + 1 / 3) * R

private lemma sum_Icc_two_poly :
    ∀ q : ℕ, 1 ≤ q →
      2 * (∑ r ∈ Finset.Icc 2 (q - 1), (r : ℝ) * ((q : ℝ) - r) * ((q : ℝ) - r + 1)) =
        (q : ℝ) ^ 4 / 6 + (q : ℝ) ^ 3 / 3 - 13 * (q : ℝ) ^ 2 / 6 + 5 * (q : ℝ) / 3 := by
  intro q hq
  rcases eq_or_lt_of_le hq with rfl | hq2
  · simp; norm_num
  have htel : ∀ m : ℕ, 2 ≤ m →
      2 * (∑ r ∈ Finset.Ico 2 m, (r : ℝ) * ((q : ℝ) - r) * ((q : ℝ) - r + 1)) =
        n2Antideriv (q : ℝ) (m : ℝ) - n2Antideriv (q : ℝ) 2 := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [Finset.sum_Ico_succ_top hk, mul_add, ih]
      simp only [n2Antideriv, Nat.cast_add, Nat.cast_one]
      ring
  have hIco : Finset.Icc 2 (q - 1) = Finset.Ico 2 q := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [hIco, htel q (by omega)]
  simp only [n2Antideriv]
  ring

/-- Exact closed-form polynomial formula for `𝒩₂` (Section 4.5, line 832) for every `1 ≤ q`. -/
theorem ebosFlopsN2_eq (h : ℝ) {q : ℕ} (hq : 1 ≤ q) :
    ebosFlopsN2 h q =
      (h / (q : ℝ)) ^ 3 *
        ((q : ℝ) ^ 4 / 6 + (q : ℝ) ^ 3 / 3 - 13 * (q : ℝ) ^ 2 / 6 + 5 * (q : ℝ) / 3) := by
  rw [ebosFlopsN2_def, mul_comm (2 : ℝ) ((h / (q : ℝ)) ^ 3), mul_assoc, sum_Icc_two_poly q hq]

/-- Flop count `𝒩₃` for the final product `Y_+ = A * [C^{(q-1)}]^pinv * F` (line 837). -/
noncomputable def ebosFlopsN3 (m n h : ℝ) : ℝ :=
  2 * m * n * h + min (2 * m * h ^ 2) (2 * n * h ^ 2)

/-- Definitional formula for `ebosFlopsN3`. -/
theorem ebosFlopsN3_def (m n h : ℝ) :
    ebosFlopsN3 m n h = 2 * m * n * h + min (2 * m * h ^ 2) (2 * n * h ^ 2) := rfl

/-- Total EBOS flop count `𝒩 = 𝒩₁ + 𝒩₂ + 𝒩₃` (Section 4.5, line 840). -/
noncomputable def ebosTotalFlops (m n h : ℝ) (q : ℕ) : ℝ :=
  ebosFlopsN1 h q n + ebosFlopsN2 h q + ebosFlopsN3 m n h

/-- Definitional formula for `ebosTotalFlops`. -/
theorem ebosTotalFlops_def (m n h : ℝ) (q : ℕ) :
    ebosTotalFlops m n h q = ebosFlopsN1 h q n + ebosFlopsN2 h q + ebosFlopsN3 m n h := rfl

/-- Direct-method flop count `ℱ = 21 h³ + 4 n h² + 2 m n h` (Section 4.5, line 842). -/
def directFlops (m n h : ℝ) : ℝ :=
  21 * h ^ 3 + 4 * n * h ^ 2 + 2 * m * n * h

/-- Definitional formula for `directFlops`. -/
theorem directFlops_def (m n h : ℝ) :
    directFlops m n h = 21 * h ^ 3 + 4 * n * h ^ 2 + 2 * m * n * h := rfl

/-- Exact leading-`n³` decomposition of `𝒩₁` when `h = ε * n` for any `1 ≤ q`. -/
theorem ebosFlopsN1_leading (ε n : ℝ) {q : ℕ} (hq : 1 ≤ q) :
    ebosFlopsN1 (ε * n) q n =
      (21 * ε ^ 3 / (q : ℝ) ^ 3 + 4 * ε ^ 2 / (q : ℝ) ^ 2 + 2 * ε / (q : ℝ) + ε) *
        ((q : ℝ) - 1) * n ^ 3 + ((q : ℝ) - 1) * n := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [ebosFlopsN1_eq (ε * n) hq n]
  field_simp

/-- Exact leading-`n³` decomposition of `𝒩₂` when `h = ε * n` for any `1 ≤ q`. -/
theorem ebosFlopsN2_leading (ε n : ℝ) {q : ℕ} (hq : 1 ≤ q) :
    ebosFlopsN2 (ε * n) q =
      ε ^ 3 * ((q : ℝ) / 6 + 1 / 3 - 13 / (6 * (q : ℝ)) + 5 / (3 * (q : ℝ) ^ 2)) * n ^ 3 := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [ebosFlopsN2_eq (ε * n) hq]
  field_simp

/-- Exact leading-`n³` decomposition of `𝒩₃` when `m = n` and `h = ε * n`. -/
theorem ebosFlopsN3_leading (ε n : ℝ) :
    ebosFlopsN3 n n (ε * n) = (2 * ε + 2 * ε ^ 2) * n ^ 3 := by
  rw [ebosFlopsN3_def]
  simp only [min_self]
  ring

/-- Exact leading-`n³` decomposition of the direct method `ℱ` when `m = n` and `h = ε * n`. -/
theorem directFlops_leading (ε n : ℝ) :
    directFlops n n (ε * n) = (21 * ε ^ 3 + 4 * ε ^ 2 + 2 * ε) * n ^ 3 := by
  rw [directFlops_def]
  ring

/-- Strict flop reduction for `ε = 1` (`m = n = h`) and `q ∈ {2, 3, 5}` for all `n ≥ 2`. -/
theorem ebosTotalFlops_lt_directFlops {n : ℝ} (hn : 2 ≤ n) {q : ℕ}
    (hq : q ∈ ({2, 3, 5} : Finset ℕ)) :
    ebosTotalFlops n n n q < directFlops n n n := by
  have h1n : (1 : ℝ) * n = n := one_mul n
  have hN3 : ebosFlopsN3 n n n = 4 * n ^ 3 := by
    have h := ebosFlopsN3_leading 1 n
    rw [h1n] at h; linarith
  have hF : directFlops n n n = 27 * n ^ 3 := by
    have h := directFlops_leading 1 n
    rw [h1n] at h; linarith
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl
  · have h1 := ebosFlopsN1_leading 1 n (q := 2) (by omega)
    have h2 := ebosFlopsN2_leading 1 n (q := 2) (by omega)
    rw [h1n] at h1 h2
    rw [ebosTotalFlops_def, h1, h2, hN3, hF]
    norm_num; nlinarith [sq_nonneg n]
  · have h1 := ebosFlopsN1_leading 1 n (q := 3) (by omega)
    have h2 := ebosFlopsN2_leading 1 n (q := 3) (by omega)
    rw [h1n] at h1 h2
    rw [ebosTotalFlops_def, h1, h2, hN3, hF]
    norm_num; nlinarith [sq_nonneg n]
  · have h1 := ebosFlopsN1_leading 1 n (q := 5) (by omega)
    have h2 := ebosFlopsN2_leading 1 n (q := 5) (by omega)
    rw [h1n] at h1 h2
    rw [ebosTotalFlops_def, h1, h2, hN3, hF]
    norm_num; nlinarith [sq_nonneg n]

/-- Witness matching Table 1 (`ε = 1 / 4`, `q = 2`): for small `h = n / 4` (`0 < n`), EBOS uses
strictly more flops than the direct method (`1.2285... n³ + n > 1.0781... n³`). -/
theorem directFlops_lt_ebosTotalFlops_quarter {n : ℝ} (hn : 0 < n) :
    directFlops n n (n / 4) < ebosTotalFlops n n (n / 4) 2 := by
  have hq : (1 : ℕ) ≤ 2 := by omega
  have hdiv : n / 4 = (1 / 4 : ℝ) * n := by ring
  rw [ebosTotalFlops_def, hdiv, ebosFlopsN1_leading (1 / 4) n hq,
    ebosFlopsN2_leading (1 / 4) n hq, ebosFlopsN3_leading (1 / 4) n,
    directFlops_leading (1 / 4) n]
  norm_num
  have hn3 : 0 < n ^ 3 := pow_pos hn 3
  nlinarith

/-- For `q ≥ 3` and `ε > 0`, omitting the `(q - 1)` factor from the leading `n³` coefficient of
`ebosFlopsN1 (ε * n) q n` strictly undercounts the true coefficient by `(q - 2) * (...) > 0`. -/
theorem ebosFlopsN1_leading_undercount {ε : ℝ} (hε : 0 < ε) {q : ℕ} (hq : 3 ≤ q) :
    21 * ε ^ 3 / (q : ℝ) ^ 3 + 4 * ε ^ 2 / (q : ℝ) ^ 2 + 2 * ε / (q : ℝ) + ε <
      (21 * ε ^ 3 / (q : ℝ) ^ 3 + 4 * ε ^ 2 / (q : ℝ) ^ 2 + 2 * ε / (q : ℝ) + ε) *
        ((q : ℝ) - 1) := by
  have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hcoeff : 0 < 21 * ε ^ 3 / (q : ℝ) ^ 3 + 4 * ε ^ 2 / (q : ℝ) ^ 2 + 2 * ε / (q : ℝ) + ε := by
    positivity
  have hq2 : 1 < (q : ℝ) - 1 := by linarith
  exact lt_mul_of_one_lt_right hcoeff hq2

/-- In Table 1 (`\label{tab1}`, `q = 2`, `ε = 1`), `ebosFlopsN2 h 2 = 0` (empty sum over
`r ∈ Icc 2 1`), whereas replacing `(q : ℝ) / 6` by `(q : ℝ)` in `ebosFlopsN2_leading` gives
`(5 / 3) * h ^ 3 ≠ 0` whenever `h ≠ 0`. -/
theorem ebosFlopsN2_table1_discrepancy {h : ℝ} (hh : h ≠ 0) :
    ebosFlopsN2 h 2 = 0 ∧
      ((2 : ℝ) + 1 / 3 - 13 / (6 * (2 : ℝ)) + 5 / (3 * (2 : ℝ) ^ 2)) * h ^ 3 ≠ 0 := by
  refine ⟨by simp [ebosFlopsN2_def], ?_⟩
  have hcoeff : ((2 : ℝ) + 1 / 3 - 13 / (6 * (2 : ℝ)) + 5 / (3 * (2 : ℝ) ^ 2)) = 5 / 3 := by
    norm_num
  rw [hcoeff]
  exact mul_ne_zero (by norm_num) (pow_ne_zero 3 hh)

end FlopCounts


/-! ### 3. Section 4.5, Example 3 -/

section Example3PrivZ

private def ebosEx3AZ : Matrix (Fin 12) (Fin 8) ℤ := Matrix.of
  ![![1, 1, 1, 1, 1, 1, 1, 1], ![1, 0, 1, 0, 1, 0, 0, 0], ![0, 1, 1, 1, 0, 1, 1, 1],
   ![1, 0, 0, 0, 1, 1, 0, 1], ![1, 0, 1, 0, 1, 1, 0, 0], ![0, 1, 0, 0, 0, 1, 0, 1],
   ![0, 1, 1, 1, 0, 1, 1, 0], ![1, 1, 0, 1, 0, 0, 0, 0], ![1, 1, 0, 0, 1, 0, 0, 1],
   ![1, 0, 0, 0, 0, 0, 1, 1], ![0, 1, 0, 0, 1, 1, 1, 1], ![1, 1, 1, 1, 0, 0, 1, 0]]

private def ebosEx3B1Z : Matrix (Fin 12) (Fin 2) ℤ := Matrix.of
  ![![1, 1], ![0, 1], ![0, 1], ![0, 0], ![0, 0], ![1, 1], ![0, 0], ![1, 1], ![0, 1], ![1, 1],
   ![0, 0], ![1, 0]]

private def ebosEx3B2Z : Matrix (Fin 12) (Fin 4) ℤ := Matrix.of
  ![![0, 0, 0, 0], ![1, 0, 0, 1], ![0, 0, 1, 0], ![1, 0, 0, 0], ![1, 1, 0, 1], ![1, 1, 0, 0],
   ![0, 1, 0, 0], ![0, 0, 0, 0], ![0, 1, 1, 0], ![1, 1, 1, 0], ![0, 0, 0, 1], ![1, 1, 0, 1]]

private def ebosEx3BZ : Matrix (Fin 12) (Fin 6) ℤ := Matrix.of
  ![![1, 1, 0, 0, 0, 0], ![0, 1, 1, 0, 0, 1], ![0, 1, 0, 0, 1, 0], ![0, 0, 1, 0, 0, 0],
   ![0, 0, 1, 1, 0, 1], ![1, 1, 1, 1, 0, 0], ![0, 0, 0, 1, 0, 0], ![1, 1, 0, 0, 0, 0],
   ![0, 1, 0, 1, 1, 0], ![1, 1, 1, 1, 1, 0], ![0, 0, 0, 0, 0, 1], ![1, 0, 1, 1, 0, 1]]

private def ebosEx3CZ : Matrix (Fin 7) (Fin 8) ℤ := Matrix.of
  ![![1, 0, 1, 0, 1, 1, 0, 0], ![0, 1, 0, 1, 1, 0, 0, 0], ![0, 1, 1, 1, 1, 1, 0, 0],
   ![0, 1, 0, 0, 1, 1, 0, 0], ![1, 0, 0, 0, 1, 1, 1, 1], ![0, 1, 1, 0, 0, 1, 0, 0],
   ![0, 0, 1, 0, 1, 1, 0, 0]]

private def ebosEx3F1Z : Matrix (Fin 7) (Fin 7) ℤ := Matrix.of
  ![![11, 0, 0, 0, 0, 0, 0], ![0, 11, 0, 0, 0, 0, 0], ![-6, -9, 11, 0, 0, 0, 0],
   ![-4, -6, 0, 11, 0, 0, 0], ![-8, -1, 0, 0, 11, 0, 0], ![-5, -2, 0, 0, 0, 11, 0],
   ![-8, -1, 0, 0, 0, 0, 11]]

private def ebosEx3C1Z : Matrix (Fin 7) (Fin 8) ℤ := Matrix.of
  ![![11, 0, 11, 0, 11, 11, 0, 0], ![0, 11, 0, 11, 11, 0, 0, 0], ![-6, 2, 5, 2, -4, 5, 0, 0],
   ![-4, 5, -4, -6, 1, 7, 0, 0], ![3, -1, -8, -1, 2, 3, 11, 11], ![-5, 9, 6, -2, -7, 6, 0, 0],
   ![-8, -1, 3, -1, 2, 3, 0, 0]]

private def ebosEx3F2Z : Matrix (Fin 7) (Fin 7) ℤ := Matrix.of
  ![![25, 0, 0, 0, 0, 0, 0], ![0, 25, 0, 0, 0, 0, 0], ![0, 0, 25, 0, 0, 0, 0],
   ![0, 0, 0, 25, 0, 0, 0], ![0, 0, 0, 0, 25, 0, 0], ![0, 0, -26, -10, 2, 25, 0],
   ![0, 0, -13, -5, 1, 0, 25]]

private def ebosEx3C2Z : Matrix (Fin 7) (Fin 8) ℤ := Matrix.of
  ![![275, 0, 275, 0, 275, 275, 0, 0], ![0, 275, 0, 275, 275, 0, 0, 0],
   ![-150, 50, 125, 50, -100, 125, 0, 0], ![-100, 125, -100, -150, 25, 175, 0, 0],
   ![75, -25, -200, -25, 50, 75, 275, 275], ![77, 121, 44, -44, -77, -44, 22, 22],
   ![-99, -77, 22, -22, 99, -22, 11, 11]]

private def ebosEx3YPlusZ : Matrix (Fin 12) (Fin 7) ℤ := Matrix.of
  ![![0, 2, 0, -2, 2, 2, 0], ![2, 4, -4, -2, 0, 2, 2], ![-2, 0, 2, -2, 2, 2, 0],
   ![1, -1, 1, 1, 1, -1, -1], ![2, 0, 0, 0, 0, 0, 0], ![-1, -1, 1, 1, 1, 1, -1],
   ![-1, -1, 3, -1, 1, 1, -1], ![2, 0, 2, 0, 0, 0, -4], ![1, 5, -5, -1, 1, 3, 1],
   ![0, 2, -2, -2, 2, 2, 0], ![-2, 2, -2, 0, 2, 2, 2], ![1, 3, -1, -3, 1, 3, -1]]

private def ebosEx3E1Z : Matrix (Fin 6) (Fin 6) ℤ := Matrix.of
  ![![19, 0, -9, -9, 5, -3], ![0, 19, -3, -3, -11, -1], ![0, 0, 19, 0, 0, 0],
   ![0, 0, 0, 19, 0, 0], ![0, 0, 0, 0, 19, 0], ![0, 0, 0, 0, 0, 19]]

private def ebosEx3BOneZ : Matrix (Fin 12) (Fin 6) ℤ := Matrix.of
  ![![19, 19, -12, -12, -6, -4], ![0, 19, 16, -3, -11, 18], ![0, 19, -3, -3, 8, -1],
   ![0, 0, 19, 0, 0, 0], ![0, 0, 19, 19, 0, 19], ![19, 19, 7, 7, -6, -4], ![0, 0, 0, 19, 0, 0],
   ![19, 19, -12, -12, -6, -4], ![0, 19, -3, 16, 8, -1], ![19, 19, 7, 7, 13, -4],
   ![0, 0, 0, 0, 0, 19], ![19, 0, 10, 10, 5, 16]]

private def ebosEx3XPlusZ : Matrix (Fin 6) (Fin 7) ℤ := Matrix.of
  ![![-126, 64, 306, -355, 287, 234, -496], ![186, 298, -180, 41, -1, 198, 68],
   ![293, -335, 13, 189, -51, -363, -19], ![-8, -6, 110, 63, -17, 196, -112],
   ![-342, 536, -528, -556, 462, 454, 284], ![7, 877, -651, -491, 213, 621, 415]]

private def ebosEx3CPinvZ : Matrix (Fin 8) (Fin 7) ℤ := Matrix.of
  ![![2, 0, 0, 0, 0, 0, -2], ![0, 2, -2, 0, 0, 2, 0], ![0, 2, -2, -2, 0, 2, 2],
   ![0, -2, 4, 0, 0, -2, -2], ![0, 2, -2, 0, 0, 0, 2], ![0, -4, 4, 2, 0, -2, -2],
   ![-1, 1, -1, -1, 1, 1, 1], ![-1, 1, -1, -1, 1, 1, 1]]

private def ebosEx3BPinvZ : Matrix (Fin 6) (Fin 12) ℤ := Matrix.of
  ![![130, -215, -21, -52, -107, -45, -123, 130, -144, 165, 68, 254],
   ![110, 257, 31, -44, 7, 157, 91, 110, 122, -153, -40, -224],
   ![-96, 110, -4, 292, 40, 82, -114, -96, -118, 122, -138, -12],
   ![-32, -69, -107, -114, 119, 133, 279, -32, 172, -65, -46, -4],
   ![-100, -176, 260, 40, -64, -258, -198, -100, 62, 312, 94, 146],
   ![28, 100, 54, -138, 94, -156, -46, 28, 8, -62, 278, 162]]

private def ebosEx3C2PinvZ : Matrix (Fin 8) (Fin 7) ℤ := Matrix.of
  ![![150, -50, -286, -110, 22, 0, -550], ![-50, 200, 22, 220, -44, 550, 0],
   ![150, -50, 308, -220, -66, 550, 550], ![-50, 200, 242, -330, 66, -550, -550],
   ![100, 150, -264, 110, -22, 0, 550], ![150, -50, 242, 220, 66, -550, -550],
   ![0, 0, 154, -110, 242, 275, 275], ![0, 0, 154, -110, 242, 275, 275]]

private def ebosEx3BOnePinvZ : Matrix (Fin 6) (Fin 12) ℤ := Matrix.of
  ![![1902, -2536, -2536, 0, 0, 1902, 0, 1902, -2536, 1902, 0, 4438],
   ![634, 3170, 3170, 0, 0, 634, 0, 634, 3170, 634, 0, -2536],
   ![-1824, 2090, -76, 5548, 760, 1558, -2166, -1824, -2242, 2318, -2622, -228],
   ![-608, -1311, -2033, -2166, 2261, 2527, 5301, -608, 3268, -1235, -874, -76],
   ![-1900, -3344, 4940, 760, -1216, -4902, -3762, -1900, 1178, 5928, 1786, 2774],
   ![532, 1900, 1026, -2622, 1786, -2964, -874, 532, 152, -1178, 5282, 3078]]

private lemma ebosEx3_Z_checks_part1 :
    ebosEx3F1Z * ebosEx3CZ = ebosEx3C1Z ∧
      ebosEx3F2Z * ebosEx3C1Z = ebosEx3C2Z ∧
      ebosEx3C2Z * ebosEx3C2PinvZ * ebosEx3C2Z = ((275 * 550 : ℕ) : ℤ) • ebosEx3C2Z ∧
      ebosEx3C2PinvZ * ebosEx3C2Z * ebosEx3C2PinvZ = ((275 * 550 : ℕ) : ℤ) • ebosEx3C2PinvZ ∧
      (ebosEx3C2Z * ebosEx3C2PinvZ)ᵀ = ebosEx3C2Z * ebosEx3C2PinvZ ∧
      (ebosEx3C2PinvZ * ebosEx3C2Z)ᵀ = ebosEx3C2PinvZ * ebosEx3C2Z := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private lemma ebosEx3_Z_checks_part2 :
    (2 : ℤ) • (ebosEx3AZ * ebosEx3C2PinvZ * (ebosEx3F2Z * ebosEx3F1Z)) =
        (151250 : ℤ) • ebosEx3YPlusZ ∧
      ebosEx3YPlusZ * ebosEx3CZ * ebosEx3CZᵀ = (2 : ℤ) • (ebosEx3AZ * ebosEx3CZᵀ) ∧
      ebosEx3BZ * ebosEx3E1Z = ebosEx3BOneZ ∧
      ebosEx3BOneZ * ebosEx3BOnePinvZ * ebosEx3BOneZ = ((19 * 12046 : ℕ) : ℤ) • ebosEx3BOneZ ∧
      ebosEx3BOnePinvZ * ebosEx3BOneZ * ebosEx3BOnePinvZ =
        ((19 * 12046 : ℕ) : ℤ) • ebosEx3BOnePinvZ ∧
      (ebosEx3BOneZ * ebosEx3BOnePinvZ)ᵀ = ebosEx3BOneZ * ebosEx3BOnePinvZ ∧
      (ebosEx3BOnePinvZ * ebosEx3BOneZ)ᵀ = ebosEx3BOnePinvZ * ebosEx3BOneZ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private lemma ebosEx3_Z_checks_part3 :
    ebosEx3E1Z * ebosEx3BOnePinvZ * ebosEx3YPlusZ = (722 : ℤ) • ebosEx3XPlusZ ∧
      ebosEx3BZᵀ * ebosEx3BZ * ebosEx3XPlusZ = (317 : ℤ) • (ebosEx3BZᵀ * ebosEx3YPlusZ) ∧
      ebosEx3BZᵀ * ebosEx3BZ * ebosEx3XPlusZ * ebosEx3CZ * ebosEx3CZᵀ =
        (634 : ℤ) • (ebosEx3BZᵀ * ebosEx3AZ * ebosEx3CZᵀ) ∧
      (2 : ℤ) • (ebosEx3BZ * ebosEx3XPlusZ * ebosEx3CZ) =
        ebosEx3BZ * ebosEx3BPinvZ * ebosEx3AZ * ebosEx3CPinvZ * ebosEx3CZ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

private lemma ebosEx3_Z_mp_BC :
    ebosEx3CZ * ebosEx3CPinvZ * ebosEx3CZ = ((1 * 2 : ℕ) : ℤ) • ebosEx3CZ ∧
      ebosEx3CPinvZ * ebosEx3CZ * ebosEx3CPinvZ = ((1 * 2 : ℕ) : ℤ) • ebosEx3CPinvZ ∧
      (ebosEx3CZ * ebosEx3CPinvZ)ᵀ = ebosEx3CZ * ebosEx3CPinvZ ∧
      (ebosEx3CPinvZ * ebosEx3CZ)ᵀ = ebosEx3CPinvZ * ebosEx3CZ ∧
      ebosEx3BZ * ebosEx3BPinvZ * ebosEx3BZ = ((1 * 634 : ℕ) : ℤ) • ebosEx3BZ ∧
      ebosEx3BPinvZ * ebosEx3BZ * ebosEx3BPinvZ = ((1 * 634 : ℕ) : ℤ) • ebosEx3BPinvZ ∧
      (ebosEx3BZ * ebosEx3BPinvZ)ᵀ = ebosEx3BZ * ebosEx3BPinvZ ∧
      (ebosEx3BPinvZ * ebosEx3BZ)ᵀ = ebosEx3BPinvZ * ebosEx3BZ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

end Example3PrivZ

section Example3RingDefs

variable {R : Type*} [Ring R]

/-- Observed `12 × 8` matrix `A` in Section 4.5, Example 3. -/
def ebosEx3A : Matrix (Fin 12) (Fin 8) R :=
  Matrix.of ![![1, 1, 1, 1, 1, 1, 1, 1], ![1, 0, 1, 0, 1, 0, 0, 0], ![0, 1, 1, 1, 0, 1, 1, 1],
   ![1, 0, 0, 0, 1, 1, 0, 1], ![1, 0, 1, 0, 1, 1, 0, 0], ![0, 1, 0, 0, 0, 1, 0, 1],
   ![0, 1, 1, 1, 0, 1, 1, 0], ![1, 1, 0, 1, 0, 0, 0, 0], ![1, 1, 0, 0, 1, 0, 0, 1],
   ![1, 0, 0, 0, 0, 0, 1, 1], ![0, 1, 0, 0, 1, 1, 1, 1], ![1, 1, 1, 1, 0, 0, 1, 0]]

/-- Definitional formula for `ebosEx3A`. -/
theorem ebosEx3A_def :
    (ebosEx3A : Matrix (Fin 12) (Fin 8) R) =
    Matrix.of ![![1, 1, 1, 1, 1, 1, 1, 1], ![1, 0, 1, 0, 1, 0, 0, 0], ![0, 1, 1, 1, 0, 1, 1, 1],
     ![1, 0, 0, 0, 1, 1, 0, 1], ![1, 0, 1, 0, 1, 1, 0, 0], ![0, 1, 0, 0, 0, 1, 0, 1],
     ![0, 1, 1, 1, 0, 1, 1, 0], ![1, 1, 0, 1, 0, 0, 0, 0], ![1, 1, 0, 0, 1, 0, 0, 1],
     ![1, 0, 0, 0, 0, 0, 1, 1], ![0, 1, 0, 0, 1, 1, 1, 1], ![1, 1, 1, 1, 0, 0, 1, 0]] := rfl

private lemma ebosEx3A_eq_map :
    (ebosEx3A : Matrix (Fin 12) (Fin 8) R) = ebosEx3AZ.map (Int.cast : ℤ → R) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ebosEx3A, ebosEx3AZ]

/-- First `12 × 2` column block `B₁` of `B` in Section 4.5, Example 3. -/
def ebosEx3B1 : Matrix (Fin 12) (Fin 2) R :=
  Matrix.of ![![1, 1], ![0, 1], ![0, 1], ![0, 0], ![0, 0], ![1, 1], ![0, 0], ![1, 1], ![0, 1],
   ![1, 1], ![0, 0], ![1, 0]]

/-- Definitional formula for `ebosEx3B1`. -/
theorem ebosEx3B1_def :
    (ebosEx3B1 : Matrix (Fin 12) (Fin 2) R) =
    Matrix.of ![![1, 1], ![0, 1], ![0, 1], ![0, 0], ![0, 0], ![1, 1], ![0, 0], ![1, 1], ![0, 1],
     ![1, 1], ![0, 0], ![1, 0]] := rfl

private lemma ebosEx3B1_eq_map :
    (ebosEx3B1 : Matrix (Fin 12) (Fin 2) R) = ebosEx3B1Z.map (Int.cast : ℤ → R) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ebosEx3B1, ebosEx3B1Z]

/-- Second `12 × 4` column block `B₂` of `B` in Section 4.5, Example 3. -/
def ebosEx3B2 : Matrix (Fin 12) (Fin 4) R :=
  Matrix.of ![![0, 0, 0, 0], ![1, 0, 0, 1], ![0, 0, 1, 0], ![1, 0, 0, 0], ![1, 1, 0, 1],
   ![1, 1, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 0], ![0, 1, 1, 0], ![1, 1, 1, 0], ![0, 0, 0, 1],
   ![1, 1, 0, 1]]

/-- Definitional formula for `ebosEx3B2`. -/
theorem ebosEx3B2_def :
    (ebosEx3B2 : Matrix (Fin 12) (Fin 4) R) =
    Matrix.of ![![0, 0, 0, 0], ![1, 0, 0, 1], ![0, 0, 1, 0], ![1, 0, 0, 0], ![1, 1, 0, 1],
     ![1, 1, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 0], ![0, 1, 1, 0], ![1, 1, 1, 0], ![0, 0, 0, 1],
     ![1, 1, 0, 1]] := rfl

private lemma ebosEx3B2_eq_map :
    (ebosEx3B2 : Matrix (Fin 12) (Fin 4) R) = ebosEx3B2Z.map (Int.cast : ℤ → R) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ebosEx3B2, ebosEx3B2Z]

/-- Combined `12 × 6` left-factor matrix `B = [B₁ | B₂]` in Section 4.5, Example 3. -/
def ebosEx3B : Matrix (Fin 12) (Fin 6) R :=
  Matrix.of ![![1, 1, 0, 0, 0, 0], ![0, 1, 1, 0, 0, 1], ![0, 1, 0, 0, 1, 0], ![0, 0, 1, 0, 0, 0],
   ![0, 0, 1, 1, 0, 1], ![1, 1, 1, 1, 0, 0], ![0, 0, 0, 1, 0, 0], ![1, 1, 0, 0, 0, 0],
   ![0, 1, 0, 1, 1, 0], ![1, 1, 1, 1, 1, 0], ![0, 0, 0, 0, 0, 1], ![1, 0, 1, 1, 0, 1]]

/-- Definitional formula for `ebosEx3B`. -/
theorem ebosEx3B_def :
    (ebosEx3B : Matrix (Fin 12) (Fin 6) R) =
    Matrix.of ![![1, 1, 0, 0, 0, 0], ![0, 1, 1, 0, 0, 1], ![0, 1, 0, 0, 1, 0],
     ![0, 0, 1, 0, 0, 0], ![0, 0, 1, 1, 0, 1], ![1, 1, 1, 1, 0, 0], ![0, 0, 0, 1, 0, 0],
     ![1, 1, 0, 0, 0, 0], ![0, 1, 0, 1, 1, 0], ![1, 1, 1, 1, 1, 0], ![0, 0, 0, 0, 0, 1],
     ![1, 0, 1, 1, 0, 1]] := rfl

private lemma ebosEx3B_eq_map :
    (ebosEx3B : Matrix (Fin 12) (Fin 6) R) = ebosEx3BZ.map (Int.cast : ℤ → R) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ebosEx3B, ebosEx3BZ]

/-- Combined `7 × 8` right-factor matrix `C` in Section 4.5, Example 3. -/
def ebosEx3C : Matrix (Fin 7) (Fin 8) R :=
  Matrix.of ![![1, 0, 1, 0, 1, 1, 0, 0], ![0, 1, 0, 1, 1, 0, 0, 0], ![0, 1, 1, 1, 1, 1, 0, 0],
   ![0, 1, 0, 0, 1, 1, 0, 0], ![1, 0, 0, 0, 1, 1, 1, 1], ![0, 1, 1, 0, 0, 1, 0, 0],
   ![0, 0, 1, 0, 1, 1, 0, 0]]

/-- Definitional formula for `ebosEx3C`. -/
theorem ebosEx3C_def :
    (ebosEx3C : Matrix (Fin 7) (Fin 8) R) =
    Matrix.of ![![1, 0, 1, 0, 1, 1, 0, 0], ![0, 1, 0, 1, 1, 0, 0, 0], ![0, 1, 1, 1, 1, 1, 0, 0],
     ![0, 1, 0, 0, 1, 1, 0, 0], ![1, 0, 0, 0, 1, 1, 1, 1], ![0, 1, 1, 0, 0, 1, 0, 0],
     ![0, 0, 1, 0, 1, 1, 0, 0]] := rfl

private lemma ebosEx3C_eq_map :
    (ebosEx3C : Matrix (Fin 7) (Fin 8) R) = ebosEx3CZ.map (Int.cast : ℤ → R) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ebosEx3C, ebosEx3CZ]

end Example3RingDefs

section Example3FieldDefs

variable {R : Type*} [DivisionRing R]

/-- First `7 × 7` elementary row shear `F₁` in Section 4.5, Example 3. -/
def ebosEx3F1 : Matrix (Fin 7) (Fin 7) R :=
  Matrix.of ![![1, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0], ![-6 / 11, -9 / 11, 1, 0, 0, 0, 0],
   ![-4 / 11, -6 / 11, 0, 1, 0, 0, 0], ![-8 / 11, -1 / 11, 0, 0, 1, 0, 0],
   ![-5 / 11, -2 / 11, 0, 0, 0, 1, 0], ![-8 / 11, -1 / 11, 0, 0, 0, 0, 1]]

/-- Definitional formula for `ebosEx3F1`. -/
theorem ebosEx3F1_def :
    (ebosEx3F1 : Matrix (Fin 7) (Fin 7) R) =
    Matrix.of ![![1, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0],
     ![-6 / 11, -9 / 11, 1, 0, 0, 0, 0], ![-4 / 11, -6 / 11, 0, 1, 0, 0, 0],
     ![-8 / 11, -1 / 11, 0, 0, 1, 0, 0], ![-5 / 11, -2 / 11, 0, 0, 0, 1, 0],
     ![-8 / 11, -1 / 11, 0, 0, 0, 0, 1]] := rfl

/-- Exact first-stage matrix `C^{(1)} = F₁ C` in Section 4.5, Example 3 (correcting the
`(2, 0)` entry `-5 / 11` on line 1000 to `-6 / 11`). -/
def ebosEx3C1 : Matrix (Fin 7) (Fin 8) R :=
  Matrix.of ![![1, 0, 1, 0, 1, 1, 0, 0], ![0, 1, 0, 1, 1, 0, 0, 0],
   ![-6 / 11, 2 / 11, 5 / 11, 2 / 11, -4 / 11, 5 / 11, 0, 0],
   ![-4 / 11, 5 / 11, -4 / 11, -6 / 11, 1 / 11, 7 / 11, 0, 0],
   ![3 / 11, -1 / 11, -8 / 11, -1 / 11, 2 / 11, 3 / 11, 1, 1],
   ![-5 / 11, 9 / 11, 6 / 11, -2 / 11, -7 / 11, 6 / 11, 0, 0],
   ![-8 / 11, -1 / 11, 3 / 11, -1 / 11, 2 / 11, 3 / 11, 0, 0]]

/-- Definitional formula for `ebosEx3C1`. -/
theorem ebosEx3C1_def :
    (ebosEx3C1 : Matrix (Fin 7) (Fin 8) R) =
    Matrix.of ![![1, 0, 1, 0, 1, 1, 0, 0], ![0, 1, 0, 1, 1, 0, 0, 0],
     ![-6 / 11, 2 / 11, 5 / 11, 2 / 11, -4 / 11, 5 / 11, 0, 0],
     ![-4 / 11, 5 / 11, -4 / 11, -6 / 11, 1 / 11, 7 / 11, 0, 0],
     ![3 / 11, -1 / 11, -8 / 11, -1 / 11, 2 / 11, 3 / 11, 1, 1],
     ![-5 / 11, 9 / 11, 6 / 11, -2 / 11, -7 / 11, 6 / 11, 0, 0],
     ![-8 / 11, -1 / 11, 3 / 11, -1 / 11, 2 / 11, 3 / 11, 0, 0]] := rfl

/-- Second `7 × 7` elementary row shear `F₂` in Section 4.5, Example 3. -/
def ebosEx3F2 : Matrix (Fin 7) (Fin 7) R :=
  Matrix.of ![![1, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0],
   ![0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0], ![0, 0, -26 / 25, -2 / 5, 2 / 25, 1, 0],
   ![0, 0, -13 / 25, -1 / 5, 1 / 25, 0, 1]]

/-- Definitional formula for `ebosEx3F2`. -/
theorem ebosEx3F2_def :
    (ebosEx3F2 : Matrix (Fin 7) (Fin 7) R) =
    Matrix.of ![![1, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0],
     ![0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0], ![0, 0, -26 / 25, -2 / 5, 2 / 25, 1, 0],
     ![0, 0, -13 / 25, -1 / 5, 1 / 25, 0, 1]] := rfl

/-- Final row-orthogonalized `7 × 8` matrix `C^{(2)} = F₂ C^{(1)}` in Section 4.5, Example 3. -/
def ebosEx3C2 : Matrix (Fin 7) (Fin 8) R :=
  Matrix.of ![![1, 0, 1, 0, 1, 1, 0, 0], ![0, 1, 0, 1, 1, 0, 0, 0],
   ![-6 / 11, 2 / 11, 5 / 11, 2 / 11, -4 / 11, 5 / 11, 0, 0],
   ![-4 / 11, 5 / 11, -4 / 11, -6 / 11, 1 / 11, 7 / 11, 0, 0],
   ![3 / 11, -1 / 11, -8 / 11, -1 / 11, 2 / 11, 3 / 11, 1, 1],
   ![7 / 25, 11 / 25, 4 / 25, -4 / 25, -7 / 25, -4 / 25, 2 / 25, 2 / 25],
   ![-9 / 25, -7 / 25, 2 / 25, -2 / 25, 9 / 25, -2 / 25, 1 / 25, 1 / 25]]

/-- Definitional formula for `ebosEx3C2`. -/
theorem ebosEx3C2_def :
    (ebosEx3C2 : Matrix (Fin 7) (Fin 8) R) =
    Matrix.of ![![1, 0, 1, 0, 1, 1, 0, 0], ![0, 1, 0, 1, 1, 0, 0, 0],
     ![-6 / 11, 2 / 11, 5 / 11, 2 / 11, -4 / 11, 5 / 11, 0, 0],
     ![-4 / 11, 5 / 11, -4 / 11, -6 / 11, 1 / 11, 7 / 11, 0, 0],
     ![3 / 11, -1 / 11, -8 / 11, -1 / 11, 2 / 11, 3 / 11, 1, 1],
     ![7 / 25, 11 / 25, 4 / 25, -4 / 25, -7 / 25, -4 / 25, 2 / 25, 2 / 25],
     ![-9 / 25, -7 / 25, 2 / 25, -2 / 25, 9 / 25, -2 / 25, 1 / 25, 1 / 25]] := rfl

/-- Exact `12 × 7` EBOS intermediate solution `Y_+` in Section 4.5, Example 3. -/
def ebosEx3YPlus : Matrix (Fin 12) (Fin 7) R :=
  Matrix.of ![![0, 1, 0, -1, 1, 1, 0], ![1, 2, -2, -1, 0, 1, 1], ![-1, 0, 1, -1, 1, 1, 0],
   ![1 / 2, -1 / 2, 1 / 2, 1 / 2, 1 / 2, -1 / 2, -1 / 2], ![1, 0, 0, 0, 0, 0, 0],
   ![-1 / 2, -1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 2, -1 / 2],
   ![-1 / 2, -1 / 2, 3 / 2, -1 / 2, 1 / 2, 1 / 2, -1 / 2], ![1, 0, 1, 0, 0, 0, -2],
   ![1 / 2, 5 / 2, -5 / 2, -1 / 2, 1 / 2, 3 / 2, 1 / 2], ![0, 1, -1, -1, 1, 1, 0],
   ![-1, 1, -1, 0, 1, 1, 1], ![1 / 2, 3 / 2, -1 / 2, -3 / 2, 1 / 2, 3 / 2, -1 / 2]]

/-- Definitional formula for `ebosEx3YPlus`. -/
theorem ebosEx3YPlus_def :
    (ebosEx3YPlus : Matrix (Fin 12) (Fin 7) R) =
    Matrix.of ![![0, 1, 0, -1, 1, 1, 0], ![1, 2, -2, -1, 0, 1, 1], ![-1, 0, 1, -1, 1, 1, 0],
     ![1 / 2, -1 / 2, 1 / 2, 1 / 2, 1 / 2, -1 / 2, -1 / 2], ![1, 0, 0, 0, 0, 0, 0],
     ![-1 / 2, -1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 2, -1 / 2],
     ![-1 / 2, -1 / 2, 3 / 2, -1 / 2, 1 / 2, 1 / 2, -1 / 2], ![1, 0, 1, 0, 0, 0, -2],
     ![1 / 2, 5 / 2, -5 / 2, -1 / 2, 1 / 2, 3 / 2, 1 / 2], ![0, 1, -1, -1, 1, 1, 0],
     ![-1, 1, -1, 0, 1, 1, 1], ![1 / 2, 3 / 2, -1 / 2, -3 / 2, 1 / 2, 3 / 2, -1 / 2]] := rfl

/-- Elementary `6 × 6` column shear `E₁` in Section 4.5, Example 3 (exact rational entries over
denominator `19`). -/
def ebosEx3E1 : Matrix (Fin 6) (Fin 6) R :=
  Matrix.of ![![1, 0, -9 / 19, -9 / 19, 5 / 19, -3 / 19],
   ![0, 1, -3 / 19, -3 / 19, -11 / 19, -1 / 19], ![0, 0, 1, 0, 0, 0], ![0, 0, 0, 1, 0, 0],
   ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1]]

/-- Definitional formula for `ebosEx3E1`. -/
theorem ebosEx3E1_def :
    (ebosEx3E1 : Matrix (Fin 6) (Fin 6) R) =
    Matrix.of ![![1, 0, -9 / 19, -9 / 19, 5 / 19, -3 / 19],
     ![0, 1, -3 / 19, -3 / 19, -11 / 19, -1 / 19], ![0, 0, 1, 0, 0, 0], ![0, 0, 0, 1, 0, 0],
     ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1]] := rfl

/-- Column-orthogonalized `12 × 6` matrix `B^{(1)} = B E₁` in Section 4.5, Example 3 (exact
rational entries over denominator `19`). -/
def ebosEx3BOne : Matrix (Fin 12) (Fin 6) R :=
  Matrix.of ![![1, 1, -12 / 19, -12 / 19, -6 / 19, -4 / 19],
   ![0, 1, 16 / 19, -3 / 19, -11 / 19, 18 / 19], ![0, 1, -3 / 19, -3 / 19, 8 / 19, -1 / 19],
   ![0, 0, 1, 0, 0, 0], ![0, 0, 1, 1, 0, 1], ![1, 1, 7 / 19, 7 / 19, -6 / 19, -4 / 19],
   ![0, 0, 0, 1, 0, 0], ![1, 1, -12 / 19, -12 / 19, -6 / 19, -4 / 19],
   ![0, 1, -3 / 19, 16 / 19, 8 / 19, -1 / 19], ![1, 1, 7 / 19, 7 / 19, 13 / 19, -4 / 19],
   ![0, 0, 0, 0, 0, 1], ![1, 0, 10 / 19, 10 / 19, 5 / 19, 16 / 19]]

/-- Definitional formula for `ebosEx3BOne`. -/
theorem ebosEx3BOne_def :
    (ebosEx3BOne : Matrix (Fin 12) (Fin 6) R) =
    Matrix.of ![![1, 1, -12 / 19, -12 / 19, -6 / 19, -4 / 19],
     ![0, 1, 16 / 19, -3 / 19, -11 / 19, 18 / 19], ![0, 1, -3 / 19, -3 / 19, 8 / 19, -1 / 19],
     ![0, 0, 1, 0, 0, 0], ![0, 0, 1, 1, 0, 1], ![1, 1, 7 / 19, 7 / 19, -6 / 19, -4 / 19],
     ![0, 0, 0, 1, 0, 0], ![1, 1, -12 / 19, -12 / 19, -6 / 19, -4 / 19],
     ![0, 1, -3 / 19, 16 / 19, 8 / 19, -1 / 19], ![1, 1, 7 / 19, 7 / 19, 13 / 19, -4 / 19],
     ![0, 0, 0, 0, 0, 1], ![1, 0, 10 / 19, 10 / 19, 5 / 19, 16 / 19]] := rfl

/-- Exact `6 × 7` EBOS optimal kernel `X_+` in Section 4.5, Example 3 (exact rational entries
over denominator `634`). -/
def ebosEx3XPlus : Matrix (Fin 6) (Fin 7) R :=
  Matrix.of ![![-63 / 317, 32 / 317, 153 / 317, -355 / 634, 287 / 634, 117 / 317, -248 / 317],
   ![93 / 317, 149 / 317, -90 / 317, 41 / 634, -1 / 634, 99 / 317, 34 / 317],
   ![293 / 634, -335 / 634, 13 / 634, 189 / 634, -51 / 634, -363 / 634, -19 / 634],
   ![-4 / 317, -3 / 317, 55 / 317, 63 / 634, -17 / 634, 98 / 317, -56 / 317],
   ![-171 / 317, 268 / 317, -264 / 317, -278 / 317, 231 / 317, 227 / 317, 142 / 317],
   ![7 / 634, 877 / 634, -651 / 634, -491 / 634, 213 / 634, 621 / 634, 415 / 634]]

/-- Definitional formula for `ebosEx3XPlus`. -/
theorem ebosEx3XPlus_def :
    (ebosEx3XPlus : Matrix (Fin 6) (Fin 7) R) =
    Matrix.of ![![-63 / 317, 32 / 317, 153 / 317, -355 / 634, 287 / 634, 117 / 317, -248 / 317],
     ![93 / 317, 149 / 317, -90 / 317, 41 / 634, -1 / 634, 99 / 317, 34 / 317],
     ![293 / 634, -335 / 634, 13 / 634, 189 / 634, -51 / 634, -363 / 634, -19 / 634],
     ![-4 / 317, -3 / 317, 55 / 317, 63 / 634, -17 / 634, 98 / 317, -56 / 317],
     ![-171 / 317, 268 / 317, -264 / 317, -278 / 317, 231 / 317, 227 / 317, 142 / 317],
     ![7 / 634, 877 / 634, -651 / 634, -491 / 634, 213 / 634, 621 / 634, 415 / 634]] := rfl

end Example3FieldDefs

section Example3Theorems

variable {R : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]

private lemma ebosEx3F1_eq_map :
    (ebosEx3F1 : Matrix (Fin 7) (Fin 7) R) =
      (1 / (11 : R)) • ebosEx3F1Z.map (Int.cast : ℤ → R) := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [ebosEx3F1, ebosEx3F1Z]

private lemma ebosEx3C1_eq_map :
    (ebosEx3C1 : Matrix (Fin 7) (Fin 8) R) =
      (1 / (11 : R)) • ebosEx3C1Z.map (Int.cast : ℤ → R) := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [ebosEx3C1, ebosEx3C1Z]

private lemma ebosEx3F2_eq_map :
    (ebosEx3F2 : Matrix (Fin 7) (Fin 7) R) =
      (1 / (25 : R)) • ebosEx3F2Z.map (Int.cast : ℤ → R) := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [ebosEx3F2, ebosEx3F2Z]

private lemma ebosEx3C2_eq_map :
    (ebosEx3C2 : Matrix (Fin 7) (Fin 8) R) =
      (1 / (275 : R)) • ebosEx3C2Z.map (Int.cast : ℤ → R) := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [ebosEx3C2, ebosEx3C2Z]

private lemma ebosEx3YPlus_eq_map :
    (ebosEx3YPlus : Matrix (Fin 12) (Fin 7) R) =
      (1 / (2 : R)) • ebosEx3YPlusZ.map (Int.cast : ℤ → R) := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [ebosEx3YPlus, ebosEx3YPlusZ]

private lemma ebosEx3E1_eq_map :
    (ebosEx3E1 : Matrix (Fin 6) (Fin 6) R) =
      (1 / (19 : R)) • ebosEx3E1Z.map (Int.cast : ℤ → R) := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [ebosEx3E1, ebosEx3E1Z]

private lemma ebosEx3BOne_eq_map :
    (ebosEx3BOne : Matrix (Fin 12) (Fin 6) R) =
      (1 / (19 : R)) • ebosEx3BOneZ.map (Int.cast : ℤ → R) := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [ebosEx3BOne, ebosEx3BOneZ]

private lemma ebosEx3XPlus_eq_map :
    (ebosEx3XPlus : Matrix (Fin 6) (Fin 7) R) =
      (1 / (634 : R)) • ebosEx3XPlusZ.map (Int.cast : ℤ → R) := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [ebosEx3XPlus, ebosEx3XPlusZ]

/-- Exact verification `F₁ * C = C^{(1)}` in Section 4.5, Example 3. -/
theorem ebosEx3_C1_eq :
    (ebosEx3F1 : Matrix (Fin 7) (Fin 7) R) * (ebosEx3C : Matrix (Fin 7) (Fin 8) R) = ebosEx3C1 := by
  rw [ebosEx3F1_eq_map, ebosEx3C_eq_map, ebosEx3C1_eq_map, Matrix.smul_mul, intCast_mul,
    ebosEx3_Z_checks_part1.1]

/-- Discrepancy witness for line 1000 of `main.tex`: `(F₁ * C) 2 0 = -6 / 11 ≠ -5 / 11` (the
printed value `-5 / 11` on line 1000 is corrected to `-6 / 11` in `C^{(2)}` on line 1025). -/
theorem ebosEx3_C1_discrepancy :
    ((ebosEx3F1 : Matrix (Fin 7) (Fin 7) R) * (ebosEx3C : Matrix (Fin 7) (Fin 8) R)) 2 0 =
        -6 / 11 ∧
      ((ebosEx3F1 : Matrix (Fin 7) (Fin 7) R) * (ebosEx3C : Matrix (Fin 7) (Fin 8) R)) 2 0 ≠
        (-5 / 11 : R) := by
  have h20 :
      ((ebosEx3F1 : Matrix (Fin 7) (Fin 7) R) * (ebosEx3C : Matrix (Fin 7) (Fin 8) R)) 2 0 =
        (-6 / 11 : R) := by
    rw [ebosEx3_C1_eq, ebosEx3C1_def]
    simp
  refine ⟨h20, ?_⟩
  rw [h20]
  intro heq
  have h11 : (-6 : R) = -5 := by
    have h11ne : (11 : R) ≠ 0 := by norm_num
    exact (div_left_inj₀ h11ne).mp heq
  norm_num at h11

/-- Exact verification `F₂ * C^{(1)} = C^{(2)}` in Section 4.5, Example 3. -/
theorem ebosEx3_C2_eq :
    (ebosEx3F2 : Matrix (Fin 7) (Fin 7) R) * (ebosEx3C1 : Matrix (Fin 7) (Fin 8) R) =
      ebosEx3C2 := by
  rw [ebosEx3F2_eq_map, ebosEx3C1_eq_map, ebosEx3C2_eq_map, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, intCast_mul, ebosEx3_Z_checks_part1.2.1]
  congr 1; norm_num

private lemma ebosEx3C2_pinv :
    (ebosEx3C2 : Matrix (Fin 7) (Fin 8) R).pinv =
      (1 / (550 : R)) • ebosEx3C2PinvZ.map (Int.cast : ℤ → R) := by
  have h := ebosEx3_Z_checks_part1.2.2
  have hp := intCast_pinv (R := R) (dM := 275) (dG := 550) (by decide) (by decide)
    h.1 h.2.1 h.2.2.1 h.2.2.2
  simpa [ebosEx3C2_eq_map] using hp

/-- Exact EBOS formula `A * (C^{(2)}).pinv * (F₂ * F₁) = Y_+` in Section 4.5, Example 3. -/
theorem ebosEx3_YPlus_eq :
    (ebosEx3A : Matrix (Fin 12) (Fin 8) R) * (ebosEx3C2 : Matrix (Fin 7) (Fin 8) R).pinv *
        ((ebosEx3F2 : Matrix (Fin 7) (Fin 7) R) * ebosEx3F1) = ebosEx3YPlus := by
  rw [ebosEx3C2_pinv, ebosEx3A_eq_map, ebosEx3F2_eq_map, ebosEx3F1_eq_map, ebosEx3YPlus_eq_map]
  simp only [Matrix.smul_mul, Matrix.mul_smul, intCast_mul, smul_smul]
  have hz := congrArg (Matrix.map · (Int.cast : ℤ → R)) ebosEx3_Z_checks_part2.1
  rw [intCast_zsmul, intCast_zsmul] at hz
  ext i j
  have hij := congrFun (congrFun hz i) j
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Int.cast_ofNat] at hij ⊢
  linear_combination (1 / (302500 : R)) * hij

/-- First-stage normal equation `Y_+ * C * Cᴴ = A * Cᴴ` in Section 4.5, Example 3. -/
theorem ebosEx3_YPlus_normal_eq :
    (ebosEx3YPlus : Matrix (Fin 12) (Fin 7) R) * (ebosEx3C : Matrix (Fin 7) (Fin 8) R) *
        (ebosEx3C : Matrix (Fin 7) (Fin 8) R)ᴴ =
      (ebosEx3A : Matrix (Fin 12) (Fin 8) R) * (ebosEx3C : Matrix (Fin 7) (Fin 8) R)ᴴ := by
  rw [ebosEx3YPlus_eq_map, ebosEx3C_eq_map, ebosEx3A_eq_map, intCast_conjTranspose]
  simp only [Matrix.smul_mul, intCast_mul]
  have hz := congrArg (Matrix.map · (Int.cast : ℤ → R)) ebosEx3_Z_checks_part2.2.1
  rw [intCast_zsmul] at hz
  ext i j
  have hij := congrFun (congrFun hz i) j
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Int.cast_ofNat] at hij ⊢
  linear_combination (1 / (2 : R)) * hij

/-- Exact column reduction `B * E₁ = B^{(1)}` in Section 4.5, Example 3. -/
theorem ebosEx3_BOne_eq :
    (ebosEx3B : Matrix (Fin 12) (Fin 6) R) * (ebosEx3E1 : Matrix (Fin 6) (Fin 6) R) =
      ebosEx3BOne := by
  rw [ebosEx3B_eq_map, ebosEx3E1_eq_map, ebosEx3BOne_eq_map, Matrix.mul_smul, intCast_mul,
    ebosEx3_Z_checks_part2.2.2.1]

private lemma ebosEx3BOne_pinv :
    (ebosEx3BOne : Matrix (Fin 12) (Fin 6) R).pinv =
      (1 / (12046 : R)) • ebosEx3BOnePinvZ.map (Int.cast : ℤ → R) := by
  have h := ebosEx3_Z_checks_part2.2.2.2
  have hp := intCast_pinv (R := R) (dM := 19) (dG := 12046) (by decide) (by decide)
    h.1 h.2.1 h.2.2.1 h.2.2.2
  simpa [ebosEx3BOne_eq_map] using hp

/-- Exact EBOS formula `E₁ * (B^{(1)}).pinv * Y_+ = X_+` in Section 4.5, Example 3. -/
theorem ebosEx3_XPlus_eq :
    (ebosEx3E1 : Matrix (Fin 6) (Fin 6) R) * (ebosEx3BOne : Matrix (Fin 12) (Fin 6) R).pinv *
        (ebosEx3YPlus : Matrix (Fin 12) (Fin 7) R) = ebosEx3XPlus := by
  rw [ebosEx3BOne_pinv, ebosEx3E1_eq_map, ebosEx3YPlus_eq_map, ebosEx3XPlus_eq_map]
  simp only [Matrix.smul_mul, Matrix.mul_smul, intCast_mul, smul_smul]
  have hz := congrArg (Matrix.map · (Int.cast : ℤ → R)) ebosEx3_Z_checks_part3.1
  rw [intCast_zsmul] at hz
  ext i j
  have hij := congrFun (congrFun hz i) j
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Int.cast_ofNat] at hij ⊢
  linear_combination (1 / (457748 : R)) * hij

/-- Second-stage normal equation `Bᴴ * B * X_+ = Bᴴ * Y_+` in Section 4.5, Example 3. -/
theorem ebosEx3_XPlus_normal_eq :
    (ebosEx3B : Matrix (Fin 12) (Fin 6) R)ᴴ * (ebosEx3B : Matrix (Fin 12) (Fin 6) R) *
        (ebosEx3XPlus : Matrix (Fin 6) (Fin 7) R) =
      (ebosEx3B : Matrix (Fin 12) (Fin 6) R)ᴴ * (ebosEx3YPlus : Matrix (Fin 12) (Fin 7) R) := by
  rw [ebosEx3B_eq_map, ebosEx3XPlus_eq_map, ebosEx3YPlus_eq_map, intCast_conjTranspose]
  simp only [Matrix.mul_smul, intCast_mul]
  have hz := congrArg (Matrix.map · (Int.cast : ℤ → R)) ebosEx3_Z_checks_part3.2.1
  rw [intCast_zsmul] at hz
  ext i j
  have hij := congrFun (congrFun hz i) j
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Int.cast_ofNat] at hij ⊢
  linear_combination (1 / (634 : R)) * hij

/-- Full bilinear normal equation `Bᴴ * B * X_+ * C * Cᴴ = Bᴴ * A * Cᴴ` in Section 4.5,
Example 3. -/
theorem ebosEx3_normal_eq :
    (ebosEx3B : Matrix (Fin 12) (Fin 6) R)ᴴ * (ebosEx3B : Matrix (Fin 12) (Fin 6) R) *
        (ebosEx3XPlus : Matrix (Fin 6) (Fin 7) R) * (ebosEx3C : Matrix (Fin 7) (Fin 8) R) *
        (ebosEx3C : Matrix (Fin 7) (Fin 8) R)ᴴ =
      (ebosEx3B : Matrix (Fin 12) (Fin 6) R)ᴴ * (ebosEx3A : Matrix (Fin 12) (Fin 8) R) *
        (ebosEx3C : Matrix (Fin 7) (Fin 8) R)ᴴ := by
  rw [ebosEx3B_eq_map, ebosEx3XPlus_eq_map, ebosEx3C_eq_map, ebosEx3A_eq_map,
    intCast_conjTranspose, intCast_conjTranspose]
  simp only [Matrix.smul_mul, Matrix.mul_smul, intCast_mul]
  have hz := congrArg (Matrix.map · (Int.cast : ℤ → R)) ebosEx3_Z_checks_part3.2.2.1
  rw [intCast_zsmul] at hz
  ext i j
  have hij := congrFun (congrFun hz i) j
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Int.cast_ofNat] at hij ⊢
  linear_combination (1 / (634 : R)) * hij

private lemma ebosEx3C_pinv :
    (ebosEx3C : Matrix (Fin 7) (Fin 8) R).pinv =
      (1 / (2 : R)) • ebosEx3CPinvZ.map (Int.cast : ℤ → R) := by
  have h := ebosEx3_Z_mp_BC
  have hp := intCast_pinv (R := R) (dM := 1) (dG := 2) (by decide) (by decide)
    h.1 h.2.1 h.2.2.1 h.2.2.2.1
  simpa [ebosEx3C_eq_map] using hp

private lemma ebosEx3B_pinv :
    (ebosEx3B : Matrix (Fin 12) (Fin 6) R).pinv =
      (1 / (634 : R)) • ebosEx3BPinvZ.map (Int.cast : ℤ → R) := by
  have h := ebosEx3_Z_mp_BC.2.2.2.2
  have hp := intCast_pinv (R := R) (dM := 1) (dG := 634) (by decide) (by decide)
    h.1 h.2.1 h.2.2.1 h.2.2.2
  simpa [ebosEx3B_eq_map] using hp

/-- Optimal approximation identity `B * X_+ * C = B * B.pinv * A * C.pinv * C` in Section 4.5,
Example 3. -/
theorem ebosEx3_optimal_approx_eq :
    (ebosEx3B : Matrix (Fin 12) (Fin 6) R) * (ebosEx3XPlus : Matrix (Fin 6) (Fin 7) R) *
        (ebosEx3C : Matrix (Fin 7) (Fin 8) R) =
      (ebosEx3B : Matrix (Fin 12) (Fin 6) R) * (ebosEx3B : Matrix (Fin 12) (Fin 6) R).pinv *
        (ebosEx3A : Matrix (Fin 12) (Fin 8) R) * (ebosEx3C : Matrix (Fin 7) (Fin 8) R).pinv *
        (ebosEx3C : Matrix (Fin 7) (Fin 8) R) := by
  rw [ebosEx3B_pinv, ebosEx3C_pinv, ebosEx3B_eq_map, ebosEx3XPlus_eq_map, ebosEx3A_eq_map,
    ebosEx3C_eq_map]
  simp only [Matrix.smul_mul, Matrix.mul_smul, intCast_mul, smul_smul]
  have hz := congrArg (Matrix.map · (Int.cast : ℤ → R)) ebosEx3_Z_checks_part3.2.2.2
  rw [intCast_zsmul] at hz
  ext i j
  have hij := congrFun (congrFun hz i) j
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Int.cast_ofNat] at hij ⊢
  linear_combination (1 / (1268 : R)) * hij

end Example3Theorems

end Papers.arxiv_2412_10614
