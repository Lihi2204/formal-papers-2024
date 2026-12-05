module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anders Melander, Wojciech Laskowski,
   Spencer J. Sherwin, and Allan P. Engsig-Karup, "A p-Multigrid Accelerated Nodal Spectral
   Element Method for Free-Surface Incompressible Navier-Stokes Model of Nonlinear Water
   Waves", arXiv:2411.14977 (2024-11-22), https://arxiv.org/abs/2411.14977v1. Original paper
   copyright (c) 2024 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and derivations translated and formalized in Lean 4 (licensed under Apache-2.0);
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_14977.SpectralElement2D

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Spectral Filtering and Subsection 4.3–4.4 Source Discrepancy Witnesses

Formalization of Subsection 4.4 (`\label{sec:secDamp}`, lines 547–564) and compiled-source
errata witnesses for Subsections 4.3–4.4 (`sn-article.tex`,
lines 517–518 and 540–541) of Anders Melander, Wojciech Laskowski, Spencer J. Sherwin, and
Allan P. Engsig-Karup, *A $p$-Multigrid Accelerated Nodal Spectral Element Method for
Free-Surface Incompressible Navier-Stokes Model of Nonlinear Water Waves* (`arXiv:2411.14977`,
2024-11-22).

## Main declarations (in `Papers.arxiv_2411_14977`)

- **Spectral filtering**: `expCutoffFilter`, `expCutoffFilter_pos`, `expCutoffFilter_le_one`,
  `expCutoffFilter_antitone`, `tensorExpCutoffFilter2D`, `semFilterMatrix`,
  `semFilterMatrix_kronecker`, `semFilterMatrix_mulVec_of_lowMode`,
  `semFilterMatrix_mulVec_const_1D`, `semFilterMatrix_mulVec_const_2D`.
- **Source discrepancies**: `lagrangeDerivLiteral1D`, `lagrangeDerivLiteralEq33b`,
  `lagrangeDerivLiteralEq33c`, `semElemAdvectMatrixLiteral`, `semElemStiffMatrixLiteral`,
  `erratum_eq33b_lagrange_deriv_mismatch_P1`, `erratum_eq33b_lagrange_deriv_mismatch_2D_P1`,
  `erratum_eq37b_literal_advection_mismatch_P1`, `erratum_eq37c_literal_stiffness_zero_P1`.

## Source correspondence

Anchored to `sn-article.tex`, Subsection 4.4 (lines 547–564):
- Eq. (38) (`lines 550–553`): `expCutoffFilter`, `tensorExpCutoffFilter2D`.
- Eq. (39) (`lines 557–562`): `semFilterMatrix`, `semFilterMatrix_mulVec_modal`,
  `semFilterMatrix_mulVec_of_lowMode`.

## Formalization Notes

1. **Eqs. (33b–c) (`sn-article.tex:517–518`)**: the second equalities replace `\partial_r \psi_j`
   by the constant nodal entry `(\mathcal{V}_r)_{ij}` multiplied by `\psi_j(\mathbf{r})` (and
   similarly for `s`). On 1D `P_1` GLL `[-1, 1]`, `h_0'(r) = -1/2` disagrees with the literal
   formula at `r = 0` (`0 ≠ -1/2`) and at `r = 1` (`-√(3/2)/2 ≠ -1/2`), and in 2D `P_1 × P_1`
   at `(0, 0)` (`0 ≠ -1/4`).
2. **Eqs. (37b–c) (`sn-article.tex:540–541`)**: weak forms Eqs. (21b–c) (`\label{eq:flocal}`,
   lines 473–474) give `|\mathcal{J}^n| \mathcal{M}_b \mathcal{D}_{x_k}` and
   `|\mathcal{J}^n| \mathcal{D}_{x_k}^T \mathcal{M}_b \mathcal{D}_{x_k}`, rather than
   `|\mathcal{J}^n| \mathcal{D}_{x_k} \mathcal{M} \mathcal{I}` and
   `|\mathcal{J}^n| \mathcal{D}_{x_k} \mathcal{M} \mathcal{D}_{x_k}`. On 1D `P_1` GLL, literal
   `(D * M) 0 1 = 1/6 ≠ 1/2 = (M * D) 0 1` and `D * M * D = 0` while `(Dᵀ * M * D) 0 0 = 1/2`.
-/

@[expose] public section

namespace Papers.arxiv_2411_14977

open MeasureTheory
open scoped Matrix Kronecker Polynomial

/-! ### 1. Exponential Cutoff Spectral Filtering (Subsection 4.4) -/

section SpectralFiltering

/-- Exponential cutoff filter profile `S(i)` (Eq. (38)). -/
noncomputable def expCutoffFilter (P P_c : ℕ) (α β : ℝ) (i : ℕ) : ℝ :=
  if i ≤ P_c then 1 else Real.exp (α * (((i : ℝ) - P_c) / ((P + 1 : ℝ) - P_c)) ^ β)

theorem expCutoffFilter_def (P P_c : ℕ) (α β : ℝ) (i : ℕ) :
    expCutoffFilter P P_c α β i =
      if i ≤ P_c then 1 else Real.exp (α * (((i : ℝ) - P_c) / ((P + 1 : ℝ) - P_c)) ^ β) := rfl

theorem expCutoffFilter_pos (P P_c : ℕ) (α β : ℝ) (i : ℕ) :
    0 < expCutoffFilter P P_c α β i := by
  rw [expCutoffFilter_def]; split_ifs
  · exact zero_lt_one
  · exact Real.exp_pos _

@[simp, grind =]
theorem expCutoffFilter_of_le (P P_c : ℕ) (α β : ℝ) {i : ℕ} (hi : i ≤ P_c) :
    expCutoffFilter P P_c α β i = 1 := by simp [expCutoffFilter_def, hi]

theorem expCutoffFilter_le_one {P P_c : ℕ} (hPc : P_c ≤ P) {α : ℝ} (hα : α ≤ 0)
    {β : ℝ} (_hβ : 0 ≤ β) (i : ℕ) : expCutoffFilter P P_c α β i ≤ 1 := by
  rw [expCutoffFilter_def]; split_ifs with hi
  · exact le_rfl
  · rw [Real.exp_le_one_iff]
    have hgt : (P_c : ℝ) < i := Nat.cast_lt.mpr (Nat.lt_of_not_ge hi)
    have hPcR : (P_c : ℝ) ≤ P := Nat.cast_le.mpr hPc
    have hbase : 0 ≤ ((i : ℝ) - P_c) / ((P + 1 : ℝ) - P_c) :=
      div_nonneg (by linarith) (by linarith)
    exact mul_nonpos_of_nonpos_of_nonneg hα (Real.rpow_nonneg hbase β)

theorem expCutoffFilter_antitone {P P_c : ℕ} (hPc : P_c ≤ P) {α : ℝ} (hα : α ≤ 0)
    {β : ℝ} (hβ : 0 ≤ β) {i j : ℕ} (hij : i ≤ j) :
    expCutoffFilter P P_c α β j ≤ expCutoffFilter P P_c α β i := by
  by_cases hi : i ≤ P_c
  · rw [expCutoffFilter_of_le P P_c α β hi]; exact expCutoffFilter_le_one hPc hα hβ j
  · have hj : ¬ j ≤ P_c := fun hj' ↦ hi (hij.trans hj')
    simp only [expCutoffFilter_def, hj, hi, ↓reduceIte, Real.exp_le_exp]
    have hPcR : (P_c : ℝ) ≤ P := Nat.cast_le.mpr hPc
    have hiR : (P_c : ℝ) < i := Nat.cast_lt.mpr (Nat.lt_of_not_ge hi)
    have hijR : (i : ℝ) ≤ j := Nat.cast_le.mpr hij
    have hbase_i : 0 ≤ ((i : ℝ) - P_c) / ((P + 1 : ℝ) - P_c) :=
      div_nonneg (by linarith) (by linarith)
    have hbase_le :
        ((i : ℝ) - P_c) / ((P + 1 : ℝ) - P_c) ≤ ((j : ℝ) - P_c) / ((P + 1 : ℝ) - P_c) :=
      div_le_div_of_nonneg_right (by linarith) (by linarith)
    exact mul_le_mul_of_nonpos_left (Real.rpow_le_rpow hbase_i hbase_le hβ) hα

/-- Tensor-product 2D exponential cutoff filter `S_r(n) S_s(m)`. -/
noncomputable def tensorExpCutoffFilter2D (P_r P_c_r P_s P_c_s : ℕ)
    (α_r β_r α_s β_s : ℝ) (nm : Fin (P_r + 1) × Fin (P_s + 1)) : ℝ :=
  expCutoffFilter P_r P_c_r α_r β_r nm.1 * expCutoffFilter P_s P_c_s α_s β_s nm.2

theorem tensorExpCutoffFilter2D_def (P_r P_c_r P_s P_c_s : ℕ)
    (α_r β_r α_s β_s : ℝ) (nm : Fin (P_r + 1) × Fin (P_s + 1)) :
    tensorExpCutoffFilter2D P_r P_c_r P_s P_c_s α_r β_r α_s β_s nm =
      expCutoffFilter P_r P_c_r α_r β_r nm.1 * expCutoffFilter P_s P_c_s α_s β_s nm.2 := rfl

/-- Nodal spectral filter matrix `\mathcal{F} = \mathcal{V} \mathrm{diag}(S) \mathcal{V}^{-1}`. -/
noncomputable def semFilterMatrix {I : Type*} [Fintype I] [DecidableEq I]
    (V : Matrix I I ℝ) (F : I → ℝ) : Matrix I I ℝ :=
  V * Matrix.diagonal F * V⁻¹

theorem semFilterMatrix_def {I : Type*} [Fintype I] [DecidableEq I]
    (V : Matrix I I ℝ) (F : I → ℝ) : semFilterMatrix V F = V * Matrix.diagonal F * V⁻¹ := rfl

theorem semFilterMatrix_kronecker {I₁ I₂ : Type*} [Fintype I₁] [DecidableEq I₁]
    [Fintype I₂] [DecidableEq I₂] {V₁ : Matrix I₁ I₁ ℝ} {V₂ : Matrix I₂ I₂ ℝ}
    (h1 : IsUnit V₁) (h2 : IsUnit V₂) (F₁ : I₁ → ℝ) (F₂ : I₂ → ℝ) :
    semFilterMatrix (V₁ ⊗ₖ V₂) (fun ij ↦ F₁ ij.1 * F₂ ij.2) =
      semFilterMatrix V₁ F₁ ⊗ₖ semFilterMatrix V₂ F₂ := by
  rw [semFilterMatrix_def, semFilterMatrix_def, semFilterMatrix_def,
    ← Matrix.diagonal_kronecker_diagonal, inv_kronecker_eq h1 h2,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]

theorem semFilterMatrix_mulVec_modal {I : Type*} [Fintype I] [DecidableEq I]
    {V : Matrix I I ℝ} (hV : IsUnit V) (F u_hat : I → ℝ) :
    semFilterMatrix V F *ᵥ (V *ᵥ u_hat) = V *ᵥ (fun m ↦ F m * u_hat m) := by
  have hdet := V.isUnit_iff_isUnit_det.mp hV
  have hdiag : Matrix.diagonal F *ᵥ u_hat = fun m ↦ F m * u_hat m := by
    ext m; simp [Matrix.mulVec_diagonal]
  rw [semFilterMatrix_def, Matrix.mulVec_mulVec, Matrix.mul_assoc (V * Matrix.diagonal F),
    Matrix.nonsing_inv_mul V hdet, Matrix.mul_one, ← Matrix.mulVec_mulVec, hdiag]

theorem semFilterMatrix_mulVec_of_lowMode {I : Type*} [Fintype I] [DecidableEq I]
    {V : Matrix I I ℝ} (hV : IsUnit V) {order : I → ℕ} {P_c : ℕ} {F : I → ℝ}
    (hF : ∀ m, order m ≤ P_c → F m = 1) {u_hat : I → ℝ}
    (hu : ∀ m, P_c < order m → u_hat m = 0) :
    semFilterMatrix V F *ᵥ (V *ᵥ u_hat) = V *ᵥ u_hat := by
  rw [semFilterMatrix_mulVec_modal hV]; congr 1; ext m
  by_cases hm : order m ≤ P_c
  · rw [hF m hm, one_mul]
  · rw [hu m (Nat.lt_of_not_ge hm), mul_zero]

theorem semFilterMatrix_mulVec_const_1D {P : ℕ} {r : Fin (P + 1) → ℝ}
    (hr : Function.Injective r) (P_c : ℕ) (α β c : ℝ) :
    semFilterMatrix (legendreVandermonde1D P r) (fun m ↦ expCutoffFilter P P_c α β m) *ᵥ
        (fun _ ↦ c) = fun _ ↦ c := by
  let u_hat : Fin (P + 1) → ℝ := fun m ↦ if m = 0 then c * Real.sqrt 2 else 0
  have hconst : legendreVandermonde1D P r *ᵥ u_hat = fun _ ↦ c := by
    ext i; simp only [Matrix.mulVec, dotProduct, legendreVandermonde1D_apply, u_hat]
    rw [Finset.sum_eq_single (0 : Fin (P + 1))]
    · simp only [↓reduceIte, Fin.val_zero, orthonormalLegendrePoly_zero_eq, Polynomial.eval_C]
      have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [h2]
    · intro m _ hm0; simp [hm0]
    · intro h0; exact absurd (Finset.mem_univ 0) h0
  rw [← hconst, semFilterMatrix_mulVec_modal (isUnit_legendreVandermonde1D hr)]
  congr 1; ext m; by_cases hm : m = 0; · subst hm; simp
  · simp [u_hat, hm]

theorem semFilterMatrix_mulVec_const_2D {P_r P_s : ℕ}
    {r : Fin (P_r + 1) → ℝ} {s : Fin (P_s + 1) → ℝ}
    (hr : Function.Injective r) (hs : Function.Injective s)
    {F : Fin (P_r + 1) × Fin (P_s + 1) → ℝ} (hF0 : F (0, 0) = 1) (c : ℝ) :
    semFilterMatrix (tensorLegendreVandermonde2D P_r P_s r s) F *ᵥ (fun _ ↦ c) =
      fun _ ↦ c := by
  let u_hat : Fin (P_r + 1) × Fin (P_s + 1) → ℝ := fun nm ↦ if nm = (0, 0) then 2 * c else 0
  have hconst : tensorLegendreVandermonde2D P_r P_s r s *ᵥ u_hat = fun _ ↦ c := by
    ext ij; simp only [Matrix.mulVec, dotProduct, tensorLegendreVandermonde2D_apply, u_hat]
    rw [Finset.sum_eq_single (0, 0)]
    · simp only [↓reduceIte, Fin.val_zero, tensorLegendre2D_zero_zero]; ring
    · intro nm _ hnm; simp [hnm]
    · intro h0; exact absurd (Finset.mem_univ (0, 0)) h0
  rw [← hconst, semFilterMatrix_mulVec_modal (isUnit_tensorLegendreVandermonde2D hr hs)]
  congr 1; ext nm; by_cases hnm : nm = (0, 0); · subst hnm; simp [hF0]
  · simp [u_hat, hnm]

end SpectralFiltering

/-! ### 2. Compiled-Source Discrepancy Witnesses (`P_1` GLL Reference Element) -/

section SourceErrata

/-- Literal 1D analogue of the source Hadamard Lagrange derivative expression. -/
noncomputable def lagrangeDerivLiteral1D (P : ℕ) (r : Fin (P + 1) → ℝ)
    (i : Fin (P + 1)) (x : ℝ) : ℝ :=
  ∑ j : Fin (P + 1),
    (legendreVandermonde1D P r)ᵀ⁻¹ i j * legendreDerivVandermonde1D P r i j *
      (orthonormalLegendrePoly j).eval x

theorem lagrangeDerivLiteral1D_def (P : ℕ) (r : Fin (P + 1) → ℝ) (i : Fin (P + 1)) (x : ℝ) :
    lagrangeDerivLiteral1D P r i x = ∑ j : Fin (P + 1),
      (legendreVandermonde1D P r)ᵀ⁻¹ i j * legendreDerivVandermonde1D P r i j *
        (orthonormalLegendrePoly j).eval x := rfl

/-- Literal 2D `r`-derivative expression from the source. -/
noncomputable def lagrangeDerivLiteralEq33b (P_r P_s : ℕ)
    (r : Fin (P_r + 1) → ℝ) (s : Fin (P_s + 1) → ℝ)
    (i : Fin (P_r + 1) × Fin (P_s + 1)) (rs : ℝ × ℝ) : ℝ :=
  ∑ a : Fin (P_r + 1) × Fin (P_s + 1),
    (tensorLegendreVandermonde2D P_r P_s r s)ᵀ⁻¹ i a *
      tensorVandermondeDr P_r P_s r s i a * tensorLegendre2D a.1 a.2 rs.1 rs.2

/-- Literal 2D `s`-derivative expression from the source. -/
noncomputable def lagrangeDerivLiteralEq33c (P_r P_s : ℕ)
    (r : Fin (P_r + 1) → ℝ) (s : Fin (P_s + 1) → ℝ)
    (i : Fin (P_r + 1) × Fin (P_s + 1)) (rs : ℝ × ℝ) : ℝ :=
  ∑ a : Fin (P_r + 1) × Fin (P_s + 1),
    (tensorLegendreVandermonde2D P_r P_s r s)ᵀ⁻¹ i a *
      tensorVandermondeDs P_r P_s r s i a * tensorLegendre2D a.1 a.2 rs.1 rs.2

/-- Literal source element advection matrix `|\mathcal{J}^n| D M \mathcal{I}`. -/
def semElemAdvectMatrixLiteral {I : Type*} [Fintype I] [DecidableEq I]
    (absJ : ℝ) (D M_b : Matrix I I ℝ) : Matrix I I ℝ :=
  absJ • (D * M_b * (1 : Matrix I I ℝ))

theorem semElemAdvectMatrixLiteral_def {I : Type*} [Fintype I] [DecidableEq I]
    (absJ : ℝ) (D M_b : Matrix I I ℝ) :
    semElemAdvectMatrixLiteral absJ D M_b = absJ • (D * M_b * (1 : Matrix I I ℝ)) := rfl

/-- Literal source element stiffness matrix `|\mathcal{J}^n| D M D`. -/
def semElemStiffMatrixLiteral {I : Type*} [Fintype I]
    (absJ : ℝ) (D M_b : Matrix I I ℝ) : Matrix I I ℝ :=
  absJ • (D * M_b * D)

theorem semElemStiffMatrixLiteral_def {I : Type*} [Fintype I]
    (absJ : ℝ) (D M_b : Matrix I I ℝ) :
    semElemStiffMatrixLiteral absJ D M_b = absJ • (D * M_b * D) := rfl

private lemma inv_sqrt2_mul_inv_sqrt2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num

private lemma inv_sqrt6_mul_inv_sqrt6 : (Real.sqrt 6)⁻¹ * (Real.sqrt 6)⁻¹ = 1 / 6 := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num

private lemma sqrt32_mul_inv_sqrt6 : Real.sqrt (3 / 2) * (Real.sqrt 6)⁻¹ = 1 / 2 := by
  have h6 : Real.sqrt 6 = 2 * Real.sqrt (3 / 2) := by
    rw [show (6 : ℝ) = 2 ^ 2 * (3 / 2) by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hs32 : Real.sqrt (3 / 2) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [h6]; field_simp [hs32]

private lemma sqrt32_mul_sqrt32 : Real.sqrt (3 / 2) * Real.sqrt (3 / 2) = 3 / 2 :=
  Real.mul_self_sqrt (by norm_num)

private lemma legendreVandermonde1D_P1_eq :
    legendreVandermonde1D 1 (gllNodesSymm 1) =
      !![(1 / Real.sqrt 2 : ℝ), -Real.sqrt (3 / 2); 1 / Real.sqrt 2, Real.sqrt (3 / 2)] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [legendreVandermonde1D_apply, orthonormalLegendrePoly_zero_eq,
      orthonormalLegendrePoly_one_eq]

private lemma legendreDerivVandermonde1D_P1_eq :
    legendreDerivVandermonde1D 1 (gllNodesSymm 1) =
      !![(0 : ℝ), Real.sqrt (3 / 2); 0, Real.sqrt (3 / 2)] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [legendreDerivVandermonde1D_apply, orthonormalLegendrePoly_zero_eq,
      orthonormalLegendrePoly_one_eq]

private lemma legendreVandermonde1D_P1_inv_eq :
    (legendreVandermonde1D 1 (gllNodesSymm 1))⁻¹ =
      !![(1 / Real.sqrt 2 : ℝ), 1 / Real.sqrt 2; -(1 / Real.sqrt 6), 1 / Real.sqrt 6] := by
  rw [legendreVandermonde1D_P1_eq]
  refine Matrix.inv_eq_right_inv ?_
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.one_apply,
      Fin.isValue, ↓reduceIte, Fin.zero_eq_one_iff, Fin.one_eq_zero_iff, Nat.reduceEqDiff,
      one_div] <;>
    nlinarith [inv_sqrt2_mul_inv_sqrt2, sqrt32_mul_inv_sqrt6]

private lemma legendreVandermonde1D_P1_transpose_inv_eq :
    (legendreVandermonde1D 1 (gllNodesSymm 1))ᵀ⁻¹ =
      !![(1 / Real.sqrt 2 : ℝ), -(1 / Real.sqrt 6); 1 / Real.sqrt 2, 1 / Real.sqrt 6] := by
  rw [← Matrix.transpose_nonsing_inv, legendreVandermonde1D_P1_inv_eq]
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma semMassMatrix_P1_eq :
    semMassMatrix (legendreVandermonde1D 1 (gllNodesSymm 1)) =
      !![(2 / 3 : ℝ), 1 / 3; 1 / 3, 2 / 3] := by
  rw [semMassMatrix_eq_transpose_inv_mul_inv (isUnit_legendreVandermonde1D_gll 1),
    legendreVandermonde1D_P1_transpose_inv_eq, legendreVandermonde1D_P1_inv_eq]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue, one_div] <;>
    nlinarith [inv_sqrt2_mul_inv_sqrt2, inv_sqrt6_mul_inv_sqrt6]

private lemma semRefDiffMatrix_P1_eq :
    semRefDiffMatrix (legendreDerivVandermonde1D 1 (gllNodesSymm 1))
        (legendreVandermonde1D 1 (gllNodesSymm 1)) =
      !![-(1 / 2 : ℝ), 1 / 2; -(1 / 2), 1 / 2] := by
  rw [semRefDiffMatrix_def, legendreDerivVandermonde1D_P1_eq, legendreVandermonde1D_P1_inv_eq]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue, one_div] <;>
    nlinarith [sqrt32_mul_inv_sqrt6]

private lemma lagrangeBasis1D_P1_zero_eq (x : ℝ) :
    lagrangeBasis1D 1 (gllNodesSymm 1) 0 x = (1 - x) / 2 := by
  rw [lagrangeBasis1D_def, lagrangeNodalBasis_def, legendreVandermonde1D_P1_transpose_inv_eq,
    Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, orthonormalLegendrePoly_zero_eq,
    orthonormalLegendrePoly_one_eq, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Fin.isValue, one_div]
  have h1 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := inv_sqrt2_mul_inv_sqrt2
  have h2 : (Real.sqrt 6)⁻¹ * Real.sqrt (3 / 2) = 1 / 2 := by
    rw [mul_comm]; exact sqrt32_mul_inv_sqrt6
  linear_combination h1 - x * h2

/-- Counterexample witness on the 1D `P_1` GLL element showing that the literal Hadamard
derivative formula disagrees with `h_0'(r) = -1/2` at both `r = 0` and `r = 1`. -/
theorem erratum_eq33b_lagrange_deriv_mismatch_P1 :
    let r := gllNodesSymm 1
    (deriv (lagrangeBasis1D 1 r 0) 0 = -(1 / 2 : ℝ) ∧
      lagrangeDerivLiteral1D 1 r 0 0 = 0 ∧
      lagrangeDerivLiteral1D 1 r 0 0 ≠ deriv (lagrangeBasis1D 1 r 0) 0) ∧
    (deriv (lagrangeBasis1D 1 r 0) (r 1) = -(1 / 2 : ℝ) ∧
      lagrangeDerivLiteral1D 1 r 0 (r 1) = -(Real.sqrt (3 / 2) / 2) ∧
      lagrangeDerivLiteral1D 1 r 0 (r 1) ≠ deriv (lagrangeBasis1D 1 r 0) (r 1)) := by
  intro r
  have hderiv : ∀ x : ℝ, deriv (lagrangeBasis1D 1 r 0) x = -(1 / 2 : ℝ) := fun x ↦ by
    rw [show lagrangeBasis1D 1 r 0 = fun t : ℝ ↦ (1 - t) / 2 from
      funext lagrangeBasis1D_P1_zero_eq]
    exact ((((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).div_const 2).congr_deriv
      (by norm_num)).deriv
  have hlit0 : lagrangeDerivLiteral1D 1 r 0 0 = 0 := by
    rw [lagrangeDerivLiteral1D_def, legendreVandermonde1D_P1_transpose_inv_eq,
      legendreDerivVandermonde1D_P1_eq, Fin.sum_univ_two]
    simp [orthonormalLegendrePoly_zero_eq, orthonormalLegendrePoly_one_eq]
  have hlit1 : lagrangeDerivLiteral1D 1 r 0 (r 1) = -(Real.sqrt (3 / 2) / 2) := by
    rw [lagrangeDerivLiteral1D_def, legendreVandermonde1D_P1_transpose_inv_eq,
      legendreDerivVandermonde1D_P1_eq, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, orthonormalLegendrePoly_zero_eq,
      orthonormalLegendrePoly_one_eq, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Fin.isValue, r, gllNodesSymm_one_one, mul_one, mul_zero, zero_mul, zero_add, one_div]
    have h2 : (Real.sqrt 6)⁻¹ * Real.sqrt (3 / 2) = 1 / 2 := by
      rw [mul_comm]; exact sqrt32_mul_inv_sqrt6
    rw [neg_mul, h2]; ring
  have hne1 : -(Real.sqrt (3 / 2) / 2) ≠ -(1 / 2 : ℝ) := fun heq ↦ by
    have hsq := congrArg (fun t : ℝ ↦ t ^ 2) heq
    norm_num [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 2)] at hsq
  refine ⟨⟨hderiv 0, hlit0, by rw [hlit0, hderiv 0]; norm_num⟩,
    ⟨hderiv (r 1), hlit1, by rw [hlit1, hderiv (r 1)]; exact hne1⟩⟩

/-- 2D `P_1 × P_1` GLL counterexample witness showing that the literal Hadamard derivative
formula evaluates to `0` at `(0, 0)` while `\partial_r h_{(0, 0)}(0, 0) = -1 / 4`. -/
theorem erratum_eq33b_lagrange_deriv_mismatch_2D_P1 :
    let r := gllNodesSymm 1
    deriv (fun r' ↦ tensorLagrangeBasis2D 1 1 r r (0, 0) (r', 0)) 0 = -(1 / 4 : ℝ) ∧
      lagrangeDerivLiteralEq33b 1 1 r r (0, 0) (0, 0) = 0 ∧
      lagrangeDerivLiteralEq33b 1 1 r r (0, 0) (0, 0) ≠
        deriv (fun r' ↦ tensorLagrangeBasis2D 1 1 r r (0, 0) (r', 0)) 0 := by
  intro r
  have hr := injective_gllNodesSymm 1
  have hfun : (fun r' ↦ tensorLagrangeBasis2D 1 1 r r (0, 0) (r', 0)) =
      fun r' ↦ ((1 - r') / 2) * (1 / 2 : ℝ) := by
    ext r'; rw [tensorLagrangeBasis2D_eq_mul hr hr (0, 0) (r', 0), lagrangeBasis1D_P1_zero_eq,
      lagrangeBasis1D_P1_zero_eq]; norm_num
  have hderiv : deriv (fun r' ↦ tensorLagrangeBasis2D 1 1 r r (0, 0) (r', 0)) 0 = -(1 / 4 : ℝ) := by
    rw [hfun]
    have hd1 := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id 0)).div_const 2
    exact ((hd1.mul_const (1 / 2 : ℝ)).congr_deriv (by norm_num)).deriv
  have hlit : lagrangeDerivLiteralEq33b 1 1 r r (0, 0) (0, 0) = 0 := by
    rw [lagrangeDerivLiteralEq33b, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun a₁ _ ↦ Finset.sum_eq_zero fun a₂ _ ↦ ?_
    fin_cases a₁
    · simp [tensorVandermondeDr_apply, orthonormalLegendrePoly_zero_eq]
    · simp [tensorLegendre2D_def, orthonormalLegendrePoly_one_eq]
  exact ⟨hderiv, hlit, by rw [hlit, hderiv]; norm_num⟩

/-- Counterexample witness on 1D `P_1` GLL showing that literal `D * M` disagrees with `M * D`. -/
theorem erratum_eq37b_literal_advection_mismatch_P1 :
    let r := gllNodesSymm 1
    let V := legendreVandermonde1D 1 r
    let V_d := legendreDerivVandermonde1D 1 r
    let M := semMassMatrix V
    let D := semRefDiffMatrix V_d V
    M = !![(2 / 3 : ℝ), 1 / 3; 1 / 3, 2 / 3] ∧
      D = !![-(1 / 2 : ℝ), 1 / 2; -(1 / 2), 1 / 2] ∧
      semElemAdvectMatrixLiteral 1 D M 0 1 = 1 / 6 ∧
      semElemAdvectMatrix 1 D M 0 1 = 1 / 2 ∧
      semElemAdvectMatrixLiteral 1 D M 0 1 ≠ semElemAdvectMatrix 1 D M 0 1 ∧
      semElemAdvectMatrix 1 D M 0 1 =
        ∫ x in (-1 : ℝ)..1, lagrangeBasis1D 1 r 0 x * deriv (lagrangeBasis1D 1 r 1) x := by
  intro r V V_d M D
  have hM := semMassMatrix_P1_eq
  have hD := semRefDiffMatrix_P1_eq
  have hlit : semElemAdvectMatrixLiteral 1 D M 0 1 = 1 / 6 := by
    dsimp only [V, V_d, M, D]; rw [semElemAdvectMatrixLiteral_def, one_smul, Matrix.mul_one, hM, hD]
    simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hrep : semElemAdvectMatrix 1 D M 0 1 = 1 / 2 := by
    dsimp only [V, V_d, M, D]; rw [semElemAdvectMatrix_def, one_smul, hM, hD]
    simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  refine ⟨hM, hD, hlit, hrep, ?_, semElemAdvectMatrix_1D_eq_integral (injective_gllNodesSymm 1) 0 1⟩
  rw [hlit, hrep]; norm_num

/-- Counterexample witness on 1D `P_1` GLL showing that literal `D * M * D` vanishes identically
whereas `Dᵀ * M * D` matches the weak-form stiffness integral. -/
theorem erratum_eq37c_literal_stiffness_zero_P1 :
    let r := gllNodesSymm 1
    let V := legendreVandermonde1D 1 r
    let V_d := legendreDerivVandermonde1D 1 r
    let M := semMassMatrix V
    let D := semRefDiffMatrix V_d V
    semElemStiffMatrixLiteral 1 D M = 0 ∧
      semElemStiffMatrix 1 D M = !![(1 / 2 : ℝ), -(1 / 2); -(1 / 2), 1 / 2] ∧
      semElemStiffMatrix 1 D M 0 0 = 1 / 2 ∧
      semElemStiffMatrix 1 D M ≠ 0 ∧
      semElemStiffMatrix 1 D M 0 0 =
        ∫ x in (-1 : ℝ)..1, deriv (lagrangeBasis1D 1 r 0) x * deriv (lagrangeBasis1D 1 r 0) x := by
  intro r V V_d M D
  have hM := semMassMatrix_P1_eq
  have hD := semRefDiffMatrix_P1_eq
  have hlit : semElemStiffMatrixLiteral 1 D M = 0 := by
    dsimp only [V, V_d, M, D]; rw [semElemStiffMatrixLiteral_def, one_smul, hM, hD]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hrep : semElemStiffMatrix 1 D M = !![(1 / 2 : ℝ), -(1 / 2); -(1 / 2), 1 / 2] := by
    dsimp only [V, V_d, M, D]; rw [semElemStiffMatrix_def, one_smul, hM, hD]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have h00 : semElemStiffMatrix 1 D M 0 0 = 1 / 2 := by rw [hrep]; norm_num
  have hne : semElemStiffMatrix 1 D M ≠ 0 := fun h0 ↦ by
    have h0' := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A 0 0) h0
    rw [h00] at h0'; norm_num at h0'
  exact ⟨hlit, hrep, h00, hne, semElemStiffMatrix_1D_eq_integral (injective_gllNodesSymm 1) 0 0⟩

end SourceErrata

end Papers.arxiv_2411_14977
