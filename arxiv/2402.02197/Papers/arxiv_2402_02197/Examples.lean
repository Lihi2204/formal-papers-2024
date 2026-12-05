module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolás Ureña, Antonio M. Vargas,
   "Numerical solution to a Parabolic-ODE Solow model with spatial diffusion and
   technology-induced motility", arXiv:2402.02197, https://arxiv.org/abs/2402.02197. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2402_02197.ClassicalConvergence
public import Papers.arxiv_2402_02197.Convergence
public import Papers.arxiv_2402_02197.GFDMStencil1D
public import Papers.arxiv_2402_02197.GFDMStencil2D
public import Papers.arxiv_2402_02197.Model
public import Papers.arxiv_2402_02197.Scheme

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete Star Witnesses, Joint Non-Vacuity, and Errata Counterexamples

Provides non-degenerate 1D (`s = 2`) and 2D (`s = 8`) GFDM star instances with positive-definite
normal matrices and closed-form stencil weights, a joint satisfiability witness verifying all
hypotheses of Theorem 4.1 (`solow_gfdm_convergence_of_classical`) on a 9-node interior cloud in
`(0, 1)²`, and compiling counterexamples for the discrepancies documented in
`README.md#formalization-notes`.

## Main declarations

* `Papers.arxiv_2402_02197.symmetricStar1D` and
  `Papers.arxiv_2402_02197.posDef_normalMatrix1D_symmetricStar1D`: symmetric 2-node 1D star
  recovering classical centered differences.
* `Papers.arxiv_2402_02197.eightNodeStar2D` and
  `Papers.arxiv_2402_02197.posDef_normalMatrix2D_eightNodeStar2D`: symmetric 8-node 2D star
  (Section 5.2) with explicit inverse normal matrix and positive Laplacian weights.
* `Papers.arxiv_2402_02197.gridCloud3x3` and
  `Papers.arxiv_2402_02197.joint_theorem31_witness`: non-vacuity witness satisfying all
  hypotheses of `solow_gfdm_convergence_of_classical` simultaneously.
* `Papers.arxiv_2402_02197.erratum_1D_normal_matrix_unsquared`,
  `Papers.arxiv_2402_02197.erratum_2D_weight_matrix_entry_5_2`,
  `Papers.arxiv_2402_02197.erratum_geom_sum_bound_missing_factor`,
  `Papers.arxiv_2402_02197.erratum_phi1_paper_literal_ne_solowPhi1`,
  `Papers.arxiv_2402_02197.erratum_psi_paper_literal_ne_solowPsi`, and
  `Papers.arxiv_2402_02197.erratum_line330_missing_factor_and_coupling`: compiling counterexamples
  for the source preprint slips recorded in `README.md#formalization-notes`.

## Source correspondence

* `arxivODE.tex` (`arXiv:2402.02197`):
  - Section 5.1–5.2 (lines 348, 350, 524): 2-node 1D stars and 8-node 2D stars.
  - Errata verification for lines 105, 188, 280, 306, 318, 324–326, and 330.
-/

public section

namespace Papers.arxiv_2402_02197

noncomputable section

open scoped Matrix

/-! ### 1. Non-Degenerate 1D Symmetric Star Witness (`s = 2`) -/

/-- Symmetric 2-node 1D GFDM star `{x₀ - h, x₀ + h}` with unit weights (Section 5.1). -/
def symmetricStar1D (x₀ h : ℝ) : Star1D 2 where
  center := x₀
  nodes := ![x₀ - h, x₀ + h]
  weights := ![1, 1]

/-- Definitional characterization of `symmetricStar1D`. -/
theorem symmetricStar1D_def (x₀ h : ℝ) :
    symmetricStar1D x₀ h = ⟨x₀, ![x₀ - h, x₀ + h], ![1, 1]⟩ := by
  rw [symmetricStar1D]

/-- The normal matrix `Λ` of `symmetricStar1D x₀ h` is positive definite for any `h ≠ 0`. -/
theorem posDef_normalMatrix1D_symmetricStar1D {x₀ h : ℝ} (hh : h ≠ 0) :
    (normalMatrix1D (symmetricStar1D x₀ h)).PosDef := by
  refine posDef_normalMatrix1D_of_two_nodes (symmetricStar1D x₀ h) (i := 0) (j := 1)
    (by simp [symmetricStar1D_def]) (by simp [symmetricStar1D_def])
    (by simp [symmetricStar1D_def, hh])
    (by simp [symmetricStar1D_def, hh]) ?_
  simp only [symmetricStar1D_def, offset1D_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  intro heq
  apply hh
  linarith

/-- Explicit diagonal entries of `normalMatrix1D (symmetricStar1D x₀ h)`. -/
theorem normalMatrix1D_symmetricStar1D (x₀ h : ℝ) :
    normalMatrix1D (symmetricStar1D x₀ h) = !![2 * h ^ 2, 0; 0, h ^ 4 / 2] := by
  rw [normalMatrix1D_eq_sum]
  simp only [symmetricStar1D_def, offset1D_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    one_pow, one_smul, Fin.sum_univ_two]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.vecMulVec_apply, taylorVec1D_zero, taylorVec1D_one] <;>
    ring

/-- Explicit inverse of `normalMatrix1D (symmetricStar1D x₀ h)` when `h ≠ 0`. -/
theorem inv_normalMatrix1D_symmetricStar1D {x₀ h : ℝ} (hh : h ≠ 0) :
    (normalMatrix1D (symmetricStar1D x₀ h))⁻¹ = !![(2 * h ^ 2)⁻¹, 0; 0, (h ^ 4 / 2)⁻¹] := by
  rw [normalMatrix1D_symmetricStar1D]
  refine Matrix.inv_eq_right_inv ?_
  ext a b
  fin_cases a <;> fin_cases b <;> simp <;> field_simp [hh]

/-- On `symmetricStar1D x₀ h` (`h ≠ 0`), `gfdmDx1D` recovers the centered first difference
`(u 1 - u 0) / (2 * h)`. -/
theorem gfdmDx1D_symmetricStar1D {x₀ h : ℝ} (hh : h ≠ 0) (u₀ : ℝ) (u : Fin 2 → ℝ) :
    gfdmDx1D (symmetricStar1D x₀ h) u₀ u = (u 1 - u 0) / (2 * h) := by
  rw [gfdmDx1D_eq_sum_sub, Fin.sum_univ_two, gfdmWeights1D_def, gfdmWeights1D_def,
    inv_normalMatrix1D_symmetricStar1D hh]
  simp only [symmetricStar1D_def, offset1D_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    one_pow, one_smul, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_fin_one, taylorVec1D_zero, taylorVec1D_one]
  field_simp [hh]
  ring

/-- On `symmetricStar1D x₀ h` (`h ≠ 0`), `gfdmDxx1D` recovers the centered second difference
`(u 0 - 2 * u₀ + u 1) / h ^ 2`. -/
theorem gfdmDxx1D_symmetricStar1D {x₀ h : ℝ} (hh : h ≠ 0) (u₀ : ℝ) (u : Fin 2 → ℝ) :
    gfdmDxx1D (symmetricStar1D x₀ h) u₀ u = (u 0 - 2 * u₀ + u 1) / h ^ 2 := by
  rw [gfdmDxx1D_eq_sum_sub, Fin.sum_univ_two, gfdmWeights1D_def, gfdmWeights1D_def,
    inv_normalMatrix1D_symmetricStar1D hh]
  simp only [symmetricStar1D_def, offset1D_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    one_pow, one_smul, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_fin_one, taylorVec1D_zero, taylorVec1D_one]
  field_simp [hh]
  ring

/-! ### 2. Non-Degenerate 2D 8-Node Star Witness (`s = 8`, Section 5.2) -/

/-- The 8 symmetric neighbor offset vectors `(±h, 0), (0, ±h), (±h, ±h)` in `ℝ²`. -/
def eightNodeOffsets (h : ℝ) : Fin 8 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![h, 0]
  | 1 => WithLp.toLp 2 ![-h, 0]
  | 2 => WithLp.toLp 2 ![0, h]
  | 3 => WithLp.toLp 2 ![0, -h]
  | 4 => WithLp.toLp 2 ![h, h]
  | 5 => WithLp.toLp 2 ![-h, h]
  | 6 => WithLp.toLp 2 ![h, -h]
  | 7 => WithLp.toLp 2 ![-h, -h]

/-- Symmetric 8-node 2D GFDM star centered at `x₀` with spacing `h` and unit weights
(Section 5.2). -/
def eightNodeStar2D (x₀ : EuclideanSpace ℝ (Fin 2)) (h : ℝ) : Star2D 8 where
  center := x₀
  nodes := fun i ↦ x₀ + eightNodeOffsets h i
  weights := fun _ ↦ 1

/-- Definitional characterization of `eightNodeStar2D`. -/
theorem eightNodeStar2D_def (x₀ : EuclideanSpace ℝ (Fin 2)) (h : ℝ) :
    eightNodeStar2D x₀ h = ⟨x₀, fun i ↦ x₀ + eightNodeOffsets h i, fun _ ↦ 1⟩ := by
  rw [eightNodeStar2D]

/-- The `5 × 5` normal matrix `A` of `eightNodeStar2D x₀ h` is positive definite for `h ≠ 0`. -/
theorem posDef_normalMatrix2D_eightNodeStar2D (x₀ : EuclideanSpace ℝ (Fin 2)) {h : ℝ}
    (hh : h ≠ 0) :
    (normalMatrix2D (eightNodeStar2D x₀ h)).PosDef := by
  rw [posDef_normalMatrix2D_iff]
  intro d hd
  have h0 := hd 0
  have h1 := hd 1
  have h2 := hd 2
  have h3 := hd 3
  have h4 := hd 4
  simp only [eightNodeStar2D_def, offsetX2D_apply, offsetY2D_apply, eightNodeOffsets,
    PiLp.add_apply, add_sub_cancel_left, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul,
    dotProduct, Fin.sum_univ_five, taylorVec2D_zero, taylorVec2D_one, taylorVec2D_two,
    taylorVec2D_three, taylorVec2D_four] at h0 h1 h2 h3 h4
  have hh2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh
  have h2h : 2 * h ≠ 0 := mul_ne_zero two_ne_zero hh
  have hd2 : d 2 = 0 := (mul_eq_zero.mp (show h ^ 2 * d 2 = 0 by linarith)).resolve_left hh2
  have hd0 : d 0 = 0 := (mul_eq_zero.mp (show 2 * h * d 0 = 0 by linarith)).resolve_left h2h
  have hd3 : d 3 = 0 := (mul_eq_zero.mp (show h ^ 2 * d 3 = 0 by linarith)).resolve_left hh2
  have hd1 : d 1 = 0 := (mul_eq_zero.mp (show 2 * h * d 1 = 0 by linarith)).resolve_left h2h
  rw [hd0, hd1, hd2, hd3] at h4
  have hd4 : d 4 = 0 := (mul_eq_zero.mp (show h ^ 2 * d 4 = 0 by linarith)).resolve_left hh2
  ext a
  fin_cases a <;> assumption

/-- Closed-form `5 × 5` normal matrix `A` for `eightNodeStar2D x₀ h`. -/
theorem normalMatrix2D_eightNodeStar2D (x₀ : EuclideanSpace ℝ (Fin 2)) (h : ℝ) :
    normalMatrix2D (eightNodeStar2D x₀ h) =
      !![6 * h ^ 2, 0, 0, 0, 0;
         0, 6 * h ^ 2, 0, 0, 0;
         0, 0, 3 * h ^ 4 / 2, h ^ 4, 0;
         0, 0, h ^ 4, 3 * h ^ 4 / 2, 0;
         0, 0, 0, 0, 4 * h ^ 4] := by
  rw [normalMatrix2D_eq_sum]
  simp only [eightNodeStar2D_def, offsetX2D_apply, offsetY2D_apply, eightNodeOffsets,
    PiLp.add_apply, add_sub_cancel_left, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow,
    one_smul, Fin.sum_univ_eight]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.vecMulVec_apply, taylorVec2D_zero, taylorVec2D_one, taylorVec2D_two,
      taylorVec2D_three, taylorVec2D_four] <;>
    ring

/-- Closed-form inverse `A⁻¹` for the 8-node star `eightNodeStar2D x₀ h`. -/
def eightNodeInvMatrix (h : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![(6 * h ^ 2)⁻¹, 0, 0, 0, 0;
     0, (6 * h ^ 2)⁻¹, 0, 0, 0;
     0, 0, 6 / (5 * h ^ 4), -4 / (5 * h ^ 4), 0;
     0, 0, -4 / (5 * h ^ 4), 6 / (5 * h ^ 4), 0;
     0, 0, 0, 0, (4 * h ^ 4)⁻¹]

/-- Verification that `(normalMatrix2D (eightNodeStar2D x₀ h))⁻¹ = eightNodeInvMatrix h` when
`h ≠ 0`. -/
theorem inv_normalMatrix2D_eightNodeStar2D (x₀ : EuclideanSpace ℝ (Fin 2)) {h : ℝ} (hh : h ≠ 0) :
    (normalMatrix2D (eightNodeStar2D x₀ h))⁻¹ = eightNodeInvMatrix h := by
  rw [normalMatrix2D_eightNodeStar2D]
  refine Matrix.inv_eq_right_inv ?_
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [eightNodeInvMatrix] <;>
    field_simp [hh] <;> ring

/-- Exact positive Laplacian center weight `m_{0 0} = 12 / (5 h²)` on `eightNodeStar2D x₀ h`. -/
theorem gfdmLapCenterWeight2D_eightNodeStar2D (x₀ : EuclideanSpace ℝ (Fin 2)) {h : ℝ}
    (hh : h ≠ 0) :
    gfdmLapCenterWeight2D (eightNodeStar2D x₀ h) = 12 / (5 * h ^ 2) := by
  rw [gfdmLapCenterWeight2D_def, gfdmCenterWeights2D_def, Finset.sum_apply, Finset.sum_apply,
    ← Finset.sum_add_distrib]
  simp only [gfdmWeights2D_def]
  rw [inv_normalMatrix2D_eightNodeStar2D x₀ hh]
  simp [eightNodeStar2D_def, eightNodeOffsets, eightNodeInvMatrix, Fin.sum_univ_eight,
    taylorVec2D_def]
  field_simp [hh]
  ring

/-! ### 3. Joint Satisfiability Witness of Theorem 4.1 on a 9-Node Interior Cloud -/

/-- Coordinates of the `3 × 3` interior point cloud `{1/4, 1/2, 3/4}² ⊂ (0, 1)²`. -/
def gridPoint3x3 (j : Fin 9) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(1 + ((j.val % 3 : ℕ) : ℝ)) / 4, (1 + ((j.val / 3 : ℕ) : ℝ)) / 4]

/-- Neighbor map selecting the `8` other nodes of the `3 × 3` cloud around node `j`. -/
def gridNbr3x3 (j : Fin 9) (i : Fin 8) : Fin 9 :=
  ⟨if i.val < j.val then i.val else i.val + 1, by
    have hi := i.isLt
    have hj := j.isLt
    split_ifs <;> omega⟩

/-- Concrete `9`-node, `8`-neighbor-per-star interior 2D GFDM point cloud in `(0, 1)²`. -/
def gridCloud3x3 : Cloud2D 9 8 where
  points := gridPoint3x3
  nbr := gridNbr3x3
  weights := fun _ _ ↦ 1

/-- Every node of `gridCloud3x3` lies in the open interior `(0, 1) × (0, 1)`. -/
theorem gridCloud3x3_points_mem_interior (j : Fin 9) :
    gridCloud3x3.points j ∈ squareInterior 1 := by
  rw [mem_squareInterior_iff]
  fin_cases j <;>
    simp only [gridCloud3x3, gridPoint3x3, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_Ioo] <;>
    constructor <;> norm_num

/-- Every star of `gridCloud3x3` has a positive-definite `5 × 5` normal matrix. -/
theorem posDef_normalMatrix2D_gridCloud3x3 (j : Fin 9) :
    (normalMatrix2D (gridCloud3x3.star j)).PosDef := by
  rw [posDef_normalMatrix2D_iff]
  intro d hd
  have h_all : ∀ i : Fin 8,
      dotProduct (taylorVec2D (offsetX2D (gridCloud3x3.star j) i)
        (offsetY2D (gridCloud3x3.star j) i)) d = 0 := by
    intro i
    have hi := hd i
    simpa [gridCloud3x3] using hi
  fin_cases j
  · have h0 := h_all 0; have h1 := h_all 1; have h2 := h_all 2
    have h5 := h_all 5; have h3 := h_all 3
    simp only [gridCloud3x3, Cloud2D.star_def, offsetX2D_def, offsetY2D_def, gridPoint3x3,
      gridNbr3x3, dotProduct, Fin.sum_univ_five, taylorVec2D_def] at h0 h1 h2 h3 h5
    norm_num at h0 h1 h2 h3 h5
    ext a; fin_cases a <;> simp <;> linarith
  · have h0 := h_all 0; have h1 := h_all 1; have h3 := h_all 3
    have h6 := h_all 6; have h2 := h_all 2
    simp only [gridCloud3x3, Cloud2D.star_def, offsetX2D_def, offsetY2D_def, gridPoint3x3,
      gridNbr3x3, dotProduct, Fin.sum_univ_five, taylorVec2D_def] at h0 h1 h2 h3 h6
    norm_num at h0 h1 h2 h3 h6
    ext a; fin_cases a <;> simp <;> linarith
  · have h0 := h_all 0; have h1 := h_all 1; have h4 := h_all 4
    have h7 := h_all 7; have h2 := h_all 2
    simp only [gridCloud3x3, Cloud2D.star_def, offsetX2D_def, offsetY2D_def, gridPoint3x3,
      gridNbr3x3, dotProduct, Fin.sum_univ_five, taylorVec2D_def] at h0 h1 h2 h4 h7
    norm_num at h0 h1 h2 h4 h7
    ext a; fin_cases a <;> simp <;> linarith
  · have h3 := h_all 3; have h4 := h_all 4; have h0 := h_all 0
    have h5 := h_all 5; have h1 := h_all 1
    simp only [gridCloud3x3, Cloud2D.star_def, offsetX2D_def, offsetY2D_def, gridPoint3x3,
      gridNbr3x3, dotProduct, Fin.sum_univ_five, taylorVec2D_def] at h0 h1 h3 h4 h5
    norm_num at h0 h1 h3 h4 h5
    ext a; fin_cases a <;> simp <;> linarith
  · have h3 := h_all 3; have h4 := h_all 4; have h1 := h_all 1
    have h6 := h_all 6; have h0 := h_all 0
    simp only [gridCloud3x3, Cloud2D.star_def, offsetX2D_def, offsetY2D_def, gridPoint3x3,
      gridNbr3x3, dotProduct, Fin.sum_univ_five, taylorVec2D_def] at h0 h1 h3 h4 h6
    norm_num at h0 h1 h3 h4 h6
    ext a; fin_cases a <;> simp <;> linarith
  · have h3 := h_all 3; have h4 := h_all 4; have h2 := h_all 2
    have h7 := h_all 7; have h0 := h_all 0
    simp only [gridCloud3x3, Cloud2D.star_def, offsetX2D_def, offsetY2D_def, gridPoint3x3,
      gridNbr3x3, dotProduct, Fin.sum_univ_five, taylorVec2D_def] at h0 h2 h3 h4 h7
    norm_num at h0 h2 h3 h4 h7
    ext a; fin_cases a <;> simp <;> linarith
  · have h6 := h_all 6; have h7 := h_all 7; have h0 := h_all 0
    have h3 := h_all 3; have h1 := h_all 1
    simp only [gridCloud3x3, Cloud2D.star_def, offsetX2D_def, offsetY2D_def, gridPoint3x3,
      gridNbr3x3, dotProduct, Fin.sum_univ_five, taylorVec2D_def] at h0 h1 h3 h6 h7
    norm_num at h0 h1 h3 h6 h7
    ext a; fin_cases a <;> simp <;> linarith
  · have h6 := h_all 6; have h7 := h_all 7; have h1 := h_all 1
    have h4 := h_all 4; have h0 := h_all 0
    simp only [gridCloud3x3, Cloud2D.star_def, offsetX2D_def, offsetY2D_def, gridPoint3x3,
      gridNbr3x3, dotProduct, Fin.sum_univ_five, taylorVec2D_def] at h0 h1 h4 h6 h7
    norm_num at h0 h1 h4 h6 h7
    ext a; fin_cases a <;> simp <;> linarith
  · have h6 := h_all 6; have h7 := h_all 7; have h2 := h_all 2
    have h5 := h_all 5; have h0 := h_all 0
    simp only [gridCloud3x3, Cloud2D.star_def, offsetX2D_def, offsetY2D_def, gridPoint3x3,
      gridNbr3x3, dotProduct, Fin.sum_univ_five, taylorVec2D_def] at h0 h2 h5 h6 h7
    norm_num at h0 h2 h5 h6 h7
    ext a; fin_cases a <;> simp <;> linarith

private def gridStarDamping3x3 : ℝ :=
  1 + Finset.univ.sup' Finset.univ_nonempty fun j : Fin 9 ↦
    |gfdmLapCenterWeight2D (gridCloud3x3.star j)| +
      ∑ i : Fin 8, |gfdmLapWeight2D (gridCloud3x3.star j) i|

private lemma gridStarDamping3x3_pos : 0 < gridStarDamping3x3 := by
  rw [gridStarDamping3x3]
  have hnonneg : 0 ≤ Finset.univ.sup' Finset.univ_nonempty fun j : Fin 9 ↦
      |gfdmLapCenterWeight2D (gridCloud3x3.star j)| +
        ∑ i : Fin 8, |gfdmLapWeight2D (gridCloud3x3.star j) i| := by
    have h0 : 0 ≤ |gfdmLapCenterWeight2D (gridCloud3x3.star 0)| +
        ∑ i : Fin 8, |gfdmLapWeight2D (gridCloud3x3.star 0) i| := by positivity
    exact h0.trans (Finset.le_sup' (fun j : Fin 9 ↦
      |gfdmLapCenterWeight2D (gridCloud3x3.star j)| +
        ∑ i : Fin 8, |gfdmLapWeight2D (gridCloud3x3.star j) i|) (Finset.mem_univ 0))
  linarith

private def gridStep3x3 : ℝ :=
  2 / (2 * gridStarDamping3x3 + 1)

private lemma gridStep3x3_pos : 0 < gridStep3x3 := by
  have hd := gridStarDamping3x3_pos
  rw [gridStep3x3]
  positivity

/-- **Joint Satisfiability Witness for Theorem 4.1**: on `gridCloud3x3` (`N = 9, s = 8`),
there exist positive damping `δ_star` and time-step `Δt` such that every star has a
positive-definite normal matrix, `IsAdmissibleStep2D` holds uniformly across all stars,
`IsSolowClassicalSolution2D` holds, `IsGFDMScheme2D` holds for `gfdmOrbit2D`, and
`solow_gfdm_convergence_of_classical` applies non-vacuously. -/
theorem joint_theorem31_witness :
    ∃ δ_star Δt : ℝ, 0 < δ_star ∧ 0 < Δt ∧
      (∀ j : Fin 9, (normalMatrix2D (gridCloud3x3.star j)).PosDef) ∧
      (∀ j : Fin 9, IsAdmissibleStep2D
        (gfdmLapCenterWeight2D (gridCloud3x3.star j))
        (solowPhi1 (gridCloud3x3.star j) 0 δ_star 0 1 (fun _ ↦ 1))
        (solowPhi2 (gridCloud3x3.star j) 0 1 (fun _ ↦ 1))
        Δt) ∧
      IsSolowClassicalSolution2D 1 1 0 δ_star
        (fun _ ↦ 0) (fun _ _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ _ ↦ 0) (fun _ _ ↦ 1) ∧
      IsGFDMScheme2D gridCloud3x3 Δt 0 δ_star 0
        (fun _ ↦ 0) (fun _ _ ↦ 0)
        (fun n ↦ (gfdmOrbit2D gridCloud3x3 Δt 0 δ_star 0
          (fun _ ↦ 0) (fun _ _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1) n).1)
        (fun n ↦ (gfdmOrbit2D gridCloud3x3 Δt 0 δ_star 0
          (fun _ ↦ 0) (fun _ _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1) n).2) := by
  refine ⟨gridStarDamping3x3, gridStep3x3, gridStarDamping3x3_pos, gridStep3x3_pos,
    posDef_normalMatrix2D_gridCloud3x3, ?_, ?_, ?_⟩
  · intro j
    have hsup : |gfdmLapCenterWeight2D (gridCloud3x3.star j)| +
        ∑ i : Fin 8, |gfdmLapWeight2D (gridCloud3x3.star j) i| ≤
        gridStarDamping3x3 - 1 := by
      have hle := Finset.le_sup' (fun p : Fin 9 ↦
        |gfdmLapCenterWeight2D (gridCloud3x3.star p)| +
          ∑ i : Fin 8, |gfdmLapWeight2D (gridCloud3x3.star p) i|) (Finset.mem_univ j)
      rw [gridStarDamping3x3]
      linarith
    have hphi1 : solowPhi1 (gridCloud3x3.star j) 0 gridStarDamping3x3 0 1 (fun _ ↦ 1) =
        gridStarDamping3x3 := by
      rw [solowPhi1_def]
      ring
    have hphi2 : solowPhi2 (gridCloud3x3.star j) 0 1 (fun _ ↦ 1) =
        ∑ i : Fin 8, |gfdmLapWeight2D (gridCloud3x3.star j) i| := by
      rw [solowPhi2_def]
      simp
    have hhip1 : 1 ≤ gfdmLapCenterWeight2D (gridCloud3x3.star j) +
        solowPhi1 (gridCloud3x3.star j) 0 gridStarDamping3x3 0 1 (fun _ ↦ 1) -
        solowPhi2 (gridCloud3x3.star j) 0 1 (fun _ ↦ 1) := by
      rw [hphi1, hphi2]
      have habs : -|gfdmLapCenterWeight2D (gridCloud3x3.star j)| ≤
          gfdmLapCenterWeight2D (gridCloud3x3.star j) := neg_abs_le _
      linarith
    have hsum_le : gfdmLapCenterWeight2D (gridCloud3x3.star j) +
        solowPhi1 (gridCloud3x3.star j) 0 gridStarDamping3x3 0 1 (fun _ ↦ 1) +
        solowPhi2 (gridCloud3x3.star j) 0 1 (fun _ ↦ 1) ≤ 2 * gridStarDamping3x3 - 1 := by
      rw [hphi1, hphi2]
      have habs : gfdmLapCenterWeight2D (gridCloud3x3.star j) ≤
          |gfdmLapCenterWeight2D (gridCloud3x3.star j)| := le_abs_self _
      linarith
    have hd := gridStarDamping3x3_pos
    have hsum_pos : 0 < gfdmLapCenterWeight2D (gridCloud3x3.star j) +
        solowPhi1 (gridCloud3x3.star j) 0 gridStarDamping3x3 0 1 (fun _ ↦ 1) +
        solowPhi2 (gridCloud3x3.star j) 0 1 (fun _ ↦ 1) := by
      have hphi2_nn := solowPhi2_nonneg (gridCloud3x3.star j) 0 1 (fun _ ↦ 1)
      linarith
    rw [isAdmissibleStep2D_def]
    refine ⟨by linarith, ?_⟩
    rw [gridStep3x3, div_lt_div_iff₀ (by positivity) hsum_pos]
    nlinarith
  · exact isSolowClassicalSolution2D_const_equilibrium 1 1 0 gridStarDamping3x3 0 1
      (fun _ ↦ 0) (by ring)
  · exact isGFDMScheme2D_gfdmOrbit2D gridCloud3x3 gridStep3x3_pos.ne' 0 gridStarDamping3x3 0
      (fun _ ↦ 0) (fun _ _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1)

/-! ### 4. Compiling Counterexamples for `README.md#formalization-notes` -/

/-- Counterexample to Section 2 line 105 (`Λ := ∑ w_i c_i c_iᵀ` without `w_i^2`): for
`symmetricStar1D 0 1` with weights `![2, 2]`, the unsquared sum equals `2⁻¹ • normalMatrix1D S`,
so plugging `(∑ w_i c_i c_iᵀ)⁻¹` into line 106 fails to minimize `weightedQuadError1D`. -/
theorem erratum_1D_normal_matrix_unsquared :
    let S : Star1D 2 := ⟨0, ![-1, 1], ![2, 2]⟩
    let Λ_unsquared : Matrix (Fin 2) (Fin 2) ℝ :=
      ∑ i : Fin 2, (S.weights i) •
        Matrix.vecMulVec (taylorVec1D (offset1D S i)) (taylorVec1D (offset1D S i))
    Λ_unsquared ≠ normalMatrix1D S ∧
      ∃ d_err : Fin 2 → ℝ,
        d_err = ∑ i : Fin 2, (S.weights i ^ 2 * (1 : ℝ)) •
          (Λ_unsquared⁻¹ *ᵥ taylorVec1D (offset1D S i)) ∧
        weightedQuadError1D S 0 ![1, 1] ![0, 2] < weightedQuadError1D S 0 ![1, 1] d_err := by
  intro S Λ_unsquared
  have hΛ_un : Λ_unsquared = !![4, 0; 0, 1] := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Λ_unsquared, S, taylorVec1D_def, Fin.sum_univ_two] <;> norm_num
  have hΛ_sq : normalMatrix1D S = !![8, 0; 0, 2] := by
    rw [normalMatrix1D_eq_sum]
    simp only [S, offset1D_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.vecMulVec_apply, taylorVec1D_zero, taylorVec1D_one] <;> norm_num
  have hinv : Λ_unsquared⁻¹ = !![(4 : ℝ)⁻¹, 0; 0, 1] := by
    rw [hΛ_un]
    refine Matrix.inv_eq_right_inv ?_
    ext a b
    fin_cases a <;> fin_cases b <;> simp
  refine ⟨?_, ?_⟩
  · intro heq
    rw [hΛ_un, hΛ_sq] at heq
    have h00 := congr_fun (congr_fun heq 0) 0
    norm_num at h00
  · refine ⟨∑ i : Fin 2, (S.weights i ^ 2 * (1 : ℝ)) •
        (Λ_unsquared⁻¹ *ᵥ taylorVec1D (offset1D S i)), rfl, ?_⟩
    simp only [weightedQuadError1D_def, hinv, S, offset1D_apply, taylorVec1D_def,
      Fin.sum_univ_two, dotProduct]
    norm_num

/-- Counterexample to Section 3 line 188: entry `(5, 2)` (0-indexed `(4, 1)`) of `W` is
`h₂ k₂ w₂²`, not `h₂ k₂ w_s²` when `w₂ ≠ w_s` and `h₂ k₂ ≠ 0`. -/
theorem erratum_2D_weight_matrix_entry_5_2 :
    let S : Star2D 3 :=
      ⟨WithLp.toLp 2 ![0, 0],
       ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![0, 1]],
       ![1, 1, 2]⟩
    gfdmWeightMatrix2D S 4 1 ≠
      offsetX2D S 1 * offsetY2D S 1 * S.weights 2 ^ 2 := by
  intro S
  simp only [gfdmWeightMatrix2D_apply, S, offsetX2D_apply, offsetY2D_apply, taylorVec2D_four,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_fin_one,
    sub_zero]
  norm_num

/-- Counterexample to Section 4 line 280: `∑_{k=0}^n ρ^k` is bounded by `(n + 1) e^{T L_A}`,
not `e^{T L_A}` when `n ≥ 1` and `ρ = 1`. -/
theorem erratum_geom_sum_bound_missing_factor :
    let n : ℕ := 1
    let ρ : ℝ := 1
    let T : ℝ := 0
    let τ : ℝ := 1
    τ * Real.exp (T * 0) < τ * ∑ k ∈ Finset.range (n + 1), ρ ^ k := by
  norm_num

private lemma gfdmWeights2D_eightNodeStar2D_one (i : Fin 8) (a : Fin 5) :
    gfdmWeights2D (eightNodeStar2D (WithLp.toLp 2 ![0, 0]) 1) i a =
      (eightNodeInvMatrix 1 *ᵥ
        taylorVec2D (offsetX2D (eightNodeStar2D (WithLp.toLp 2 ![0, 0]) 1) i)
          (offsetY2D (eightNodeStar2D (WithLp.toLp 2 ![0, 0]) 1) i)) a := by
  rw [gfdmWeights2D_def, inv_normalMatrix2D_eightNodeStar2D _ one_ne_zero]
  simp [eightNodeStar2D_def]

private lemma sum_eightNodeStar2D_one_eval (g : Fin 8 → (Fin 5 → ℝ) → ℝ) :
    ∑ i : Fin 8, g i (gfdmWeights2D (eightNodeStar2D (WithLp.toLp 2 ![0, 0]) 1) i) =
      g 0 (eightNodeInvMatrix 1 *ᵥ taylorVec2D 1 0) +
      g 1 (eightNodeInvMatrix 1 *ᵥ taylorVec2D (-1) 0) +
      g 2 (eightNodeInvMatrix 1 *ᵥ taylorVec2D 0 1) +
      g 3 (eightNodeInvMatrix 1 *ᵥ taylorVec2D 0 (-1)) +
      g 4 (eightNodeInvMatrix 1 *ᵥ taylorVec2D 1 1) +
      g 5 (eightNodeInvMatrix 1 *ᵥ taylorVec2D (-1) 1) +
      g 6 (eightNodeInvMatrix 1 *ᵥ taylorVec2D 1 (-1)) +
      g 7 (eightNodeInvMatrix 1 *ᵥ taylorVec2D (-1) (-1)) := by
  have hw : ∀ i, gfdmWeights2D (eightNodeStar2D (WithLp.toLp 2 ![0, 0]) 1) i =
      eightNodeInvMatrix 1 *ᵥ
        taylorVec2D (offsetX2D (eightNodeStar2D (WithLp.toLp 2 ![0, 0]) 1) i)
          (offsetY2D (eightNodeStar2D (WithLp.toLp 2 ![0, 0]) 1) i) := fun i ↦
    funext fun a ↦ gfdmWeights2D_eightNodeStar2D_one i a
  simp_rw [hw]
  simp only [eightNodeStar2D_def, offsetX2D_apply, offsetY2D_apply, eightNodeOffsets,
    Fin.sum_univ_eight, PiLp.add_apply, add_sub_cancel_left]
  norm_num [Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one]

private lemma gfdmCenterWeights2D_eightNodeStar2D_one_zero :
    gfdmCenterWeights2D (eightNodeStar2D (WithLp.toLp 2 ![0, 0]) 1) 0 = 0 := by
  rw [gfdmCenterWeights2D_def, Finset.sum_apply,
    sum_eightNodeStar2D_one_eval (g := fun _ w ↦ w 0)]
  norm_num [eightNodeInvMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_five,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
    taylorVec2D_def]

private lemma gfdmCenterWeights2D_eightNodeStar2D_one_one :
    gfdmCenterWeights2D (eightNodeStar2D (WithLp.toLp 2 ![0, 0]) 1) 1 = 0 := by
  rw [gfdmCenterWeights2D_def, Finset.sum_apply,
    sum_eightNodeStar2D_one_eval (g := fun _ w ↦ w 1)]
  norm_num [eightNodeInvMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_five,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
    taylorVec2D_def]

/-- Counterexample to Section 4 lines 306, 318, and 324: the literal expression
`solowPhi1PaperLiteral` differs from the true diagonal coefficient `solowPhi1` in
`error_k_one_step_eq`. -/
theorem erratum_phi1_paper_literal_ne_solowPhi1 :
    let S := eightNodeStar2D (WithLp.toLp 2 ![0, 0]) 1
    let A : Fin 8 → ℝ := fun _ ↦ 1
    let Abar : Fin 8 → ℝ := fun i ↦ offsetX2D S i ^ 2
    solowPhi1PaperLiteral S 1 1 0 0 A Abar ≠ solowPhi1 S 1 1 0 0 Abar := by
  intro S A Abar
  have hquad : Abar = fun i ↦
      (0 : ℝ) + dotProduct (taylorVec2D (offsetX2D S i) (offsetY2D S i)) ![0, 0, 2, 0, 0] := by
    ext i
    simp [Abar, dotProduct, Fin.sum_univ_five, taylorVec2D_def]
  have hlap : gfdmLap2D S 0 Abar = 2 := by
    rw [hquad, gfdmLap2D_quadratic (posDef_normalMatrix2D_eightNodeStar2D _ one_ne_zero)]
    norm_num
  have hdx0 : gfdmCenterWeights2D S 0 = 0 := gfdmCenterWeights2D_eightNodeStar2D_one_zero
  have hdx1 : gfdmCenterWeights2D S 1 = 0 := gfdmCenterWeights2D_eightNodeStar2D_one_one
  rw [solowPhi1PaperLiteral_def, solowPhi1_def, hlap, hdx0, hdx1]
  norm_num

/-- Counterexample to Section 4 lines 325–326: the literal `Ψ` expression in lines 325–326
(with `-χ m_{00} k^n_0` and `k^n_0` inside the sums) differs from `solowPsi`. -/
theorem erratum_psi_paper_literal_ne_solowPsi :
    let S := eightNodeStar2D (WithLp.toLp 2 ![0, 0]) 1
    let k : Fin 8 → ℝ := fun i ↦ if i = 0 then 1 else 0
    let psiLiteral : ℝ :=
      |(0 : ℝ) - 1 * gfdmCenterWeights2D S 0 ^ 2 * 1 - 1 * gfdmCenterWeights2D S 1 ^ 2 * 1 +
          1 * gfdmCenterWeights2D S 0 * ∑ i : Fin 8, gfdmWeights2D S i 0 * k i +
          1 * gfdmCenterWeights2D S 1 * ∑ i : Fin 8, gfdmWeights2D S i 1 * k i -
          1 * gfdmLapCenterWeight2D S * 1| +
        |1 * gfdmCenterWeights2D S 0 * 1| * ∑ i : Fin 8, |gfdmWeights2D S i 0| +
        |1 * gfdmCenterWeights2D S 1 * 1| * ∑ i : Fin 8, |gfdmWeights2D S i 1| +
        |1 * ∑ i : Fin 8, gfdmWeights2D S i 0 * (1 : ℝ)| * ∑ i : Fin 8, |gfdmWeights2D S i 0| +
        |1 * ∑ i : Fin 8, gfdmWeights2D S i 1 * (1 : ℝ)| * ∑ i : Fin 8, |gfdmWeights2D S i 1| +
        |1 * (1 : ℝ)| * ∑ i : Fin 8, |gfdmLapWeight2D S i|
    psiLiteral ≠ solowPsi S 1 (fun _ ↦ 0) 1 k := by
  intro S k psiLiteral
  have hm00 : gfdmLapCenterWeight2D S = 12 / 5 := by
    simpa [S] using gfdmLapCenterWeight2D_eightNodeStar2D (WithLp.toLp 2 ![0, 0]) one_ne_zero
  have hdx0 : gfdmCenterWeights2D S 0 = 0 := gfdmCenterWeights2D_eightNodeStar2D_one_zero
  have hdx1 : gfdmCenterWeights2D S 1 = 0 := gfdmCenterWeights2D_eightNodeStar2D_one_one
  have hsum0_one : ∑ i : Fin 8, gfdmWeights2D S i 0 * (1 : ℝ) = 0 := by
    simpa [gfdmCenterWeights2D_def, Finset.sum_apply] using hdx0
  have hsum1_one : ∑ i : Fin 8, gfdmWeights2D S i 1 * (1 : ℝ) = 0 := by
    simpa [gfdmCenterWeights2D_def, Finset.sum_apply] using hdx1
  have hsum0_k : ∑ i : Fin 8, gfdmWeights2D S i 0 * k i = 1 / 6 := by
    dsimp only [S]
    rw [sum_eightNodeStar2D_one_eval (g := fun i w ↦ w 0 * k i)]
    norm_num [eightNodeInvMatrix, k, Matrix.mulVec, dotProduct, Fin.sum_univ_five,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
      taylorVec2D_def]
  have hsum1_k : ∑ i : Fin 8, gfdmWeights2D S i 1 * k i = 0 := by
    dsimp only [S]
    rw [sum_eightNodeStar2D_one_eval (g := fun i w ↦ w 1 * k i)]
    norm_num [eightNodeInvMatrix, k, Matrix.mulVec, dotProduct, Fin.sum_univ_five,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
      taylorVec2D_def]
  have hsum_abs0 : ∑ i : Fin 8, |gfdmWeights2D S i 0| = 1 := by
    dsimp only [S]
    rw [sum_eightNodeStar2D_one_eval (g := fun _ w ↦ |w 0|)]
    norm_num [eightNodeInvMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_five,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
      taylorVec2D_def]
  dsimp only [psiLiteral]
  rw [solowPsi_def, hm00, hdx0, hdx1, hsum0_one, hsum1_one, hsum0_k, hsum1_k, hsum_abs0]
  norm_num

/-- Counterexample to Section 4 line 330 (`k̃^{n+1} ≤ k̃^n |1 - Δt(m_{00} + Φ₁)| + Δt Φ₂`):
dropping `k̃^n` on `Δt Φ₂` underestimates the actual bound `k̃^n(|1 - Δt(m_{00} + Φ₁)| + Δt Φ₂)`
whenever `k̃^n > 1` and `Δt Φ₂ > 0`. -/
theorem erratum_line330_missing_factor_and_coupling :
    let ktilde : ℝ := 10
    let Δt : ℝ := 1 / 10
    let m₀₀ : ℝ := 1
    let Φ₁ : ℝ := 0
    let Φ₂ : ℝ := 1
    ktilde * |1 - Δt * (m₀₀ + Φ₁)| + Δt * Φ₂ <
      ktilde * (|1 - Δt * (m₀₀ + Φ₁)| + Δt * Φ₂) := by
  norm_num

end

end Papers.arxiv_2402_02197
