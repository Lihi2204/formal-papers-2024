module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nanyi Zheng, Xiaofeng Cai, Jing-Mei Qiu,
   Jianxian Qiu, "Non-splitting Eulerian-Lagrangian WENO schemes for two-dimensional nonlinear
   convection-diffusion equations", arXiv:2406.01479, https://arxiv.org/abs/2406.01479. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.IMEXRungeKutta

/-!
# IMEX and Explicit Runge--Kutta Butcher Tableaus and Convective CFL Time Step

Formalization of the `IMEX(1,1,1)` (reusing `ars111Tableau`), `IMEX(1,2,2)`, explicit `RK3`, and
`IMEX(2,3,3)` Butcher tableaus, their stage-order and DIRK-explicit structural properties, and the
convective CFL time-step formula (`arXiv:2406.01479v1`, Section 2.2.3 and Section 3).

## Main declarations

* `Papers.arxiv_2406_01479.imex111Tableau`, `Papers.arxiv_2406_01479.imex122Tableau`,
  `Papers.arxiv_2406_01479.kuttaRK3Tableau`, `Papers.arxiv_2406_01479.imex233Gamma`,
  `Papers.arxiv_2406_01479.imex233Tableau`, `Papers.arxiv_2406_01479.convectiveCFLStep`.

## Source correspondence

* `method.tex` (lines 399--474, Section 2.2.3 `\label{sec:IMEX}`):
  `imex111Tableau` (`IMEX(1,1,1)`) and `imex122Tableau` (`IMEX(1,2,2)`).
* `numerical.tex` (lines 1--38):
  `convectiveCFLStep` (Eq. `\label{eq:time_steps_linear}`), `kuttaRK3Tableau`, `imex233Gamma`,
  and `imex233Tableau`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_01479

/-- First-order forward-backward Euler IMEX Runge--Kutta tableau `IMEX(1,1,1)` (`method.tex`,
lines 399--417), coinciding with `ars111Tableau`. -/
noncomputable abbrev imex111Tableau : IMEXButcherTableau 2 := ars111Tableau

section TableausAndCFL

/-- Two-stage second-order midpoint IMEX Runge--Kutta tableau `IMEX(1,2,2)` (Section 2.2.3 of
`arXiv:2406.01479v1`). -/
noncomputable def imex122Tableau : IMEXButcherTableau 2 where
  implicit :=
    { matrix := Matrix.of fun i j ↦ match i.1, j.1 with | 1, 1 => 1 / 2 | _, _ => 0
      weights := fun i ↦ match i.1 with | 0 => 0 | _ => 1
      nodes := fun i ↦ match i.1 with | 0 => 0 | _ => 1 / 2 }
  explicit :=
    { matrix := Matrix.of fun i j ↦ match i.1, j.1 with | 1, 0 => 1 / 2 | _, _ => 0
      weights := fun i ↦ match i.1 with | 0 => 0 | _ => 1
      nodes := fun i ↦ match i.1 with | 0 => 0 | _ => 1 / 2 }

lemma imex122Tableau_def :
    imex122Tableau =
      ⟨⟨Matrix.of fun i j ↦ match i.1, j.1 with | 1, 1 => 1 / 2 | _, _ => 0,
        fun i ↦ match i.1 with | 0 => 0 | _ => 1,
        fun i ↦ match i.1 with | 0 => 0 | _ => 1 / 2⟩,
       ⟨Matrix.of fun i j ↦ match i.1, j.1 with | 1, 0 => 1 / 2 | _, _ => 0,
        fun i ↦ match i.1 with | 0 => 0 | _ => 1,
        fun i ↦ match i.1 with | 0 => 0 | _ => 1 / 2⟩⟩ := rfl

@[simp, grind =] lemma imex122Tableau_implicit_matrix_one_one :
    imex122Tableau.implicit.matrix 1 1 = 1 / 2 := rfl
@[simp, grind =] lemma imex122Tableau_explicit_matrix_one_zero :
    imex122Tableau.explicit.matrix 1 0 = 1 / 2 := rfl
@[simp, grind =] lemma imex122Tableau_implicit_weights_zero :
    imex122Tableau.implicit.weights 0 = 0 := rfl
@[simp, grind =] lemma imex122Tableau_implicit_weights_one :
    imex122Tableau.implicit.weights 1 = 1 := rfl
@[simp, grind =] lemma imex122Tableau_implicit_nodes_zero :
    imex122Tableau.implicit.nodes 0 = 0 := rfl
@[simp, grind =] lemma imex122Tableau_implicit_nodes_one :
    imex122Tableau.implicit.nodes 1 = 1 / 2 := rfl
theorem imex122Tableau_hasSharedNodes : imex122Tableau.HasSharedNodes := rfl
theorem imex122Tableau_isNodeConsistent : imex122Tableau.IsNodeConsistent := by
  rw [IMEXButcherTableau.isNodeConsistent_iff, ButcherTableau.isNodeConsistent_iff,
    ButcherTableau.isNodeConsistent_iff]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, imex122Tableau_hasSharedNodes⟩ <;>
    fin_cases i <;> simp [Fin.sum_univ_two, imex122Tableau, Matrix.of_apply]
theorem imex122Tableau_isDIRKExplicit : imex122Tableau.IsDIRKExplicit := by
  rw [IMEXButcherTableau.isDIRKExplicit_iff, ButcherTableau.isDiagonallyImplicit_iff,
    ButcherTableau.isExplicit_iff]
  refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩ <;> fin_cases i <;> fin_cases j <;>
    simp_all [imex122Tableau, Matrix.of_apply]
theorem imex122Tableau_isIMEXOrderTwo : imex122Tableau.IsIMEXOrderTwo := by
  rw [IMEXButcherTableau.isIMEXOrderTwo_iff, ButcherTableau.isOrderTwo_iff,
    ButcherTableau.isOrderOne_iff, ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderOne_iff]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp [Fin.sum_univ_two, imex122Tableau]
theorem not_imex122Tableau_isIMEXOrderThree : ¬ imex122Tableau.IsIMEXOrderThree := by
  intro h
  have h1 := (IMEXButcherTableau.isIMEXOrderThree_iff_of_hasSharedNodes
    imex122Tableau_hasSharedNodes).mp h |>.1
  rw [ButcherTableau.isOrderThree_iff] at h1
  have h2 := h1.2.1; simp [Fin.sum_univ_two] at h2; norm_num at h2
theorem not_imex122Tableau_isStifflyAccurate : ¬ imex122Tableau.IsStifflyAccurate := by
  intro h; rw [IMEXButcherTableau.isStifflyAccurate_iff, ButcherTableau.isStifflyAccurate_iff] at h
  have h1 := h.1 1; simp at h1

/-- Classical 3-stage third-order Kutta explicit Runge--Kutta tableau `RK3` (`numerical.tex`,
lines 8--14). -/
noncomputable def kuttaRK3Tableau : ButcherTableau 3 where
  matrix := Matrix.of fun i j ↦ match i.1, j.1 with
    | 1, 0 => 1 / 2 | 2, 0 => -1 | 2, 1 => 2 | _, _ => 0
  weights := fun i ↦ match i.1 with | 0 => 1 / 6 | 1 => 2 / 3 | _ => 1 / 6
  nodes := fun i ↦ match i.1 with | 0 => 0 | 1 => 1 / 2 | _ => 1

lemma kuttaRK3Tableau_def :
    kuttaRK3Tableau =
      ⟨Matrix.of fun i j ↦ match i.1, j.1 with
          | 1, 0 => 1 / 2 | 2, 0 => -1 | 2, 1 => 2 | _, _ => 0,
        fun i ↦ match i.1 with | 0 => 1 / 6 | 1 => 2 / 3 | _ => 1 / 6,
        fun i ↦ match i.1 with | 0 => 0 | 1 => 1 / 2 | _ => 1⟩ := rfl

@[simp, grind =] lemma kuttaRK3Tableau_matrix_one_zero : kuttaRK3Tableau.matrix 1 0 = 1 / 2 := rfl
@[simp, grind =] lemma kuttaRK3Tableau_matrix_two_zero : kuttaRK3Tableau.matrix 2 0 = -1 := rfl
@[simp, grind =] lemma kuttaRK3Tableau_matrix_two_one : kuttaRK3Tableau.matrix 2 1 = 2 := rfl
@[simp, grind =] lemma kuttaRK3Tableau_weights_zero : kuttaRK3Tableau.weights 0 = 1 / 6 := rfl
@[simp, grind =] lemma kuttaRK3Tableau_weights_one : kuttaRK3Tableau.weights 1 = 2 / 3 := rfl
@[simp, grind =] lemma kuttaRK3Tableau_weights_two : kuttaRK3Tableau.weights 2 = 1 / 6 := rfl
@[simp, grind =] lemma kuttaRK3Tableau_nodes_zero : kuttaRK3Tableau.nodes 0 = 0 := rfl
@[simp, grind =] lemma kuttaRK3Tableau_nodes_one : kuttaRK3Tableau.nodes 1 = 1 / 2 := rfl
@[simp, grind =] lemma kuttaRK3Tableau_nodes_two : kuttaRK3Tableau.nodes 2 = 1 := rfl

theorem kuttaRK3Tableau_isExplicit : kuttaRK3Tableau.IsExplicit := by
  rw [ButcherTableau.isExplicit_iff]
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [kuttaRK3Tableau]

theorem kuttaRK3Tableau_isNodeConsistent : kuttaRK3Tableau.IsNodeConsistent := by
  rw [ButcherTableau.isNodeConsistent_iff]
  intro i; fin_cases i <;> simp [Fin.sum_univ_three, kuttaRK3Tableau]; norm_num

theorem kuttaRK3Tableau_isOrderThree : kuttaRK3Tableau.IsOrderThree := by
  rw [ButcherTableau.isOrderThree_iff, ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderOne_iff]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [Fin.sum_univ_three] <;> norm_num [kuttaRK3Tableau]

/-- Crouzeix–Ascher–Ruuth–Spiteri parameter `γ = (3 + √3) / 6` for `IMEX(2,3,3)`. -/
noncomputable def imex233Gamma : ℝ := (3 + Real.sqrt 3) / 6

lemma imex233Gamma_def : imex233Gamma = (3 + Real.sqrt 3) / 6 := rfl

theorem imex233Gamma_gt_half : (1 / 2 : ℝ) < imex233Gamma := by
  rw [imex233Gamma_def]; linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
theorem imex233Gamma_pos : 0 < imex233Gamma := lt_trans (by norm_num) imex233Gamma_gt_half
theorem imex233Gamma_lt_one : imex233Gamma < 1 := by
  rw [imex233Gamma_def]
  have hsq : Real.sqrt 3 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith
theorem imex233Gamma_quad : 6 * imex233Gamma ^ 2 - 6 * imex233Gamma + 1 = 0 := by
  rw [imex233Gamma_def]; have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ring_nf; rw [hsq]; ring

/-- Three-stage third-order DIRK–explicit IMEX Runge--Kutta tableau `IMEX(2,3,3)` (`numerical.tex`,
lines 18--37) with parameter `γ = (3 + √3) / 6`. -/
noncomputable def imex233Tableau : IMEXButcherTableau 3 where
  implicit :=
    { matrix := Matrix.of fun i j ↦ match i.1, j.1 with
        | 1, 1 => imex233Gamma | 2, 1 => 1 - 2 * imex233Gamma | 2, 2 => imex233Gamma | _, _ => 0
      weights := fun i ↦ match i.1 with | 0 => 0 | 1 => 1 / 2 | _ => 1 / 2
      nodes := fun i ↦ match i.1 with | 0 => 0 | 1 => imex233Gamma | _ => 1 - imex233Gamma }
  explicit :=
    { matrix := Matrix.of fun i j ↦ match i.1, j.1 with
        | 1, 0 => imex233Gamma | 2, 0 => imex233Gamma - 1
        | 2, 1 => 2 * (1 - imex233Gamma) | _, _ => 0
      weights := fun i ↦ match i.1 with | 0 => 0 | 1 => 1 / 2 | _ => 1 / 2
      nodes := fun i ↦ match i.1 with | 0 => 0 | 1 => imex233Gamma | _ => 1 - imex233Gamma }

lemma imex233Tableau_def :
    imex233Tableau =
      ⟨⟨Matrix.of fun i j ↦ match i.1, j.1 with
          | 1, 1 => imex233Gamma | 2, 1 => 1 - 2 * imex233Gamma | 2, 2 => imex233Gamma | _, _ => 0,
        fun i ↦ match i.1 with | 0 => 0 | 1 => 1 / 2 | _ => 1 / 2,
        fun i ↦ match i.1 with | 0 => 0 | 1 => imex233Gamma | _ => 1 - imex233Gamma⟩,
       ⟨Matrix.of fun i j ↦ match i.1, j.1 with
          | 1, 0 => imex233Gamma | 2, 0 => imex233Gamma - 1
          | 2, 1 => 2 * (1 - imex233Gamma) | _, _ => 0,
        fun i ↦ match i.1 with | 0 => 0 | 1 => 1 / 2 | _ => 1 / 2,
        fun i ↦ match i.1 with | 0 => 0 | 1 => imex233Gamma | _ => 1 - imex233Gamma⟩⟩ := rfl

@[simp, grind =] lemma imex233Tableau_implicit_diag_succ (i : Fin 2) :
    imex233Tableau.implicit.matrix i.succ i.succ = imex233Gamma := by fin_cases i <;> rfl
@[simp, grind =] lemma imex233Tableau_implicit_col_zero (i : Fin 3) :
    imex233Tableau.implicit.matrix i 0 = 0 := by fin_cases i <;> rfl
theorem imex233Tableau_hasSharedNodes : imex233Tableau.HasSharedNodes := rfl
theorem imex233Tableau_isNodeConsistent : imex233Tableau.IsNodeConsistent := by
  rw [IMEXButcherTableau.isNodeConsistent_iff, ButcherTableau.isNodeConsistent_iff,
    ButcherTableau.isNodeConsistent_iff]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, imex233Tableau_hasSharedNodes⟩ <;>
    fin_cases i <;> simp [Fin.sum_univ_three, imex233Tableau] <;> ring
theorem imex233Tableau_isDIRKExplicit : imex233Tableau.IsDIRKExplicit := by
  rw [IMEXButcherTableau.isDIRKExplicit_iff, ButcherTableau.isDiagonallyImplicit_iff,
    ButcherTableau.isExplicit_iff]
  refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩ <;> fin_cases i <;> fin_cases j <;>
    simp_all [imex233Tableau]
theorem imex233Tableau_implicit_diag_pos (i : Fin 2) :
    0 < imex233Tableau.implicit.matrix i.succ i.succ := by
  rw [imex233Tableau_implicit_diag_succ]; exact imex233Gamma_pos
theorem imex233Tableau_isIMEXOrderThree : imex233Tableau.IsIMEXOrderThree := by
  rw [IMEXButcherTableau.isIMEXOrderThree_iff_of_hasSharedNodes imex233Tableau_hasSharedNodes,
    ButcherTableau.isOrderThree_iff, ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderOne_iff,
    ButcherTableau.isOrderThree_iff, ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderOne_iff]
  have hq : imex233Gamma ^ 2 - imex233Gamma = -(1 / 6 : ℝ) := by linarith [imex233Gamma_quad]
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;>
    simp [Fin.sum_univ_three, imex233Tableau] <;> nlinarith [hq]
theorem not_imex233Tableau_isStifflyAccurate : ¬ imex233Tableau.IsStifflyAccurate := by
  intro h; rw [IMEXButcherTableau.isStifflyAccurate_iff, ButcherTableau.isStifflyAccurate_iff] at h
  have h2 : imex233Gamma = 1 / 2 := by simpa [imex233Tableau] using h.1 2
  linarith [imex233Gamma_gt_half]

/-- Convective CFL time-step formula `Δt = CFL / (max |f₁'(u)| / Δx + max |f₂'(u)| / Δy)`
from Eq. `\label{eq:time_steps_linear}` (`numerical.tex`, line 4). -/
noncomputable def convectiveCFLStep (cfl dx dy maxFx maxFy : ℝ) : ℝ :=
  cfl / (maxFx / dx + maxFy / dy)
theorem convectiveCFLStep_def (cfl dx dy maxFx maxFy : ℝ) :
    convectiveCFLStep cfl dx dy maxFx maxFy = cfl / (maxFx / dx + maxFy / dy) := rfl
theorem convectiveCFLStep_eq_mul_div (cfl : ℝ) {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    (maxFx maxFy : ℝ) :
    convectiveCFLStep cfl dx dy maxFx maxFy = (cfl * dx * dy) / (dy * maxFx + dx * maxFy) := by
  rw [convectiveCFLStep_def]
  have hsum : maxFx / dx + maxFy / dy = (dy * maxFx + dx * maxFy) / (dx * dy) := by
    field_simp [hdx, hdy]
  rw [hsum, div_div_eq_mul_div]; ring
theorem convectiveCFLStep_pos {cfl dx dy maxFx maxFy : ℝ} (hcfl : 0 < cfl) (hdx : 0 < dx)
    (hdy : 0 < dy) (hFx : 0 ≤ maxFx) (hFy : 0 ≤ maxFy) (hpos : 0 < maxFx ∨ 0 < maxFy) :
    0 < convectiveCFLStep cfl dx dy maxFx maxFy := by
  rw [convectiveCFLStep_def]
  have hden : 0 < maxFx / dx + maxFy / dy := by
    rcases hpos with h1 | h2
    · exact add_pos_of_pos_of_nonneg (div_pos h1 hdx) (div_nonneg hFy hdy.le)
    · exact add_pos_of_nonneg_of_pos (div_nonneg hFx hdx.le) (div_pos h2 hdy)
  exact div_pos hcfl hden
theorem convectiveCFLStep_courant_sum_eq (cfl : ℝ) {dx dy maxFx maxFy : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (hFx : 0 ≤ maxFx) (hFy : 0 ≤ maxFy)
    (hpos : 0 < maxFx ∨ 0 < maxFy) :
    convectiveCFLStep cfl dx dy maxFx maxFy * maxFx / dx +
      convectiveCFLStep cfl dx dy maxFx maxFy * maxFy / dy = cfl := by
  have hden : maxFx / dx + maxFy / dy ≠ 0 := by
    rcases hpos with h1 | h2
    · exact (add_pos_of_pos_of_nonneg (div_pos h1 hdx) (div_nonneg hFy hdy.le)).ne'
    · exact (add_pos_of_nonneg_of_pos (div_nonneg hFx hdx.le) (div_pos h2 hdy)).ne'
  rw [convectiveCFLStep_def]
  calc (cfl / (maxFx / dx + maxFy / dy)) * maxFx / dx +
        (cfl / (maxFx / dx + maxFy / dy)) * maxFy / dy
      = (cfl / (maxFx / dx + maxFy / dy)) * (maxFx / dx + maxFy / dy) := by ring
    _ = cfl := div_mul_cancel₀ cfl hden
theorem courant_sum_le_of_le_convectiveCFLStep {cfl dx dy maxFx maxFy dt : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (hFx : 0 ≤ maxFx) (hFy : 0 ≤ maxFy)
    (hpos : 0 < maxFx ∨ 0 < maxFy) (hdt : dt ≤ convectiveCFLStep cfl dx dy maxFx maxFy) :
    dt * maxFx / dx + dt * maxFy / dy ≤ cfl := by
  have hnn : 0 ≤ maxFx / dx + maxFy / dy :=
    add_nonneg (div_nonneg hFx hdx.le) (div_nonneg hFy hdy.le)
  calc dt * maxFx / dx + dt * maxFy / dy = dt * (maxFx / dx + maxFy / dy) := by ring
    _ ≤ convectiveCFLStep cfl dx dy maxFx maxFy * (maxFx / dx + maxFy / dy) :=
        mul_le_mul_of_nonneg_right hdt hnn
    _ = convectiveCFLStep cfl dx dy maxFx maxFy * maxFx / dx +
          convectiveCFLStep cfl dx dy maxFx maxFy * maxFy / dy := by ring
    _ = cfl := convectiveCFLStep_courant_sum_eq cfl hdx hdy hFx hFy hpos

end TableausAndCFL

end Papers.arxiv_2406_01479
