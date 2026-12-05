module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Chiwere, Grady B. Wright,
   "Barycentric interpolation formulas for the sphere and the disk", arXiv:2410.05439,
   https://arxiv.org/abs/2410.05439, DOI: https://doi.org/10.1007/s10543-025-01055-y. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.Barycentric.Trigonometric
public import Papers.arxiv_2410_05439.DFS
public import Papers.arxiv_2410_05439.DiskGrids

/-!
# Barycentric Interpolation Formulas on the Unit Disk and BMC Symmetry Theorems

This module formalizes Section 4.3 (`\label{sec:bary_formula_disk}`, Theorem 2, and the general
radial-node
remark) and Section 4.4 of Michael Chiwere and Grady B. Wright,
*Barycentric interpolation formulas for the sphere and the disk* (`arXiv:2410.05439`).

## Main declarations

* `Papers.arxiv_2410_05439.DiskBarycentric.diskGridPlusData`,
  `Papers.arxiv_2410_05439.DiskBarycentric.diskGridMinusData`,
  `Papers.arxiv_2410_05439.DiskBarycentric.diskRadEvenEval`,
  `Papers.arxiv_2410_05439.DiskBarycentric.diskRadOddEval`,
  `Papers.arxiv_2410_05439.DiskBarycentric.generalDiskBarycentricEval`.
* `Papers.arxiv_2410_05439.DiskBarycentric.diskBarycentricPlus`,
  `Papers.arxiv_2410_05439.DiskBarycentric.diskBarycentricMinus`,
  `Papers.arxiv_2410_05439.DiskBarycentric.diskBarycentricEval`.
* `Papers.arxiv_2410_05439.DiskBarycentric.isBMC_diskBarycentricEval`,
  `Papers.arxiv_2410_05439.DiskBarycentric.thm_bmc_disk_part1`,
  `Papers.arxiv_2410_05439.DiskBarycentric.isBMCII_diskBarycentricEval_origin`,
  `Papers.arxiv_2410_05439.DiskBarycentric.thm_bmc_disk_origin_of_continuousMap`,
  `Papers.arxiv_2410_05439.DiskBarycentric.thm_bmc_disk_part2`,
  `Papers.arxiv_2410_05439.DiskBarycentric.diskBarycentricEval_grid_node`,
  `Papers.arxiv_2410_05439.DiskBarycentric.diskBarycentricEval_const`,
  `Papers.arxiv_2410_05439.DiskBarycentric.diskTestFun`,
  `Papers.arxiv_2410_05439.DiskBarycentric.diskTestFun_nonvacuity`.

## Source correspondence

* `paper.tex` (`arXiv:2410.05439`):
  `\label{sec:bary_formula_disk}`, Theorem 2, Remark on general radial nodes, and `\label{eq:fund}`.
-/

@[expose] public section

namespace Papers.arxiv_2410_05439.DiskBarycentric

open scoped Topology

/-! ### 1. Half-Grid Angular Data -/

section HalfGridData

variable {n m : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Half-grid $\pi$-periodic angular data $f^+_{j,k} = \frac{1}{2}(f_{j,k} + f_{j,k+m})$
(`j = 0, …, n`, `k = 0, …, m - 1`). -/
noncomputable def diskGridPlusData (f : Fin (n + 1) → Fin (2 * m) → E)
    (j : Fin (n + 1)) (k : Fin m) : E :=
  (1 / 2 : ℝ) • (f j ⟨k.1, by omega⟩ + f j ⟨k.1 + m, by omega⟩)

theorem diskGridPlusData_def (f : Fin (n + 1) → Fin (2 * m) → E)
    (j : Fin (n + 1)) (k : Fin m) :
    diskGridPlusData f j k =
      (1 / 2 : ℝ) • (f j ⟨k.1, by omega⟩ + f j ⟨k.1 + m, by omega⟩) := rfl

/-- Half-grid $\pi$-antiperiodic angular data $f^-_{j,k} = \frac{1}{2}(f_{j,k} - f_{j,k+m})$
(`j = 0, …, n`, `k = 0, …, m - 1`). -/
noncomputable def diskGridMinusData (f : Fin (n + 1) → Fin (2 * m) → E)
    (j : Fin (n + 1)) (k : Fin m) : E :=
  (1 / 2 : ℝ) • (f j ⟨k.1, by omega⟩ - f j ⟨k.1 + m, by omega⟩)

theorem diskGridMinusData_def (f : Fin (n + 1) → Fin (2 * m) → E)
    (j : Fin (n + 1)) (k : Fin m) :
    diskGridMinusData f j k =
      (1 / 2 : ℝ) • (f j ⟨k.1, by omega⟩ - f j ⟨k.1 + m, by omega⟩) := rfl

private lemma diskGridPlusData_add_diskGridMinusData (f : Fin (n + 1) → Fin (2 * m) → E)
    (j : Fin (n + 1)) (k : Fin m) :
    diskGridPlusData f j k + diskGridMinusData f j k = f j ⟨k.1, by omega⟩ := by
  rw [diskGridPlusData_def, diskGridMinusData_def, ← smul_add]
  have hsum :
      f j ⟨k.1, by omega⟩ + f j ⟨k.1 + m, by omega⟩ +
          (f j ⟨k.1, by omega⟩ - f j ⟨k.1 + m, by omega⟩) =
        (2 : ℝ) • f j ⟨k.1, by omega⟩ := by rw [two_smul]; abel
  rw [hsum, smul_smul]; norm_num

private lemma diskGridPlusData_sub_diskGridMinusData (f : Fin (n + 1) → Fin (2 * m) → E)
    (j : Fin (n + 1)) (k : Fin m) :
    diskGridPlusData f j k - diskGridMinusData f j k = f j ⟨k.1 + m, by omega⟩ := by
  rw [diskGridPlusData_def, diskGridMinusData_def, ← smul_sub]
  have hdiff :
      f j ⟨k.1, by omega⟩ + f j ⟨k.1 + m, by omega⟩ -
          (f j ⟨k.1, by omega⟩ - f j ⟨k.1 + m, by omega⟩) =
        (2 : ℝ) • f j ⟨k.1 + m, by omega⟩ := by rw [two_smul]; abel
  rw [hdiff, smul_smul]; norm_num

private lemma diskGridPlusData_of_row_const {f : Fin (n + 1) → Fin (2 * m) → E}
    {j : Fin (n + 1)} {β : E} (hrow : ∀ k' : Fin (2 * m), f j k' = β) (k : Fin m) :
    diskGridPlusData f j k = β := by
  rw [diskGridPlusData_def, hrow, hrow, ← two_smul ℝ, smul_smul]; norm_num

private lemma diskGridMinusData_of_row_const {f : Fin (n + 1) → Fin (2 * m) → E}
    {j : Fin (n + 1)} {β : E} (hrow : ∀ k' : Fin (2 * m), f j k' = β) (k : Fin m) :
    diskGridMinusData f j k = 0 := by
  rw [diskGridMinusData_def, hrow, hrow, sub_self, smul_zero]

end HalfGridData

/-! ### 2. Table 2 Radial Half-Grid Barycentric Evaluators -/

section RadialEvaluators

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Radial even barycentric interpolant $u^+_k(\rho)$ across `CH1`, `CH2`, and `GL` disk grids
(Table 2 `\label{tbl:radial_formulas}`). -/
noncomputable def diskRadEvenEval (kind : DiskGridKind) (n : ℕ) (includeOrigin : Bool)
    (uPlus : Fin (n + 1) → E) (ρ : ℝ) : E :=
  Lagrange.evenWeightedBarycentricEval (diskRadNode kind n includeOrigin)
    (diskRadEvenWeight kind n includeOrigin) uPlus ρ

theorem diskRadEvenEval_def (kind : DiskGridKind) (n : ℕ) (includeOrigin : Bool)
    (uPlus : Fin (n + 1) → E) (ρ : ℝ) :
    diskRadEvenEval kind n includeOrigin uPlus ρ =
      Lagrange.evenWeightedBarycentricEval (diskRadNode kind n includeOrigin)
        (diskRadEvenWeight kind n includeOrigin) uPlus ρ := rfl

/-- Equivalence of `diskRadEvenEval` with canonical `Lagrange.evenBarycentricEval` across all
three disk grid families (Table 2 `\label{tbl:radial_formulas}`). -/
theorem diskRadEvenEval_eq_evenBarycentricEval (kind : DiskGridKind) {n : ℕ}
    {includeOrigin : Bool} (hvalid : kind = .ch2 → includeOrigin = true → 1 ≤ n)
    (uPlus : Fin (n + 1) → E) (ρ : ℝ) :
    diskRadEvenEval kind n includeOrigin uPlus ρ =
      Lagrange.evenBarycentricEval (diskRadNode kind n includeOrigin) uPlus ρ :=
  diskRad_even_eval_eq kind hvalid uPlus ρ

@[simp, grind =]
theorem diskRadEvenEval_neg (kind : DiskGridKind) (n : ℕ) (includeOrigin : Bool)
    (uPlus : Fin (n + 1) → E) (ρ : ℝ) :
    diskRadEvenEval kind n includeOrigin uPlus (-ρ) =
      diskRadEvenEval kind n includeOrigin uPlus ρ :=
  Lagrange.evenWeightedBarycentricEval_neg _ _ _ _

/-- Nodal interpolation of `diskRadEvenEval` at `diskRadNode kind n includeOrigin j`. -/
theorem diskRadEvenEval_node (kind : DiskGridKind) {n : ℕ} {includeOrigin : Bool}
    (hvalid : kind = .ch2 → includeOrigin = true → 1 ≤ n)
    (uPlus : Fin (n + 1) → E) (j : Fin (n + 1)) :
    diskRadEvenEval kind n includeOrigin uPlus (diskRadNode kind n includeOrigin j) = uPlus j :=
  Lagrange.evenWeightedBarycentricEval_node (injective_sq_diskRadNode kind hvalid) _ uPlus j

/-- Constant reproduction of `diskRadEvenEval`. -/
theorem diskRadEvenEval_const (kind : DiskGridKind) {n : ℕ} {includeOrigin : Bool}
    (hvalid : kind = .ch2 → includeOrigin = true → 1 ≤ n) (c : E) (ρ : ℝ) :
    diskRadEvenEval kind n includeOrigin (fun _ ↦ c) ρ = c := by
  rw [diskRadEvenEval_eq_evenBarycentricEval kind hvalid]
  exact Lagrange.evenBarycentricEval_const (injective_sq_diskRadNode kind hvalid) c ρ

/-- Radial odd barycentric interpolant $u^-_k(\rho)$ across `CH1`, `CH2`, and `GL` disk grids
(Table 2 `\label{tbl:radial_formulas}`). -/
noncomputable def diskRadOddEval (kind : DiskGridKind) (n : ℕ) (includeOrigin : Bool)
    (uMinus : Fin (n + 1) → E) (ρ : ℝ) : E :=
  if includeOrigin then
    Lagrange.oddOriginWeightedBarycentricEval (diskRadNode kind n true)
      (diskRadEvenWeight kind n true) uMinus ρ
  else
    Lagrange.oddNoOriginWeightedBarycentricEval (diskRadNode kind n false)
      (diskRadEvenWeight kind n false) uMinus ρ

theorem diskRadOddEval_def (kind : DiskGridKind) (n : ℕ) (includeOrigin : Bool)
    (uMinus : Fin (n + 1) → E) (ρ : ℝ) :
    diskRadOddEval kind n includeOrigin uMinus ρ =
      if includeOrigin then
        Lagrange.oddOriginWeightedBarycentricEval (diskRadNode kind n true)
          (diskRadEvenWeight kind n true) uMinus ρ
      else
        Lagrange.oddNoOriginWeightedBarycentricEval (diskRadNode kind n false)
          (diskRadEvenWeight kind n false) uMinus ρ := rfl

@[simp]
theorem diskRadOddEval_true (kind : DiskGridKind) (n : ℕ) (uMinus : Fin (n + 1) → E) (ρ : ℝ) :
    diskRadOddEval kind n true uMinus ρ =
      Lagrange.oddOriginWeightedBarycentricEval (diskRadNode kind n true)
        (diskRadEvenWeight kind n true) uMinus ρ := rfl

@[simp]
theorem diskRadOddEval_false (kind : DiskGridKind) (n : ℕ) (uMinus : Fin (n + 1) → E) (ρ : ℝ) :
    diskRadOddEval kind n false uMinus ρ =
      Lagrange.oddNoOriginWeightedBarycentricEval (diskRadNode kind n false)
        (diskRadEvenWeight kind n false) uMinus ρ := rfl

/-- Equivalence of `diskRadOddEval` with canonical `Lagrange.oddOriginBarycentricEval` when the
origin is included. -/
theorem diskRadOddEval_true_eq_oddOriginBarycentricEval (kind : DiskGridKind) {n : ℕ}
    (hvalid : kind = .ch2 → 1 ≤ n) (uMinus : Fin (n + 1) → E) (ρ : ℝ) :
    diskRadOddEval kind n true uMinus ρ =
      Lagrange.oddOriginBarycentricEval (diskRadNode kind n true) uMinus ρ :=
  diskRad_oddOrigin_eval_eq kind hvalid uMinus ρ

/-- Equivalence of `diskRadOddEval` with canonical `Lagrange.oddNoOriginBarycentricEval` when the
origin is omitted. -/
theorem diskRadOddEval_false_eq_oddNoOriginBarycentricEval (kind : DiskGridKind) (n : ℕ)
    (uMinus : Fin (n + 1) → E) (ρ : ℝ) :
    diskRadOddEval kind n false uMinus ρ =
      Lagrange.oddNoOriginBarycentricEval (diskRadNode kind n false) uMinus ρ :=
  diskRad_oddNoOrigin_eval_eq kind n uMinus ρ

@[simp, grind =]
theorem diskRadOddEval_neg (kind : DiskGridKind) (n : ℕ) (includeOrigin : Bool)
    (uMinus : Fin (n + 1) → E) (ρ : ℝ) :
    diskRadOddEval kind n includeOrigin uMinus (-ρ) =
      -diskRadOddEval kind n includeOrigin uMinus ρ := by
  cases includeOrigin <;> simp

@[simp, grind =]
theorem diskRadOddEval_zero (kind : DiskGridKind) (n : ℕ) (includeOrigin : Bool)
    (uMinus : Fin (n + 1) → E) :
    diskRadOddEval kind n includeOrigin uMinus 0 = 0 := by
  cases includeOrigin <;> simp

@[simp, grind =]
theorem diskRadOddEval_zero_data (kind : DiskGridKind) (n : ℕ) (includeOrigin : Bool) (ρ : ℝ) :
    diskRadOddEval kind n includeOrigin (0 : Fin (n + 1) → E) ρ = 0 := by
  cases includeOrigin
  · have h0 :
        (fun i : Fin (n + 1) ↦
          (diskRadNode kind n false i)⁻¹ • (0 : Fin (n + 1) → E) i) = 0 := by ext i; simp
    rw [diskRadOddEval_false, Lagrange.oddNoOriginWeightedBarycentricEval_def, h0,
      Lagrange.evenWeightedBarycentricEval_zero, smul_zero]
  · by_cases hρ0 : ρ = 0
    · simp [hρ0]
    · classical
      rw [diskRadOddEval_true, Lagrange.oddOriginWeightedBarycentricEval_def]
      split_ifs <;> simp

/-- Nodal interpolation of `diskRadOddEval` at `diskRadNode kind n includeOrigin j` (assuming
`uMinus (Fin.last n) = 0` when the origin is included). -/
theorem diskRadOddEval_node (kind : DiskGridKind) {n : ℕ} {includeOrigin : Bool}
    (hvalid : kind = .ch2 → includeOrigin = true → 1 ≤ n)
    {uMinus : Fin (n + 1) → E} (horig : includeOrigin = true → uMinus (Fin.last n) = 0)
    (j : Fin (n + 1)) :
    diskRadOddEval kind n includeOrigin uMinus (diskRadNode kind n includeOrigin j) = uMinus j := by
  cases includeOrigin
  · exact Lagrange.oddNoOriginWeightedBarycentricEval_node (injective_sq_diskRadNode kind hvalid) _
      uMinus (diskRadNode_false_ne_zero kind n j)
  · exact Lagrange.oddOriginWeightedBarycentricEval_node (injective_sq_diskRadNode kind hvalid)
      (diskRadNode_true_last kind (fun hk ↦ hvalid hk rfl)) _ (horig rfl) j

end RadialEvaluators

section RadialSmooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `ContDiff ℝ ⊤` smoothness of `diskRadEvenEval` on `ℝ`. -/
theorem contDiff_diskRadEvenEval (kind : DiskGridKind) {n : ℕ} {includeOrigin : Bool}
    (hvalid : kind = .ch2 → includeOrigin = true → 1 ≤ n) (uPlus : Fin (n + 1) → E) :
    ContDiff ℝ ⊤ (diskRadEvenEval kind n includeOrigin uPlus) := by
  obtain ⟨c, hc, hw⟩ := exists_ne_zero_mul_evenBarycentricWeight_diskRadEvenWeight kind hvalid
  exact Lagrange.contDiff_evenWeightedBarycentricEval (injective_sq_diskRadNode kind hvalid)
    hc hw uPlus

/-- `ContDiff ℝ ⊤` smoothness of `diskRadOddEval` on `ℝ`. -/
theorem contDiff_diskRadOddEval (kind : DiskGridKind) {n : ℕ} {includeOrigin : Bool}
    (hvalid : kind = .ch2 → includeOrigin = true → 1 ≤ n) (uMinus : Fin (n + 1) → E) :
    ContDiff ℝ ⊤ (diskRadOddEval kind n includeOrigin uMinus) := by
  obtain ⟨c, hc, hw⟩ := exists_ne_zero_mul_evenBarycentricWeight_diskRadEvenWeight kind hvalid
  cases includeOrigin
  · exact Lagrange.contDiff_oddNoOriginWeightedBarycentricEval
      (injective_sq_diskRadNode kind hvalid) hc hw uMinus
  · exact Lagrange.contDiff_oddOriginWeightedBarycentricEval
      (injective_sq_diskRadNode kind hvalid)
      (diskRadNode_true_last kind (fun hk ↦ hvalid hk rfl)) hc hw uMinus

end RadialSmooth

/-! ### 3. Disk Barycentric Interpolant and General Radial Nodes -/

section DiskInterpolant

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- $\pi$-periodic / radially-even half of the disk barycentric interpolant. -/
noncomputable def diskBarycentricPlus (kind : DiskGridKind) (n m : ℕ) (includeOrigin : Bool)
    (f : Fin (n + 1) → Fin (2 * m) → E) (φ ρ : ℝ) : E :=
  Trigonometric.piPeriodicBarycentricEval m 0
    (fun k ↦ diskRadEvenEval kind n includeOrigin (fun j ↦ diskGridPlusData f j k) ρ) φ

theorem diskBarycentricPlus_def (kind : DiskGridKind) (n m : ℕ) (includeOrigin : Bool)
    (f : Fin (n + 1) → Fin (2 * m) → E) (φ ρ : ℝ) :
    diskBarycentricPlus kind n m includeOrigin f φ ρ =
      Trigonometric.piPeriodicBarycentricEval m 0
        (fun k ↦ diskRadEvenEval kind n includeOrigin (fun j ↦ diskGridPlusData f j k) ρ) φ := rfl

/-- $\pi$-antiperiodic / radially-odd half of the disk barycentric interpolant. -/
noncomputable def diskBarycentricMinus (kind : DiskGridKind) (n m : ℕ) (includeOrigin : Bool)
    (f : Fin (n + 1) → Fin (2 * m) → E) (φ ρ : ℝ) : E :=
  Trigonometric.piAntiperiodicBarycentricEval m 0
    (fun k ↦ diskRadOddEval kind n includeOrigin (fun j ↦ diskGridMinusData f j k) ρ) φ

theorem diskBarycentricMinus_def (kind : DiskGridKind) (n m : ℕ) (includeOrigin : Bool)
    (f : Fin (n + 1) → Fin (2 * m) → E) (φ ρ : ℝ) :
    diskBarycentricMinus kind n m includeOrigin f φ ρ =
      Trigonometric.piAntiperiodicBarycentricEval m 0
        (fun k ↦ diskRadOddEval kind n includeOrigin (fun j ↦ diskGridMinusData f j k) ρ) φ := rfl

/-- Combined barycentric interpolation formula $\mathcal{D}(\phi, \rho)$ on the unit disk. -/
noncomputable def diskBarycentricEval (kind : DiskGridKind) (n m : ℕ) (includeOrigin : Bool)
    (f : Fin (n + 1) → Fin (2 * m) → E) (φ ρ : ℝ) : E :=
  diskBarycentricPlus kind n m includeOrigin f φ ρ +
    diskBarycentricMinus kind n m includeOrigin f φ ρ

theorem diskBarycentricEval_def (kind : DiskGridKind) (n m : ℕ) (includeOrigin : Bool)
    (f : Fin (n + 1) → Fin (2 * m) → E) (φ ρ : ℝ) :
    diskBarycentricEval kind n m includeOrigin f φ ρ =
      diskBarycentricPlus kind n m includeOrigin f φ ρ +
        diskBarycentricMinus kind n m includeOrigin f φ ρ := rfl

/-- Representation of `diskBarycentricEval` as `Trigonometric.bmcLongitudeEval`. -/
theorem diskBarycentricEval_eq_bmcLongitudeEval (kind : DiskGridKind) (n m : ℕ)
    (includeOrigin : Bool) (f : Fin (n + 1) → Fin (2 * m) → E) (φ ρ : ℝ) :
    diskBarycentricEval kind n m includeOrigin f φ ρ =
      Trigonometric.bmcLongitudeEval m 0
        (fun k ↦ diskRadEvenEval kind n includeOrigin (fun j ↦ diskGridPlusData f j k) ρ)
        (fun k ↦ diskRadOddEval kind n includeOrigin (fun j ↦ diskGridMinusData f j k) ρ) φ := rfl

/-- Single-denominator cotangent/cosecant formula away from the
angular grid nodes. -/
theorem diskBarycentricEval_of_forall_sin_ne_zero (kind : DiskGridKind) (n m : ℕ)
    (includeOrigin : Bool) (f : Fin (n + 1) → Fin (2 * m) → E) {φ : ℝ}
    (hφ : ∀ k : Fin m, Real.sin (φ - Trigonometric.equispacedNode m 0 k) ≠ 0) (ρ : ℝ) :
    diskBarycentricEval kind n m includeOrigin f φ ρ =
      if Even m then
        (∑ k : Fin m,
            (-1 : ℝ) ^ (k : ℕ) * Real.cot (φ - Trigonometric.equispacedNode m 0 k))⁻¹ •
          ∑ k : Fin m,
            (((-1 : ℝ) ^ (k : ℕ) * Real.cot (φ - Trigonometric.equispacedNode m 0 k)) •
                diskRadEvenEval kind n includeOrigin (fun j ↦ diskGridPlusData f j k) ρ +
              ((-1 : ℝ) ^ (k : ℕ) * (Real.sin (φ - Trigonometric.equispacedNode m 0 k))⁻¹) •
                diskRadOddEval kind n includeOrigin (fun j ↦ diskGridMinusData f j k) ρ)
      else
        (∑ k : Fin m,
            (-1 : ℝ) ^ (k : ℕ) * (Real.sin (φ - Trigonometric.equispacedNode m 0 k))⁻¹)⁻¹ •
          ∑ k : Fin m,
            (((-1 : ℝ) ^ (k : ℕ) * (Real.sin (φ - Trigonometric.equispacedNode m 0 k))⁻¹) •
                diskRadEvenEval kind n includeOrigin (fun j ↦ diskGridPlusData f j k) ρ +
              ((-1 : ℝ) ^ (k : ℕ) * Real.cot (φ - Trigonometric.equispacedNode m 0 k)) •
                diskRadOddEval kind n includeOrigin (fun j ↦ diskGridMinusData f j k) ρ) :=
  Trigonometric.bmcLongitudeEval_of_forall_sin_ne_zero m 0 _ _ hφ

/-- General disk barycentric interpolant for arbitrary symmetric radial half-grid nodes
`ρNodes : Fin (n + 1) → ℝ` (`Remark` at `\label{sec:bary_formula_disk}`, using Row 3 of
Table 2 `\label{tbl:radial_formulas}`). -/
noncomputable def generalDiskBarycentricEval {n m : ℕ} (ρNodes : Fin (n + 1) → ℝ)
    (includeOrigin : Bool) (f : Fin (n + 1) → Fin (2 * m) → E) (φ ρ : ℝ) : E :=
  Trigonometric.bmcLongitudeEval m 0
    (fun k ↦ Lagrange.evenBarycentricEval ρNodes (fun j ↦ diskGridPlusData f j k) ρ)
    (fun k ↦
      if includeOrigin then
        Lagrange.oddOriginBarycentricEval ρNodes (fun j ↦ diskGridMinusData f j k) ρ
      else
        Lagrange.oddNoOriginBarycentricEval ρNodes (fun j ↦ diskGridMinusData f j k) ρ)
    φ

theorem generalDiskBarycentricEval_def {n m : ℕ} (ρNodes : Fin (n + 1) → ℝ)
    (includeOrigin : Bool) (f : Fin (n + 1) → Fin (2 * m) → E) (φ ρ : ℝ) :
    generalDiskBarycentricEval ρNodes includeOrigin f φ ρ =
      Trigonometric.bmcLongitudeEval m 0
        (fun k ↦ Lagrange.evenBarycentricEval ρNodes (fun j ↦ diskGridPlusData f j k) ρ)
        (fun k ↦
          if includeOrigin then
            Lagrange.oddOriginBarycentricEval ρNodes (fun j ↦ diskGridMinusData f j k) ρ
          else
            Lagrange.oddNoOriginBarycentricEval ρNodes (fun j ↦ diskGridMinusData f j k) ρ)
        φ := rfl

/-- Agreement of `diskBarycentricEval` with `generalDiskBarycentricEval` at the `CH1`, `CH2`, or
`GL` radial nodes (`Remark` at `\label{sec:bary_formula_disk}`). -/
theorem diskBarycentricEval_eq_generalDiskBarycentricEval (kind : DiskGridKind) {n m : ℕ}
    {includeOrigin : Bool} (hvalid : kind = .ch2 → includeOrigin = true → 1 ≤ n)
    (f : Fin (n + 1) → Fin (2 * m) → E) (φ ρ : ℝ) :
    diskBarycentricEval kind n m includeOrigin f φ ρ =
      generalDiskBarycentricEval (diskRadNode kind n includeOrigin) includeOrigin f φ ρ := by
  rw [diskBarycentricEval_eq_bmcLongitudeEval, generalDiskBarycentricEval_def]
  congr 1
  · ext k; exact diskRadEvenEval_eq_evenBarycentricEval kind hvalid _ ρ
  · ext k
    cases includeOrigin
    · exact diskRadOddEval_false_eq_oddNoOriginBarycentricEval kind n _ ρ
    · exact diskRadOddEval_true_eq_oddOriginBarycentricEval kind (fun hk ↦ hvalid hk rfl) _ ρ

end DiskInterpolant

/-! ### 4. Theorem 2, Nodal Interpolation, and Constant Reproduction -/

section TheoremTwoAndProperties

private lemma continuous_sum {ι α E : Type*} [TopologicalSpace α] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert j t hjt ih =>
    simp_rw [Finset.sum_insert hjt]
    exact (hf j (Finset.mem_insert_self j t)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Radial evenness of `diskBarycentricPlus`. -/
theorem diskBarycentricPlus_neg_rad {E : Type*} [AddCommGroup E] [Module ℝ E]
    (kind : DiskGridKind) (n m : ℕ) (includeOrigin : Bool)
    (f : Fin (n + 1) → Fin (2 * m) → E) (φ ρ : ℝ) :
    diskBarycentricPlus kind n m includeOrigin f φ (-ρ) =
      diskBarycentricPlus kind n m includeOrigin f φ ρ := by
  simp [diskBarycentricPlus_def]

/-- Angular $\pi$-periodicity of `diskBarycentricPlus` for `1 ≤ m`. -/
theorem diskBarycentricPlus_add_pi_lon {E : Type*} [AddCommGroup E] [Module ℝ E]
    (kind : DiskGridKind) (n : ℕ) {m : ℕ} (hm : 1 ≤ m) (includeOrigin : Bool)
    (f : Fin (n + 1) → Fin (2 * m) → E) (φ ρ : ℝ) :
    diskBarycentricPlus kind n m includeOrigin f (φ + Real.pi) ρ =
      diskBarycentricPlus kind n m includeOrigin f φ ρ :=
  Trigonometric.piPeriodicBarycentricEval_periodic hm 0 _ φ

private lemma piAntiperiodicBarycentricEval_neg_data {E : Type*} [AddCommGroup E] [Module ℝ E]
    (m : ℕ) (φ₀ : ℝ) (u : Fin m → E) (φ : ℝ) :
    Trigonometric.piAntiperiodicBarycentricEval m φ₀ (-u) φ =
      -Trigonometric.piAntiperiodicBarycentricEval m φ₀ u φ := by
  rw [Trigonometric.piAntiperiodicBarycentricEval_def,
    Trigonometric.piAntiperiodicBarycentricEval_def]
  classical
  split_ifs <;> simp [Finset.sum_neg_distrib]

/-- Radial oddness of `diskBarycentricMinus`. -/
theorem diskBarycentricMinus_neg_rad {E : Type*} [AddCommGroup E] [Module ℝ E]
    (kind : DiskGridKind) (n m : ℕ) (includeOrigin : Bool)
    (f : Fin (n + 1) → Fin (2 * m) → E) (φ ρ : ℝ) :
    diskBarycentricMinus kind n m includeOrigin f φ (-ρ) =
      -diskBarycentricMinus kind n m includeOrigin f φ ρ := by
  rw [diskBarycentricMinus_def, diskBarycentricMinus_def,
    show (fun k ↦ diskRadOddEval kind n includeOrigin (fun j ↦ diskGridMinusData f j k) (-ρ)) =
      -(fun k ↦ diskRadOddEval kind n includeOrigin (fun j ↦ diskGridMinusData f j k) ρ) from
      funext fun k ↦ diskRadOddEval_neg kind n includeOrigin _ ρ,
    piAntiperiodicBarycentricEval_neg_data]

/-- Angular $\pi$-antiperiodicity of `diskBarycentricMinus` for `1 ≤ m`. -/
theorem diskBarycentricMinus_add_pi_lon {E : Type*} [AddCommGroup E] [Module ℝ E]
    (kind : DiskGridKind) (n : ℕ) {m : ℕ} (hm : 1 ≤ m) (includeOrigin : Bool)
    (f : Fin (n + 1) → Fin (2 * m) → E) (φ ρ : ℝ) :
    diskBarycentricMinus kind n m includeOrigin f (φ + Real.pi) ρ =
      -diskBarycentricMinus kind n m includeOrigin f φ ρ :=
  Trigonometric.piAntiperiodicBarycentricEval_add_pi hm 0 _ φ

/-- **Theorem 2, Part 1 (vector-space version)**: for `1 ≤ m`, `diskBarycentricEval` is a BMC
function on `[0, 2π] × [-1, 1]` with half-periods `(π, 1)`. -/
theorem isBMC_diskBarycentricEval {E : Type*} [AddCommGroup E] [Module ℝ E]
    (kind : DiskGridKind) (n : ℕ) {m : ℕ} (hm : 1 ≤ m) (includeOrigin : Bool)
    (f : Fin (n + 1) → Fin (2 * m) → E) :
    DoubleFourierSphere.IsBMC Real.pi 1 (diskBarycentricEval kind n m includeOrigin f) := by
  obtain ⟨hbmc, hext⟩ := DoubleFourierSphere.isBMC_dfsDiskExtend_of_parity
    (diskBarycentricEval kind n m includeOrigin f)
    (diskBarycentricMinus kind n m includeOrigin f)
    (diskBarycentricPlus kind n m includeOrigin f)
    (fun φ ρ ↦ add_comm _ _)
    (diskBarycentricMinus_neg_rad kind n m includeOrigin f)
    (diskBarycentricMinus_add_pi_lon kind n hm includeOrigin f)
    (diskBarycentricPlus_neg_rad kind n m includeOrigin f)
    (diskBarycentricPlus_add_pi_lon kind n hm includeOrigin f)
  rwa [show DoubleFourierSphere.dfsDiskExtend (diskBarycentricEval kind n m includeOrigin f) =
    diskBarycentricEval kind n m includeOrigin f from funext fun φ ↦ funext fun ρ ↦ hext φ ρ] at
    hbmc

/-- **Theorem 2, Part 1 (`paper.tex:1420`)**: for `1 ≤ m` and samples
`f j k = diskPullback F (diskLonNode m k) (diskRadNode kind n includeOrigin j)` of a function
`F : UnitDisk2 → ℂ`, `diskBarycentricEval` is a BMC function with half-periods `(π, 1)`. -/
theorem thm_bmc_disk_part1 (kind : DiskGridKind) (n : ℕ) {m : ℕ} (hm : 1 ≤ m)
    (includeOrigin : Bool) (F : DoubleFourierSphere.UnitDisk2 → ℂ) :
    DoubleFourierSphere.IsBMC Real.pi 1
      (diskBarycentricEval kind n m includeOrigin
        (fun j k ↦ DoubleFourierSphere.diskPullback F
          (diskLonNode m k) (diskRadNode kind n includeOrigin j))) :=
  isBMC_diskBarycentricEval kind n hm includeOrigin _

/-- BMC property for `generalDiskBarycentricEval` on arbitrary symmetric radial nodes (`Remark`
at `\label{sec:bary_formula_disk}`). -/
theorem isBMC_generalDiskBarycentricEval {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n m : ℕ} (hm : 1 ≤ m) (ρNodes : Fin (n + 1) → ℝ) (includeOrigin : Bool)
    (f : Fin (n + 1) → Fin (2 * m) → E) :
    DoubleFourierSphere.IsBMC Real.pi 1
      (generalDiskBarycentricEval ρNodes includeOrigin f) := by
  let uOdd : Fin m → ℝ → E := fun k ρ ↦
    if includeOrigin then
      Lagrange.oddOriginBarycentricEval ρNodes (fun j ↦ diskGridMinusData f j k) ρ
    else
      Lagrange.oddNoOriginBarycentricEval ρNodes (fun j ↦ diskGridMinusData f j k) ρ
  let fPlus : ℝ → ℝ → E := fun φ ρ ↦ Trigonometric.piPeriodicBarycentricEval m 0
    (fun k ↦ Lagrange.evenBarycentricEval ρNodes (fun j ↦ diskGridPlusData f j k) ρ) φ
  let fMinus : ℝ → ℝ → E := fun φ ρ ↦ Trigonometric.piAntiperiodicBarycentricEval m 0
    (fun k ↦ uOdd k ρ) φ
  obtain ⟨hbmc, hext⟩ := DoubleFourierSphere.isBMC_dfsDiskExtend_of_parity
    (generalDiskBarycentricEval ρNodes includeOrigin f) fMinus fPlus
    (fun φ ρ ↦ add_comm _ _)
    (fun φ ρ ↦ by
      dsimp only [fMinus]
      rw [show (fun k ↦ uOdd k (-ρ)) = -(fun k ↦ uOdd k ρ) from by
        ext k; dsimp only [uOdd]; cases includeOrigin <;> simp,
        piAntiperiodicBarycentricEval_neg_data])
    (fun φ ρ ↦ Trigonometric.piAntiperiodicBarycentricEval_add_pi hm 0 _ φ)
    (fun φ ρ ↦ by simp [fPlus])
    (fun φ ρ ↦ Trigonometric.piPeriodicBarycentricEval_periodic hm 0 _ φ)
  rwa [show DoubleFourierSphere.dfsDiskExtend (generalDiskBarycentricEval ρNodes includeOrigin f) =
    generalDiskBarycentricEval ρNodes includeOrigin f from funext fun φ ↦ funext fun ρ ↦ hext φ ρ]
    at hbmc

/-- Joint continuity of `(φ, ρ) ↦ diskBarycentricEval kind n m includeOrigin f φ ρ` on `ℝ × ℝ`. -/
theorem continuous_diskBarycentricEval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (kind : DiskGridKind) {n m : ℕ} (hm : 1 ≤ m) {includeOrigin : Bool}
    (hvalid : kind = .ch2 → includeOrigin = true → 1 ≤ n)
    (f : Fin (n + 1) → Fin (2 * m) → E) :
    Continuous (fun p : ℝ × ℝ ↦ diskBarycentricEval kind n m includeOrigin f p.1 p.2) := by
  have hplus :
      Continuous (fun p : ℝ × ℝ ↦ diskBarycentricPlus kind n m includeOrigin f p.1 p.2) := by
    have heq :
        (fun p : ℝ × ℝ ↦ diskBarycentricPlus kind n m includeOrigin f p.1 p.2) =
          fun p : ℝ × ℝ ↦ ∑ k : Fin m, Trigonometric.piPeriodicCardinalBasis m 0 k p.1 •
            diskRadEvenEval kind n includeOrigin (fun j ↦ diskGridPlusData f j k) p.2 := by
      ext p; exact Trigonometric.piPeriodicBarycentricEval_eq_sum_cardinalBasis hm 0 _ p.1
    rw [heq]
    refine continuous_sum Finset.univ fun k _ ↦ ?_
    exact ((Trigonometric.contDiff_piPeriodicCardinalBasis m 0 k).continuous.comp
      continuous_fst).smul ((contDiff_diskRadEvenEval kind hvalid _).continuous.comp continuous_snd)
  have hminus :
      Continuous (fun p : ℝ × ℝ ↦ diskBarycentricMinus kind n m includeOrigin f p.1 p.2) := by
    have heq :
        (fun p : ℝ × ℝ ↦ diskBarycentricMinus kind n m includeOrigin f p.1 p.2) =
          fun p : ℝ × ℝ ↦ ∑ k : Fin m, Trigonometric.piAntiperiodicCardinalBasis m 0 k p.1 •
            diskRadOddEval kind n includeOrigin (fun j ↦ diskGridMinusData f j k) p.2 := by
      ext p; exact Trigonometric.piAntiperiodicBarycentricEval_eq_sum_cardinalBasis hm 0 _ p.1
    rw [heq]
    refine continuous_sum Finset.univ fun k _ ↦ ?_
    exact ((Trigonometric.contDiff_piAntiperiodicCardinalBasis m 0 k).continuous.comp
      continuous_fst).smul ((contDiff_diskRadOddEval kind hvalid _).continuous.comp continuous_snd)
  exact hplus.add hminus

/-- **Theorem 2, Part 2 (BMC-II property with origin included)**: when `includeOrigin = true` and
the origin row `f (Fin.last n)` is constant across all `2m` angles, `diskBarycentricEval` is a
BMC-II function on `[0, 2π] × [-1, 1]`. -/
theorem isBMCII_diskBarycentricEval_origin {E : Type*} [AddCommGroup E] [Module ℝ E]
    (kind : DiskGridKind) {n m : ℕ} (hm : 1 ≤ m) (hvalid : kind = .ch2 → 1 ≤ n)
    {f : Fin (n + 1) → Fin (2 * m) → E} {β : E}
    (horig : ∀ k : Fin (2 * m), f (Fin.last n) k = β) :
    DoubleFourierSphere.IsBMCII Real.pi 1 (diskBarycentricEval kind n m true f) := by
  have hplus_zero : ∀ φ : ℝ, diskBarycentricPlus kind n m true f φ 0 = β := fun φ ↦ by
    rw [diskBarycentricPlus_def,
      show (fun k : Fin m ↦ diskRadEvenEval kind n true (fun j ↦ diskGridPlusData f j k) 0) =
        fun _ ↦ β from funext fun k ↦ by
          rw [← diskRadNode_true_last kind hvalid,
            diskRadEvenEval_node kind (fun hk _ ↦ hvalid hk),
            diskGridPlusData_of_row_const horig k],
      Trigonometric.piPeriodicBarycentricEval_const hm 0 β φ]
  obtain ⟨hbmcii, hext⟩ := DoubleFourierSphere.isBMCII_dfsDiskExtend_of_parity
    (diskBarycentricEval kind n m true f) (diskBarycentricMinus kind n m true f)
    (diskBarycentricPlus kind n m true f) (fun φ ρ ↦ add_comm _ _)
    (diskBarycentricMinus_neg_rad kind n m true f)
    (diskBarycentricMinus_add_pi_lon kind n hm true f)
    (diskBarycentricPlus_neg_rad kind n m true f)
    (diskBarycentricPlus_add_pi_lon kind n hm true f)
    (fun φ ↦ by rw [hplus_zero φ, hplus_zero 0])
  rwa [show DoubleFourierSphere.dfsDiskExtend (diskBarycentricEval kind n m true f) =
    diskBarycentricEval kind n m true f from funext fun φ ↦ funext fun ρ ↦ hext φ ρ] at
    hbmcii

private lemma diskPullback_origin_row_const {E : Type*} (kind : DiskGridKind) {n : ℕ} (m : ℕ)
    (hvalid : kind = .ch2 → 1 ≤ n) (F : DoubleFourierSphere.UnitDisk2 → E) (k : Fin (2 * m)) :
    DoubleFourierSphere.diskPullback F (diskLonNode m k) (diskRadNode kind n true (Fin.last n)) =
      DoubleFourierSphere.diskPullback F 0 0 := by
  rw [diskRadNode_true_last kind hvalid, DoubleFourierSphere.diskPullback_zero]

/-- **Theorem 2, Part 2 (quotient descent to `C(UnitDisk2, E)`)**: when `includeOrigin = true` and
the grid values are sampled from `F : UnitDisk2 → E`, `diskBarycentricEval` descends to a unique
continuous map on `DoubleFourierSphere.UnitDisk2`. -/
theorem thm_bmc_disk_origin_of_continuousMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (kind : DiskGridKind) {n m : ℕ} (hm : 1 ≤ m) (hvalid : kind = .ch2 → 1 ≤ n)
    (F : DoubleFourierSphere.UnitDisk2 → E) :
    let f : Fin (n + 1) → Fin (2 * m) → E :=
      fun j k ↦ DoubleFourierSphere.diskPullback F
        (diskLonNode m k) (diskRadNode kind n true j)
    ∃! D : C(DoubleFourierSphere.UnitDisk2, E),
      ∀ (φ : ℝ) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1),
        D ⟨DoubleFourierSphere.polarPoint φ ρ,
            DoubleFourierSphere.polarPoint_mem_unitDisk2 (abs_le.mpr hρ)⟩ =
          diskBarycentricEval kind n m true f φ ρ := by
  intro f
  have horig : ∀ k : Fin (2 * m), f (Fin.last n) k = DoubleFourierSphere.diskPullback F 0 0 :=
    diskPullback_origin_row_const kind m hvalid F
  have hbmcii := isBMCII_diskBarycentricEval_origin kind hm hvalid horig
  have hcont := continuous_diskBarycentricEval kind hm (includeOrigin := true)
    (fun hk _ ↦ hvalid hk) f
  exact DoubleFourierSphere.existsUnique_continuousMap_unitDisk2_of_isBMCII
    (diskBarycentricEval kind n m true f) hcont hbmcii

/-- **Theorem 2, Part 2 (`paper.tex:1420`, complex specialization)**: on `CH1`, `CH2`, or `GL`
grids containing `ρ = 0`, the disk interpolant of any `F : UnitDisk2 → ℂ` is a BMC-II function
and descends uniquely to `C(UnitDisk2, ℂ)`. -/
theorem thm_bmc_disk_part2 (kind : DiskGridKind) {n m : ℕ} (hm : 1 ≤ m)
    (hvalid : kind = .ch2 → 1 ≤ n) (F : DoubleFourierSphere.UnitDisk2 → ℂ) :
    let f : Fin (n + 1) → Fin (2 * m) → ℂ :=
      fun j k ↦ DoubleFourierSphere.diskPullback F
        (diskLonNode m k) (diskRadNode kind n true j)
    DoubleFourierSphere.IsBMCII Real.pi 1 (diskBarycentricEval kind n m true f) ∧
      ∃! D : C(DoubleFourierSphere.UnitDisk2, ℂ),
        ∀ (φ : ℝ) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1),
          D ⟨DoubleFourierSphere.polarPoint φ ρ,
              DoubleFourierSphere.polarPoint_mem_unitDisk2 (abs_le.mpr hρ)⟩ =
            diskBarycentricEval kind n m true f φ ρ := by
  intro f
  have horig : ∀ k : Fin (2 * m), f (Fin.last n) k = DoubleFourierSphere.diskPullback F 0 0 :=
    diskPullback_origin_row_const kind m hvalid F
  exact ⟨isBMCII_diskBarycentricEval_origin kind hm hvalid horig,
    thm_bmc_disk_origin_of_continuousMap kind hm hvalid F⟩

/-- Exact grid-node interpolation of `diskBarycentricEval` at all `(φ_k, ρ_j)` (with constant
origin row when `includeOrigin = true`). -/
theorem diskBarycentricEval_grid_node {E : Type*} [AddCommGroup E] [Module ℝ E]
    (kind : DiskGridKind) {n m : ℕ} (hm : 1 ≤ m) {includeOrigin : Bool}
    (hvalid : kind = .ch2 → includeOrigin = true → 1 ≤ n)
    {f : Fin (n + 1) → Fin (2 * m) → E}
    (horig : includeOrigin = true →
      ∀ k' : Fin (2 * m), f (Fin.last n) k' = f (Fin.last n) ⟨0, by omega⟩)
    (j : Fin (n + 1)) (k : Fin (2 * m)) :
    diskBarycentricEval kind n m includeOrigin f
      (diskLonNode m k) (diskRadNode kind n includeOrigin j) = f j k := by
  rw [diskBarycentricEval_eq_bmcLongitudeEval,
    show (fun k₀ : Fin m ↦ diskRadEvenEval kind n includeOrigin (fun i ↦ diskGridPlusData f i k₀)
        (diskRadNode kind n includeOrigin j)) = diskGridPlusData f j from
      funext fun k₀ ↦ diskRadEvenEval_node kind hvalid _ j,
    show (fun k₀ : Fin m ↦ diskRadOddEval kind n includeOrigin (fun i ↦ diskGridMinusData f i k₀)
        (diskRadNode kind n includeOrigin j)) = diskGridMinusData f j from
      funext fun k₀ ↦ diskRadOddEval_node kind hvalid
        (fun htrue ↦ diskGridMinusData_of_row_const (horig htrue) k₀) j,
    diskLonNode_def, Trigonometric.bmcLongitudeEval_node hm 0]
  split_ifs with hk
  · exact diskGridPlusData_add_diskGridMinusData f j ⟨k, hk⟩
  · have hsub := diskGridPlusData_sub_diskGridMinusData f j ⟨(k : ℕ) - m, by omega⟩
    have hidx : (⟨((k : ℕ) - m) + m, by omega⟩ : Fin (2 * m)) = k := by ext; dsimp; omega
    rwa [hidx] at hsub

/-- Constant reproduction of `diskBarycentricEval`. -/
theorem diskBarycentricEval_const {E : Type*} [AddCommGroup E] [Module ℝ E]
    (kind : DiskGridKind) {n m : ℕ} (hm : 1 ≤ m) {includeOrigin : Bool}
    (hvalid : kind = .ch2 → includeOrigin = true → 1 ≤ n)
    (c : E) (φ ρ : ℝ) :
    diskBarycentricEval kind n m includeOrigin (fun _ _ ↦ c) φ ρ = c := by
  rw [diskBarycentricEval_def, diskBarycentricPlus_def, diskBarycentricMinus_def]
  have hplus_data :
      (fun k : Fin m ↦ diskRadEvenEval kind n includeOrigin
        (fun j ↦ diskGridPlusData (fun (_ : Fin (n + 1)) (_ : Fin (2 * m)) ↦ c) j k) ρ) =
      fun _ ↦ c := by
    ext k
    rw [show (fun j : Fin (n + 1) ↦
        diskGridPlusData (fun (_ : Fin (n + 1)) (_ : Fin (2 * m)) ↦ c) j k) = fun _ ↦ c from
      funext fun j ↦ diskGridPlusData_of_row_const (fun _ ↦ rfl) k,
      diskRadEvenEval_const kind hvalid c ρ]
  have hminus_data :
      (fun k : Fin m ↦ diskRadOddEval kind n includeOrigin
        (fun j ↦ diskGridMinusData (fun (_ : Fin (n + 1)) (_ : Fin (2 * m)) ↦ c) j k) ρ) = 0 := by
    ext k
    rw [show (fun j : Fin (n + 1) ↦
        diskGridMinusData (fun (_ : Fin (n + 1)) (_ : Fin (2 * m)) ↦ c) j k) = 0 from
      funext fun j ↦ diskGridMinusData_of_row_const (fun _ ↦ rfl) k,
      diskRadOddEval_zero_data]
    rfl
  rw [hplus_data, hminus_data, Trigonometric.piPeriodicBarycentricEval_const hm 0 c φ,
    Trigonometric.piAntiperiodicBarycentricEval_eq_sum_cardinalBasis hm 0]
  simp

end TheoremTwoAndProperties

/-! ### 5. Section 4.4 Numerical Example Test Function -/

section NumericalExample

/-- Test function on the unit disk from Section 4.4:
$f(\phi, \rho) = \sin(21\pi(1 + \cos(\pi \rho))(\rho^2 - 2\rho^5\cos(5(\phi - 0.11))))$. -/
noncomputable def diskTestFun (φ ρ : ℝ) : ℂ :=
  (Real.sin (21 * Real.pi * (1 + Real.cos (Real.pi * ρ)) *
    (ρ ^ 2 - 2 * ρ ^ 5 * Real.cos (5 * (φ - 0.11)))) : ℂ)

theorem diskTestFun_def (φ ρ : ℝ) :
    diskTestFun φ ρ =
      (Real.sin (21 * Real.pi * (1 + Real.cos (Real.pi * ρ)) *
        (ρ ^ 2 - 2 * ρ ^ 5 * Real.cos (5 * (φ - 0.11)))) : ℂ) := rfl

/-- At the origin $\rho = 0$, `diskTestFun φ 0 = 0` for every angle $\phi$. -/
@[simp, grind =]
theorem diskTestFun_zero_rad (φ : ℝ) : diskTestFun φ 0 = 0 := by simp [diskTestFun_def]

/-- $2\pi$-periodicity of `diskTestFun` in the polar angle $\phi$. -/
@[simp, grind =]
theorem diskTestFun_periodic_phi (φ ρ : ℝ) :
    diskTestFun (φ + 2 * Real.pi) ρ = diskTestFun φ ρ := by
  rw [diskTestFun_def, diskTestFun_def,
    show 5 * ((φ + 2 * Real.pi) - 0.11) = 5 * (φ - 0.11) + (5 : ℕ) • (2 * Real.pi) by
      simp [nsmul_eq_mul]; ring,
    Real.cos_periodic.nsmul 5]

/-- Non-vacuity instantiation on the Section 4.4 test function `diskTestFun`
with `m = 2`, `n = 1` across `CH1`, `CH2`, and `GL` origin-including disk grids: the origin row
vanishes identically, the interpolant satisfies `IsBMCII Real.pi 1` and descends uniquely to
`C(UnitDisk2, ℂ)`, and exact interpolation holds at all `8` grid nodes. -/
theorem diskTestFun_nonvacuity (kind : DiskGridKind) :
    let f : Fin 2 → Fin 4 → ℂ :=
      fun j k ↦ diskTestFun (diskLonNode 2 k) (diskRadNode kind 1 true j)
    (∀ k : Fin 4, f (Fin.last 1) k = 0) ∧
      DoubleFourierSphere.IsBMCII Real.pi 1 (diskBarycentricEval kind 1 2 true f) ∧
      (∃! D : C(DoubleFourierSphere.UnitDisk2, ℂ),
        ∀ (φ : ℝ) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1),
          D ⟨DoubleFourierSphere.polarPoint φ ρ,
              DoubleFourierSphere.polarPoint_mem_unitDisk2 (abs_le.mpr hρ)⟩ =
            diskBarycentricEval kind 1 2 true f φ ρ) ∧
      (∀ (j : Fin 2) (k : Fin 4),
        diskBarycentricEval kind 1 2 true f (diskLonNode 2 k) (diskRadNode kind 1 true j) =
          diskTestFun (diskLonNode 2 k) (diskRadNode kind 1 true j)) := by
  intro f
  have hvalid : kind = .ch2 → 1 ≤ 1 := fun _ ↦ le_rfl
  have horig : ∀ k : Fin 4, f (Fin.last 1) k = 0 := fun k ↦ by
    change diskTestFun (diskLonNode 2 k) (diskRadNode kind 1 true (Fin.last 1)) = 0
    rw [diskRadNode_true_last kind hvalid, diskTestFun_zero_rad]
  have hbmcii := isBMCII_diskBarycentricEval_origin kind (by decide : 1 ≤ 2) hvalid horig
  have hcont := continuous_diskBarycentricEval kind (by decide : 1 ≤ 2) (includeOrigin := true)
    (fun hk _ ↦ hvalid hk) f
  exact ⟨horig, hbmcii, DoubleFourierSphere.existsUnique_continuousMap_unitDisk2_of_isBMCII
    (diskBarycentricEval kind 1 2 true f) hcont hbmcii,
    fun j k ↦ diskBarycentricEval_grid_node kind (by decide : 1 ≤ 2) (includeOrigin := true)
      (fun hk _ ↦ hvalid hk) (fun _ k' ↦ by rw [horig k', horig ⟨0, by decide⟩]) j k⟩

end NumericalExample

end Papers.arxiv_2410_05439.DiskBarycentric
