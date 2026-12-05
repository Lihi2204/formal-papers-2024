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

public import PaperLib.NumericalAnalysis.Approximation.Barycentric.Polynomial
public import PaperLib.NumericalAnalysis.Approximation.Barycentric.TrigonometricIdentities
public import PaperLib.NumericalAnalysis.Approximation.LegendreNodes
public import Papers.arxiv_2410_05439.DFS

/-!
# Tensor-Product Disk Grids and Chebyshev Barycentric Weight Simplifications

This module formalizes Section 4.1 and the Chebyshev
barycentric weight simplifications of Section 4.2 and Table 2 of Michael Chiwere and Grady B.
Wright,
*Barycentric interpolation formulas for the sphere and the disk* (`arXiv:2410.05439`,
`paper.tex`, lines 928–1419).

## Main declarations

* `Papers.arxiv_2410_05439.DiskBarycentric.DiskGridKind`,
  `Papers.arxiv_2410_05439.DiskBarycentric.diskLonNode`,
  `Papers.arxiv_2410_05439.DiskBarycentric.diskFullDegree`,
  `Papers.arxiv_2410_05439.DiskBarycentric.diskCh1Node`,
  `Papers.arxiv_2410_05439.DiskBarycentric.diskCh2Node`,
  `Papers.arxiv_2410_05439.DiskBarycentric.diskGlNode`,
  `Papers.arxiv_2410_05439.DiskBarycentric.diskRadNode`.
* `Papers.arxiv_2410_05439.DiskBarycentric.strictAnti_diskRadNode`,
  `Papers.arxiv_2410_05439.DiskBarycentric.diskRadNode_mem_Icc`,
  `Papers.arxiv_2410_05439.DiskBarycentric.injective_sq_diskRadNode`,
  `Papers.arxiv_2410_05439.DiskBarycentric.diskRadNode_eq_zero_iff`.
* `Papers.arxiv_2410_05439.DiskBarycentric.ch1EvenWeightOrigin`,
  `Papers.arxiv_2410_05439.DiskBarycentric.ch1EvenWeightNoOrigin`,
  `Papers.arxiv_2410_05439.DiskBarycentric.ch2EvenWeightOrigin`,
  `Papers.arxiv_2410_05439.DiskBarycentric.ch2EvenWeightNoOrigin`,
  `Papers.arxiv_2410_05439.DiskBarycentric.diskRadEvenWeight`.
* `Papers.arxiv_2410_05439.DiskBarycentric.exists_ne_zero_mul_evenBarycentricWeight_ch1Origin`,
  `Papers.arxiv_2410_05439.DiskBarycentric.exists_ne_zero_mul_evenBarycentricWeight_ch1NoOrigin`,
  `Papers.arxiv_2410_05439.DiskBarycentric.exists_ne_zero_mul_evenBarycentricWeight_ch2Origin`,
  `Papers.arxiv_2410_05439.DiskBarycentric.exists_ne_zero_mul_evenBarycentricWeight_ch2NoOrigin`.
* `Papers.arxiv_2410_05439.DiskBarycentric.ch1_evenOrigin_eval_eq`,
  `Papers.arxiv_2410_05439.DiskBarycentric.ch1_oddOrigin_eval_eq`,
  `Papers.arxiv_2410_05439.DiskBarycentric.ch1_evenNoOrigin_eval_eq`,
  `Papers.arxiv_2410_05439.DiskBarycentric.ch1_oddNoOrigin_eval_eq`,
  `Papers.arxiv_2410_05439.DiskBarycentric.ch2_evenOrigin_eval_eq`,
  `Papers.arxiv_2410_05439.DiskBarycentric.ch2_oddOrigin_eval_eq`,
  `Papers.arxiv_2410_05439.DiskBarycentric.ch2_evenNoOrigin_eval_eq`,
  `Papers.arxiv_2410_05439.DiskBarycentric.ch2_oddNoOrigin_eval_eq`.

## Source correspondence

* `paper.tex` (`arXiv:2410.05439`):
  `\label{sec:tensor_product_disk}`, `\label{tbl:radial_formulas}`.
-/

@[expose] public section

namespace Papers.arxiv_2410_05439.DiskBarycentric

open PaperLib

/-! ### 1. Tensor-Product Disk Grids -/

/-- Radial node family for tensor-product grids on the unit disk: Chebyshev points of the first
kind (`ch1`), Chebyshev
points of the second kind (`ch2`), and Gauss–Legendre points (`gl`). -/
inductive DiskGridKind
  | ch1
  | ch2
  | gl
  deriving DecidableEq, Repr

/-- Angular grid nodes `φ_k = π k / m` (`k = 0, …, 2m - 1`) on `[0, 2π)` for tensor-product
disk grids. -/
noncomputable def diskLonNode (m : ℕ) (k : Fin (2 * m)) : ℝ :=
  Trigonometric.equispacedTwoPiNode m 0 k

theorem diskLonNode_def (m : ℕ) (k : Fin (2 * m)) :
    diskLonNode m k = Trigonometric.equispacedTwoPiNode m 0 k := rfl

theorem strictMono_diskLonNode {m : ℕ} (hm : 1 ≤ m) : StrictMono (diskLonNode m) :=
  Trigonometric.strictMono_equispacedTwoPiNode hm 0

theorem injective_diskLonNode {m : ℕ} (hm : 1 ≤ m) : Function.Injective (diskLonNode m) :=
  Trigonometric.injective_equispacedTwoPiNode hm 0

/-- Full doubled-interval polynomial degree `ℓ`: `ℓ = 2n`
when the origin `ρ_n = 0` is included and `ℓ = 2n + 1` when omitted. -/
def diskFullDegree (n : ℕ) (includeOrigin : Bool) : ℕ :=
  if includeOrigin then 2 * n else 2 * n + 1

theorem diskFullDegree_def (n : ℕ) (includeOrigin : Bool) :
    diskFullDegree n includeOrigin = if includeOrigin then 2 * n else 2 * n + 1 := rfl

@[simp] theorem diskFullDegree_true (n : ℕ) : diskFullDegree n true = 2 * n := rfl
@[simp] theorem diskFullDegree_false (n : ℕ) : diskFullDegree n false = 2 * n + 1 := rfl

/-- Radial Chebyshev points of the first kind (`CH1`):
`ρ_j = cos((j + 1 / 2) π / (ℓ + 1))` for `j = 0, …, n`. -/
noncomputable def diskCh1Node (n : ℕ) (includeOrigin : Bool) (j : Fin (n + 1)) : ℝ :=
  Real.cos (((j : ℝ) + 1 / 2) / ((diskFullDegree n includeOrigin + 1 : ℕ) : ℝ) * Real.pi)

theorem diskCh1Node_def (n : ℕ) (includeOrigin : Bool) (j : Fin (n + 1)) :
    diskCh1Node n includeOrigin j =
      Real.cos (((j : ℝ) + 1 / 2) / ((diskFullDegree n includeOrigin + 1 : ℕ) : ℝ) * Real.pi) :=
  rfl

/-- Radial Chebyshev points of the second kind (`CH2`):
`ρ_j = cos(j π / ℓ)` for `j = 0, …, n`. -/
noncomputable def diskCh2Node (n : ℕ) (includeOrigin : Bool) (j : Fin (n + 1)) : ℝ :=
  Real.cos ((j : ℝ) / ((diskFullDegree n includeOrigin : ℕ) : ℝ) * Real.pi)

theorem diskCh2Node_def (n : ℕ) (includeOrigin : Bool) (j : Fin (n + 1)) :
    diskCh2Node n includeOrigin j =
      Real.cos ((j : ℝ) / ((diskFullDegree n includeOrigin : ℕ) : ℝ) * Real.pi) := rfl

/-- Radial Gauss–Legendre half-grid nodes (`GL`). -/
noncomputable def diskGlNode (n : ℕ) (includeOrigin : Bool) (j : Fin (n + 1)) : ℝ :=
  Polynomial.legendreHalfNode n includeOrigin j

theorem diskGlNode_def (n : ℕ) (includeOrigin : Bool) (j : Fin (n + 1)) :
    diskGlNode n includeOrigin j = Polynomial.legendreHalfNode n includeOrigin j := rfl

/-- Unified radial half-grid nodes `ρ_j` (`j = 0, …, n`) for `CH1`, `CH2`, and `GL` disk grids. -/
noncomputable def diskRadNode (kind : DiskGridKind) (n : ℕ) (includeOrigin : Bool)
    (j : Fin (n + 1)) : ℝ :=
  match kind with
  | .ch1 => diskCh1Node n includeOrigin j
  | .ch2 => diskCh2Node n includeOrigin j
  | .gl => diskGlNode n includeOrigin j

theorem diskRadNode_def (kind : DiskGridKind) (n : ℕ) (includeOrigin : Bool)
    (j : Fin (n + 1)) :
    diskRadNode kind n includeOrigin j =
      match kind with
      | .ch1 => diskCh1Node n includeOrigin j
      | .ch2 => diskCh2Node n includeOrigin j
      | .gl => diskGlNode n includeOrigin j := rfl

@[simp] theorem diskRadNode_ch1 (n : ℕ) (includeOrigin : Bool) (j : Fin (n + 1)) :
    diskRadNode .ch1 n includeOrigin j = diskCh1Node n includeOrigin j := rfl
@[simp] theorem diskRadNode_ch2 (n : ℕ) (includeOrigin : Bool) (j : Fin (n + 1)) :
    diskRadNode .ch2 n includeOrigin j = diskCh2Node n includeOrigin j := rfl
@[simp] theorem diskRadNode_gl (n : ℕ) (includeOrigin : Bool) (j : Fin (n + 1)) :
    diskRadNode .gl n includeOrigin j = diskGlNode n includeOrigin j := rfl

private lemma eq_zero_iff_of_strictAnti_last {n : ℕ} {f : Bool → Fin (n + 1) → ℝ}
    (hfalse : ∀ j, f false j ≠ 0) (hanti : StrictAnti (f true))
    (hlast : f true (Fin.last n) = 0) (b : Bool) (j : Fin (n + 1)) :
    f b j = 0 ↔ b = true ∧ j = Fin.last n := by
  cases b with
  | false => simp [hfalse]
  | true =>
    simp only [true_and]
    refine ⟨fun h0 ↦ ?_, fun hj ↦ hj ▸ hlast⟩
    by_contra hj
    have hpos : 0 < f true j := by
      rw [← hlast]; exact hanti (lt_of_le_of_ne (Fin.le_last j) hj)
    linarith

private lemma ch1Angle_mem_Ioc (n : ℕ) (includeOrigin : Bool) (j : Fin (n + 1)) :
    ((j : ℝ) + 1 / 2) / ((diskFullDegree n includeOrigin + 1 : ℕ) : ℝ) * Real.pi ∈
      Set.Ioc (0 : ℝ) (Real.pi / 2) := by
  have hj_le : (j : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.le_of_lt_succ j.isLt)
  have hpi := Real.pi_pos
  cases includeOrigin with
  | true =>
    have hd : (0 : ℝ) < ((diskFullDegree n true + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    refine ⟨by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hd (by norm_num : (0 : ℝ) < 2)]
    simp only [diskFullDegree_true, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    nlinarith
  | false =>
    have hd : (0 : ℝ) < ((diskFullDegree n false + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    refine ⟨by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hd (by norm_num : (0 : ℝ) < 2)]
    simp only [diskFullDegree_false, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    nlinarith

private lemma ch2Angle_mem_Icc {n : ℕ} {includeOrigin : Bool}
    (hvalid : includeOrigin = true → 1 ≤ n) (j : Fin (n + 1)) :
    (j : ℝ) / ((diskFullDegree n includeOrigin : ℕ) : ℝ) * Real.pi ∈
      Set.Icc (0 : ℝ) (Real.pi / 2) := by
  have hj_le : (j : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.le_of_lt_succ j.isLt)
  have hpi := Real.pi_pos
  cases includeOrigin with
  | true =>
    have hn : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hvalid rfl
    have hd : (0 : ℝ) < ((diskFullDegree n true : ℕ) : ℝ) := by
      simp only [diskFullDegree_true]; exact Nat.cast_pos.mpr (by have := hvalid rfl; omega)
    refine ⟨by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hd (by norm_num : (0 : ℝ) < 2)]
    simp only [diskFullDegree_true, Nat.cast_mul, Nat.cast_ofNat]; nlinarith
  | false =>
    have hd : (0 : ℝ) < ((diskFullDegree n false : ℕ) : ℝ) := by
      rw [diskFullDegree_false]; exact Nat.cast_pos.mpr (by omega)
    refine ⟨by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hd (by norm_num : (0 : ℝ) < 2)]
    simp only [diskFullDegree_false, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    nlinarith

@[simp]
theorem diskCh1Node_true_last (n : ℕ) : diskCh1Node n true (Fin.last n) = 0 := by
  rw [diskCh1Node_def, Fin.val_last, diskFullDegree_true]
  have hd : ((2 * n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [show (((n : ℝ) + 1 / 2) / ((2 * n + 1 : ℕ) : ℝ)) * Real.pi = Real.pi / 2 by
    push_cast; field_simp, Real.cos_pi_div_two]

theorem strictAnti_diskCh1Node (n : ℕ) (includeOrigin : Bool) :
    StrictAnti (diskCh1Node n includeOrigin) := by
  intro i j hij
  have hd : (0 : ℝ) < ((diskFullDegree n includeOrigin + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hi := ch1Angle_mem_Ioc n includeOrigin i; have hj := ch1Angle_mem_Ioc n includeOrigin j
  refine Real.strictAntiOn_cos ⟨hi.1.le, by linarith [hi.2, Real.pi_pos]⟩
    ⟨hj.1.le, by linarith [hj.2, Real.pi_pos]⟩ ?_
  have hij' : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
  have hpi := Real.pi_pos; gcongr

theorem diskCh1Node_mem_Icc (n : ℕ) (includeOrigin : Bool) (j : Fin (n + 1)) :
    diskCh1Node n includeOrigin j ∈ Set.Icc (0 : ℝ) 1 := by
  have hm := ch1Angle_mem_Ioc n includeOrigin j; have hpi := Real.pi_pos
  exact ⟨Real.cos_nonneg_of_mem_Icc ⟨by linarith [hm.1], hm.2⟩, Real.cos_le_one _⟩

theorem diskCh1Node_false_pos (n : ℕ) (j : Fin (n + 1)) : 0 < diskCh1Node n false j := by
  have hm := ch1Angle_mem_Ioc n false j; have hpi := Real.pi_pos
  have hj_le : (j : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.le_of_lt_succ j.isLt)
  have hd : (0 : ℝ) < ((diskFullDegree n false + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  refine Real.cos_pos_of_mem_Ioo ⟨by linarith [hm.1], ?_⟩
  rw [div_mul_eq_mul_div, div_lt_div_iff₀ hd (by norm_num : (0 : ℝ) < 2)]
  simp only [diskFullDegree_false, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  nlinarith

theorem diskCh1Node_false_ne_zero (n : ℕ) (j : Fin (n + 1)) : diskCh1Node n false j ≠ 0 :=
  (diskCh1Node_false_pos n j).ne'

theorem diskCh1Node_eq_zero_iff (n : ℕ) (includeOrigin : Bool) (j : Fin (n + 1)) :
    diskCh1Node n includeOrigin j = 0 ↔ includeOrigin = true ∧ j = Fin.last n :=
  eq_zero_iff_of_strictAnti_last (diskCh1Node_false_ne_zero n) (strictAnti_diskCh1Node n true)
    (diskCh1Node_true_last n) includeOrigin j

@[simp]
theorem diskCh2Node_true_last {n : ℕ} (hn : 1 ≤ n) : diskCh2Node n true (Fin.last n) = 0 := by
  rw [diskCh2Node_def, Fin.val_last, diskFullDegree_true]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [show (n : ℝ) / ((2 * n : ℕ) : ℝ) * Real.pi = Real.pi / 2 by push_cast; field_simp,
    Real.cos_pi_div_two]

theorem strictAnti_diskCh2Node {n : ℕ} {includeOrigin : Bool}
    (hvalid : includeOrigin = true → 1 ≤ n) : StrictAnti (diskCh2Node n includeOrigin) := by
  intro i j hij
  have hd : (0 : ℝ) < ((diskFullDegree n includeOrigin : ℕ) : ℝ) := by
    cases includeOrigin with
    | true => simp only [diskFullDegree_true]; exact Nat.cast_pos.mpr (by have := hvalid rfl; omega)
    | false => simp only [diskFullDegree_false]; exact Nat.cast_pos.mpr (by omega)
  have hi := ch2Angle_mem_Icc hvalid i; have hj := ch2Angle_mem_Icc hvalid j
  refine Real.strictAntiOn_cos ⟨hi.1, by linarith [hi.2, Real.pi_pos]⟩
    ⟨hj.1, by linarith [hj.2, Real.pi_pos]⟩ ?_
  have hij' : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
  have hpi := Real.pi_pos; gcongr

theorem diskCh2Node_mem_Icc {n : ℕ} {includeOrigin : Bool}
    (hvalid : includeOrigin = true → 1 ≤ n) (j : Fin (n + 1)) :
    diskCh2Node n includeOrigin j ∈ Set.Icc (0 : ℝ) 1 := by
  have hm := ch2Angle_mem_Icc hvalid j; have hpi := Real.pi_pos
  exact ⟨Real.cos_nonneg_of_mem_Icc ⟨by linarith [hm.1], hm.2⟩, Real.cos_le_one _⟩

theorem diskCh2Node_false_pos (n : ℕ) (j : Fin (n + 1)) : 0 < diskCh2Node n false j := by
  have hm := ch2Angle_mem_Icc (includeOrigin := false) (fun h ↦ by nomatch h) j
  have hj_le : (j : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.le_of_lt_succ j.isLt)
  have hpi := Real.pi_pos
  have hd : (0 : ℝ) < ((diskFullDegree n false : ℕ) : ℝ) := by
    rw [diskFullDegree_false]; exact Nat.cast_pos.mpr (by omega)
  refine Real.cos_pos_of_mem_Ioo ⟨by linarith [hm.1, hpi], ?_⟩
  rw [div_mul_eq_mul_div, div_lt_div_iff₀ hd (by norm_num : (0 : ℝ) < 2)]
  simp only [diskFullDegree_false, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  nlinarith

theorem diskCh2Node_false_ne_zero (n : ℕ) (j : Fin (n + 1)) : diskCh2Node n false j ≠ 0 :=
  (diskCh2Node_false_pos n j).ne'

theorem diskCh2Node_eq_zero_iff {n : ℕ} {includeOrigin : Bool}
    (hvalid : includeOrigin = true → 1 ≤ n) (j : Fin (n + 1)) :
    diskCh2Node n includeOrigin j = 0 ↔ includeOrigin = true ∧ j = Fin.last n := by
  cases includeOrigin with
  | false => simp [diskCh2Node_false_ne_zero]
  | true =>
    exact eq_zero_iff_of_strictAnti_last (diskCh2Node_false_ne_zero n)
      (strictAnti_diskCh2Node (fun _ ↦ hvalid rfl)) (diskCh2Node_true_last (hvalid rfl)) true j

@[simp]
theorem diskGlNode_true_last (n : ℕ) : diskGlNode n true (Fin.last n) = 0 :=
  Polynomial.legendreHalfNode_true_last n

theorem diskGlNode_eq_zero_iff (n : ℕ) (includeOrigin : Bool) (j : Fin (n + 1)) :
    diskGlNode n includeOrigin j = 0 ↔ includeOrigin = true ∧ j = Fin.last n :=
  eq_zero_iff_of_strictAnti_last (Polynomial.legendreHalfNode_false_ne_zero n)
    (Polynomial.strictAnti_legendreHalfNode n true) (diskGlNode_true_last n) includeOrigin j

/-- Under the standing grid validity condition (`1 ≤ n` when `kind = .ch2 ∧ includeOrigin = true`),
`diskRadNode kind n includeOrigin` is strictly decreasing. -/
theorem strictAnti_diskRadNode (kind : DiskGridKind) {n : ℕ} {includeOrigin : Bool}
    (hvalid : kind = .ch2 → includeOrigin = true → 1 ≤ n) :
    StrictAnti (diskRadNode kind n includeOrigin) := by
  cases kind with
  | ch1 => exact strictAnti_diskCh1Node n includeOrigin
  | ch2 => exact strictAnti_diskCh2Node (hvalid rfl)
  | gl => exact Polynomial.strictAnti_legendreHalfNode n includeOrigin

/-- Under the standing grid validity condition, every `diskRadNode` lies in `[0, 1]`. -/
theorem diskRadNode_mem_Icc (kind : DiskGridKind) {n : ℕ} {includeOrigin : Bool}
    (hvalid : kind = .ch2 → includeOrigin = true → 1 ≤ n) (j : Fin (n + 1)) :
    diskRadNode kind n includeOrigin j ∈ Set.Icc (0 : ℝ) 1 := by
  cases kind with
  | ch1 => exact diskCh1Node_mem_Icc n includeOrigin j
  | ch2 => exact diskCh2Node_mem_Icc (hvalid rfl) j
  | gl => exact Set.Ico_subset_Icc_self (Polynomial.legendreHalfNode_mem_Ico n includeOrigin j)

/-- For `includeOrigin = false`, every `diskRadNode` is strictly positive for all `n : ℕ`. -/
theorem diskRadNode_false_pos (kind : DiskGridKind) (n : ℕ) (j : Fin (n + 1)) :
    0 < diskRadNode kind n false j := by
  cases kind with
  | ch1 => exact diskCh1Node_false_pos n j
  | ch2 => exact diskCh2Node_false_pos n j
  | gl => exact (Polynomial.legendreHalfNode_false_mem_Ioo n j).1

/-- For `includeOrigin = false`, no `diskRadNode` vanishes for any `n : ℕ`. -/
theorem diskRadNode_false_ne_zero (kind : DiskGridKind) (n : ℕ) (j : Fin (n + 1)) :
    diskRadNode kind n false j ≠ 0 :=
  (diskRadNode_false_pos kind n j).ne'

/-- Under the standing grid validity condition, squared `diskRadNode` values are strictly
decreasing. -/
theorem strictAnti_sq_diskRadNode (kind : DiskGridKind) {n : ℕ} {includeOrigin : Bool}
    (hvalid : kind = .ch2 → includeOrigin = true → 1 ≤ n) :
    StrictAnti (fun j ↦ diskRadNode kind n includeOrigin j ^ 2) := by
  intro i j hij
  have hlt := strictAnti_diskRadNode kind hvalid hij
  have hi := (diskRadNode_mem_Icc kind hvalid i).1; have hj := (diskRadNode_mem_Icc kind hvalid j).1
  nlinarith

/-- Under the standing grid validity condition, squared `diskRadNode` values are pairwise
distinct. -/
theorem injective_sq_diskRadNode (kind : DiskGridKind) {n : ℕ} {includeOrigin : Bool}
    (hvalid : kind = .ch2 → includeOrigin = true → 1 ≤ n) :
    Function.Injective (fun j ↦ diskRadNode kind n includeOrigin j ^ 2) :=
  (strictAnti_sq_diskRadNode kind hvalid).injective

theorem injective_sq_diskCh1Node (n : ℕ) (includeOrigin : Bool) :
    Function.Injective (fun j ↦ diskCh1Node n includeOrigin j ^ 2) :=
  injective_sq_diskRadNode .ch1 (fun h ↦ by nomatch h)

theorem injective_sq_diskCh2Node {n : ℕ} {includeOrigin : Bool}
    (hvalid : includeOrigin = true → 1 ≤ n) :
    Function.Injective (fun j ↦ diskCh2Node n includeOrigin j ^ 2) :=
  injective_sq_diskRadNode .ch2 (fun _ h ↦ hvalid h)

/-- Under the standing grid validity condition, a radial node vanishes if and only if
`includeOrigin = true` and `j = Fin.last n`. -/
theorem diskRadNode_eq_zero_iff (kind : DiskGridKind) {n : ℕ} {includeOrigin : Bool}
    (hvalid : kind = .ch2 → includeOrigin = true → 1 ≤ n) (j : Fin (n + 1)) :
    diskRadNode kind n includeOrigin j = 0 ↔ includeOrigin = true ∧ j = Fin.last n := by
  cases kind with
  | ch1 => exact diskCh1Node_eq_zero_iff n includeOrigin j
  | ch2 => exact diskCh2Node_eq_zero_iff (hvalid rfl) j
  | gl => exact diskGlNode_eq_zero_iff n includeOrigin j

@[simp]
theorem diskRadNode_true_last (kind : DiskGridKind) {n : ℕ} (hvalid : kind = .ch2 → 1 ≤ n) :
    diskRadNode kind n true (Fin.last n) = 0 :=
  (diskRadNode_eq_zero_iff kind (fun hk _ ↦ hvalid hk) (Fin.last n)).mpr ⟨rfl, rfl⟩

/-! ### 2. Chebyshev Half-Grid Weight Simplifications -/

/-- Explicit even barycentric weights for `CH1` radial grids with origin included (`ℓ = 2n`,
Table 2 `\label{tbl:radial_formulas}`). -/
noncomputable def ch1EvenWeightOrigin (n : ℕ) (j : Fin (n + 1)) : ℝ :=
  (-1 : ℝ) ^ (j : ℕ) * Real.sin ((2 * (j : ℝ) + 1) / (4 * (n : ℝ) + 2) * Real.pi) *
    (if (j : ℕ) = n then (1 / 2 : ℝ) else 1)

theorem ch1EvenWeightOrigin_def (n : ℕ) (j : Fin (n + 1)) :
    ch1EvenWeightOrigin n j =
      (-1 : ℝ) ^ (j : ℕ) * Real.sin ((2 * (j : ℝ) + 1) / (4 * (n : ℝ) + 2) * Real.pi) *
        (if (j : ℕ) = n then (1 / 2 : ℝ) else 1) := rfl

/-- Explicit even barycentric weights for `CH1` radial grids without origin (`ℓ = 2n + 1`,
Table 2 `\label{tbl:radial_formulas}`). -/
noncomputable def ch1EvenWeightNoOrigin (n : ℕ) (j : Fin (n + 1)) : ℝ :=
  (-1 : ℝ) ^ (j : ℕ) * diskCh1Node n false j *
    Real.sin ((2 * (j : ℝ) + 1) / (4 * (n : ℝ) + 4) * Real.pi)

theorem ch1EvenWeightNoOrigin_def (n : ℕ) (j : Fin (n + 1)) :
    ch1EvenWeightNoOrigin n j =
      (-1 : ℝ) ^ (j : ℕ) * diskCh1Node n false j *
        Real.sin ((2 * (j : ℝ) + 1) / (4 * (n : ℝ) + 4) * Real.pi) := rfl

theorem ch1EvenWeightNoOrigin_div_node (n : ℕ) (j : Fin (n + 1)) :
    ch1EvenWeightNoOrigin n j / diskCh1Node n false j =
      (-1 : ℝ) ^ (j : ℕ) * Real.sin ((2 * (j : ℝ) + 1) / (4 * (n : ℝ) + 4) * Real.pi) := by
  rw [ch1EvenWeightNoOrigin_def, mul_right_comm,
    mul_div_cancel_right₀ _ (diskCh1Node_false_ne_zero n j)]

/-- Explicit even barycentric weights for `CH2` radial grids with origin included (`ℓ = 2n`,
Table 2 `\label{tbl:radial_formulas}`). -/
noncomputable def ch2EvenWeightOrigin (n : ℕ) (j : Fin (n + 1)) : ℝ :=
  (-1 : ℝ) ^ (j : ℕ) * (if (j : ℕ) = 0 ∨ (j : ℕ) = n then (1 / 2 : ℝ) else 1)

theorem ch2EvenWeightOrigin_def (n : ℕ) (j : Fin (n + 1)) :
    ch2EvenWeightOrigin n j =
      (-1 : ℝ) ^ (j : ℕ) * (if (j : ℕ) = 0 ∨ (j : ℕ) = n then (1 / 2 : ℝ) else 1) := rfl

/-- Explicit even barycentric weights for `CH2` radial grids without origin (`ℓ = 2n + 1`,
Table 2 `\label{tbl:radial_formulas}`). -/
noncomputable def ch2EvenWeightNoOrigin (n : ℕ) (j : Fin (n + 1)) : ℝ :=
  (-1 : ℝ) ^ (j : ℕ) * diskCh2Node n false j * (if (j : ℕ) = 0 then (1 / 2 : ℝ) else 1)

theorem ch2EvenWeightNoOrigin_def (n : ℕ) (j : Fin (n + 1)) :
    ch2EvenWeightNoOrigin n j =
      (-1 : ℝ) ^ (j : ℕ) * diskCh2Node n false j * (if (j : ℕ) = 0 then (1 / 2 : ℝ) else 1) :=
  rfl

theorem ch2EvenWeightNoOrigin_div_node (n : ℕ) (j : Fin (n + 1)) :
    ch2EvenWeightNoOrigin n j / diskCh2Node n false j =
      (-1 : ℝ) ^ (j : ℕ) * (if (j : ℕ) = 0 then (1 / 2 : ℝ) else 1) := by
  rw [ch2EvenWeightNoOrigin_def, mul_right_comm,
    mul_div_cancel_right₀ _ (diskCh2Node_false_ne_zero n j)]

/-- Unified radial even barycentric weight selector across `CH1`, `CH2`, and `GL` disk grids
(Table 2 `\label{tbl:radial_formulas}`). -/
noncomputable def diskRadEvenWeight (kind : DiskGridKind) (n : ℕ) (includeOrigin : Bool)
    (j : Fin (n + 1)) : ℝ :=
  match kind, includeOrigin with
  | .ch1, true => ch1EvenWeightOrigin n j
  | .ch1, false => ch1EvenWeightNoOrigin n j
  | .ch2, true => ch2EvenWeightOrigin n j
  | .ch2, false => ch2EvenWeightNoOrigin n j
  | .gl, b => Lagrange.evenBarycentricWeight (diskGlNode n b) j

@[simp] theorem diskRadEvenWeight_ch1_true (n : ℕ) (j : Fin (n + 1)) :
    diskRadEvenWeight .ch1 n true j = ch1EvenWeightOrigin n j := rfl
@[simp] theorem diskRadEvenWeight_ch1_false (n : ℕ) (j : Fin (n + 1)) :
    diskRadEvenWeight .ch1 n false j = ch1EvenWeightNoOrigin n j := rfl
@[simp] theorem diskRadEvenWeight_ch2_true (n : ℕ) (j : Fin (n + 1)) :
    diskRadEvenWeight .ch2 n true j = ch2EvenWeightOrigin n j := rfl
@[simp] theorem diskRadEvenWeight_ch2_false (n : ℕ) (j : Fin (n + 1)) :
    diskRadEvenWeight .ch2 n false j = ch2EvenWeightNoOrigin n j := rfl
@[simp] theorem diskRadEvenWeight_gl (n : ℕ) (includeOrigin : Bool) (j : Fin (n + 1)) :
    diskRadEvenWeight .gl n includeOrigin j =
      Lagrange.evenBarycentricWeight (diskGlNode n includeOrigin) j := rfl

private lemma sin_nat_mul_ne_zero {m D : ℕ} {h : ℝ} (hh_pos : 0 < h)
    (hD_pi : (D : ℝ) * h = Real.pi) (hm_pos : 0 < m) (hm_lt : m < D) :
    Real.sin ((m : ℝ) * h) ≠ 0 := by
  refine (Real.sin_pos_of_pos_of_lt_pi ?_ ?_).ne'
  · have : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos; positivity
  · have : (m : ℝ) < (D : ℝ) := Nat.cast_lt.mpr hm_lt; nlinarith

private lemma sin_sub_nat_mul_ne_zero {a b D : ℕ} {h : ℝ} (hh_pos : 0 < h)
    (hD_pi : (D : ℝ) * h = Real.pi) (hab : b < a) (haD : a - b < D) :
    Real.sin (((a : ℝ) - (b : ℝ)) * h) ≠ 0 := by
  rw [← Nat.cast_sub (Nat.le_of_lt hab)]
  exact sin_nat_mul_ne_zero hh_pos hD_pi (by omega) haD

private lemma sin_add_one_mul_ne_zero {a D : ℕ} {h : ℝ} (hh_pos : 0 < h)
    (hD_pi : (D : ℝ) * h = Real.pi) (haD : a + 1 < D) :
    Real.sin (((a : ℝ) + 1) * h) ≠ 0 := by
  rw [show ((a : ℝ) + 1) * h = ((a + 1 : ℕ) : ℝ) * h by push_cast; ring]
  exact sin_nat_mul_ne_zero hh_pos hD_pi (by omega) haD

private lemma cos_nat_mul_ne_zero {m D : ℕ} {h : ℝ} (hh_pos : 0 < h)
    (hD_pi : (D : ℝ) * h = Real.pi) (hm_lt : 2 * m < D) :
    Real.cos ((m : ℝ) * h) ≠ 0 := by
  have hpi := Real.pi_pos; have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  refine (Real.cos_pos_of_mem_Ioo ⟨by linarith [mul_nonneg hm_nonneg hh_pos.le], ?_⟩).ne'
  have : (2 * m : ℝ) < (D : ℝ) := by exact_mod_cast hm_lt
  nlinarith

private lemma cos_sq_sub_cos_sq (α β : ℝ) :
    Real.cos α ^ 2 - Real.cos β ^ 2 = Real.sin (β - α) * Real.sin (β + α) := by
  rw [Real.sin_sub, Real.sin_add]
  have hα := Real.sin_sq_add_cos_sq α; have hβ := Real.sin_sq_add_cos_sq β
  linear_combination -(Real.cos α ^ 2) * hβ + (Real.cos β ^ 2) * hα

private lemma prod_range_div_succ_mul (f : ℕ → ℝ) (a m : ℕ) (hf : ∀ k < m, f (a + k + 1) ≠ 0) :
    (∏ k ∈ Finset.range m, f (a + k) / f (a + k + 1)) * f (a + m) = f a := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, show a + (m + 1) = a + m + 1 by omega, mul_assoc,
      div_mul_cancel₀ _ (hf m (Nat.lt_succ_self m))]
    exact ih (fun k hk ↦ hf k (Nat.lt_succ_of_lt hk))

private lemma prod_range_succ_div_mul (f : ℕ → ℝ) (a m : ℕ) (hf : ∀ k < m, f (a + k) ≠ 0) :
    (∏ k ∈ Finset.range m, f (a + k + 1) / f (a + k)) * f a = f (a + m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, mul_right_comm, ih (fun k hk ↦ hf k (Nat.lt_succ_of_lt hk)),
      show a + (m + 1) = a + m + 1 by omega, mul_div_cancel₀ _ (hf m (Nat.lt_succ_self m))]

private lemma prod_range_sub_div_mul (j : ℕ) (f : ℕ → ℝ) (hf : ∀ k < j, f (j + 1 - k) ≠ 0) :
    (∏ k ∈ Finset.range j, f (j - k) / f (j + 1 - k)) * f (j + 1) = f 1 := by
  induction j generalizing f with
  | zero => simp
  | succ j ih =>
    rw [Finset.prod_range_succ, Nat.add_sub_cancel_left, show j + 2 - j = 2 by omega]
    have hshift :
        ∏ k ∈ Finset.range j, f (j + 1 - k) / f (j + 2 - k) =
          ∏ k ∈ Finset.range j, f ((j - k) + 1) / f ((j + 1 - k) + 1) := by
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      have hk' := Finset.mem_range.mp hk; congr 2 <;> omega
    have h2 : f 2 ≠ 0 := by convert hf j (Nat.lt_succ_self j) using 2; omega
    rw [hshift, mul_right_comm, ih (fun k ↦ f (k + 1)) (fun k hk ↦ by
      have hne := hf k (Nat.lt_succ_of_lt hk); convert hne using 2; omega),
      show (1 + 1 : ℕ) = 2 from rfl]
    exact mul_div_cancel₀ _ h2

private def leftIdx (n k : ℕ) : Fin (n + 1) :=
  ⟨min k n, Nat.lt_succ_of_le (Nat.min_le_right k n)⟩

private def rightIdx {n : ℕ} (j : Fin n) (k : ℕ) : Fin (n + 1) :=
  ⟨min (j.val + 2 + k) n, Nat.lt_succ_of_le (Nat.min_le_right _ n)⟩

private lemma leftIdx_val {n : ℕ} {j : Fin n} {k : ℕ} (hk : k < j.val) :
    ((leftIdx n k : Fin (n + 1)) : ℕ) = k := by
  have := j.isLt; simp only [leftIdx]; omega

private lemma rightIdx_val {n : ℕ} {j : Fin n} {k : ℕ} (hk : k < n - j.val - 1) :
    ((rightIdx j k : Fin (n + 1)) : ℕ) = j.val + 2 + k := by
  have := j.isLt; simp only [rightIdx]; omega

private lemma prod_univ_erase_castSucc_erase_succ {M : Type*} [CommMonoid M] {n : ℕ}
    (j : Fin n) (g : Fin (n + 1) → M) :
    ∏ i ∈ ((Finset.univ : Finset (Fin (n + 1))).erase j.castSucc).erase j.succ, g i =
      (∏ k ∈ Finset.range j.val, g (leftIdx n k)) *
        (∏ k ∈ Finset.range (n - j.val - 1), g (rightIdx j k)) := by
  have hj_lt : j.val < n := j.isLt
  set SL : Finset (Fin (n + 1)) := Finset.univ.filter (fun i ↦ i.val < j.val)
  set SR : Finset (Fin (n + 1)) := Finset.univ.filter (fun i ↦ j.val + 1 < i.val)
  have hdisj : Disjoint SL SR := by
    rw [Finset.disjoint_left]; simp only [SL, SR, Finset.mem_filter, Finset.mem_univ, true_and]
    intro i hi1 hi2; omega
  have hset : ((Finset.univ : Finset (Fin (n + 1))).erase j.castSucc).erase j.succ = SL ∪ SR := by
    rw [Finset.ext_iff]; intro i
    simp only [SL, SR, Finset.mem_erase, Finset.mem_univ, and_true, true_and, Finset.mem_union,
      Finset.mem_filter, ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
    constructor
    · rintro ⟨h1, h2⟩; omega
    · rintro (h1 | h2) <;> exact ⟨by omega, by omega⟩
  have hL : ∏ i ∈ SL, g i = ∏ k ∈ Finset.range j.val, g (leftIdx n k) := by
    symm; refine Finset.prod_bij (fun k _ ↦ leftIdx n k) (fun k hk ↦ ?_) (fun k1 hk1 k2 hk2 h ↦ ?_)
      (fun i hi ↦ ?_) (fun _ _ ↦ rfl)
    · have hk' := Finset.mem_range.mp hk
      simp only [SL, Finset.mem_filter, Finset.mem_univ, true_and, leftIdx_val hk']; exact hk'
    · have hk1' := Finset.mem_range.mp hk1; have hk2' := Finset.mem_range.mp hk2
      have hv := congrArg Fin.val h; rw [leftIdx_val hk1', leftIdx_val hk2'] at hv; exact hv
    · simp only [SL, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨i.val, Finset.mem_range.mpr hi, Fin.ext (by rw [leftIdx_val hi])⟩
  have hR : ∏ i ∈ SR, g i = ∏ k ∈ Finset.range (n - j.val - 1), g (rightIdx j k) := by
    symm; refine Finset.prod_bij (fun k _ ↦ rightIdx j k) (fun k hk ↦ ?_) (fun k1 hk1 k2 hk2 h ↦ ?_)
      (fun i hi ↦ ?_) (fun _ _ ↦ rfl)
    · have hk' := Finset.mem_range.mp hk
      simp only [SR, Finset.mem_filter, Finset.mem_univ, true_and, rightIdx_val hk']; omega
    · have hk1' := Finset.mem_range.mp hk1; have hk2' := Finset.mem_range.mp hk2
      have hv := congrArg Fin.val h; rw [rightIdx_val hk1', rightIdx_val hk2'] at hv; omega
    · simp only [SR, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨i.val - (j.val + 2), Finset.mem_range.mpr (by omega),
        Fin.ext (by rw [rightIdx_val (by omega)]; omega)⟩
  rw [hset, Finset.prod_union hdisj, hL, hR]

private lemma prod_erase_eq_left {n : ℕ} (j : Fin n) (hj : j.val + 1 = n) (g : Fin (n + 1) → ℝ) :
    ∏ i ∈ ((Finset.univ : Finset (Fin (n + 1))).erase j.castSucc).erase j.succ, g i =
      ∏ k ∈ Finset.range j.val, g (leftIdx n k) := by
  have := j.isLt
  rw [prod_univ_erase_castSucc_erase_succ, show n - j.val - 1 = 0 by omega,
    Finset.range_zero, Finset.prod_empty, mul_one]

private lemma prod_erase_eq_right {n : ℕ} (j : Fin n) (hj : j.val = 0) (g : Fin (n + 1) → ℝ) :
    ∏ i ∈ ((Finset.univ : Finset (Fin (n + 1))).erase j.castSucc).erase j.succ, g i =
      ∏ k ∈ Finset.range (n - j.val - 1), g (rightIdx j k) := by
  rw [prod_univ_erase_castSucc_erase_succ, hj, Finset.range_zero, Finset.prod_empty, one_mul]

private lemma evenBarycentricWeight_succ_mul_eq {n : ℕ} {ρ : Fin (n + 1) → ℝ}
    (hρ : Function.Injective fun i ↦ ρ i ^ 2) (j : Fin n) :
    Lagrange.evenBarycentricWeight ρ j.succ *
      (∏ i ∈ ((Finset.univ : Finset (Fin (n + 1))).erase j.castSucc).erase j.succ,
        (ρ j.succ ^ 2 - ρ i ^ 2)) =
      -(Lagrange.evenBarycentricWeight ρ j.castSucc *
        (∏ i ∈ ((Finset.univ : Finset (Fin (n + 1))).erase j.castSucc).erase j.succ,
          (ρ j.castSucc ^ 2 - ρ i ^ 2))) := by
  have hj_ne : j.castSucc ≠ j.succ := Fin.ne_of_lt Fin.castSucc_lt_succ
  rw [Lagrange.evenBarycentricWeight_def, Lagrange.evenBarycentricWeight_def,
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hj_ne.symm, Finset.mem_univ _⟩),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hj_ne, Finset.mem_univ _⟩),
    Finset.erase_right_comm]
  set S := ((Finset.univ : Finset (Fin (n + 1))).erase j.castSucc).erase j.succ
  have hc1 : (∏ i ∈ S, (ρ j.succ ^ 2 - ρ i ^ 2)⁻¹) * (∏ i ∈ S, (ρ j.succ ^ 2 - ρ i ^ 2)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i hi ↦
      inv_mul_cancel₀ (sub_ne_zero.mpr fun h ↦ (Finset.mem_erase.mp hi).1 (hρ h.symm))
  have hc2 :
      (∏ i ∈ S, (ρ j.castSucc ^ 2 - ρ i ^ 2)⁻¹) * (∏ i ∈ S, (ρ j.castSucc ^ 2 - ρ i ^ 2)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i hi ↦ inv_mul_cancel₀ (sub_ne_zero.mpr fun h ↦
      (Finset.mem_erase.mp (Finset.mem_of_mem_erase hi)).1 (hρ h.symm))
  have hinv : (ρ j.succ ^ 2 - ρ j.castSucc ^ 2)⁻¹ = -(ρ j.castSucc ^ 2 - ρ j.succ ^ 2)⁻¹ := by
    rw [← inv_neg, neg_sub]
  calc
    (ρ j.succ ^ 2 - ρ j.castSucc ^ 2)⁻¹ * (∏ i ∈ S, (ρ j.succ ^ 2 - ρ i ^ 2)⁻¹) *
        ∏ i ∈ S, (ρ j.succ ^ 2 - ρ i ^ 2)
      = (ρ j.succ ^ 2 - ρ j.castSucc ^ 2)⁻¹ *
          ((∏ i ∈ S, (ρ j.succ ^ 2 - ρ i ^ 2)⁻¹) * (∏ i ∈ S, (ρ j.succ ^ 2 - ρ i ^ 2))) := by
        ring
    _ = -((ρ j.castSucc ^ 2 - ρ j.succ ^ 2)⁻¹ *
          ((∏ i ∈ S, (ρ j.castSucc ^ 2 - ρ i ^ 2)⁻¹) *
            (∏ i ∈ S, (ρ j.castSucc ^ 2 - ρ i ^ 2)))) := by rw [hc1, hc2, mul_one, mul_one, hinv]
    _ = -((ρ j.castSucc ^ 2 - ρ j.succ ^ 2)⁻¹ * (∏ i ∈ S, (ρ j.castSucc ^ 2 - ρ i ^ 2)⁻¹) *
          ∏ i ∈ S, (ρ j.castSucc ^ 2 - ρ i ^ 2)) := by ring

private lemma weight_step_of_prod_rel {n : ℕ} {ρ : Fin (n + 1) → ℝ}
    (hρ : Function.Injective fun i ↦ ρ i ^ 2) (j : Fin n) {A B w0 w1 : ℝ} (hA : A ≠ 0)
    (hrel : (∏ i ∈ ((Finset.univ : Finset (Fin (n + 1))).erase j.castSucc).erase j.succ,
      (ρ j.castSucc ^ 2 - ρ i ^ 2)) * A =
      (∏ i ∈ ((Finset.univ : Finset (Fin (n + 1))).erase j.castSucc).erase j.succ,
      (ρ j.succ ^ 2 - ρ i ^ 2)) * B)
    (hw_rel : w1 * A = -w0 * B) :
    w1 * Lagrange.evenBarycentricWeight ρ j.castSucc =
      w0 * Lagrange.evenBarycentricWeight ρ j.succ := by
  have hcan := evenBarycentricWeight_succ_mul_eq hρ j
  have hP_ne : ∏ i ∈ ((Finset.univ : Finset (Fin (n + 1))).erase j.castSucc).erase j.succ,
      (ρ j.succ ^ 2 - ρ i ^ 2) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi ↦
      sub_ne_zero.mpr fun heq ↦ (Finset.mem_erase.mp hi).1 (hρ heq).symm
  set PL := ∏ i ∈ ((Finset.univ : Finset (Fin (n + 1))).erase j.castSucc).erase j.succ,
    (ρ j.castSucc ^ 2 - ρ i ^ 2)
  set PR := ∏ i ∈ ((Finset.univ : Finset (Fin (n + 1))).erase j.castSucc).erase j.succ,
    (ρ j.succ ^ 2 - ρ i ^ 2)
  apply mul_left_cancel₀ (mul_ne_zero hP_ne hA)
  calc
    PR * A * (w1 * Lagrange.evenBarycentricWeight ρ j.castSucc)
      = PR * (w1 * A) * Lagrange.evenBarycentricWeight ρ j.castSucc := by ring
    _ = -w0 * (PR * B) * Lagrange.evenBarycentricWeight ρ j.castSucc := by rw [hw_rel]; ring
    _ = -w0 * (PL * A) * Lagrange.evenBarycentricWeight ρ j.castSucc := by rw [hrel]
    _ = w0 * A * -(Lagrange.evenBarycentricWeight ρ j.castSucc * PL) := by ring
    _ = w0 * A * (Lagrange.evenBarycentricWeight ρ j.succ * PR) := by rw [hcan]
    _ = PR * A * (w0 * Lagrange.evenBarycentricWeight ρ j.succ) := by ring

private lemma cos_grid_sq_ratio_prod_lt {n : ℕ} (δ h : ℝ) (j : Fin n)
    (hne1 : ∀ k < j.val, Real.sin (((j.val + 1 - k : ℕ) : ℝ) * h) ≠ 0)
    (hne3 : ∀ k < j.val, Real.sin ((((k + j.val + 1 : ℕ) : ℝ) + 2 * δ) * h) ≠ 0) :
    (∏ k ∈ Finset.range j.val,
        (Real.cos (((j.castSucc : ℝ) + δ) * h) ^ 2 -
          Real.cos (((leftIdx n k : ℝ) + δ) * h) ^ 2)) *
      (Real.sin (((j.val : ℝ) + 1) * h) * Real.sin ((2 * (j.val : ℝ) + 2 * δ) * h)) =
    (∏ k ∈ Finset.range j.val,
        (Real.cos (((j.succ : ℝ) + δ) * h) ^ 2 -
          Real.cos (((leftIdx n k : ℝ) + δ) * h) ^ 2)) *
      (Real.sin ((1 : ℝ) * h) * Real.sin (((j.val : ℝ) + 2 * δ) * h)) := by
  have htele1 :
      (∏ k ∈ Finset.range j.val,
          Real.sin (((j.val - k : ℕ) : ℝ) * h) / Real.sin (((j.val + 1 - k : ℕ) : ℝ) * h)) *
        Real.sin (((j.val : ℝ) + 1) * h) = Real.sin ((1 : ℝ) * h) := by
    have h1 := prod_range_sub_div_mul j.val (fun m ↦ Real.sin ((m : ℝ) * h)) hne1
    rwa [show (((j.val + 1 : ℕ) : ℝ)) = (j.val : ℝ) + 1 by push_cast; ring, Nat.cast_one] at h1
  have htele3 :
      (∏ k ∈ Finset.range j.val,
          Real.sin ((((k + j.val : ℕ) : ℝ) + 2 * δ) * h) /
            Real.sin ((((k + j.val + 1 : ℕ) : ℝ) + 2 * δ) * h)) *
        Real.sin ((2 * (j.val : ℝ) + 2 * δ) * h) = Real.sin (((j.val : ℝ) + 2 * δ) * h) := by
    have h3 := prod_range_div_succ_mul (fun m ↦ Real.sin (((m : ℝ) + 2 * δ) * h)) j.val j.val
      (fun k hk ↦ by
        rw [show (((j.val + k + 1 : ℕ) : ℝ) + 2 * δ) * h =
          (((k + j.val + 1 : ℕ) : ℝ) + 2 * δ) * h by push_cast; ring]
        exact hne3 k hk)
    rw [show (((j.val + j.val : ℕ) : ℝ) + 2 * δ) * h =
      (2 * (j.val : ℝ) + 2 * δ) * h by push_cast; ring] at h3
    refine Eq.trans ?_ h3
    congr 1; refine Finset.prod_congr rfl fun k _ ↦ ?_; congr 2 <;> push_cast <;> ring
  have hL_lt : ∀ k ∈ Finset.range j.val,
      Real.cos (((j.castSucc : ℝ) + δ) * h) ^ 2 -
          Real.cos (((leftIdx n k : ℝ) + δ) * h) ^ 2 =
        (Real.sin (((j.val - k : ℕ) : ℝ) * h) / Real.sin (((j.val + 1 - k : ℕ) : ℝ) * h)) *
          (Real.sin ((((k + j.val : ℕ) : ℝ) + 2 * δ) * h) /
            Real.sin ((((k + j.val + 1 : ℕ) : ℝ) + 2 * δ) * h)) *
          (Real.cos (((j.succ : ℝ) + δ) * h) ^ 2 -
            Real.cos (((leftIdx n k : ℝ) + δ) * h) ^ 2) := by
    intro k hk; have hk' := Finset.mem_range.mp hk
    have hl : ((leftIdx n k : Fin (n + 1)) : ℝ) = (k : ℝ) := by exact_mod_cast leftIdx_val hk'
    rw [hl, cos_sq_sub_cos_sq, cos_sq_sub_cos_sq,
      show ((k : ℝ) + δ) * h - ((j.castSucc : ℝ) + δ) * h = -(((j.val - k : ℕ) : ℝ) * h) by
        simp only [Fin.val_castSucc]; push_cast [Nat.cast_sub (by omega : k ≤ j.val)]; ring,
      show ((k : ℝ) + δ) * h + ((j.castSucc : ℝ) + δ) * h =
          (((k + j.val : ℕ) : ℝ) + 2 * δ) * h by simp only [Fin.val_castSucc]; push_cast; ring,
      show ((k : ℝ) + δ) * h - ((j.succ : ℝ) + δ) * h = -(((j.val + 1 - k : ℕ) : ℝ) * h) by
        simp only [Fin.val_succ]; push_cast [Nat.cast_sub (by omega : k ≤ j.val + 1)]; ring,
      show ((k : ℝ) + δ) * h + ((j.succ : ℝ) + δ) * h =
          (((k + j.val + 1 : ℕ) : ℝ) + 2 * δ) * h by simp only [Fin.val_succ]; push_cast; ring,
      Real.sin_neg, Real.sin_neg, neg_mul]
    have hc := hne1 k hk'; have hd := hne3 k hk'
    calc
      -(Real.sin (((j.val - k : ℕ) : ℝ) * h) * Real.sin ((((k + j.val : ℕ) : ℝ) + 2 * δ) * h))
        = -((Real.sin (((j.val - k : ℕ) : ℝ) * h) / Real.sin (((j.val + 1 - k : ℕ) : ℝ) * h) *
              Real.sin (((j.val + 1 - k : ℕ) : ℝ) * h)) *
            (Real.sin ((((k + j.val : ℕ) : ℝ) + 2 * δ) * h) /
              Real.sin ((((k + j.val + 1 : ℕ) : ℝ) + 2 * δ) * h) *
              Real.sin ((((k + j.val + 1 : ℕ) : ℝ) + 2 * δ) * h))) := by
          rw [div_mul_cancel₀ _ hc, div_mul_cancel₀ _ hd]
      _ = _ := by ring
  rw [Finset.prod_congr rfl hL_lt]; simp only [Finset.prod_mul_distrib]
  set P1 := ∏ k ∈ Finset.range j.val,
    Real.sin (((j.val - k : ℕ) : ℝ) * h) / Real.sin (((j.val + 1 - k : ℕ) : ℝ) * h)
  set P3 := ∏ k ∈ Finset.range j.val,
    Real.sin ((((k + j.val : ℕ) : ℝ) + 2 * δ) * h) /
      Real.sin ((((k + j.val + 1 : ℕ) : ℝ) + 2 * δ) * h)
  set RL := ∏ k ∈ Finset.range j.val,
    (Real.cos (((j.succ : ℝ) + δ) * h) ^ 2 - Real.cos (((leftIdx n k : ℝ) + δ) * h) ^ 2)
  calc
    P1 * P3 * RL * (Real.sin (((j.val : ℝ) + 1) * h) * Real.sin ((2 * (j.val : ℝ) + 2 * δ) * h))
      = RL * (P1 * Real.sin (((j.val : ℝ) + 1) * h)) *
          (P3 * Real.sin ((2 * (j.val : ℝ) + 2 * δ) * h)) := by ring
    _ = RL * (Real.sin ((1 : ℝ) * h) * Real.sin (((j.val : ℝ) + 2 * δ) * h)) := by
        rw [htele1, htele3, mul_assoc]

private lemma cos_grid_sq_ratio_prod_gt {n : ℕ} (δ h : ℝ) (j : Fin n)
    (hne2 : ∀ k < n - j.val - 1, Real.sin (((k + 1 : ℕ) : ℝ) * h) ≠ 0)
    (hne4 : ∀ k < n - j.val - 1, Real.sin ((((2 * j.val + 3 + k : ℕ) : ℝ) + 2 * δ) * h) ≠ 0) :
    (∏ k ∈ Finset.range (n - j.val - 1),
        (Real.cos (((j.castSucc : ℝ) + δ) * h) ^ 2 -
          Real.cos (((rightIdx j k : ℝ) + δ) * h) ^ 2)) *
      (Real.sin ((1 : ℝ) * h) * Real.sin (((n + j.val + 1 : ℝ) + 2 * δ) * h)) =
    (∏ k ∈ Finset.range (n - j.val - 1),
        (Real.cos (((j.succ : ℝ) + δ) * h) ^ 2 -
          Real.cos (((rightIdx j k : ℝ) + δ) * h) ^ 2)) *
      (Real.sin (((n - j.val : ℝ)) * h) * Real.sin ((2 * (j.val : ℝ) + 2 + 2 * δ) * h)) := by
  have hj_lt : j.val < n := j.isLt
  have htele2 :
      (∏ k ∈ Finset.range (n - j.val - 1),
          Real.sin (((k + 2 : ℕ) : ℝ) * h) / Real.sin (((k + 1 : ℕ) : ℝ) * h)) *
        Real.sin ((1 : ℝ) * h) = Real.sin (((n - j.val : ℝ)) * h) := by
    have h2 := prod_range_succ_div_mul (fun m ↦ Real.sin (((m + 1 : ℕ) : ℝ) * h)) 0 (n - j.val - 1)
      (fun k hk ↦ by
        rw [show (((0 + k + 1 : ℕ) : ℝ) * h) = (((k + 1 : ℕ) : ℝ) * h) by push_cast; ring]
        exact hne2 k hk)
    rw [show (((0 + 1 : ℕ) : ℝ) * h) = (1 : ℝ) * h by push_cast; ring,
      show (((0 + (n - j.val - 1) + 1 : ℕ) : ℝ) * h) = (((n - j.val : ℝ)) * h) by
        rw [show 0 + (n - j.val - 1) + 1 = n - j.val by omega, Nat.cast_sub (Nat.le_of_lt hj_lt)]]
      at h2
    refine Eq.trans ?_ h2
    congr 1; refine Finset.prod_congr rfl fun k _ ↦ ?_; congr 2 <;> push_cast <;> ring
  have htele4 :
      (∏ k ∈ Finset.range (n - j.val - 1),
          Real.sin ((((2 * j.val + 2 + k : ℕ) : ℝ) + 2 * δ) * h) /
            Real.sin ((((2 * j.val + 3 + k : ℕ) : ℝ) + 2 * δ) * h)) *
        Real.sin (((n + j.val + 1 : ℝ) + 2 * δ) * h) =
        Real.sin ((2 * (j.val : ℝ) + 2 + 2 * δ) * h) := by
    have h4 := prod_range_div_succ_mul (fun m ↦ Real.sin (((m : ℝ) + 2 * δ) * h))
      (2 * j.val + 2) (n - j.val - 1)
      (fun k hk ↦ by
        rw [show (((2 * j.val + 2 + k + 1 : ℕ) : ℝ) + 2 * δ) * h =
          (((2 * j.val + 3 + k : ℕ) : ℝ) + 2 * δ) * h by push_cast; ring]
        exact hne4 k hk)
    rw [show (((2 * j.val + 2 + (n - j.val - 1) : ℕ) : ℝ) + 2 * δ) * h =
        ((n + j.val + 1 : ℝ) + 2 * δ) * h by
          rw [show 2 * j.val + 2 + (n - j.val - 1) = n + j.val + 1 by omega]; push_cast; ring,
      show (((2 * j.val + 2 : ℕ) : ℝ) + 2 * δ) * h =
        (2 * (j.val : ℝ) + 2 + 2 * δ) * h by push_cast; ring] at h4
    refine Eq.trans ?_ h4
    congr 1; refine Finset.prod_congr rfl fun k _ ↦ ?_; congr 2; push_cast; ring
  have hL_gt : ∀ k ∈ Finset.range (n - j.val - 1),
      Real.cos (((j.castSucc : ℝ) + δ) * h) ^ 2 -
          Real.cos (((rightIdx j k : ℝ) + δ) * h) ^ 2 =
        (Real.sin (((k + 2 : ℕ) : ℝ) * h) / Real.sin (((k + 1 : ℕ) : ℝ) * h)) *
          (Real.sin ((((2 * j.val + 2 + k : ℕ) : ℝ) + 2 * δ) * h) /
            Real.sin ((((2 * j.val + 3 + k : ℕ) : ℝ) + 2 * δ) * h)) *
          (Real.cos (((j.succ : ℝ) + δ) * h) ^ 2 -
            Real.cos (((rightIdx j k : ℝ) + δ) * h) ^ 2) := by
    intro k hk; have hk' := Finset.mem_range.mp hk
    have hr : ((rightIdx j k : Fin (n + 1)) : ℝ) = ((j.val + 2 + k : ℕ) : ℝ) := by
      exact_mod_cast rightIdx_val hk'
    rw [hr, cos_sq_sub_cos_sq, cos_sq_sub_cos_sq,
      show (((j.val + 2 + k : ℕ) : ℝ) + δ) * h - ((j.castSucc : ℝ) + δ) * h =
          ((k + 2 : ℕ) : ℝ) * h by simp only [Fin.val_castSucc]; push_cast; ring,
      show (((j.val + 2 + k : ℕ) : ℝ) + δ) * h + ((j.castSucc : ℝ) + δ) * h =
          (((2 * j.val + 2 + k : ℕ) : ℝ) + 2 * δ) * h by
        simp only [Fin.val_castSucc]; push_cast; ring,
      show (((j.val + 2 + k : ℕ) : ℝ) + δ) * h - ((j.succ : ℝ) + δ) * h =
          ((k + 1 : ℕ) : ℝ) * h by simp only [Fin.val_succ]; push_cast; ring,
      show (((j.val + 2 + k : ℕ) : ℝ) + δ) * h + ((j.succ : ℝ) + δ) * h =
          (((2 * j.val + 3 + k : ℕ) : ℝ) + 2 * δ) * h by simp only [Fin.val_succ]; push_cast; ring]
    have hc := hne2 k hk'; have hd := hne4 k hk'
    calc
      Real.sin (((k + 2 : ℕ) : ℝ) * h) * Real.sin ((((2 * j.val + 2 + k : ℕ) : ℝ) + 2 * δ) * h)
        = (Real.sin (((k + 2 : ℕ) : ℝ) * h) / Real.sin (((k + 1 : ℕ) : ℝ) * h) *
            Real.sin (((k + 1 : ℕ) : ℝ) * h)) *
          (Real.sin ((((2 * j.val + 2 + k : ℕ) : ℝ) + 2 * δ) * h) /
            Real.sin ((((2 * j.val + 3 + k : ℕ) : ℝ) + 2 * δ) * h) *
            Real.sin ((((2 * j.val + 3 + k : ℕ) : ℝ) + 2 * δ) * h)) := by
          rw [div_mul_cancel₀ _ hc, div_mul_cancel₀ _ hd]
      _ = _ := by ring
  rw [Finset.prod_congr rfl hL_gt]; simp only [Finset.prod_mul_distrib]
  set P2 := ∏ k ∈ Finset.range (n - j.val - 1),
    Real.sin (((k + 2 : ℕ) : ℝ) * h) / Real.sin (((k + 1 : ℕ) : ℝ) * h)
  set P4 := ∏ k ∈ Finset.range (n - j.val - 1),
    Real.sin ((((2 * j.val + 2 + k : ℕ) : ℝ) + 2 * δ) * h) /
      Real.sin ((((2 * j.val + 3 + k : ℕ) : ℝ) + 2 * δ) * h)
  set RR := ∏ k ∈ Finset.range (n - j.val - 1),
    (Real.cos (((j.succ : ℝ) + δ) * h) ^ 2 - Real.cos (((rightIdx j k : ℝ) + δ) * h) ^ 2)
  calc
    P2 * P4 * RR * (Real.sin ((1 : ℝ) * h) * Real.sin (((n + j.val + 1 : ℝ) + 2 * δ) * h))
      = RR * (P2 * Real.sin ((1 : ℝ) * h)) *
          (P4 * Real.sin (((n + j.val + 1 : ℝ) + 2 * δ) * h)) := by ring
    _ = RR * (Real.sin (((n - j.val : ℝ)) * h) * Real.sin ((2 * (j.val : ℝ) + 2 + 2 * δ) * h)) := by
        rw [htele2, htele4, mul_assoc]

private lemma cos_grid_sq_ratio_prod_both {n : ℕ} (δ h : ℝ) (j : Fin n)
    (hsin_1h : Real.sin ((1 : ℝ) * h) ≠ 0)
    (hne1 : ∀ k < j.val, Real.sin (((j.val + 1 - k : ℕ) : ℝ) * h) ≠ 0)
    (hne2 : ∀ k < n - j.val - 1, Real.sin (((k + 1 : ℕ) : ℝ) * h) ≠ 0)
    (hne3 : ∀ k < j.val, Real.sin ((((k + j.val + 1 : ℕ) : ℝ) + 2 * δ) * h) ≠ 0)
    (hne4 : ∀ k < n - j.val - 1, Real.sin ((((2 * j.val + 3 + k : ℕ) : ℝ) + 2 * δ) * h) ≠ 0) :
    (∏ i ∈ ((Finset.univ : Finset (Fin (n + 1))).erase j.castSucc).erase j.succ,
        (Real.cos (((j.castSucc : ℝ) + δ) * h) ^ 2 - Real.cos (((i : ℝ) + δ) * h) ^ 2)) *
      (Real.sin (((j.val : ℝ) + 1) * h) * Real.sin ((2 * (j.val : ℝ) + 2 * δ) * h) *
        Real.sin (((n + j.val + 1 : ℝ) + 2 * δ) * h)) =
    (∏ i ∈ ((Finset.univ : Finset (Fin (n + 1))).erase j.castSucc).erase j.succ,
        (Real.cos (((j.succ : ℝ) + δ) * h) ^ 2 - Real.cos (((i : ℝ) + δ) * h) ^ 2)) *
      (Real.sin (((n - j.val : ℝ)) * h) * Real.sin (((j.val : ℝ) + 2 * δ) * h) *
        Real.sin ((2 * (j.val : ℝ) + 2 + 2 * δ) * h)) := by
  rw [prod_univ_erase_castSucc_erase_succ, prod_univ_erase_castSucc_erase_succ]
  have hlt := cos_grid_sq_ratio_prod_lt δ h j hne1 hne3
  have hgt := cos_grid_sq_ratio_prod_gt δ h j hne2 hne4
  exact mul_right_cancel₀ hsin_1h (by linear_combination congrArg₂ (· * ·) hlt hgt)

private lemma cos_half_grid_prod_both {n D : ℕ} {h : ℝ} (hh_pos : 0 < h)
    (hD_pi : (D : ℝ) * h = Real.pi) (hD_ge : 2 * n + 1 ≤ D) (j : Fin n) :
    (∏ i ∈ ((Finset.univ : Finset (Fin (n + 1))).erase j.castSucc).erase j.succ,
        (Real.cos (((j.castSucc : ℝ) + 1 / 2) * h) ^ 2 -
          Real.cos (((i : ℝ) + 1 / 2) * h) ^ 2)) *
      (Real.sin (((j.val : ℝ) + 1) * h) * Real.sin ((2 * (j.val : ℝ) + 1) * h) *
        Real.sin (((n + j.val + 2 : ℝ)) * h)) =
    (∏ i ∈ ((Finset.univ : Finset (Fin (n + 1))).erase j.castSucc).erase j.succ,
        (Real.cos (((j.succ : ℝ) + 1 / 2) * h) ^ 2 -
          Real.cos (((i : ℝ) + 1 / 2) * h) ^ 2)) *
      (Real.sin (((n - j.val : ℝ)) * h) * Real.sin (((j.val : ℝ) + 1) * h) *
        Real.sin ((2 * (j.val : ℝ) + 3) * h)) := by
  have hj_lt := j.isLt
  have h1 : Real.sin ((1 : ℝ) * h) ≠ 0 := by
    simpa using sin_nat_mul_ne_zero (m := 1) (D := D) hh_pos hD_pi (by omega) (by omega)
  have hb := cos_grid_sq_ratio_prod_both (1 / 2) h j h1
    (fun k hk ↦ sin_nat_mul_ne_zero hh_pos hD_pi (by omega) (by omega))
    (fun k hk ↦ sin_nat_mul_ne_zero hh_pos hD_pi (by omega) (by omega))
    (fun k hk ↦ by
      rw [show (((k + j.val + 1 : ℕ) : ℝ) + 2 * (1 / 2 : ℝ)) * h =
        (((k + j.val + 2 : ℕ) : ℝ) * h) by push_cast; ring]
      exact sin_nat_mul_ne_zero hh_pos hD_pi (by omega) (by omega))
    (fun k hk ↦ by
      rw [show (((2 * j.val + 3 + k : ℕ) : ℝ) + 2 * (1 / 2 : ℝ)) * h =
        (((2 * j.val + 4 + k : ℕ) : ℝ) * h) by push_cast; ring]
      exact sin_nat_mul_ne_zero hh_pos hD_pi (by omega) (by omega))
  rw [show (2 * (j.val : ℝ) + 2 * (1 / 2 : ℝ)) * h = (2 * (j.val : ℝ) + 1) * h by ring,
    show ((n + j.val + 1 : ℝ) + 2 * (1 / 2 : ℝ)) * h = ((n + j.val + 2 : ℝ)) * h by ring,
    show ((j.val : ℝ) + 2 * (1 / 2 : ℝ)) * h = ((j.val : ℝ) + 1) * h by ring,
    show (2 * (j.val : ℝ) + 2 + 2 * (1 / 2 : ℝ)) * h = (2 * (j.val : ℝ) + 3) * h by ring] at hb
  exact hb

private lemma cos_zero_grid_prod_gt_zero {n D : ℕ} {h : ℝ} (hh_pos : 0 < h)
    (hD_pi : (D : ℝ) * h = Real.pi) (hD_ge : 2 * n ≤ D) (j : Fin n) (hj0 : j.val = 0) :
    (∏ k ∈ Finset.range (n - j.val - 1),
        (Real.cos (((j.castSucc : ℝ) + 0) * h) ^ 2 -
          Real.cos (((rightIdx j k : ℝ) + 0) * h) ^ 2)) *
      (Real.sin ((1 : ℝ) * h) * Real.sin (((n + 1 : ℝ)) * h)) =
    (∏ k ∈ Finset.range (n - j.val - 1),
        (Real.cos (((j.succ : ℝ) + 0) * h) ^ 2 -
          Real.cos (((rightIdx j k : ℝ) + 0) * h) ^ 2)) *
      (Real.sin ((n : ℝ) * h) * (2 * Real.sin ((1 : ℝ) * h) * Real.cos ((1 : ℝ) * h))) := by
  have hj_lt := j.isLt
  have hgt := cos_grid_sq_ratio_prod_gt 0 h j
    (fun k hk ↦ sin_nat_mul_ne_zero hh_pos hD_pi (by omega) (by omega))
    (fun k hk ↦ by
      rw [show (((2 * j.val + 3 + k : ℕ) : ℝ) + 2 * (0 : ℝ)) * h =
        (((2 * j.val + 3 + k : ℕ) : ℝ) * h) by ring]
      exact sin_nat_mul_ne_zero hh_pos hD_pi (by omega) (by omega))
  have hj0r : (j.val : ℝ) = 0 := Nat.cast_eq_zero.mpr hj0
  rw [hj0r,
    show Real.sin ((2 * (0 : ℝ) + 2 + 2 * (0 : ℝ)) * h) =
        2 * Real.sin ((1 : ℝ) * h) * Real.cos ((1 : ℝ) * h) by
      rw [show (2 * (0 : ℝ) + 2 + 2 * (0 : ℝ)) * h = 2 * ((1 : ℝ) * h) by ring,
        Real.sin_two_mul],
    show ((n + (0 : ℝ) + 1 : ℝ) + 2 * (0 : ℝ)) * h = ((n + 1 : ℝ)) * h by ring,
    show ((n - (0 : ℝ)) : ℝ) * h = (n : ℝ) * h by ring] at hgt
  exact hgt

private lemma cos_zero_grid_prod_both {n D : ℕ} {h : ℝ} (hh_pos : 0 < h)
    (hD_pi : (D : ℝ) * h = Real.pi) (hD_ge : 2 * n ≤ D) (j : Fin n) (_hj0 : j.val ≠ 0) :
    (∏ i ∈ ((Finset.univ : Finset (Fin (n + 1))).erase j.castSucc).erase j.succ,
        (Real.cos (((j.castSucc : ℝ) + 0) * h) ^ 2 - Real.cos (((i : ℝ) + 0) * h) ^ 2)) *
      (Real.sin (((j.val : ℝ) + 1) * h) *
        (2 * Real.sin ((j.val : ℝ) * h) * Real.cos ((j.val : ℝ) * h)) *
        Real.sin (((n + j.val + 1 : ℝ)) * h)) =
    (∏ i ∈ ((Finset.univ : Finset (Fin (n + 1))).erase j.castSucc).erase j.succ,
        (Real.cos (((j.succ : ℝ) + 0) * h) ^ 2 - Real.cos (((i : ℝ) + 0) * h) ^ 2)) *
      (Real.sin (((n - j.val : ℝ)) * h) * Real.sin ((j.val : ℝ) * h) *
        (2 * Real.sin (((j.val : ℝ) + 1) * h) * Real.cos (((j.val : ℝ) + 1) * h))) := by
  have hj_lt := j.isLt
  have h1 : Real.sin ((1 : ℝ) * h) ≠ 0 := by
    simpa using sin_nat_mul_ne_zero (m := 1) (D := D) hh_pos hD_pi (by omega) (by omega)
  have hb := cos_grid_sq_ratio_prod_both 0 h j h1
    (fun k hk ↦ sin_nat_mul_ne_zero hh_pos hD_pi (by omega) (by omega))
    (fun k hk ↦ sin_nat_mul_ne_zero hh_pos hD_pi (by omega) (by omega))
    (fun k hk ↦ by
      rw [show (((k + j.val + 1 : ℕ) : ℝ) + 2 * (0 : ℝ)) * h =
        (((k + j.val + 1 : ℕ) : ℝ) * h) by ring]
      exact sin_nat_mul_ne_zero hh_pos hD_pi (by omega) (by omega))
    (fun k hk ↦ by
      rw [show (((2 * j.val + 3 + k : ℕ) : ℝ) + 2 * (0 : ℝ)) * h =
        (((2 * j.val + 3 + k : ℕ) : ℝ) * h) by ring]
      exact sin_nat_mul_ne_zero hh_pos hD_pi (by omega) (by omega))
  rw [show Real.sin ((2 * (j.val : ℝ) + 2 * (0 : ℝ)) * h) =
        2 * Real.sin ((j.val : ℝ) * h) * Real.cos ((j.val : ℝ) * h) by
      rw [show (2 * (j.val : ℝ) + 2 * (0 : ℝ)) * h = 2 * ((j.val : ℝ) * h) by ring,
        Real.sin_two_mul],
    show Real.sin ((2 * (j.val : ℝ) + 2 + 2 * (0 : ℝ)) * h) =
        2 * Real.sin (((j.val : ℝ) + 1) * h) * Real.cos (((j.val : ℝ) + 1) * h) by
      rw [show (2 * (j.val : ℝ) + 2 + 2 * (0 : ℝ)) * h = 2 * (((j.val : ℝ) + 1) * h) by ring,
        Real.sin_two_mul],
    show ((n + j.val + 1 : ℝ) + 2 * (0 : ℝ)) * h = ((n + j.val + 1 : ℝ)) * h by ring,
    show ((j.val : ℝ) + 2 * (0 : ℝ)) * h = (j.val : ℝ) * h by ring] at hb
  exact hb

private lemma exists_ne_zero_mul_eq_of_succ_ratio {n : ℕ} {w w' : Fin (n + 1) → ℝ}
    (hw0 : w 0 ≠ 0) (hw' : ∀ j, w' j ≠ 0)
    (hratio : ∀ j : Fin n, w j.succ * w' j.castSucc = w j.castSucc * w' j.succ) :
    ∃ c ≠ 0, ∀ j, w j = c * w' j := by
  refine ⟨w 0 / w' 0, div_ne_zero hw0 (hw' 0), fun j ↦ ?_⟩
  rcases j with ⟨k, hk⟩
  induction k with
  | zero => exact (div_mul_cancel₀ (w 0) (hw' 0)).symm
  | succ m ih =>
    let jm : Fin n := ⟨m, Nat.lt_of_succ_lt_succ hk⟩
    have hm_eq : w jm.castSucc = w 0 / w' 0 * w' jm.castSucc := ih (Nat.lt_of_succ_lt hk)
    have hstep := hratio jm
    change w ⟨m + 1, hk⟩ * w' jm.castSucc = w jm.castSucc * w' ⟨m + 1, hk⟩ at hstep
    rw [hm_eq] at hstep
    exact mul_right_cancel₀ (hw' jm.castSucc) (by linear_combination hstep)

/-- `ch1EvenWeightOrigin n` is a nonzero scalar multiple of `Lagrange.evenBarycentricWeight` on
`diskCh1Node n true` for all `n : ℕ`. -/
theorem exists_ne_zero_mul_evenBarycentricWeight_ch1Origin (n : ℕ) :
    ∃ c ≠ 0, ∀ j, ch1EvenWeightOrigin n j =
      c * Lagrange.evenBarycentricWeight (diskCh1Node n true) j := by
  have hρ := injective_sq_diskCh1Node n true
  have hw0 : ch1EvenWeightOrigin n 0 ≠ 0 := by
    rw [ch1EvenWeightOrigin_def]; simp only [Fin.val_zero, pow_zero, one_mul,
      CharP.cast_eq_zero, mul_zero, zero_add]
    have h4n : (0 : ℝ) < 4 * (n : ℝ) + 2 := by positivity
    have hsin : Real.sin (1 / (4 * (n : ℝ) + 2) * Real.pi) ≠ 0 := by
      refine (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_).ne'
      have hpi := Real.pi_pos; rw [div_mul_eq_mul_div, div_lt_iff₀ h4n]; nlinarith
    exact mul_ne_zero hsin (by by_cases hn0 : (0 : ℕ) = n <;> simp [hn0])
  refine exists_ne_zero_mul_eq_of_succ_ratio hw0 (Lagrange.evenBarycentricWeight_ne_zero hρ)
    fun j ↦ ?_
  let h : ℝ := Real.pi / ((2 * n + 1 : ℕ) : ℝ)
  have hh_pos : 0 < h := div_pos Real.pi_pos (Nat.cast_pos.mpr (by omega))
  have hh_D : ((2 * n + 1 : ℕ) : ℝ) * h = Real.pi := mul_div_cancel₀ Real.pi (by positivity)
  have hh_pi : (2 * (n : ℝ) + 1) * h = Real.pi := by push_cast at hh_D; exact hh_D
  have hj_lt : j.val < n := j.isLt
  have hj_le : (j.val : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_of_lt hj_lt
  have hsin_1h : Real.sin ((1 : ℝ) * h) ≠ 0 := by
    simpa using sin_nat_mul_ne_zero (m := 1) (D := 2 * n + 1) hh_pos hh_D (by omega) (by omega)
  have hnode : ∀ i : Fin (n + 1), diskCh1Node n true i = Real.cos (((i : ℝ) + 1 / 2) * h) :=
    fun i ↦ by rw [diskCh1Node_def, diskFullDegree_true]; congr 1; dsimp only [h]; ring
  have hθj : (2 * (j.castSucc : ℝ) + 1) / (4 * (n : ℝ) + 2) * Real.pi =
      ((j.val : ℝ) + 1 / 2) * h := by
    simp only [Fin.val_castSucc]; dsimp only [h]; push_cast; field_simp; ring
  have hθj1 : (2 * (j.succ : ℝ) + 1) / (4 * (n : ℝ) + 2) * Real.pi =
      ((j.val : ℝ) + 3 / 2) * h := by
    simp only [Fin.val_succ]; dsimp only [h]; push_cast; field_simp; ring
  have hsin_2j : Real.sin ((2 * (j.val : ℝ) + 1) * h) =
      2 * Real.sin (((j.val : ℝ) + 1 / 2) * h) * Real.sin (((n - j.val : ℝ)) * h) := by
    rw [show (2 * (j.val : ℝ) + 1) * h = 2 * (((j.val : ℝ) + 1 / 2) * h) by ring,
      show ((n - j.val : ℝ)) * h = Real.pi / 2 - ((j.val : ℝ) + 1 / 2) * h by linarith,
      Real.sin_two_mul, Real.sin_pi_div_two_sub]
  have hne_j1 := sin_add_one_mul_ne_zero hh_pos hh_D (by omega : j.val + 1 < 2 * n + 1)
  rw [ch1EvenWeightOrigin_def, ch1EvenWeightOrigin_def, hθj, hθj1]
  simp only [Fin.val_castSucc, Fin.val_succ, pow_succ, show j.val ≠ n by omega, ↓reduceIte,
    mul_one]
  by_cases hj_last : j.val + 1 = n
  · simp only [hj_last, ↓reduceIte]
    have hj_eq : (j.val : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hj_last
    have hlt_prod := cos_grid_sq_ratio_prod_lt (1 / 2) h j
      (fun k hk ↦ sin_nat_mul_ne_zero hh_pos hh_D (by omega) (by omega))
      (fun k hk ↦ by
        rw [show (((k + j.val + 1 : ℕ) : ℝ) + 2 * (1 / 2 : ℝ)) * h =
          (((k + j.val + 2 : ℕ) : ℝ) * h) by push_cast; ring]
        exact sin_nat_mul_ne_zero hh_pos hh_D (by omega) (by omega))
    simp_rw [← hnode] at hlt_prod
    rw [show ((j.val : ℝ) + 2 * (1 / 2 : ℝ)) * h = ((j.val : ℝ) + 1) * h by ring,
      show (2 * (j.val : ℝ) + 2 * (1 / 2 : ℝ)) * h = (2 * (j.val : ℝ) + 1) * h by ring] at hlt_prod
    have hlt_c :
        (∏ x ∈ Finset.range j.val,
          (diskCh1Node n true j.castSucc ^ 2 - diskCh1Node n true (leftIdx n x) ^ 2)) *
          Real.sin ((2 * (j.val : ℝ) + 1) * h) =
        (∏ x ∈ Finset.range j.val,
          (diskCh1Node n true j.succ ^ 2 - diskCh1Node n true (leftIdx n x) ^ 2)) *
          Real.sin ((1 : ℝ) * h) :=
      mul_right_cancel₀ hne_j1 (by linear_combination hlt_prod)
    rw [hsin_2j, show ((n - j.val : ℝ)) * h = (1 : ℝ) * h by linear_combination h * hj_eq.symm]
      at hlt_c
    have hrel_r :
        (∏ x ∈ Finset.range j.val,
          (diskCh1Node n true j.castSucc ^ 2 - diskCh1Node n true (leftIdx n x) ^ 2)) *
          (2 * Real.sin (((j.val : ℝ) + 1 / 2) * h)) =
        (∏ x ∈ Finset.range j.val,
          (diskCh1Node n true j.succ ^ 2 - diskCh1Node n true (leftIdx n x) ^ 2)) * 1 :=
      mul_right_cancel₀ hsin_1h (by linear_combination hlt_c)
    rw [← prod_erase_eq_left j hj_last
        (fun i ↦ diskCh1Node n true j.castSucc ^ 2 - diskCh1Node n true i ^ 2),
      ← prod_erase_eq_left j hj_last
        (fun i ↦ diskCh1Node n true j.succ ^ 2 - diskCh1Node n true i ^ 2)] at hrel_r
    rw [show ((j.val : ℝ) + 3 / 2) * h = Real.pi / 2 by
        linear_combination 1 / 2 * hh_pi + h * hj_eq, Real.sin_pi_div_two]
    have hA : 2 * Real.sin (((j.val : ℝ) + 1 / 2) * h) ≠ 0 := by
      refine mul_ne_zero two_ne_zero (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_).ne'
      nlinarith [Real.pi_pos]
    exact weight_step_of_prod_rel hρ j hA hrel_r (by ring)
  · simp only [hj_last, ↓reduceIte, mul_one]
    have hboth := cos_half_grid_prod_both hh_pos hh_D (by omega) j
    simp_rw [← hnode] at hboth
    rw [hsin_2j,
      show Real.sin ((2 * (j.val : ℝ) + 3) * h) =
          2 * Real.sin (((j.val : ℝ) + 3 / 2) * h) * Real.sin (((n - j.val - 1 : ℝ)) * h) by
        rw [show (2 * (j.val : ℝ) + 3) * h = 2 * (((j.val : ℝ) + 3 / 2) * h) by ring,
          show ((n - j.val - 1 : ℝ)) * h = Real.pi / 2 - ((j.val : ℝ) + 3 / 2) * h by linarith,
          Real.sin_two_mul, Real.sin_pi_div_two_sub],
      show Real.sin (((n + j.val + 2 : ℝ)) * h) = Real.sin (((n - j.val - 1 : ℝ)) * h) by
        rw [show ((n + j.val + 2 : ℝ)) * h = Real.pi - ((n - j.val - 1 : ℝ)) * h by linarith,
          Real.sin_pi_sub]] at hboth
    have hne_nj := sin_sub_nat_mul_ne_zero hh_pos hh_D hj_lt (by omega : n - j.val < 2 * n + 1)
    have hne_nj1 : Real.sin (((n - j.val - 1 : ℝ)) * h) ≠ 0 := by
      rw [show ((n - j.val - 1 : ℝ)) * h = ((n : ℝ) - ((j.val + 1 : ℕ) : ℝ)) * h by
        push_cast; ring]
      exact sin_sub_nat_mul_ne_zero hh_pos hh_D (by omega) (by omega)
    have hrel :
        (∏ i ∈ ((Finset.univ : Finset (Fin (n + 1))).erase j.castSucc).erase j.succ,
          (diskCh1Node n true j.castSucc ^ 2 - diskCh1Node n true i ^ 2)) *
          Real.sin (((j.val : ℝ) + 1 / 2) * h) =
        (∏ i ∈ ((Finset.univ : Finset (Fin (n + 1))).erase j.castSucc).erase j.succ,
          (diskCh1Node n true j.succ ^ 2 - diskCh1Node n true i ^ 2)) *
          Real.sin (((j.val : ℝ) + 3 / 2) * h) :=
      mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hne_j1) hne_nj) hne_nj1)
        (by linear_combination hboth)
    have hA : Real.sin (((j.val : ℝ) + 1 / 2) * h) ≠ 0 := by
      refine (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_).ne'; nlinarith [Real.pi_pos]
    exact weight_step_of_prod_rel hρ j hA hrel (by ring)

/-- `ch1EvenWeightNoOrigin n` is a nonzero scalar multiple of `Lagrange.evenBarycentricWeight` on
`diskCh1Node n false` for all `n : ℕ`. -/
theorem exists_ne_zero_mul_evenBarycentricWeight_ch1NoOrigin (n : ℕ) :
    ∃ c ≠ 0, ∀ j, ch1EvenWeightNoOrigin n j =
      c * Lagrange.evenBarycentricWeight (diskCh1Node n false) j := by
  have hρ := injective_sq_diskCh1Node n false
  have hw0 : ch1EvenWeightNoOrigin n 0 ≠ 0 := by
    rw [ch1EvenWeightNoOrigin_def]; simp only [Fin.val_zero, pow_zero, one_mul,
      CharP.cast_eq_zero, mul_zero, zero_add]
    refine mul_ne_zero (diskCh1Node_false_ne_zero n 0)
      (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_).ne'
    have hpi := Real.pi_pos; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
  refine exists_ne_zero_mul_eq_of_succ_ratio hw0 (Lagrange.evenBarycentricWeight_ne_zero hρ)
    fun j ↦ ?_
  let h : ℝ := Real.pi / ((2 * n + 2 : ℕ) : ℝ)
  have hh_pos : 0 < h := div_pos Real.pi_pos (Nat.cast_pos.mpr (by omega))
  have hh_D : ((2 * n + 2 : ℕ) : ℝ) * h = Real.pi := mul_div_cancel₀ Real.pi (by positivity)
  have hh_pi : (2 * (n : ℝ) + 2) * h = Real.pi := by push_cast at hh_D; exact hh_D
  have hj_lt : j.val < n := j.isLt
  have hj_le : (j.val : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_of_lt hj_lt
  have hnode : ∀ i : Fin (n + 1), diskCh1Node n false i = Real.cos (((i : ℝ) + 1 / 2) * h) :=
    fun i ↦ by rw [diskCh1Node_def, diskFullDegree_false]; congr 1; dsimp only [h]; ring
  have hθj : (2 * (j.castSucc : ℝ) + 1) / (4 * (n : ℝ) + 4) * Real.pi =
      ((j.val : ℝ) + 1 / 2) * h := by
    simp only [Fin.val_castSucc]; dsimp only [h]; push_cast; field_simp; ring
  have hθj1 : (2 * (j.succ : ℝ) + 1) / (4 * (n : ℝ) + 4) * Real.pi =
      ((j.val : ℝ) + 3 / 2) * h := by
    simp only [Fin.val_succ]; dsimp only [h]; push_cast; field_simp; ring
  have hboth := cos_half_grid_prod_both hh_pos hh_D (by omega) j
  simp_rw [← hnode] at hboth
  rw [show Real.sin ((2 * (j.val : ℝ) + 1) * h) =
        2 * Real.sin (((j.val : ℝ) + 1 / 2) * h) * Real.cos (((j.val : ℝ) + 1 / 2) * h) by
      rw [show (2 * (j.val : ℝ) + 1) * h = 2 * (((j.val : ℝ) + 1 / 2) * h) by ring,
        Real.sin_two_mul],
    show Real.sin ((2 * (j.val : ℝ) + 3) * h) =
        2 * Real.sin (((j.val : ℝ) + 3 / 2) * h) * Real.cos (((j.val : ℝ) + 3 / 2) * h) by
      rw [show (2 * (j.val : ℝ) + 3) * h = 2 * (((j.val : ℝ) + 3 / 2) * h) by ring,
        Real.sin_two_mul],
    show Real.sin (((n + j.val + 2 : ℝ)) * h) = Real.sin (((n - j.val : ℝ)) * h) by
      rw [show ((n + j.val + 2 : ℝ)) * h = Real.pi - ((n - j.val : ℝ)) * h by linarith,
        Real.sin_pi_sub]] at hboth
  have hne_j1 := sin_add_one_mul_ne_zero hh_pos hh_D (by omega : j.val + 1 < 2 * n + 2)
  have hne_nj := sin_sub_nat_mul_ne_zero hh_pos hh_D hj_lt (by omega : n - j.val < 2 * n + 2)
  have hrel :
      (∏ i ∈ ((Finset.univ : Finset (Fin (n + 1))).erase j.castSucc).erase j.succ,
        (diskCh1Node n false j.castSucc ^ 2 - diskCh1Node n false i ^ 2)) *
        (Real.sin (((j.val : ℝ) + 1 / 2) * h) * Real.cos (((j.val : ℝ) + 1 / 2) * h)) =
      (∏ i ∈ ((Finset.univ : Finset (Fin (n + 1))).erase j.castSucc).erase j.succ,
        (diskCh1Node n false j.succ ^ 2 - diskCh1Node n false i ^ 2)) *
        (Real.sin (((j.val : ℝ) + 3 / 2) * h) * Real.cos (((j.val : ℝ) + 3 / 2) * h)) :=
    mul_right_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero hne_j1) hne_nj)
      (by linear_combination hboth)
  rw [ch1EvenWeightNoOrigin_def, ch1EvenWeightNoOrigin_def, hnode j.castSucc, hnode j.succ,
    hθj, hθj1]
  simp only [Fin.val_castSucc, Fin.val_succ, pow_succ]
  have hA : Real.sin (((j.val : ℝ) + 1 / 2) * h) * Real.cos (((j.val : ℝ) + 1 / 2) * h) ≠ 0 := by
    have h1 := diskCh1Node_false_ne_zero n j.castSucc
    rw [hnode j.castSucc, Fin.val_castSucc] at h1
    have h2 : Real.sin (((j.val : ℝ) + 1 / 2) * h) ≠ 0 := by
      refine (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_).ne'; nlinarith [Real.pi_pos]
    exact mul_ne_zero h2 h1
  rw [show (((j.val + 1 : ℕ) : ℝ) + 1 / 2) * h = ((j.val : ℝ) + 3 / 2) * h by push_cast; ring]
  exact weight_step_of_prod_rel hρ j hA hrel (by ring)

/-- For `1 ≤ n`, `ch2EvenWeightOrigin n` is a nonzero scalar multiple of
`Lagrange.evenBarycentricWeight` on `diskCh2Node n true`. -/
theorem exists_ne_zero_mul_evenBarycentricWeight_ch2Origin {n : ℕ} (hn : 1 ≤ n) :
    ∃ c ≠ 0, ∀ j, ch2EvenWeightOrigin n j =
      c * Lagrange.evenBarycentricWeight (diskCh2Node n true) j := by
  have hρ := injective_sq_diskCh2Node (includeOrigin := true) (fun _ ↦ hn)
  have hw0 : ch2EvenWeightOrigin n 0 ≠ 0 := by rw [ch2EvenWeightOrigin_def]; simp
  refine exists_ne_zero_mul_eq_of_succ_ratio hw0 (Lagrange.evenBarycentricWeight_ne_zero hρ)
    fun j ↦ ?_
  let h : ℝ := Real.pi / ((2 * n : ℕ) : ℝ)
  have hh_pos : 0 < h := div_pos Real.pi_pos (Nat.cast_pos.mpr (by omega))
  have hh_D : ((2 * n : ℕ) : ℝ) * h = Real.pi := mul_div_cancel₀ Real.pi (by positivity)
  have hh_pi : (2 * (n : ℝ)) * h = Real.pi := by push_cast at hh_D; exact hh_D
  have hh_half : (n : ℝ) * h = Real.pi / 2 := by linarith
  have hj_lt : j.val < n := j.isLt
  have hsin_1h : Real.sin ((1 : ℝ) * h) ≠ 0 := by
    simpa using sin_nat_mul_ne_zero (m := 1) (D := 2 * n) hh_pos hh_D (by omega) (by omega)
  have hnode : ∀ i : Fin (n + 1), diskCh2Node n true i = Real.cos (((i : ℝ) + 0) * h) := fun i ↦ by
    rw [diskCh2Node_def, diskFullDegree_true]; congr 1; dsimp only [h]; ring
  rw [ch2EvenWeightOrigin_def, ch2EvenWeightOrigin_def]
  simp only [Fin.val_castSucc, Fin.val_succ, pow_succ, show j.val ≠ n by omega, or_false,
    show j.val + 1 ≠ 0 by omega, false_or]
  by_cases hj0 : j.val = 0
  · simp only [hj0, ↓reduceIte]
    by_cases hn1 : 1 = n
    · simp only [zero_add, hn1, ↓reduceIte]
      have hr0 : n - j.val - 1 = 0 := by omega
      have hPL1 : (∏ i ∈ ((Finset.univ : Finset (Fin (n + 1))).erase j.castSucc).erase j.succ,
          (diskCh2Node n true j.castSucc ^ 2 - diskCh2Node n true i ^ 2)) = 1 := by
        rw [prod_erase_eq_right j hj0, hr0, Finset.range_zero, Finset.prod_empty]
      have hPR1 : (∏ i ∈ ((Finset.univ : Finset (Fin (n + 1))).erase j.castSucc).erase j.succ,
          (diskCh2Node n true j.succ ^ 2 - diskCh2Node n true i ^ 2)) = 1 := by
        rw [prod_erase_eq_right j hj0, hr0, Finset.range_zero, Finset.prod_empty]
      exact weight_step_of_prod_rel hρ j one_ne_zero (by rw [hPL1, hPR1]) (by ring)
    · simp only [zero_add, hn1, ↓reduceIte]
      have hcos_1h : Real.cos ((1 : ℝ) * h) ≠ 0 := by
        have hn2 : 2 ≤ n := by omega
        simpa using cos_nat_mul_ne_zero (m := 1) (D := 2 * n) hh_pos hh_D (by omega)
      have hgt_prod := cos_zero_grid_prod_gt_zero hh_pos hh_D (by omega) j hj0
      simp_rw [← hnode] at hgt_prod
      rw [← prod_erase_eq_right j hj0
          (fun i ↦ diskCh2Node n true j.castSucc ^ 2 - diskCh2Node n true i ^ 2),
        ← prod_erase_eq_right j hj0
          (fun i ↦ diskCh2Node n true j.succ ^ 2 - diskCh2Node n true i ^ 2),
        show Real.sin ((n : ℝ) * h) = 1 by rw [hh_half, Real.sin_pi_div_two],
        show Real.sin (((n + 1 : ℝ)) * h) = Real.cos ((1 : ℝ) * h) by
          rw [show ((n + 1 : ℝ)) * h = (1 : ℝ) * h + Real.pi / 2 by linarith,
            Real.sin_add_pi_div_two]] at hgt_prod
      have hrel :
          (∏ i ∈ ((Finset.univ : Finset (Fin (n + 1))).erase j.castSucc).erase j.succ,
            (diskCh2Node n true j.castSucc ^ 2 - diskCh2Node n true i ^ 2)) * 1 =
          (∏ i ∈ ((Finset.univ : Finset (Fin (n + 1))).erase j.castSucc).erase j.succ,
            (diskCh2Node n true j.succ ^ 2 - diskCh2Node n true i ^ 2)) * 2 :=
        mul_right_cancel₀ (mul_ne_zero hsin_1h hcos_1h) (by linear_combination hgt_prod)
      exact weight_step_of_prod_rel hρ j one_ne_zero hrel (by ring)
  · simp only [hj0, ↓reduceIte]
    have hcos_1h : Real.cos ((1 : ℝ) * h) ≠ 0 := by
      have hn2 : 2 ≤ n := by omega
      simpa using cos_nat_mul_ne_zero (m := 1) (D := 2 * n) hh_pos hh_D (by omega)
    by_cases hj_last : j.val + 1 = n
    · simp only [hj_last, ↓reduceIte]
      have hlt_prod := cos_grid_sq_ratio_prod_lt 0 h j
        (fun k hk ↦ sin_nat_mul_ne_zero hh_pos hh_D (by omega) (by omega))
        (fun k hk ↦ by
          rw [show (((k + j.val + 1 : ℕ) : ℝ) + 2 * (0 : ℝ)) * h =
            (((k + j.val + 1 : ℕ) : ℝ) * h) by ring]
          exact sin_nat_mul_ne_zero hh_pos hh_D (by omega) (by omega))
      simp_rw [← hnode] at hlt_prod
      rw [← prod_erase_eq_left j hj_last
          (fun i ↦ diskCh2Node n true j.castSucc ^ 2 - diskCh2Node n true i ^ 2),
        ← prod_erase_eq_left j hj_last
          (fun i ↦ diskCh2Node n true j.succ ^ 2 - diskCh2Node n true i ^ 2)] at hlt_prod
      have hj_eq : (j.val : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hj_last
      rw [show Real.sin (((j.val : ℝ) + 1) * h) = 1 by rw [hj_eq, hh_half, Real.sin_pi_div_two],
        show Real.sin (((j.val : ℝ) + 2 * (0 : ℝ)) * h) = Real.cos ((1 : ℝ) * h) by
          rw [show ((j.val : ℝ) + 2 * (0 : ℝ)) * h = Real.pi / 2 - (1 : ℝ) * h by
            linear_combination h * hj_eq + hh_half, Real.sin_pi_div_two_sub],
        show Real.sin ((2 * (j.val : ℝ) + 2 * (0 : ℝ)) * h) =
            2 * Real.sin ((1 : ℝ) * h) * Real.cos ((1 : ℝ) * h) by
          rw [show (2 * (j.val : ℝ) + 2 * (0 : ℝ)) * h = Real.pi - 2 * ((1 : ℝ) * h) by
              linear_combination 2 * h * hj_eq + hh_pi,
            Real.sin_pi_sub, Real.sin_two_mul]] at hlt_prod
      have hrel :
          (∏ i ∈ ((Finset.univ : Finset (Fin (n + 1))).erase j.castSucc).erase j.succ,
            (diskCh2Node n true j.castSucc ^ 2 - diskCh2Node n true i ^ 2)) * 2 =
          (∏ i ∈ ((Finset.univ : Finset (Fin (n + 1))).erase j.castSucc).erase j.succ,
            (diskCh2Node n true j.succ ^ 2 - diskCh2Node n true i ^ 2)) * 1 :=
        mul_right_cancel₀ (mul_ne_zero hsin_1h hcos_1h) (by linear_combination hlt_prod)
      exact weight_step_of_prod_rel hρ j two_ne_zero hrel (by ring)
    · simp only [hj_last, ↓reduceIte, mul_one]
      have hboth := cos_zero_grid_prod_both hh_pos hh_D (by omega) j hj0
      simp_rw [← hnode] at hboth
      rw [show Real.sin (((n - j.val : ℝ)) * h) = Real.cos ((j.val : ℝ) * h) by
          rw [show ((n - j.val : ℝ)) * h = Real.pi / 2 - (j.val : ℝ) * h by linarith,
            Real.sin_pi_div_two_sub],
        show Real.sin (((n + j.val + 1 : ℝ)) * h) = Real.cos (((j.val : ℝ) + 1) * h) by
          rw [show ((n + j.val + 1 : ℝ)) * h = ((j.val : ℝ) + 1) * h + Real.pi / 2 by linarith,
            Real.sin_add_pi_div_two]] at hboth
      have hne_sj1 := sin_add_one_mul_ne_zero hh_pos hh_D (by omega : j.val + 1 < 2 * n)
      have hne_sj := sin_nat_mul_ne_zero hh_pos hh_D (Nat.pos_of_ne_zero hj0)
        (by omega : j.val < 2 * n)
      have hne_cj := cos_nat_mul_ne_zero hh_pos hh_D (by omega : 2 * j.val < 2 * n)
      have hne_cj1 : Real.cos (((j.val : ℝ) + 1) * h) ≠ 0 := by
        rw [show ((j.val : ℝ) + 1) * h = ((j.val + 1 : ℕ) : ℝ) * h by push_cast; ring]
        exact cos_nat_mul_ne_zero hh_pos hh_D (by omega)
      have hrel :
          (∏ i ∈ ((Finset.univ : Finset (Fin (n + 1))).erase j.castSucc).erase j.succ,
            (diskCh2Node n true j.castSucc ^ 2 - diskCh2Node n true i ^ 2)) * 1 =
          (∏ i ∈ ((Finset.univ : Finset (Fin (n + 1))).erase j.castSucc).erase j.succ,
            (diskCh2Node n true j.succ ^ 2 - diskCh2Node n true i ^ 2)) * 1 :=
        mul_right_cancel₀
          (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hne_sj1) hne_sj) hne_cj)
            hne_cj1)
          (by linear_combination hboth)
      exact weight_step_of_prod_rel hρ j one_ne_zero hrel (by ring)

/-- `ch2EvenWeightNoOrigin n` is a nonzero scalar multiple of `Lagrange.evenBarycentricWeight` on
`diskCh2Node n false` for all `n : ℕ`. -/
theorem exists_ne_zero_mul_evenBarycentricWeight_ch2NoOrigin (n : ℕ) :
    ∃ c ≠ 0, ∀ j, ch2EvenWeightNoOrigin n j =
      c * Lagrange.evenBarycentricWeight (diskCh2Node n false) j := by
  have hρ := injective_sq_diskCh2Node (n := n) (includeOrigin := false) (fun h ↦ by nomatch h)
  have hw0 : ch2EvenWeightNoOrigin n 0 ≠ 0 := by
    rw [ch2EvenWeightNoOrigin_def]; simp [diskCh2Node_false_ne_zero n 0]
  refine exists_ne_zero_mul_eq_of_succ_ratio hw0 (Lagrange.evenBarycentricWeight_ne_zero hρ)
    fun j ↦ ?_
  let h : ℝ := Real.pi / ((2 * n + 1 : ℕ) : ℝ)
  have hh_pos : 0 < h := div_pos Real.pi_pos (Nat.cast_pos.mpr (by omega))
  have hh_D : ((2 * n + 1 : ℕ) : ℝ) * h = Real.pi := mul_div_cancel₀ Real.pi (by positivity)
  have hh_pi : (2 * (n : ℝ) + 1) * h = Real.pi := by push_cast at hh_D; exact hh_D
  have hj_lt : j.val < n := j.isLt
  have hsin_1h : Real.sin ((1 : ℝ) * h) ≠ 0 := by
    simpa using sin_nat_mul_ne_zero (m := 1) (D := 2 * n + 1) hh_pos hh_D (by omega) (by omega)
  have hnode : ∀ i : Fin (n + 1), diskCh2Node n false i = Real.cos (((i : ℝ) + 0) * h) := fun i ↦ by
    rw [diskCh2Node_def, diskFullDegree_false]; congr 1; dsimp only [h]; ring
  have hne_nj := sin_sub_nat_mul_ne_zero hh_pos hh_D hj_lt (by omega : n - j.val < 2 * n + 1)
  have hcos_j := cos_nat_mul_ne_zero hh_pos hh_D (by omega : 2 * j.val < 2 * n + 1)
  rw [ch2EvenWeightNoOrigin_def, ch2EvenWeightNoOrigin_def, hnode j.castSucc, hnode j.succ]
  simp only [Fin.val_castSucc, Fin.val_succ, pow_succ, show j.val + 1 ≠ 0 by omega, ↓reduceIte,
    mul_one]
  by_cases hj0 : j.val = 0
  · simp only [hj0, ↓reduceIte]
    have hgt_prod := cos_zero_grid_prod_gt_zero hh_pos hh_D (by omega) j hj0
    simp_rw [← hnode] at hgt_prod
    rw [← prod_erase_eq_right j hj0
        (fun i ↦ diskCh2Node n false j.castSucc ^ 2 - diskCh2Node n false i ^ 2),
      ← prod_erase_eq_right j hj0
        (fun i ↦ diskCh2Node n false j.succ ^ 2 - diskCh2Node n false i ^ 2),
      show Real.sin (((n + 1 : ℝ)) * h) = Real.sin ((n : ℝ) * h) by
        rw [show ((n + 1 : ℝ)) * h = Real.pi - (n : ℝ) * h by linarith, Real.sin_pi_sub]]
      at hgt_prod
    have hne_n : Real.sin ((n : ℝ) * h) ≠ 0 := by simpa [hj0] using hne_nj
    have hrel :
        (∏ i ∈ ((Finset.univ : Finset (Fin (n + 1))).erase j.castSucc).erase j.succ,
          (diskCh2Node n false j.castSucc ^ 2 - diskCh2Node n false i ^ 2)) * 1 =
        (∏ i ∈ ((Finset.univ : Finset (Fin (n + 1))).erase j.castSucc).erase j.succ,
          (diskCh2Node n false j.succ ^ 2 - diskCh2Node n false i ^ 2)) *
          (2 * Real.cos ((1 : ℝ) * h)) :=
      mul_right_cancel₀ (mul_ne_zero hsin_1h hne_n) (by linear_combination hgt_prod)
    rw [show Real.cos ((((0 : ℕ) : ℝ) + 0) * h) = 1 by simp]
    exact weight_step_of_prod_rel hρ j one_ne_zero hrel
      (by rw [show (((0 + 1 : ℕ) : ℝ) + 0) * h = (1 : ℝ) * h by push_cast; ring]; ring)
  · simp only [hj0, ↓reduceIte, mul_one]
    have hboth := cos_zero_grid_prod_both hh_pos hh_D (by omega) j hj0
    simp_rw [← hnode] at hboth
    rw [show Real.sin (((n + j.val + 1 : ℝ)) * h) = Real.sin (((n - j.val : ℝ)) * h) by
        rw [show ((n + j.val + 1 : ℝ)) * h = Real.pi - ((n - j.val : ℝ)) * h by linarith,
          Real.sin_pi_sub]] at hboth
    have hne_sj1 := sin_add_one_mul_ne_zero hh_pos hh_D (by omega : j.val + 1 < 2 * n + 1)
    have hne_sj := sin_nat_mul_ne_zero hh_pos hh_D (Nat.pos_of_ne_zero hj0)
      (by omega : j.val < 2 * n + 1)
    have hrel :
        (∏ i ∈ ((Finset.univ : Finset (Fin (n + 1))).erase j.castSucc).erase j.succ,
          (diskCh2Node n false j.castSucc ^ 2 - diskCh2Node n false i ^ 2)) *
          Real.cos ((j.val : ℝ) * h) =
        (∏ i ∈ ((Finset.univ : Finset (Fin (n + 1))).erase j.castSucc).erase j.succ,
          (diskCh2Node n false j.succ ^ 2 - diskCh2Node n false i ^ 2)) *
          Real.cos (((j.val : ℝ) + 1) * h) :=
      mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hne_sj1) hne_sj) hne_nj)
        (by linear_combination hboth)
    rw [show (((j.val + 1 : ℕ) : ℝ) + 0) * h = ((j.val : ℝ) + 1) * h by push_cast; ring,
      show ((j.val : ℝ) + 0) * h = (j.val : ℝ) * h by ring]
    exact weight_step_of_prod_rel hρ j hcos_j hrel (by ring)

/-- Unified nonzero-scalar-multiple theorem for `diskRadEvenWeight` across `CH1`, `CH2`, and `GL`
disk grids under the standing grid validity condition. -/
theorem exists_ne_zero_mul_evenBarycentricWeight_diskRadEvenWeight (kind : DiskGridKind)
    {n : ℕ} {includeOrigin : Bool} (hvalid : kind = .ch2 → includeOrigin = true → 1 ≤ n) :
    ∃ c ≠ 0, ∀ j, diskRadEvenWeight kind n includeOrigin j =
      c * Lagrange.evenBarycentricWeight (diskRadNode kind n includeOrigin) j := by
  cases kind with
  | ch1 =>
    cases includeOrigin with
    | true => exact exists_ne_zero_mul_evenBarycentricWeight_ch1Origin n
    | false => exact exists_ne_zero_mul_evenBarycentricWeight_ch1NoOrigin n
  | ch2 =>
    cases includeOrigin with
    | true => exact exists_ne_zero_mul_evenBarycentricWeight_ch2Origin (hvalid rfl rfl)
    | false => exact exists_ne_zero_mul_evenBarycentricWeight_ch2NoOrigin n
  | gl => exact ⟨1, one_ne_zero, fun j ↦ (one_mul _).symm⟩

/-! ### 3. Table 2 Chebyshev Radial Formula Equivalences -/

section RadialEval

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **Table 2, Row 1, Column 1**: `CH1` even radial interpolant
with origin included (`ℓ = 2n`). -/
theorem ch1_evenOrigin_eval_eq (n : ℕ) (f : Fin (n + 1) → E) (x : ℝ) :
    Lagrange.evenWeightedBarycentricEval (diskCh1Node n true) (ch1EvenWeightOrigin n) f x =
      Lagrange.evenBarycentricEval (diskCh1Node n true) f x := by
  obtain ⟨c, hc, hw⟩ := exists_ne_zero_mul_evenBarycentricWeight_ch1Origin n
  exact Lagrange.evenWeightedBarycentricEval_const_mul_weights hc hw f x

/-- **Table 2, Row 1, Column 2**: `CH1` odd radial interpolant
with origin included (`ℓ = 2n`). -/
theorem ch1_oddOrigin_eval_eq (n : ℕ) (f : Fin (n + 1) → E) (x : ℝ) :
    Lagrange.oddOriginWeightedBarycentricEval (diskCh1Node n true) (ch1EvenWeightOrigin n) f x =
      Lagrange.oddOriginBarycentricEval (diskCh1Node n true) f x := by
  obtain ⟨c, hc, hw⟩ := exists_ne_zero_mul_evenBarycentricWeight_ch1Origin n
  exact Lagrange.oddOriginWeightedBarycentricEval_const_mul_weights hc hw f x

theorem ch1_oddOrigin_eval_eq_smul_even (n : ℕ) (f : Fin (n + 1) → E) (x : ℝ) :
    Lagrange.oddOriginWeightedBarycentricEval (diskCh1Node n true) (ch1EvenWeightOrigin n) f x =
      x • Lagrange.evenBarycentricEval (fun i : Fin n ↦ diskCh1Node n true i.castSucc)
        (fun i : Fin n ↦ (diskCh1Node n true i.castSucc)⁻¹ • f i.castSucc) x := by
  obtain ⟨c, hc, hw⟩ := exists_ne_zero_mul_evenBarycentricWeight_ch1Origin n
  exact Lagrange.oddOriginWeightedBarycentricEval_eq_smul_evenBarycentricEval
    (injective_sq_diskCh1Node n true) (diskCh1Node_true_last n) hc hw f x

/-- **Table 2, Row 1, Column 3**: `CH1` even radial interpolant
without origin (`ℓ = 2n + 1`). -/
theorem ch1_evenNoOrigin_eval_eq (n : ℕ) (f : Fin (n + 1) → E) (x : ℝ) :
    Lagrange.evenWeightedBarycentricEval (diskCh1Node n false) (ch1EvenWeightNoOrigin n) f x =
      Lagrange.evenBarycentricEval (diskCh1Node n false) f x := by
  obtain ⟨c, hc, hw⟩ := exists_ne_zero_mul_evenBarycentricWeight_ch1NoOrigin n
  exact Lagrange.evenWeightedBarycentricEval_const_mul_weights hc hw f x

/-- **Table 2, Row 1, Column 4**: `CH1` odd radial interpolant
without origin (`ℓ = 2n + 1`). -/
theorem ch1_oddNoOrigin_eval_eq (n : ℕ) (f : Fin (n + 1) → E) (x : ℝ) :
    Lagrange.oddNoOriginWeightedBarycentricEval (diskCh1Node n false)
        (ch1EvenWeightNoOrigin n) f x =
      Lagrange.oddNoOriginBarycentricEval (diskCh1Node n false) f x := by
  obtain ⟨c, hc, hw⟩ := exists_ne_zero_mul_evenBarycentricWeight_ch1NoOrigin n
  exact Lagrange.oddNoOriginWeightedBarycentricEval_const_mul_weights hc hw f x

/-- **Table 2, Row 2, Column 1**: `CH2` even radial interpolant
with origin included (`ℓ = 2n`, `1 ≤ n`). -/
theorem ch2_evenOrigin_eval_eq {n : ℕ} (hn : 1 ≤ n) (f : Fin (n + 1) → E) (x : ℝ) :
    Lagrange.evenWeightedBarycentricEval (diskCh2Node n true) (ch2EvenWeightOrigin n) f x =
      Lagrange.evenBarycentricEval (diskCh2Node n true) f x := by
  obtain ⟨c, hc, hw⟩ := exists_ne_zero_mul_evenBarycentricWeight_ch2Origin hn
  exact Lagrange.evenWeightedBarycentricEval_const_mul_weights hc hw f x

/-- **Table 2, Row 2, Column 2**: `CH2` odd radial interpolant
with origin included (`ℓ = 2n`, `1 ≤ n`). -/
theorem ch2_oddOrigin_eval_eq {n : ℕ} (hn : 1 ≤ n) (f : Fin (n + 1) → E) (x : ℝ) :
    Lagrange.oddOriginWeightedBarycentricEval (diskCh2Node n true) (ch2EvenWeightOrigin n) f x =
      Lagrange.oddOriginBarycentricEval (diskCh2Node n true) f x := by
  obtain ⟨c, hc, hw⟩ := exists_ne_zero_mul_evenBarycentricWeight_ch2Origin hn
  exact Lagrange.oddOriginWeightedBarycentricEval_const_mul_weights hc hw f x

theorem ch2_oddOrigin_eval_eq_smul_even {n : ℕ} (hn : 1 ≤ n) (f : Fin (n + 1) → E) (x : ℝ) :
    Lagrange.oddOriginWeightedBarycentricEval (diskCh2Node n true) (ch2EvenWeightOrigin n) f x =
      x • Lagrange.evenBarycentricEval (fun i : Fin n ↦ diskCh2Node n true i.castSucc)
        (fun i : Fin n ↦ (diskCh2Node n true i.castSucc)⁻¹ • f i.castSucc) x := by
  obtain ⟨c, hc, hw⟩ := exists_ne_zero_mul_evenBarycentricWeight_ch2Origin hn
  exact Lagrange.oddOriginWeightedBarycentricEval_eq_smul_evenBarycentricEval
    (injective_sq_diskCh2Node (includeOrigin := true) (fun _ ↦ hn)) (diskCh2Node_true_last hn)
    hc hw f x

/-- **Table 2, Row 2, Column 3**: `CH2` even radial interpolant
without origin (`ℓ = 2n + 1`). -/
theorem ch2_evenNoOrigin_eval_eq (n : ℕ) (f : Fin (n + 1) → E) (x : ℝ) :
    Lagrange.evenWeightedBarycentricEval (diskCh2Node n false) (ch2EvenWeightNoOrigin n) f x =
      Lagrange.evenBarycentricEval (diskCh2Node n false) f x := by
  obtain ⟨c, hc, hw⟩ := exists_ne_zero_mul_evenBarycentricWeight_ch2NoOrigin n
  exact Lagrange.evenWeightedBarycentricEval_const_mul_weights hc hw f x

/-- **Table 2, Row 2, Column 4**: `CH2` odd radial interpolant
without origin (`ℓ = 2n + 1`). -/
theorem ch2_oddNoOrigin_eval_eq (n : ℕ) (f : Fin (n + 1) → E) (x : ℝ) :
    Lagrange.oddNoOriginWeightedBarycentricEval (diskCh2Node n false)
        (ch2EvenWeightNoOrigin n) f x =
      Lagrange.oddNoOriginBarycentricEval (diskCh2Node n false) f x := by
  obtain ⟨c, hc, hw⟩ := exists_ne_zero_mul_evenBarycentricWeight_ch2NoOrigin n
  exact Lagrange.oddNoOriginWeightedBarycentricEval_const_mul_weights hc hw f x

/-- Unified Table 2 even radial interpolant equivalence across `CH1`, `CH2`, and `GL` disk grids. -/
theorem diskRad_even_eval_eq (kind : DiskGridKind) {n : ℕ} {includeOrigin : Bool}
    (hvalid : kind = .ch2 → includeOrigin = true → 1 ≤ n) (f : Fin (n + 1) → E) (x : ℝ) :
    Lagrange.evenWeightedBarycentricEval (diskRadNode kind n includeOrigin)
        (diskRadEvenWeight kind n includeOrigin) f x =
      Lagrange.evenBarycentricEval (diskRadNode kind n includeOrigin) f x := by
  obtain ⟨c, hc, hw⟩ := exists_ne_zero_mul_evenBarycentricWeight_diskRadEvenWeight kind hvalid
  exact Lagrange.evenWeightedBarycentricEval_const_mul_weights hc hw f x

/-- Unified Table 2 odd radial interpolant equivalence with origin included (`ℓ = 2n`) across
`CH1`, `CH2`, and `GL` disk grids. -/
theorem diskRad_oddOrigin_eval_eq (kind : DiskGridKind) {n : ℕ}
    (hvalid : kind = .ch2 → 1 ≤ n) (f : Fin (n + 1) → E) (x : ℝ) :
    Lagrange.oddOriginWeightedBarycentricEval (diskRadNode kind n true)
        (diskRadEvenWeight kind n true) f x =
      Lagrange.oddOriginBarycentricEval (diskRadNode kind n true) f x := by
  obtain ⟨c, hc, hw⟩ :=
    exists_ne_zero_mul_evenBarycentricWeight_diskRadEvenWeight kind (fun hk _ ↦ hvalid hk)
  exact Lagrange.oddOriginWeightedBarycentricEval_const_mul_weights hc hw f x

/-- Unified half-grid bridge identity for the odd radial interpolant with origin included
(`ℓ = 2n`) across `CH1`, `CH2`, and `GL` disk grids. -/
theorem diskRad_oddOrigin_eval_eq_smul_even (kind : DiskGridKind) {n : ℕ}
    (hvalid : kind = .ch2 → 1 ≤ n) (f : Fin (n + 1) → E) (x : ℝ) :
    Lagrange.oddOriginWeightedBarycentricEval (diskRadNode kind n true)
        (diskRadEvenWeight kind n true) f x =
      x • Lagrange.evenBarycentricEval (fun i : Fin n ↦ diskRadNode kind n true i.castSucc)
        (fun i : Fin n ↦ (diskRadNode kind n true i.castSucc)⁻¹ • f i.castSucc) x := by
  obtain ⟨c, hc, hw⟩ :=
    exists_ne_zero_mul_evenBarycentricWeight_diskRadEvenWeight kind (fun hk _ ↦ hvalid hk)
  exact Lagrange.oddOriginWeightedBarycentricEval_eq_smul_evenBarycentricEval
    (injective_sq_diskRadNode kind (fun hk _ ↦ hvalid hk)) (diskRadNode_true_last kind hvalid)
    hc hw f x

/-- Unified Table 2 odd radial interpolant equivalence without origin (`ℓ = 2n + 1`) across
`CH1`, `CH2`, and `GL` disk grids. -/
theorem diskRad_oddNoOrigin_eval_eq (kind : DiskGridKind) (n : ℕ) (f : Fin (n + 1) → E) (x : ℝ) :
    Lagrange.oddNoOriginWeightedBarycentricEval (diskRadNode kind n false)
        (diskRadEvenWeight kind n false) f x =
      Lagrange.oddNoOriginBarycentricEval (diskRadNode kind n false) f x := by
  obtain ⟨c, hc, hw⟩ :=
    exists_ne_zero_mul_evenBarycentricWeight_diskRadEvenWeight kind
      (includeOrigin := false) (fun _ h ↦ by nomatch h)
  exact Lagrange.oddNoOriginWeightedBarycentricEval_const_mul_weights hc hw f x

end RadialEval

end Papers.arxiv_2410_05439.DiskBarycentric
