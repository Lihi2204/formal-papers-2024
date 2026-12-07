/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hoon Hong and Ezra Nance, "Almost Bijective Parametrization of 3 x 3 Copositive Matrices",
arXiv:2401.06023v2 (2024-01-11), https://arxiv.org/abs/2401.06023. Original paper copyright (c)
2024 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2401_06023.SliceGeometry

import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Null Vectors on the Curved Boundary and Matrix Recovery (Section 3)

Null-vector analysis and positive-null-vector matrix recovery from Section 3 of Hoon Hong and Ezra
Nance, *Almost Bijective Parametrization of $3 \times 3$ Copositive Matrices* (`arXiv:2401.06023v2`,
2024-01-11):

* Benchmark witnesses `B` and `C` (`example_curvedBoundaryOpen_B`, `example_flatBoundary_C`).
* Positive-vector quadratic-form vanishing implies null vector
  (`mulVec_eq_zero_of_isCopositive_of_dotProduct_eq_zero`) and boundary zero-coordinate edge cases
  (`curvedBoundary_zero_coord_cases`).
* Lemma 2 (`det_eq_zero_and_exists_nonneg_mulVec_zero_of_mem_curvedBoundary3`): every matrix in
  `curvedBoundary3` is singular with a nonzero nonnegative null vector.
* Lemma 3 (`mulVec_eq_zero_iff_eq_nullVecToMatrix3`): unique recovery of a unit-diagonal
  symmetric $3 \times 3$ matrix from a positive null vector via `nullVecToMatrix3`.
* Determinant, $2 \times 2$ principal minors, and off-diagonal sum identity for
  `nullVecToMatrix3`.

## Main declarations

* `Papers.arxiv_2401_06023.unitDiagSymm3_mulVec`,
  `Papers.arxiv_2401_06023.example_curvedBoundaryOpen_B`,
  `Papers.arxiv_2401_06023.example_flatBoundary_C`.
* `Papers.arxiv_2401_06023.mulVec_eq_zero_of_isCopositive_of_dotProduct_eq_zero`,
  `Papers.arxiv_2401_06023.curvedBoundary_zero_coord_cases`,
  `Papers.arxiv_2401_06023.det_eq_zero_and_exists_nonneg_mulVec_zero_of_mem_curvedBoundary3`.
* `Papers.arxiv_2401_06023.nullVecToMatrix3_smul`,
  `Papers.arxiv_2401_06023.nullVecToMatrix3_mulVec_self`,
  `Papers.arxiv_2401_06023.mulVec_eq_zero_iff_eq_nullVecToMatrix3`.
* `Papers.arxiv_2401_06023.det_nullVecToMatrix3`,
  `Papers.arxiv_2401_06023.minor01_nullVecToMatrix3`,
  `Papers.arxiv_2401_06023.minor02_nullVecToMatrix3`,
  `Papers.arxiv_2401_06023.minor12_nullVecToMatrix3`,
  `Papers.arxiv_2401_06023.sum_offDiag_nullVecToMatrix3_add_one`.

## Source correspondence

Read against `paper.tex` (`arXiv:2401.06023v2`, 2024-01-11):

* Section 3, witnesses `B` and `C` (`paper.tex:190-205`): `example_curvedBoundaryOpen_B`,
  `example_flatBoundary_C`.
* Section 3, Lemma 2 (`paper.tex:215-265`):
  `mulVec_eq_zero_of_isCopositive_of_dotProduct_eq_zero`,
  `det_eq_zero_and_exists_nonneg_mulVec_zero_of_mem_curvedBoundary3`.
* Section 3, Lemma 3 (`paper.tex:283-337`): `nullVecToMatrix3_mulVec_self`,
  `mulVec_eq_zero_iff_eq_nullVecToMatrix3`.
* Section 3, principal minors & sum identity (`paper.tex:363-381`, `473-482`):
  `det_nullVecToMatrix3`, `minor01_nullVecToMatrix3`, `minor02_nullVecToMatrix3`,
  `minor12_nullVecToMatrix3`, `sum_offDiag_nullVecToMatrix3_add_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_06023

open scoped Matrix

/-! ### Benchmark witnesses and vector action helper -/

/-- Explicit component formula for `unitDiagSymm3 a b c *ᵥ v`. -/
theorem unitDiagSymm3_mulVec (a b c : ℝ) (v : Fin 3 → ℝ) :
    unitDiagSymm3 a b c *ᵥ v =
      fun | 0 => v 0 + a * v 1 + b * v 2
          | 1 => a * v 0 + v 1 + c * v 2
          | 2 => b * v 0 + c * v 1 + v 2 := by
  ext i
  match i with
  | 0 | 1 | 2 =>
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      unitDiagSymm3_def, symmMatrix3_apply_zero_zero, symmMatrix3_apply_zero_one,
      symmMatrix3_apply_zero_two, symmMatrix3_apply_one_zero, symmMatrix3_apply_one_one,
      symmMatrix3_apply_one_two, symmMatrix3_apply_two_zero, symmMatrix3_apply_two_one,
      symmMatrix3_apply_two_two]
    ring

/-- The singular curved-boundary witness `unitDiagSymm3 (-1/2) (-1/2) (-1/2)` lies in
`curvedBoundaryOpen3` and has determinant `0`. -/
theorem example_curvedBoundaryOpen_B :
    unitDiagSymm3 (-1 / 2) (-1 / 2) (-1 / 2) ∈ curvedBoundaryOpen3 ∧
      (unitDiagSymm3 (-1 / 2) (-1 / 2) (-1 / 2)).det = 0 := by
  have hpsd : (unitDiagSymm3 (-1 / 2) (-1 / 2) (-1 / 2)).PosSemidef := by
    rw [posSemidef_unitDiagSymm3_iff]
    norm_num
  have hmem : unitDiagSymm3 (-1 / 2) (-1 / 2) (-1 / 2) ∈ unitDiagCopositiveMatrices3 :=
    mem_unitDiagCopositiveMatrices3_iff.2
      ⟨isCopositive_of_posSemidef hpsd, fun i ↦ unitDiagSymm3_diag _ _ _ i⟩
  let y : Fin 3 → ℝ := fun _ ↦ 1
  have hy_ne : y ≠ 0 := fun h ↦ by have := congrFun h 0; norm_num [y] at this
  have hy_zero : dotProduct y (unitDiagSymm3 (-1 / 2) (-1 / 2) (-1 / 2) *ᵥ y) = 0 := by
    rw [unitDiagSymm3_def, dotProduct_symmMatrix3_mulVec]
    norm_num [y]
  refine ⟨mem_curvedBoundaryOpen3_iff.2 ⟨mem_intrinsicFrontier_unitDiagCopositiveMatrices3_iff.2
    ⟨hmem, y, hy_ne, fun _ ↦ by norm_num [y], hy_zero⟩, ?_⟩, ?_⟩
  · simp; norm_num
  · rw [det_unitDiagSymm3]; norm_num

/-- The flat-boundary witness `unitDiagSymm3 (-1) 1 1` lies on
`intrinsicFrontier ℝ unitDiagCopositiveMatrices3` yet is nonsingular (`det ≠ 0`). -/
theorem example_flatBoundary_C :
    unitDiagSymm3 (-1) 1 1 ∈ intrinsicFrontier ℝ unitDiagCopositiveMatrices3 ∧
      (unitDiagSymm3 (-1) 1 1).det ≠ 0 := by
  have hcop : IsCopositive (unitDiagSymm3 (-1) 1 1) :=
    (isCopositive_unitDiagSymm3_neg_one_iff 1 1).2 ⟨by norm_num, by norm_num, by norm_num⟩
  have hmem : unitDiagSymm3 (-1) 1 1 ∈ unitDiagCopositiveMatrices3 :=
    mem_unitDiagCopositiveMatrices3_iff.2 ⟨hcop, fun i ↦ unitDiagSymm3_diag _ _ _ i⟩
  let y : Fin 3 → ℝ := fun | 0 => 1 | 1 => 1 | 2 => 0
  refine ⟨mem_intrinsicFrontier_unitDiagCopositiveMatrices3_iff.2 ⟨hmem, y, ?_, ?_, ?_⟩, ?_⟩
  · intro h0; have := congrFun h0 0; norm_num [y] at this
  · intro i; match i with | 0 | 1 | 2 => norm_num [y]
  · rw [unitDiagSymm3_def, dotProduct_symmMatrix3_mulVec]
    change 1 * 1 ^ 2 + 1 * 1 ^ 2 + 1 * 0 ^ 2 + 2 * (-1) * 1 * 1 + 2 * 1 * 1 * 0 +
      2 * 1 * 1 * 0 = 0
    norm_num
  · rw [det_unitDiagSymm3]; norm_num

/-! ### Null vectors on the curved boundary and Lemma 2 (`paper.tex:215-265`) -/

/-- If `A` is copositive and `y` is coordinatewise strictly positive with `y ⬝ᵥ (A *ᵥ y) = 0`,
then `A *ᵥ y = 0`. -/
theorem mulVec_eq_zero_of_isCopositive_of_dotProduct_eq_zero {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hA : IsCopositive A) {y : ι → ℝ} (hy_pos : ∀ i, 0 < y i)
    (hy_zero : dotProduct y (A *ᵥ y) = 0) :
    A *ᵥ y = 0 := by
  classical
  ext i
  rw [Pi.zero_apply]
  by_contra hne
  let e : ι → ℝ := Pi.single i (1 : ℝ)
  have he_dot : ∀ v : ι → ℝ, dotProduct e v = v i := fun v ↦ by
    simp [dotProduct, e, Pi.single_apply]
  have hAe : dotProduct e (A *ᵥ y) = dotProduct y (A *ᵥ e) := by
    calc dotProduct e (A *ᵥ y)
        = (A *ᵥ y) i := he_dot (A *ᵥ y)
      _ = ∑ j, A i j * y j := by simp [Matrix.mulVec, dotProduct]
      _ = ∑ j, y j * A j i := Finset.sum_congr rfl fun j _ ↦ by
          have hji : A i j = A j i := by
            simpa [Matrix.transpose_apply] using congrFun (congrFun hA.isSymm j) i
          rw [mul_comm, hji]
      _ = dotProduct y (A *ᵥ e) := by
          simp [dotProduct, Matrix.mulVec, e, Pi.single_apply]
  have hquad_pert : ∀ t : ℝ,
      dotProduct (y + t • e) (A *ᵥ (y + t • e)) = 2 * t * (A *ᵥ y) i + t ^ 2 * A i i := by
    intro t
    have hdiag : dotProduct e (A *ᵥ e) = A i i := by
      rw [he_dot]
      simp [Matrix.mulVec, dotProduct, e, Pi.single_apply]
    calc dotProduct (y + t • e) (A *ᵥ (y + t • e))
        = dotProduct y (A *ᵥ y) + t * dotProduct y (A *ᵥ e) +
            t * dotProduct e (A *ᵥ y) + t ^ 2 * dotProduct e (A *ᵥ e) := by
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct, add_dotProduct,
            dotProduct_smul, smul_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul,
            smul_eq_mul, smul_eq_mul]
          ring
      _ = 2 * t * (A *ᵥ y) i + t ^ 2 * A i i := by
          rw [hy_zero, ← hAe, he_dot, hdiag]
          ring
  have hii : 0 ≤ A i i := hA.diag_nonneg i
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · rcases hii.eq_or_lt with hi0 | hi_pos
    · let x : ι → ℝ := y + (1 : ℝ) • e
      have hx_nn : ∀ k, 0 ≤ x k := fun k ↦ by
        simp only [x, e, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        split_ifs <;> linarith [hy_pos k]
      have hq := hA.dotProduct_mulVec_nonneg hx_nn
      rw [hquad_pert 1, hi0] at hq
      linarith
    · let eps : ℝ := -(A *ᵥ y) i / A i i
      have heps_pos : 0 < eps := div_pos (neg_pos.2 hneg) hi_pos
      let x : ι → ℝ := y + eps • e
      have hx_nn : ∀ k, 0 ≤ x k := fun k ↦ by
        simp only [x, e, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        split_ifs <;> linarith [hy_pos k]
      have hq := hA.dotProduct_mulVec_nonneg hx_nn
      rw [hquad_pert eps] at hq
      have hval : 2 * eps * (A *ᵥ y) i + eps ^ 2 * A i i = -((A *ᵥ y) i ^ 2 / A i i) := by
        dsimp only [eps]
        field_simp [hi_pos.ne']
        ring
      have hneg_val : 0 < (A *ᵥ y) i ^ 2 / A i i := div_pos (sq_pos_of_ne_zero hne) hi_pos
      linarith
  · rcases hii.eq_or_lt with hi0 | hi_pos
    · let eps : ℝ := y i / 2
      have heps_pos : 0 < eps := half_pos (hy_pos i)
      let x : ι → ℝ := y + (-eps) • e
      have hx_nn : ∀ k, 0 ≤ x k := fun k ↦ by
        simp only [x, e, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        split_ifs with hk
        · rw [hk]; dsimp only [eps]; linarith [hy_pos i]
        · linarith [hy_pos k]
      have hq := hA.dotProduct_mulVec_nonneg hx_nn
      rw [hquad_pert (-eps), hi0] at hq
      nlinarith
    · let eps : ℝ := min (y i / 2) ((A *ᵥ y) i / A i i)
      have heps_pos : 0 < eps := lt_min (half_pos (hy_pos i)) (div_pos hpos hi_pos)
      have heps_y : eps ≤ y i := (min_le_left _ _).trans (by linarith [hy_pos i])
      have heps_a : eps ≤ (A *ᵥ y) i / A i i := min_le_right _ _
      let x : ι → ℝ := y + (-eps) • e
      have hx_nn : ∀ k, 0 ≤ x k := fun k ↦ by
        simp only [x, e, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        split_ifs with hk
        · rw [hk]; linarith
        · linarith [hy_pos k]
      have hq := hA.dotProduct_mulVec_nonneg hx_nn
      rw [hquad_pert (-eps)] at hq
      have hprod : eps * A i i ≤ (A *ᵥ y) i := (le_div_iff₀ hi_pos).1 heps_a
      have hsq_le : eps ^ 2 * A i i ≤ eps * (A *ᵥ y) i := by
        rw [sq, mul_assoc]
        exact mul_le_mul_of_nonneg_left hprod heps_pos.le
      nlinarith

private lemma curvedBoundary_zero_coord0_aux {a b c : ℝ}
    (hcop : IsCopositive (unitDiagSymm3 a b c)) (hsum : a + b + c ≤ -1)
    {y : Fin 3 → ℝ} (hy_ne : y ≠ 0) (hy_nn : ∀ i, 0 ≤ y i)
    (hy_zero : dotProduct y (unitDiagSymm3 a b c *ᵥ y) = 0) (hy0 : y 0 = 0) :
    c = -1 ∧ a + b = 0 ∧ y 1 = y 2 ∧ 0 < y 1 := by
  have hc_ge : -1 ≤ c := by
    have h := hcop.neg_sqrt_mul_le 1 2
    simpa using h
  have hq : (y 1 - y 2) ^ 2 + 2 * (c + 1) * (y 1 * y 2) = 0 := by
    have heq := hy_zero
    rw [unitDiagSymm3_def, dotProduct_symmMatrix3_mulVec, hy0] at heq
    linarith
  have h1c : 0 ≤ c + 1 := by linarith
  have hprod_nn : 0 ≤ 2 * (c + 1) * (y 1 * y 2) :=
    mul_nonneg (by linarith) (mul_nonneg (hy_nn 1) (hy_nn 2))
  have hy12_sq : (y 1 - y 2) ^ 2 = 0 := by
    nlinarith [sq_nonneg (y 1 - y 2)]
  have hy12 : y 1 = y 2 := sub_eq_zero.1 (sq_eq_zero_iff.1 hy12_sq)
  have hy1_pos : 0 < y 1 := by
    rcases (hy_nn 1).eq_or_lt with h10 | h1pos
    · exfalso
      apply hy_ne
      ext i
      match i with
      | 0 => exact hy0
      | 1 => exact h10.symm
      | 2 => change y 2 = 0; linarith
    · exact h1pos
  have hc1 : c + 1 = 0 := by
    have h2 : 2 * (c + 1) * (y 1 * y 2) = 0 := by linarith
    have hy1y2_pos : 0 < y 1 * y 2 := mul_pos hy1_pos (by linarith)
    nlinarith
  have hc_eq : c = -1 := by linarith
  have hab_nn : 0 ≤ a + b := by
    rw [hc_eq] at hcop
    exact (isCopositive_unitDiagSymm3_neg_one_last_iff a b).1 hcop |>.2.2
  have hab_le : a + b ≤ 0 := by linarith
  exact ⟨hc_eq, le_antisymm hab_le hab_nn, hy12, hy1_pos⟩

/-- Zero-coordinate classification for a nonnegative quadratic-form null vector of a matrix in
$\widehat{\mathcal{CF}}_3$ satisfying $a_{12} + a_{13} + a_{23} \le -1$: the matrix lies on one
of the three singular edge segments and admits an explicit $(0,1,1)$-type null vector. -/
theorem curvedBoundary_zero_coord_cases {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA_mem : A ∈ unitDiagCopositiveMatrices3) (hsum : A 0 1 + A 0 2 + A 1 2 ≤ -1)
    {y : Fin 3 → ℝ} (hy_ne : y ≠ 0) (hy_nn : ∀ i, 0 ≤ y i)
    (hy_zero : dotProduct y (A *ᵥ y) = 0)
    (hzero : y 0 = 0 ∨ y 1 = 0 ∨ y 2 = 0) :
    (A 1 2 = -1 ∧ A 0 1 + A 0 2 = 0 ∧
        A *ᵥ (fun | 0 => 0 | 1 => (1 : ℝ) | 2 => 1) = 0) ∨
      (A 0 2 = -1 ∧ A 0 1 + A 1 2 = 0 ∧
        A *ᵥ (fun | 0 => (1 : ℝ) | 1 => 0 | 2 => 1) = 0) ∨
      (A 0 1 = -1 ∧ A 0 2 + A 1 2 = 0 ∧
        A *ᵥ (fun | 0 => (1 : ℝ) | 1 => 1 | 2 => 0) = 0) := by
  obtain ⟨hA_cop, hA_diag⟩ := mem_unitDiagCopositiveMatrices3_iff.1 hA_mem
  have hAq : A = unitDiagSymm3 (A 0 1) (A 0 2) (A 1 2) :=
    eq_unitDiagSymm3 hA_cop.isSymm hA_diag
  have hcop : IsCopositive (unitDiagSymm3 (A 0 1) (A 0 2) (A 1 2)) := hAq ▸ hA_cop
  rcases hzero with h0 | h1 | h2
  · have hq0 : dotProduct y (unitDiagSymm3 (A 0 1) (A 0 2) (A 1 2) *ᵥ y) = 0 := by
      simpa [← hAq] using hy_zero
    obtain ⟨hc, hab, _, _⟩ := curvedBoundary_zero_coord0_aux hcop hsum hy_ne hy_nn hq0 h0
    refine Or.inl ⟨hc, hab, ?_⟩
    rw [hAq, hc, show A 0 2 = -A 0 1 by linarith, unitDiagSymm3_mulVec]
    ext i
    match i with | 0 | 1 | 2 => simp
  · let B := unitDiagSymm3 (A 1 2) (A 0 1) (A 0 2)
    let y' : Fin 3 → ℝ := fun | 0 => y 1 | 1 => y 2 | 2 => y 0
    have hBcop : IsCopositive B := (isCopositive_unitDiagSymm3_cycle _ _ _).1 hcop
    have hy'_ne : y' ≠ 0 := fun h ↦ hy_ne (funext fun i ↦ by
      match i with
      | 0 => exact congrFun h 2
      | 1 => exact congrFun h 0
      | 2 => exact congrFun h 1)
    have hy'_nn : ∀ i, 0 ≤ y' i := fun i ↦ by
      match i with | 0 => exact hy_nn 1 | 1 => exact hy_nn 2 | 2 => exact hy_nn 0
    have hy'_zero : dotProduct y' (B *ᵥ y') = 0 := by
      have hy0 := hy_zero
      rw [hAq, unitDiagSymm3_def, dotProduct_symmMatrix3_mulVec] at hy0
      dsimp only [B, y']
      rw [unitDiagSymm3_def, dotProduct_symmMatrix3_mulVec]
      change 1 * y 1 ^ 2 + 1 * y 2 ^ 2 + 1 * y 0 ^ 2 + 2 * A 1 2 * y 1 * y 2 +
        2 * A 0 1 * y 1 * y 0 + 2 * A 0 2 * y 2 * y 0 = 0
      linarith
    obtain ⟨hb, hca, _, _⟩ := curvedBoundary_zero_coord0_aux hBcop (by linarith) hy'_ne hy'_nn
      hy'_zero h1
    refine Or.inr (Or.inl ⟨hb, by linarith, ?_⟩)
    rw [hAq, hb, show A 1 2 = -A 0 1 by linarith, unitDiagSymm3_mulVec]
    ext i
    match i with | 0 | 1 | 2 => simp
  · let B := unitDiagSymm3 (A 0 2) (A 1 2) (A 0 1)
    let y' : Fin 3 → ℝ := fun | 0 => y 2 | 1 => y 0 | 2 => y 1
    have hBcop : IsCopositive B :=
      (isCopositive_unitDiagSymm3_cycle (A 0 2) (A 1 2) (A 0 1)).2 hcop
    have hy'_ne : y' ≠ 0 := fun h ↦ hy_ne (funext fun i ↦ by
      match i with
      | 0 => exact congrFun h 1
      | 1 => exact congrFun h 2
      | 2 => exact congrFun h 0)
    have hy'_nn : ∀ i, 0 ≤ y' i := fun i ↦ by
      match i with | 0 => exact hy_nn 2 | 1 => exact hy_nn 0 | 2 => exact hy_nn 1
    have hy'_zero : dotProduct y' (B *ᵥ y') = 0 := by
      have hy0 := hy_zero
      rw [hAq, unitDiagSymm3_def, dotProduct_symmMatrix3_mulVec] at hy0
      dsimp only [B, y']
      rw [unitDiagSymm3_def, dotProduct_symmMatrix3_mulVec]
      change 1 * y 2 ^ 2 + 1 * y 0 ^ 2 + 1 * y 1 ^ 2 + 2 * A 0 2 * y 2 * y 0 +
        2 * A 1 2 * y 2 * y 1 + 2 * A 0 1 * y 0 * y 1 = 0
      linarith
    obtain ⟨ha, hbc, _, _⟩ := curvedBoundary_zero_coord0_aux hBcop (by linarith) hy'_ne hy'_nn
      hy'_zero h2
    refine Or.inr (Or.inr ⟨ha, by linarith, ?_⟩)
    rw [hAq, ha, show A 1 2 = -A 0 2 by linarith, unitDiagSymm3_mulVec]
    ext i
    match i with | 0 | 1 | 2 => simp

/-- Every matrix $A \in \partial \widehat{\mathcal{CF}}_3$ satisfying $a_{12}+a_{13}+a_{23} \le -1$
is singular and admits a nonzero nonnegative null vector. -/
theorem det_eq_zero_and_exists_nonneg_mulVec_zero_of_mem_curvedBoundary3
    {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A ∈ curvedBoundary3) :
    A.det = 0 ∧ ∃ p : Fin 3 → ℝ, p ≠ 0 ∧ (∀ i, 0 ≤ p i) ∧ A *ᵥ p = 0 := by
  obtain ⟨hfront, hsum⟩ := mem_curvedBoundary3_iff.1 hA
  obtain ⟨hA_mem, y, hy_ne, hy_nn, hy_zero⟩ :=
    mem_intrinsicFrontier_unitDiagCopositiveMatrices3_iff.1 hfront
  obtain ⟨hA_cop, _⟩ := mem_unitDiagCopositiveMatrices3_iff.1 hA_mem
  have hp_ex : ∃ p : Fin 3 → ℝ, p ≠ 0 ∧ (∀ i, 0 ≤ p i) ∧ A *ᵥ p = 0 := by
    by_cases hpos : ∀ i, 0 < y i
    · exact ⟨y, hy_ne, hy_nn,
        mulVec_eq_zero_of_isCopositive_of_dotProduct_eq_zero hA_cop hpos hy_zero⟩
    · push Not at hpos
      obtain ⟨i, hi_le⟩ := hpos
      have hi0 : y i = 0 := le_antisymm hi_le (hy_nn i)
      have hzero : y 0 = 0 ∨ y 1 = 0 ∨ y 2 = 0 := by
        match i with
        | 0 => exact Or.inl hi0
        | 1 => exact Or.inr (Or.inl hi0)
        | 2 => exact Or.inr (Or.inr hi0)
      rcases curvedBoundary_zero_coord_cases hA_mem hsum hy_ne hy_nn hy_zero hzero with
        ⟨_, _, hp⟩ | ⟨_, _, hp⟩ | ⟨_, _, hp⟩
      · refine ⟨fun | 0 => 0 | 1 => 1 | 2 => 1, ?_, ?_, hp⟩
        · intro h; have := congrFun h 1; norm_num at this
        · intro j; match j with | 0 | 1 | 2 => norm_num
      · refine ⟨fun | 0 => 1 | 1 => 0 | 2 => 1, ?_, ?_, hp⟩
        · intro h; have := congrFun h 0; norm_num at this
        · intro j; match j with | 0 | 1 | 2 => norm_num
      · refine ⟨fun | 0 => 1 | 1 => 1 | 2 => 0, ?_, ?_, hp⟩
        · intro h; have := congrFun h 0; norm_num at this
        · intro j; match j with | 0 | 1 | 2 => norm_num
  obtain ⟨p, hp_ne, hp_nn, hp_zero⟩ := hp_ex
  exact ⟨Matrix.exists_mulVec_eq_zero_iff.1 ⟨p, hp_ne, hp_zero⟩, p, hp_ne, hp_nn, hp_zero⟩

/-! ### Lemma 3: Unique recovery of `A` from a positive null vector (`paper.tex:283-337`) -/

/-- `nullVecToMatrix3 p` is invariant under nonzero scalar multiplication of `p`. -/
theorem nullVecToMatrix3_smul {c : ℝ} (hc : c ≠ 0) (p : Fin 3 → ℝ) :
    nullVecToMatrix3 (c • p) = nullVecToMatrix3 p := by
  rw [nullVecToMatrix3_def, nullVecToMatrix3_def]
  congr 1 <;>
    · simp only [Pi.smul_apply, smul_eq_mul]
      field_simp [hc]

/-- Every `p` with nonzero entries is a null vector of `nullVecToMatrix3 p`. -/
theorem nullVecToMatrix3_mulVec_self {p : Fin 3 → ℝ} (hp : ∀ i, p i ≠ 0) :
    nullVecToMatrix3 p *ᵥ p = 0 := by
  rw [nullVecToMatrix3_def, unitDiagSymm3_mulVec]
  ext i
  match i with
  | 0 => simp; field_simp [hp 0, hp 1, hp 2]; ring
  | 1 => simp; field_simp [hp 0, hp 1, hp 2]; ring
  | 2 => simp; field_simp [hp 0, hp 1, hp 2]; ring

/-- For any $p \in \mathbb{R}^3_{>0}$ and any $3 \times 3$ real symmetric matrix $A$ with $1$'s on
the diagonal, $A p = 0$ if and only if $A = \mathrm{nullVecToMatrix3}\ p$. -/
theorem mulVec_eq_zero_iff_eq_nullVecToMatrix3 {p : Fin 3 → ℝ} (hp : ∀ i, 0 < p i)
    {A : Matrix (Fin 3) (Fin 3) ℝ} (hSymm : A.IsSymm) (hdiag : ∀ i, A i i = 1) :
    A *ᵥ p = 0 ↔ A = nullVecToMatrix3 p := by
  have hp_ne : ∀ i, p i ≠ 0 := fun i ↦ (hp i).ne'
  constructor
  · intro hp_zero
    have hAq : A = unitDiagSymm3 (A 0 1) (A 0 2) (A 1 2) := eq_unitDiagSymm3 hSymm hdiag
    have hmul : unitDiagSymm3 (A 0 1) (A 0 2) (A 1 2) *ᵥ p = 0 := hAq ▸ hp_zero
    rw [unitDiagSymm3_mulVec] at hmul
    have hrow0 : p 0 + A 0 1 * p 1 + A 0 2 * p 2 = 0 := congrFun hmul 0
    have hrow1 : A 0 1 * p 0 + p 1 + A 1 2 * p 2 = 0 := congrFun hmul 1
    have hrow2 : A 0 2 * p 0 + A 1 2 * p 1 + p 2 = 0 := congrFun hmul 2
    have ha01 : A 0 1 = (p 2 ^ 2 - (p 0 ^ 2 + p 1 ^ 2)) / (2 * p 0 * p 1) := by
      field_simp [hp_ne 0, hp_ne 1]
      linear_combination p 0 * hrow0 + p 1 * hrow1 - p 2 * hrow2
    have ha02 : A 0 2 = (p 1 ^ 2 - (p 0 ^ 2 + p 2 ^ 2)) / (2 * p 0 * p 2) := by
      field_simp [hp_ne 0, hp_ne 2]
      linear_combination p 0 * hrow0 + p 2 * hrow2 - p 1 * hrow1
    have ha12 : A 1 2 = (p 0 ^ 2 - (p 1 ^ 2 + p 2 ^ 2)) / (2 * p 1 * p 2) := by
      field_simp [hp_ne 1, hp_ne 2]
      linear_combination p 1 * hrow1 + p 2 * hrow2 - p 0 * hrow0
    rw [hAq, ha01, ha02, ha12, nullVecToMatrix3_def]
  · rintro rfl
    exact nullVecToMatrix3_mulVec_self hp_ne

/-! ### Determinant, $2 \times 2$ minors, and sum identity (`paper.tex:363-381`, `473-482`) -/

/-- Determinant of `nullVecToMatrix3 p` vanishes whenever all coordinates of `p` are nonzero. -/
theorem det_nullVecToMatrix3 {p : Fin 3 → ℝ} (hp : ∀ i, p i ≠ 0) :
    (nullVecToMatrix3 p).det = 0 :=
  Matrix.exists_mulVec_eq_zero_iff.1 ⟨p, fun h ↦ hp 0 (congrFun h 0),
    nullVecToMatrix3_mulVec_self hp⟩

/-- Factored formula for the `(0, 1)` $2 \times 2$ principal minor of `nullVecToMatrix3 p`. -/
theorem minor01_nullVecToMatrix3 {p : Fin 3 → ℝ} (h0 : p 0 ≠ 0) (h1 : p 1 ≠ 0) :
    1 - (nullVecToMatrix3 p 0 1) ^ 2 =
      -((p 0 + p 1 + p 2) * (p 0 - p 1 + p 2) * (p 0 + p 1 - p 2) * (p 0 - p 1 - p 2)) /
        (4 * p 0 ^ 2 * p 1 ^ 2) := by
  rw [nullVecToMatrix3_def, unitDiagSymm3_def, symmMatrix3_apply_zero_one]
  field_simp [h0, h1]
  ring

/-- Factored formula for the `(0, 2)` $2 \times 2$ principal minor of `nullVecToMatrix3 p`. -/
theorem minor02_nullVecToMatrix3 {p : Fin 3 → ℝ} (h0 : p 0 ≠ 0) (h2 : p 2 ≠ 0) :
    1 - (nullVecToMatrix3 p 0 2) ^ 2 =
      -((p 0 + p 1 + p 2) * (p 0 - p 1 + p 2) * (p 0 + p 1 - p 2) * (p 0 - p 1 - p 2)) /
        (4 * p 0 ^ 2 * p 2 ^ 2) := by
  rw [nullVecToMatrix3_def, unitDiagSymm3_def, symmMatrix3_apply_zero_two]
  field_simp [h0, h2]
  ring

/-- Factored formula for the `(1, 2)` $2 \times 2$ principal minor of `nullVecToMatrix3 p`. -/
theorem minor12_nullVecToMatrix3 {p : Fin 3 → ℝ} (h1 : p 1 ≠ 0) (h2 : p 2 ≠ 0) :
    1 - (nullVecToMatrix3 p 1 2) ^ 2 =
      -((p 0 + p 1 + p 2) * (p 0 - p 1 + p 2) * (p 0 + p 1 - p 2) * (p 0 - p 1 - p 2)) /
        (4 * p 1 ^ 2 * p 2 ^ 2) := by
  rw [nullVecToMatrix3_def, unitDiagSymm3_def, symmMatrix3_apply_one_two]
  field_simp [h1, h2]
  ring

/-- Identity for `a₀₁ + a₀₂ + a₁₂ + 1` on `nullVecToMatrix3 p`. -/
theorem sum_offDiag_nullVecToMatrix3_add_one {p : Fin 3 → ℝ} (hp : ∀ i, p i ≠ 0) :
    nullVecToMatrix3 p 0 1 + nullVecToMatrix3 p 0 2 + nullVecToMatrix3 p 1 2 + 1 =
      (p 0 - p 1 - p 2) * (p 1 - p 0 - p 2) * (p 2 - p 0 - p 1) / (2 * p 0 * p 1 * p 2) := by
  rw [nullVecToMatrix3_def, unitDiagSymm3_def, symmMatrix3_apply_zero_one,
    symmMatrix3_apply_zero_two, symmMatrix3_apply_one_two]
  field_simp [hp 0, hp 1, hp 2]
  ring

end Papers.arxiv_2401_06023
